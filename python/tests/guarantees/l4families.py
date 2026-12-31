"""Charge families written for the L4 guarantee tests (public interface only: `scfg.DataCharge`,
`scfg.ComponentCharge`). They meet the family contract of I.D4 (positivity condition, locality, naming invariance), so
the structure-change clauses stated "for every family" can be run on them.

* `RefCountCharge`: a data charge reading the number of references, `1 + cost + ref_count` (the family of VII.27(b)'s witness);
* `KComp`: VII.2(a)′'s component-supplied witness, `1/(1 + k(p))` with `k(p)` the number of distinct components
  other than the production's own that hold one of its children (it reads which components, so it is NOT a
  data-charge family);
* `BelowCharge`: a component-supplied family that reads the pricing strictly below the component:
  `1 + sum_{S below} c_p(S) Γ̄(S)/(1 + Γ̄(S))` (a generic re-based family, no production data read beyond cost);
* `FlatComp`: a component-supplied family that reads no production data at all: the charge one everywhere.
"""

import numpy as np
import oracle as O

import scfg


class RefCountCharge(scfg.DataCharge):
    def of(self, content):
        return 1.0 + content.cost + content.ref_count


class KComp(scfg.ComponentCharge):
    def of_component(self, grammar, component, below):
        comps = O.components(grammar)
        where = {r: ci for ci, (c, _) in enumerate(comps) for r in c}
        mine = where[component[0]]
        out = []
        for p in grammar.productions:
            if where[grammar.rule_index(p.rule)] != mine:
                continue
            ks = {where[grammar.rule_index(x.name)] for x in p.body if isinstance(x, scfg.Ref)} - {mine}
            out.append(1.0 / (1 + len(ks)))
        return np.array(out)


class BelowCharge(scfg.ComponentCharge):
    def of_component(self, grammar, component, below):
        gbar = below.solved_charge
        inside = set(component)
        out = []
        for k, p in enumerate(grammar.productions):
            if grammar.rule_index(p.rule) not in inside:
                continue
            val = 1.0
            for S in below.rules:
                c = grammar.C[k, S]
                if c:
                    val += c * gbar[S] / (1.0 + gbar[S])
            out.append(val)
        return np.array(out)


class FlatComp(scfg.ComponentCharge):
    def of_component(self, grammar, component, below):
        inside = set(component)
        return np.ones(sum(1 for p in grammar.productions if grammar.rule_index(p.rule) in inside))
