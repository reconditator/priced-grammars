"""Hand-built grammars with twin rules for the merge tests (G33, G37, G59, G80), with random shared production data
(costs) and share-consistent random shares. Each case: (name, rules dict builder, classes to merge)."""

import numpy as np

from scfg import Grammar, Ref

CASES = {
    # name: (rules as {rule: [body, ...]} with Ref objects, classes)
    "acyclic": ({"s": [[Ref("A"), Ref("B")], ["z"]], "A": [["x"], ["y"]], "B": [["x"], ["y"]]}, [("A", "B")]),
    "cyclic_fusing": ({"s": [[Ref("A"), Ref("B")]], "A": [[Ref("A"), "c"], ["t"]], "B": [[Ref("B"), "c"], ["t"]]},
                      [("A", "B")]),
    "viii_8b": ({"s": [[Ref("A")]], "A": [[Ref("A"), Ref("B")], ["a"]], "B": [[Ref("B"), Ref("B")], ["a"]]},
                [("A", "B")]),
    "two_classes": ({"s": [[Ref("A"), Ref("A2")]], "A": [[Ref("B")], ["a"]], "A2": [[Ref("B2")], ["a"]],
                    "B": [[Ref("A")], ["b"]], "B2": [[Ref("A2")], ["b"]]}, [("A", "A2"), ("B", "B2")]),
    "three_twins": ({"s": [[Ref("A"), Ref("B"), Ref("C")]], "A": [["a"], [Ref("A"), Ref("A")]],
                     "B": [["a"], [Ref("B"), Ref("B")]], "C": [["a"], [Ref("C"), Ref("C")]]}, [("A", "B", "C")]),
    "mutual_pair": ({"s": [[Ref("A")], [Ref("A2")]], "A": [["a"], [Ref("B")]], "B": [["b"], [Ref("A")], [Ref("A"), Ref("A")]],
                     "A2": [["a"], [Ref("B2")]], "B2": [["b"], [Ref("A2")], [Ref("A2"), Ref("A2")]]},
                    [("A", "A2"), ("B", "B2")]),
}


def build(name, seed, equal=False, spread=1.0, costs=True):
    """(grammar, shares dict, classes): costs shared across twins, shares share-consistent across twins."""
    rules, classes = CASES[name]
    rng = np.random.default_rng([seed, list(CASES).index(name)])  # the same instances in every process
    member_of = {}
    for cl in classes:
        for r in cl:
            member_of[r] = cl[0]
    cost_of, row_of = {}, {}
    out = {}
    for r, alts in rules.items():
        lead = member_of.get(r, r)
        if lead not in cost_of:
            cost_of[lead] = rng.uniform(0, 2, len(alts)) if costs else np.zeros(len(alts))
            w = np.ones(len(alts)) if equal else np.exp(rng.normal(0, spread, len(alts)))
            row_of[lead] = w * len(alts) / w.sum()
        # twin bodies refer to class members: relabel references to the first of their class is NOT done: twins refer to
        # their own members, as written.
        out[r] = [(tuple(b), {"cost": float(cost_of[lead][i])}) for i, b in enumerate(alts)]
    g = Grammar(out, start="s")
    shares = {r: list(row_of[member_of.get(r, r)]) for r in rules}
    return g, shares, classes
