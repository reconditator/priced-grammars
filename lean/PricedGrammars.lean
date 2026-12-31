/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

-- Skeleton
public import PricedGrammars.Skeleton
-- ChargedOperator
public import PricedGrammars.ChargedOperator
-- Charge
public import PricedGrammars.Charge
-- Pricing
public import PricedGrammars.Pricing
-- DerivationLaw
public import PricedGrammars.DerivationLaw
-- Solver
public import PricedGrammars.Solver
-- Diversity
public import PricedGrammars.Diversity
-- Sweep
public import PricedGrammars.Sweep
-- Estimation
public import PricedGrammars.Estimation
-- StructureChange
public import PricedGrammars.StructureChange
-- Countable
public import PricedGrammars.Countable
-- Witness
public import PricedGrammars.Witness
-- Classical
public import PricedGrammars.Classical

/-!
# PricedGrammars

The library's roll-up. The library is a theory of context-free grammars priced by charges. A
grammar's skeleton is a finite type of rules, at each rule a finite type of productions, never
empty, and for each production the number of times it references each rule (a production that
references no rule ends a branch of a derivation). A charge puts a cost on every production, and a
cost family supplies a charge on every skeleton against one contract. A share vector gives each
production of a rule its share; the expected charges `Γ̄` (the expected accumulated charge of a
derivation from each rule) are the fixed point of the charged operator, and the pricing output
`P(p|R) = m_p·Γ̄(R) / (n_R·Γ̄(p))` is how the program makes probabilities: they are the output of
the pricing, never an input. On a productive skeleton, at a positive charge, the chart `m ↦ P` is a
bijection from share vectors onto the proper, strictly positive, subcritical laws. On that base the
library proves the theory of the derivation law and its measurements, the solver that computes and
certifies `Γ̄`, the Diversity cost family, the sweep toward longer and more varied derivations (the
ramp and Laps), estimation of shares from data, and the structure changes of a grammar, with tagged
witnesses guarding the hypotheses; the general mathematics it uses is proved in `Classical/`.

## Reading order

* `Skeleton` — the grammar's skeleton: derivations, productivity, reach,
  masks, components and maps of grammars, with no pricing solved.
* `ChargedOperator` — the charged operator and its fixed point, the expected charges, on a
  productive skeleton at every positive charge and share vector.
* `Charge` — charges, cost families and their contract, and the admissible grammar.
* `Pricing` — share vectors, the chart and the pricing output.
* `DerivationLaw` — the law on complete derivations and what is measured on it.
* `Solver` — computing and certifying the expected charges.
* `Diversity` — a component-supplied cost family whose charge reads the priced grammar below.
* `Sweep` — drawing ever longer and more varied derivations: Laps and the ramp.
* `Estimation` — reading shares off data, always in pricing coordinates.
* `StructureChange` — acting on the skeleton, re-solving, and undoing the change.
* `Countable` — the pricing theory on countable skeletons: rules of any type, countably many
  productions at a rule.
* `Witness` — the grammars that guard the hypotheses.
* `Classical` — general mathematics in mathlib's shape, proved here.

To use the library, import a hub or a single module, not this roll-up, which exists so that
`lake build` builds it together with the statement layer `Book`, the lakefile's two default targets
(`lake build PricedGrammars` builds the library alone). A declaration is
located by name in the index `corpus/tree_index.txt`; each hub's docstring is the map of its folder
(of a selection of the modules, for `Witness` and `Classical`);
a module whose `## Tags` carry `witness` is a witness. `PricedGrammars/Audit.lean` is not imported
here: it lists the declarations of the index as `#print axioms` commands and is run on its own.

## Main results

None of its own; the entry declarations are listed in each hub's `## Main results`.

## Modeling decisions

An import aggregator: it imports the thirteen hubs and adds no declaration.

## Scope

Nothing is claimed here beyond what the imported modules prove. The library works with derivations
first; strings, their parses and ambiguous sentences enter through the parsing theory in
`StructureChange/`. The sweep's open questions are stated in the `Sweep` hub. `Classical/` proves
standard statements of the literature with its own proofs.
-/
