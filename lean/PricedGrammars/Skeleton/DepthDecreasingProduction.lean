/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Productivity -- shake: keep (name)
public import PricedGrammars.Skeleton.ProductiveDepth

/-!
# A depth-decreasing production at each productive rule

On a productive skeleton every rule has a production all of whose referenced
rules have strictly smaller productivity `depth`. This module fixes one such production per
rule, the *depth-decreasing production* `p^wit_R`, along which a per-rule recursion on
productivity depth (for instance a structural bound
`b(R) = n_R · (1 + κ_{p^wit_R} + Σ_S c_{p^wit_R}(S) · b(S))`) is well founded.

## Main definitions

* `Skeleton.witnessProduction` — a chosen depth-decreasing production for each rule
  of a productive skeleton.

## Main results

* `Skeleton.witnessProduction_spec` — every rule the chosen production references has strictly
  smaller `depth` than the rule it is chosen for (needs a productive skeleton).

## Modeling decisions

* `witnessProduction` is a non-constructive choice (from `Skeleton.exists_witness_production`)
  of a
  production whose references all have smaller productivity `depth`; anything defined along it
  depends on that choice.

## Scope

* The skeleton is productive throughout: the chosen production is defined only there.
* No bound on the charged operator, its iterates or the solved charge is defined or proved
  in this module; the geometric envelope bound is `Skeleton.bBound` in
  `PricedGrammars.ChargedOperator.Productivity`.

## Tags

skeleton, productivity, depth-decreasing production
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A chosen depth-decreasing production `p^wit_R` for a rule `R` of a productive skeleton: all its
references have strictly smaller productivity depth than `R`. -/
noncomputable def witnessProduction (hG : G.Productive) (R : V) :
    G.Production R :=
  (G.exists_witness_production (hG R)).choose

/-- **The chosen production lowers the depth.** On a productive skeleton every rule referenced by
the chosen depth-decreasing production of `R` has strictly smaller productivity depth than `R`. -/
lemma witnessProduction_spec (hG : G.Productive) {R : V} :
    ∀ S, G.mult R (G.witnessProduction hG R) S ≠ 0 → G.depth S < G.depth R :=
  (G.exists_witness_production (hG R)).choose_spec

end Skeleton

end PricedGrammars
