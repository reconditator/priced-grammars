/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleFloor
public import PricedGrammars.Countable.RecursiveMarkovChainOfVertexLaw

/-!
# The priced chain on finitely many vertices under a per-rule charge floor

On finitely many vertices a per-rule charge floor is a charge floor, so on a productive vertex
skeleton the chain read from the law priced by a share profile has the routines, kinds, inlets and
return vertices of `𝔠`, the pricing output as its rows at ordinary vertices, `𝔠`'s vertex skeleton,
and the priced law as its vertex law. The priced law is the one of
`RecursiveMarkovChain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor`.

## Main results

* `RecursiveMarkovChain.ofVertexLaw_pricedLaw_of_hasPerRuleChargeFloor` — on a productive vertex
  skeleton with finitely many vertices, at a share profile and a charge with a per-rule charge
  floor: the conclusion of `RecursiveMarkovChain.ofVertexLaw_pricedLaw`.

## Modeling decisions

* The priced law is `CountableSkeleton.IsSolvedCharge.pricedLaw` at the solved charge given by
  `CountableSkeleton.isSolvedCharge_chargedLfp_of_hasChargeFloor` at the charge floor
  `CountableSkeleton.HasPerRuleChargeFloor.hasChargeFloor_of_finite`, the same term as in the
  finite-vertex finishing statement.

## Scope

* Finitely many vertices are assumed; on infinitely many vertices the statement is
  `RecursiveMarkovChain.ofVertexLaw_pricedLaw` under a charge floor.
* No run of the recursive program is treated here.

## Tags

recursive Markov chain, vertex skeleton, vertex law, priced law, per-rule charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-- **The priced law is the vertex law of a chain, on finitely many vertices under a per-rule charge
floor**: on a productive vertex skeleton, at a share profile `sp` and a charge with a per-rule
charge floor, the chain read from the law priced at the solved charge `Γ̄_sp` has the routines,
kinds, inlets and return vertices of `𝔠`, the pricing output as its row at every ordinary vertex,
the vertex skeleton of `𝔠`, and the priced law as its vertex law. -/
theorem ofVertexLaw_pricedLaw_of_hasPerRuleChargeFloor [Finite V]
    (hP : 𝔠.vertexSkeleton.Productive) {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hfl : 𝔠.vertexSkeleton.HasPerRuleChargeFloor γ)
    {sp : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0∞}
    (hsp : 𝔠.vertexSkeleton.IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp
      hfl.hasChargeFloor_of_finite
    (𝔠.ofVertexLaw h.pricedLaw).routine = 𝔠.routine ∧
    (𝔠.ofVertexLaw h.pricedLaw).kind = 𝔠.kind ∧
    (𝔠.ofVertexLaw h.pricedLaw).inlet = 𝔠.inlet ∧
    (𝔠.ofVertexLaw h.pricedLaw).returnVertex = 𝔠.returnVertex ∧
    (∀ v, 𝔠.kind v = .ordinary → ∀ p : 𝔠.vertexSkeleton.Production v,
      (𝔠.ofVertexLaw h.pricedLaw).transition v p.1 =
        𝔠.vertexSkeleton.pricingOutput γ sp (𝔠.vertexSkeleton.chargedLfp γ sp) v p) ∧
    (𝔠.ofVertexLaw h.pricedLaw).vertexSkeleton = 𝔠.vertexSkeleton ∧
    (𝔠.ofVertexLaw h.pricedLaw).vertexLaw ≍ h.pricedLaw :=
  ofVertexLaw_pricedLaw hP hfl.hasChargeFloor_of_finite hsp

end RecursiveMarkovChain

end PricedGrammars

end
