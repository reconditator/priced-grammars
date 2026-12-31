/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Witness.CountablePhantomShareWitness
import Mathlib.Algebra.Order.Ring.Star

/-!
# The rescaled rule truncation misses the solved charge at a productive rule

On the two rules `R → a | ⟨D⟩`, `D → ⟨D⟩` (`PhantomShareWitness.phantomSkeleton`) at the unit charge
(a charge floor) and the share profile `(1/2, 1/2)` at `R`, the rule `R` is productive and `D` is
not, so the skeleton is not productive. For every indexing of the rules and at every level the
production `⟨D⟩` is not kept by the rule truncation, the kept share scale at `R` is `1/2`, the
rescaled shares at `R` are `(1, 0)`, and the rescaled cut is `1` at `R`; the least fixed point is
`2` at `R`. So the convergence of the rescaled rule truncation to the least fixed point, proved on a
productive skeleton under a charge floor at a share profile
(`CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept`,
`CountableSkeleton.tendsto_chargedLfp_truncationRestriction`), fails here at a productive rule of a
skeleton that is not productive: productivity of the rule does not replace productivity of the
skeleton.

## Main results

* `CountableSkeleton.RuleTruncationPhantomWitness.chargedLfp_rescaled_truncationKept_false` —
  the rescaled cut is `1` at `R`, at every indexing and every level.
* `CountableSkeleton.RuleTruncationPhantomWitness.witness_phantomSkeleton_not_tendsto_rescaled` —
  every hypothesis of the convergence except the productive skeleton holds, `R` is productive,
  and the rescaled cut does not converge to the least fixed point at `R`.
* `CountableSkeleton.RuleTruncationPhantomWitness.not_tendsto_chargedLfp_truncationRestriction` —
  nor does the least fixed point of the truncation restriction, along the levels at which `R` is
  productive within the first `N` rules.

## Modeling decisions

* The grammar, its charge and its shares are those of
  `PricedGrammars.Witness.CountablePhantomShareWitness` (`R` is `false`, `D` is `true`; at `R` the
  production `false` is `a` and `true` is `⟨D⟩`).

## Scope

This module is a witness: one hand-built skeleton, not productive; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, rule truncation, phantom production
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleTruncationPhantomWitness

open PhantomShareWitness

/-- At every indexing and level the production `a` of `R` is kept by the rule truncation. Here the
grammar has the two rules `R → a | ⟨D⟩` and `D → ⟨D⟩`. -/
theorem false_mem_truncationKept (e : Bool → ℕ) (N : ℕ) :
    (false : phantomSkeleton.Production false) ∈ phantomSkeleton.truncationKept e N false := by
  intro S hS
  simp at hS

/-- At every indexing and level `N` the production `⟨D⟩` of `R` is not kept by the rule truncation:
`D` is never productive within the first `N` rules. Here the grammar has the two rules `R → a | ⟨D⟩`
and `D → ⟨D⟩`. -/
theorem true_not_mem_truncationKept (e : Bool → ℕ) (N : ℕ) :
    (true : phantomSkeleton.Production false) ∉ phantomSkeleton.truncationKept e N false := by
  intro h
  exact not_isProductive_true (h true (by simp)).isProductive

/-- **The rescaled cut is `1` at `R`**, at every indexing and every level. Here the grammar has the
two rules `R → a | ⟨D⟩` and `D → ⟨D⟩`, the charge is the unit charge and the shares are `(1/2, 1/2)`
at `R` and `1` at `D`. -/
theorem chargedLfp_rescaled_truncationKept_false (e : Bool → ℕ) (N : ℕ) :
    phantomSkeleton.chargedLfp phantomSkeleton.unitCharge
      (fun R p => phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N) R p /
        phantomSkeleton.shareScale
          (phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N)) R)
      false = 1 := by
  set A := phantomSkeleton.truncationKept e N
  have hk0 : phantomSkeleton.keptShares halfShares A false false = 2⁻¹ := by
    rw [keptShares_apply, Set.indicator_of_mem (false_mem_truncationKept e N)]
    rfl
  have hk1 : phantomSkeleton.keptShares halfShares A false true = 0 := by
    rw [keptShares_apply, Set.indicator_of_notMem (true_not_mem_truncationKept e N)]
  have hs : phantomSkeleton.shareScale (phantomSkeleton.keptShares halfShares A) false = 2⁻¹ := by
    rw [shareScale_apply, tsum_false, hk0, hk1, add_zero]
  have hfix := congrFun (chargedPhiAtShares_chargedLfp phantomSkeleton.unitCharge
    (fun R p => phantomSkeleton.keptShares halfShares A R p /
      phantomSkeleton.shareScale (phantomSkeleton.keptShares halfShares A) R)) false
  rw [← hfix, chargedPhiAtShares_apply, tsum_false, prodCharge_false_false, hk0, hk1, hs]
  rw [ENNReal.div_self (by simp) (by simp)]
  simp

/-- **The witness: a productive skeleton is needed at a productive rule.** On `R → a | ⟨D⟩`,
`D → ⟨D⟩` at the unit charge (a charge floor) and the share profile `(1/2, 1/2)`: the skeleton is
not productive, `R` is productive, and for every indexing the rescaled cut at the kept productions
of the rule truncation is `1` at `R` at every level while the least fixed point is `2` there, so
it does not converge to the least fixed point. -/
theorem witness_phantomSkeleton_not_tendsto_rescaled :
    ¬ phantomSkeleton.Productive ∧ phantomSkeleton.IsProductive false ∧
      phantomSkeleton.HasChargeFloor phantomSkeleton.unitCharge ∧
      phantomSkeleton.IsShareProfile halfShares ∧
      phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false = 2 ∧
      ∀ e : Bool → ℕ, ¬ Tendsto (fun N => phantomSkeleton.chargedLfp phantomSkeleton.unitCharge
        (fun R p => phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N) R p /
          phantomSkeleton.shareScale
            (phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N)) R)
        false) atTop (𝓝 (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false))
      := by
  have h2 : phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false = 2 := by
    rw [chargedLfp_eq]
    rfl
  refine ⟨fun h => not_isProductive_true (h true), .step false fun S hS => by simp at hS,
    hasChargeFloor_unitCharge, isShareProfile_halfShares, h2, fun e h => ?_⟩
  simp only [chargedLfp_rescaled_truncationKept_false, h2] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at this

/-- **Nor does the truncation restriction converge at `R`**: for every indexing, along the levels at
which `R` is productive within the first `N` rules, the least fixed point of the truncation
restriction at the rescaled kept shares is `1` at `R`, not tending to the least fixed point `2`.
Here the grammar has the two rules `R → a | ⟨D⟩` and `D → ⟨D⟩`, the charge is the unit charge and
the shares are `(1/2, 1/2)` at `R` and `1` at `D`. -/
theorem not_tendsto_chargedLfp_truncationRestriction (e : Bool → ℕ) :
    ¬ Tendsto (fun N : {N : ℕ // phantomSkeleton.IsProductiveWithin e N false} =>
        (phantomSkeleton.truncationRestriction e N.1).chargedLfp
          (fun R p ↦ phantomSkeleton.unitCharge R.1 p.1)
          (fun R p ↦ halfShares R.1 p.1 / phantomSkeleton.shareScale
            (phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N.1)) R.1)
          ⟨false, N.2⟩) atTop
      (𝓝 (phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false)) := by
  intro h
  have hne : Nonempty {N : ℕ // phantomSkeleton.IsProductiveWithin e N false} :=
    ⟨⟨e false, .step le_rfl false fun S hS => by simp at hS⟩⟩
  have hval : ∀ N : {N : ℕ // phantomSkeleton.IsProductiveWithin e N false},
      (phantomSkeleton.truncationRestriction e N.1).chargedLfp
          (fun R p ↦ phantomSkeleton.unitCharge R.1 p.1)
          (fun R p ↦ halfShares R.1 p.1 / phantomSkeleton.shareScale
            (phantomSkeleton.keptShares halfShares (phantomSkeleton.truncationKept e N.1)) R.1)
          ⟨false, N.2⟩ = 1 := fun N => by
    rw [chargedLfp_truncationRestriction]
    exact chargedLfp_rescaled_truncationKept_false e N.1
  simp only [hval, chargedLfp_eq] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  norm_num [phantomFixedPoint] at this

end RuleTruncationPhantomWitness

end CountableSkeleton

end PricedGrammars
