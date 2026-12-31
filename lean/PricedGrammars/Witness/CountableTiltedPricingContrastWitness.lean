/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTiltedPricingHarmonicWitness
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Pricing at the tilted rows is not the charged operator: a solution that is no fixed point

On the one-rule countable skeleton `o → ⟨o⟩⟨o⟩ | a`
(`CountableSkeleton.InlinedSizeTailWitness.branchHalt`) at the unit charge, with shares `σ` on
`⟨o⟩⟨o⟩` and `1 − σ` on `a` (`CountableSkeleton.TiltedPricingWitness.tiltedShares`), the charged
operator `CountableSkeleton.chargedPhiAtShares` is the weighted harmonic mean of the production
charges `1 + Σ_S c_p(S)·y(S)` of the productions, each at least one; with shares of total one
it is at least one at every vector. At `x = 9/10` and `σ = 1/5` both solutions `L` of the tilted
pricing equation (`CountableSkeleton.TiltedPricingWitness.IsSolution`) lie below one, so neither is
a fixed point of the charged operator at those shares: the two equations share the weighted harmonic
mean and differ in the values it averages.

## Main results

* `CountableSkeleton.TiltedPricingWitness.one_le_chargedPhiAtShares` — `0 ≤ σ ≤ 1`: the charged
  operator at the shares `(σ, 1 − σ)` and the unit charge is at least one at every vector.
* `CountableSkeleton.TiltedPricingWitness.chargedPhiAtShares_ne_of_isSolution` — every solution
  `L` of the tilted pricing equation at `σ = 1/5`, `x = 9/10` is not a fixed point of the charged
  operator at those shares: `Φ(L) ≠ L`.

## Modeling decisions

* The shares are read at the one rule as `fun _ => tiltedShares σ`; the vector is the constant
  `ENNReal.ofReal L`.

## Scope

* A witness: one grammar, the unit charge, one share and one `x` for the non-equality; the lower
  bound by one holds at every share in `[0, 1]`.

## Tags

witness, charge tilt, charged operator, harmonic mean, fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars.CountableSkeleton.TiltedPricingWitness

open InlinedSizeTailWitness

/-- **The charged operator at the unit charge is at least one** on `o → ⟨o⟩⟨o⟩ | a` at the shares
`(σ, 1 − σ)`, `0 ≤ σ ≤ 1`, at every vector. -/
theorem one_le_chargedPhiAtShares {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (y : Unit → ℝ≥0∞) :
    1 ≤ branchHalt.chargedPhiAtShares branchHalt.unitCharge (fun _ => tiltedShares σ) y () := by
  refine le_chargedPhiAtShares_of_forall_le _ ?_ fun p => ?_
  · change ∑' p, tiltedShares σ p ≤ 1
    rw [tsum_fintype]
    change ∑ p : Fin 2, tiltedShares σ p ≤ 1
    rw [Fin.sum_univ_two, tiltedShares, tiltedShares]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add hσ0 (by linarith)]
    simp
  · rw [prodCharge]
    simp only [unitCharge, ENNReal.coe_one]
    exact le_self_add

/-- **A solution of pricing at the tilted rows is not a fixed point of the charged operator**: on
`o → ⟨o⟩⟨o⟩ | a` at `σ = 1/5` and `x = 9/10`, every solution `L` of the tilted pricing equation has
`Φ(L) ≠ L` for the charged operator at the shares `(1/5, 4/5)` and the unit charge. -/
theorem chargedPhiAtShares_ne_of_isSolution {L : ℝ} (h : IsSolution (1 / 5) (9 / 10) L) :
    branchHalt.chargedPhiAtShares branchHalt.unitCharge (fun _ => tiltedShares (1 / 5))
      (fun _ => ENNReal.ofReal L) () ≠ ENNReal.ofReal L := by
  have hL1 : L < 1 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 / 100 by norm_num)
    have hs0 := Real.sqrt_nonneg (17 / 100 : ℝ)
    have hlt : Real.sqrt (17 / 100) < 7 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rcases solution_iff_one_fifth.1 h with rfl | rfl
    · rw [div_lt_one (by norm_num)]; linarith
    · rw [div_lt_one (by norm_num)]; linarith
  intro heq
  have h1 := one_le_chargedPhiAtShares (σ := 1 / 5) (by norm_num) (by norm_num)
    (fun _ => ENNReal.ofReal L)
  rw [heq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff h.1.le] at h1
  linarith

end PricedGrammars.CountableSkeleton.TiltedPricingWitness

end
