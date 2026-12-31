/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.Chart
import Mathlib.Algebra.Order.Star.Real

/-!
# A witness: `ℓ∞` spectral radius zero with an infinite expected charge

Two rules `R` and `S`: `R → ⟨S⟩^{2^k}` (`k ≥ 0`) and `S → a_k` (`k ≥ 0`, terminal), with the law
`2^{−(k+1)}` at both rules, at the unit charge (a floor, bounded above). The mean of `R` is
`M(R, S) = Σ_k 2^{−(k+1)}·2^k = ∞`, every other mean entry is `0`, so `M^2 = 0` and the `ℓ∞`
spectral radius `inf_n ‖M^{n+1}‖_∞^{1/(n+1)}` is `0`; yet the expected charge at `R` is infinite.
So `ρ_∞(M_Q) < 1` alone does not make the expected charge bounded: the mean matrix must also be
bounded (`‖M_Q‖_∞ = ∞` here), and the law is the output of no share profile.

## Main definitions

* `CountableSkeleton.BoundedChargeChartWitness.burstSkeleton` — the two-rule skeleton.
* `CountableSkeleton.BoundedChargeChartWitness.burstLaw` — the law `2^{−(k+1)}` at both rules.

## Main results

* `CountableSkeleton.BoundedChargeChartWitness.meanMatrix_burstLaw_true_false` — `M(R, S) = ∞`.
* `CountableSkeleton.BoundedChargeChartWitness.meanMatrix_burstLaw_sq` — `M^2 = 0`.
* `CountableSkeleton.BoundedChargeChartWitness.linftySpectralRadius_meanMatrix_burstLaw` —
  `ρ_∞(M) = 0`; `CountableSkeleton.BoundedChargeChartWitness.linftyNorm_meanMatrix_burstLaw` —
  `‖M‖_∞ = ∞`.
* `CountableSkeleton.BoundedChargeChartWitness.expectedCharge_burstLaw_true` — the expected
  charge at `R` is `∞`.
* `CountableSkeleton.BoundedChargeChartWitness.burstLaw_rows_not_mem_image_chart` — the law is the
  output of no share profile at the unit charge.

## Modeling decisions

* The rule `R` is `true` and `S` is `false`; production `k` of `R` has `2^k` references to
  `S`, and every production of `S` is terminal.

## Scope

* A single witness at the unit charge; it shows that the boundedness of the mean matrix is needed
  beside `ρ_∞ < 1`
  (`CountableSkeleton.BoundedChargeChartWitness.linftySpectralRadius_meanMatrix_burstLaw`,
  `CountableSkeleton.BoundedChargeChartWitness.expectedCharge_burstLaw_true`).

## Tags

witness, countable skeleton, infinite mean, `ℓ∞` spectral radius, bounded expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundedChargeChartWitness

/-- **The two-rule skeleton** `R → ⟨S⟩^{2^k}`, `S → a_k` (`k ≥ 0`): `R` is `true`, `S` is
`false`. -/
abbrev burstSkeleton : CountableSkeleton Bool where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R k := if R then Finsupp.single false (2 ^ k) else 0

/-- **The law** `2^{−(k+1)}` at both rules. -/
def burstLaw : burstSkeleton.ProperLaw where
  productionLaw _ := ⟨fun (k : ℕ) => 2⁻¹ ^ (k + 1), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

theorem burstLaw_rows (R : Bool) (k : ℕ) : burstLaw.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- The two-rule skeleton `R → ⟨S⟩^{2^k}`, `S → a_k` is productive. -/
theorem productive_burstSkeleton : burstSkeleton.Productive := by
  have hS : burstSkeleton.IsProductive false := .step (0 : ℕ) fun _ h => (h rfl).elim
  intro R
  cases R
  · exact hS
  · refine .step (0 : ℕ) fun S h => ?_
    have : S = false := by
      by_contra hne
      exact h (by simp [Ne.symm hne])
    exact this ▸ hS

/-- The law `2^{−(k+1)}` at both rules of the two-rule skeleton `burstSkeleton` is strictly
positive. -/
theorem isPositiveLaw_burstLaw : IsPositiveLaw burstLaw :=
  fun _ (k : ℕ) => ENNReal.pow_pos (by norm_num) (k + 1)

/-- **The mean of `R` in `S` is infinite.** Here, on the two-rule skeleton `burstSkeleton`, the law
is `2^{−(k+1)}` at both rules. -/
theorem meanMatrix_burstLaw_true_false : burstSkeleton.meanMatrix burstLaw.rows true false = ⊤ := by
  rw [meanMatrix_apply]
  have h : ∀ k : burstSkeleton.Production true,
      burstLaw.rows true k * (burstSkeleton.mult true k false : ℝ≥0∞) = 2⁻¹ := fun (k : ℕ) => by
    rw [burstLaw_rows]
    simp only [if_true, Finsupp.single_eq_same, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, mul_assoc, mul_comm, mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  rw [tsum_congr h, ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)]

/-- Every other mean entry, beside the one from `R` to `S`, is zero. Here, on the two-rule skeleton
`burstSkeleton`, the law is `2^{−(k+1)}` at both rules. -/
theorem meanMatrix_burstLaw_eq_zero {R S : Bool} (h : R = false ∨ S = true) :
    burstSkeleton.meanMatrix burstLaw.rows R S = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.mpr fun (k : ℕ) => ?_
  rcases h with rfl | rfl
  · simp [burstSkeleton]
  · cases R <;> simp [burstSkeleton]

/-- **The square of the mean matrix is zero.** Here, on the two-rule skeleton `burstSkeleton`, the
law is `2^{−(k+1)}` at both rules. -/
theorem meanMatrix_burstLaw_sq : burstSkeleton.meanMatrix burstLaw.rows ^ 2 = 0 := by
  refine NonnegKernel.ext fun R T => ?_
  rw [pow_two]
  change ∑' S, burstSkeleton.meanMatrix burstLaw.rows R S * burstSkeleton.meanMatrix burstLaw.rows S
      T = 0
  refine ENNReal.tsum_eq_zero.mpr fun S => ?_
  cases S
  · rw [meanMatrix_burstLaw_eq_zero (Or.inl rfl), mul_zero]
  · rw [meanMatrix_burstLaw_eq_zero (Or.inr rfl), zero_mul]

/-- **The `ℓ∞` spectral radius of the mean matrix is zero.** Here, on the two-rule skeleton
`burstSkeleton`, the law is `2^{−(k+1)}` at both rules. -/
theorem linftySpectralRadius_meanMatrix_burstLaw :
    (burstSkeleton.meanMatrix burstLaw.rows).linftySpectralRadius = 0 := by
  refine le_antisymm ?_ zero_le
  refine (NonnegKernel.linftySpectralRadius_le _ 1).trans_eq ?_
  rw [show (1 : ℕ) + 1 = 2 from rfl, meanMatrix_burstLaw_sq]
  have h0 : NonnegKernel.linftyNorm (0 : NonnegKernel Bool) = 0 := by
    simp [NonnegKernel.linftyNorm]
  rw [h0]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

/-- **The mean matrix is unbounded**: `‖M‖_∞ = ∞`. Here, on the two-rule skeleton `burstSkeleton`,
the law is `2^{−(k+1)}` at both rules. -/
theorem linftyNorm_meanMatrix_burstLaw :
    (burstSkeleton.meanMatrix burstLaw.rows).linftyNorm = ⊤ :=
  top_le_iff.mp (meanMatrix_burstLaw_true_false ▸ NonnegKernel.apply_le_linftyNorm _ true false)

/-- **The expected charge at `R` is infinite** at the unit charge. Here, on the two-rule skeleton
`burstSkeleton`, the law is `2^{−(k+1)}` at both rules. -/
theorem expectedCharge_burstLaw_true :
    burstSkeleton.expectedCharge burstSkeleton.unitCharge burstLaw.rows true = ⊤ := by
  refine top_le_iff.mp ?_
  have hpos := expectedCharge_pos (isPositiveCharge_unitCharge (G := burstSkeleton)) burstLaw
      false
  calc ⊤ = burstSkeleton.meanMatrix burstLaw.rows true false *
        burstSkeleton.expectedCharge burstSkeleton.unitCharge burstLaw.rows false := by
          rw [meanMatrix_burstLaw_true_false, ENNReal.top_mul hpos.ne']
    _ ≤ (burstSkeleton.meanMatrix burstLaw.rows •
        burstSkeleton.expectedCharge burstSkeleton.unitCharge burstLaw.rows) true := by
          rw [NonnegKernel.smul_apply]
          exact ENNReal.le_tsum (f := fun S => burstSkeleton.meanMatrix burstLaw.rows true S *
            burstSkeleton.expectedCharge burstSkeleton.unitCharge burstLaw.rows S) false
    _ ≤ burstSkeleton.expectedCharge burstSkeleton.unitCharge burstLaw.rows true := by
          conv_rhs => rw [expectedCharge_eq burstSkeleton.unitCharge burstLaw.rows]
          exact le_add_self

/-- **The law is the output of no share profile** at the unit charge (a floor, bounded above),
though its mean matrix has `ℓ∞` spectral radius `0`. Here, on the two-rule skeleton `burstSkeleton`,
the law is `2^{−(k+1)}` at both rules. -/
theorem burstLaw_rows_not_mem_image_chart :
    burstLaw.rows ∉ burstSkeleton.chart burstSkeleton.unitCharge '' {m |
        burstSkeleton.IsShareProfile m} := by
  rw [image_chart productive_burstSkeleton (γ := burstSkeleton.unitCharge) ⟨1, one_pos, fun _ _
      => le_rfl⟩]
  rintro ⟨Q, hQ, hQr⟩
  rw [ProperLaw.rows_injective hQr] at hQ
  exact hQ.2 true expectedCharge_burstLaw_true

end BoundedChargeChartWitness

end CountableSkeleton

end PricedGrammars

end
