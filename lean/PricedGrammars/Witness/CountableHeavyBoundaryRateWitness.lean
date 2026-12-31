/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableFiniteSizeRateOneWitness
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The binary walk with a boundary rule: the heavy boundary row at global rate one

The binary walk with a boundary rule (`PricedGrammars.CountableSkeleton.FiniteSizeRateOneWitness`)
has interior rules `R_n → ⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | a` at `(1/2, 1/8, 3/8)` and the
boundary rule `R_0 → a | ⟨R_1⟩` at `(1 − β, β)`. At `β = 1/10` the law has global rate one,
attained, at finite expected size `7/4`. This module reads the heavy boundary row `β = 1/2`: its
local and global rates are one as well, so both boundary rows sit at the same least share scale over
floored charges, one; at `β = 1/2` that least share scale is not attained and the expected size is
infinite. At global rate one the boundary row decides between finite and infinite expected size.
Below share scale one neither law has a dial vector at a floored charge.

## Main results

* `CountableSkeleton.FiniteSizeRateOneWitness.meanMatrix_smul_twoPow_heavyBoundaryLaw` — the
  vector `n ↦ 2^n` is fixed by the mean matrix of `Q_{1/2}`.
* `CountableSkeleton.FiniteSizeRateOneWitness.globalRate_heavyBoundaryLaw`,
  `CountableSkeleton.FiniteSizeRateOneWitness.localRate_heavyBoundaryLaw` — under `Q_{1/2}` the
  global and local rates are one at every rule.
* `CountableSkeleton.FiniteSizeRateOneWitness.not_isGlobalRateAttained_heavyBoundaryLaw` — the
  global rate of `Q_{1/2}` is not attained at any rule.
* `CountableSkeleton.FiniteSizeRateOneWitness.leastShareScale_flooredChargeClass_heavyBoundaryLaw`
  — the least share scale over floored charges of `Q_{1/2}` is one and is not attained.
* `CountableSkeleton.FiniteSizeRateOneWitness.not_isDialVector_of_lt_one` — below share scale one
  neither `Q_{1/10}` nor `Q_{1/2}` has a dial vector at a floored charge.

## Modeling decisions

* The laws are the ones of `PricedGrammars.CountableSkeleton.FiniteSizeRateOneWitness`: rows read
  in `[0, ∞]`,
  nothing priced. The upper bound on the global rate is the fixed vector `2^n`, which bounds the
  generation means `(M^k 𝟙)(R_n)` by `2^n` uniformly in `k`; the lower bound on the local rate
  counts the interior up-down paths, as for `Q_{1/10}`.

## Scope

* A witness: one skeleton, two boundary rows. The expected size at `β = 1/2` is infinite at
  `R_0` (`CountableSkeleton.FiniteSizeRateOneWitness.expectedSize_heavyBoundaryLaw_zero`); its
  first-return mass and block series at `R_0` are not computed.

## Tags

witness, countable skeleton, walk, boundary, global rate, least share scale, attained
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteSizeRateOneWitness

/-- **The vector `n ↦ 2^n` is fixed by the mean matrix of `Q_{1/2}`**:
`(M 2^·)(R_0) = 2/2` and `(M 2^·)(R_{n+1}) = 2^n + 2^{n+2}/4`. -/
theorem meanMatrix_smul_twoPow_heavyBoundaryLaw :
    binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows • (fun n : ℕ => (2 : ℝ≥0∞) ^ n) =
      fun n => 2 ^ n := by
  funext n
  rcases n with _ | n
  · rw [heavyBoundaryLaw, meanMatrix_smul_apply_zero, pow_one, pow_zero,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [heavyBoundaryLaw, meanMatrix_smul_apply_succ]
    have h4 : ENNReal.ofReal (1 / 4) * (2 : ℝ≥0∞) ^ 2 = 1 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [pow_add, ← mul_assoc, mul_comm (ENNReal.ofReal (1 / 4)), mul_assoc, h4, mul_one,
      pow_succ, mul_two]

/-- The generation means of `Q_{1/2}` are at most `2^n` at `R_n`, uniformly in the generation. -/
theorem pow_smul_one_heavyBoundaryLaw_le (k : ℕ) :
    binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows ^ k • (fun _ : ℕ => (1 : ℝ≥0∞)) ≤
      fun n => 2 ^ n := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero, one_smul]
    exact one_le_pow₀ (by norm_num)
  | succ k ih =>
    rw [(pow_succ_smul _ k _).2]
    exact (smul_mono_right _ ih).trans (le_of_eq meanMatrix_smul_twoPow_heavyBoundaryLaw)

/-- **The global rate of `Q_{1/2}` is at most one**: the generation means are bounded at every
rule. -/
theorem globalRate_heavyBoundaryLaw_le (R : ℕ) :
    binaryBoundaryWalk.globalRate heavyBoundaryLaw.rows R ≤ 1 := by
  have hrad : 1 ≤ PowerSeries.radiusENNReal
      (rowSumSeries (binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows) R) := by
    refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
    refine PowerSeries.le_radiusENNReal_of_evalENNReal_ne_top ?_
    rw [PowerSeries.evalENNReal_apply]
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2 : ℝ≥0∞) ^ R * z ^ n) ?_
      (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hz).ne')
    · rw [coeff_rowSumSeries]
      exact mul_le_mul' (pow_smul_one_heavyBoundaryLaw_le n R) le_rfl
  rw [PowerSeries.radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.one_le_inv] at hrad
  rw [globalRate_eq]
  exact hrad

theorem isIrreducible_meanMatrix_heavyBoundaryLaw :
    (binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows).IsIrreducible :=
  isIrreducible_meanMatrix (by norm_num)

/-- **The local rate of `Q_{1/2}` is at least one**: the interior up-down paths of length `2k`
return with mass at least `C(2k, k)·4^{−k}`. -/
theorem one_le_localRate_heavyBoundaryLaw (R : ℕ) :
    1 ≤ binaryBoundaryWalk.localRate heavyBoundaryLaw.rows R := by
  have he : Function.Injective fun j : ℕ => j + 1 := fun a b h => by simpa using h
  have h := mul_le_convergenceNorm_sq isIrreducible_meanMatrix_heavyBoundaryLaw
    (c := ENNReal.ofReal (1 / 4)) (fun k => ⟨_, by
      have := choose_mul_pow_le_pow_apply he
        (K := binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows)
        (a := ENNReal.ofReal (1 / 4)) (b := 1)
        (fun j => by
          rw [heavyBoundaryLaw, meanMatrix_apply_succ, if_neg (by omega), if_pos rfl, zero_add])
        (fun j => by
          rw [heavyBoundaryLaw, meanMatrix_apply_succ, if_pos rfl, if_neg (by omega), add_zero])
        (2 * k) 0 k
      rwa [one_pow, mul_one] at this⟩) R
  rw [show (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h
  rw [localRate_eq]
  by_contra hlt
  rw [not_le] at hlt
  have : convergenceNorm (binaryBoundaryWalk.meanMatrix heavyBoundaryLaw.rows) R ^ 2 < 1 :=
    pow_lt_one₀ zero_le hlt two_ne_zero
  exact absurd h (not_le.2 this)

/-- **The global rate of `Q_{1/2}` is one** at every rule. -/
theorem globalRate_heavyBoundaryLaw (R : ℕ) :
    binaryBoundaryWalk.globalRate heavyBoundaryLaw.rows R = 1 :=
  le_antisymm (globalRate_heavyBoundaryLaw_le R)
    ((one_le_localRate_heavyBoundaryLaw R).trans (convergenceNorm_le_rowGrowthRate _ R))

/-- **The local rate of `Q_{1/2}` is one** at every rule. -/
theorem localRate_heavyBoundaryLaw (R : ℕ) :
    binaryBoundaryWalk.localRate heavyBoundaryLaw.rows R = 1 :=
  le_antisymm ((convergenceNorm_le_rowGrowthRate _ R).trans (globalRate_heavyBoundaryLaw_le R))
    (one_le_localRate_heavyBoundaryLaw R)

/-- **The global rate of `Q_{1/2}` is not attained** at any rule: `Σ_k (M^k 𝟙)(R)` is the
expected size, infinite at every rule. -/
theorem not_isGlobalRateAttained_heavyBoundaryLaw (R : ℕ) :
    ¬ binaryBoundaryWalk.IsGlobalRateAttained heavyBoundaryLaw.rows R := by
  rw [isGlobalRateAttained_iff, isRowGrowthRateAttained_iff, ← globalRate_eq,
    globalRate_heavyBoundaryLaw, inv_one, ← potential_one_eq_evalENNReal_rowSumSeries]
  intro h
  exact (expectedSize_ne_top_iff_of_isIrreducible isIrreducible_meanMatrix_heavyBoundaryLaw R 0).1
    h expectedSize_heavyBoundaryLaw_zero

/-- **The least share scale over floored charges of `Q_{1/2}` is one, and it is not attained.** -/
theorem leastShareScale_flooredChargeClass_heavyBoundaryLaw :
    binaryBoundaryWalk.leastShareScale binaryBoundaryWalk.flooredChargeClass
        heavyBoundaryLaw.rows = 1 ∧
      ¬ binaryBoundaryWalk.IsLeastShareScaleAttained binaryBoundaryWalk.flooredChargeClass
        heavyBoundaryLaw.rows := by
  refine ⟨by rw [leastShareScale_flooredChargeClass_eq_globalRate
      hasFiniteProductions_binaryBoundaryWalk
    heavyBoundaryLaw isIrreducible_meanMatrix_heavyBoundaryLaw 0, globalRate_heavyBoundaryLaw],
    ?_⟩
  rw [isLeastShareScaleAttained_flooredChargeClass_iff hasFiniteProductions_binaryBoundaryWalk
    heavyBoundaryLaw isIrreducible_meanMatrix_heavyBoundaryLaw (o := 0)
    (by rw [globalRate_heavyBoundaryLaw]; exact ENNReal.one_ne_top)]
  exact not_isGlobalRateAttained_heavyBoundaryLaw 0

/-- **Below share scale one there is no dial vector at a floored charge**, for either boundary
row `β ∈ {1/10, 1/2}`: the least share scale over floored charges is one for both. -/
theorem not_isDialVector_of_lt_one {β : ℝ} (hβ : β = 1 / 10 ∨ β = 1 / 2) {h0 : 0 ≤ β}
    {h1 : β ≤ 1} {s : ℝ≥0∞} (hs0 : 0 < s) (hs1 : s < 1) {γ : ∀ R, binaryBoundaryWalk.Production R →
      ℝ≥0} {y : ℕ → ℝ≥0∞} (hC : binaryBoundaryWalk.flooredChargeClass γ y) :
    ¬ binaryBoundaryWalk.IsDialVector γ (lawAt β h0 h1).rows s y := by
  intro hy
  have hle := leastShareScale_le hs0 (hs1.trans ENNReal.one_lt_top).ne hC hy
  have h1' : binaryBoundaryWalk.leastShareScale binaryBoundaryWalk.flooredChargeClass
      (lawAt β h0 h1).rows = 1 := by
    rcases hβ with rfl | rfl
    · exact leastShareScale_flooredChargeClass_law.1
    · exact leastShareScale_flooredChargeClass_heavyBoundaryLaw.1
  rw [h1'] at hle
  exact absurd hs1 (not_lt.2 hle)

end FiniteSizeRateOneWitness

end CountableSkeleton

end PricedGrammars
