/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawFamily
public import PricedGrammars.Witness.CountableOscillatingTailWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LocalSurvival

/-!
# The oscillating tail: finishing at infinite expected size, R-positive, cell 3

The irreducible law of `PricedGrammars.Witness.CountableOscillatingTailWitness`
(`R_0 → ⟨R_1⟩⟨R_1⟩ | ⟨R_1⟩ | a` at `(1/4, 1/2, 1/4)`, `R_n → ⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at
`(p_n − rt_n, rt_n, 1 − p_n)`, `p_n = Tl_{n+1}/Tl_n`, `rt_n = 2^{−(n+3)}`). The tail `Tl` decreases
strictly, so the law is strictly positive. Cut at `R_0`, the climb has means `Π_{j<k} mean_j`,
between `1/(k+1)` and `2·Tl_k`: they tend to zero, so no block at `R_0` is infinite, and with
first-return mass at most `1/4` the law finishes; their sum diverges, so the expected size is
infinite at every rule. The row sums of the mean matrix are at most one, so the global rate is one,
and not attained (cell 3). The first-return series at `R_0` has coefficients `Π_{j<n} mean_j·rt_n`
at `n + 1` for `n ≥ 1` (zero at `n = 0`): at most `2^{−(n+3)}`, so it is finite below `2`, and at
least `2^{−(n+3)}/(n+1)`, so it diverges at `2`; it crosses one in `(1, 2)`: the mean matrix is
R-positive and the local rate lies in `(1/2, 1)`. Finally, every positive finite harmonic vector `a`
of the mean matrix has `a(R_1) = a(R_0)`, and the read-off at `a` and the zero function in place of
the charge is `(1/2, 1/2, 0)` at `R_0` and `(15/16, 1/16, 0)` at `R_1`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.OscillatingTailWitness`.

* `strictAntiOn_tailFun`, `pass_lt_one`, `isPositiveLaw_oscLaw`, `productive_oscillating` — the
  tail decreases strictly; the law is strictly positive; the skeleton is productive.
* `unfinishedMass_oscLaw_zero`, `isFinishing_oscLaw` — no unfinished mass at `{R_0}`; the law
  finishes.
* `expectedSize_oscLaw_eq_top` — infinite expected size at every rule.
* `globalRate_oscLaw`, `not_isGlobalRateAttained_oscLaw`, `isCell3_oscLaw` — global rate one,
  not attained, at every rule; cell 3.
* `coeff_succ_firstReturnSeries_osc`, `evalENNReal_firstReturnSeries_osc_ne_top`,
  `evalENNReal_firstReturnSeries_osc_two` — the first-return series at `R_0`: its coefficients,
  finite below `2`, infinite at `2`.
* `isRPositive_oscLaw`, `localRate_oscLaw_mem` — R-positive at every rule, `1/2 < ρ_loc < 1`.
* `lawFamily_zero_oscLaw_zero`, `lawFamily_zero_oscLaw_one` — the read-off at the zero function
  in place of the charge and a positive finite harmonic vector, at `R_0` and `R_1`.

## Modeling decisions

* Finishing is read at `R_0` through
  `CountableSkeleton.extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one`,
  and the unfinished mass through the taboo row sums
  (`CountableSkeleton.unfinishedMass_singleton_le`).
* The expected size is the last-visit factorisation `CountableSkeleton.expectedSize_eq`;
  R-positivity is the crossing `NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries`.
* The read-off at a vector `a` and the zero function in place of the charge is
  `CountableSkeleton.lawFamily` with `0` in place of the charge: `Q(p|R)·Σ_S c_p(S)a(S)/a(R)`.

## Scope

A witness: one grammar with infinitely many rules, at one law. The local rate is bracketed, not
computed. The logarithmic form `Γ̄^{γ_u,𝔰}_Q(R) = a(R)·ln(1/(𝔰 − 1)) + O(1)` at every rule, the
existence of the harmonic vector `a` it names, and the convergence of the read-off to the values
above are not proved here; nor is the oscillation of the depth tail.

## Tags

witness, countable skeleton, oscillating tail, finishing, expected size, R-positive, cell 3,
read-off
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

/-! ### Strict decrease and positivity -/

/-- **The tail decreases strictly** on `[0, ∞)`: its derivative has the sign of
`(c/5)·cos θ − (1/5)·sin θ − 1 < 0`, `c = π/ln 2 < 23/5`. -/
theorem strictAntiOn_tailFun : StrictAntiOn tailFun (Set.Ici 0) := by
  set c := 2 * π / Real.log 4 with hc
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc5 : c < 23 / 5 := by
    rw [hc, h4, show 2 * π / (2 * Real.log 2) = π / Real.log 2 by field_simp]
    exact pi_div_log_two_lt
  have hc0 : 0 < c := by rw [hc, h4]; positivity
  have hderiv : ∀ x : ℝ, 0 < x + 1 → HasDerivAt tailFun
      ((5⁻¹ * (Real.cos (c * Real.log (x + 1)) * (c * (x + 1)⁻¹)) * (x + 1) -
        (1 + 5⁻¹ * Real.sin (c * Real.log (x + 1)))) / (x + 1) ^ 2) x := by
    intro x hx
    have hlog : HasDerivAt (fun y => Real.log (y + 1)) (x + 1)⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const 1).log hx.ne'
    have hsin := ((hlog.const_mul c).sin).const_mul 5⁻¹
    have hnum := hsin.const_add 1
    have hden : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h := hnum.div hden hx.ne'
    simp only [mul_one] at h
    have hf : tailFun = (fun y => 1 + 5⁻¹ * Real.sin (c * Real.log (y + 1))) / fun y => y + 1 := by
      funext y
      simp only [tailFun, hc, Pi.div_apply, mul_div_right_comm]
    rw [hf]
    exact h
  have hcont : ContinuousOn tailFun (Set.Ici 0) := by
    intro x hx
    exact (hderiv x (by simp at hx; linarith)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont
    (fun x hx => (hderiv x (by rw [interior_Ici] at hx; simp at hx; linarith)).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  have hx1 : 0 < x + 1 := by simp at hx; linarith
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  set θ := c * Real.log (x + 1)
  have hcs : c * Real.cos θ - Real.sin θ < 5 := by
    have hid : (c * Real.cos θ - Real.sin θ) ^ 2 + (c * Real.sin θ + Real.cos θ) ^ 2 =
        c ^ 2 + 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_nonneg (c * Real.sin θ + Real.cos θ)]
  rw [show 5⁻¹ * (Real.cos θ * (c * (x + 1)⁻¹)) * (x + 1) = 5⁻¹ * c * Real.cos θ by
    field_simp]
  linarith

/-- **The pass probability is below one**: the tail decreases strictly. -/
theorem pass_lt_one (n : ℕ) : pass n < 1 := by
  rw [pass, div_lt_one (tail_pos n)]
  exact strictAntiOn_tailFun (Set.mem_Ici.mpr (Nat.cast_nonneg n))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (n + 1))) (by push_cast; linarith)

/-- **The oscillating-tail law is strictly positive.** -/
theorem isPositiveLaw_oscLaw : IsPositiveLaw oscLaw := by
  intro n p
  change 0 < ENNReal.ofReal (oscRow n p)
  rw [ENNReal.ofReal_pos]
  have h1 := one_third_le_pass n
  have h2 := ret_le n
  have h3 := pass_lt_one n
  have h4 := ret_pos n
  unfold oscRow
  split_ifs <;> norm_num <;> linarith

/-- **The oscillating-tail skeleton is productive**: every rule has the terminal production `a`. -/
theorem productive_oscillating : oscillating.Productive := fun n =>
  IsProductive.step (2 : Fin 3) fun S h => by
    exfalso
    apply h
    simp

theorem reach_oscillating (R S : ℕ) : oscillating.Reach R S :=
  ((isIrreducible_meanMatrix_iff isPositiveLaw_oscLaw).1
    isIrreducible_meanMatrix_oscillating R S).to_reflTransGen

/-! ### Finishing -/

/-- **No unfinished mass at `{R_0}`**: the climb means `Π_{j<m} mean_j ≤ 2·Tl_m` tend to zero. Here
the law is the oscillating-tail law. -/
theorem unfinishedMass_oscLaw_zero : oscillating.unfinishedMass oscLaw.rows {0} 0 = 0 := by
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (12 / 5 * (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← mul_zero (12 / 5 : ℝ)]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) zero_le
  refine (unfinishedMass_singleton_le oscLaw 0 m 0).trans ?_
  rw [taboo_pow_smul_one]
  refine ENNReal.ofReal_le_ofReal ((prod_mean_le m).trans ?_)
  have := (tail_mem m).2
  rw [div_eq_mul_one_div] at this
  linarith

/-- **The oscillating-tail law finishes.** -/
theorem isFinishing_oscLaw : oscillating.IsFinishing oscLaw.rows := by
  have h0 : oscillating.extinctionVector oscLaw.rows 0 = 1 :=
    (extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one
      productive_oscillating isPositiveLaw_oscLaw 0).2 ⟨unfinishedMass_oscLaw_zero,
        (firstReturn_le 1 le_rfl).trans (by norm_num)⟩
  exact funext fun R =>
    extinctionVector_eq_one_of_reach isPositiveLaw_oscLaw (reach_oscillating 0 R) h0

/-! ### Infinite expected size and the global rate -/

/-- The block generating function at `R_0` diverges at one: `Σ_k 1/(k+1) = ∞`. Here the law is the
oscillating-tail law. -/
theorem evalENNReal_tabooRowSumSeries_osc_one :
    ((oscillating.meanMatrix oscLaw.rows).tabooRowSumSeries 0).evalENNReal 1 = ⊤ := by
  rw [evalENNReal_apply]
  simp only [one_pow, mul_one, NonnegKernel.coeff_tabooRowSumSeries, taboo_pow_smul_one]
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  simp only [ENNReal.toReal_ofReal (prod_mean_nonneg _)] at hs
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  exact Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => by push_cast; rw [one_div]; exact inv_succ_le_prod_mean k) hs

/-- **The expected size is infinite at every rule.** Here the law is the oscillating-tail law. -/
theorem expectedSize_oscLaw_eq_top (R : ℕ) : oscillating.expectedSize oscLaw.rows R = ⊤ := by
  have h0 : oscillating.expectedSize oscLaw.rows 0 = ⊤ := by
    rw [expectedSize_eq, evalENNReal_tabooRowSumSeries_osc_one]
    exact ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top
      tsub_le_self))
  by_contra hne
  exact ((expectedSize_ne_top_iff_of_isIrreducible isIrreducible_meanMatrix_oscillating R 0).1
    hne) h0

/-- The row sums of the mean matrix are at most one (`1` at `R_0`, `p_n` at `R_n`). Here the law is
the oscillating-tail law. -/
theorem linftyNorm_meanMatrix_osc_le_one :
    (oscillating.meanMatrix oscLaw.rows).linftyNorm ≤ 1 := by
  refine iSup_le fun n => ?_
  simp only [meanMatrix_oscillating_apply]
  rw [ENNReal.tsum_add, tsum_ite_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [oscMean]
  · rw [tsum_eq_single 0 fun S hS => by simp [hS], if_pos ⟨rfl, hn⟩,
      ← ENNReal.ofReal_add (mean_pos n).le (ret_pos n).le]
    refine ENNReal.ofReal_le_one.2 ?_
    simp only [oscMean, if_neg hn]
    linarith [pass_lt_one n]

/-- **The global rate is one at every rule.** Here the law is the oscillating-tail law. -/
theorem globalRate_oscLaw (R : ℕ) : oscillating.globalRate oscLaw.rows R = 1 := by
  set K := oscillating.meanMatrix oscLaw.rows
  have hle : K.rowGrowthRate R ≤ 1 := by
    refine (NonnegKernel.rowGrowthRate_le_boundedSpectralRadius K R).trans ?_
    rw [NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius
      (ne_top_of_le_ne_top ENNReal.one_ne_top linftyNorm_meanMatrix_osc_le_one)]
    exact (NonnegKernel.linftySpectralRadius_le_linftyNorm K).trans
      linftyNorm_meanMatrix_osc_le_one
  have hrow : ∀ n, (K ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) ≤ fun _ : ℕ => (1 : ℝ≥0∞) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      intro i
      rw [pow_succ', mul_smul]
      refine (NonnegKernel.smul_mono_right K ih i).trans ?_
      rw [NonnegKernel.smul_apply]
      simp only [mul_one]
      exact (le_iSup (fun i => ∑' j, K i j) i).trans linftyNorm_meanMatrix_osc_le_one
  rw [globalRate_eq]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hfin : ∀ n, coeff n (K.rowSumSeries R) ≠ ⊤ := fun n => by
    rw [NonnegKernel.coeff_rowSumSeries]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hrow n R)
  have hrad : 1 < radiusENNReal (K.rowSumSeries R) := by
    rw [radiusENNReal, ← NonnegKernel.rowGrowthRate_eq_coeffGrowthRate]
    exact ENNReal.one_lt_inv.2 hlt
  have h := evalENNReal_ne_top_of_lt_radiusENNReal hfin hrad
  rw [← NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries] at h
  exact h (expectedSize_oscLaw_eq_top R)

/-- **The global rate is not attained** at any rule: the expected size is infinite. Here the law is
the oscillating-tail law. -/
theorem not_isGlobalRateAttained_oscLaw (R : ℕ) :
    ¬ oscillating.IsGlobalRateAttained oscLaw.rows R := by
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, ← globalRate_eq,
    globalRate_oscLaw, inv_one, ← NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries,
    not_not]
  exact expectedSize_oscLaw_eq_top R

/-- **Cell 3**: global rate one, not attained, at every rule, and the law finishes. Here the law is
the oscillating-tail law. -/
theorem isCell3_oscLaw : oscillating.IsCell3 oscLaw.rows :=
  ⟨fun R => ⟨globalRate_oscLaw R, not_isGlobalRateAttained_oscLaw R⟩, isFinishing_oscLaw⟩

/-! ### The first-return series and R-positivity -/

/-- **The first-return coefficients at `R_0`**: `Π_{j<n} mean_j·rt_n` at `n + 1` (zero at `n = 0`).
Here the law is the oscillating-tail law. -/
theorem coeff_succ_firstReturnSeries_osc (n : ℕ) :
    coeff (n + 1) ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) =
      ENNReal.ofReal (∏ j ∈ range n, oscMean j) *
        if n = 0 then 0 else ENNReal.ofReal (ret n) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single n fun T hT => by
      rw [taboo_pow_apply_oscillating, if_neg (by omega), zero_mul],
    taboo_pow_apply_oscillating, if_pos (by omega), meanMatrix_oscillating_apply,
    if_neg (by omega), zero_add, ENNReal.ofReal_prod_of_nonneg fun j _ => (mean_pos j).le]
  simp only [zero_add, true_and]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_pos hn, if_neg hn]

theorem coeff_firstReturnSeries_osc_le (m : ℕ) :
    coeff m ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) ≤ 4⁻¹ * 2⁻¹ ^ m := by
  rcases m with _ | n
  · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_zero_firstPassageSeries]
    simp
  · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries]
    refine (taboo_pow_mul_apply_le n).trans_eq ?_
    rw [ret, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, show n + 3 = 2 + (n + 1) by ring, pow_add,
      ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow]
    congr 1
    rw [← ENNReal.inv_pow]
    norm_num

/-- **The first-return series at `R_0` is finite below `2`.** Here the law is the oscillating-tail
law. -/
theorem evalENNReal_firstReturnSeries_osc_ne_top {z : ℝ≥0∞} (hz : z < 2) :
    evalENNReal ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) z ≠ ⊤ := by
  have hq : z * 2⁻¹ < 1 := by
    calc z * 2⁻¹ < 2 * 2⁻¹ := ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hz
      _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ne_top_of_le_ne_top (b := 4⁻¹ * (1 - z * 2⁻¹)⁻¹) (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')) ?_
  rw [evalENNReal_apply, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  calc coeff m ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) * z ^ m
      ≤ 4⁻¹ * 2⁻¹ ^ m * z ^ m := mul_le_mul' (coeff_firstReturnSeries_osc_le m) le_rfl
    _ = 4⁻¹ * (z * 2⁻¹) ^ m := by ring

/-- **The first-return series at `R_0` is infinite at `2`**: its terms at `n + 2` are at least
`1/(4(n+2))`. Here the law is the oscillating-tail law. -/
theorem evalENNReal_firstReturnSeries_osc_two :
    evalENNReal ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) 2 = ⊤ := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  refine top_unique (le_add_left (le_add_left ?_))
  have hterm : ∀ n : ℕ, ENNReal.ofReal (4⁻¹ * (1 / ((n : ℝ) + 2))) ≤
      coeff (n + 1 + 1) ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0) *
        2 ^ (n + 1 + 1) := by
    intro n
    rw [coeff_succ_firstReturnSeries_osc, if_neg (Nat.succ_ne_zero n), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (prod_mean_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (prod_mean_nonneg _) (ret_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := inv_succ_le_prod_mean (n + 1)
    have hr : ret (n + 1) * 2 ^ (n + 1 + 1) = 4⁻¹ := by
      rw [ret, show n + 1 + 3 = (n + 1 + 1) + 2 by ring, pow_add]
      field_simp
      norm_num
    push_cast at hp
    calc 4⁻¹ * (1 / ((n : ℝ) + 2)) = ((n : ℝ) + 1 + 1)⁻¹ * (ret (n + 1) * 2 ^ (n + 1 + 1)) := by
          rw [hr]; ring
      _ ≤ (∏ j ∈ range (n + 1), oscMean j) * (ret (n + 1) * 2 ^ (n + 1 + 1)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (ENNReal.tsum_le_tsum hterm)
  by_contra hne
  rw [top_le_iff] at hne
  have hs := ENNReal.summable_toReal hne
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ 4⁻¹ * (1 / ((n : ℝ) + 2)) := fun n => by positivity
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 ?_)
  exact (hs.mul_left 4).congr fun n => by push_cast; ring

/-- **The mean matrix is R-positive at every rule.** Here the law is the oscillating-tail law. -/
theorem isRPositive_oscLaw (R : ℕ) : (oscillating.meanMatrix oscLaw.rows).IsRPositive R :=
  (isIrreducible_meanMatrix_oscillating.isRPositive_iff R 0).2
    (NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries
      (fun _ hz => evalENNReal_firstReturnSeries_osc_ne_top hz)
      (by rw [evalENNReal_firstReturnSeries_osc_two]; exact ENNReal.one_lt_top))

/-- **The local rate lies in `(1/2, 1)`** at every rule. Here the law is the oscillating-tail law.
-/
theorem localRate_oscLaw_mem (R : ℕ) :
    2⁻¹ < oscillating.localRate oscLaw.rows R ∧ oscillating.localRate oscLaw.rows R < 1 := by
  obtain ⟨z, w, hzw, hw2, hz, -⟩ := NonnegKernel.exists_lt_evalENNReal_firstReturnSeries_eq_one
    (fun _ hz => evalENNReal_firstReturnSeries_osc_ne_top hz)
    (by rw [evalENNReal_firstReturnSeries_osc_two]; exact ENNReal.one_lt_top)
  have hz1 : 1 < z := by
    by_contra hle
    have h := (evalENNReal_mono_right _ (not_lt.1 hle)).trans (firstReturn_le 1 le_rfl)
    rw [hz] at h
    exact absurd h (by norm_num)
  rw [localRate_eq, isIrreducible_meanMatrix_oscillating.convergenceNorm_eq R 0,
    NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz]
  exact ⟨ENNReal.inv_lt_inv.2 (hzw.trans hw2), ENNReal.inv_lt_one.2 hz1⟩

/-! ### The read-off at the zero function in place of the charge and a harmonic vector -/

/-- A harmonic vector of the mean matrix takes the same value at `R_1` as at `R_0`. Here the law is
the oscillating-tail law. -/
theorem harmonic_one_eq_apply_zero {a : ℕ → ℝ≥0∞}
    (ha : oscillating.meanMatrix oscLaw.rows • a = a) : a 1 = a 0 := by
  have h := congrFun ha 0
  rw [NonnegKernel.smul_apply] at h
  simp only [meanMatrix_oscillating_apply, add_mul, ite_mul, zero_mul] at h
  rw [ENNReal.tsum_add, tsum_ite_eq] at h
  simpa [oscMean] using h

/-- At `R_1` a harmonic vector satisfies `(p_1 − rt_1)·a(R_2) + rt_1·a(R_0) = a(R_1)`. Here the law
is the oscillating-tail law. -/
theorem harmonic_one {a : ℕ → ℝ≥0∞} (ha : oscillating.meanMatrix oscLaw.rows • a = a) :
    ENNReal.ofReal (oscMean 1) * a 2 + ENNReal.ofReal (ret 1) * a 0 = a 1 := by
  have h := congrFun ha 1
  rw [NonnegKernel.smul_apply] at h
  simp only [meanMatrix_oscillating_apply, add_mul, ite_mul, zero_mul] at h
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_eq_single 0 fun S hS => by simp [hS]] at h
  simpa using h

/-- **The read-off at `R_0` at the zero function in place of the charge** and a positive finite
harmonic vector `a` is `(1/2, 1/2, 0)`. Here the law is the oscillating-tail law. -/
theorem lawFamily_zero_oscLaw_zero {a : ℕ → ℝ≥0∞}
    (ha : oscillating.meanMatrix oscLaw.rows • a = a) (h0 : a 0 ≠ 0) (ht : a 0 ≠ ⊤) :
    oscillating.lawFamily (fun _ _ => 0) oscLaw a 0 = ![2⁻¹, 2⁻¹, 0] := by
  have h1 := harmonic_one_eq_apply_zero ha
  funext p
  rw [lawFamily_apply]
  fin_cases p
  · change ENNReal.ofReal (oscRow 0 0) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 0) (0 : Fin 3) / a 0 = 2⁻¹
    simp only [prodCharge, oscRow, ↓reduceIte, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_ofNat, ENNReal.coe_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, Finsupp.support_single, sum_singleton, Finsupp.single_eq_same,
      Nat.cast_ofNat]
    rw [h1, ← mul_assoc, ENNReal.mul_div_cancel_right h0 ht,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  · change ENNReal.ofReal (oscRow 0 1) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 0) (1 : Fin 3) / a 0 = 2⁻¹
    simp only [prodCharge, oscRow, ↓reduceIte, Fin.isValue, one_ne_zero, Nat.ofNat_pos,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat, ENNReal.coe_zero, ne_eq, not_false_eq_true,
      Finsupp.support_single, sum_singleton, Finsupp.single_eq_same, Nat.cast_one, one_mul,
      zero_add]
    rw [h1, ENNReal.mul_div_cancel_right h0 ht]
  · change ENNReal.ofReal (oscRow 0 2) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 0) (2 : Fin 3) / a 0 = 0
    simp [prodCharge, oscRow]

/-- **The read-off at `R_1` at the zero function in place of the charge** and a positive finite
harmonic vector `a` is `(15/16, 1/16, 0)`. Here the law is the oscillating-tail law. -/
theorem lawFamily_zero_oscLaw_one {a : ℕ → ℝ≥0∞}
    (ha : oscillating.meanMatrix oscLaw.rows • a = a) (h0 : a 0 ≠ 0) (ht : a 0 ≠ ⊤) :
    oscillating.lawFamily (fun _ _ => 0) oscLaw a 1 = ![15 / 16, 16⁻¹, 0] := by
  have h1 := harmonic_one_eq_apply_zero ha
  have h2 := harmonic_one ha
  have hr : ENNReal.ofReal (ret 1) = 16⁻¹ := by
    rw [ret, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [hr, h1] at h2
  have hm : ENNReal.ofReal (oscMean 1) * a 2 = 15 / 16 * a 0 := by
    have h16 : (15 / 16 : ℝ≥0∞) + 16⁻¹ = 1 := by
      rw [ENNReal.div_eq_inv_mul, ← mul_add_one, show (15 : ℝ≥0∞) + 1 = 16 by norm_num,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    have h' : ENNReal.ofReal (oscMean 1) * a 2 + 16⁻¹ * a 0 = 15 / 16 * a 0 + 16⁻¹ * a 0 := by
      rw [h2, ← add_mul, h16, one_mul]
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (by simp) ht)).1 h'
  funext p
  rw [lawFamily_apply]
  fin_cases p
  · change ENNReal.ofReal (oscRow 1 0) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 1) (0 : Fin 3) / a 1 = 15 / 16
    simp only [prodCharge, oscRow, one_ne_zero, ↓reduceIte, ENNReal.coe_zero, Nat.reduceAdd,
      ne_eq, not_false_eq_true, Finsupp.support_single, sum_singleton, Finsupp.single_eq_same,
      Nat.cast_one, one_mul, zero_add]
    rw [show ENNReal.ofReal (pass 1 - ret 1) = ENNReal.ofReal (oscMean 1) by simp [oscMean], hm,
      h1, ENNReal.mul_div_cancel_right h0 ht]
  · change ENNReal.ofReal (oscRow 1 1) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 1) (1 : Fin 3) / a 1 = 16⁻¹
    simp only [prodCharge, oscRow, one_ne_zero, ↓reduceIte, Fin.isValue, ENNReal.coe_zero, ne_eq,
      not_false_eq_true, Finsupp.support_single, sum_singleton, Finsupp.single_eq_same,
      Nat.cast_one, one_mul, zero_add]
    rw [hr, h1, ENNReal.mul_div_cancel_right h0 ht]
  · change ENNReal.ofReal (oscRow 1 2) * oscillating.prodCharge (fun _ _ => 0) a
      (R := 1) (2 : Fin 3) / a 1 = 0
    simp [prodCharge, oscRow]

/-- The mean matrix acting on a vector: `(M y)(R_n) = mean_n·y(R_{n+1}) + [n ≥ 1]·rt_n·y(R_0)`. Here
the law is the oscillating-tail law. -/
theorem meanMatrix_oscLaw_smul_apply (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (oscillating.meanMatrix oscLaw.rows • y) n =
      ENNReal.ofReal (oscMean n) * y (n + 1) +
        if n = 0 then 0 else ENNReal.ofReal (ret n) * y 0 := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_oscillating_apply, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, tsum_eq_single 0 fun S hS => by simp [hS], if_pos ⟨rfl, hn⟩]

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars
