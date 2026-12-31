/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Witness.CountableOscillatingTailWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PricedGrammars.Classical.Analysis.LogAbelian
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Witness.CountableOscillatingTailRatesWitness

/-!
# The oscillating tail: the logarithmic order of the discounted expected charge

For the law of `PricedGrammars.Witness.CountableOscillatingTailWitness` (rules `R_n`,
`R_0 → ⟨R_1⟩⟨R_1⟩ | ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_0⟩ | a`, the tail
`Tl_n = η(ln(n+1))/(n+1)` with `η(u) = 1 + (1/5)·sin(2πu/ln 4)`), the discounted expected unit
charge has order exactly `ln(1/(𝔰 − 1))` at every rule:
`Γ̄^{γ_u,𝔰}(R_n) = a(R_n)·ln(1/(𝔰 − 1)) + O(1)`
on `1 < 𝔰 ≤ 3/2`, with `a` positive and harmonic for the mean matrix. Hence the read-off at share
scale `𝔰` converges, at every rule and production, as `𝔰 ↓ 1`, to the read-off at the zero
function in place of the charge, `Q(p|R)·Σ_S c_p(S)a(S)/a(R)` at `a`: `(1/2, 1/2, 0)` at `R_0`
and `(15/16, 1/16, 0)` at `R_1`.

The route: `η` is Lipschitz, of period `ln 4` and mean one, so the log-Abelian theorem
`Real.exists_abs_tsum_logPeriodic_sub_mul_log_le` gives `Σ_k Tl_k z^k = ln(1/(1 − z)) + O(1)`; the
taboo row sums at `R_0` are `q_∞·Tl_k` up to `2·2^{−k}`, with `q_∞ ∈ [5/4, 2]` the limit of their
ratio to the tail; the first-return series at `R_0` is Lipschitz at one; the renewal factorisation
then gives the order at `R_0` with `a(R_0) = q_∞/(1 − F(1))`, and the first-step equation
`1 + (M Γ̄)(R_n) = 𝔰·Γ̄(R_n)` carries it to every rule, with
`a(R_{n+1}) = (a(R_n) − rt_n·a(R_0))/oscMean n`, `rt_0` read as `0`.

## Main definitions

* `oscPhase` — the oscillating factor `η`.
* `tabooRatio`, `limitRatio` — `q_k = (Π_{j<k} oscMean j)/Tl_k` and `q_∞ = inf_k q_{k+1}`.
* `firstReturnCoeff`, `firstReturnReal`, `tabooSumReal`, `chargeReal`, `retAt` — the real forms
  of the first returns, the first-return series, the taboo sum, the discounted expected charge
  and the return mass.
* `logOrderZero`, `logOrderCoeff` — the coefficients `a(R_0)` and `a(R_n)`.
(All names are in the witness namespace `PricedGrammars.CountableSkeleton.OscillatingTailWitness`.)

## Main results

* `lipschitzWith_oscPhase`, `periodic_oscPhase`, `integral_oscPhase` — `η` is Lipschitz with
  constant `2π/(5 ln 4)`, of period `ln 4`, with integral `ln 4` over a period.
* `exists_abs_tsum_tail_sub_log_le` — `|Σ_k Tl_k z^k − ln(1/(1 − z))| ≤ C` on `[0, 1)`.
* `abs_prod_mean_sub_le`, `limitRatio_mem` — `|Π_{j<k} oscMean j − q_∞ Tl_k| ≤ 2·2^{−k}`,
  `5/4 ≤ q_∞ ≤ 2`.
* `firstReturnReal_one_sub_le` — `F(1) − F(z) ≤ (1 − z)/2` on `[0, 1]`.
* `exists_abs_discountedExpectedCharge_zero_sub_le` — the order at `R_0`.
* `exists_abs_chargeReal_sub_le` — the order at every rule `R_n`: some `C` (depending on `n`)
  bounds `|Γ̄^{γ_u,𝔰}(R_n) − a(R_n) ln(1/(𝔰 − 1))|` on `1 < 𝔰 ≤ 3/2`.
* `logOrderCoeff_pos`, `meanMatrix_smul_logOrderCoeff` — `a > 0` at every rule, `M_Q a = a`.
* `tendsto_chargeReal_div_log` — `Γ̄^{γ_u,𝔰}(R_n)/ln(1/(𝔰 − 1)) → a(R_n)`.
* `tendsto_shareScaleReadOff_osc`, `tendsto_shareScaleReadOff_osc_zero`,
  `tendsto_shareScaleReadOff_osc_one` — the read-off converges as `𝔰 ↓ 1` (a real parameter) to
  `Q(p|R)Σ_S c_p(S)a(S)/a(R)`; `(1/2, 1/2, 0)` at `R_0`, `(15/16, 1/16, 0)` at `R_1`.

## Modeling decisions

* The share scale is a real `𝔰 > 1` read in `[0, ∞]` through `ENNReal.ofReal`; the estimates are
  stated for the real part of the discounted expected charge, finite at every rule for `𝔰 > 1`.
* `a` is given by its recursion; its value at `R_0` is the exact expression `q_∞/(1 − F(1))`,
  with `q_∞` an infimum and `F(1)` the first-return mass, and no decimal is claimed.

## Scope

* The rate `O(1/ln(1/(𝔰 − 1)))` of the convergence of the read-off is not proved; the convergence
  is. The constants `C` depend on the rule and are not tracked.
* The convergence is along real share scales `𝔰 ↓ 1`.

## Tags

witness, oscillating tail, log-periodic, Abelian theorem, discounted expected charge, read-off
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

/-! ### The oscillating factor -/

/-- **The oscillating factor** `η(u) = 1 + (1/5)·sin(2πu/ln 4)` of the tail:
`Tl_n = η(ln(n+1))/(n+1)`. -/
def oscPhase (u : ℝ) : ℝ := 1 + 5⁻¹ * Real.sin (2 * π * u / Real.log 4)

theorem log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

theorem tail_eq_oscPhase (k : ℕ) :
    tail k = oscPhase (Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1)⁻¹ := by
  simp [tail, tailFun, oscPhase, div_eq_mul_inv]

/-- **The oscillating factor is Lipschitz**, with constant `2π/(5 ln 4)`. -/
theorem lipschitzWith_oscPhase :
    LipschitzWith ⟨2 * π / (5 * Real.log 4), by have := log_four_pos; positivity⟩ oscPhase := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simp only [Real.dist_eq, oscPhase]
  have hl := log_four_pos
  have h := Real.abs_sin_sub_sin_le (2 * π * u / Real.log 4) (2 * π * v / Real.log 4)
  have e1 : 1 + 5⁻¹ * Real.sin (2 * π * u / Real.log 4) -
      (1 + 5⁻¹ * Real.sin (2 * π * v / Real.log 4)) =
      5⁻¹ * (Real.sin (2 * π * u / Real.log 4) - Real.sin (2 * π * v / Real.log 4)) := by ring
  have e2 : 2 * π * u / Real.log 4 - 2 * π * v / Real.log 4 =
      2 * π / Real.log 4 * (u - v) := by ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5⁻¹)]
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / Real.log 4)] at h
  calc 5⁻¹ * |Real.sin (2 * π * u / Real.log 4) - Real.sin (2 * π * v / Real.log 4)| ≤
      5⁻¹ * (2 * π / Real.log 4 * |u - v|) := by gcongr
    _ = 2 * π / (5 * Real.log 4) * |u - v| := by field_simp

/-- **The oscillating factor has period `ln 4`.** -/
theorem periodic_oscPhase : Function.Periodic oscPhase (Real.log 4) := by
  intro u
  have hl := log_four_pos.ne'
  simp only [oscPhase]
  rw [show 2 * π * (u + Real.log 4) / Real.log 4 = 2 * π * u / Real.log 4 + 2 * π by
    field_simp, Real.sin_add_two_pi]

/-- **The oscillating factor has mean one over a period.** -/
theorem integral_oscPhase : ∫ u in (0 : ℝ)..Real.log 4, oscPhase u = Real.log 4 := by
  have hl := log_four_pos
  set c := 2 * π / Real.log 4 with hc
  have hc0 : c ≠ 0 := by positivity
  have hsin : ∫ u in (0 : ℝ)..Real.log 4, Real.sin (2 * π * u / Real.log 4) = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.log 4)
      (fun x => Real.sin x) hc0
    rw [show (fun u => Real.sin (2 * π * u / Real.log 4)) = fun u => Real.sin (c * u) by
      funext u; rw [hc]; ring_nf, h, integral_sin, mul_zero,
      show c * Real.log 4 = 2 * π by rw [hc]; field_simp, Real.cos_zero, Real.cos_two_pi,
      sub_self, smul_zero]
  unfold oscPhase
  rw [intervalIntegral.integral_add (by simp)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsin]
  simp

/-- **The log-Abelian estimate for the tail**: `Σ_k Tl_k z^k = ln(1/(1 − z)) + O(1)` on
`[0, 1)`. -/
theorem exists_abs_tsum_tail_sub_log_le :
    ∃ C, ∀ z, 0 ≤ z → z < 1 → Summable (fun k : ℕ => tail k * z ^ k) ∧
      |∑' k : ℕ, tail k * z ^ k - Real.log (1 - z)⁻¹| ≤ C := by
  obtain ⟨C, hC⟩ := Real.exists_abs_tsum_logPeriodic_sub_mul_log_le lipschitzWith_oscPhase
    periodic_oscPhase log_four_pos
  refine ⟨C, fun z h0 h1 => ?_⟩
  have h := hC z h0 h1
  rw [integral_oscPhase, inv_mul_cancel₀ log_four_pos.ne', one_mul] at h
  simp_rw [tail_eq_oscPhase]
  exact h

/-! ### The taboo row sums against the tail -/

/-- The ratio `q_k = (Π_{j<k} oscMean j)/Tl_k` of the taboo row sums at `R_0` to the tail. -/
def tabooRatio (k : ℕ) : ℝ := (∏ j ∈ range k, oscMean j) / tail k

theorem prod_mean_eq (k : ℕ) : ∏ j ∈ range k, oscMean j = tabooRatio k * tail k := by
  rw [tabooRatio, div_mul_cancel₀ _ (tail_pos k).ne']

theorem tabooRatio_one : tabooRatio 1 = 2 := by
  simp [tabooRatio, oscMean, tail_one]

theorem tabooRatio_succ (k : ℕ) :
    tabooRatio (k + 1) = tabooRatio k * (oscMean k / pass k) := by
  have hp : 0 < pass k := lt_of_lt_of_le (by norm_num) (one_third_le_pass k)
  rw [tabooRatio, tabooRatio, prod_range_succ, ← pass_mul_tail k]
  field_simp

theorem tabooRatio_succ_ge (k : ℕ) : 5 / 4 ≤ tabooRatio (k + 1) := by
  have h := prod_mean_succ_ge k
  have h2 := sum_ret_succ_le k
  have ht := tail_pos (k + 1)
  rw [tabooRatio, le_div_iff₀ ht]
  nlinarith

theorem tabooRatio_succ_le (k : ℕ) : tabooRatio (k + 1) ≤ 2 := by
  have h := prod_mean_le (k + 1)
  have ht := tail_pos (k + 1)
  rw [tabooRatio, div_le_iff₀ ht]
  linarith

/-- One step of the ratio: `q_k − q_{k+1} = q_k·rt_k/p_k ≤ 6 rt_k`, `k ≥ 1`. -/
theorem tabooRatio_sub_succ_le {k : ℕ} (hk : k ≠ 0) :
    0 ≤ tabooRatio k - tabooRatio (k + 1) ∧ tabooRatio k - tabooRatio (k + 1) ≤ 6 * ret k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hp3 := one_third_le_pass (j + 1)
  have hp : 0 < pass (j + 1) := lt_of_lt_of_le (by norm_num) hp3
  have hq0 := tabooRatio_succ_ge j
  have hq2 := tabooRatio_succ_le j
  have hr := ret_pos (j + 1)
  rw [tabooRatio_succ (j + 1)]
  have e : tabooRatio (j + 1) - tabooRatio (j + 1) * (oscMean (j + 1) / pass (j + 1)) =
      tabooRatio (j + 1) * ret (j + 1) / pass (j + 1) := by
    simp only [oscMean, if_neg hk]
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp]
  nlinarith

theorem ret_add (k j : ℕ) : ret (k + j) = ret k * (1 / 2) ^ j := by
  simp only [ret, pow_add, mul_inv, one_div, inv_pow]
  ring

/-- Telescoping: `q_{k+1} − q_{k+1+m} ≤ (3/4)·2^{−k}`. -/
theorem tabooRatio_sub_le (k m : ℕ) :
    tabooRatio (k + 1) - tabooRatio (k + 1 + m) ≤ 3 / 4 * (1 / 2) ^ k := by
  have hsum : ∀ m, tabooRatio (k + 1) - tabooRatio (k + 1 + m) ≤
      6 * ∑ j ∈ range m, ret (k + 1 + j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (tabooRatio_sub_succ_le (k := k + 1 + m) (by omega)).2
      rw [sum_range_succ, ← add_assoc]
      linarith
  have hgeo : ∑ j ∈ range m, ret (k + 1 + j) ≤ ret (k + 1) * 2 := by
    simp_rw [ret_add (k + 1)]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (ret_pos _).le
  have hr : ret (k + 1) = 1 / 16 * (1 / 2) ^ k := by
    rw [show k + 1 = 1 + k by ring, ret_add]; norm_num [ret]
  linarith [hsum m]

/-- The ratio is antitone from `k = 1` on. -/
theorem tabooRatio_antitone {k m : ℕ} (hkm : k ≤ m) :
    tabooRatio (m + 1) ≤ tabooRatio (k + 1) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => linarith [(tabooRatio_sub_succ_le (k := m + 1) (by omega)).1]

/-- **The limit ratio** `q_∞ = inf_k q_{k+1}`. -/
def limitRatio : ℝ := ⨅ k : ℕ, tabooRatio (k + 1)

theorem bddBelow_tabooRatio : BddBelow (Set.range fun k : ℕ => tabooRatio (k + 1)) :=
  ⟨5 / 4, by rintro _ ⟨k, rfl⟩; exact tabooRatio_succ_ge k⟩

/-- **The limit ratio `q_∞ = inf_k q_{k+1}` lies in `[5/4, 2]`**, for
`q_k = (Π_{j<k} oscMean j)/Tl_k`, `oscMean j` the mean number of children at the next rule and `Tl`
the oscillating tail. -/
theorem limitRatio_mem : 5 / 4 ≤ limitRatio ∧ limitRatio ≤ 2 :=
  ⟨le_ciInf tabooRatio_succ_ge, (ciInf_le bddBelow_tabooRatio 0).trans (tabooRatio_succ_le 0)⟩

theorem limitRatio_le (k : ℕ) : limitRatio ≤ tabooRatio (k + 1) :=
  ciInf_le bddBelow_tabooRatio k

theorem tabooRatio_sub_limitRatio_le (k : ℕ) :
    tabooRatio (k + 1) - limitRatio ≤ 3 / 4 * (1 / 2) ^ k := by
  have : tabooRatio (k + 1) - 3 / 4 * (1 / 2) ^ k ≤ limitRatio := by
    refine le_ciInf fun m => ?_
    rcases le_total k m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have := tabooRatio_sub_le k d
      rw [show k + d + 1 = k + 1 + d by ring]
      linarith
    · have := tabooRatio_antitone h
      have : (0 : ℝ) ≤ 3 / 4 * (1 / 2) ^ k := by positivity
      linarith
  linarith

/-- **The taboo row sums are `q_∞·Tl_k` up to `2·2^{−k}`.** Here the law is the oscillating-tail
law. -/
theorem abs_prod_mean_sub_le (k : ℕ) :
    |∏ j ∈ range k, oscMean j - limitRatio * tail k| ≤ 2 * (1 / 2) ^ k := by
  obtain ⟨hl1, hl2⟩ := limitRatio_mem
  rcases k with _ | k
  · simp only [range_zero, prod_empty, tail_zero, mul_one, pow_zero]
    rw [abs_le]; constructor <;> linarith
  · rw [prod_mean_eq, ← sub_mul, abs_mul, abs_of_pos (tail_pos _)]
    have h1 := tabooRatio_sub_limitRatio_le k
    have h0 := limitRatio_le k
    have ht := (tail_mem (k + 1)).2
    have htp := tail_pos (k + 1)
    have ht' : tail (k + 1) ≤ 6 / 5 := ht.trans (by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    rw [abs_of_nonneg (by linarith)]
    calc (tabooRatio (k + 1) - limitRatio) * tail (k + 1) ≤
        3 / 4 * (1 / 2) ^ k * (6 / 5) := by
          apply mul_le_mul h1 ht' htp.le (by positivity)
      _ ≤ 2 * (1 / 2) ^ (k + 1) := by
          have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
          rw [pow_succ]
          nlinarith

/-! ### The first returns and the return series at `R_0`, as real numbers -/

/-- The first-return mass of length `n + 1` at `R_0`, as a real number. Here the law is the
oscillating-tail law. -/
def firstReturnCoeff (n : ℕ) : ℝ :=
  (((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ n * oscillating.meanMatrix oscLaw.rows) 0
    0).toReal

theorem firstReturnCoeff_nonneg (n : ℕ) : 0 ≤ firstReturnCoeff n := ENNReal.toReal_nonneg

theorem firstReturnCoeff_le (n : ℕ) : firstReturnCoeff n ≤ ret n :=
  ENNReal.toReal_le_of_le_ofReal (ret_pos n).le (taboo_pow_mul_apply_le n)

theorem ofReal_firstReturnCoeff (n : ℕ) :
    ENNReal.ofReal (firstReturnCoeff n) =
      ((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ n * oscillating.meanMatrix oscLaw.rows) 0
        0 :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (taboo_pow_mul_apply_le n))

theorem ret_eq (n : ℕ) : ret n = 8⁻¹ * (1 / 2) ^ n := by
  rw [show n = 0 + n by ring, ret_add]; norm_num [ret]

theorem summable_ret : Summable ret :=
  ((summable_geometric_two).mul_left 8⁻¹).congr fun n => (ret_eq n).symm

theorem summable_firstReturnCoeff_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable fun n => firstReturnCoeff n * z ^ (n + 1) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (firstReturnCoeff_nonneg n) (by positivity))
    (fun n => (mul_le_of_le_one_right (firstReturnCoeff_nonneg n)
      (pow_le_one₀ hz0 hz1)).trans (firstReturnCoeff_le n)) summable_ret

/-- **The first-return series at `R_0` as a real function**: `F(z) = Σ_n f_n z^{n+1}`. JUNK VALUE:
`0` where the series is not summable. -/
def firstReturnReal (z : ℝ) : ℝ := ∑' n, firstReturnCoeff n * z ^ (n + 1)

theorem evalENNReal_firstReturnSeries_osc_ofReal {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0).evalENNReal (ENNReal.ofReal z) =
      ENNReal.ofReal (firstReturnReal z) := by
  rw [PowerSeries.evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, firstReturnReal,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (firstReturnCoeff_nonneg n)
      (by positivity)) (summable_firstReturnCoeff_mul hz0 hz1)]
  simp only [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_zero_firstPassageSeries, zero_mul,
    zero_add, NonnegKernel.coeff_succ_firstPassageSeries]
  refine tsum_congr fun n => ?_
  rw [← ofReal_firstReturnCoeff, ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul
    (firstReturnCoeff_nonneg n)]

theorem firstReturnReal_nonneg {z : ℝ} (hz0 : 0 ≤ z) : 0 ≤ firstReturnReal z :=
  tsum_nonneg fun n => mul_nonneg (firstReturnCoeff_nonneg n) (by positivity)

theorem firstReturnReal_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : firstReturnReal z ≤ 4⁻¹ := by
  have h := firstReturn_le _ (ENNReal.ofReal_le_one.2 hz1)
  rw [evalENNReal_firstReturnSeries_osc_ofReal hz0 hz1] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 h |>.trans (by simp)

theorem summable_succ_mul_ret : Summable fun n : ℕ => ((n : ℝ) + 1) * ret n := by
  simp_rw [ret_eq]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
    (by norm_num)).summable
  have h2 := summable_geometric_two
  refine ((h1.add h2).mul_left 8⁻¹).congr fun n => ?_
  ring

theorem tsum_succ_mul_ret : ∑' n : ℕ, ((n : ℝ) + 1) * ret n = 2⁻¹ := by
  simp_rw [ret_eq]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have h2 := hasSum_geometric_two
  have h := (h1.add h2).mul_left 8⁻¹
  rw [show (fun n : ℕ => ((n : ℝ) + 1) * (8⁻¹ * (1 / 2) ^ n)) =
    fun n : ℕ => 8⁻¹ * ((n : ℝ) * (1 / 2) ^ n + (1 / 2) ^ n) by funext n; ring, h.tsum_eq]
  norm_num

/-- **The first-return series is Lipschitz at one**: `F(1) − F(z) ≤ (1 − z)/2` on `[0, 1]`. Here the
law is the oscillating-tail law. -/
theorem firstReturnReal_one_sub_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    firstReturnReal 1 - firstReturnReal z ≤ (1 - z) / 2 := by
  have hs1 := summable_firstReturnCoeff_mul zero_le_one le_rfl
  have hsz := summable_firstReturnCoeff_mul hz0 hz1
  rw [firstReturnReal, firstReturnReal, ← hs1.tsum_sub hsz]
  have hb : ∀ n : ℕ, firstReturnCoeff n * 1 ^ (n + 1) - firstReturnCoeff n * z ^ (n + 1) ≤
      (1 - z) * (((n : ℝ) + 1) * ret n) := by
    intro n
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ z - 1 by linarith) (n + 1)
    rw [show 1 + (z - 1) = z by ring] at hbern
    push_cast at hbern
    have hf := firstReturnCoeff_le n
    have hf0 := firstReturnCoeff_nonneg n
    have hp : 0 ≤ 1 - z ^ (n + 1) := by have := pow_le_one₀ hz0 hz1 (n := n + 1); linarith
    rw [one_pow, mul_one]
    calc firstReturnCoeff n - firstReturnCoeff n * z ^ (n + 1) =
        firstReturnCoeff n * (1 - z ^ (n + 1)) := by ring
      _ ≤ ret n * (((n : ℝ) + 1) * (1 - z)) := by
          apply mul_le_mul hf (by nlinarith) hp (ret_pos n).le
      _ = (1 - z) * (((n : ℝ) + 1) * ret n) := by ring
  calc ∑' n, (firstReturnCoeff n * 1 ^ (n + 1) - firstReturnCoeff n * z ^ (n + 1)) ≤
      ∑' n : ℕ, (1 - z) * (((n : ℝ) + 1) * ret n) :=
        (hs1.sub hsz).tsum_le_tsum hb (summable_succ_mul_ret.mul_left _)
    _ = (1 - z) / 2 := by rw [tsum_mul_left, tsum_succ_mul_ret]; ring

theorem firstReturnReal_mono {z w : ℝ} (hz0 : 0 ≤ z) (hzw : z ≤ w) (hw1 : w ≤ 1) :
    firstReturnReal z ≤ firstReturnReal w :=
  (summable_firstReturnCoeff_mul hz0 (hzw.trans hw1)).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzw _)
      (firstReturnCoeff_nonneg n))
    (summable_firstReturnCoeff_mul (hz0.trans hzw) hw1)

/-! ### The taboo sum as a real function -/

theorem prod_mean_le_two (k : ℕ) : ∏ j ∈ range k, oscMean j ≤ 2 := by
  refine (prod_le_one (fun j _ => (mean_pos j).le) fun j _ => mean_le_one j).trans (by norm_num)

theorem summable_prod_mean_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun k => (∏ j ∈ range k, oscMean j) * z ^ (k + 1) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (prod_mean_nonneg k) (by positivity))
    (fun k => mul_le_mul (prod_mean_le_two k) le_rfl (by positivity) (by norm_num))
    ((summable_geometric_of_lt_one hz0 hz1).mul_left z |>.mul_left 2 |>.congr fun k => by ring)

/-- **The taboo sum at `R_0`** `T(z) = Σ_k (Π_{j<k} oscMean j) z^{k+1}`, as a real function. -/
def tabooSumReal (z : ℝ) : ℝ := ∑' k, (∏ j ∈ range k, oscMean j) * z ^ (k + 1)

/-- **The discounted expected charge at `R_0` as a real ratio**: at `1 < 𝔰`,
`Γ̄^{γ_u,𝔰}(R_0) = T(1/𝔰)/(1 − F(1/𝔰))`, with `T` the taboo sum and `F` the first-return series at
`R_0`. Here `γ_u` is the unit charge and the law is the oscillating-tail law. -/
theorem discountedExpectedCharge_zero_eq_ofReal {s : ℝ} (hs : 1 < s) :
    oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows (ENNReal.ofReal s) 0 =
      ENNReal.ofReal (tabooSumReal s⁻¹ / (1 - firstReturnReal s⁻¹)) := by
  have hs0 : 0 < s := by linarith
  have hz0 : 0 ≤ s⁻¹ := by positivity
  have hz1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hF := firstReturnReal_le hz0 hz1.le
  have hF0 := firstReturnReal_nonneg hz0
  rw [discountedExpectedCharge_oscLaw_eq, ← ENNReal.ofReal_inv_of_pos hs0,
    NonnegKernel.evalENNReal_transitionSeries_self,
    evalENNReal_firstReturnSeries_osc_ofReal hz0 hz1.le,
    ENNReal.tsum_geometric]
  have hT : ∑' k : ℕ, ENNReal.ofReal (∏ j ∈ range k, oscMean j) * ENNReal.ofReal s⁻¹ ^ (k + 1) =
      ENNReal.ofReal (tabooSumReal s⁻¹) := by
    rw [tabooSumReal, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (prod_mean_nonneg k)
      (by positivity)) (summable_prod_mean_mul hz0 hz1)]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul (prod_mean_nonneg k)]
  rw [hT, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hF0, ← ENNReal.ofReal_inv_of_pos
    (by linarith), ← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith), div_eq_inv_mul]

/-! ### The logarithmic order at `R_0` -/

/-- `t·ln(1/t) ≤ 1` at every `t > 0`. -/
theorem mul_log_inv_le_one {t : ℝ} (ht : 0 < t) : t * Real.log (1 / t) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
  have : t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub, mul_one_div_cancel ht.ne', mul_one] at this
  linarith

theorem log_inv_one_sub_inv {s : ℝ} (hs : 1 < s) :
    Real.log (1 - s⁻¹)⁻¹ = Real.log (1 / (s - 1)) + Real.log s := by
  have hs0 : 0 < s := by linarith
  have h1 : (1 - s⁻¹)⁻¹ = s * (1 / (s - 1)) := by
    field_simp
  rw [h1, Real.log_mul hs0.ne' (one_div_pos.2 (by linarith : (0 : ℝ) < s - 1)).ne']
  ring

/-- **The taboo sum has order `q_∞·ln(1/(𝔰 − 1))`**: on `1 < 𝔰 ≤ 3/2` it differs from it by a
bounded amount. Here the law is the oscillating-tail law. -/
theorem exists_abs_tabooSumReal_sub_le :
    ∃ C, ∀ s : ℝ, 1 < s → s ≤ 3 / 2 →
      |tabooSumReal s⁻¹ - limitRatio * Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_abs_tsum_tail_sub_log_le
  obtain ⟨hq1, hq2⟩ := limitRatio_mem
  refine ⟨10 + 2 * C1, fun s hs hs2 => ?_⟩
  have hs0 : 0 < s := by linarith
  set z := s⁻¹ with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := inv_lt_one_of_one_lt₀ hs
  obtain ⟨hSs, hS⟩ := hC1 z hz0 hz1
  set S := ∑' k : ℕ, tail k * z ^ k
  set L := Real.log (1 / (s - 1))
  have hΛ := log_inv_one_sub_inv hs
  rw [← hz] at hΛ
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs.le
  have hls1 : Real.log s ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hs0; linarith
  have h1z : 1 - z ≤ s - 1 := by
    rw [hz, sub_le_iff_le_add]
    have : 1 ≤ s⁻¹ + (s - 1) := by
      rw [← sub_nonneg]
      have e : s⁻¹ + (s - 1) - 1 = (s - 1) ^ 2 / s := by field_simp; ring
      rw [e]; positivity
    linarith
  have h1z0 : 0 ≤ 1 - z := by linarith
  have hsL : (s - 1) * L ≤ 1 := mul_log_inv_le_one (by linarith)
  have hzL : (1 - z) * L ≤ 1 := (mul_le_mul_of_nonneg_right h1z hL0).trans hsL
  -- the taboo sum against the tail
  have hE1 : |tabooSumReal z - limitRatio * z * S| ≤ 4 := by
    have hsT := summable_prod_mean_mul hz0 hz1
    have hsS' : Summable fun k : ℕ => limitRatio * tail k * z ^ (k + 1) :=
      (hSs.mul_left (limitRatio * z)).congr fun k => by ring
    have e : tabooSumReal z - limitRatio * z * S =
        ∑' k : ℕ, (∏ j ∈ range k, oscMean j - limitRatio * tail k) * z ^ (k + 1) := by
      rw [tabooSumReal, ← tsum_mul_left, ← hsT.tsum_sub (hSs.mul_left (limitRatio * z))]
      congr 1; funext k; ring
    rw [e]
    have hb : ∀ k : ℕ, ‖(∏ j ∈ range k, oscMean j - limitRatio * tail k) * z ^ (k + 1)‖ ≤
        2 * (1 / 2) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ (k + 1))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz0 hz1.le)).trans
        (abs_prod_mean_sub_le k)
    have hsg : Summable fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k := summable_geometric_two.mul_left 2
    calc |∑' k : ℕ, (∏ j ∈ range k, oscMean j - limitRatio * tail k) * z ^ (k + 1)| =
        ‖∑' k : ℕ, (∏ j ∈ range k, oscMean j - limitRatio * tail k) * z ^ (k + 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k := tsum_of_norm_bounded hsg.hasSum hb
      _ = 4 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have e2 : tabooSumReal z - limitRatio * L = (tabooSumReal z - limitRatio * z * S) +
      limitRatio * z * (S - Real.log (1 - z)⁻¹) - limitRatio * ((1 - z) * Real.log (1 - z)⁻¹) +
        limitRatio * Real.log s := by rw [hΛ]; ring
  rw [e2]
  have hzS : |limitRatio * z * (S - Real.log (1 - z)⁻¹)| ≤ 2 * C1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < limitRatio), abs_of_nonneg hz0]
    have : limitRatio * z ≤ 2 := by nlinarith
    calc limitRatio * z * |S - Real.log (1 - z)⁻¹| ≤ 2 * |S - Real.log (1 - z)⁻¹| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ 2 * C1 := by linarith
  have hΛ2 : 0 ≤ (1 - z) * Real.log (1 - z)⁻¹ ∧ (1 - z) * Real.log (1 - z)⁻¹ ≤ 2 := by
    rw [hΛ]
    constructor
    · positivity
    · have : (1 - z) * Real.log s ≤ 1 := by
        have : (1 - z) ≤ 1 := by linarith
        nlinarith
      nlinarith
  have h3 := abs_add_three (tabooSumReal z - limitRatio * z * S)
    (limitRatio * z * (S - Real.log (1 - z)⁻¹)) (-(limitRatio * ((1 - z) * Real.log (1 - z)⁻¹)))
  have h4 := abs_add_le (tabooSumReal z - limitRatio * z * S +
    limitRatio * z * (S - Real.log (1 - z)⁻¹) + -(limitRatio * ((1 - z) * Real.log (1 - z)⁻¹)))
    (limitRatio * Real.log s)
  rw [show tabooSumReal z - limitRatio * z * S + limitRatio * z * (S - Real.log (1 - z)⁻¹) -
    limitRatio * ((1 - z) * Real.log (1 - z)⁻¹) + limitRatio * Real.log s =
    tabooSumReal z - limitRatio * z * S + limitRatio * z * (S - Real.log (1 - z)⁻¹) +
      -(limitRatio * ((1 - z) * Real.log (1 - z)⁻¹)) + limitRatio * Real.log s by ring]
  have h5 : |-(limitRatio * ((1 - z) * Real.log (1 - z)⁻¹))| ≤ 4 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hΛ2.1)]
    nlinarith [hΛ2.2]
  have h6 : |limitRatio * Real.log s| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hls)]
    nlinarith
  linarith

/-- **The coefficient of the logarithm at `R_0`**: `a(R_0) = q_∞/(1 − F(1))`, with `F(1)` the
first-return mass at `R_0`. -/
def logOrderZero : ℝ := limitRatio / (1 - firstReturnReal 1)

theorem logOrderZero_pos : 0 < logOrderZero := by
  have h := firstReturnReal_le zero_le_one le_rfl
  have := limitRatio_mem.1
  unfold logOrderZero
  apply div_pos <;> linarith

/-- **The logarithmic order at `R_0`**: on `1 < 𝔰 ≤ 3/2`,
`Γ̄^{γ_u,𝔰}(R_0) = a(R_0)·ln(1/(𝔰 − 1)) + O(1)`. Here `γ_u` is the unit charge and the law is the
oscillating-tail law. -/
theorem exists_abs_discountedExpectedCharge_zero_sub_le :
    ∃ C, ∀ s : ℝ, 1 < s → s ≤ 3 / 2 →
      |(oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
        (ENNReal.ofReal s) 0).toReal - logOrderZero * Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_tabooSumReal_sub_le
  obtain ⟨hq1, hq2⟩ := limitRatio_mem
  refine ⟨4 / 3 * C + 2, fun s hs hs2 => ?_⟩
  have hs0 : 0 < s := by linarith
  set z := s⁻¹ with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := inv_lt_one_of_one_lt₀ hs
  have hF := firstReturnReal_le hz0 hz1.le
  have hF0 := firstReturnReal_nonneg hz0
  have hF1 := firstReturnReal_le zero_le_one le_rfl
  have hFz1 := firstReturnReal_mono hz0 hz1.le le_rfl
  have hFl := firstReturnReal_one_sub_le hz0 hz1.le
  have hT0 : 0 ≤ tabooSumReal z := tsum_nonneg fun k => mul_nonneg (prod_mean_nonneg k)
    (by positivity)
  rw [discountedExpectedCharge_zero_eq_ofReal hs, ENNReal.toReal_ofReal
    (div_nonneg hT0 (by linarith))]
  set L := Real.log (1 / (s - 1))
  set T := tabooSumReal z
  set F := firstReturnReal z
  set F1 := firstReturnReal 1
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have h1z : 1 - z ≤ s - 1 := by
    rw [hz, sub_le_iff_le_add]
    have : 1 ≤ s⁻¹ + (s - 1) := by
      rw [← sub_nonneg]
      have e : s⁻¹ + (s - 1) - 1 = (s - 1) ^ 2 / s := by field_simp; ring
      rw [e]; positivity
    linarith
  have hzL : (1 - z) * L ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1z hL0).trans (mul_log_inv_le_one (by linarith))
  have hTq := hC s hs hs2
  have hpos1 : 0 < 1 - F := by linarith
  have hpos2 : 0 < 1 - F1 := by linarith
  have e : T / (1 - F) - logOrderZero * L = (T - limitRatio * L) / (1 - F) -
      limitRatio * L * ((F1 - F) / ((1 - F) * (1 - F1))) := by
    rw [show logOrderZero = limitRatio / (1 - F1) from rfl]
    field_simp
    ring
  rw [e]
  have hA : |(T - limitRatio * L) / (1 - F)| ≤ 4 / 3 * C := by
    rw [abs_div, abs_of_pos hpos1, div_le_iff₀ hpos1]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hTq
    nlinarith
  have hB : |limitRatio * L * ((F1 - F) / ((1 - F) * (1 - F1)))| ≤ 2 := by
    rw [abs_of_nonneg (by
      apply mul_nonneg (mul_nonneg (by linarith) hL0)
      apply div_nonneg (by linarith) (by positivity))]
    have hd : (F1 - F) / ((1 - F) * (1 - F1)) ≤ 1 - z := by
      rw [div_le_iff₀ (by positivity)]
      have h9 : 9 / 16 ≤ (1 - F) * (1 - F1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ 1 - z)]
    calc limitRatio * L * ((F1 - F) / ((1 - F) * (1 - F1))) ≤ 2 * L * (1 - z) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq2 hL0) hd
            (div_nonneg (by linarith) (by positivity)) (by positivity)
      _ ≤ 2 := by nlinarith
  exact (abs_sub _ _).trans (by linarith)

/-! ### Every rule -/

/-- The real part of the discounted expected unit charge at share scale `s` at `R_n` (`0` where it
is infinite). Here the law is the oscillating-tail law. -/
def chargeReal (s : ℝ) (n : ℕ) : ℝ :=
  (oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows (ENNReal.ofReal s)
    n).toReal

/-- The return mass `rt_n` at `R_n`, read as `0` at `R_0`. -/
def retAt (n : ℕ) : ℝ := if n = 0 then 0 else ret n

theorem retAt_nonneg (n : ℕ) : 0 ≤ retAt n := by
  unfold retAt; split_ifs; exacts [le_rfl, (ret_pos n).le]

theorem retAt_le_one (n : ℕ) : retAt n ≤ 1 := by
  unfold retAt; split_ifs; exacts [zero_le_one, (ret_le n).trans (by norm_num)]

/-- The first-step equation `1 + (M Γ̄)(R_n) = 𝔰·Γ̄(R_n)` at `𝔰 > 0`. Here `Γ̄` is the discounted
expected unit charge of the oscillating-tail law at share scale `𝔰`. -/
theorem one_add_meanMatrix_smul_discountedExpectedCharge {s : ℝ} (hs : 0 < s) (n : ℕ) :
    1 + (ENNReal.ofReal (oscMean n) *
      oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows (ENNReal.ofReal s)
        (n + 1) + if n = 0 then 0 else ENNReal.ofReal (ret n) *
      oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows (ENNReal.ofReal s)
        0) =
      ENNReal.ofReal s *
        oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
          (ENNReal.ofReal s) n := by
  have h := congrFun (isLeast_discountedExpectedCharge oscillating.unitCharge oscLaw.rows
    (s := ENNReal.ofReal s) (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 n
  rw [Pi.add_apply, chargePerNode_unitCharge, meanMatrix_oscLaw_smul_apply] at h
  simpa using h

theorem discountedExpectedCharge_ne_top {s : ℝ} (hs : 1 < s) (n : ℕ) :
    oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows (ENNReal.ofReal s)
      n ≠ ⊤ := by
  induction n with
  | zero => rw [discountedExpectedCharge_zero_eq_ofReal hs]; exact ENNReal.ofReal_ne_top
  | succ n ih =>
    have h := one_add_meanMatrix_smul_discountedExpectedCharge (by linarith : 0 < s) n
    have hfin : ENNReal.ofReal s * oscillating.discountedExpectedCharge oscillating.unitCharge
        oscLaw.rows (ENNReal.ofReal s) n ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih
    rw [← h] at hfin
    have h2 := (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 hfin).2).1
    intro hx
    apply h2
    rw [hx]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (mean_pos n)).ne'

/-- The first-step equation in real numbers, at `𝔰 > 1`:
`1 + oscMean n·Γ̄(R_{n+1}) + rt_n·Γ̄(R_0) = 𝔰·Γ̄(R_n)`, with `rt_0` read as `0`. Here `Γ̄` is the
discounted expected unit charge of the oscillating-tail law. -/
theorem chargeReal_eq {s : ℝ} (hs : 1 < s) (n : ℕ) :
    1 + oscMean n * chargeReal s (n + 1) + retAt n * chargeReal s 0 = s * chargeReal s n := by
  have h := one_add_meanMatrix_smul_discountedExpectedCharge (by linarith : 0 < s) n
  have hf := discountedExpectedCharge_ne_top hs
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h'
  unfold chargeReal
  rw [← h', retAt]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [if_true, add_zero, zero_mul]
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mean_pos 0).le, ENNReal.toReal_one]
  · simp only [if_neg hn]
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (hf _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)⟩),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mean_pos n).le, ENNReal.toReal_ofReal (ret_pos n).le,
      ENNReal.toReal_one]
    ring

theorem chargeReal_nonneg (s : ℝ) (n : ℕ) : 0 ≤ chargeReal s n := ENNReal.toReal_nonneg

/-- **The coefficients of the logarithm**: `a(R_0) = q_∞/(1 − F(1))` and
`a(R_{n+1}) = (a(R_n) − rt_n·a(R_0))/oscMean n`, the harmonic recursion of the mean matrix, with
`rt_0` read as `0`. -/
def logOrderCoeff : ℕ → ℝ
  | 0 => logOrderZero
  | n + 1 => (logOrderCoeff n - retAt n * logOrderZero) / oscMean n

theorem logOrderCoeff_succ (n : ℕ) :
    oscMean n * logOrderCoeff (n + 1) + retAt n * logOrderZero = logOrderCoeff n := by
  rw [logOrderCoeff, mul_div_cancel₀ _ (mean_pos n).ne']
  ring

/-- **The logarithmic order at every rule**: for every `n` there is `C` with
`|Γ̄^{γ_u,𝔰}(R_n) − a(R_n)·ln(1/(𝔰 − 1))| ≤ C` on `1 < 𝔰 ≤ 3/2`. Here `γ_u` is the unit charge and
the law is the oscillating-tail law. -/
theorem exists_abs_chargeReal_sub_le (n : ℕ) :
    ∃ C, ∀ s : ℝ, 1 < s → s ≤ 3 / 2 →
      |chargeReal s n - logOrderCoeff n * Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨C0, hC0⟩ := exists_abs_discountedExpectedCharge_zero_sub_le
  induction n with
  | zero => exact ⟨C0, hC0⟩
  | succ n ih =>
    obtain ⟨Cn, hCn⟩ := ih
    refine ⟨(3 / 2 * Cn + |logOrderCoeff n| + 1 + C0) / oscMean n, fun s hs hs2 => ?_⟩
    have hm := mean_pos n
    have heq := chargeReal_eq hs n
    set L := Real.log (1 / (s - 1))
    have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hsL : (s - 1) * L ≤ 1 := mul_log_inv_le_one (by linarith)
    have e : chargeReal s (n + 1) - logOrderCoeff (n + 1) * L =
        (s * (chargeReal s n - logOrderCoeff n * L) + (s - 1) * L * logOrderCoeff n - 1 -
          retAt n * (chargeReal s 0 - logOrderZero * L)) / oscMean n := by
      rw [eq_div_iff hm.ne']
      have h2 := logOrderCoeff_succ n
      linear_combination heq - L * h2
    rw [e, abs_div, abs_of_pos hm]
    refine div_le_div_of_nonneg_right ?_ hm.le
    have h1 := hCn s hs hs2
    have h0 := hC0 s hs hs2
    have hr0 := retAt_nonneg n
    have hr1 := retAt_le_one n
    have hCn0 : 0 ≤ Cn := (abs_nonneg _).trans h1
    have hb1 : |s * (chargeReal s n - logOrderCoeff n * L)| ≤ 3 / 2 * Cn := by
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg (chargeReal s n -
        logOrderCoeff n * L)]
    have hb2 : |(s - 1) * L * logOrderCoeff n| ≤ |logOrderCoeff n| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hL0)]
      nlinarith [abs_nonneg (logOrderCoeff n), mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hL0]
    have hb3 : |retAt n * (chargeReal s 0 - logOrderZero * L)| ≤ C0 := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans h0
    calc |s * (chargeReal s n - logOrderCoeff n * L) + (s - 1) * L * logOrderCoeff n - 1 -
        retAt n * (chargeReal s 0 - logOrderZero * L)| ≤
        |s * (chargeReal s n - logOrderCoeff n * L)| + |(s - 1) * L * logOrderCoeff n| + |1| +
          |retAt n * (chargeReal s 0 - logOrderZero * L)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by rw [abs_one]; linarith

/-- The discounted expected charge at `R_0` is at least `ln(1/(𝔰 − 1))` on `(1, 3/2]`. Here the
charge is the unit charge and the law is the oscillating-tail law. -/
theorem log_le_chargeReal_zero {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 3 / 2) :
    Real.log (1 / (s - 1)) ≤ chargeReal s 0 :=
  (ENNReal.ofReal_le_iff_le_toReal (discountedExpectedCharge_ne_top hs 0)).1
    (discountedExpectedCharge_bracket hs hs2).1

/-- **The coefficients are positive**: `a(R_n) > 0` at every `n`. -/
theorem logOrderCoeff_pos (n : ℕ) : 0 < logOrderCoeff n := by
  rcases n with _ | n
  · exact logOrderZero_pos
  obtain ⟨C, hC⟩ := exists_abs_chargeReal_sub_le (n + 1)
  have hr := ret_pos (n + 1)
  by_contra hneg
  have hneg := not_lt.1 hneg
  set δ := 2 / 3 * ret (n + 1) - logOrderCoeff (n + 1)
  have hδ : 0 < δ := by simp only [δ]; linarith
  set X := max 1 ((C + 1) / δ)
  have hX1 : 1 ≤ X := le_max_left _ _
  set s := 1 + Real.exp (-X)
  have he0 : 0 < Real.exp (-X) := Real.exp_pos _
  have he1 : Real.exp (-X) ≤ 1 / 2 := by
    have : Real.exp (-X) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    linarith
  have hs : 1 < s := by simp only [s]; linarith
  have hs2 : s ≤ 3 / 2 := by simp only [s]; linarith
  have hL : Real.log (1 / (s - 1)) = X := by
    simp only [s, add_sub_cancel_left, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have h1 := hC s hs hs2
  rw [hL] at h1
  have heq := chargeReal_eq hs (n + 1)
  have hlow := log_le_chargeReal_zero hs hs2
  rw [hL] at hlow
  have hm0 := (mean_pos (n + 1)).le
  have hgn := chargeReal_nonneg s (n + 1 + 1)
  have hG : 2 / 3 * ret (n + 1) * X ≤ chargeReal s (n + 1) := by
    have : retAt (n + 1) * chargeReal s 0 ≤ s * chargeReal s (n + 1) := by
      nlinarith [mul_nonneg hm0 hgn]
    simp only [retAt, if_neg (Nat.succ_ne_zero n)] at this
    have hsG : s * chargeReal s (n + 1) ≤ 3 / 2 * chargeReal s (n + 1) :=
      mul_le_mul_of_nonneg_right hs2 (chargeReal_nonneg _ _)
    nlinarith
  have hXδ : C + 1 ≤ δ * X := by
    have := le_max_right 1 ((C + 1) / δ)
    rw [div_le_iff₀ hδ] at this
    linarith
  have := (abs_le.1 h1).2
  simp only [δ] at hXδ
  nlinarith

/-- **The coefficients are harmonic**: `M_Q a = a`. Here the law is the oscillating-tail law. -/
theorem meanMatrix_smul_logOrderCoeff :
    oscillating.meanMatrix oscLaw.rows • (fun n => ENNReal.ofReal (logOrderCoeff n)) =
      fun n => ENNReal.ofReal (logOrderCoeff n) := by
  funext n
  rw [meanMatrix_oscLaw_smul_apply, ← logOrderCoeff_succ n, retAt]
  have h1 := (logOrderCoeff_pos (n + 1)).le
  have h0 := logOrderZero_pos.le
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [if_true, zero_mul, add_zero]
    rw [ENNReal.ofReal_mul (mean_pos 0).le]
  · simp only [if_neg hn]
    rw [ENNReal.ofReal_add (mul_nonneg (mean_pos n).le h1) (mul_nonneg (ret_pos n).le h0),
      ENNReal.ofReal_mul (mean_pos n).le, ENNReal.ofReal_mul (ret_pos n).le]
    rfl

/-! ### The read-off converges -/

theorem tendsto_log_inv_sub_one :
    Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    have hc : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
      have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    exact tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun s hs =>
      Set.mem_Ioi.2 (sub_pos.2 hs)⟩
  simp_rw [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)

theorem chargeReal_pos {s : ℝ} (hs : 1 < s) (n : ℕ) : 0 < chargeReal s n :=
  ENNReal.toReal_pos (discountedExpectedCharge_pos isPositiveCharge_unitCharge oscLaw
    ENNReal.ofReal_ne_top n).ne' (discountedExpectedCharge_ne_top hs n)

/-- **`Γ̄^{γ_u,𝔰}(R_n)/ln(1/(𝔰 − 1)) → a(R_n)`** as `𝔰 ↓ 1`. Here `γ_u` is the unit charge and the
law is the oscillating-tail law. -/
theorem tendsto_chargeReal_div_log (n : ℕ) :
    Tendsto (fun s => chargeReal s n / Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 (logOrderCoeff n)) := by
  obtain ⟨C, hC⟩ := exists_abs_chargeReal_sub_le n
  have hL := tendsto_log_inv_sub_one
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s ∧ s ≤ 3 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 3 / 2 by norm_num)] with s hs
    exact ⟨hs.1, hs.2.le⟩
  have hLpos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (s - 1)) :=
    hL.eventually (eventually_gt_atTop 0)
  have hsmall : Tendsto (fun s => C / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hdiff : Tendsto (fun s => chargeReal s n / Real.log (1 / (s - 1)) - logOrderCoeff n)
      (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hev, hLpos] with s hs hl
    rw [Real.norm_eq_abs, show chargeReal s n / Real.log (1 / (s - 1)) - logOrderCoeff n =
      (chargeReal s n - logOrderCoeff n * Real.log (1 / (s - 1))) / Real.log (1 / (s - 1)) by
        field_simp, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hC s hs.1 hs.2) hl.le
  simpa using hdiff.add_const (logOrderCoeff n)

theorem prodCharge_ofReal (γ : ∀ R, oscillating.Production R → ℝ≥0) {n : ℕ}
    (p : oscillating.Production n) (y : ℕ → ℝ) (hy : ∀ S, 0 ≤ y S) :
    oscillating.prodCharge γ (fun S => ENNReal.ofReal (y S)) p =
      ENNReal.ofReal ((γ n p : ℝ) + ∑ S ∈ (oscillating.mult n p).support,
        ((oscillating.mult n p S : ℕ) : ℝ) * y S) := by
  rw [prodCharge, ENNReal.ofReal_add (by positivity) (sum_nonneg fun S _ => by
    have := hy S; positivity), ENNReal.ofReal_sum_of_nonneg fun S _ => by
    have := hy S; positivity, ENNReal.ofReal_coe_nnreal]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- **The read-off converges at every rule**: as `𝔰 ↓ 1` the read-off at share scale `𝔰` tends, at
every rule and production, to the read-off at the zero function in place of the charge and the
harmonic vector `a`, `Q(p|R)·Σ_S c_p(S)a(S)/a(R)`. Here the charge is the unit charge and the law is
the oscillating-tail law. -/
theorem tendsto_shareScaleReadOff_osc (n : ℕ) (p : oscillating.Production n) :
    Tendsto (fun s : ℝ => oscillating.shareScaleReadOff oscillating.unitCharge
        (ENNReal.ofReal s) oscLaw n p) (𝓝[>] 1)
      (𝓝 (oscillating.lawFamily (fun _ _ => 0) oscLaw
        (fun m => ENNReal.ofReal (logOrderCoeff m)) n p)) := by
  set supp := (oscillating.mult n p).support
  set c : ℕ → ℝ := fun S => ((oscillating.mult n p S : ℕ) : ℝ)
  have hc : ∀ S, 0 ≤ c S := fun S => Nat.cast_nonneg _
  have ha := logOrderCoeff_pos n
  have hq := oscRow_nonneg n p
  have hL := tendsto_log_inv_sub_one
  -- the real limit
  have hlimR : Tendsto (fun s => oscRow n p * ((Real.log (1 / (s - 1)))⁻¹ +
      ∑ S ∈ supp, c S * (chargeReal s S / Real.log (1 / (s - 1)))) /
        (chargeReal s n / Real.log (1 / (s - 1)) * s)) (𝓝[>] 1)
      (𝓝 (oscRow n p * (0 + ∑ S ∈ supp, c S * logOrderCoeff S) / (logOrderCoeff n * 1))) := by
    refine (tendsto_const_nhds.mul (hL.inv_tendsto_atTop.add (tendsto_finsetSum _ fun S _ =>
      (tendsto_chargeReal_div_log S).const_mul (c S)))).div
      ((tendsto_chargeReal_div_log n).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      (by rw [mul_one]; exact ha.ne')
  have hval : oscillating.lawFamily (fun _ _ => 0) oscLaw
      (fun m => ENNReal.ofReal (logOrderCoeff m)) n p =
      ENNReal.ofReal (oscRow n p * (0 + ∑ S ∈ supp, c S * logOrderCoeff S) /
        (logOrderCoeff n * 1)) := by
    rw [lawFamily_apply, prodCharge_ofReal _ p _ fun S => (logOrderCoeff_pos S).le]
    change ENNReal.ofReal (oscRow n p) * _ / _ = _
    rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_div_of_pos ha, mul_one]
    simp [c, supp]
  rw [hval]
  refine (ENNReal.tendsto_ofReal hlimR).congr' ?_
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s ∧ s < 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    exact hs
  filter_upwards [hev] with s hs
  have hs0 : 0 < s := by linarith
  have hl : 0 < Real.log (1 / (s - 1)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hG := chargeReal_pos hs.1 n
  have hfin := discountedExpectedCharge_ne_top hs.1
  have hΓ : oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
      (ENNReal.ofReal s) = fun m => ENNReal.ofReal (chargeReal s m) := funext fun m =>
    (ENNReal.ofReal_toReal (hfin m)).symm
  rw [shareScaleReadOff, lawFamily_apply, hΓ, prodCharge_ofReal _ p _ fun S =>
    chargeReal_nonneg s S]
  change _ = ENNReal.ofReal (oscRow n p) * _ / _ / _
  rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_div_of_pos hG, ← ENNReal.ofReal_div_of_pos hs0]
  congr 1
  have hsum : ∑ S ∈ supp, c S * (chargeReal s S / Real.log (1 / (s - 1))) =
      (∑ S ∈ supp, c S * chargeReal s S) / Real.log (1 / (s - 1)) := by
    rw [sum_div]
    exact sum_congr rfl fun S _ => by ring
  rw [hsum]
  simp only [unitCharge, NNReal.coe_one]
  field_simp
  rfl

/-- **At `R_0` the read-off tends to `(1/2, 1/2, 0)`.** Here the charge is the unit charge and the
law is the oscillating-tail law. -/
theorem tendsto_shareScaleReadOff_osc_zero (p : oscillating.Production 0) :
    Tendsto (fun s : ℝ => oscillating.shareScaleReadOff oscillating.unitCharge
        (ENNReal.ofReal s) oscLaw 0 p) (𝓝[>] 1) (𝓝 ((![2⁻¹, 2⁻¹, 0] : Fin 3 → ℝ≥0∞) p)) := by
  have h := tendsto_shareScaleReadOff_osc 0 p
  rwa [lawFamily_zero_oscLaw_zero meanMatrix_smul_logOrderCoeff
    (ENNReal.ofReal_pos.2 (logOrderCoeff_pos 0)).ne' ENNReal.ofReal_ne_top] at h

/-- **At `R_1` the read-off tends to `(15/16, 1/16, 0)`.** Here the charge is the unit charge and
the law is the oscillating-tail law. -/
theorem tendsto_shareScaleReadOff_osc_one (p : oscillating.Production 1) :
    Tendsto (fun s : ℝ => oscillating.shareScaleReadOff oscillating.unitCharge
        (ENNReal.ofReal s) oscLaw 1 p) (𝓝[>] 1)
      (𝓝 ((![15 / 16, 16⁻¹, 0] : Fin 3 → ℝ≥0∞) p)) := by
  have h := tendsto_shareScaleReadOff_osc 1 p
  rwa [lawFamily_zero_oscLaw_one meanMatrix_smul_logOrderCoeff
    (ENNReal.ofReal_pos.2 (logOrderCoeff_pos 0)).ne' ENNReal.ofReal_ne_top] at h

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars

end
