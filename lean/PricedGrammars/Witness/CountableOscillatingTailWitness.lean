/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Countable.Law
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# An irreducible law with an oscillating tail: a logarithmic order at share scale one

The skeleton `R_0 → ⟨R_1⟩⟨R_1⟩ | ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_0⟩ | a` (`n ≥ 1`) at the law
`(1/4, 1/2, 1/4)` at `R_0` and `(p_n − rt_n, rt_n, 1 − p_n)` at `R_n`, with `rt_n = 2^{−(n+3)}`,
`p_n = Tl_{n+1}/Tl_n` and the oscillating tail `Tl_n = (1 + (1/5)·sin(2π·ln(n+1)/ln 4))/(n+1)`.
The tail decreases (its derivative has the sign of `(c/5)cos θ − (1/5)sin θ − 1 < 0`,
`c = π/ln 2 < 23/5`), so the law is proper. The mean matrix is irreducible. Cut at `R_0`, the
generation sums from `R_0` before the first return are `Π_{j<k} mean_j`, between `1/(k+1)` and
`(12/5)/(k+1)`, and the first returns have total mass at most `1/4`. So, by the factorisation of
the row sums at the last visit to `R_0`, the discounted expected unit charge at `R_0` satisfies
`ln(1/(𝔰 − 1)) ≤ Γ̄^{γ_u,𝔰}_Q(R_0) ≤ (32/5)·ln(1/(𝔰 − 1))` on `1 < 𝔰 ≤ 3/2`: a logarithmic order,
and no power order.

## Main definitions

* `tailFun`, `tail` — the oscillating tail, on the reals and at the rules.
* `pass`, `ret`, `oscMean` — `p_n`, `rt_n` and the climbing mean (`1` at `R_0`,
  `p_n − rt_n` else).
* `oscillating` — the skeleton (productions `Fin 3`); `oscRow`, `oscLaw` — the law.

## Main results

* `antitoneOn_tailFun`, `tail_antitone`, `tail_mem`, `tail_zero`, `tail_one` — the tail decreases,
  lies in `[(4/5)/(n+1), (6/5)/(n+1)]`, `Tl_0 = 1`, `Tl_1 = 1/2`.
* `meanMatrix_oscillating_apply`, `isIrreducible_meanMatrix_oscillating` — the mean matrix,
  irreducible.
* `taboo_pow_smul_one`, `prod_mean_le`, `inv_succ_le_prod_mean` — the taboo row sums at `R_0` are
  `Π_{j<k} mean_j ∈ [1/(k+1), 2·Tl_k]`.
* `firstReturn_le`, `one_le_transitionSeries_and_le` — first-return mass at most `1/4`; the
  return series at `R_0` lies in `[1, 4/3]` up to `1`.
* `discountedExpectedCharge_oscLaw_eq` —
  `Γ̄^{γ_u,𝔰}(R_0) = P_{00}(1/𝔰)·Σ_k (Π_{j<k} mean_j)𝔰^{−(k+1)}`.
* `discountedExpectedCharge_bracket` — `1 < 𝔰 ≤ 3/2`:
  `ln(1/(𝔰 − 1)) ≤ Γ̄^{γ_u,𝔰}_Q(R_0) ≤ (32/5)·ln(1/(𝔰 − 1))`.
* `not_powerOrder` — no `α`, `c > 0`, `C` bracket it by `c·(𝔰 − 1)^{−α}` and `C·(𝔰 − 1)^{−α}`
  on `(1, 3/2]`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The renewal factorisation** `NonnegKernel.rowSumSeries_eq_mul` (row sums = return series ×
  taboo row sums) and `NonnegKernel.evalENNReal_transitionSeries_self` (the return series as the
  geometric series of the first-return mass) carry the bracket;
  `CountableSkeleton.discountedExpectedCharge_unitCharge_apply` reads the charge as the row-sum
  series at `1/𝔰`.
* **The series** `Σ_k x^{k+1}/(k+1) = −ln(1 − x)` is Mathlib's
  `Real.hasSum_pow_div_log_of_abs_lt_one`.

## Scope

This module is a witness: one hand-built skeleton with infinitely many rules and one law; nothing
here is a result about every admissible grammar. Its finishing, expected size, local rate,
R-positivity and global rate are not stated here; the constants `1` and `32/5` are not claimed
sharp.

## Tags

witness, countable skeleton, oscillating tail, discounted expected charge, share scale, renewal,
order
-/

@[expose] public section

noncomputable section

open Finset Real

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

/-- **The oscillating tail** `Tl_n = (1 + (1/5)·sin(2π·ln(n+1)/ln 4))/(n+1)`, as a function of a
real variable; at `x = −1` the quotient reads `0`. -/
def tailFun (x : ℝ) : ℝ := (1 + 5⁻¹ * Real.sin (2 * π * Real.log (x + 1) / Real.log 4)) / (x + 1)

/-- The tail at the rules: `Tl_n`. -/
def tail (n : ℕ) : ℝ := tailFun n

/-- **The oscillating tail starts at one**: `Tl_0 = 1`. -/
theorem tail_zero : tail 0 = 1 := by simp [tail, tailFun]

/-- **The oscillating tail at `1` is one half**: `Tl_1 = 1/2`. -/
theorem tail_one : tail 1 = 2⁻¹ := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [tail, tailFun, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, h4]
  rw [show 2 * π * Real.log 2 / (2 * Real.log 2) = π by field_simp, Real.sin_pi]
  norm_num

/-- The tail lies between `(4/5)/(n+1)` and `(6/5)/(n+1)`. -/
theorem tail_mem (n : ℕ) : 4 / 5 / ((n : ℝ) + 1) ≤ tail n ∧ tail n ≤ 6 / 5 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := Real.neg_one_le_sin (2 * π * Real.log ((n : ℝ) + 1) / Real.log 4)
  have h2 := Real.sin_le_one (2 * π * Real.log ((n : ℝ) + 1) / Real.log 4)
  simp only [tail, tailFun]
  constructor <;> gcongr <;> linarith

theorem tail_pos (n : ℕ) : 0 < tail n :=
  lt_of_lt_of_le (by positivity) (tail_mem n).1

/-- `π/ln 2 < 23/5`, through `π < 3.15` and `ln 2 > 0.6931`. -/
theorem pi_div_log_two_lt : π / Real.log 2 < 23 / 5 := by
  have hl := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith [Real.pi_lt_d2]

/-- **The tail decreases** on `[0, ∞)`: its derivative is
`((c/5)·cos θ − (1/5)·sin θ − 1)/(x+1)²` with `c = 2π/ln 4 = π/ln 2 < 5`, and
`c·cos θ − sin θ ≤ √(c² + 1) < 5`. -/
theorem antitoneOn_tailFun : AntitoneOn tailFun (Set.Ici 0) := by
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
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun x hx => (hderiv x (by rw [interior_Ici] at hx; simp at hx; linarith)).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  have hx1 : 0 < x + 1 := by simp at hx; linarith
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  set θ := c * Real.log (x + 1)
  have hcs : c * Real.cos θ - Real.sin θ ≤ 5 := by
    have hid : (c * Real.cos θ - Real.sin θ) ^ 2 + (c * Real.sin θ + Real.cos θ) ^ 2 =
        c ^ 2 + 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_nonneg (c * Real.sin θ + Real.cos θ)]
  rw [show 5⁻¹ * (Real.cos θ * (c * (x + 1)⁻¹)) * (x + 1) = 5⁻¹ * c * Real.cos θ by
    field_simp]
  linarith

/-- **The tail is nonincreasing** at the rules. -/
theorem tail_antitone : Antitone tail := fun a b hab =>
  antitoneOn_tailFun (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b))
    (by exact_mod_cast hab)

/-- **The pass probability** `p_n = Tl_{n+1}/Tl_n`. -/
def pass (n : ℕ) : ℝ := tail (n + 1) / tail n

/-- **The return probability** `rt_n = 2^{−(n+3)}`. -/
def ret (n : ℕ) : ℝ := (2 ^ (n + 3))⁻¹

theorem pass_le_one (n : ℕ) : pass n ≤ 1 :=
  (div_le_one (tail_pos n)).mpr (tail_antitone (Nat.le_succ n))

theorem one_third_le_pass (n : ℕ) : 3⁻¹ ≤ pass n := by
  obtain ⟨h1, -⟩ := tail_mem (n + 1)
  obtain ⟨-, h2⟩ := tail_mem n
  rw [pass, le_div_iff₀ (tail_pos n)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at h1
  calc 3⁻¹ * tail n ≤ 3⁻¹ * (6 / 5 / ((n : ℝ) + 1)) := by gcongr
    _ ≤ 4 / 5 / ((n : ℝ) + 1 + 1) := by
        rw [show 3⁻¹ * (6 / 5 / ((n : ℝ) + 1)) = 2 / 5 / ((n : ℝ) + 1) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ tail (n + 1) := h1

theorem ret_pos (n : ℕ) : 0 < ret n := by unfold ret; positivity

theorem ret_le (n : ℕ) : ret n ≤ 8⁻¹ := by
  unfold ret
  rw [inv_le_inv₀ (by positivity) (by norm_num), pow_add]
  have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := n)
  nlinarith

/-- The mean number of children at the next rule: `1` at `R_0`, `p_n − rt_n` at `R_n`, `n ≥ 1`. -/
def oscMean (n : ℕ) : ℝ := if n = 0 then 1 else pass n - ret n

theorem mean_pos (n : ℕ) : 0 < oscMean n := by
  unfold oscMean
  split_ifs
  · exact one_pos
  · linarith [one_third_le_pass n, ret_le n]

theorem mean_le_one (n : ℕ) : oscMean n ≤ 1 := by
  unfold oscMean
  split_ifs
  · exact le_rfl
  · linarith [pass_le_one n, ret_pos n]

/-- **The skeleton** `R_0 → ⟨R_1⟩⟨R_1⟩ | ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_0⟩ | a` (`n ≥ 1`):
productions `Fin 3` at every rule. -/
abbrev oscillating : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := if p = 0 then Finsupp.single (n + 1) (if n = 0 then 2 else 1)
    else if p = 1 then (if n = 0 then Finsupp.single 1 1 else Finsupp.single 0 1) else 0

/-- The rows as real numbers: `(1/4, 1/2, 1/4)` at `R_0`, `(p_n − rt_n, rt_n, 1 − p_n)` at
`R_n`, `n ≥ 1`. -/
def oscRow (n : ℕ) (p : Fin 3) : ℝ :=
  if n = 0 then (if p = 0 then 4⁻¹ else if p = 1 then 2⁻¹ else 4⁻¹)
  else (if p = 0 then pass n - ret n else if p = 1 then ret n else 1 - pass n)

theorem oscRow_nonneg (n : ℕ) (p : Fin 3) : 0 ≤ oscRow n p := by
  unfold oscRow
  have h1 := one_third_le_pass n
  have h2 := ret_le n
  have h3 := pass_le_one n
  have h4 := ret_pos n
  split_ifs <;> norm_num <;> linarith

theorem sum_oscRow (n : ℕ) : ∑ p : Fin 3, oscRow n p = 1 := by
  rw [Fin.sum_univ_three]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  by_cases hn : n = 0
  · simp only [oscRow, hn, if_true, h20, h21, h10, if_false]
    norm_num
  · simp only [oscRow, hn, if_true, h20, h21, h10, if_false]
    ring

/-- **The law of the oscillating tail.** -/
def oscLaw : oscillating.ProperLaw where
  productionLaw n := ⟨fun p => ENNReal.ofReal (oscRow n p), ENNReal.summable.hasSum_iff.mpr (by
    change ∑' p : Fin 3, ENNReal.ofReal (oscRow n p) = 1
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => oscRow_nonneg n p, sum_oscRow,
      ENNReal.ofReal_one])⟩

theorem oscLaw_rows (n : ℕ) (p : oscillating.Production n) :
    oscLaw.rows n p = ENNReal.ofReal (oscRow n p) := rfl

/-- **The mean matrix**: `M(R_n, R_{n+1})` is the mean `1` or `p_n − rt_n`, `M(R_n, R_0) = rt_n` for
`n ≥ 1`, every other entry zero. Here the law is the oscillating-tail law. -/
theorem meanMatrix_oscillating_apply (n S : ℕ) :
    oscillating.meanMatrix oscLaw.rows n S =
      (if S = n + 1 then ENNReal.ofReal (oscMean n) else 0) +
        (if S = 0 ∧ n ≠ 0 then ENNReal.ofReal (ret n) else 0) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  rw [CountableSkeleton.meanMatrix_apply, tsum_fintype, Fin.sum_univ_three]
  simp only [oscLaw_rows, oscRow, oscMean, if_true, h20, h21, h10, if_false, Finsupp.single_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  by_cases hn : n = 0
  · subst hn
    by_cases hS : S = 1
    · subst hS; norm_num
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
        (by norm_num) (by norm_num)]
      norm_num
    · simp [hS, Ne.symm hS]
  · by_cases hS : S = n + 1
    · subst hS; simp [hn]
    · by_cases hS0 : S = 0
      · subst hS0; simp [hn]
      · simp [hn, hS, hS0, Ne.symm hS]

/-- The taboo kernel at `R_0` climbs one rule at a time. Here the law is the oscillating-tail law.
-/
theorem taboo_apply (i S : ℕ) :
    (oscillating.meanMatrix oscLaw.rows).taboo {0} i S =
      if S = i + 1 then ENNReal.ofReal (oscMean i) else 0 := by
  by_cases hS : S = 0
  · subst hS
    rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), if_neg (Nat.succ_ne_zero i).symm]
  · rw [NonnegKernel.taboo_apply_of_notMem _ (show S ∉ ({0} : Set ℕ) by simpa using hS),
      meanMatrix_oscillating_apply]
    simp [hS]

/-- **The powers of the taboo kernel**: `k` climbing steps from `R_i`, of mass
`Π_{j<k} oscMean(i + j)`. Here the law is the oscillating-tail law. -/
theorem taboo_pow_apply_oscillating (k i S : ℕ) :
    ((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ k) i S =
      if S = i + k then ∏ j ∈ range k, ENNReal.ofReal (oscMean (i + j)) else 0 := by
  induction k generalizing S with
  | zero => simp [NonnegKernel.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (i + k) fun T hT => by
      rw [ih, if_neg hT, zero_mul]]
    rw [ih, if_pos rfl, taboo_apply, prod_range_succ]
    by_cases hS : S = i + (k + 1)
    · rw [if_pos (by omega), if_pos hS]
    · rw [if_neg (by omega), if_neg hS, mul_zero]

/-- **The taboo row sums at `R_0`**: `Π_{j<k} oscMean(j)`. Here the law is the oscillating-tail law.
-/
theorem taboo_pow_smul_one (k : ℕ) :
    ((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ k • fun _ => (1 : ℝ≥0∞)) 0 =
      ENNReal.ofReal (∏ j ∈ range k, oscMean j) := by
  rw [NonnegKernel.smul_apply, tsum_eq_single k fun T hT => by
    rw [taboo_pow_apply_oscillating, if_neg (by omega), zero_mul]]
  rw [taboo_pow_apply_oscillating, if_pos (by omega), mul_one,
    ENNReal.ofReal_prod_of_nonneg fun j _ => (mean_pos j).le]
  simp

/-- The first returns to `R_0` at step `n + 1` have mass at most `rt_n`. Here the law is the
oscillating-tail law. -/
theorem taboo_pow_mul_apply_le (n : ℕ) :
    ((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ n * oscillating.meanMatrix oscLaw.rows) 0 0 ≤
      ENNReal.ofReal (ret n) := by
  rw [NonnegKernel.mul_apply, tsum_eq_single n fun T hT => by
    rw [taboo_pow_apply_oscillating, if_neg (by omega), zero_mul]]
  rw [taboo_pow_apply_oscillating, if_pos (by omega), meanMatrix_oscillating_apply,
    if_neg (by omega), zero_add]
  have hp : ∏ j ∈ range n, ENNReal.ofReal (oscMean (0 + j)) ≤ 1 :=
    prod_le_one' fun j _ => ENNReal.ofReal_le_one.mpr (mean_le_one _)
  calc _ ≤ 1 * ENNReal.ofReal (ret n) := by
        gcongr
        split_ifs <;> simp
    _ = _ := one_mul _

/-- `Σ_n rt_n = 1/4`. -/
theorem tsum_ret : ∑' n, ENNReal.ofReal (ret n) = 4⁻¹ := by
  have h : ∀ n, ENNReal.ofReal (ret n) = 8⁻¹ * 2⁻¹ ^ n := fun n => by
    rw [ret, ENNReal.ofReal_inv_of_pos (by positivity), pow_add, ENNReal.ofReal_mul
      (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), ENNReal.inv_pow, mul_comm]
    norm_num
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
  simp [ENNReal.toReal_inv]
  norm_num

/-- **The first-return mass at `R_0` is at most `1/4`**, and so is the first-return series at every
argument up to `1`. Here the law is the oscillating-tail law. -/
theorem firstReturn_le (z : ℝ≥0∞) (hz : z ≤ 1) :
    ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0).evalENNReal z ≤ 4⁻¹ := by
  calc _ ≤ ((oscillating.meanMatrix oscLaw.rows).firstReturnSeries 0).evalENNReal 1 :=
        PowerSeries.evalENNReal_mono_right _ hz
    _ = ∑' n, ((oscillating.meanMatrix oscLaw.rows).taboo {0} ^ n *
          oscillating.meanMatrix oscLaw.rows) 0 0 := by
        rw [PowerSeries.evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable]
        simp [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
          NonnegKernel.coeff_zero_firstPassageSeries]
    _ ≤ ∑' n, ENNReal.ofReal (ret n) := ENNReal.tsum_le_tsum taboo_pow_mul_apply_le
    _ = 4⁻¹ := tsum_ret

theorem pass_mul_tail (n : ℕ) : pass n * tail n = tail (n + 1) := by
  rw [pass, div_mul_cancel₀ _ (tail_pos n).ne']

theorem prod_mean_nonneg (k : ℕ) : 0 ≤ ∏ j ∈ range k, oscMean j :=
  prod_nonneg fun j _ => (mean_pos j).le

/-- **The taboo row sums are at most `2·Tl_k`.** Here the law is the oscillating-tail law. -/
theorem prod_mean_le (k : ℕ) : ∏ j ∈ range k, oscMean j ≤ 2 * tail k := by
  induction k with
  | zero => simp [tail_zero]
  | succ k ih =>
    rw [prod_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [oscMean, tail_one]
    · have hm : oscMean k ≤ pass k := by
        simp only [oscMean, if_neg hk.ne']; linarith [ret_pos k]
      calc (∏ j ∈ range k, oscMean j) * oscMean k ≤ 2 * tail k * pass k :=
            mul_le_mul ih hm (mean_pos k).le (by linarith [tail_pos k])
        _ = 2 * tail (k + 1) := by rw [mul_assoc, mul_comm (tail k), pass_mul_tail]

/-- `Σ_{j<k} rt_{j+1} ≤ 1/8`. -/
theorem sum_ret_succ_le (k : ℕ) : ∑ j ∈ range k, ret (j + 1) ≤ 8⁻¹ := by
  have h : ∀ k, ∑ j ∈ range k, ret (j + 1) = 8⁻¹ * (1 - (2⁻¹ : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, ret]
      have hx : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination (-8 : ℝ) * hx
  rw [h]
  have : (0 : ℝ) ≤ 2⁻¹ ^ k := by positivity
  linarith

/-- The lower product bound along the climb. -/
theorem prod_mean_succ_ge (k : ℕ) :
    2 * tail (k + 1) * (1 - 3 * ∑ j ∈ range k, ret (j + 1)) ≤ ∏ j ∈ range (k + 1), oscMean j := by
  induction k with
  | zero => simp [oscMean, tail_one]
  | succ k ih =>
    rw [prod_range_succ (fun j => oscMean j) (k + 1), sum_range_succ]
    set B := 1 - 3 * ∑ j ∈ range k, ret (j + 1)
    have hB : 0 ≤ B := by linarith [sum_ret_succ_le k]
    have hB1 : B ≤ 1 := by
      have : 0 ≤ ∑ j ∈ range k, ret (j + 1) := sum_nonneg fun j _ => (ret_pos _).le
      linarith
    have hp := one_third_le_pass (k + 1)
    have hr := ret_pos (k + 1)
    have hm : pass (k + 1) * (1 - 3 * ret (k + 1)) ≤ oscMean (k + 1) := by
      simp only [oscMean, if_neg (Nat.succ_ne_zero k)]
      nlinarith
    have ht := tail_pos (k + 1)
    have hm0 : 0 ≤ pass (k + 1) * (1 - 3 * ret (k + 1)) := by
      have := ret_le (k + 1); nlinarith
    calc 2 * tail (k + 1 + 1) * (1 - 3 * (∑ j ∈ range k, ret (j + 1) + ret (k + 1)))
        = 2 * tail (k + 1) * pass (k + 1) * (B - 3 * ret (k + 1)) := by
          rw [← pass_mul_tail (k + 1)]; ring
      _ ≤ 2 * tail (k + 1) * B * (pass (k + 1) * (1 - 3 * ret (k + 1))) := by
          have h0 : 0 ≤ 2 * tail (k + 1) * pass (k + 1) := by positivity
          have h1 := mul_nonneg h0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * ret (k + 1))
            (by linarith : 0 ≤ 1 - B))
          nlinarith
      _ ≤ (∏ j ∈ range (k + 1), oscMean j) * oscMean (k + 1) :=
          mul_le_mul ih hm hm0 (prod_mean_nonneg _)

/-- **The taboo row sums are at least `1/(k+1)`.** Here the law is the oscillating-tail law. -/
theorem inv_succ_le_prod_mean (k : ℕ) : ((k : ℝ) + 1)⁻¹ ≤ ∏ j ∈ range k, oscMean j := by
  rcases k with _ | k
  · simp
  · refine le_trans ?_ (prod_mean_succ_ge k)
    have h1 := (tail_mem (k + 1)).1
    have h2 := sum_ret_succ_le k
    push_cast at h1 ⊢
    have hk : (0 : ℝ) < k + 1 + 1 := by positivity
    have ht := tail_pos (k + 1)
    calc ((k : ℝ) + 1 + 1)⁻¹ = 2 * (4 / 5 / ((k : ℝ) + 1 + 1)) * (5 / 8) := by
          field_simp; ring
      _ ≤ 2 * tail (k + 1) * (1 - 3 * ∑ j ∈ range k, ret (j + 1)) := by
          gcongr
          linarith

/-- **The mean matrix is irreducible**: every rule returns to `R_0`, which climbs to every rule.
Here the law is the oscillating-tail law. -/
theorem isIrreducible_meanMatrix_oscillating :
    (oscillating.meanMatrix oscLaw.rows).IsIrreducible := by
  have hup : ∀ k, oscillating.meanMatrix oscLaw.rows k (k + 1) ≠ 0 := fun k => by
    rw [meanMatrix_oscillating_apply, if_pos rfl]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mean_pos k)) le_self_add).ne'
  have hdown : ∀ k, oscillating.meanMatrix oscLaw.rows (k + 1) 0 ≠ 0 := fun k => by
    rw [meanMatrix_oscillating_apply, if_neg (by omega), zero_add,
      if_pos (⟨rfl, Nat.succ_ne_zero k⟩ : (0 : ℕ) = 0 ∧ k + 1 ≠ 0)]
    exact (ENNReal.ofReal_pos.mpr (ret_pos _)).ne'
  have hclimb : ∀ j, Relation.TransGen
      (fun a b => oscillating.meanMatrix oscLaw.rows a b ≠ 0) 0 (j + 1) := by
    intro j
    induction j with
    | zero => exact .single (hup 0)
    | succ j ih => exact .tail ih (hup (j + 1))
  have hzero : ∀ i, Relation.TransGen
      (fun a b => oscillating.meanMatrix oscLaw.rows a b ≠ 0) i 0 := by
    intro i
    rcases i with _ | i
    · exact .tail (hclimb 0) (hdown 0)
    · exact .single (hdown i)
  intro i j
  rcases j with _ | j
  · exact hzero i
  · exact (hzero i).trans (hclimb j)

/-- The return series at `R_0` is between `1` and `4/3` at every argument up to `1`. Here the law is
the oscillating-tail law. -/
theorem one_le_transitionSeries_and_le (z : ℝ≥0∞) (hz : z ≤ 1) :
    1 ≤ ((oscillating.meanMatrix oscLaw.rows).transitionSeries 0 0).evalENNReal z ∧
      ((oscillating.meanMatrix oscLaw.rows).transitionSeries 0 0).evalENNReal z ≤ 4 / 3 := by
  rw [NonnegKernel.evalENNReal_transitionSeries_self]
  refine ⟨le_trans (by simp) (ENNReal.le_tsum 0), ?_⟩
  calc _ ≤ ∑' k : ℕ, (4⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.tsum_le_tsum fun k => pow_le_pow_left₀ zero_le (firstReturn_le z hz) k
    _ = 4 / 3 := by
        have h4 : (4⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
        rw [ENNReal.tsum_geometric, ← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h4).ne')
          (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_inv,
          ENNReal.toReal_sub_of_le (by simp) (by simp)]
        simp [ENNReal.toReal_inv]
        norm_num

/-- **The renewal factorisation**: `Γ̄^{γ_u,𝔰}(R_0) = 𝔰^{−1}·P_{00}(1/𝔰)·T(1/𝔰)`, with `P_{00}` the
return series at `R_0` and `T(z) = Σ_k (Π_{j<k} oscMean j) z^k` the taboo row sums. Here `γ_u` is
the unit charge and the law is the oscillating-tail law. -/
theorem discountedExpectedCharge_oscLaw_eq (s : ℝ≥0∞) :
    oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows s 0 =
      ((oscillating.meanMatrix oscLaw.rows).transitionSeries 0 0).evalENNReal s⁻¹ *
        ∑' k : ℕ, ENNReal.ofReal (∏ j ∈ range k, oscMean j) * s⁻¹ ^ (k + 1) := by
  rw [discountedExpectedCharge_unitCharge_apply, NonnegKernel.rowSumSeries_eq_mul,
    PowerSeries.evalENNReal_mul]
  have hT : s⁻¹ * ((oscillating.meanMatrix oscLaw.rows).tabooRowSumSeries 0).evalENNReal s⁻¹ =
      ∑' k : ℕ, ENNReal.ofReal (∏ j ∈ range k, oscMean j) * s⁻¹ ^ (k + 1) := by
    rw [PowerSeries.evalENNReal_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [NonnegKernel.coeff_tabooRowSumSeries, taboo_pow_smul_one, pow_succ]
    ring
  rw [← hT]
  ring

/-- `Σ_k x^{k+1}/(k+1) = −ln(1 − x)` in `[0, ∞]`, `0 ≤ x < 1`. -/
theorem tsum_ofReal_pow_succ_div (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' k : ℕ, ENNReal.ofReal (x ^ (k + 1) / ((k : ℝ) + 1)) =
      ENNReal.ofReal (-Real.log (1 - x)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h.summable, h.tsum_eq]

/-- **The logarithmic bracket**: at `1 < 𝔰 ≤ 3/2`,
`ln(1/(𝔰 − 1)) ≤ Γ̄^{γ_u,𝔰}_Q(R_0) ≤ (32/5)·ln(1/(𝔰 − 1))`. Here `γ_u` is the unit charge and the
law is the oscillating-tail law. -/
theorem discountedExpectedCharge_bracket {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 3 / 2) :
    ENNReal.ofReal (Real.log (1 / (s - 1))) ≤
        oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
          (ENNReal.ofReal s) 0 ∧
      oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
          (ENNReal.ofReal s) 0 ≤ ENNReal.ofReal (32 / 5 * Real.log (1 / (s - 1))) := by
  have hs0 : 0 < s := by linarith
  set x := s⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hs
  have hz : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal x := (ENNReal.ofReal_inv_of_pos hs0).symm
  have hz1 : ENNReal.ofReal x ≤ 1 := ENNReal.ofReal_le_one.mpr hx1.le
  -- the logarithm
  set L := -Real.log (1 - x)
  have hL : L = Real.log s + Real.log (1 / (s - 1)) := by
    have h1 : 1 - x = (s - 1) / s := by rw [hx]; field_simp
    rw [show L = -Real.log (1 - x) from rfl, h1, Real.log_div (by linarith) hs0.ne',
      one_div, Real.log_inv]
    ring
  have hlog2 : Real.log 2 ≤ Real.log (1 / (s - 1)) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs.le
  have hls2 : Real.log s ≤ Real.log 2 := Real.log_le_log hs0 (by linarith)
  have hlog0 : 0 ≤ Real.log (1 / (s - 1)) := le_trans (Real.log_nonneg (by norm_num)) hlog2
  -- the taboo sum against `L`
  have hT_lo : ENNReal.ofReal L ≤
      ∑' k : ℕ, ENNReal.ofReal (∏ j ∈ range k, oscMean j) * ENNReal.ofReal x ^ (k + 1) := by
    rw [← tsum_ofReal_pow_succ_div x hx0 hx1]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofReal_pow hx0, ← ENNReal.ofReal_mul (prod_mean_nonneg k)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_succ_le_prod_mean k) (pow_nonneg hx0 _)
  have hT_hi : ∑' k : ℕ, ENNReal.ofReal (∏ j ∈ range k, oscMean j) * ENNReal.ofReal x ^ (k + 1) ≤
      ENNReal.ofReal (12 / 5 * L) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← tsum_ofReal_pow_succ_div x hx0 hx1,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofReal_pow hx0, ← ENNReal.ofReal_mul (prod_mean_nonneg k),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hb : ∏ j ∈ range k, oscMean j ≤ 12 / 5 / ((k : ℝ) + 1) :=
      (prod_mean_le k).trans (by
        have := (tail_mem k).2
        have e : 12 / 5 / ((k : ℝ) + 1) = 2 * (6 / 5 / ((k : ℝ) + 1)) := by ring
        linarith)
    calc (∏ j ∈ range k, oscMean j) * x ^ (k + 1) ≤ 12 / 5 / ((k : ℝ) + 1) * x ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg hx0 _)
      _ = 12 / 5 * (x ^ (k + 1) / ((k : ℝ) + 1)) := by ring
  obtain ⟨hP1, hP2⟩ := one_le_transitionSeries_and_le _ hz1
  rw [discountedExpectedCharge_oscLaw_eq, hz]
  constructor
  · calc ENNReal.ofReal (Real.log (1 / (s - 1))) ≤ ENNReal.ofReal L :=
          ENNReal.ofReal_le_ofReal (by rw [hL]; linarith)
      _ ≤ 1 * ENNReal.ofReal L := (one_mul _).ge
      _ ≤ _ := mul_le_mul' hP1 hT_lo
  · calc _ ≤ 4 / 3 * ENNReal.ofReal (12 / 5 * L) := mul_le_mul' hP2 hT_hi
      _ = ENNReal.ofReal (16 / 5 * L) := by
          rw [show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hL]; nlinarith)

/-- **No power order**: no exponent `α` and constants `0 < c`, `C` give
`c·(𝔰 − 1)^{−α} ≤ Γ̄^{γ_u,𝔰}_Q(R_0) ≤ C·(𝔰 − 1)^{−α}` on `(1, 3/2]`. Here `γ_u` is the unit charge
and the law is the oscillating-tail law. -/
theorem not_powerOrder (α c C : ℝ) (hc : 0 < c) :
    ¬ ∀ s : ℝ, 1 < s → s ≤ 3 / 2 →
      ENNReal.ofReal (c * (s - 1) ^ (-α)) ≤
          oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
            (ENNReal.ofReal s) 0 ∧
        oscillating.discountedExpectedCharge oscillating.unitCharge oscLaw.rows
            (ENNReal.ofReal s) 0 ≤ ENNReal.ofReal (C * (s - 1) ^ (-α)) := by
  intro h
  -- at `s = 1 + 1/t`, `t ≥ 2`
  have key : ∀ t : ℝ, 2 ≤ t →
      (Real.log t ≤ C * t ^ α ∨ Real.log t ≤ 0) ∧ c * t ^ α ≤ 32 / 5 * Real.log t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hs1 : 1 < 1 + t⁻¹ := by simp [ht0]
    have hs2 : 1 + t⁻¹ ≤ 3 / 2 := by
      have : t⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) ht
      linarith
    obtain ⟨hlo, hhi⟩ := h (1 + t⁻¹) hs1 hs2
    obtain ⟨blo, bhi⟩ := discountedExpectedCharge_bracket hs1 hs2
    have he : (1 + t⁻¹ - 1) ^ (-α) = t ^ α := by
      rw [add_sub_cancel_left, Real.rpow_neg (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le,
        inv_inv]
    have hl : Real.log (1 / (1 + t⁻¹ - 1)) = Real.log t := by
      rw [add_sub_cancel_left, one_div, inv_inv]
    rw [he] at hlo hhi
    rw [hl] at blo bhi
    have h1 := (ENNReal.ofReal_le_ofReal_iff' (q := C * t ^ α)).mp (blo.trans hhi)
    have h2 := (ENNReal.ofReal_le_ofReal_iff' (q := 32 / 5 * Real.log t)).mp (hlo.trans bhi)
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr (by positivity))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt α 0 with hα | hα
  · -- the logarithm outgrows a bounded power
    set t := max 2 (Real.exp (|C| + 1))
    have ht2 : 2 ≤ t := le_max_left _ _
    have ht1 : 1 ≤ t := by linarith
    have hlogt : |C| + 1 ≤ Real.log t := by
      rw [← Real.log_exp (|C| + 1)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hpow : t ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hα
    have hpow0 : 0 ≤ t ^ α := Real.rpow_nonneg (by linarith) α
    rcases (key t ht2).1 with hk | hk
    · have : C * t ^ α ≤ |C| := by
        calc C * t ^ α ≤ |C| * t ^ α := mul_le_mul_of_nonneg_right (le_abs_self C) hpow0
          _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
          _ = |C| := mul_one _
      linarith
    · linarith [abs_nonneg C]
  · -- a positive power outgrows the logarithm
    set K := 64 / (5 * α * c) + 1
    have hK : 0 < K := by positivity
    set t := max 2 (K ^ (2 / α))
    have ht2 : 2 ≤ t := le_max_left _ _
    have ht0 : 0 < t := by linarith
    have hKt : K ≤ t ^ (α / 2) := by
      calc K = (K ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul hK.le, show 2 / α * (α / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ t ^ (α / 2) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
    have hsq : t ^ α = t ^ (α / 2) * t ^ (α / 2) := by
      rw [← Real.rpow_add ht0]; ring_nf
    have hlogle : Real.log t ≤ t ^ (α / 2) / (α / 2) :=
      Real.log_le_rpow_div ht0.le (by positivity)
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
    have hk := (key t ht2).2
    set u := t ^ (α / 2)
    have hu : 0 < u := by positivity
    have h1 : c * u * u ≤ 64 / (5 * α) * u := by
      calc c * u * u = c * t ^ α := by rw [hsq]; ring
        _ ≤ 32 / 5 * Real.log t := hk
        _ ≤ 32 / 5 * (u / (α / 2)) := by gcongr
        _ = 64 / (5 * α) * u := by field_simp; ring
    have h2 : c * u ≤ 64 / (5 * α) := le_of_mul_le_mul_right h1 hu
    have h3 : c * K = 64 / (5 * α) + c := by
      simp only [K]; field_simp
    nlinarith

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars

end
