/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
public import PricedGrammars.Pricing.ShareScaleChart
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursion
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ChargeTiltLimitShare
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Witness: at a rule above two critical classes the limit of the shares depends on the path

On the skeleton `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩⟨B⟩⟨B⟩ | b`, read at the law with
rows `(1/2, 1/2)`, `(1/2, 1/2)` and `(1/5, 4/5)` and at the unit charge, the classes `{A}` and `{B}`
are critical and neither reaches the other. Approaching this law in three ways, the shares at `S`
have

* the limit `(4/3, 2/3)` along the size tilt of the law,
* the limit `(1, 1)` as the share scale decreases to one, since the read-off of the law at every
  share scale above one is `(1, 1)`,
* and, for every `y ∈ [0, 2]`, the limit `(y, 2 − y)` along some sequence of safe laws (proper,
  strictly positive, subcritical) that tends to the law.

## Main definitions

* `PricedGrammars.PathSplitWitness.split` — the skeleton.
* `PricedGrammars.PathSplitWitness.law`, `PricedGrammars.PathSplitWitness.criticalLaw` — the laws.

## Main results

* `PricedGrammars.PathSplitWitness.tendsto_chartInv_sizeTiltRows_start` — the limit along the size
  tilt.
* `PricedGrammars.PathSplitWitness.shareScaleReadOff_start` — the read-off at a share scale above
  one.
* `PricedGrammars.PathSplitWitness.exists_tendsto_chartInv_start` — every `(y, 2 − y)` is a limit.
* `PricedGrammars.PathSplitWitness.chartInv_limit_depends_on_path` — the three in one statement.

## Modeling decisions

* The rules `S, A, B` are `0, 1, 2`. At `S` production `0` refers to `A` and production `1` to `B`;
  at `A` and at `B` production `0` refers to the rule itself and production `1` ends. The law
  `law a b` has stay probability `a`, the probability of production `0`, at `A` and `b` at `B`.
* A safe law is a proper, strictly positive, subcritical one.

## Scope

* One skeleton and one critical law. The limits of the shares at a rule of a productive skeleton
  above several maximal critical components are treated in
  `PricedGrammars.Skeleton.exists_isPositiveLaw_tendsto_chartInv_of_mem_convexHull`.

## Tags

witness, critical class, size tilt, share scale, limit share
-/

@[expose] public section

open Filter Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.PathSplitWitness

open Skeleton

/-- **The split skeleton** `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩⟨B⟩⟨B⟩ | b` on `Fin 3`
(`S, A, B = 0, 1, 2`), the productions numbered from `0` in this order. -/
@[reducible] def split : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 then (if p.val = 0 ∧ S = 1 then 1 else if p.val = 1 ∧ S = 2 then 1 else 0)
    else if p.val = 0 ∧ S = R then (if R = 1 then 2 else 5) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rows of the split skeleton with `(1/2, 1/2)` at `S`, `(a, 1 − a)` at `A` and `(b, 1 − b)` at
`B`. -/
def law (a b : ℝ) : split.ProdFun := fun R p =>
  if R = 0 then 1 / 2 else if p.val = 0 then (if R = 1 then a else b)
    else 1 - (if R = 1 then a else b)

/-- **The critical law** of the split skeleton: stay probability `1/2` at `A` and `1/5` at `B`. -/
def criticalLaw : split.ProdFun := law (1 / 2) (1 / 5)

/-- A sum over the productions of a rule of the split skeleton is the sum of its two terms. -/
theorem sum_production {R : Fin 3} (f : split.Production R → ℝ) :
    ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) := Fin.sum_univ_two f

variable {a b : ℝ}

/-- The rows `law a b` of the split skeleton are proper for `a`, `b` in `[0, 1]`. -/
theorem isProperLaw_law (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    split.IsProperLaw (law a b) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold law
    split_ifs
    exacts [by norm_num, ha.1, hb.1, sub_nonneg.2 ha.2, sub_nonneg.2 hb.2]
  · rw [sum_production]
    fin_cases R
    exacts [(by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), add_sub_cancel a 1, add_sub_cancel b 1]

/-- The rows `law a b` of the split skeleton are strictly positive for `a`, `b` in `(0, 1)`. -/
theorem isPositiveLaw_law (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    split.IsPositiveLaw (law a b) := by
  intro R p
  unfold law
  split_ifs
  exacts [by norm_num, ha.1, hb.1, sub_pos.2 ha.2, sub_pos.2 hb.2]

/-- The critical law of the split skeleton is proper. -/
theorem isProperLaw_criticalLaw : split.IsProperLaw criticalLaw :=
  isProperLaw_law ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The critical law of the split skeleton is strictly positive. -/
theorem isPositiveLaw_criticalLaw : split.IsPositiveLaw criticalLaw :=
  isPositiveLaw_law ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The mean matrix of the rows `law a b` of the split skeleton, `(1/2, 1/2)` at `S` and stay
probabilities `a` at `A` and `b` at `B`. -/
theorem meanMatrix_law (a b : ℝ) :
    split.meanMatrix (law a b) = !![0, 1 / 2, 1 / 2; 0, 2 * a, 0; 0, 0, 5 * b] := by
  ext R S
  rw [meanMatrix_apply, sum_production]
  fin_cases R <;> fin_cases S <;> simp [law, mul_comm]

/-- The mean matrix of the critical law of the split skeleton. -/
theorem meanMatrix_criticalLaw :
    split.meanMatrix criticalLaw = !![0, 1 / 2, 1 / 2; 0, 1, 0; 0, 0, 1] := by
  rw [criticalLaw, meanMatrix_law]
  norm_num

/-- The production `S → ⟨A⟩` of the split skeleton refers to `A` once. -/
theorem sum_mult_start_zero (φ : Fin 3 → ℝ) :
    ∑ S, (split.mult 0 (0 : Fin 2) S : ℝ) * φ S = φ 1 := by simp

/-- The production `S → ⟨B⟩` of the split skeleton refers to `B` once. -/
theorem sum_mult_start_one (φ : Fin 3 → ℝ) :
    ∑ S, (split.mult 0 (1 : Fin 2) S : ℝ) * φ S = φ 2 := by simp

/-- The mean matrix of the critical law of the split skeleton on a vector. -/
theorem meanMatrix_criticalLaw_mulVec (v : Fin 3 → ℝ) :
    split.meanMatrix criticalLaw *ᵥ v = ![(v 1 + v 2) / 2, v 1, v 2] := by
  funext i
  rw [meanMatrix_criticalLaw, mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  exacts [(by ring : 0 * v 0 + 1 / 2 * v 1 + 1 / 2 * v 2 = (v 1 + v 2) / 2),
    (by ring : 0 * v 0 + 1 * v 1 + 0 * v 2 = v 1), (by ring : 0 * v 0 + 0 * v 1 + 1 * v 2 = v 2)]

/-! ### Every limit along sequences -/

/-- On the split skeleton, with `x, y ≥ 1` the law with stay probabilities `(1 − 1/x)/2` at `A` and
`(1 − 1/y)/5` at `B`, and `(1/2, 1/2)` at `S`, is subcritical and has expected size `x` at `A`, `y`
at `B` and `1 + (x + y)/2` at `S`. -/
theorem expectedCharge_law {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    split.IsSubcriticalLaw (law ((1 - 1 / x) / 2) ((1 - 1 / y) / 5)) ∧
      split.expectedCharge split.unitCharge (law ((1 - 1 / x) / 2) ((1 - 1 / y) / 5)) =
        ![1 + (x + y) / 2, x, y] := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hy0 : 0 < y := one_pos.trans_le hy
  have hx1 : 1 / x ≤ 1 := (div_le_one hx0).2 hx
  have hy1 : 1 / y ≤ 1 := (div_le_one hy0).2 hy
  have hx2 : 0 < 1 / x := by positivity
  have hy2 : 0 < 1 / y := by positivity
  have hP : split.IsProperLaw (law ((1 - 1 / x) / 2) ((1 - 1 / y) / 5)) :=
    isProperLaw_law ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h := IsCoherentPair.expectedCharge_eq split (γ := split.unitCharge)
    (fun _ _ => zero_lt_one) (x := ![1 + (x + y) / 2, x, y])
    (fun R => by
      fin_cases R
      exacts [(by positivity : 0 ≤ 1 + (x + y) / 2), hx0.le, hy0.le]) ⟨hP.1, hP.2, fun R => by
      rw [pricedAvg, sum_production]
      fin_cases R <;> simp [law, unitCharge, prodCharge] <;>
        field_simp <;> ring⟩
  exact ⟨h.1, funext h.2⟩

/-- **Every pair `(y, 2 − y)` is a limit of the shares**: on the split skeleton at the unit charge,
for every `y ∈ [0, 2]` some sequence of safe strictly positive laws tends to the critical law while
the shares at `S` tend to `(y, 2 − y)`. -/
theorem exists_tendsto_chartInv_start {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    ∃ P : ℕ → split.ProdFun, (∀ n, split.IsProperLaw (P n) ∧ split.IsPositiveLaw (P n) ∧
      split.IsSubcriticalLaw (P n)) ∧ Tendsto P atTop (𝓝 criticalLaw) ∧
      Tendsto (fun n (p : split.Production 0) => split.chartInv split.unitCharge (P n) 0 p) atTop
        (𝓝 fun p => if p.val = 0 then y else 2 - y) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set x : ℝ → ℕ → ℝ := fun y n => 2 + √(n : ℝ) + y * n with hx
  have hx2 : ∀ y : ℝ, 0 ≤ y → ∀ n, 2 ≤ x y n := fun y hy n => by
    have := Real.sqrt_nonneg (n : ℝ)
    have := mul_nonneg hy (Nat.cast_nonneg (α := ℝ) n)
    simp only [hx]
    linarith
  have hxt : ∀ y : ℝ, 0 ≤ y → Tendsto (fun n => 1 / x y n) atTop (𝓝 0) := fun y hy => by
    simp only [one_div]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => ?_) hr)
    have := mul_nonneg hy (Nat.cast_nonneg (α := ℝ) n)
    simp only [hx]
    linarith
  have hy' : 0 ≤ 2 - y := sub_nonneg.2 hy.2
  have hstay : ∀ y : ℝ, 0 ≤ y → ∀ n, 0 < 1 - 1 / x y n ∧ 1 - 1 / x y n < 1 := fun y hy n => by
    have h2 := hx2 y hy n
    have h3 : 1 / x y n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    have h4 : 0 < 1 / x y n := one_div_pos.2 (two_pos.trans_le h2)
    constructor <;> linarith
  refine ⟨fun n => law ((1 - 1 / x y n) / 2) ((1 - 1 / x (2 - y) n) / 5), fun n => ?_, ?_, ?_⟩
  · have h1 := hstay y hy.1 n
    have h2 := hstay (2 - y) hy' n
    refine ⟨isProperLaw_law ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      isPositiveLaw_law ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      (expectedCharge_law (one_le_two.trans (hx2 y hy.1 n))
        (one_le_two.trans (hx2 (2 - y) hy' n))).1⟩
  · have h1 : Tendsto (fun n => (1 - 1 / x y n) / 2) atTop (𝓝 (1 / 2)) := by
      simpa using ((hxt y hy.1).const_sub 1).div_const 2
    have h2 : Tendsto (fun n => (1 - 1 / x (2 - y) n) / 5) atTop (𝓝 (1 / 5)) := by
      simpa using ((hxt (2 - y) hy').const_sub 1).div_const 5
    refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
    unfold criticalLaw law
    split_ifs
    exacts [tendsto_const_nhds, h1, h2, h1.const_sub 1, h2.const_sub 1]
  · have hsum : ∀ n, x y n + x (2 - y) n = 4 + 2 * √(n : ℝ) + 2 * n := fun n => by
      simp only [hx]; ring
    have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ => (1 + x y n) / (3 + √(n : ℝ) + n)) atTop
        (𝓝 y) := fun y => by
      have hi : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
      have h1 : Tendsto (fun n : ℕ => (3 * (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ + (√(n : ℝ))⁻¹ + y) /
          (3 * (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ + (√(n : ℝ))⁻¹ + 1)) atTop
          (𝓝 ((3 * 0 * 0 + 0 + y) / (3 * 0 * 0 + 0 + 1))) :=
        ((((hi.const_mul 3).mul hi).add hi).add_const y).div
          ((((hi.const_mul 3).mul hi).add hi).add_const 1) (by norm_num)
      norm_num at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 := Real.mul_self_sqrt hn0.le
      have h3 := (Real.sqrt_pos.2 hn0).ne'
      simp only [hx]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
      rw [show √(n : ℝ) ^ 2 = n by rw [sq, h2]]
      ring
    refine tendsto_pi_nhds.2 fun p => ?_
    have hE := fun n => (expectedCharge_law (one_le_two.trans (hx2 y hy.1 n))
      (one_le_two.trans (hx2 (2 - y) hy' n))).2
    have hn0 : split.n 0 = 2 := rfl
    have hq : ∀ n, (2 : ℝ) * (1 / 2) / (1 + (x y n + x (2 - y) n) / 2) =
        1 / (3 + √(n : ℝ) + n) := fun n => by
      rw [hsum n]
      congr 1 <;> ring
    fin_cases p
    · refine (hlim y).congr fun n => ?_
      change _ = split.chartInv _ _ 0 (0 : Fin 2)
      rw [chartInv_apply, prodChargeAtExpected_apply, sum_mult_start_zero, hE n, hn0]
      change _ = 2 * (1 / 2) * (1 + x y n) / (1 + (x y n + x (2 - y) n) / 2)
      rw [mul_div_right_comm, hq, div_mul_eq_mul_div, one_mul]
    · refine (hlim (2 - y)).congr fun n => ?_
      change _ = split.chartInv _ _ 0 (1 : Fin 2)
      rw [chartInv_apply, prodChargeAtExpected_apply, sum_mult_start_one, hE n, hn0]
      change _ = 2 * (1 / 2) * (1 + x (2 - y) n) / (1 + (x y n + x (2 - y) n) / 2)
      rw [mul_div_right_comm, hq, div_mul_eq_mul_div, one_mul]

/-! ### The share scale -/

/-- **Along the share scale the two shares are equal**: on the split skeleton at the unit charge, at
every share scale above one the read-off of the critical law at `S` is `(1, 1)`. -/
theorem shareScaleReadOff_start {s : ℝ} (hs : 1 < s) (p : split.Production 0) :
    split.shareScaleReadOff split.unitCharge s criticalLaw 0 p = 1 := by
  have hrad : (split.meanMatrix criticalLaw).realRadius = 1 := by
    refine Matrix.realRadius_eq_of_mulVec_eq (split.meanMatrix_nonneg isProperLaw_criticalLaw.1)
      (v := fun _ => 1) (fun _ => one_pos) zero_le_one fun i => ?_
    rw [meanMatrix_criticalLaw_mulVec]
    fin_cases i
    exacts [(by norm_num : ((1 : ℝ) + 1) / 2 = 1 * 1), (one_mul 1).symm, (one_mul 1).symm]
  have h := smul_discountedExpectedCharge split.unitCharge isProperLaw_criticalLaw.1
    (hrad.trans_lt hs)
  have hd : split.chargePerNode split.unitCharge criticalLaw = fun _ => 1 := funext fun R => by
    rw [chargePerNode_apply]
    simpa [unitCharge] using isProperLaw_criticalLaw.2 R
  have hi : ∀ i, s * split.discountedExpectedCharge split.unitCharge criticalLaw s i = 1 +
      (split.meanMatrix criticalLaw *ᵥ
        split.discountedExpectedCharge split.unitCharge criticalLaw s) i := fun i => by
    have h1 := congrFun h i
    rwa [hd] at h1
  simp only [meanMatrix_criticalLaw_mulVec] at hi
  have h0 : s * split.discountedExpectedCharge split.unitCharge criticalLaw s 0 =
    1 + (split.discountedExpectedCharge split.unitCharge criticalLaw s 1 +
      split.discountedExpectedCharge split.unitCharge criticalLaw s 2) / 2 := hi 0
  have h1 : s * split.discountedExpectedCharge split.unitCharge criticalLaw s 1 =
    1 + split.discountedExpectedCharge split.unitCharge criticalLaw s 1 := hi 1
  have h2 : s * split.discountedExpectedCharge split.unitCharge criticalLaw s 2 =
    1 + split.discountedExpectedCharge split.unitCharge criticalLaw s 2 := hi 2
  have hs0 : 0 < s - 1 := sub_pos.2 hs
  have e1 : split.discountedExpectedCharge split.unitCharge criticalLaw s 1 = 1 / (s - 1) := by
    rw [eq_div_iff hs0.ne']; linarith
  have e2 : split.discountedExpectedCharge split.unitCharge criticalLaw s 2 = 1 / (s - 1) := by
    rw [eq_div_iff hs0.ne']; linarith
  have hn0 : split.n 0 = 2 := rfl
  have hne : 1 + 1 / (s - 1) ≠ 0 := by positivity
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, h0, e1, e2, hn0]
  have key : (2 : ℕ) * (1 / 2 : ℝ) * (1 + 1 / (s - 1)) / (1 + (1 / (s - 1) + 1 / (s - 1)) / 2) =
      1 := by
    rw [add_self_div_two, div_eq_one_iff_eq hne]
    norm_num
  fin_cases p
  · change _ * (_ + ∑ S, (split.mult 0 (0 : Fin 2) S : ℝ) * _) / _ = 1
    rw [sum_mult_start_zero, e1]
    exact key
  · change _ * (_ + ∑ S, (split.mult 0 (1 : Fin 2) S : ℝ) * _) / _ = 1
    rw [sum_mult_start_one, e2]
    exact key

/-! ### The size tilt -/

/-- The critical law of the split skeleton finishes with probability one at every rule. -/
theorem extinctionVector_criticalLaw (R : Fin 3) : split.extinctionVector criticalLaw R = 1 := by
  have hs := extinctionVector_eq_sum isProperLaw_criticalLaw
  have hB := (extinctionVector_mem_Icc isProperLaw_criticalLaw 2).1
  generalize split.extinctionVector criticalLaw = q at hs hB ⊢
  have h1 : q 1 = 1 := by
    have h := (hs 1).trans (sum_production _)
    simp [criticalLaw, law] at h
    nlinarith [sq_nonneg (q 1 - 1)]
  have h2 : q 2 = 1 := by
    have h : q 2 = 1 / 5 * q 2 ^ 5 + (1 - 1 / 5) := by
      simpa [criticalLaw, law] using (hs 2).trans (sum_production _)
    have h3 : (q 2 - 1) ^ 2 * (q 2 ^ 3 + 2 * q 2 ^ 2 + 3 * q 2 + 4) = 0 := by
      linear_combination -5 * h
    have h4 := (mul_eq_zero.1 h3).resolve_right (by positivity)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]
  have h0 : q 0 = 1 := by
    have h := (hs 0).trans (sum_production _)
    simp [criticalLaw, law, h1, h2] at h
    linarith
  fin_cases R
  exacts [h0, h1, h2]

/-- The mean matrix of the critical law of the split skeleton is nonnegative. -/
theorem meanMatrix_criticalLaw_nonneg (R S : Fin 3) : 0 ≤ split.meanMatrix criticalLaw R S :=
  meanMatrix_nonneg_of_isProperLaw isProperLaw_criticalLaw R S

/-- On the split skeleton under the critical law `S` reaches only `A` and `B`, and each of these
reaches only itself. -/
theorem of_reachable_criticalLaw {R S : Fin 3}
    (h : Reachable (split.meanMatrix criticalLaw) R S) : (R = 0 ∧ S ≠ 0) ∨ (R ≠ 0 ∧ S = R) := by
  have h1 : ∀ R S : Fin 3, 0 < split.meanMatrix criticalLaw R S →
      (R = 0 ∧ S ≠ 0) ∨ (R ≠ 0 ∧ S = R) := fun R S h => by
    rw [meanMatrix_criticalLaw] at h
    revert h
    fin_cases R <;> fin_cases S <;> simp
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k generalizing S with
  | zero => exact h1 R S (by simpa using h)
  | succ k ih =>
    rw [Nat.succ_eq_add_one, pow_succ, Matrix.mul_apply] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : Fin 3 => (0 : ℝ)) (by simpa using h)
    have h2 := ih (pos_of_mul_pos_left hT (meanMatrix_criticalLaw_nonneg T S))
    have h3 := h1 T S
      (pos_of_mul_pos_right hT (Matrix.pow_apply_nonneg meanMatrix_criticalLaw_nonneg _ R T))
    omega

/-- Under the critical law of the split skeleton, `A` and `B` refer to themselves once on average.
-/
theorem meanMatrix_criticalLaw_self {R : Fin 3} (hR : R ≠ 0) :
    split.meanMatrix criticalLaw R R = 1 := by
  rw [meanMatrix_criticalLaw]
  fin_cases R <;> simp at hR ⊢

/-- `{A}` and `{B}` are critical classes of the critical law of the split skeleton. -/
theorem isCriticalClass_singleton {R : Fin 3} (hR : R ≠ 0) :
    IsCriticalClass (split.meanMatrix criticalLaw) {R} := by
  refine ⟨⟨Set.singleton_nonempty R, ?_, fun T h1 h2 => ?_⟩, ?_⟩
  · rintro i rfl j rfl
    exact reachable_of_apply_pos (by rw [meanMatrix_criticalLaw_self hR]; exact one_pos)
  · simp only [Set.mem_singleton_iff, exists_eq_left] at h1 h2 ⊢
    have h1 := of_reachable_criticalLaw h1
    have h2 := of_reachable_criticalLaw h2
    omega
  · rw [Matrix.spectralRadius_blockOn_singleton meanMatrix_criticalLaw_nonneg R,
      meanMatrix_criticalLaw_self hR, ENNReal.ofReal_one]

/-- A critical class of the critical law of the split skeleton is `{A}` or `{B}`. -/
theorem exists_eq_singleton {C : Set (Fin 3)}
    (hC : IsCriticalClass (split.meanMatrix criticalLaw) C) : ∃ R, R ≠ 0 ∧ C = {R} := by
  obtain ⟨R, hR⟩ := hC.1.nonempty
  have h : R ≠ 0 := by
    have h1 := of_reachable_criticalLaw (hC.1.connected R hR R hR)
    omega
  exact ⟨R, h, IsClass.eq_of_mem hC.1 (isCriticalClass_singleton h).1 hR rfl⟩

/-- `{A}` and `{B}` are critical classes of the critical law of the split skeleton that finish
surely and have height one. -/
theorem isFinishingCriticalClass_singleton {R : Fin 3} (hR : R ≠ 0) : split.IsFinishingCriticalClass
    criticalLaw {R} ∧
    classHeight (split.meanMatrix criticalLaw) {R} = 1 := by
  have hC := isCriticalClass_singleton hR
  refine ⟨⟨hC, fun S _ => extinctionVector_criticalLaw S⟩, le_antisymm (not_lt.1 fun h => ?_)
    (one_le_classHeight meanMatrix_criticalLaw_nonneg hC)⟩
  obtain ⟨C, hC', ⟨hne, c, rfl, c', hc', h1⟩, -⟩ :=
    exists_classAbove_of_two_le meanMatrix_criticalLaw_nonneg h
  have h2 : c' = c := by
    have h2 := of_reachable_criticalLaw h1
    omega
  subst h2
  exact hne (IsClass.eq_of_mem hC.1 hC'.1 rfl hc')

/-- Every rule of the split skeleton has critical height one under the critical law. -/
theorem criticalHeight_criticalLaw (R : Fin 3) : split.criticalHeight criticalLaw R = 1 := by
  rw [criticalHeight_eq_ruleHeight isProperLaw_criticalLaw extinctionVector_criticalLaw]
  have h1 : 1 ≤ ruleHeight (split.meanMatrix criticalLaw) R := by
    have key : ∀ T : Fin 3, T ≠ 0 → ReachesClass (split.meanMatrix criticalLaw) R {T} →
        1 ≤ ruleHeight (split.meanMatrix criticalLaw) R := fun T hT h =>
      (isFinishingCriticalClass_singleton hT).2.symm.trans_le
        (classHeight_le_ruleHeight (isCriticalClass_singleton hT) h)
    by_cases hR : R = 0
    · subst hR
      exact key 1 (by decide) (Or.inr ⟨1, rfl, reachable_of_apply_pos (by
        rw [meanMatrix_criticalLaw]; simp)⟩)
    · exact key R hR (Or.inl rfl)
  obtain ⟨C, hC, -, h⟩ := exists_classHeight_eq_ruleHeight h1
  obtain ⟨T, hT, rfl⟩ := exists_eq_singleton hC
  rw [← h, (isFinishingCriticalClass_singleton hT).2]

/-- The constant pair is a Perron pair of a single-rule class of the critical law of the split
skeleton. -/
theorem isClassPerronPair_single {R : Fin 3} (hR : R ≠ 0) :
    IsClassPerronPair (split.meanMatrix criticalLaw) {R} (Pi.single R 1) (Pi.single R 1) := by
  have hd := meanMatrix_criticalLaw_self hR
  refine ⟨fun S hS => ?_, fun S hS => ?_, ?_, ?_, by simp⟩
  · obtain rfl := Set.mem_singleton_iff.1 hS
    simp
  · simp [Pi.single_eq_of_ne (show S ≠ R from hS)]
  · funext S
    rw [Matrix.single_one_vecMul, Matrix.row_apply]
    by_cases hS : S = R
    · subst hS
      rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S), hd,
        Pi.single_eq_same]
    · rw [Matrix.blockOn_of_notMem_right (show S ∉ ({R} : Set (Fin 3)) from hS),
        Pi.single_eq_of_ne hS]
  · funext S
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hS : S = R
    · subst hS
      rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S), hd,
        Pi.single_eq_same]
    · rw [Matrix.blockOn_of_notMem_left (show S ∉ ({R} : Set (Fin 3)) from hS),
        Pi.single_eq_of_ne hS]

/-- Under the critical law of the split skeleton the class constant is `1/2` at `{A}` and `2` at
`{B}`. -/
theorem classConstant_single {R : Fin 3} (hR : R ≠ 0) :
    classConstant (split.offspringSystem criticalLaw isProperLaw_criticalLaw.1) (Pi.single R 1)
      (Pi.single R 1) = if R = 1 then 1 / 2 else 2 := by
  rw [classConstant, single_one_dotProduct, MonotonePolySystem.hessianOne]
  fin_cases R
  · exact absurd rfl hR
  all_goals
    refine (congrArg (· / 2) (Fin.sum_univ_two _)).trans ?_
    simp [offspringSystem, criticalLaw, law, Pi.single_apply]
    norm_num

/-- On the split skeleton the solved-charge amplitude of the unit charge along the size tilt of the
critical law is `(1/2) √(1/c)` at `A` and at `B`, `c` the class constant of `{A}` and of `{B}`. -/
theorem solvedChargeAmplitude_single {R : Fin 3} (hR : R ≠ 0) :
    split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
        split.unitCharge R = 1 / 2 * √(1 / if R = 1 then 1 / 2 else 2) := by
  obtain ⟨hC, hk⟩ := isFinishingCriticalClass_singleton hR
  rw [solvedChargeAmplitude_self isProperLaw_criticalLaw (ζ := split.unitCharge)
    (fun _ _ => zero_le_one) (fun _ _ _ => one_pos), criticalHeight_criticalLaw,
    chargeConstant_eq_of_mem_isFinishingCriticalClass isProperLaw_criticalLaw (γ :=
        split.unitCharge)
      (fun _ _ => zero_le_one) hC
      (isClassPerronPair_single hR) rfl, classConstant_single hR, hk, Pi.single_eq_same,
    Finset.sum_eq_single R (fun S _ hS => by rw [Pi.single_eq_of_ne hS, zero_mul])
      (fun h => absurd (Finset.mem_univ R) h), Pi.single_eq_same]
  simp only [criticalHeight_criticalLaw, Nat.reduceAdd, OfNat.ofNat_ne_one, and_false, if_false,
    Finset.sum_const_zero, if_true, add_zero, one_mul, unitCharge, mul_one,
    isProperLaw_criticalLaw.2 R, pow_one, one_div]

/-- The solved-charge amplitudes of the unit charge along the size tilt of the critical law of the
split skeleton: `1/√2` at `A`, half of it at `B` and the mean of the two at `S`. -/
theorem solvedChargeAmplitude_criticalLaw :
    split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
        split.unitCharge 1 = 1 / √2 ∧
      split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
        split.unitCharge 2 = 1 / √2 / 2 ∧
      split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
        split.unitCharge 0 = 3 / 4 * (1 / √2) := by
  have hA : split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
      split.unitCharge 1 = 1 / √2 := by
    rw [solvedChargeAmplitude_single (by decide), if_pos rfl, one_div_one_div, eq_div_iff
      (by positivity), mul_assoc, Real.mul_self_sqrt two_pos.le]
    norm_num
  have hB : split.solvedChargeAmplitude criticalLaw isProperLaw_criticalLaw split.unitCharge
      split.unitCharge 2 = 1 / √2 / 2 := by
    rw [solvedChargeAmplitude_single (by decide), if_neg (by decide), one_div 2, Real.sqrt_inv]
    ring
  refine ⟨hA, hB, ?_⟩
  rw [solvedChargeAmplitude_eq_of_forall_notMem isProperLaw_criticalLaw (ζ := split.unitCharge)
    (η := split.unitCharge) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (by rw [extinctionVector_criticalLaw]; exact one_pos) fun C hC h0 => by
      obtain ⟨R, hR, rfl⟩ := exists_eq_singleton hC.1
      exact hR h0.symm]
  simp only [criticalHeight_criticalLaw, if_true, one_ne_zero, if_false, zero_add,
      Fin.sum_univ_three,
    hA, hB]
  have hM : ∀ S, split.meanMatrix (split.extinctionDualRows criticalLaw) 0 S =
      split.meanMatrix criticalLaw 0 S := fun S => by
    simp only [meanMatrix_apply, extinctionDualRows_eq_of_extinctionVector_eq_one
      isProperLaw_criticalLaw (extinctionVector_criticalLaw 0)]
  rw [hM, hM, hM, meanMatrix_criticalLaw]
  simp
  ring

/-- **Along the size tilt the shares at `S` tend to `(4/3, 2/3)`.** Here the shares are read at the
unit charge off the size tilt of the critical law of the split skeleton. -/
theorem tendsto_chartInv_sizeTiltRows_start (p : split.Production 0) :
    Tendsto (fun x => split.chartInv split.unitCharge (split.sizeTiltRows criticalLaw x) 0 p)
      (𝓝[<] 1) (𝓝 (if p.val = 0 then 4 / 3 else 2 / 3)) := by
  have h := tendsto_chartInv_sizeTiltRows isProperLaw_criticalLaw (η := split.unitCharge)
    (fun _ _ => zero_le_one) (fun _ _ _ => one_pos) (R := 0)
    (by rw [extinctionVector_criticalLaw]; exact one_pos) p
  obtain ⟨hA, hB, hS⟩ := solvedChargeAmplitude_criticalLaw
  have hn0 : split.n 0 = 2 := rfl
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [extinctionDualRows_eq_of_extinctionVector_eq_one isProperLaw_criticalLaw
    (extinctionVector_criticalLaw 0), hS, hn0]
    at h
  simp only [criticalHeight_criticalLaw, if_true, one_ne_zero, if_false, zero_add,
      Fin.sum_univ_three,
    hA, hB] at h
  refine h.trans_eq (congrArg _ ?_)
  fin_cases p
  · simp [criticalLaw, law]
    field_simp
  · simp [criticalLaw, law]
    field_simp
    norm_num

/-- **The limit of the shares at a rule above two critical classes depends on the path.** At the
unit charge and the critical law of the split skeleton `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
`B → ⟨B⟩⟨B⟩⟨B⟩⟨B⟩⟨B⟩ | b`, a proper strictly positive law, the shares at `S` tend to `(4/3, 2/3)`
along the size tilt; the read-off is `(1, 1)` at every share scale above one; and every
`(y, 2 − y)`, `y ∈ [0, 2]`, is the limit along some sequence of proper strictly positive safe laws
that tends to the critical law. -/
theorem chartInv_limit_depends_on_path :
    (split.IsProperLaw criticalLaw ∧ split.IsPositiveLaw criticalLaw) ∧
      (∀ p : split.Production 0, Tendsto (fun x =>
        split.chartInv split.unitCharge (split.sizeTiltRows criticalLaw x) 0 p) (𝓝[<] 1)
          (𝓝 (if p.val = 0 then 4 / 3 else 2 / 3))) ∧
      (∀ s : ℝ, 1 < s → ∀ p : split.Production 0,
        split.shareScaleReadOff split.unitCharge s criticalLaw 0 p = 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 2, ∃ P : ℕ → split.ProdFun, (∀ n, split.IsProperLaw (P n) ∧
        split.IsPositiveLaw (P n) ∧ split.IsSubcriticalLaw (P n)) ∧
          Tendsto P atTop (𝓝 criticalLaw) ∧
          Tendsto (fun n (p : split.Production 0) => split.chartInv split.unitCharge (P n) 0 p)
            atTop (𝓝 fun p => if p.val = 0 then y else 2 - y) :=
  ⟨⟨isProperLaw_criticalLaw, isPositiveLaw_criticalLaw⟩, tendsto_chartInv_sizeTiltRows_start,
    fun _ hs p => shareScaleReadOff_start hs p, fun _ hy => exists_tendsto_chartInv_start hy⟩

end PricedGrammars.PathSplitWitness
