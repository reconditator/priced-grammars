/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Analysis.BertrandSeries
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.LeastFixedPoint

/-!
# One-rule witnesses with finitely many rules and a rule with infinitely many productions

Two grammars with one rule and countably many productions, built as witnesses for the bounds of
`PricedGrammars/Countable/FiniteRuleUniqueness.lean` and `PricedGrammars/Countable/RowMoments.lean`.

The first, `R → a | p_1 | p_2 | …` with every `p_k = ⟨R⟩`, charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`,
carries the law `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}`: `M_Q = 1/2`, `d^γ_Q = 4/7`, `Γ̄^γ_Q = 8/7`.
Its exact read-off is the profile `sp_a = 7/16`, `sp_{p_k} = 2^{−(k+1)}·(1 + (7/8)·4^{−k})`, at
which `8/7` is a fixed point of the charged operator while (RF) fails: the rule floor is `0`, so the
least fixed point is `0`, and `8/7` is the only fixed point finite and positive at the rule. With
finitely many rules the least fixed point and the solved charge can differ without (RF).

The second, `R → ε | ⟨R⟩^k` (`k ≥ 2`) with charge `γ(ε) = 1`, `γ(⟨R⟩^k) = k²/(log k)²`, carries
the law `Q(⟨R⟩^k) = k^{−3}/(2S₂)` (`S₂ = Σ_{k ≥ 2} k^{−2}`), `Q(ε) = 1 − S₃/(2S₂)`: `M_Q = 1/2`, a
finite charge per node and expected charge, and a finite `x log x` moment `Σ_p Q(p)·|p|·log(1 +
|p|)`, while the family of `Q` at every finite vector, the exact read-off included, has infinite
mean logarithmic number of references. The charge is unbounded, which shows that the bounded-charge
hypothesis of
`CountableSkeleton.tsum_mul_log_ne_top_of_pricingOutput` cannot be dropped.

## Main definitions

* `CountableSkeleton.FiniteRuleWitness.loopSkeleton`, `loopCharge`, `halfLaw` — the first grammar,
  its charge and its law.
* `CountableSkeleton.FiniteRuleWitness.powerSkeletonFromTwo`, `logSqCharge`, `cubeLaw` (through
  `cubeRow`, `invSqSum`, `invCubeSum`) — the second grammar, its charge and its law.

## Main results

* `CountableSkeleton.FiniteRuleWitness.meanMatrix_halfLaw`, `chargePerNode_halfLaw`,
  `expectedCharge_halfLaw` — `M_Q = 1/2`, `d^γ_Q = 4/7`, `Γ̄^γ_Q = 8/7`.
* `CountableSkeleton.FiniteRuleWitness.chartInv_zero`, `chartInv_succ`,
  `isShareProfile_chartInv_halfLaw` — the exact read-off, a share profile.
* `CountableSkeleton.FiniteRuleWitness.chargedPhiAtShares_chartInv_halfLaw`,
  `not_hasPositiveRuleFloor_chartInv_halfLaw`, `chargedPhiAtShares_chartInv_halfLaw_zero`,
  `chargedLfp_chartInv_halfLaw`, `isSolvedCharge_chartInv_halfLaw_iff` — `8/7` is
  fixed, (RF) fails, the rule floor and the least fixed point are `0`, and `8/7` is the only
  solved charge.
* `CountableSkeleton.FiniteRuleWitness.meanMatrix_cubeLaw`, `chargePerNode_cubeLaw_ne_top`,
  `hasFiniteExpectedCharge_cubeLaw`, `tsum_cubeLaw_mul_refCount_mul_log_ne_top`,
  `tsum_lawFamily_cubeLaw_mul_log_eq_top`, `tsum_chartInv_cubeLaw_mul_log_eq_top`,
  `not_isBoundedCharge_logSqCharge` — the second grammar's values.

## Modeling decisions

* Productions are indexed by `ℕ`: in the first grammar `0` is `a` and `k ≥ 1` is `p_k`; in the
  second `0` is `ε` and `n ≥ 1` is `⟨R⟩^{n+1}`, so `k = n + 1 ≥ 2`.
* The law of the second grammar is normalised by `2S₂` so that its mean is exactly `1/2`; the
  values `S₂`, `S₃` are kept as series.

## Scope

* Decimal approximations for the first grammar (partial sums of the divergent series, the value
  of the charged operator near `0`) are not formalised; the divergence and the vanishing rule floor
  are.
* Both grammars have one rule; witnesses with infinitely many rules are not built here.

## Tags

witness, countable skeleton, infinitely many productions, rule floor, least fixed point, solved
charge, number of references, x log x
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteRuleWitness

/-! ### A least fixed point at zero beside a positive one -/

/-- **One rule with a terminal production and infinitely many loops** `R → a | p_1 | p_2 | …`:
the rule is `()`, production `0` is the terminal `a`, and production `k ≥ 1` is `p_k = ⟨R⟩`. -/
abbrev loopSkeleton : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ k := if k = 0 then 0 else Finsupp.single () 1

/-- **The charge** `γ(a) = 1`, `γ(p_k) = 4^{−k}`. -/
def loopCharge : ∀ R, loopSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) => 4⁻¹ ^ k

/-- **The law** `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}`. -/
def halfLaw : loopSkeleton.ProperLaw where
  productionLaw _ := ⟨fun (k : ℕ) => 2⁻¹ ^ (k + 1), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

theorem loopSkeleton_mult_zero (R : Unit) : loopSkeleton.mult R (0 : ℕ) = 0 := rfl

theorem halfLaw_productionLaw (R : Unit) (k : loopSkeleton.Production R) :
    halfLaw.productionLaw R k = 2⁻¹ ^ ((k : ℕ) + 1) := rfl

theorem halfLaw_rows (R : Unit) (k : ℕ) : halfLaw.rows R k = 2⁻¹ ^ (k + 1) := rfl

theorem loopCharge_apply (R : Unit) (k : ℕ) : loopCharge R k = 4⁻¹ ^ k := rfl

/-- The charge `γ(a) = 1`, `γ(p_k) = 4^{−k}` on `R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`, is positive.
-/
theorem isPositiveCharge_loopCharge : loopSkeleton.IsPositiveCharge loopCharge :=
  fun _ _ => by simp [loopCharge]

/-- The law `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` on `R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`, is strictly
positive. -/
theorem isPositiveLaw_halfLaw : IsPositiveLaw halfLaw :=
  fun _ _ => ENNReal.pow_pos (by norm_num) _

/-- The action of a kernel on the one-rule type is multiplication by its one entry. -/
theorem smul_apply_unit (K : NonnegKernel Unit) (y : Unit → ℝ≥0∞) :
    (K • y) () = K () () * y () := by
  rw [NonnegKernel.smul_apply, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

/-- **The mean matrix of the law is** `M_Q = 1/2`. Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` on `R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem meanMatrix_halfLaw : loopSkeleton.meanMatrix halfLaw.rows () () = 2⁻¹ := by
  rw [meanMatrix_apply, tsum_eq_zero_add' ENNReal.summable, loopSkeleton_mult_zero]
  simp only [Nat.add_one_ne_zero, if_false, halfLaw_rows, Finsupp.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add]
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The charge per node of the law is** `d^γ_Q = 4/7`. Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem chargePerNode_halfLaw : loopSkeleton.chargePerNode loopCharge halfLaw.rows () = 4 / 7 := by
  have hterm : ∀ k : ℕ, halfLaw.rows () k * (loopCharge () k : ℝ≥0∞) = 2⁻¹ * 8⁻¹ ^ k := by
    intro k
    have h8 : (8⁻¹ : ℝ≥0∞) = 2⁻¹ * 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [halfLaw_rows, loopCharge_apply, h8, mul_pow, pow_succ]
    push_cast
    ring
  rw [chargePerNode_apply]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by norm_num))).ne'))
      (ENNReal.div_ne_top (by simp) (by simp)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_div]
  norm_num

/-- The generations of the charge per node: `(M_Q^n d^γ_Q)(R) = 2^{−n}·4/7`. Here the law is
`Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on
`R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem meanMatrix_pow_smul_chargePerNode_halfLaw (n : ℕ) :
    (loopSkeleton.meanMatrix halfLaw.rows ^ n • loopSkeleton.chargePerNode loopCharge halfLaw.rows)
        () =
      2⁻¹ ^ n * (4 / 7) := by
  induction n with
  | zero => rw [pow_zero, one_smul, pow_zero, one_mul, chargePerNode_halfLaw]
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n _).2, smul_apply_unit, ih, meanMatrix_halfLaw, pow_succ,
      mul_comm (2⁻¹ ^ n) 2⁻¹, mul_assoc]

/-- **The expected charge of the law is** `Γ̄^γ_Q = 8/7`. Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem expectedCharge_halfLaw :
    loopSkeleton.expectedCharge loopCharge halfLaw.rows = fun _ => 8 / 7 := by
  funext R
  obtain ⟨⟩ := R
  rw [expectedCharge_apply]
  simp_rw [meanMatrix_pow_smul_chargePerNode_halfLaw]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ← mul_div_assoc]
  norm_num

/-- The law is of finite expected charge. Here the law is `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and
the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem hasFiniteExpectedCharge_halfLaw :
    loopSkeleton.HasFiniteExpectedCharge loopCharge halfLaw.rows := by
  intro R
  rw [expectedCharge_halfLaw]
  exact ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- **The exact read-off at the terminal production** is `sp_a = 7/16`. Here the law is
`Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on
`R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem chartInv_zero : loopSkeleton.chartInv loopCharge halfLaw () 0 = 7 / 16 := by
  rw [chartInv, lawFamily_apply, expectedCharge_halfLaw, prodCharge, loopSkeleton_mult_zero,
    show (halfLaw.productionLaw () 0 : ℝ≥0∞) = 2⁻¹ ^ 1 from rfl]
  simp only [Finsupp.support_zero, Finset.sum_empty, add_zero, loopCharge_apply, pow_zero,
    pow_one, ENNReal.coe_one, mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by simp))
      (ENNReal.div_ne_top (by simp) (by simp))]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **The exact read-off at a loop** is `sp_{p_k} = 2^{−(k+1)}·(1 + (7/8)·4^{−k})`, `k ≥ 1`. Here
the law is `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on
`R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem chartInv_succ (k : ℕ) :
    loopSkeleton.chartInv loopCharge halfLaw () (k + 1) =
      2⁻¹ ^ (k + 2) * (1 + 7 / 8 * 4⁻¹ ^ (k + 1)) := by
  have hb : loopSkeleton.mult () (k + 1) = Finsupp.single () 1 := by
    simp only [loopSkeleton, Nat.add_one_ne_zero, if_false]
  rw [chartInv, lawFamily_apply, expectedCharge_halfLaw, prodCharge, hb,
    show (halfLaw.productionLaw () (k + 1) : ℝ≥0∞) = 2⁻¹ ^ (k + 2) from rfl,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_one, one_mul, loopCharge_apply, mul_div_assoc, ENNReal.add_div,
    ENNReal.div_self (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)),
    add_comm (_ / _) 1, div_eq_mul_inv _ (8 / 7 : ℝ≥0∞),
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm _ (7 / 8 : ℝ≥0∞)]
  push_cast
  rfl

/-- **The exact read-off is a share profile.** Here the law is `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}`
and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem isShareProfile_chartInv_halfLaw :
    loopSkeleton.IsShareProfile (loopSkeleton.chartInv loopCharge halfLaw) :=
  isShareProfile_chartInv isPositiveCharge_loopCharge isPositiveLaw_halfLaw
    hasFiniteExpectedCharge_halfLaw

/-- **`8/7` is a fixed point of the charged operator at the exact read-off**: `Φ_sp(8/7) = 8/7`.
Here the law is `Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on
`R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem chargedPhiAtShares_chartInv_halfLaw :
    loopSkeleton.chargedPhiAtShares loopCharge (loopSkeleton.chartInv loopCharge halfLaw)
      (fun _ => 8 / 7) = fun _ => 8 / 7 := by
  rw [← expectedCharge_halfLaw]
  exact chargedPhiAtShares_lawFamily isPositiveCharge_loopCharge halfLaw
    hasFiniteExpectedCharge_halfLaw

/-- **The rule's series diverges at the exact read-off**: `Σ_p sp_p/γ(p) = ∞`. Here the law is
`Q(a) = 1/2`, `Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on
`R → a | p_1 | p_2 | …`, `p_k = ⟨R⟩`. -/
theorem tsum_chartInv_halfLaw_div_loopCharge :
    ∑' k : loopSkeleton.Production (), loopSkeleton.chartInv loopCharge halfLaw () k /
      (loopCharge () k : ℝ≥0∞) = ⊤ := by
  refine top_le_iff.mp ((ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num :
    (2⁻¹ : ℝ≥0∞) ≠ 0)).symm.trans_le ((ENNReal.tsum_le_tsum fun (k : ℕ) => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun k : ℕ => loopSkeleton.chartInv loopCharge halfLaw () k / (loopCharge () k : ℝ≥0∞)))))
  change (2⁻¹ : ℝ≥0∞) ≤ loopSkeleton.chartInv loopCharge halfLaw () (k + 1) /
    (loopCharge () (k + 1) : ℝ≥0∞)
  rw [chartInv_succ, loopCharge_apply, ENNReal.le_div_iff_mul_le (Or.inl (by simp))
    (Or.inl (by simp))]
  push_cast
  calc (2⁻¹ : ℝ≥0∞) * 4⁻¹ ^ (k + 1) ≤ 2⁻¹ * 2⁻¹ ^ (k + 1) := by
        gcongr
        norm_num
    _ = 2⁻¹ ^ (k + 2) * 1 := by ring
    _ ≤ 2⁻¹ ^ (k + 2) * (1 + 7 / 8 * 4⁻¹ ^ (k + 1)) := by gcongr; exact le_self_add

/-- **The positive rule floor (RF) fails at the exact read-off.** Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem not_hasPositiveRuleFloor_chartInv_halfLaw :
    ¬ loopSkeleton.HasPositiveRuleFloor loopCharge (loopSkeleton.chartInv loopCharge halfLaw) :=
  fun h => h () tsum_chartInv_halfLaw_div_loopCharge

/-- **The rule floor vanishes at the exact read-off**: `Φ_sp(0) = 0`. Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem chargedPhiAtShares_chartInv_halfLaw_zero :
    loopSkeleton.chargedPhiAtShares loopCharge (loopSkeleton.chartInv loopCharge halfLaw) 0 = 0
        := by
  funext R
  obtain ⟨⟩ := R
  rw [chargedPhiAtShares_zero_apply, tsum_chartInv_halfLaw_div_loopCharge, ENNReal.inv_top,
    Pi.zero_apply]

/-- **The least fixed point at the exact read-off is `0`.** Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem chargedLfp_chartInv_halfLaw :
    loopSkeleton.chargedLfp loopCharge (loopSkeleton.chartInv loopCharge halfLaw) = 0 :=
  le_antisymm (chargedLfp_le_of_isSupersolution
    chargedPhiAtShares_chartInv_halfLaw_zero.le) zero_le

/-- **`8/7` is the only solved charge at the exact read-off**: a vector is a fixed point finite and
positive at every rule iff it is `8/7`, the law's own expected charge. Here the law is `Q(a) = 1/2`,
`Q(p_k) = 2^{−(k+1)}` and the charge `γ(a) = 1`, `γ(p_k) = 4^{−k}`, on `R → a | p_1 | p_2 | …`,
`p_k = ⟨R⟩`. -/
theorem isSolvedCharge_chartInv_halfLaw_iff {y : Unit → ℝ≥0∞} :
    loopSkeleton.IsSolvedCharge loopCharge (loopSkeleton.chartInv loopCharge halfLaw) y ↔
      y = fun _ => 8 / 7 := by
  have h87 : loopSkeleton.IsSolvedCharge loopCharge (loopSkeleton.chartInv loopCharge halfLaw)
      (fun _ => 8 / 7) :=
    ⟨fun _ => ENNReal.div_pos (by norm_num) (by norm_num),
      fun _ => ENNReal.div_ne_top (by norm_num) (by norm_num),
      chargedPhiAtShares_chartInv_halfLaw⟩
  refine ⟨fun hy => hy.eq_of_finite h87 isPositiveCharge_loopCharge
    fun R => (isShareProfile_chartInv_halfLaw.2 R).le, ?_⟩
  rintro rfl
  exact h87

/-! ### Bounded charges are needed for the logarithmic number of references -/

/-- **One rule with all powers of a reference** `R → ε | ⟨R⟩^k` (`k ≥ 2`): production `0` is the
terminal `ε`, and production `n ≥ 1` is `⟨R⟩^{n+1}`. -/
abbrev powerSkeletonFromTwo : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ n := if n = 0 then 0 else Finsupp.single () (n + 1)

/-- **The charge** `γ(ε) = 1`, `γ(⟨R⟩^k) = k²/(log k)²`. -/
def logSqCharge : ∀ R, powerSkeletonFromTwo.Production R → ℝ≥0 := fun _ (n : ℕ) =>
  if n = 0 then 1 else Real.toNNReal (((n : ℝ) + 1) ^ 2 / Real.log ((n : ℝ) + 1) ^ 2)

/-- `S₂ = Σ_{k ≥ 2} k^{−2}`. -/
def invSqSum : ℝ≥0∞ := ∑' j : ℕ, (((j : ℝ≥0∞) + 2) ^ 2)⁻¹

/-- `S₃ = Σ_{k ≥ 2} k^{−3}`. -/
def invCubeSum : ℝ≥0∞ := ∑' j : ℕ, (((j : ℝ≥0∞) + 2) ^ 3)⁻¹

/-- `(k^i)⁻¹` read through `ENNReal.ofReal`, at `k = j + 2`. -/
theorem ofReal_inv_add_two_pow (j i : ℕ) :
    ENNReal.ofReal (((j : ℝ) + 2) ^ i)⁻¹ = (((j : ℝ≥0∞) + 2) ^ i)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem invSqSum_ne_top : invSqSum ≠ ⊤ := by
  have hs : Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    simpa using this
  rw [invSqSum]
  simp_rw [← ofReal_inv_add_two_pow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem invSqSum_ne_zero : invSqSum ≠ 0 := by
  intro h
  have := ENNReal.tsum_eq_zero.mp h 0
  simp at this

theorem invCubeSum_le_invSqSum : invCubeSum ≤ invSqSum := by
  refine ENNReal.tsum_le_tsum fun j => ENNReal.inv_le_inv.mpr ?_
  exact pow_le_pow_right₀ (le_add_of_le_right (by norm_num)) (by norm_num)

/-- `(2·S₂)⁻¹·S₂ = 1/2`. -/
theorem inv_two_mul_invSqSum_mul : (2 * invSqSum)⁻¹ * invSqSum = 2⁻¹ := by
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel invSqSum_ne_zero invSqSum_ne_top, mul_one]

theorem inv_two_mul_invSqSum_mul_invCubeSum_le : (2 * invSqSum)⁻¹ * invCubeSum ≤ 2⁻¹ :=
  (by gcongr; exact invCubeSum_le_invSqSum : _ ≤ (2 * invSqSum)⁻¹ * invSqSum).trans
    inv_two_mul_invSqSum_mul.le

/-- The row `P(ε) = 1 − S₃/(2S₂)`, `P(⟨R⟩^k) = k^{−3}/(2S₂)`. -/
def cubeRow (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 1 - (2 * invSqSum)⁻¹ * invCubeSum else (2 * invSqSum)⁻¹ * (((n : ℝ≥0∞) + 1) ^ 3)⁻¹

theorem cubeRow_succ (j : ℕ) : cubeRow (j + 1) = (2 * invSqSum)⁻¹ * (((j : ℝ≥0∞) + 2) ^ 3)⁻¹ := by
  rw [cubeRow, if_neg j.succ_ne_zero]
  push_cast
  rw [add_assoc, one_add_one_eq_two]

theorem tsum_cubeRow : ∑' n, cubeRow n = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp_rw [cubeRow_succ]
  rw [ENNReal.tsum_mul_left, cubeRow, if_pos rfl, ← invCubeSum]
  exact tsub_add_cancel_of_le (inv_two_mul_invSqSum_mul_invCubeSum_le.trans (by norm_num))

/-- **The law** `Q(⟨R⟩^k) ∝ k^{−3}`: `Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `Q(ε) = 1 − S₃/(2S₂)`. -/
def cubeLaw : powerSkeletonFromTwo.ProperLaw where
  productionLaw _ := ⟨cubeRow, ENNReal.summable.hasSum_iff.mpr tsum_cubeRow⟩

theorem cubeLaw_rows (R : Unit) (n : powerSkeletonFromTwo.Production R) :
    cubeLaw.rows R n = cubeRow n := rfl

/-- The charge `γ(ε) = 1`, `γ(⟨R⟩^k) = k²/(log k)²` on `R → ε | ⟨R⟩^k` (`k ≥ 2`) is positive. -/
theorem isPositiveCharge_logSqCharge : powerSkeletonFromTwo.IsPositiveCharge logSqCharge := by
  intro R (n : ℕ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logSqCharge]
  · have hl : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                       linarith)
    simp only [logSqCharge, if_neg hn.ne', Real.toNNReal_pos]
    positivity

/-- The law `Q(⟨R⟩^k) ∝ k^{−3}` on `R → ε | ⟨R⟩^k` (`k ≥ 2`) is strictly positive. -/
theorem isPositiveLaw_cubeLaw : IsPositiveLaw cubeLaw := by
  intro R (n : ℕ)
  change 0 < cubeRow n
  rcases n with _ | j
  · rw [cubeRow, if_pos rfl]
    exact tsub_pos_of_lt (inv_two_mul_invSqSum_mul_invCubeSum_le.trans_lt (by norm_num))
  · rw [cubeRow_succ]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num)
      invSqSum_ne_top)) (ENNReal.inv_ne_zero.mpr (by simp))

theorem powerSkeletonFromTwo_mult_zero (R : Unit) : powerSkeletonFromTwo.mult R (0 : ℕ) = 0 := rfl

theorem powerSkeletonFromTwo_mult_succ (R : Unit) (j : ℕ) :
    powerSkeletonFromTwo.mult R (j + 1) = Finsupp.single () (j + 1 + 1) := by
  simp only [powerSkeletonFromTwo, Nat.add_one_ne_zero, if_false]

theorem refCount_powerSkeletonFromTwo_succ (R : Unit) (j : ℕ) :
    powerSkeletonFromTwo.refCount (R := R) (j + 1 : ℕ) = j + 2 := by
  rw [refCount, powerSkeletonFromTwo_mult_succ, Finsupp.degree_single]

theorem refCount_powerSkeletonFromTwo_zero (R : Unit) :
    powerSkeletonFromTwo.refCount (R := R) (0 : ℕ) = 0 := by
  rw [refCount, powerSkeletonFromTwo_mult_zero, map_zero]

/-- The charge of `⟨R⟩^k`, `k = j + 2`, read through `ENNReal.ofReal`. -/
theorem logSqCharge_succ (R : Unit) (j : ℕ) :
    (logSqCharge R (j + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((j : ℝ) + 2) ^ 2 / Real.log ((j : ℝ) + 2) ^ 2) := by
  rw [logSqCharge, if_neg j.succ_ne_zero,
    show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  rfl

theorem log_add_two_pos (j : ℕ) : 0 < Real.log ((j : ℝ) + 2) :=
  Real.log_pos (by have := j.cast_nonneg (α := ℝ); linarith)

/-- `k^{−3}·(k²/(log k)²) = 1/(k·(log k)²)`, at `k = j + 2`. Here `k²/(log k)²` is the charge of
`⟨R⟩^k` on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem inv_pow_three_mul_logSqCharge (j : ℕ) :
    (((j : ℝ≥0∞) + 2) ^ 3)⁻¹ * logSqCharge () (j + 1 : ℕ) =
      ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) ^ 2)⁻¹ := by
  have hl := log_add_two_pos j
  have hx : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  rw [logSqCharge_succ, ← ofReal_inv_add_two_pow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The mean matrix of the law is** `M_Q = 1/2`. Here the law is `Q(⟨R⟩^k) = k^{−3}/(2S₂)`,
`S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem meanMatrix_cubeLaw : powerSkeletonFromTwo.meanMatrix cubeLaw.rows () () = 2⁻¹ := by
  rw [meanMatrix_apply, tsum_eq_zero_add' ENNReal.summable, powerSkeletonFromTwo_mult_zero]
  simp only [Nat.add_one_ne_zero, if_false, Finsupp.single_eq_same, Finsupp.coe_zero,
    Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add]
  change ∑' j : ℕ, cubeRow (j + 1) * ((j + 1 + 1 : ℕ) : ℝ≥0∞) = 2⁻¹
  simp_rw [cubeRow_succ]
  have hterm : ∀ j : ℕ, (2 * invSqSum)⁻¹ * (((j : ℝ≥0∞) + 2) ^ 3)⁻¹ * ((j + 1 + 1 : ℕ) : ℝ≥0∞) =
      (2 * invSqSum)⁻¹ * (((j : ℝ≥0∞) + 2) ^ 2)⁻¹ := by
    intro j
    have h0 : ((j : ℝ≥0∞) + 2) ≠ 0 := by simp
    have ht : ((j : ℝ≥0∞) + 2) ≠ ⊤ := by simp
    rw [mul_assoc]
    congr 1
    push_cast
    rw [add_assoc, one_add_one_eq_two, pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero 2 h0))
      (Or.inl (ENNReal.pow_ne_top ht)), mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← invSqSum, inv_two_mul_invSqSum_mul]

/-- **The charge per node of the law is finite**: `d^γ_Q < ∞`. Here the law is
`Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, and the charge `γ(ε) = 1`,
`γ(⟨R⟩^k) = k²/(log k)²`, on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem chargePerNode_cubeLaw_ne_top :
    powerSkeletonFromTwo.chargePerNode logSqCharge cubeLaw.rows () ≠ ⊤ := by
  have hs := Real.summable_inv_mul_log_sq_nat_add_two
  rw [chargePerNode_apply, tsum_eq_zero_add' ENNReal.summable]
  change cubeRow 0 * (logSqCharge () 0 : ℝ≥0∞) +
    ∑' j : ℕ, cubeRow (j + 1) * (logSqCharge () (j + 1) : ℝ≥0∞) ≠ ⊤
  simp_rw [cubeRow_succ, mul_assoc, inv_pow_three_mul_logSqCharge]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by
    have := log_add_two_pos j; positivity) hs]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp [invSqSum_ne_zero]))
      ENNReal.ofReal_ne_top⟩
  rw [cubeRow, if_pos rfl]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- **The law is of finite expected charge**: `Γ̄^γ_Q ≤ 2·d^γ_Q < ∞`. Here the law is
`Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, and the charge `γ(ε) = 1`,
`γ(⟨R⟩^k) = k²/(log k)²`, on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem hasFiniteExpectedCharge_cubeLaw :
    powerSkeletonFromTwo.HasFiniteExpectedCharge logSqCharge cubeLaw.rows := by
  set d := powerSkeletonFromTwo.chargePerNode logSqCharge cubeLaw.rows () with hd
  have hle : powerSkeletonFromTwo.expectedCharge logSqCharge cubeLaw.rows ≤ fun _ => 2 * d := by
    refine expectedCharge_le_of_le fun R => ?_
    obtain ⟨⟩ := R
    rw [Pi.add_apply, smul_apply_unit, meanMatrix_cubeLaw,
      ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top, two_mul]
  intro R
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    chargePerNode_cubeLaw_ne_top) (hle R)

/-- **The law's `x log x` moment is finite**: `Σ_p Q(p)·|p|·log(1 + |p|) < ∞`. Here the law is
`Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, on `R → ε | ⟨R⟩^k`
(`k ≥ 2`). -/
theorem tsum_cubeLaw_mul_refCount_mul_log_ne_top :
    ∑' p : powerSkeletonFromTwo.Production (), cubeLaw.rows () p * powerSkeletonFromTwo.refCount p *
      ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount p)) ≠ ⊤ := by
  have hs := Real.summable_log_add_one_div_sq_nat_add_two
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [refCount_powerSkeletonFromTwo_zero, refCount_powerSkeletonFromTwo_succ,
      CharP.cast_eq_zero,
    mul_zero,
    zero_mul, zero_add, cubeLaw_rows, cubeRow_succ]
  have hterm : ∀ j : ℕ, (2 * invSqSum)⁻¹ * (((j : ℝ≥0∞) + 2) ^ 3)⁻¹ * ((j + 2 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (1 + ((j + 2 : ℕ) : ℝ))) =
      (2 * invSqSum)⁻¹ * ENNReal.ofReal (Real.log ((j : ℝ) + 3) / ((j : ℝ) + 2) ^ 2) := by
    intro j
    have hx : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← ofReal_inv_add_two_pow, show ((j + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((j : ℝ) + 2) by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; push_cast; simp,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [show (1 : ℝ) + ((j : ℝ) + 2) = (j : ℝ) + 3 by ring]
    field_simp
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => div_nonneg
    (Real.log_nonneg (by have := j.cast_nonneg (α := ℝ); linarith)) (by positivity)) hs]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp [invSqSum_ne_zero]))
    ENNReal.ofReal_ne_top

/-- **The shares' mean logarithmic number of references diverges at every finite vector**: for every
`y` finite at the rule, the family `sp^y` of the law has `Σ_p sp^y_p·log(1 + |p|) = ∞`. Here the law
is `Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, and the charge
`γ(ε) = 1`, `γ(⟨R⟩^k) = k²/(log k)²`, on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem tsum_lawFamily_cubeLaw_mul_log_eq_top {y : Unit → ℝ≥0∞} (hy : y () ≠ ⊤) :
    ∑' p : powerSkeletonFromTwo.Production (), powerSkeletonFromTwo.lawFamily logSqCharge cubeLaw y
        () p *
      ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount p)) = ⊤ := by
  have hns := Real.not_summable_inv_mul_log_nat_add_two
  set c : ℝ≥0∞ := (2 * invSqSum)⁻¹ / y () with hc
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top invSqSum_ne_top), hy⟩
  have hdiv : ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))⁻¹ = ⊤ := by
    have hnn : ∀ j : ℕ, 0 ≤ (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))⁻¹ := fun j => by
      have := log_add_two_pos j; positivity
    refine ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr ?_
    simpa only [Real.coe_toNNReal _ (hnn _)] using hns
  have hterm : ∀ j : ℕ, c * ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))⁻¹ ≤
      powerSkeletonFromTwo.lawFamily logSqCharge cubeLaw y () (j + 1) *
        ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount (R := ()) (j + 1))) := by
    intro j
    have hl := log_add_two_pos j
    have hx : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [lawFamily_apply, refCount_powerSkeletonFromTwo_succ,
      show (cubeLaw.productionLaw () (j + 1) : ℝ≥0∞) = cubeRow (j + 1) from rfl, cubeRow_succ]
    calc c * ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))⁻¹
        = c * (ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) ^ 2)⁻¹ *
            ENNReal.ofReal (Real.log ((j : ℝ) + 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
      _ ≤ c * ((((j : ℝ≥0∞) + 2) ^ 3)⁻¹ * logSqCharge () (j + 1 : ℕ) *
            ENNReal.ofReal (Real.log (1 + ((j + 2 : ℕ) : ℝ)))) := by
          rw [inv_pow_three_mul_logSqCharge]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (Real.log_le_log hx (by push_cast; linarith))) zero_le)
            zero_le
      _ ≤ _ := by
          rw [hc, div_eq_mul_inv, div_eq_mul_inv]
          calc (2 * invSqSum)⁻¹ * (y ())⁻¹ * ((((j : ℝ≥0∞) + 2) ^ 3)⁻¹ *
                (logSqCharge () (j + 1) : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 + ((j + 2 : ℕ) : ℝ))))
              = (2 * invSqSum)⁻¹ * (((j : ℝ≥0∞) + 2) ^ 3)⁻¹ *
                  (logSqCharge () (j + 1) : ℝ≥0∞) * (y ())⁻¹ *
                  ENNReal.ofReal (Real.log (1 + ((j + 2 : ℕ) : ℝ))) := by ring
            _ ≤ _ := by
                gcongr
                exact le_prodCharge logSqCharge y (R := ()) (j + 1)
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = c * ⊤ := (ENNReal.mul_top hc0).symm
    _ = ∑' j : ℕ, c * ENNReal.ofReal (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))⁻¹ := by
        rw [ENNReal.tsum_mul_left, hdiv]
    _ ≤ ∑' j : ℕ, powerSkeletonFromTwo.lawFamily logSqCharge cubeLaw y () (j + 1) *
          ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount (R := ()) (j + 1))) :=
        ENNReal.tsum_le_tsum hterm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
          (fun p : ℕ => powerSkeletonFromTwo.lawFamily logSqCharge cubeLaw y () p *
            ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount (R := ()) p)))

/-- **At the exact read-off the mean logarithmic number of references diverges**:
`Σ_p sp_p·log(1 + |p|) = ∞` for `sp` the exact read-off of the law, which is of finite expected
charge (`CountableSkeleton.FiniteRuleWitness.hasFiniteExpectedCharge_cubeLaw`) with a finite
`x log x` moment (`CountableSkeleton.FiniteRuleWitness.tsum_cubeLaw_mul_refCount_mul_log_ne_top`).
Here the law is `Q(⟨R⟩^k) = k^{−3}/(2S₂)`, `S₂ = Σ_{k ≥ 2} k^{−2}`, with the rest on `ε`, and the
charge `γ(ε) = 1`, `γ(⟨R⟩^k) = k²/(log k)²`, on `R → ε | ⟨R⟩^k` (`k ≥ 2`). -/
theorem tsum_chartInv_cubeLaw_mul_log_eq_top :
    ∑' p : powerSkeletonFromTwo.Production (), powerSkeletonFromTwo.chartInv logSqCharge cubeLaw ()
        p *
      ENNReal.ofReal (Real.log (1 + powerSkeletonFromTwo.refCount p)) = ⊤ :=
  tsum_lawFamily_cubeLaw_mul_log_eq_top (hasFiniteExpectedCharge_cubeLaw ())

/-- **The charge `k²/(log k)²` is unbounded.** Here it is the charge of `⟨R⟩^k` on `R → ε | ⟨R⟩^k`
(`k ≥ 2`). -/
theorem not_isBoundedCharge_logSqCharge : ¬ powerSkeletonFromTwo.IsBoundedCharge logSqCharge := by
  rintro ⟨C, hC⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (4 * (C : ℝ))
  have hx : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hl := log_add_two_pos j
  have hlog : Real.log ((j : ℝ) + 2) ≤ 2 * Real.sqrt ((j : ℝ) + 2) := by
    have := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hsq : Real.log ((j : ℝ) + 2) ^ 2 ≤ 4 * ((j : ℝ) + 2) := by
    calc Real.log ((j : ℝ) + 2) ^ 2 ≤ (2 * Real.sqrt ((j : ℝ) + 2)) ^ 2 := by gcongr
      _ = 4 * ((j : ℝ) + 2) := by rw [mul_pow, Real.sq_sqrt hx.le]; norm_num
  have hge : ((j : ℝ) + 2) / 4 ≤ ((j : ℝ) + 2) ^ 2 / Real.log ((j : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hCj := hC () (j + 1)
  have : ((j : ℝ) + 2) ^ 2 / Real.log ((j : ℝ) + 2) ^ 2 ≤ C := by
    have h := (ENNReal.coe_le_coe.mpr hCj)
    rw [logSqCharge_succ, ← ENNReal.ofReal_coe_nnreal] at h
    exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp h
  linarith

end FiniteRuleWitness

end CountableSkeleton

end PricedGrammars

end
