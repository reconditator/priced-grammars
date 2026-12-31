/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.StructureChange.ReferenceInlining
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Pricing.WallAnyApproach
import PricedGrammars.StructureChange.InlineCarriedLaw

/-!
# Witness: the dial and its read-off are not carried by inlining a reference

On `o → ⟨A⟩ | b`, `A → a` at the law `(q, 1 − q)` and the unit charge, inline the reference to `A`.
At a share scale `s > 0` the discounted expected charge at `o` is `(1 + q/s)/s` before and
`(1 + q)/s` after: the discount counts one factor per node, and the inlined production is one node
that stands for two. For `0 < q < 1` the two values, and the read-offs at the kept production
`o → b`, agree exactly at share scale one.

## Main definitions

* `DialInliningWitness.passSkeleton`, `DialInliningWitness.passLaw`,
  `DialInliningWitness.passSite` — the skeleton, its law and the inlined reference.

## Main results

* `DialInliningWitness.discountedExpectedCharge_eq`,
  `DialInliningWitness.discountedExpectedCharge_inlined_eq` — the two discounted expected charges in
  closed form.
* `DialInliningWitness.shareScaleReadOff_eq_iff` — for `0 < q < 1` the read-off at `o → b` is
  carried exactly at share scale one.

## Modeling decisions

* The inlined skeleton is `Skeleton.InlineSite.graph`: it keeps the rule `A`, which nothing
  references any more. The carried law and charge are `carriedRows` and `inlinedCharge`.

## Scope

* One grammar at the unit charge. That the discounted expected charge is carried at share scale one
  only, at every inlined reference of positive probability under a proper law and a positive charge,
  at a share scale above both spectral radii, is
  `Skeleton.InlineSite.discountedExpectedCharge_carriedRows_eq_iff`.

## Tags

witness, inlining, dial, share scale, discounted expected charge, read-off
-/

@[expose] public section

namespace PricedGrammars

namespace DialInliningWitness

open Skeleton

/-- The skeleton `o → ⟨A⟩ | b`, `A → a`, with `o = true` and `A = false`; `o → ⟨A⟩` is the
production `true` of `o`. -/
def passSkeleton : Skeleton Bool where
  Production R := cond R Bool Unit
  eFin R := match R with
    | true => inferInstanceAs (Fintype Bool)
    | false => inferInstanceAs (Fintype Unit)
  nonempty R := match R with
    | true => inferInstanceAs (Nonempty Bool)
    | false => inferInstanceAs (Nonempty Unit)
  mult R := match R with
    | true => fun (p : Bool) S => if p = true ∧ S = false then 1 else 0
    | false => fun _ _ => 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law `(q, 1 − q)` at `o` in `o → ⟨A⟩ | b`, `A → a`; `A → a` has probability one. -/
def passLaw (q : ℝ) : passSkeleton.ProdFun := fun R => match R with
  | true => fun (p : Bool) => if p = true then q else 1 - q
  | false => fun _ => 1

/-- The reference to `A` in the production `o → ⟨A⟩` of `o → ⟨A⟩ | b`, `A → a`. -/
def passSite : passSkeleton.InlineSite where
  rule := true
  prod := (true : Bool)
  target := false
  ref := ⟨0, by decide⟩

/-- The rows of the law `(q, 1 − q)` of `o → ⟨A⟩ | b`, `A → a` sum to one. -/
theorem sum_passLaw (q : ℝ) (R : Bool) : ∑ p, passLaw q R p = 1 := by
  cases R
  · change ∑ _p : Unit, (1 : ℝ) = 1
    simp
  · change ∑ p : Bool, (if p = true then q else 1 - q) = 1
    simp

/-- The law `(q, 1 − q)` of `o → ⟨A⟩ | b`, `A → a` is proper for `0 ≤ q ≤ 1`. -/
theorem passLaw_isProperLaw {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    passSkeleton.IsProperLaw (passLaw q) := by
  refine ⟨fun R p => ?_, sum_passLaw q⟩
  cases R
  · exact zero_le_one
  · cases p
    · change (0 : ℝ) ≤ 1 - q
      linarith
    · exact h0

/-- The system of `o → ⟨A⟩ | b`, `A → a` at the law `(q, 1 − q)` and a vector `y`, written out. -/
theorem system_eq (γ : passSkeleton.ProdFun) (q : ℝ) (y : Bool → ℝ) :
    passSkeleton.chargePerNode γ (passLaw q) + (passSkeleton.meanMatrix (passLaw q)).mulVec y =
      fun R => bif R then q * (γ true (true : Bool) + y false) + (1 - q) * γ true (false : Bool)
        else γ false () := by
  funext R
  rw [Pi.add_apply, mulVec_meanMatrix_apply, chargePerNode]
  cases R
  · change ∑ p : Unit, (1 : ℝ) * γ false p + ∑ _p : Unit, (1 : ℝ) * ∑ S : Bool,
      ((0 : ℕ) : ℝ) * y S = γ false ()
    simp only [one_mul, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_singleton _ _
  · change ∑ p : Bool, (if p = true then q else 1 - q) * γ true p + ∑ p : Bool,
      (if p = true then q else 1 - q) * ∑ S : Bool,
        ((if p = true ∧ S = false then 1 else 0 : ℕ) : ℝ) * y S =
          q * (γ true (true : Bool) + y false) + (1 - q) * γ true (false : Bool)
    simp only [Fintype.sum_bool]
    simp
    ring

/-- The system of `o → ⟨A⟩ | b`, `A → a` after inlining `A`, at the carried rows of the law
`(q, 1 − q)` and a vector `y`, written out. -/
theorem system_inlined_eq (γ : passSkeleton.ProdFun) (q : ℝ) (y : Bool → ℝ) :
    passSite.graph.chargePerNode (passSite.inlinedCharge γ) (passSite.carriedRows (passLaw q)) +
        (passSite.graph.meanMatrix (passSite.carriedRows (passLaw q))).mulVec y =
      fun R => bif R then q * (γ true (true : Bool) + γ false ()) + (1 - q) * γ true (false : Bool)
        else γ false () := by
  funext R
  cases R
  · rw [passSite.system_carriedRows_of_ne γ (passLaw q) y (R := false) (by decide), system_eq]
    rfl
  · refine (passSite.system_carriedRows_rule γ (sum_passLaw q _) y).trans ?_
    rw [system_eq]
    change q * (γ true (true : Bool) + y false) + (1 - q) * γ true (false : Bool) +
      q * (γ false () - y false) =
        q * (γ true (true : Bool) + γ false ()) + (1 - q) * γ true (false : Bool)
    ring

/-- Every share scale `s > 0` is above the spectral radius of the mean matrix of `o → ⟨A⟩ | b`,
`A → a` at the law `(q, 1 − q)`, `0 ≤ q ≤ 1`. -/
theorem realRadius_lt {q s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : 0 < s) :
    (passSkeleton.meanMatrix (passLaw q)).realRadius < s := by
  refine Matrix.realRadius_lt_of_add_mulVec_le
    (passSkeleton.meanMatrix_nonneg (passLaw_isProperLaw h0 h1).1) (d := fun _ => 1)
    (z := fun R => bif R then (1 + q / s) / s else 1 / s) hs (fun _ => one_pos)
    (fun R => by cases R <;> simp only [cond_true, cond_false] <;> positivity) fun R => ?_
  have h := congrFun (system_eq (fun _ _ => 1) q
    (fun R => bif R then (1 + q / s) / s else 1 / s)) R
  have hc : passSkeleton.chargePerNode (fun _ _ => 1) (passLaw q) R = 1 := by
    simp only [chargePerNode, mul_one]
    exact (passLaw_isProperLaw h0 h1).2 R
  rw [Pi.add_apply, hc] at h
  rw [h]
  cases R
  · simp only [cond_false]
    rw [mul_one_div_cancel hs.ne']
  · simp only [cond_true, cond_false]
    rw [mul_div_cancel₀ _ hs.ne']
    exact le_of_eq (by ring)

/-- Every share scale `s > 0` is above the spectral radius of the mean matrix of `o → ⟨A⟩ | b`,
`A → a` after inlining `A`, at the carried rows of the law `(q, 1 − q)`, `0 ≤ q ≤ 1`. -/
theorem realRadius_inlined_lt {q s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : 0 < s) :
    (passSite.graph.meanMatrix (passSite.carriedRows (passLaw q))).realRadius < s := by
  have hp := passSite.isProperLaw_carriedRows (passLaw_isProperLaw h0 h1)
  refine Matrix.realRadius_lt_of_add_mulVec_le (passSite.graph.meanMatrix_nonneg hp.1)
    (d := passSite.graph.chargePerNode (passSite.inlinedCharge fun _ _ => 1)
      (passSite.carriedRows (passLaw q)))
    (z := fun R => bif R then (1 + q) / s else 1 / s) hs (fun R => ?_)
    (fun R => by cases R <;> simp only [cond_true, cond_false] <;> positivity) fun R => ?_
  · have h := congrFun (system_inlined_eq (fun _ _ => 1) q 0) R
    rw [Matrix.mulVec_zero, add_zero] at h
    rw [h]
    cases R <;> simp only [cond_true, cond_false] <;> linarith
  · have h := congrFun (system_inlined_eq (fun _ _ => 1) q
      (fun R => bif R then (1 + q) / s else 1 / s)) R
    rw [Pi.add_apply] at h
    rw [h]
    cases R
    · simp only [cond_false]
      rw [mul_one_div_cancel hs.ne']
    · simp only [cond_true]
      rw [mul_div_cancel₀ _ hs.ne']
      exact le_of_eq (by ring)

/-- **The discounted expected charge of `o → ⟨A⟩ | b`, `A → a`** at the law `(q, 1 − q)` with
`0 ≤ q ≤ 1`, the unit charge and a share scale `s > 0`: it is `(1 + q/s)/s` at `o` and `1/s` at `A`.
At `q = 1` it is `1/s + 1/s²` at `o`. -/
theorem discountedExpectedCharge_eq {q s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : 0 < s) :
    passSkeleton.discountedExpectedCharge (fun _ _ => 1) (passLaw q) s =
      fun R => bif R then (1 + q / s) / s else 1 / s := by
  refine (eq_discountedExpectedCharge_of_smul_eq _ (passLaw_isProperLaw h0 h1).1
    (realRadius_lt h0 h1 hs) ?_).symm
  rw [system_eq]
  funext R
  rw [Pi.smul_apply, smul_eq_mul]
  cases R
  · simp only [cond_false]
    rw [mul_one_div_cancel hs.ne']
  · simp only [cond_true, cond_false]
    rw [mul_div_cancel₀ _ hs.ne']
    ring

/-- **The discounted expected charge of `o → ⟨A⟩ | b`, `A → a` after inlining `A`**, at the carried
rows and charge of the law `(q, 1 − q)` with `0 ≤ q ≤ 1` and the unit charge, at a share scale
`s > 0`: it is `(1 + q)/s` at `o` and `1/s` at `A`. At `q = 1` it is `2/s` at `o`. -/
theorem discountedExpectedCharge_inlined_eq {q s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : 0 < s) :
    passSite.graph.discountedExpectedCharge (passSite.inlinedCharge fun _ _ => 1)
        (passSite.carriedRows (passLaw q)) s =
      fun R => bif R then (1 + q) / s else 1 / s := by
  refine (eq_discountedExpectedCharge_of_smul_eq _
    (passSite.isProperLaw_carriedRows (passLaw_isProperLaw h0 h1)).1
    (realRadius_inlined_lt h0 h1 hs) ?_).symm
  rw [system_inlined_eq]
  funext R
  rw [Pi.smul_apply, smul_eq_mul]
  cases R
  · simp only [cond_false]
    rw [mul_one_div_cancel hs.ne']
  · simp only [cond_true]
    rw [mul_div_cancel₀ _ hs.ne']
    ring

/-- The production `o → b` of `o → ⟨A⟩ | b`, `A → a` is not the inlined one. -/
theorem kept_ne : (⟨true, (false : Bool)⟩ : Σ R, passSkeleton.Production R) ≠
    ⟨passSite.rule, passSite.prod⟩ := fun h =>
  absurd (eq_of_heq (Sigma.mk.inj_iff.1 h).2) Bool.false_ne_true

/-- **The read-off is not carried by inlining.** On `o → ⟨A⟩ | b`, `A → a` with `0 < q < 1` at
`o → ⟨A⟩`, the unit charge and a share scale `s > 0`: the read-off at the kept production `o → b`
is the same before and after inlining `A` if and only if `s = 1`. -/
theorem shareScaleReadOff_eq_iff {q s : ℝ} (h0 : 0 < q) (h1 : q < 1) (hs : 0 < s) :
    passSite.graph.shareScaleReadOff (passSite.inlinedCharge fun _ _ => 1) s
        (passSite.carriedRows (passLaw q)) true (passSite.baseProduction (false : Bool) kept_ne) =
      passSkeleton.shareScaleReadOff (fun _ _ => 1) s (passLaw q) true (false : Bool) ↔
    s = 1 := by
  have hq : (0 : ℝ) < 1 - q := by linarith
  have hn : (passSite.graph.n true : ℝ) = 2 := by
    have h := passSite.graph_n_rule
    have h' : passSkeleton.n passSite.rule + passSkeleton.n passSite.target = 3 := by decide
    have h2 : passSite.graph.n true = 2 := by
      change passSite.graph.n passSite.rule = 2
      omega
    rw [h2]
    norm_num
  have hn' : (passSkeleton.n true : ℝ) = 2 := by
    have h : passSkeleton.n true = 2 := by decide
    rw [h]
    norm_num
  have hL : passSite.graph.shareScaleReadOff (passSite.inlinedCharge fun _ _ => 1) s
      (passSite.carriedRows (passLaw q)) true (passSite.baseProduction (false : Bool) kept_ne) =
        2 * (1 - q) / (1 + q) := by
    rw [shareScaleReadOff_apply, hn, prodChargeAtDiscounted_apply,
      discountedExpectedCharge_inlined_eq h0.le h1.le hs]
    change 2 * (1 - q) * (1 + ∑ S : Bool, ((0 : ℕ) : ℝ) * _) / (s * ((1 + q) / s)) = _
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one]
    rw [mul_div_cancel₀ _ hs.ne']
  have hR : passSkeleton.shareScaleReadOff (fun _ _ => 1) s (passLaw q) true (false : Bool) =
      2 * (1 - q) / (1 + q / s) := by
    have hy := congrFun (discountedExpectedCharge_eq h0.le h1.le hs) true
    change (passSkeleton.n true : ℝ) * (1 - q) * (1 + ∑ S : Bool,
      ((if false = true ∧ S = false then 1 else 0 : ℕ) : ℝ) * _) /
        (s * passSkeleton.discountedExpectedCharge (fun _ _ => 1) (passLaw q) s true) = _
    rw [hy, hn']
    simp only [cond_true, Bool.false_eq_true, false_and, if_false, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero, mul_one]
    rw [mul_div_cancel₀ _ hs.ne']
  have hp : 0 < 1 + q / s := by positivity
  rw [hL, hR, div_eq_div_iff (by linarith) hp.ne']
  constructor
  · intro h
    have h2 := mul_left_cancel₀ (by positivity : (2 * (1 - q)) ≠ 0) h
    have h3 : q / s = q := by linarith
    rw [div_eq_iff hs.ne'] at h3
    have h4 : q * (s - 1) = 0 := by linarith
    have := (mul_eq_zero.1 h4).resolve_left h0.ne'
    linarith
  · rintro rfl
    rw [div_one]

end DialInliningWitness

end PricedGrammars
