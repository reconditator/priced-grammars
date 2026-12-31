/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
import PricedGrammars.Countable.FiniteSkeletonDialLimitReach

/-!
# The dial limit off the cyclic components can read the charge

A witness on the finite skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, read as a
countable skeleton, at the law `1/3` on each production of `T` and `(3/10, 7/10)` at `A` and at `B`:
a proper strictly positive law, the mean matrix of real spectral radius `3/5`, and every rule
reachable from `T`. At the charge `c > 0` on `B → b` and `1` on every other production, the dial
limit at `T` is `(1/(1+D), D/(1+D), 0)` with `D = (3 + 7c)/10`: at the unit charge `(1/2, 1/2, 0)`,
at `c = 5` `(5/24, 19/24, 0)`. The dial limit at a rule outside the cyclic components can depend on
the charge, whereas at a rule of a cyclic component of largest block radius within its reach it is
the size-biased share vector at every positive charge, under a proper strictly positive law
(`Skeleton.isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach`).

## Main definitions

* `DialLimitChargeWitness.skeleton`, `DialLimitChargeWitness.law`,
  `DialLimitChargeWitness.charge` — the grammar, its law and the charges `c` on `B → b`.
* `DialLimitChargeWitness.dialLimit` — the dial limit at `T` as a function of `c`.

## Main results

* `DialLimitChargeWitness.isDialLimitAt_start` — at every `c > 0` the dial limit at `T` is
  `dialLimit c`.
* `DialLimitChargeWitness.dialLimit_start_depends_on_charge` — at `c = 1` and `c = 5` the dial
  limits at `T` are `(1/2, 1/2, 0)` and `(5/24, 19/24, 0)`, and they differ.

## Modeling decisions

* Rules `T = 0`, `A = 1`, `B = 2` of `Fin 3`; at `T` production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is
  `t`; at `A` and `B` production `0` is the doubling. The dial limit is that of the skeleton read
  as a countable one (`Skeleton.toCountableSkeleton`); its values are the finite read-off's limit
  divided by the number `3` of productions of `T`.
* The dial limit is reached through `Skeleton.isDialLimitAt_toCountableSkeleton_of_tendsto`: the
  global rate at `T` is the spectral radius `3/5`, and the read-off at `T` is computed in closed
  form above it.

## Scope

* One grammar, one law and the one-parameter family of charges `c` on `B → b`; only the dial limit
  at `T` is computed here.

## Tags

dial limit, charge, witness, global rate, read-off
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace DialLimitChargeWitness

open Skeleton

/-- **The skeleton** `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 3`
(`T = 0`, `A = 1`, `B = 2`): at `T` production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is `t`; at `A`
and `B` production `0` is the doubling and `1` the terminal one. -/
@[reducible] def skeleton : Skeleton (Fin 3) where
  Production R := Fin (2 + (1 - R.val))
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p.val = 0 ∧ S = 1 then 1 else if p.val = 1 ∧ S = 2 then 1 else 0)
    else (if p.val = 0 ∧ S = R then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law of the witness**: `1/3` on each production of `T`, `(3/10, 7/10)` at `A` and at `B`.
-/
def law : skeleton.ProdFun := fun R p =>
  if R = 0 then 1 / 3 else if p.val = 0 then 3 / 10 else 7 / 10

/-- **The charge of the witness**: `c` on `B → b` and `1` on every other production. -/
def charge (c : ℝ) : skeleton.ProdFun := fun R p => if R = 2 ∧ p.val = 1 then c else 1

/-- A sum over the productions of `T` in the witness skeleton is the sum of its three terms. -/
theorem sum_zero (f : skeleton.Production 0 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  change ∑ p : Fin 3, f p = _
  rw [Fin.sum_univ_three]
  rfl

/-- A sum over the productions of `A` in the witness skeleton is the sum of its two terms. -/
theorem sum_one (f : skeleton.Production 1 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change ∑ p : Fin 2, f p = _
  rw [Fin.sum_univ_two]
  rfl

/-- A sum over the productions of `B` in the witness skeleton is the sum of its two terms. -/
theorem sum_two (f : skeleton.Production 2 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change ∑ p : Fin 2, f p = _
  rw [Fin.sum_univ_two]
  rfl

/-- The law of the witness is proper: nonnegative, each row summing to one. -/
theorem isProperLaw : skeleton.IsProperLaw law := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [law]; split_ifs <;> norm_num
  · fin_cases R
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [sum_zero]; norm_num [law]
    · rw [sum_one]; norm_num [law]
    · rw [sum_two]; norm_num [law, Fin.ext_iff]

/-- The law of the witness is strictly positive. -/
theorem isPositiveLaw : skeleton.IsPositiveLaw law := by
  intro R p
  simp only [law]; split_ifs <;> norm_num

/-- At `c > 0` the charge of the witness is positive. -/
theorem isPositiveCharge {c : ℝ} (hc : 0 < c) : skeleton.IsPositiveCharge (charge c) := by
  intro R p
  simp only [charge]; split_ifs <;> norm_num [hc]

/-- The entry `(0, 0)` of the mean matrix of the law of the witness is `0`. -/
theorem meanMatrix_00 : skeleton.meanMatrix law 0 0 = 0 := by
  rw [meanMatrix_apply, sum_zero]; norm_num [law]

/-- The entry `(0, 1)` of the mean matrix of the law of the witness is `1/3`. -/
theorem meanMatrix_01 : skeleton.meanMatrix law 0 1 = 1 / 3 := by
  rw [meanMatrix_apply, sum_zero]; norm_num [law]

/-- The entry `(0, 2)` of the mean matrix of the law of the witness is `1/3`. -/
theorem meanMatrix_02 : skeleton.meanMatrix law 0 2 = 1 / 3 := by
  rw [meanMatrix_apply, sum_zero]; norm_num [law]

/-- The entry `(1, 0)` of the mean matrix of the law of the witness is `0`. -/
theorem meanMatrix_10 : skeleton.meanMatrix law 1 0 = 0 := by
  rw [meanMatrix_apply, sum_one]; norm_num [law]

/-- The entry `(1, 1)` of the mean matrix of the law of the witness is `3/5`. -/
theorem meanMatrix_11 : skeleton.meanMatrix law 1 1 = 3 / 5 := by
  rw [meanMatrix_apply, sum_one]; norm_num [law]

/-- The entry `(1, 2)` of the mean matrix of the law of the witness is `0`. -/
theorem meanMatrix_12 : skeleton.meanMatrix law 1 2 = 0 := by
  rw [meanMatrix_apply, sum_one]; norm_num [law]

/-- The entry `(2, 0)` of the mean matrix of the law of the witness is `0`. -/
theorem meanMatrix_20 : skeleton.meanMatrix law 2 0 = 0 := by
  rw [meanMatrix_apply, sum_two]; norm_num [law, Fin.ext_iff]

/-- The entry `(2, 1)` of the mean matrix of the law of the witness is `0`. -/
theorem meanMatrix_21 : skeleton.meanMatrix law 2 1 = 0 := by
  rw [meanMatrix_apply, sum_two]; norm_num [law, Fin.ext_iff]

/-- The entry `(2, 2)` of the mean matrix of the law of the witness is `3/5`. -/
theorem meanMatrix_22 : skeleton.meanMatrix law 2 2 = 3 / 5 := by
  rw [meanMatrix_apply, sum_two]; norm_num [law, Fin.ext_iff]

/-- The mean matrix of the law of the witness applied to a vector: `(v_A + v_B)/3` at `T`, `(3/5)·v`
at `A` and at `B`. -/
theorem mulVec_law (v : Fin 3 → ℝ) (i : Fin 3) :
    (skeleton.meanMatrix law *ᵥ v) i = if i = 0 then (v 1 + v 2) / 3 else 3 / 5 * v i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [meanMatrix_00, meanMatrix_01, meanMatrix_02, meanMatrix_10, meanMatrix_11,
    meanMatrix_12, meanMatrix_20, meanMatrix_21, meanMatrix_22]
  ring

/-- The real spectral radius of the mean matrix of the law of the witness is `3/5` (`(10/9, 1, 1)`
is a positive eigenvector, by `DialLimitChargeWitness.mulVec_law`). -/
theorem realRadius_law : (skeleton.meanMatrix law).realRadius = 3 / 5 := by
  refine Matrix.realRadius_eq_of_mulVec_eq (skeleton.meanMatrix_nonneg isProperLaw.1)
    (v := ![10 / 9, 1, 1]) (fun i => by fin_cases i <;> norm_num) (by norm_num) fun i => ?_
  rw [mulVec_law]
  fin_cases i <;> simp
  norm_num

/-- Every rule of the witness skeleton is reachable from `T`. -/
theorem isPreconditioned : skeleton.IsPreconditioned 0 := by
  intro T
  fin_cases T
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨0, by decide⟩ :
      skeleton.Production 0) trivial (by decide)
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨1, by decide⟩ :
      skeleton.Production 0) trivial (by decide)

/-- The charge per node at `T` is `1`. Here the law is that of the witness and the charge is `c` on
`B → b` and `1` elsewhere. -/
theorem chargePerNode_0 (c : ℝ) : skeleton.chargePerNode (charge c) law 0 = 1 := by
  rw [chargePerNode_apply, sum_zero]; norm_num [law, charge, Fin.ext_iff]

/-- The charge per node at `A` is `1`. Here the law is that of the witness and the charge is `c` on
`B → b` and `1` elsewhere. -/
theorem chargePerNode_1 (c : ℝ) : skeleton.chargePerNode (charge c) law 1 = 1 := by
  rw [chargePerNode_apply, sum_one]; norm_num [law, charge, Fin.ext_iff]

/-- The charge per node at `B` is `(3 + 7c)/10`. Here the law is that of the witness and the charge
is `c` on `B → b` and `1` elsewhere. -/
theorem chargePerNode_2 (c : ℝ) :
    skeleton.chargePerNode (charge c) law 2 = (3 + 7 * c) / 10 := by
  rw [chargePerNode_apply, sum_two]; norm_num [law, charge, Fin.ext_iff]; ring

/-- At a share scale `𝔰` above the spectral radius `3/5`, the discounted expected charge is
`1/(𝔰 − 3/5)` at `A`, `D/(𝔰 − 3/5)` at `B` with `D = (3 + 7c)/10`, and solves
`𝔰·y(T) = 1 + (y(A) + y(B))/3` at `T`. Here the law is that of the witness and the charge is `c` on
`B → b` and `1` elsewhere. -/
theorem discountedExpectedCharge_charge (c : ℝ) {s : ℝ} (hs : 3 / 5 < s) :
    skeleton.discountedExpectedCharge (charge c) law s 1 = 1 / (s - 3 / 5) ∧
      skeleton.discountedExpectedCharge (charge c) law s 2 = (3 + 7 * c) / 10 / (s - 3 / 5) ∧
      s * skeleton.discountedExpectedCharge (charge c) law s 0 =
        1 + (skeleton.discountedExpectedCharge (charge c) law s 1 +
          skeleton.discountedExpectedCharge (charge c) law s 2) / 3 := by
  have h := smul_discountedExpectedCharge (charge c) isProperLaw.1
    (show (skeleton.meanMatrix law).realRadius < s by rw [realRadius_law]; exact hs)
  have hi : ∀ i, s * skeleton.discountedExpectedCharge (charge c) law s i =
      skeleton.chargePerNode (charge c) law i +
        (skeleton.meanMatrix law *ᵥ skeleton.discountedExpectedCharge (charge c) law s) i :=
    fun i => congrFun h i
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  rw [mulVec_law, chargePerNode_0] at h0
  rw [mulVec_law, chargePerNode_1] at h1
  rw [mulVec_law, chargePerNode_2] at h2
  simp only [if_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    if_false] at h0 h1 h2
  have he : s - 3 / 5 ≠ 0 := (sub_pos.2 hs).ne'
  refine ⟨?_, ?_, h0⟩
  · rw [eq_div_iff he]; linarith
  · rw [eq_div_iff he]; linarith

/-- In the witness skeleton `T` has three productions. -/
theorem n_zero : skeleton.n 0 = 3 := rfl

/-- The read-off at `T` above the spectral radius, in closed form. Here the law is that of the
witness, the charge is `c > 0` on `B → b` and `1` elsewhere, and the share scale is above `3/5`. -/
theorem shareScaleReadOff_charge (c : ℝ) {s : ℝ} (hs : 3 / 5 < s) (hc : 0 < c)
    (p : skeleton.Production 0) :
    skeleton.shareScaleReadOff (charge c) s law 0 p =
      3 * (s - 3 / 5 + (if p.val = 0 then 1 else if p.val = 1 then (3 + 7 * c) / 10 else 0)) /
        (3 * (s - 3 / 5) + 1 + (3 + 7 * c) / 10) := by
  obtain ⟨h1, h2, h0⟩ := discountedExpectedCharge_charge c hs
  have he : 0 < s - 3 / 5 := sub_pos.2 hs
  have hpos : 0 < 3 * (s - 3 / 5) + 1 + (3 + 7 * c) / 10 := by positivity
  have hA : -3 + s * 5 ≠ 0 := (by linarith : (0 : ℝ) < -3 + s * 5).ne'
  have hB : -25 + s * 150 + c * 35 ≠ 0 := (by linarith : (0 : ℝ) < -25 + s * 150 + c * 35).ne'
  have h0' : s * skeleton.discountedExpectedCharge (charge c) law s 0 =
      (3 * (s - 3 / 5) + 1 + (3 + 7 * c) / 10) / (3 * (s - 3 / 5)) := by
    rw [h0, h1, h2]; field_simp; ring_nf; field_simp [hA]; ring
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, Fin.sum_univ_three, n_zero, h0', h1,
    h2]
  fin_cases p <;> norm_num [law, charge, Fin.ext_iff] <;> field_simp <;> ring_nf <;>
    field_simp [hA, hB] <;> ring

/-- **The dial limit at `T`** of the witness skeleton, under the law of the witness, at the charge
`c` on `B → b` (and `1` elsewhere), production by production: `1/(1+D)` on `⟨A⟩`, `D/(1+D)` on `⟨B⟩`
and `0` on `t`, with `D = (3 + 7c)/10` the charge per node at `B`. -/
def dialLimit (c : ℝ) (p : skeleton.Production 0) : ℝ :=
  (if p.val = 0 then 1 else if p.val = 1 then (3 + 7 * c) / 10 else 0) / (1 + (3 + 7 * c) / 10)

/-- **The dial limit at the start depends on the charge.** On the skeleton
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` read as a countable skeleton, at the law
`1/3` on each production of `T` and `(3/10, 7/10)` at `A` and at `B`, and at the positive charge
`c` on `B → b` and `1` elsewhere, the dial limit at `T` is `dialLimit c`. -/
theorem isDialLimitAt_start {c : ℝ} (hc : 0 < c) :
    (skeleton.toCountableSkeleton).IsDialLimitAt
      (skeleton.toCountableCharge (charge c)) (skeleton.toProperLaw law isProperLaw)
      0 (fun p => ENNReal.ofReal (dialLimit c p)) := by
  have hD : 0 < 1 + (3 + 7 * c) / 10 := by positivity
  have hrate := globalRate_toProperLaw_of_isPreconditioned isProperLaw isPositiveLaw
    isPreconditioned
  have h := isDialLimitAt_toCountableSkeleton_of_tendsto
    (fun R p => (isPositiveCharge hc R p).le) isProperLaw hrate (L := fun p => 3 * dialLimit c p)
    fun p => ?_
  · convert h using 2 with p
    rw [n_zero, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat,
      mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  · rw [realRadius_law]
    set a : ℝ := if p.val = 0 then 1 else if p.val = 1 then (3 + 7 * c) / 10 else 0
    have hcont : ContinuousAt (fun s : ℝ => 3 * (s - 3 / 5 + a) /
        (3 * (s - 3 / 5) + 1 + (3 + 7 * c) / 10)) (3 / 5) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num; exact hD.ne')
    have hlim := hcont.tendsto
    rw [show 3 * (3 / 5 - 3 / 5 + a) / (3 * (3 / 5 - 3 / 5) + 1 + (3 + 7 * c) / 10) =
      3 * dialLimit c p by simp only [dialLimit, a]; ring] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (shareScaleReadOff_charge c hs hc p).symm

/-- **Off the cyclic components the dial limit can read the charge.** On the skeleton
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` at the law `1/3` on each production of `T`
and `(3/10, 7/10)` at `A` and at `B` (proper, strictly positive): at the unit charge the dial limit
at `T` is `(1/2, 1/2, 0)`; at the charge `5` on `B → b` and `1` elsewhere it is `(5/24, 19/24, 0)`;
the two differ. `T` is referred to by no rule, and `A`, `B` have the same block radius `3/5`; the
dial limit at a rule of a cyclic component of largest block radius within its reach does not depend
on the positive charge (`Skeleton.isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach`). -/
theorem dialLimit_start_depends_on_charge :
    (skeleton.toCountableSkeleton).IsDialLimitAt
        (skeleton.toCountableCharge (charge 1))
        (skeleton.toProperLaw law isProperLaw) 0
        (fun p => ENNReal.ofReal (dialLimit 1 p)) ∧
      (skeleton.toCountableSkeleton).IsDialLimitAt
        (skeleton.toCountableCharge (charge 5))
        (skeleton.toProperLaw law isProperLaw) 0
        (fun p => ENNReal.ofReal (dialLimit 5 p)) ∧
      (dialLimit 1 ⟨0, by decide⟩ = 1 / 2 ∧ dialLimit 1 ⟨1, by decide⟩ = 1 / 2 ∧
        dialLimit 1 ⟨2, by decide⟩ = 0) ∧
      (dialLimit 5 ⟨0, by decide⟩ = 5 / 24 ∧ dialLimit 5 ⟨1, by decide⟩ = 19 / 24 ∧
        dialLimit 5 ⟨2, by decide⟩ = 0) ∧
      (fun p => ENNReal.ofReal (dialLimit 1 p)) ≠ fun p => ENNReal.ofReal (dialLimit 5 p) := by
  have h10 : dialLimit 1 ⟨0, by decide⟩ = 1 / 2 := by norm_num [dialLimit]
  have h50 : dialLimit 5 ⟨0, by decide⟩ = 5 / 24 := by norm_num [dialLimit]
  refine ⟨isDialLimitAt_start one_pos, isDialLimitAt_start (by norm_num),
    ⟨h10, by norm_num [dialLimit], by norm_num [dialLimit]⟩,
    ⟨h50, by norm_num [dialLimit], by norm_num [dialLimit]⟩, fun h => ?_⟩
  have h0 := congrFun h ⟨0, by decide⟩
  rw [h10, h50] at h0
  exact absurd ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h0) (by norm_num)

end DialLimitChargeWitness

end PricedGrammars
