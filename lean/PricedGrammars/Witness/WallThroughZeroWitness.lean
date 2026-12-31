/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.WallAnyApproach

/-!
# Witness: a rule that meets the wall only through a production of probability zero

On `R → ⟨A⟩ | r`, `A → ⟨A⟩ | a` at the unit charge, let the limit law give the production `⟨A⟩` of
`R` probability zero. Two facts proved at strictly positive limits then fail.

* The limits of the law and of the share scale no longer decide whether the expected charge at `R`
  leaves every bound: along one approach it does, along another it is `2` throughout, while the one
  at `A` leaves every bound along both.
* The reduced denominator of the dial at `R` need not vanish at the growth rate of the rules
  reached from `R`.

## Main definitions

* `WallThroughZeroWitness.skeleton`, `WallThroughZeroWitness.rows`, `WallThroughZeroWitness.unit` —
  the skeleton, the rows with probability `ε` on `⟨A⟩` at `R` and `δ` on the leaf at `A`, and the
  unit charge.

## Main results

* `WallThroughZeroWitness.discountedExpectedCharge_rows` — the discounted expected charges.
* `WallThroughZeroWitness.both_outcomes` — the two approaches.
* `WallThroughZeroWitness.dialDenominator_not_isRoot` — at probability zero on `⟨A⟩` and one half on
  each production of `A` the radius is `1/2` and the dial at `R` is `1/𝔰`, of reduced denominator
  `X`.

## Modeling decisions

* The rules are `false = R` and `true = A`; at each rule the production `true` references `A` once
  and the production `false` is a leaf.

## Scope

* One witness grammar at the unit charge; the first witness is at share scale one.

## Tags

witness, wall, share scale, discounted expected charge, law dial, reduced denominator
-/

@[expose] public section

open Filter Topology Matrix Polynomial

namespace PricedGrammars

namespace WallThroughZeroWitness

open Skeleton

/-- The witness grammar `R → ⟨A⟩ | r`, `A → ⟨A⟩ | a`: the rules are `false = R` and `true = A`, and
at each rule the production `true` references `A` once and the production `false` is a leaf. -/
def skeleton : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if p && S then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The probability of the production `p` at the rule `T`: at `R` it is `ε` on `⟨A⟩`, at `A` it is
`δ` on the leaf. -/
def entry (ε δ : ℝ) (T p : Bool) : ℝ :=
  if T then (if p then 1 - δ else δ) else if p then ε else 1 - ε

/-- The rows of the witness grammar with probability `ε` on `⟨A⟩` at `R` and `δ` on the leaf at `A`.
-/
def rows (ε δ : ℝ) : skeleton.ProdFun := entry ε δ

/-- The unit charge on the witness grammar. -/
def unit : skeleton.ProdFun := fun _ _ => 1

/-- The rows `rows ε δ` are a proper law on the witness grammar when `ε` and `δ` lie in `[0, 1]`. -/
theorem rows_isProperLaw {ε δ : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    skeleton.IsProperLaw (rows ε δ) := by
  obtain ⟨h1, h2⟩ := hε
  obtain ⟨h3, h4⟩ := hδ
  constructor
  · change ∀ T p : Bool, 0 ≤ entry ε δ T p
    intro T p
    cases T <;> cases p <;> simp [entry, h1, h2, h3, h4]
  · intro T
    refine (Fintype.sum_bool fun p : Bool => entry ε δ T p).trans ?_
    cases T <;> simp [entry]

/-- The mean matrix of the rows `rows ε δ` on the witness grammar has `ε` from `R` to `A`, `1 - δ`
from `A` to `A`, and zero elsewhere. -/
theorem meanMatrix_rows (ε δ : ℝ) (T S : Bool) :
    skeleton.meanMatrix (rows ε δ) T S = if S then (if T then 1 - δ else ε) else 0 := by
  rw [meanMatrix_apply]
  refine (Fintype.sum_bool fun p : Bool =>
    entry ε δ T p * ((if p && S then 1 else 0 : ℕ) : ℝ)).trans ?_
  cases T <;> cases S <;> simp [entry]

/-- At the unit charge the charge per node of the rows `rows ε δ` on the witness grammar is one. -/
theorem chargePerNode_rows (ε δ : ℝ) (T : Bool) : skeleton.chargePerNode unit (rows ε δ) T = 1 := by
  rw [chargePerNode_apply]
  refine (Fintype.sum_bool fun p : Bool => entry ε δ T p * 1).trans ?_
  cases T <;> simp [entry]

/-- **The discounted expected charge of the witness grammar** at the unit charge and the rows
`rows ε δ`: at `ε`, `δ` in `[0, 1]` and a share scale `𝔰 > 0` with `1 - δ < 𝔰`, the radius of the
mean matrix is below `𝔰`, the value at `A` is `1/(𝔰 - (1 - δ))` and the value at `R` is
`(1 + ε/(𝔰 - (1 - δ)))/𝔰`. -/
theorem discountedExpectedCharge_rows {ε δ s : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hs0 : 0 < s) (hs : 1 - δ < s) :
    (skeleton.meanMatrix (rows ε δ)).realRadius < s ∧
      skeleton.discountedExpectedCharge unit (rows ε δ) s true = 1 / (s - (1 - δ)) ∧
      skeleton.discountedExpectedCharge unit (rows ε δ) s false =
        (1 + ε / (s - (1 - δ))) / s := by
  have hP := rows_isProperLaw hε hδ
  have hu : skeleton.IsPositiveCharge unit := fun _ _ => one_pos
  have hgap : 0 < s - (1 - δ) := sub_pos.2 hs
  set y : Bool → ℝ := fun T => if T then 1 / (s - (1 - δ)) else (1 + ε / (s - (1 - δ))) / s
    with hy
  have hy0 : ∀ T, 0 ≤ y T := fun T => by
    have := hε.1
    cases T
    · simp only [hy, Bool.false_eq_true, if_false]; positivity
    · simp only [hy, if_true]; positivity
  have hsol : s • y = skeleton.chargePerNode unit (rows ε δ) +
      skeleton.meanMatrix (rows ε δ) *ᵥ y := by
    funext T
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, chargePerNode_rows]
    have hsum : (skeleton.meanMatrix (rows ε δ) *ᵥ y) T =
        (if T then 1 - δ else ε) * (1 / (s - (1 - δ))) := by
      refine (Fintype.sum_bool fun S => skeleton.meanMatrix (rows ε δ) T S * y S).trans ?_
      rw [meanMatrix_rows, meanMatrix_rows]
      simp [hy]
    rw [hsum]
    cases T
    · simp only [hy, Bool.false_eq_true, if_false]
      field_simp
    · simp only [hy, if_true]
      field_simp
      ring
  have hρ := (exists_nonneg_smul_eq_add_mulVec_iff hu hP hs0).1 ⟨y, hy0, hsol⟩
  have heq := eq_discountedExpectedCharge_of_smul_eq unit hP.1 hρ hsol
  exact ⟨hρ, by rw [← heq]; simp [hy], by rw [← heq]; simp [hy]⟩

/-- **Where the wall is met only through a production of probability zero, both outcomes occur.** On
the witness grammar `R → ⟨A⟩ | r`, `A → ⟨A⟩ | a` at the unit charge and share scale one, let `Q`
give probability one to `r` at `R` and to `⟨A⟩` at `A`, so the radius at `A` is one and `R` reaches
`A` only through a production with `Q = 0`. There are two sequences of strictly positive proper laws
tending to `Q`, with mean matrices of radius below one, along both of which the expected charge at
`A` tends to infinity: along the first the expected charge at `R` tends to infinity, along the
second it is `2` throughout. -/
theorem both_outcomes :
    ∃ Q Q' : ℕ → skeleton.ProdFun,
      (∀ t, skeleton.IsProperLaw (Q t) ∧ skeleton.IsPositiveLaw (Q t) ∧
        (skeleton.meanMatrix (Q t)).realRadius < 1) ∧
      (∀ t, skeleton.IsProperLaw (Q' t) ∧ skeleton.IsPositiveLaw (Q' t) ∧
        (skeleton.meanMatrix (Q' t)).realRadius < 1) ∧
      Tendsto Q atTop (𝓝 (rows 0 0)) ∧ Tendsto Q' atTop (𝓝 (rows 0 0)) ∧
      Tendsto (fun t => skeleton.discountedExpectedCharge unit (Q t) 1 true) atTop atTop ∧
      Tendsto (fun t => skeleton.discountedExpectedCharge unit (Q' t) 1 true) atTop atTop ∧
      Tendsto (fun t => skeleton.discountedExpectedCharge unit (Q t) 1 false) atTop atTop ∧
      ∀ t, skeleton.discountedExpectedCharge unit (Q' t) 1 false = 2 := by
  set a : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 2) with ha
  have ha0 : ∀ t, 0 < a t := fun t => by simp only [ha]; positivity
  have ha1 : ∀ t, a t < 1 := fun t => by
    simp only [ha]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hat : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, ha, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hinv : ∀ t, 1 / a t = (t : ℝ) + 2 := fun t => by simp only [ha, one_div, inv_inv]
  have hcast : Tendsto (fun t : ℕ => (t : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsq0 : ∀ t, 0 < a t ^ 2 := fun t => pow_pos (ha0 t) 2
  have hsq1 : ∀ t, a t ^ 2 < 1 := fun t => pow_lt_one₀ (ha0 t).le (ha1 t) two_ne_zero
  have hpos : ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → skeleton.IsPositiveLaw (rows ε δ) := by
    intro ε δ h1 h2 h3 h4
    change ∀ T p : Bool, 0 < entry ε δ T p
    intro T p
    cases T <;> cases p <;> simp [entry, h1, h2, h3, h4]
  have hlim : ∀ {ε δ : ℕ → ℝ}, Tendsto ε atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun t => rows (ε t) (δ t)) atTop (𝓝 (rows 0 0)) := by
    intro ε δ h1 h2
    refine tendsto_pi_nhds.2 fun T => tendsto_pi_nhds.2 ?_
    change ∀ p : Bool, Tendsto (fun t => entry (ε t) (δ t) T p) atTop (𝓝 (entry 0 0 T p))
    intro p
    cases T <;> cases p
    · exact tendsto_const_nhds.sub h1
    · exact h1
    · exact h2
    · exact tendsto_const_nhds.sub h2
  have hA := fun t => discountedExpectedCharge_rows (ε := a t) (δ := a t ^ 2) (s := 1)
    ⟨(ha0 t).le, (ha1 t).le⟩ ⟨(hsq0 t).le, (hsq1 t).le⟩ one_pos (by linarith [hsq0 t])
  have hB := fun t => discountedExpectedCharge_rows (ε := a t) (δ := a t) (s := 1)
    ⟨(ha0 t).le, (ha1 t).le⟩ ⟨(ha0 t).le, (ha1 t).le⟩ one_pos (by linarith [ha0 t])
  refine ⟨fun t => rows (a t) (a t ^ 2), fun t => rows (a t) (a t),
    fun t => ⟨rows_isProperLaw ⟨(ha0 t).le, (ha1 t).le⟩ ⟨(hsq0 t).le, (hsq1 t).le⟩,
      hpos _ _ (ha0 t) (ha1 t) (hsq0 t) (hsq1 t), (hA t).1⟩,
    fun t => ⟨rows_isProperLaw ⟨(ha0 t).le, (ha1 t).le⟩ ⟨(ha0 t).le, (ha1 t).le⟩,
      hpos _ _ (ha0 t) (ha1 t) (ha0 t) (ha1 t), (hB t).1⟩,
    hlim hat (by simpa using hat.pow 2), hlim hat hat, ?_, ?_, ?_, fun t => ?_⟩
  · refine (hcast.atTop_mul_atTop₀ hcast).congr fun t => ?_
    rw [(hA t).2.1, sub_sub_cancel, ← hinv t]
    ring
  · refine hcast.congr fun t => ?_
    rw [(hB t).2.1, sub_sub_cancel, hinv]
  · refine (tendsto_atTop_add_const_left _ 1 hcast).congr fun t => ?_
    have h := (ha0 t).ne'
    rw [(hA t).2.2, sub_sub_cancel, ← hinv t]
    field_simp
  · have h := (ha0 t).ne'
    rw [(hB t).2.2, sub_sub_cancel, div_self h]
    norm_num

/-- Every rule of the witness grammar is reached from `R`. -/
theorem reach (T : Bool) : skeleton.Reach false T := by
  cases T
  · exact .refl
  · exact .step .refl (show skeleton.Production false from true) trivial one_ne_zero

/-- **With a zero on a production the reduced denominator need not vanish at the growth rate.** On
the witness grammar `R → ⟨A⟩ | r`, `A → ⟨A⟩ | a` at the unit charge, let `Q` be the proper law with
probability one on `r` and one half on each production of `A`. Read on the skeleton preconditioned
at `R`, which keeps both rules, the mean matrix has radius `1/2`, the dial at `R` is `1/𝔰` above it,
in lowest terms with denominator `X`, and `X` does not vanish at `1/2`. -/
theorem dialDenominator_not_isRoot :
    skeleton.IsProperLaw (rows 0 (1 / 2)) ∧
    ((skeleton.precondition false).meanMatrix
      (skeleton.restrictProdFun false (rows 0 (1 / 2)))).realRadius = 1 / 2 ∧
    IsCoprime (1 : ℝ[X]) X ∧
    (∀ s : ℝ, ((skeleton.precondition false).meanMatrix
        (skeleton.restrictProdFun false (rows 0 (1 / 2)))).realRadius < s →
      (skeleton.precondition false).discountedExpectedCharge (skeleton.restrictProdFun false unit)
        (skeleton.restrictProdFun false (rows 0 (1 / 2))) s (skeleton.reachStart false) =
          aeval s (1 : ℝ[X]) / aeval s (X : ℝ[X])) ∧
    ¬ (X : ℝ[X]).IsRoot ((skeleton.precondition false).meanMatrix
      (skeleton.restrictProdFun false (rows 0 (1 / 2)))).realRadius := by
  have hP := rows_isProperLaw (ε := 0) (δ := 1 / 2) ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, by norm_num⟩
  set K := skeleton.precondition false with hK
  set QK := skeleton.restrictProdFun false (rows 0 (1 / 2)) with hQK
  set uK := skeleton.restrictProdFun false unit with huK
  have hPK : K.IsProperLaw QK := hP.restrictProdFun false
  have hu : K.IsPositiveCharge uK := fun _ _ => one_pos
  have hA : true ∈ skeleton.reachSet false := skeleton.mem_reachSet.2 (reach true)
  have hM : ∀ (y : {R : Bool // R ∈ skeleton.reachSet false} → ℝ) T, (K.meanMatrix QK *ᵥ y) T =
      (if T.1 then 1 / 2 else 0) * y ⟨true, hA⟩ := by
    intro y T
    refine (Finset.sum_eq_single (⟨true, hA⟩ : {R : Bool // R ∈ skeleton.reachSet false})
      (fun S _ hS => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
    · change K.meanMatrix QK T S * y S = 0
      have hS' : S.1 = false := Bool.eq_false_iff.2 fun h => hS (Subtype.ext h)
      have h0 : K.meanMatrix QK T S = skeleton.meanMatrix (rows 0 (1 / 2)) T.1 S.1 := rfl
      rw [h0, meanMatrix_rows, hS']
      simp
    · change K.meanMatrix QK T ⟨true, hA⟩ * y ⟨true, hA⟩ = _
      have h0 : K.meanMatrix QK T ⟨true, hA⟩ = skeleton.meanMatrix (rows 0 (1 / 2)) T.1 true := rfl
      rw [h0, meanMatrix_rows]
      norm_num
  have hd : ∀ T, K.chargePerNode uK QK T = 1 := fun T => chargePerNode_rows 0 (1 / 2) T.1
  have hval : ∀ s : ℝ, 1 / 2 < s → (K.meanMatrix QK).realRadius < s ∧
      K.discountedExpectedCharge uK QK s (skeleton.reachStart false) = 1 / s := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hgap : s - 1 / 2 ≠ 0 := by linarith
    set y : {R : Bool // R ∈ skeleton.reachSet false} → ℝ :=
      fun T => if T.1 then 1 / (s - 1 / 2) else 1 / s with hy
    have hy0 : ∀ T, 0 ≤ y T := fun T => by
      simp only [hy]
      split_ifs
      · exact one_div_nonneg.2 (by linarith)
      · exact one_div_nonneg.2 hs0.le
    have hsol : s • y = K.chargePerNode uK QK + K.meanMatrix QK *ᵥ y := by
      funext T
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, hd, hM]
      simp only [hy, if_true]
      split_ifs
      · have h : (s - 1 / 2) * (1 / (s - 1 / 2)) = 1 := mul_one_div_cancel hgap
        linarith
      · rw [zero_mul, add_zero, mul_one_div_cancel hs0.ne']
    have hρ := (exists_nonneg_smul_eq_add_mulVec_iff hu hPK hs0).1 ⟨y, hy0, hsol⟩
    refine ⟨hρ, ?_⟩
    rw [← eq_discountedExpectedCharge_of_smul_eq uK hPK.1 hρ hsol]
    simp [hy, reachStart]
  have hρ : (K.meanMatrix QK).realRadius = 1 / 2 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => (hval s hs).1.le) ?_
    by_contra hlt
    rw [not_le] at hlt
    have h := congrFun (smul_discountedExpectedCharge uK hPK.1 hlt) ⟨true, hA⟩
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, hd, hM] at h
    simp only [if_true] at h
    linarith
  refine ⟨hP, hρ, isCoprime_one_left, fun s hs => ?_, ?_⟩
  · rw [(hval s (hρ ▸ hs)).2, map_one, aeval_X]
  · rw [hρ, Polynomial.IsRoot, eval_X]
    norm_num

end WallThroughZeroWitness

end PricedGrammars
