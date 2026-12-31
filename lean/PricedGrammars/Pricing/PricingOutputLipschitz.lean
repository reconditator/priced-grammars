/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargeSelfCompensation

/-!
# The pricing output under a change of charge: bounds by the spread of the charge ratio

An estimate on a productive skeleton, a positive charge and a share vector.

Let `γ`, `γ'` be positive charges, `R` a rule, and `0 < a ≤ γ'(q)/γ(q) ≤ b` at every production `q`
of every rule reachable from `R`. Then the pricing output moves by the factor `b/a` at most:
`a/b ≤ P_{γ'}(p|R)/P_γ(p|R) ≤ b/a` at every production `p` of `R`, equivalently
`|ln P_{γ'}(p|R) − ln P_γ(p|R)| ≤ ln(b/a)`. A row-wise factor on the mean matrix follows, and with a
row-uniform factor `exp D` the spectral radii of the two mean matrices differ by at most the factor
`exp D`.

## Main results

* `Skeleton.chart_div_chart_mem_Icc` — the ratio of the two outputs at a production of `R` lies in
  `[a/b, b/a]` for every bracket `0 < a ≤ γ'/γ ≤ b` of the charge ratio on the reach of `R`.
* `Skeleton.abs_log_chart_sub_log_chart_le` — the same in logarithms: `≤ ln(b/a)`.
* `Skeleton.meanMatrix_chart_le_mul`, `Skeleton.realRadius_meanMatrix_chart_le_exp_mul` — the mean
  matrix entries move by the row factor, the spectral radius by the factor `exp D` when every
  row's bracket satisfies `b R ≤ exp D · a R`.
* `Skeleton.chart_ratio_mem_Icc_of_isLeast_isGreatest` — the two bounds above with `a`, `b` the
  least and greatest charge ratio over the reach of `R` (`IsLeast`, `IsGreatest`), and `0 < a`.
* `Skeleton.abs_log_realRadius_sub_le` — `|ln ρ(M') − ln ρ(M)| ≤ D` under the same condition on the
  brackets, when both radii are positive.
* `Skeleton.meanMatrix_chart_le_mul_of_reach` — the entries of the two mean matrices at a rule
  `R` are within the factor `b/a`, for scalars `a, b` bracketing the charge ratio on the reach
  of `R`.
* `Skeleton.realRadius_meanMatrix_chart_le_exp_log_div` — with `a`, `b` the least and greatest
  charge ratio over every production, the radii differ by at most the factor `exp (log (b/a))` and
  the logarithms of the radii, where both radii are positive, by at most `log (b/a)`.

## Modeling decisions

* Shares are a share vector `m` (positive, summing to the number of productions at each rule); the
  normalised shares are `m_p / n_R`. The output is `Skeleton.chart γ m`.
* The bracket `a, b` is given as data (a function of the rule) rather than as the least and
  the largest ratio over the reach: the statement for those extremes is the instance
  `a R = min`, `b R = max`, and a global bracket gives the Hilbert-metric form. The
  statement `Skeleton.realRadius_meanMatrix_chart_le_exp_log_div` takes the extremes over every
  production of the skeleton, so that the constant vectors give the bracket at every rule.
* `Skeleton.Reach R` contains `R` itself, so the bracket covers the productions of `R`.
* The radius is `Matrix.realRadius`.

## Scope

* The bracket must hold at every production reachable from `R`; a bracket on productions outside
  the reach is not needed and not used.
* Positive charges, a share vector and a productive skeleton; a skeleton with no rule is excluded
  from the radius statements (`[Nonempty V]`).

## Tags

pricing output, Hilbert metric, spectral radius
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Lipschitz

/-- Reachability composes: a rule reachable from a rule reachable from `R` is reachable from `R`. -/
lemma reach_trans {R S U : V} (h₁ : G.Reach R S) (h₂ : G.Reach S U) :
    G.Reach R U := by
  induction h₂ with
  | refl => exact h₁
  | step _ q _ hm ih => exact CountFlow.UsedReaches.step ih q trivial hm

/-- **The output moves by the charge-ratio bracket.** On a productive skeleton, at positive charges
`γ`, `γ'` and a share vector, if `a ≤ γ'(q)/γ(q) ≤ b` at every production of every rule reachable
from `R` (with `0 < a`), then `a/b ≤ P_{γ'}(p|R)/P_γ(p|R) ≤ b/a` at every production `p` of `R`. -/
theorem chart_div_chart_mem_Icc (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    {R : V} {a b : ℝ} (ha : 0 < a)
    (hab : ∀ U (q : G.Production U), G.Reach R U → a ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b)
    (p : G.Production R) :
    a / b ≤ G.chart γ' m R p / G.chart γ m R p ∧ G.chart γ' m R p / G.chart γ m R p ≤ b / a := by
  have hb : 0 < b := lt_of_lt_of_le ha ((hab R p CountFlow.UsedReaches.refl).1.trans
    (hab R p CountFlow.UsedReaches.refl).2)
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ' hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr)
  obtain ⟨hbd, -⟩ := chargeGrowth_bounds hpr hγ hγ' hm
  set Γ := G.chargedLfp γ m with hΓ
  set Γ' := G.chargedLfp γ' m with hΓ'
  have hΓpos : ∀ S, 0 < Γ S := h₁.solvedCharge_pos
  have hgrow : ∀ S, G.Reach R S → a ≤ Γ' S / Γ S ∧ Γ' S / Γ S ≤ b := fun S hS => by
    obtain ⟨⟨U, q, hU, hle⟩, ⟨U', q', hU', hge⟩⟩ := hbd S
    exact ⟨(hab U q (reach_trans hS hU)).1.trans hle,
      hge.trans (hab U' q' (reach_trans hS hU')).2⟩
  have hgp : ∀ (T : V) (q : G.Production T), G.Reach R T →
      a ≤ G.prodChargeFun γ' Γ' T q / G.prodChargeFun γ Γ T q ∧
        G.prodChargeFun γ' Γ' T q / G.prodChargeFun γ Γ T q ≤ b := by
    intro T q hT
    have hw := h₁.prodSolvedCharge_pos T q
    have hq := hab T q hT
    have hγT := hγ T q
    rw [le_div_iff₀ hw, div_le_iff₀ hw]
    simp only [prodChargeFun_apply]
    rw [le_div_iff₀ hγT, div_le_iff₀ hγT] at hq
    have hsum : ∀ c : ℝ, (∀ S, G.mult T q S ≠ 0 → c * Γ S ≤ Γ' S) →
        c * ∑ S, (G.mult T q S : ℝ) * Γ S ≤ ∑ S, (G.mult T q S : ℝ) * Γ' S := fun c hc => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases h0 : G.mult T q S = 0
      · simp [h0]
      · have := hc S h0
        nlinarith [(Nat.cast_nonneg (G.mult T q S) : (0 : ℝ) ≤ _)]
    have hsum2 : ∀ c : ℝ, (∀ S, G.mult T q S ≠ 0 → Γ' S ≤ c * Γ S) →
        ∑ S, (G.mult T q S : ℝ) * Γ' S ≤ c * ∑ S, (G.mult T q S : ℝ) * Γ S := fun c hc => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases h0 : G.mult T q S = 0
      · simp [h0]
      · have := hc S h0
        nlinarith [(Nat.cast_nonneg (G.mult T q S) : (0 : ℝ) ≤ _)]
    have hreach : ∀ S, G.mult T q S ≠ 0 → G.Reach R S := fun S hS =>
      G.reach_of_reach_of_mult_ne_zero hT q hS
    constructor
    · have := hsum a fun S hS => by
        have := (hgrow S (hreach S hS)).1
        rwa [le_div_iff₀ (hΓpos S)] at this
      nlinarith [hq.1]
    · have := hsum2 b fun S hS => by
        have := (hgrow S (hreach S hS)).2
        rwa [div_le_iff₀ (hΓpos S)] at this
      nlinarith [hq.2]
  rw [chart_div_chart hpr hγ hγ' hm R p]
  have hR := hgrow R CountFlow.UsedReaches.refl
  have hp := hgp R p CountFlow.UsedReaches.refl
  have hp0 : 0 < G.prodChargeFun γ' Γ' R p / G.prodChargeFun γ Γ R p :=
    div_pos (h₂.prodSolvedCharge_pos R p) (h₁.prodSolvedCharge_pos R p)
  constructor
  · exact div_le_div₀ (ha.le.trans hR.1) hR.1 hp0 hp.2
  · exact div_le_div₀ hb.le hR.2 ha hp.1

/-- **The logarithm of the output moves by at most `ln(b/a)`.** On a productive skeleton, at
positive charges `γ`, `γ'` and a share vector, if `0 < a ≤ γ'(q)/γ(q) ≤ b` at every production of
every rule reachable from `R`, then `|ln P_{γ'}(p|R) − ln P_γ(p|R)| ≤ ln(b/a)` at every production
`p` of `R`. -/
theorem abs_log_chart_sub_log_chart_le (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    {R : V} {a b : ℝ} (ha : 0 < a)
    (hab : ∀ U (q : G.Production U), G.Reach R U → a ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b)
    (p : G.Production R) :
    |Real.log (G.chart γ' m R p) - Real.log (G.chart γ m R p)| ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha ((hab R p CountFlow.UsedReaches.refl).1.trans
    (hab R p CountFlow.UsedReaches.refl).2)
  obtain ⟨h₁, h₂⟩ := chart_div_chart_mem_Icc hpr hγ hγ' hm ha hab p
  have hP := chart_pos_of_isShareVector hpr hγ hm R p
  have hP' := chart_pos_of_isShareVector hpr hγ' hm R p
  rw [← Real.log_div hP'.ne' hP.ne']
  have hx : 0 < G.chart γ' m R p / G.chart γ m R p := div_pos hP' hP
  have hlo := Real.log_le_log (div_pos ha hb) h₁
  have hhi := Real.log_le_log hx h₂
  rw [Real.log_div ha.ne' hb.ne'] at hlo
  rw [Real.log_div hb.ne' ha.ne'] at hhi ⊢
  rw [abs_le]
  constructor <;> linarith

/-- **The rows of the mean matrix move by the row factor.** With a bracket `a R ≤ γ'/γ ≤ b R` on the
reach of every rule `R`, the entries of `M_{P_{γ'}}` and `M_{P_γ}` are within the factor `b R / a R`
of each other, in both directions. Here `G` is productive, `γ` and `γ'` are positive charges, `m` is
a share vector and every `a R` is positive. -/
theorem meanMatrix_chart_le_mul (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    {a b : V → ℝ} (ha : ∀ R, 0 < a R)
    (hab : ∀ R U (q : G.Production U), G.Reach R U →
      a R ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b R) (R S : V) :
    G.meanMatrix (G.chart γ' m) R S ≤ b R / a R * G.meanMatrix (G.chart γ m) R S ∧
      G.meanMatrix (G.chart γ m) R S ≤ b R / a R * G.meanMatrix (G.chart γ' m) R S := by
  have hb : ∀ p : G.Production R, 0 < b R := fun p => lt_of_lt_of_le (ha R)
    ((hab R R p CountFlow.UsedReaches.refl).1.trans (hab R R p CountFlow.UsedReaches.refl).2)
  simp only [meanMatrix_apply, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun p _ => ?_ <;>
    have hbR := hb p <;>
    have hP := chart_pos_of_isShareVector hpr hγ hm R p <;>
    have hP' := chart_pos_of_isShareVector hpr hγ' hm R p <;>
    have hc := chart_div_chart_mem_Icc hpr hγ hγ' hm (ha R) (hab R) p <;>
    have hn : (0 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.cast_nonneg _
  · have := (div_le_iff₀ hP).1 hc.2
    nlinarith [mul_nonneg hn hP.le]
  · have h1 := (le_div_iff₀ hP).1 hc.1
    have h2 : G.chart γ m R p ≤ b R / a R * G.chart γ' m R p := by
      calc G.chart γ m R p = b R / a R * (a R / b R * G.chart γ m R p) := by
            field_simp [(ha R).ne', hbR.ne']
        _ ≤ b R / a R * G.chart γ' m R p :=
            mul_le_mul_of_nonneg_left h1 (div_pos hbR (ha R)).le
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]

/-- **The spectral radius of the mean matrix moves by at most the factor `exp D`.** If every row's
bracket satisfies `b R ≤ exp D · a R`, then `ρ(M_{P_{γ'}}) ≤ exp D · ρ(M_{P_γ})` and `ρ(M_{P_γ}) ≤
exp D · ρ(M_{P_{γ'}})`. A bracket common to all rules (the extreme ratios of `γ'/γ` over all
productions) is a special case. Here `G` is productive, `γ` and `γ'` are positive charges, `m` is a
share vector, and at every rule `R` the numbers `a R > 0` and `b R` bound the ratios `γ'/γ` below
and above over the productions of the rules reached from `R`. -/
theorem realRadius_meanMatrix_chart_le_exp_mul [DecidableEq V] [Nonempty V] (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) {a b : V → ℝ} (ha : ∀ R, 0 < a R)
    (hab : ∀ R U (q : G.Production U), G.Reach R U →
      a R ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b R) {D : ℝ} (hD : ∀ R, b R ≤ Real.exp D * a R) :
    (G.meanMatrix (G.chart γ' m)).realRadius ≤
        Real.exp D * (G.meanMatrix (G.chart γ m)).realRadius ∧
      (G.meanMatrix (G.chart γ m)).realRadius ≤
        Real.exp D * (G.meanMatrix (G.chart γ' m)).realRadius := by
  have hM : ∀ γ₀, G.IsPositiveCharge γ₀ → ∀ i j, 0 ≤ G.meanMatrix (G.chart γ₀ m) i j :=
    fun γ₀ h₀ => G.meanMatrix_nonneg fun R p => (chart_pos_of_isShareVector hpr h₀ hm R p).le
  have hf : ∀ R, b R / a R ≤ Real.exp D := fun R => (div_le_iff₀ (ha R)).2 (hD R)
  have h := meanMatrix_chart_le_mul hpr hγ hγ' hm ha hab
  refine ⟨Matrix.realRadius_le_mul_of_entrywise_le (hM γ' hγ') (hM γ hγ)
    fun i j => ?_, Matrix.realRadius_le_mul_of_entrywise_le (hM γ hγ)
      (hM γ' hγ') fun i j => ?_⟩
  · exact (h i j).1.trans (mul_le_mul_of_nonneg_right (hf i) (hM γ hγ i j))
  · exact (h i j).2.trans (mul_le_mul_of_nonneg_right (hf i) (hM γ' hγ' i j))

/-- **The logarithms of the spectral radii differ by at most `D`** (both radii positive). Here `G`
is productive, `γ` and `γ'` are positive charges and `m` is a share vector. On the productions
reached from each rule `R` the ratio `γ'/γ` lies between `a R > 0` and `b R`, and `b R ≤ exp D · a
R`. -/
theorem abs_log_realRadius_sub_le [DecidableEq V] [Nonempty V] (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) {a b : V → ℝ} (ha : ∀ R, 0 < a R)
    (hab : ∀ R U (q : G.Production U), G.Reach R U →
      a R ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b R) {D : ℝ} (hD : ∀ R, b R ≤ Real.exp D * a R)
    (hρ : 0 < (G.meanMatrix (G.chart γ m)).realRadius)
    (hρ' : 0 < (G.meanMatrix (G.chart γ' m)).realRadius) :
    |Real.log (G.meanMatrix (G.chart γ' m)).realRadius -
        Real.log (G.meanMatrix (G.chart γ m)).realRadius| ≤ D := by
  obtain ⟨h₁, h₂⟩ := realRadius_meanMatrix_chart_le_exp_mul hpr hγ hγ' hm ha hab hD
  have l₁ := Real.log_le_log hρ' h₁
  have l₂ := Real.log_le_log hρ h₂
  rw [Real.log_mul (Real.exp_pos D).ne' hρ.ne', Real.log_exp] at l₁
  rw [Real.log_mul (Real.exp_pos D).ne' hρ'.ne', Real.log_exp] at l₂
  rw [abs_le]
  constructor <;> linarith

/-- **The mean matrix moves by the factor `b/a` at one rule.** With scalars `0 < a`, `b` bracketing
`γ'/γ` at every production of every rule `R` reaches, the row `R` of the mean matrix of the pricing
output of `γ'` is within the factor `b/a` of that of `γ`, in both directions. Here `G` is
productive, `γ` and `γ'` positive charges and `m` a share vector. -/
theorem meanMatrix_chart_le_mul_of_reach (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    {R : V} {a b : ℝ} (ha : 0 < a)
    (hab : ∀ U (q : G.Production U), G.Reach R U → a ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b)
    (S : V) :
    G.meanMatrix (G.chart γ' m) R S ≤ b / a * G.meanMatrix (G.chart γ m) R S ∧
      G.meanMatrix (G.chart γ m) R S ≤ b / a * G.meanMatrix (G.chart γ' m) R S := by
  have hb : ∀ p : G.Production R, 0 < b := fun p => lt_of_lt_of_le ha
    ((hab R p CountFlow.UsedReaches.refl).1.trans (hab R p CountFlow.UsedReaches.refl).2)
  simp only [meanMatrix_apply, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun p _ => ?_ <;>
    have hbR := hb p <;>
    have hP := chart_pos_of_isShareVector hpr hγ hm R p <;>
    have hP' := chart_pos_of_isShareVector hpr hγ' hm R p <;>
    have hc := chart_div_chart_mem_Icc hpr hγ hγ' hm ha hab p <;>
    have hn : (0 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.cast_nonneg _
  · have := (div_le_iff₀ hP).1 hc.2
    nlinarith [mul_nonneg hn hP.le]
  · have h1 := (le_div_iff₀ hP).1 hc.1
    have h2 : G.chart γ m R p ≤ b / a * G.chart γ' m R p := by
      calc G.chart γ m R p = b / a * (a / b * G.chart γ m R p) := by
            field_simp [ha.ne', hbR.ne']
        _ ≤ b / a * G.chart γ' m R p :=
            mul_le_mul_of_nonneg_left h1 (div_pos hbR ha).le
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]

/-- **The radii differ by `exp (log (b/a))` at the extreme ratios.** Let `a` be the least and `b`
the greatest ratio `γ'(q)/γ(q)` over every production `q`. Then `a > 0`, `ρ(M') ≤ (b/a)·ρ(M)` and
`ρ(M) ≤ (b/a)·ρ(M')` (as `exp (log (b/a))` times), and where both radii are positive `|log ρ(M') −
log ρ(M)| ≤ log (b/a)`. Here `G` is productive, `γ` and `γ'` positive charges and `m` a share
vector. -/
theorem realRadius_meanMatrix_chart_le_exp_log_div [DecidableEq V] [Nonempty V]
    (hpr : G.Productive) {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m) {a b : ℝ}
    (hmin : IsLeast {x | ∃ U, ∃ q : G.Production U, x = γ' U q / γ U q} a)
    (hmax : IsGreatest {x | ∃ U, ∃ q : G.Production U, x = γ' U q / γ U q} b) :
    0 < a ∧
    ((G.meanMatrix (G.chart γ' m)).realRadius ≤
        Real.exp (Real.log (b / a)) * (G.meanMatrix (G.chart γ m)).realRadius ∧
      (G.meanMatrix (G.chart γ m)).realRadius ≤
        Real.exp (Real.log (b / a)) * (G.meanMatrix (G.chart γ' m)).realRadius) ∧
    (0 < (G.meanMatrix (G.chart γ m)).realRadius → 0 < (G.meanMatrix (G.chart γ' m)).realRadius →
      |Real.log (G.meanMatrix (G.chart γ' m)).realRadius -
        Real.log (G.meanMatrix (G.chart γ m)).realRadius| ≤ Real.log (b / a)) := by
  have ha : 0 < a := by
    obtain ⟨U, q, hq⟩ := hmin.1
    rw [hq]
    exact div_pos (hγ' U q) (hγ U q)
  have hb : 0 < b := by
    obtain ⟨U, q, hq⟩ := hmax.1
    rw [hq]
    exact div_pos (hγ' U q) (hγ U q)
  have hab : ∀ R U (q : G.Production U), G.Reach R U →
      (fun _ : V => a) R ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ (fun _ : V => b) R :=
    fun R U q _ => ⟨hmin.2 ⟨U, q, rfl⟩, hmax.2 ⟨U, q, rfl⟩⟩
  have hD : ∀ R : V, (fun _ : V => b) R ≤ Real.exp (Real.log (b / a)) * (fun _ : V => a) R :=
    fun _ => by
      rw [Real.exp_log (div_pos hb ha)]
      exact (div_mul_cancel₀ b ha.ne').ge
  exact ⟨ha, realRadius_meanMatrix_chart_le_exp_mul hpr hγ hγ' hm (fun _ => ha) hab hD,
    fun h h' => abs_log_realRadius_sub_le hpr hγ hγ' hm (fun _ => ha) hab hD h h'⟩

/-- With `a` the least and `b` the greatest ratio `γ'(q)/γ(q)` over the productions `q` of the rules
that `R` reaches, `a` is positive and at every production `p` of `R` the ratio of the two outputs
lies in `[a/b, b/a]` and `|ln P_{γ'}(p|R) − ln P_γ(p|R)| ≤ ln(b/a)`. Here `G` is productive, `γ` and
`γ'` positive charges and `m` a share vector. -/
theorem chart_ratio_mem_Icc_of_isLeast_isGreatest (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m) {R : V}
    {a b : ℝ}
    (hmin : IsLeast {x | ∃ U, ∃ q : G.Production U, G.Reach R U ∧ x = γ' U q / γ U q} a)
    (hmax : IsGreatest {x | ∃ U, ∃ q : G.Production U, G.Reach R U ∧ x = γ' U q / γ U q} b) :
    0 < a ∧ ∀ p : G.Production R,
      (a / b ≤ G.chart γ' m R p / G.chart γ m R p ∧
        G.chart γ' m R p / G.chart γ m R p ≤ b / a) ∧
      |Real.log (G.chart γ' m R p) - Real.log (G.chart γ m R p)| ≤ Real.log (b / a) := by
  obtain ⟨U, q, _, hq⟩ := hmin.1
  have ha : 0 < a := hq ▸ div_pos (hγ' U q) (hγ U q)
  have hab : ∀ U (q : G.Production U), G.Reach R U →
      a ≤ γ' U q / γ U q ∧ γ' U q / γ U q ≤ b :=
    fun U q hU => ⟨hmin.2 ⟨U, q, hU, rfl⟩, hmax.2 ⟨U, q, hU, rfl⟩⟩
  exact ⟨ha, fun p => ⟨chart_div_chart_mem_Icc hpr hγ hγ' hm ha hab p,
    abs_log_chart_sub_log_chart_le hpr hγ hγ' hm ha hab p⟩⟩

end Lipschitz

end Skeleton

end PricedGrammars
