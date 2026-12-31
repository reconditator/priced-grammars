/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Skeleton.OneReferenceClass
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargeCeilingBound
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.MaskChargeRadius
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Solver.ChargedBracketEnclosure

/-!
# The charge ceiling when each production references at most one rule

Fix a productive skeleton in which every production references at most one distinct rule, any number
of times, and a share vector `m`. The charge ceiling `κ(G, m)`, the supremum over the positive
charges of the spectral radius of the pricing output's mean matrix, is the spectral radius of the
reference matrix `E^m_D`, and it equals the selection bound. When some rule lies on a cycle of
references no positive charge attains it; it is approached when the terminal productions are charged
far above the others. When there is no cycle, the radius is zero at every positive charge.

## Main results

* `Skeleton.ceilingConst_eq_realRadius_referenceMatrix` — `κ(G, m) = ρ(E^m_D)`.
* `Skeleton.ceilingConst_eq_selectionBound` — it is the selection bound too: the reference matrix is
  the one selection matrix (`Skeleton.selectionBound_eq_realRadius_referenceMatrix`).
* `Skeleton.realRadius_ceilingMeanMatrix_lt_ceilingConst` — with a cyclic component, the radius is
  strictly below the ceiling at every positive charge.
* `Skeleton.mul_realRadius_referenceMatrix_le_realRadius` — with the referencing productions charged
  at most `a` and the terminal ones at least `t`, where `0 < a < t`, the radius is at least
  `(1 − a/t)·ρ(E^m_D)`.
* `Skeleton.realRadius_ceilingMeanMatrix_eq_zero`, `Skeleton.ceilingConst_eq_zero` — with no cyclic
  component the radius is zero at every positive charge, and so is the ceiling.
* `Skeleton.le_chargedLfp_of_forall_terminal_le` — on a productive skeleton every solved charge is
  at least the least charge of a terminal production.

## Modeling decisions

* The ceiling is `Skeleton.ceilingConst`, a real supremum whose value is `0` when the radii are
  unbounded. They are bounded here, by `ρ(E^m_D)`, so the convention is not met.
* "Some rule lies on a cycle of references" is said by a cyclic component:
  `(Condensation.cycComponents G).Nonempty`.
* A production that references a rule twice is allowed: the reference matrix counts productions,
  not references.
* The empty rule type is admitted.

## Scope

The skeletons with `Skeleton.OneReference`, and the productive skeletons with no cyclic component.
No statement is made about the ceiling of a skeleton that has a cyclic component and a production
with references to two rules.

## Tags

charge ceiling, selection bound, reference matrix, spectral radius, share vector, cyclic component
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

open MaskChargeRadius

variable {V : Type*} [Fintype V] {G : Skeleton V} {m : G.ProdFun}

/-! ### A lower bound on the solved charges -/

/-- **Every solved charge is at least the least charge of a terminal production.** On a productive
skeleton, at a share vector and a positive charge at least `t` at every production without a
reference, the solved charge of every rule is at least `t`. -/
theorem le_chargedLfp_of_forall_terminal_le (hG : G.Productive) (hm : G.IsShareVector m) {t : ℝ}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hterm : ∀ (R : V) (p : G.Production R), (∀ S, G.mult R p S = 0) → t ≤ γ R p) (T : V) :
    t ≤ G.chargedLfp γ m T := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hx : ∀ T, 0 < G.chargedLfp γ m T :=
    chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfp
  have : Nonempty V := ⟨T⟩
  obtain ⟨R, hR⟩ := Finite.exists_min (G.chargedLfp γ m)
  refine le_trans ?_ (hR T)
  by_contra hlt
  rw [not_le] at hlt
  set x := G.chargedLfp γ m with hxdef
  have hcp : ∀ p : G.Production R, x R < G.prodCharge γ x p := by
    intro p
    by_cases h : ∀ S, G.mult R p S = 0
    · have h1 := hterm R p h
      have h2 : 0 ≤ ∑ U, (G.mult R p U : ℝ) * x U :=
        Finset.sum_nonneg fun U _ => mul_nonneg (Nat.cast_nonneg _) (hx U).le
      simp only [prodCharge]
      linarith
    · push Not at h
      obtain ⟨S, hS⟩ := h
      have h1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hS)
      have h2 : (G.mult R p S : ℝ) * x S ≤ ∑ U, (G.mult R p U : ℝ) * x U :=
        Finset.single_le_sum (f := fun U => (G.mult R p U : ℝ) * x U)
          (fun U _ => mul_nonneg (Nat.cast_nonneg _) (hx U).le) (Finset.mem_univ S)
      have h3 := hγ R p
      have h4 := hR S
      have h5 := hx S
      simp only [prodCharge]
      nlinarith
  have hsum : ∑ p, m R p * (G.prodCharge γ x p)⁻¹ < (G.n R : ℝ) * (x R)⁻¹ := by
    rw [← hm.2 R, Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ =>
      mul_lt_mul_of_pos_left (inv_strictAnti₀ (hx R) (hcp p)) (hm.1 R p)
  have hpos : 0 < ∑ p, m R p * (G.prodCharge γ x p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm.1 R p) (inv_pos.2 ((hx R).trans (hcp p))))
      Finset.univ_nonempty
  have hfix := hfp.2 R
  simp only [chargedPhiAtShares] at hfix
  rw [div_eq_iff hpos.ne'] at hfix
  rw [hfix] at hsum
  have := mul_inv_cancel₀ (hx R).ne'
  nlinarith

/-! ### The radius against the reference matrix -/

/-- The entries of the reference matrix are nonnegative at positive shares. -/
theorem referenceMatrix_nonneg (hm : G.IsUnnormalizedShares m) (R S : V) :
    0 ≤ G.referenceMatrix m R S := by
  rw [referenceMatrix_apply]
  exact Finset.sum_nonneg fun p _ => div_nonneg (hm R p).le (Nat.cast_nonneg _)

/-- A skeleton with one rule references at most one rule in each production. -/
theorem oneReference_of_subsingleton [Subsingleton V] : G.OneReference :=
  fun _ _ _ _ _ _ => Subsingleton.elim _ _

variable [DecidableEq V]

/-- At every positive charge the radius of the pricing output's mean matrix is at most a fixed
fraction, below one, of the radius of the reference matrix. The fraction depends on the charge. Here
`G` is productive, each production references at most one distinct rule and `m` is a share vector.
-/
theorem exists_realRadius_ceilingMeanMatrix_le_mul (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      (G.ceilingMeanMatrix γ m).realRadius ≤ c * (G.referenceMatrix m).realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, le_rfl, one_pos, by rw [Matrix.realRadius_eq_zero_of_isEmpty, zero_mul]⟩
  set x := G.chargedLfp γ m with hxdef
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hx : ∀ T, 0 < x T := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfp
  let f : ((R : V) × G.Production R) × V → ℝ := fun e =>
    (G.mult e.1.1 e.1.2 e.2 : ℝ) * x e.2 / (γ e.1.1 e.1.2 + (G.mult e.1.1 e.1.2 e.2 : ℝ) * x e.2)
  have hf0 : ∀ e, 0 ≤ f e := fun e => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx _).le)
    (add_nonneg (hγ _ _).le (mul_nonneg (Nat.cast_nonneg _) (hx _).le))
  have hf1 : ∀ e, f e < 1 := fun e => by
    have h2 : 0 ≤ (G.mult e.1.1 e.1.2 e.2 : ℝ) * x e.2 :=
      mul_nonneg (Nat.cast_nonneg _) (hx _).le
    have h1 := hγ e.1.1 e.1.2
    exact (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨c, hc0, hc1, hcf⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ e, f e ≤ c := by
    rcases isEmpty_or_nonempty (((R : V) × G.Production R) × V) with h | h
    · exact ⟨0, le_rfl, one_pos, fun e => h.elim e⟩
    · obtain ⟨e, he⟩ := Finite.exists_max f
      exact ⟨f e, hf0 e, hf1 e, he⟩
  refine ⟨c, hc0, hc1, ?_⟩
  change (G.meanMat γ m x).realRadius ≤ _
  have hc : ∀ R S,
      G.meanMat γ m x R S ≤ c * ((G.referenceMatrix m).diagConj fun T => (x T)⁻¹) R S := by
    intro R S
    rw [meanMat_eq_sum_refSet hone γ x R S, referenceMatrix_diagConj_eq_sum_refSet x R S,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmult : G.mult R p S ≠ 0 := (Finset.mem_filter.1 hp).2
    have hk : (0 : ℝ) < (G.mult R p S : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hmult)
    have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
    have hd : 0 < γ R p + (G.mult R p S : ℝ) * x S := add_pos (hγ R p) (mul_pos hk (hx S))
    have h2 : m R p * x R * (G.mult R p S : ℝ) / ((G.n R : ℝ) * (γ R p + (G.mult R p S : ℝ) * x S))
        = f (⟨R, p⟩, S) * (m R p * x R / ((G.n R : ℝ) * x S)) := by
      have := (hx S).ne'
      simp only [f]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hcf (⟨R, p⟩, S))
      (div_nonneg (mul_nonneg (hm.1 R p).le (hx R).le) (mul_nonneg hn.le (hx S).le))
  have h := Matrix.realRadius_le_mul_of_entrywise_le
    (meanMat_nonneg_of_le hγ hm.1 fun T => (hx T).le)
    (Matrix.diagConj_nonneg (referenceMatrix_nonneg hm.1) fun T => inv_pos.2 (hx T)) hc
  rwa [Matrix.realRadius_diagConj _ fun T => inv_pos.2 (hx T)] at h

/-- **The radius near the ceiling.** When every production with a reference is charged at most `a`
and every production without one at least `t`, the radius of the pricing output's mean matrix is at
least `(1 − a/t)` times the radius of the reference matrix. Here `G` is productive, each production
references at most one distinct rule, `m` is a share vector, the charge is positive and `0 < a < t`.
-/
theorem mul_realRadius_referenceMatrix_le_realRadius (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {a t : ℝ} (ha : 0 < a)
    (hat : a < t) (href : ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 → γ R p ≤ a)
    (hterm : ∀ (R : V) (p : G.Production R), (∀ S, G.mult R p S = 0) → t ≤ γ R p) :
    (1 - a / t) * (G.referenceMatrix m).realRadius ≤ (G.ceilingMeanMatrix γ m).realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, Matrix.realRadius_eq_zero_of_isEmpty, mul_zero]
  have ht0 : 0 < t := ha.trans hat
  have hx : ∀ T, 0 < G.chargedLfp γ m T := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)
  have hcmp := smul_diagConj_le_meanMat hone hm.1 (div_pos ha ht0) γ (fun R p => (hγ R p).le) hx
    (fun R p T hT => (href R p T hT).trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
      exact mul_le_mul_of_nonneg_left (le_chargedLfp_of_forall_terminal_le hG hm hγ hterm T) ha.le))
  have hε : 0 < 1 - a / t := sub_pos.2 ((div_lt_one ht0).2 hat)
  have hnn := Matrix.diagConj_nonneg (referenceMatrix_nonneg hm.1) fun T => inv_pos.2 (hx T)
  have h := Matrix.realRadius_mono
    (A := (1 - a / t) • ((G.referenceMatrix m).diagConj fun T => (G.chargedLfp γ m T)⁻¹))
    (fun R S => mul_nonneg hε.le (hnn R S)) hcmp
  rwa [Matrix.realRadius_smul_of_nonneg hnn hε,
    Matrix.realRadius_diagConj _ fun T => inv_pos.2 (hx T)] at h

/-! ### The ceiling -/

/-- **The ceiling is the radius of the reference matrix** on a productive skeleton whose productions
each reference at most one distinct rule, at every share vector. -/
theorem ceilingConst_eq_realRadius_referenceMatrix (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) : G.ceilingConst m = (G.referenceMatrix m).realRadius := by
  classical
  have : Nonempty {γ : G.ProdFun // G.IsPositiveCharge γ} := ⟨⟨G.unitCharge, fun _ _ => one_pos⟩⟩
  refine le_antisymm (ciSup_le fun γ => ?_) ?_
  · obtain ⟨c, hc0, hc1, h⟩ := exists_realRadius_ceilingMeanMatrix_le_mul hG hone hm γ.2
    exact h.trans (mul_le_of_le_one_left (Matrix.realRadius_nonneg _) hc1.le)
  have hlow : ∀ t : ℝ, 1 < t →
      (1 - 1 / t) * (G.referenceMatrix m).realRadius ≤ G.ceilingConst m := by
    intro t ht
    let γ : G.ProdFun := fun R p => if ∀ S, G.mult R p S = 0 then t else 1
    have hγ : G.IsPositiveCharge γ := fun R p => by
      simp only [γ]
      split_ifs <;> linarith
    refine (mul_realRadius_referenceMatrix_le_realRadius hG hone hm hγ one_pos ht
      (fun R p S hS => ?_) fun R p h => ?_).trans
        ((ChargeCeilingBound.chargeCeiling G hG m hm).1 γ hγ)
    · simp only [γ]
      rw [if_neg fun h => hS (h S)]
    · simp only [γ]
      rw [if_pos h]
  have hlim : Tendsto (fun t : ℝ => (1 - 1 / t) * (G.referenceMatrix m).realRadius) atTop
      (𝓝 ((1 - 0) * (G.referenceMatrix m).realRadius)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).mul_const _
  rw [sub_zero, one_mul] at hlim
  exact le_of_tendsto hlim ((eventually_gt_atTop 1).mono hlow)

/-- **The selection bound is the radius of the reference matrix** when each production references at
most one distinct rule: a selection has one rule to choose at each production, and all selections
have the reference matrix. No condition on the shares is asked. -/
theorem selectionBound_eq_realRadius_referenceMatrix (hone : G.OneReference) :
    G.selectionBound m = (G.referenceMatrix m).realRadius := by
  classical
  have h : ∀ σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ},
      (G.selMatrixAt σ.1 m).realRadius = (G.referenceMatrix m).realRadius := by
    rintro ⟨σ, hσ⟩
    congr 1
    ext R S
    rw [selMatrixAt_apply, referenceMatrix_apply]
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    simp only [ReferenceSelection.mem_selSet, refSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hone R p _ _ (hσ R p ⟨S, h⟩) h, h⟩⟩
  have : Nonempty {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} := by
    refine ⟨⟨fun R p => if h : ∃ S, G.mult R p S ≠ 0 then h.choose else R, fun R p h => ?_⟩⟩
    simp only [h, dif_pos]
    exact h.choose_spec
  rw [selectionBound_eq]
  simp only [h, ciSup_const]

/-- **The ceiling is the selection bound** on a productive skeleton whose productions each reference
at most one distinct rule, at every share vector. -/
theorem ceilingConst_eq_selectionBound (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) : G.ceilingConst m = G.selectionBound m :=
  (ceilingConst_eq_realRadius_referenceMatrix hG hone hm).trans
    (selectionBound_eq_realRadius_referenceMatrix hone).symm

/-- **With a cycle of references no positive charge attains the ceiling**: the radius of the pricing
output's mean matrix is positive and strictly below it at every positive charge. Here `G` is
productive, each production references at most one distinct rule and `m` is a share vector. -/
theorem realRadius_ceilingMeanMatrix_lt_ceilingConst (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) (hcyc : (Condensation.cycComponents G).Nonempty) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    0 < (G.ceilingMeanMatrix γ m).realRadius ∧
      (G.ceilingMeanMatrix γ m).realRadius < G.ceilingConst m := by
  obtain ⟨C, hC⟩ := hcyc
  have hx : ∀ T, 0 < G.chargedLfp γ m T := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)
  have hpos : G.IsPositiveLaw (G.pricingOutput γ m (G.chargedLfp γ m)) := fun R p => by
    rw [pricingOutput_apply]
    exact div_pos (mul_pos (hm.1 R p) (hx R))
      (mul_pos (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩))
        (ChargedSolveDynamics.prodCharge_pos hγ (fun S => (hx S).le) p))
  have h0 : 0 < (G.ceilingMeanMatrix γ m).realRadius :=
    (componentRadius_meanMatrix_pos hpos hC).trans_le
      (Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg fun R p => (hpos R p).le) C)
  refine ⟨h0, ?_⟩
  obtain ⟨c, hc0, hc1, h⟩ := exists_realRadius_ceilingMeanMatrix_le_mul hG hone hm hγ
  rw [ceilingConst_eq_realRadius_referenceMatrix hG hone hm]
  have hE : 0 < (G.referenceMatrix m).realRadius :=
    pos_of_mul_pos_right (h0.trans_le h) hc0
  exact h.trans_lt (mul_lt_of_lt_one_left hE hc1)

/-- **With no cycle of references the radius of the pricing output's mean matrix is zero** at every
positive charge and share vector of a productive skeleton. -/
theorem realRadius_ceilingMeanMatrix_eq_zero (hG : G.Productive)
    (hm : G.IsShareVector m) (hcyc : Condensation.cycComponents G = ∅) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) : (G.ceilingMeanMatrix γ m).realRadius = 0 := by
  have hx : ∀ T, 0 < G.chargedLfp γ m T := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)
  refine realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty (fun R p => ?_) hcyc
  exact div_nonneg (mul_nonneg (hm.1 R p).le (hx R).le) (mul_nonneg (Nat.cast_nonneg _)
    (ChargedSolveDynamics.prodCharge_pos hγ (fun S => (hx S).le) p).le)

/-- **With no cycle of references the ceiling is zero.** Here `G` is productive and `m` is a share
vector. -/
theorem ceilingConst_eq_zero (hG : G.Productive) (hm : G.IsShareVector m)
    (hcyc : Condensation.cycComponents G = ∅) : G.ceilingConst m = 0 := by
  rw [ceilingConst_eq, iSup_congr fun γ : {γ : G.ProdFun // G.IsPositiveCharge γ} =>
    realRadius_ceilingMeanMatrix_eq_zero hG hm hcyc γ.2]
  exact Real.iSup_const_zero

end Skeleton

end PricedGrammars
