/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion

/-!
# A witness: the finishing laws of the doubling rule as the image of a half-closed interval

On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`; the terminating
production is `false`, the doubling one `true`) at the unit charge, the share vector
`(2s, 2(1 − s))` (the one-rule share profile `(s, 1 − s)`), `0 < s < 1`, prices the terminating
production at the closed form `φ(s) = (1 + √(1 + 8s))/4`. The map `s ↦ (φ(s), 1 − φ(s))` is
continuous, injective on `[0, 1)`, and sends `[0, 1)` onto the strictly positive proper laws that
finish; the closed end `s = 0` goes to the law `(1/2, 1/2)`, the only one of spectral radius one,
and every `0 < s < 1` to a law of spectral radius below one.

## Main results

* `DoublingFinishingWitness.chart_eq` — at `0 < s < 1` the pricing output at the shares
  `(2s, 2(1 − s))` and the unit charge is `(φ(s), 1 − φ(s))`.
* `DoublingFinishingWitness.closedForm_strictMonoOn`,
  `DoublingFinishingWitness.closedForm_image` — `φ` is strictly increasing on `[0, ∞)` and maps
  `[0, 1)` onto `[1/2, 1)`; its inverse there is `t ↦ 2t² − t`.
* `DoublingFinishingWitness.finishing_iff` — a proper strictly positive law on the doubling rule
  finishes exactly when its terminating probability is at least `1/2`.
* `DoublingFinishingWitness.finishingLaws_image` — the law map `s ↦ (φ(s), 1 − φ(s))` is
  continuous, injective on `[0, 1)`, has image the strictly positive proper finishing laws, sends
  `0` to the law of spectral radius one and `(0, 1)` to laws of spectral radius below one, which
  are the pricing outputs at the shares `(2s, 2(1 − s))`.

## Modeling decisions

* The share vector of the profile `(s, 1 − s)` is `(2s, 2(1 − s))`, normalised to the production
  count two. The pricing output is `Skeleton.chart` at `Skeleton.unitCharge`.
* The law `(1/2, 1/2)` at `s = 0` is the continuous extension of the closed form, not a pricing
  output: the share `0` on the terminating production is not a share vector.
* "Finishes" is `∀ R, treeSkeleton.extinctionVector Q R = 1`.

## Scope

* One skeleton, one charge. This is a witness that a continuous injective coordinate can reach
  the law of spectral radius one as the image of the closed end of a half-closed interval; it is
  not a statement about every grammar.

## Tags

witness
-/

@[expose] public section

noncomputable section

open Set

namespace PricedGrammars

namespace DoublingFinishingWitness

open Skeleton BranchingDivergence

/-- **The pricing output of the doubling rule at the share profile `(s, 1 − s)`**: at the unit
charge and the shares `(2s, 2(1 − s))`, `0 < s < 1`, the terminating production is priced at
`(1 + √(1 + 8s))/4` and the doubling one at the complement. -/
theorem chart_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (p : Bool) :
    treeSkeleton.chart treeSkeleton.unitCharge (fun _ p => cond p (2 * (1 - s)) (2 * s)) () p =
      cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4) ((1 + Real.sqrt (1 + 8 * s)) / 4) := by
  obtain ⟨hs0, hs1⟩ := hs
  set m : treeSkeleton.ProdFun := fun _ p => cond p (2 * (1 - s)) (2 * s) with hm
  have hmpos : treeSkeleton.IsUnnormalizedShares m := by
    intro R p
    cases p <;> simp [hm] <;> linarith
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G := treeSkeleton) (γ := treeSkeleton.unitCharge) (fun _ _ => one_pos) hmpos
    treeSkeleton_productive
  set Γ := treeSkeleton.chargedLfp treeSkeleton.unitCharge m () with hΓdef
  have hΓ : 0 ≤ Γ := hfix.1 ()
  have h := hfix.2 ()
  change ((treeSkeleton.n () : ℝ) /
    ∑ p : Bool, m () p *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => Γ) (R := ()) p)⁻¹) = Γ at h
  rw [treeSkeleton_n, Fintype.sum_bool] at h
  simp only [prodCharge_eq, hm, if_true, Bool.false_eq_true, if_false, cond_true, cond_false,
    inv_one, mul_one, Nat.cast_ofNat] at h
  have hpos : (0 : ℝ) < 1 + 2 * Γ := by linarith
  have hD : (0 : ℝ) < 2 * (1 - s) * (1 + 2 * Γ)⁻¹ + 2 * s := by
    have : 0 < 2 * (1 - s) * (1 + 2 * Γ)⁻¹ := by
      have := inv_pos.mpr hpos
      nlinarith
    linarith
  rw [div_eq_iff hD.ne'] at h
  field_simp at h
  -- the quadratic `2 x² − x − s = 0` for `x = sΓ`
  have hq : 2 * (s * Γ) ^ 2 - s * Γ - s = 0 := by nlinarith [h]
  have hsq : Real.sqrt (1 + 8 * s) ^ 2 = 1 + 8 * s := Real.sq_sqrt (by linarith)
  have hgt : 1 < Real.sqrt (1 + 8 * s) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hx : s * Γ = (1 + Real.sqrt (1 + 8 * s)) / 4 := by
    have hfac : (s * Γ - (1 + Real.sqrt (1 + 8 * s)) / 4) *
        (s * Γ - (1 - Real.sqrt (1 + 8 * s)) / 4) = 0 := by nlinarith [hq, hsq]
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · nlinarith [mul_nonneg hs0.le hΓ]
  change m () p * treeSkeleton.chargedLfp treeSkeleton.unitCharge m () /
      ((treeSkeleton.n () : ℝ) * treeSkeleton.prodCharge treeSkeleton.unitCharge
        (fun _ => treeSkeleton.chargedLfp treeSkeleton.unitCharge m ()) (R := ()) p) = _
  rw [prodCharge_eq, ← hΓdef, treeSkeleton_n]
  cases p
  · simp only [hm, cond_false, Bool.false_eq_true, if_false, Nat.cast_ofNat]
    rw [← hx]
    ring
  · simp only [hm, cond_true, if_true, Nat.cast_ofNat]
    rw [div_eq_iff (by positivity), ← hx]
    nlinarith [hq]

/-- **The closed form `(1 + √(1 + 8s))/4` is strictly increasing** on `[0, ∞)`. -/
theorem closedForm_strictMonoOn :
    StrictMonoOn (fun s : ℝ => (1 + Real.sqrt (1 + 8 * s)) / 4) (Ici 0) := by
  intro a ha b _ hab
  have : Real.sqrt (1 + 8 * a) < Real.sqrt (1 + 8 * b) :=
    Real.sqrt_lt_sqrt (by have : (0 : ℝ) ≤ a := ha; linarith) (by linarith)
  simp only
  linarith

/-- **The closed form `(1 + √(1 + 8s))/4` maps `[0, 1)` onto `[1/2, 1)`**, with inverse
`t ↦ 2t² − t`. -/
theorem closedForm_image :
    (fun s : ℝ => (1 + Real.sqrt (1 + 8 * s)) / 4) '' Ico 0 1 = Ico (1 / 2) 1 ∧
      ∀ s ∈ Ici (0 : ℝ), 2 * ((1 + Real.sqrt (1 + 8 * s)) / 4) ^ 2 -
        (1 + Real.sqrt (1 + 8 * s)) / 4 = s := by
  have hinv : ∀ s ∈ Ici (0 : ℝ), 2 * ((1 + Real.sqrt (1 + 8 * s)) / 4) ^ 2 -
      (1 + Real.sqrt (1 + 8 * s)) / 4 = s := by
    intro s hs
    have : (0 : ℝ) ≤ s := hs
    have hsq : Real.sqrt (1 + 8 * s) ^ 2 = 1 + 8 * s := Real.sq_sqrt (by linarith)
    nlinarith [hsq]
  refine ⟨Set.ext fun t => ⟨?_, fun ht => ?_⟩, hinv⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have h1 : 1 ≤ Real.sqrt (1 + 8 * s) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 8 * s by linarith)
      rwa [Real.sqrt_one] at this
    have h3 : Real.sqrt (1 + 8 * s) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨ht0, ht1⟩ := ht
    refine ⟨2 * t ^ 2 - t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hsq : 1 + 8 * (2 * t ^ 2 - t) = (4 * t - 1) ^ 2 := by ring
    simp only
    rw [hsq, Real.sqrt_sq (by linarith)]
    ring

/-- The mean matrix of a row function on the doubling rule is twice its doubling entry. -/
theorem meanMatrix_apply' (Q : treeSkeleton.ProdFun) :
    treeSkeleton.meanMatrix Q () () = 2 * Q () true := by
  change ∑ p : Bool, Q () p * (treeSkeleton.mult () p () : ℝ) = _
  rw [Fintype.sum_bool, treeSkeleton_mult, treeSkeleton_mult]
  simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_ofNat, CharP.cast_eq_zero,
    mul_zero, add_zero]
  ring

/-- **The finishing criterion on the doubling rule**: a proper strictly positive law finishes
exactly when its terminating probability is at least `1/2`. -/
theorem finishing_iff {Q : treeSkeleton.ProdFun} (hQp : treeSkeleton.IsProperLaw Q)
    (hQ : treeSkeleton.IsPositiveLaw Q) :
    (∀ R, treeSkeleton.extinctionVector Q R = 1) ↔ 1 / 2 ≤ Q () false := by
  rw [forall_extinctionVector_eq_one_iff treeSkeleton_productive hQp hQ,
    Matrix.realRadius_unit (by rw [meanMatrix_apply']; linarith [hQ () true]), meanMatrix_apply']
  have hsum : Q () true + Q () false = 1 := by
    have h := hQp.2 ()
    exact (Fintype.sum_bool fun p => Q () p).symm.trans h
  constructor <;> intro h <;> linarith

/-- **The finishing laws of the doubling rule are the image of `[0, 1)`.** The law map
`s ↦ (φ(s), 1 − φ(s))`, `φ(s) = (1 + √(1 + 8s))/4`, is continuous, injective on `[0, 1)`, maps
`[0, 1)` onto the proper strictly positive laws that finish, sends the closed end `0` to a law of
spectral radius one and every `0 < s < 1` to a law of spectral radius below one, which is the
pricing output at the unit charge and the shares `(2s, 2(1 − s))`. -/
theorem finishingLaws_image :
    Continuous (fun s : ℝ => (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
      ((1 + Real.sqrt (1 + 8 * s)) / 4) : treeSkeleton.ProdFun)) ∧
    InjOn (fun s : ℝ => (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
      ((1 + Real.sqrt (1 + 8 * s)) / 4) : treeSkeleton.ProdFun)) (Ico 0 1) ∧
    (fun s : ℝ => (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
      ((1 + Real.sqrt (1 + 8 * s)) / 4) : treeSkeleton.ProdFun)) '' Ico 0 1 =
      {Q | treeSkeleton.IsProperLaw Q ∧ treeSkeleton.IsPositiveLaw Q ∧
        ∀ R, treeSkeleton.extinctionVector Q R = 1} ∧
    (treeSkeleton.meanMatrix (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * 0)) / 4)
      ((1 + Real.sqrt (1 + 8 * 0)) / 4))).realRadius = 1 ∧
    ∀ s ∈ Ioo (0 : ℝ) 1,
      treeSkeleton.chart treeSkeleton.unitCharge (fun _ p => cond p (2 * (1 - s)) (2 * s)) =
        (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
          ((1 + Real.sqrt (1 + 8 * s)) / 4)) ∧
      (treeSkeleton.meanMatrix (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
        ((1 + Real.sqrt (1 + 8 * s)) / 4))).realRadius < 1 := by
  have hφ : ∀ s ∈ Ico (0 : ℝ) 1, (1 + Real.sqrt (1 + 8 * s)) / 4 ∈ Ico (1 / 2 : ℝ) 1 :=
    fun s hs => closedForm_image.1 ▸ mem_image_of_mem _ hs
  have hρ : ∀ s ∈ Ico (0 : ℝ) 1,
      (treeSkeleton.meanMatrix (fun _ p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
        ((1 + Real.sqrt (1 + 8 * s)) / 4))).realRadius =
        2 * (1 - (1 + Real.sqrt (1 + 8 * s)) / 4) := by
    intro s hs
    have h := hφ s hs
    have hnn : (0 : ℝ) ≤ treeSkeleton.meanMatrix (fun _ p => cond p
        (1 - (1 + Real.sqrt (1 + 8 * s)) / 4) ((1 + Real.sqrt (1 + 8 * s)) / 4)) () () := by
      rw [meanMatrix_apply']
      change (0 : ℝ) ≤ 2 * (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
      linarith [h.2]
    rw [Matrix.realRadius_unit hnn, meanMatrix_apply']
    rfl
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  refine ⟨?_, ?_, ?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · refine continuous_pi fun _ => continuous_pi fun p => ?_
    cases p <;> simp only [cond_true, cond_false] <;> fun_prop
  · intro a ha b hb hab
    have h := congrFun (congrFun hab ()) false
    simp only [cond_false] at h
    exact closedForm_strictMonoOn.injOn (Ico_subset_Ici_self ha) (Ico_subset_Ici_self hb) h
  · ext Q
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h1, h2⟩ := hφ s hs
      have hpos : treeSkeleton.IsPositiveLaw (fun _ p => cond p
          (1 - (1 + Real.sqrt (1 + 8 * s)) / 4) ((1 + Real.sqrt (1 + 8 * s)) / 4)) := by
        intro R p
        cases p <;> simp only [cond_true, cond_false] <;> linarith
      have hp : treeSkeleton.IsProperLaw (fun _ p => cond p
          (1 - (1 + Real.sqrt (1 + 8 * s)) / 4) ((1 + Real.sqrt (1 + 8 * s)) / 4)) := by
        refine ⟨fun R p => (hpos R p).le, fun R => ?_⟩
        refine (Fintype.sum_bool fun p => cond p (1 - (1 + Real.sqrt (1 + 8 * s)) / 4)
          ((1 + Real.sqrt (1 + 8 * s)) / 4)).trans ?_
        simp only [cond_true, cond_false]
        ring
      exact ⟨hp, hpos, (finishing_iff hp hpos).mpr h1⟩
    · rintro ⟨hQp, hQ, hfin⟩
      have ht := (finishing_iff hQp hQ).mp hfin
      have hsum : Q () true + Q () false = 1 :=
        (Fintype.sum_bool fun p => Q () p).symm.trans (hQp.2 ())
      have hmem : Q () false ∈ Ico (1 / 2 : ℝ) 1 := ⟨ht, by linarith [hQ () true]⟩
      rw [← closedForm_image.1] at hmem
      obtain ⟨s, hs, hst⟩ := hmem
      refine ⟨s, hs, funext fun R => funext fun p => ?_⟩
      cases R
      simp only at hst
      cases p
      · exact hst
      · change 1 - (1 + Real.sqrt (1 + 8 * s)) / 4 = Q () true
        linarith
  · rw [hρ 0 h0]
    norm_num
  · funext R p
    cases R
    exact chart_eq hs p
  · rw [hρ s ⟨hs.1.le, hs.2⟩]
    have : 1 < Real.sqrt (1 + 8 * s) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith [hs.1]
    linarith

end DoublingFinishingWitness

end PricedGrammars
