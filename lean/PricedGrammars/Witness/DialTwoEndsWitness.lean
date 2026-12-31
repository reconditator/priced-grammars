/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Pricing.LawDialDenominator
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Pricing.WallAnyApproach
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A witness: the two ends of the dial at a rule, equal at one rule and different at the next

On the skeleton `T → ⟨T⟩⟨T⟩ | ⟨R⟩`, `R → ⟨C⟩`, `C → ⟨C⟩ | c` (rules `0`, `1`, `2`), at the law
`(2/5, 3/5)` at `T` and `(1/2, 1/2)` at `C` and the unit charge, the mean matrix has spectral
radius `4/5`, and its restrictions to the reach of `R` and to the reach of `C` have spectral radius
`1/2`. The read-off of the share vector has two ends at a rule whose reach is below the law's
radius: the dial limit, at the radius of the reach, and the finite end, at the radius of the law. At
the one production of `R` they agree. At the production `c` of `C`, which references no rule of the
component of `C`, the dial limit is `0` and the finite end is positive: the read-off tends to `3/8`.

## Main definitions

* `DialTwoEndsWitness.twoEnds` — the skeleton `T → ⟨T⟩⟨T⟩ | ⟨R⟩`, `R → ⟨C⟩`, `C → ⟨C⟩ | c`.
* `DialTwoEndsWitness.twoEndsLaw` — the law `(2/5, 3/5)`, `1`, `(1/2, 1/2)` on it.

## Main results

* `DialTwoEndsWitness.productive_twoEnds`, `DialTwoEndsWitness.isProperLaw_twoEndsLaw`,
  `DialTwoEndsWitness.isPositiveLaw_twoEndsLaw` — the skeleton is productive, the law is proper and
  strictly positive.
* `DialTwoEndsWitness.realRadius_twoEndsLaw`, `DialTwoEndsWitness.realRadius_reach_twoEndsLaw` —
  the radius of the law is `4/5`, that of the reach of `R` and of the reach of `C` is `1/2`.
* `DialTwoEndsWitness.ends_agree` — at the one production of `R`, at every positive charge, the
  read-off tends to `1` as the share scale decreases to the radius of the law, and the dial limit is
  `1`.
* `DialTwoEndsWitness.ends_differ` — at the production `c` of `C`, at every positive charge, every
  dial limit is `0`, the finite end is positive, and the two differ.
* `DialTwoEndsWitness.tendsto_readOff_exit` — at the unit charge the read-off at the production `c`
  tends to `3/8` as the share scale decreases to the radius of the law.

## Modeling decisions

* The reach of a rule is `G.precondition` at it, the law and the charge read there by
  `G.restrictProdFun`, as in `Skeleton.dialLimit_exit_eq_zero_finiteEnd_pos`.
* The dial limit is read on the countable skeleton, as a production law; the finite end is a share,
  so it is compared after division by the number of productions of the rule.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

A witness: one hand-built skeleton with one law read on it. Nothing here is a result about every
grammar.

## Tags

witness, law dial, dial limit, finite end, share scale
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DialTwoEndsWitness

open Skeleton

/-- **The skeleton** `T → ⟨T⟩⟨T⟩ | ⟨R⟩`, `R → ⟨C⟩`, `C → ⟨C⟩ | c` on `Fin 3` (`T = 0`, `R = 1`,
`C = 2`): at `T` production `0` is `⟨T⟩⟨T⟩`, `1` is `⟨R⟩`; at `C` production `0` is `⟨C⟩`, `1` is
`c`. -/
def twoEnds : Skeleton (Fin 3) where
  Production R := Fin (if R = 1 then 1 else 2)
  eFin _ := inferInstance
  nonempty R := by
    split
    · exact ⟨0⟩
    · exact ⟨0⟩
  mult R p S :=
    if R = 0 then (if p.val = 0 then (if S = 0 then 2 else 0) else if S = 1 then 1 else 0)
    else if S = 2 ∧ p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law read on `twoEnds`: `(2/5, 3/5)` at `T`, `1` at `R`, `(1/2, 1/2)` at `C`. -/
def twoEndsLaw : twoEnds.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 5) else if R = 1 then 1 else 1 / 2

/-- The production `c` of `C` in the skeleton `twoEnds`, which references no rule. -/
def exitC : twoEnds.Production 2 := (⟨1, by decide⟩ : Fin _)

/-- The production `c` of `C` in the skeleton `twoEnds` references no rule. -/
theorem mult_exitC (S : Fin 3) : twoEnds.mult 2 exitC S = 0 := by simp [twoEnds, exitC]

/-- A sum over the productions of `T` in the skeleton `twoEnds`, written out. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : twoEnds.Production 0 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

/-- A sum over the one production of `R` in the skeleton `twoEnds`. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : twoEnds.Production 1 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one (f := f)

/-- A sum over the productions of `C` in the skeleton `twoEnds`, written out. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : twoEnds.Production 2 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

/-- The mean matrix of the law `twoEndsLaw` on `twoEnds`. -/
theorem meanMatrix_twoEndsLaw :
    twoEnds.meanMatrix twoEndsLaw = !![4 / 5, 3 / 5, 0; 0, 0, 1; 0, 0, 1 / 2] := by
  ext R S
  rw [meanMatrix_apply]
  rcases Fin.exists_fin_succ.1 ⟨R, rfl⟩ with rfl | ⟨R, rfl⟩
  · rw [sum_production_zero]
    fin_cases S <;> (simp [twoEnds, twoEndsLaw]; try norm_num)
  · rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
    · refine (sum_production_one _).trans ?_
      fin_cases S <;> simp [twoEnds, twoEndsLaw]
    · refine (sum_production_two _).trans ?_
      fin_cases S <;> simp [twoEnds, twoEndsLaw]

/-- The entries of the mean matrix of the law `twoEndsLaw` on `twoEnds` are nonnegative. -/
theorem meanMatrix_twoEndsLaw_nonneg (i j : Fin 3) :
    0 ≤ twoEnds.meanMatrix twoEndsLaw i j := by
  rw [meanMatrix_twoEndsLaw]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Every rule of the skeleton `twoEnds` is productive. -/
theorem productive_twoEnds : twoEnds.Productive := by
  have h2 : twoEnds.IsProductive 2 :=
    IsProductive.step (G := twoEnds) (R := 2) ⟨1, by decide⟩ fun S hS => by
      simp [twoEnds] at hS
  have h1 : twoEnds.IsProductive 1 :=
    IsProductive.step (G := twoEnds) (R := 1) ⟨0, by decide⟩ fun S hS => by
      have : S = 2 := by simpa [twoEnds] using hS
      exact this ▸ h2
  have h0 : twoEnds.IsProductive 0 :=
    IsProductive.step (G := twoEnds) (R := 0) ⟨1, by decide⟩ fun S hS => by
      have : S = 1 := by simpa [twoEnds] using hS
      exact this ▸ h1
  intro R
  fin_cases R
  · exact h0
  · exact h1
  · exact h2

/-- The law `twoEndsLaw` on `twoEnds` is strictly positive. -/
theorem isPositiveLaw_twoEndsLaw : twoEnds.IsPositiveLaw twoEndsLaw := fun R p => by
  unfold twoEndsLaw
  by_cases h0 : R = 0
  · rw [if_pos h0]
    split <;> norm_num
  · rw [if_neg h0]
    split <;> norm_num

/-- The law `twoEndsLaw` on `twoEnds` is proper. -/
theorem isProperLaw_twoEndsLaw : twoEnds.IsProperLaw twoEndsLaw := by
  refine ⟨fun R p => (isPositiveLaw_twoEndsLaw R p).le, fun R => ?_⟩
  fin_cases R
  · refine (sum_production_zero _).trans ?_
    simp [twoEndsLaw]
    norm_num
  · refine (sum_production_one _).trans ?_
    simp [twoEndsLaw]
  · refine (sum_production_two _).trans ?_
    simp [twoEndsLaw]
    norm_num

/-- **The radius of the law `twoEndsLaw` on `twoEnds` is `4/5`**, that of the component `{T}`. -/
theorem realRadius_twoEndsLaw : (twoEnds.meanMatrix twoEndsLaw).realRadius = 4 / 5 := by
  have hnn := meanMatrix_twoEndsLaw_nonneg
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) ?_
  · refine Matrix.realRadius_le_of_mulVec_le (v := ![1, c - 4 / 5, 4 / 5 * (c - 4 / 5)]) hnn
      (fun i => ?_) (by linarith) fun i => ?_
    · fin_cases i
      · norm_num
      · simpa using hc
      · have : 0 < c - 4 / 5 := by linarith
        simpa using this
    · rw [meanMatrix_twoEndsLaw]
      have h0 : 0 < c - 4 / 5 := by linarith
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith
  · have h := Matrix.componentRadius_le_realRadius hnn {0}
    rw [Matrix.componentRadius_singleton hnn, meanMatrix_twoEndsLaw] at h
    rw [meanMatrix_twoEndsLaw]
    simpa using h

/-- In `twoEnds` a rule reached from `R` or from `C` is not `T`; a rule reached from `C` is `C`. -/
theorem reach_twoEnds {R S : Fin 3} (h : twoEnds.Reach R S) :
    (R ≠ 0 → S ≠ 0) ∧ (R = 2 → S = 2) := by
  induction h with
  | refl => exact ⟨id, id⟩
  | @step T U _ q _ hm ih =>
    refine ⟨fun hR => ?_, fun hR => ?_⟩
    · have hT := ih.1 hR
      by_contra hU
      exact hm (by simp [twoEnds, hT, hU])
    · have hT := ih.2 hR
      by_contra hU
      exact hm (by simp [twoEnds, hT, hU])

/-- In `twoEnds`, `R` and `C` reach `C`. -/
theorem reach_two {R : Fin 3} (hR : R ≠ 0) : twoEnds.Reach R 2 := by
  rcases Fin.exists_fin_succ.1 ⟨R, rfl⟩ with rfl | ⟨R, rfl⟩
  · exact absurd rfl hR
  · rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
    · exact .step .refl (⟨0, by decide⟩ : twoEnds.Production 1) trivial (by simp [twoEnds])
    · exact .refl

/-- **The radius of the reach of `R` and of the reach of `C` is `1/2`.** Here the law is
`twoEndsLaw` on `twoEnds`. -/
theorem realRadius_reach_twoEndsLaw {R : Fin 3} (hR : R ≠ 0) :
    ((twoEnds.precondition R).meanMatrix (twoEnds.restrictProdFun R twoEndsLaw)).realRadius =
      1 / 2 := by
  rw [ImportedLaw.meanMatrix_precondition]
  have hnn : ∀ i j : {S : Fin 3 // S ∈ twoEnds.reachSet R},
      0 ≤ (twoEnds.meanMatrix twoEndsLaw).submatrix Subtype.val Subtype.val i j := fun i j =>
    meanMatrix_twoEndsLaw_nonneg i.1 j.1
  have h2 : (2 : Fin 3) ∈ twoEnds.reachSet R := twoEnds.mem_reachSet.2 (reach_two hR)
  have : Nonempty {S : Fin 3 // S ∈ twoEnds.reachSet R} := ⟨⟨2, h2⟩⟩
  refine le_antisymm ?_ ?_
  · refine Matrix.realRadius_le_of_mulVec_le (v := fun S => (![1, 1, 1 / 2] : Fin 3 → ℝ) S.1) hnn
      (fun i => ?_) (by norm_num) fun i => ?_
    · obtain ⟨i, _⟩ := i
      fin_cases i <;> norm_num
    · have hi : i.1 ≠ 0 := (reach_twoEnds (twoEnds.mem_reachSet.1 i.2)).1 hR
      have hle : ((twoEnds.meanMatrix twoEndsLaw).submatrix Subtype.val Subtype.val *ᵥ
          fun S : {S : Fin 3 // S ∈ twoEnds.reachSet R} =>
            (![1, 1, 1 / 2] : Fin 3 → ℝ) S.1) i ≤
          (twoEnds.meanMatrix twoEndsLaw *ᵥ ![1, 1, 1 / 2]) i.1 := by
        have hs := Finset.sum_coe_sort (twoEnds.reachSet R)
          fun S => twoEnds.meanMatrix twoEndsLaw i.1 S * (![1, 1, 1 / 2] : Fin 3 → ℝ) S
        refine le_of_eq_of_le hs (Finset.sum_le_univ_sum_of_nonneg fun S =>
          mul_nonneg (meanMatrix_twoEndsLaw_nonneg _ _) ?_)
        fin_cases S <;> norm_num
      refine hle.trans ?_
      rw [meanMatrix_twoEndsLaw]
      obtain ⟨i, _⟩ := i
      fin_cases i
      · exact absurd rfl hi
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have h := Matrix.componentRadius_le_realRadius hnn {⟨2, h2⟩}
    rw [Matrix.componentRadius_singleton hnn, Matrix.submatrix_apply, meanMatrix_twoEndsLaw] at h
    rw [meanMatrix_twoEndsLaw]
    simpa using h

/-- The radius of the reach of `R` and of the reach of `C` is below the radius of the law. Here the
law is `twoEndsLaw` on `twoEnds`. -/
theorem realRadius_reach_lt {R : Fin 3} (hR : R ≠ 0) :
    ((twoEnds.precondition R).meanMatrix (twoEnds.restrictProdFun R twoEndsLaw)).realRadius <
      (twoEnds.meanMatrix twoEndsLaw).realRadius := by
  rw [realRadius_reach_twoEndsLaw hR, realRadius_twoEndsLaw]
  norm_num

/-- In `twoEnds` the component of `C` is `{C}`, and it is cyclic. -/
theorem component_two :
    Condensation.component twoEnds 2 = {2} ∧ ({2} : Finset (Fin 3)) ∈ Condensation.cycComponents
      twoEnds := by
  have hc : Condensation.component twoEnds 2 = {2} := by
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨h, -⟩)
    · exact h
    · exact (reach_twoEnds ((twoEnds.reach_iff_eq_or_reach).2 (Or.inr h))).2 rfl
  refine ⟨hc, (Condensation.mem_cycComponents twoEnds _).2 ⟨2, fun h => h.2 ?_, hc⟩⟩
  exact ⟨⟨0, by decide⟩, by simp [twoEnds]⟩

/-- **At the one production of `R` the two ends agree**: as the share scale decreases to the radius
of the law the read-off tends to `1`, and the dial limit at `R` is `1`. Here `γ` is a positive
charge. -/
theorem ends_agree {γ : twoEnds.ProdFun} (hγ : twoEnds.IsPositiveCharge γ) :
    (∀ p : twoEnds.Production 1, Tendsto (fun s => twoEnds.shareScaleReadOff γ s twoEndsLaw 1 p)
      (𝓝[>] (twoEnds.meanMatrix twoEndsLaw).realRadius) (𝓝 1)) ∧
    twoEnds.toCountableSkeleton.IsDialLimitAt (twoEnds.toCountableCharge γ)
      (twoEnds.toProperLaw twoEndsLaw isProperLaw_twoEndsLaw) 1 (fun _ => 1) :=
  finiteEnd_eq_dialLimit_of_n_eq_one hγ isProperLaw_twoEndsLaw isPositiveLaw_twoEndsLaw 1
    (Fintype.card_fin 1) (realRadius_reach_lt (by decide))

/-- **At the production `c` of `C` the two ends differ**: every dial limit at `C` is `0` there, the
finite end (the read-off of the reach of `C` at the radius of the law) is positive, and the dial
limit is not the finite end divided by the number of productions of `C`. Here `γ` is a positive
charge. -/
theorem ends_differ {γ : twoEnds.ProdFun} (hγ : twoEnds.IsPositiveCharge γ) :
    (∀ L, twoEnds.toCountableSkeleton.IsDialLimitAt (twoEnds.toCountableCharge γ)
        (twoEnds.toProperLaw twoEndsLaw isProperLaw_twoEndsLaw) 2 L →
      L exitC = 0 ∧
      L exitC ≠
        ENNReal.ofReal ((twoEnds.precondition 2).shareScaleReadOff (twoEnds.restrictProdFun 2 γ)
          (twoEnds.meanMatrix twoEndsLaw).realRadius (twoEnds.restrictProdFun 2 twoEndsLaw)
          (twoEnds.reachStart 2) exitC) / twoEnds.n 2) ∧
    0 < (twoEnds.precondition 2).shareScaleReadOff (twoEnds.restrictProdFun 2 γ)
      (twoEnds.meanMatrix twoEndsLaw).realRadius (twoEnds.restrictProdFun 2 twoEndsLaw)
      (twoEnds.reachStart 2) exitC := by
  refine dialLimit_exit_eq_zero_finiteEnd_pos hγ isProperLaw_twoEndsLaw isPositiveLaw_twoEndsLaw
    component_two.2 (Finset.mem_singleton_self 2) ?_ (realRadius_reach_lt (by decide)) _ ?_
  · rintro C' hC' ⟨S, hS, hR⟩
    obtain rfl := (reach_twoEnds hR).2 rfl
    obtain ⟨T, -, hT⟩ := (Condensation.mem_cycComponents twoEnds C').1 hC'
    rw [← hT, ← Condensation.component_eq_of_mem twoEnds (hT.symm ▸ hS), component_two.1]
  · intro S hS
    simp [twoEnds, exitC]

/-- The discounted expected charge of the law `twoEndsLaw` on `twoEnds` at the unit charge, at every
share scale `𝔰` above the radius `4/5`: `1/(𝔰 − 1/2)` at `C`. -/
theorem discountedExpectedCharge_twoEndsLaw {s : ℝ} (hs : 4 / 5 < s) :
    twoEnds.discountedExpectedCharge twoEnds.unitCharge twoEndsLaw s 2 = 1 / (s - 1 / 2) := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 / 2 ≠ 0 := by linarith
  have hs2 : s - 4 / 5 ≠ 0 := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (s - 1 / 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (1 + c) / s := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (1 + 3 / 5 * r) / (s - 4 / 5) := ⟨_, rfl⟩
  rw [← hc]
  rw [eq_div_iff hs1] at hc
  rw [eq_div_iff hs0] at hr
  rw [eq_div_iff hs2] at ht
  have hd : twoEnds.chargePerNode twoEnds.unitCharge twoEndsLaw = 1 := by
    ext R
    exact (Finset.sum_congr rfl fun p _ => mul_one _).trans (isProperLaw_twoEndsLaw.2 R)
  have h := eq_discountedExpectedCharge_of_smul_eq (G := twoEnds) twoEnds.unitCharge
    isProperLaw_twoEndsLaw.1 (s := s) (by rw [realRadius_twoEndsLaw]; exact hs) (y := ![t, r, c])
    (by
      rw [hd, meanMatrix_twoEndsLaw]
      ext i
      fin_cases i <;> simp <;> linarith)
  exact (congrFun h 2).symm

/-- **The finite end at the production `c` of `C` is the share `3/8`** at the unit charge: the
read-off tends to `3/8` as the share scale falls to the radius `4/5` of the law `twoEndsLaw` on
`twoEnds`. -/
theorem tendsto_readOff_exit :
    Tendsto (fun s => twoEnds.shareScaleReadOff twoEnds.unitCharge s twoEndsLaw 2
        exitC)
      (𝓝[>] (twoEnds.meanMatrix twoEndsLaw).realRadius) (𝓝 (3 / 8)) := by
  rw [realRadius_twoEndsLaw]
  have hlim : Tendsto (fun s : ℝ => (s - 1 / 2) / s) (𝓝[>] (4 / 5)) (𝓝 (3 / 8)) := by
    have h : Tendsto (fun s : ℝ => (s - 1 / 2) / s) (𝓝 (4 / 5)) (𝓝 ((4 / 5 - 1 / 2) / (4 / 5))) :=
      (tendsto_id.sub_const _).div tendsto_id (by norm_num)
    rw [show ((4 / 5 - 1 / 2) / (4 / 5) : ℝ) = 3 / 8 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (4 / 5 : ℝ) < s := hs
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 / 2 ≠ 0 := by linarith
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply,
    discountedExpectedCharge_twoEndsLaw hs']
  have hn : twoEnds.n 2 = 2 := Fintype.card_fin 2
  rw [hn]
  have hm := mult_exitC
  have hq : twoEndsLaw 2 exitC = 1 / 2 := by simp [twoEndsLaw]
  have hu : twoEnds.unitCharge 2 exitC = 1 := rfl
  simp only [hm, hq, hu, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
  push_cast
  field_simp
  ring

end PricedGrammars.DialTwoEndsWitness
