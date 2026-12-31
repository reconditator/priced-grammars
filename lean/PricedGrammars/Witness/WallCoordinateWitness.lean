/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Pricing.FinishingFrontier
import PricedGrammars.Pricing.FinishingWallCoordinate
import PricedGrammars.Witness.DoublingFinishingChartWitness
import PricedGrammars.Witness.SpectralRadiusOneWallWitness

/-!
# Witnesses: the hypotheses of the wall statement for coordinates

On the one-rule skeleton `R → a | ⟨R⟩⟨R⟩` (`BranchingDivergence.treeSkeleton`; the terminating
production is `false`, the doubling one `true`), `Σ_R (n_R − 1) = 1` and the law `(1/2, 1/2)` has
spectral radius one and finishes. Four maps into its strictly positive proper laws show that the
four hypotheses of `Skeleton.realRadius_lt_one_of_continuousOn_injOn_finishing` on the coordinate
(values that finish, the dimension of the domain, injectivity, continuity) cannot be dropped: each
map fails one of them, meets the other three and reaches the law `(1/2, 1/2)` at an interior point
of its domain.

## Main results

* `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_mapsTo_finishing` — the
  map `t ↦ (t, 1 − t)` on `(0, 1) ⊆ ℝ` is continuous and injective, takes the interior point
  `1/2` to `(1/2, 1/2)`, and not all of its values finish.
* `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_finrank_ne` — the map from the
  zero space `Fin 0 → ℝ` (a point, its own interior) to `(1/2, 1/2)` is continuous and injective
  with values that finish; its domain has dimension `0 ≠ 1`.
* `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_injOn` — the constant map
  from `ℝ` to `(1/2, 1/2)` is continuous with values that finish, on a domain of dimension one;
  it is not injective.
* `DoublingFinishingWitness.exists_coordinate_realRadius_eq_one_of_not_continuousOn` — the map
  from `ℝ` that takes `0` to `(1/2, 1/2)` and every `t ≠ 0` to the law giving `⟨R⟩⟨R⟩` the
  probability `1/(2(1 + e^t))` is injective with values that finish, on a domain of dimension one;
  it is not continuous.

## Modeling decisions

* A coordinate is a map into the subtype of strictly positive proper laws, as in
  `Skeleton.realRadius_lt_one_of_continuousOn_injOn_finishing`; the laws are read, not installed.
* The map `t ↦ (t, 1 − t)` is given on `(0, 1)` and extended by the constant `(1/2, 1/2)`
  outside, where no hypothesis looks at it.

## Scope

* One skeleton. These are witnesses that the hypotheses are needed, not statements about every
  grammar.

## Tags

witness
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace PricedGrammars

namespace DoublingFinishingWitness

open Skeleton BranchingDivergence

/-- **The values must finish.** On `R → a | ⟨R⟩⟨R⟩` the map `t ↦ (t, 1 − t)` on `(0, 1) ⊆ ℝ`, a
space of the right dimension, is continuous and injective and takes the interior point `1/2` to
the law `(1/2, 1/2)` of spectral radius one; not all of its values finish. -/
theorem exists_coordinate_realRadius_eq_one_of_not_mapsTo_finishing :
    finrank ℝ ℝ = ∑ R, (treeSkeleton.n R - 1) ∧
    ∃ f : ℝ → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
        treeSkeleton.IsPositiveLaw Q},
      (∀ t ∈ Ioo (0 : ℝ) 1, (f t).1 = fun _ p ↦ cond p (1 - t) t) ∧
      ContinuousOn f (Ioo 0 1) ∧ InjOn f (Ioo 0 1) ∧ (1 / 2 : ℝ) ∈ interior (Ioo (0 : ℝ) 1) ∧
      (f (1 / 2)).1 = (fun _ _ ↦ 1 / 2) ∧ (treeSkeleton.meanMatrix (f (1 / 2)).1).realRadius = 1 ∧
      ¬ MapsTo f (Ioo 0 1) {Q | ∀ R, treeSkeleton.extinctionVector Q.1 R = 1} := by
  have hdim : finrank ℝ ℝ = ∑ R, (treeSkeleton.n R - 1) := by simp
  set law : ℝ → treeSkeleton.ProdFun := fun t _ p ↦ cond p (1 - t) t with hlawdef
  have hlaw : ∀ t ∈ Ioo (0 : ℝ) 1,
      treeSkeleton.IsProperLaw (law t) ∧ treeSkeleton.IsPositiveLaw (law t) := by
    rintro t ⟨h0, h1⟩
    have hpos : treeSkeleton.IsPositiveLaw (law t) := fun _ p ↦ by
      cases p
      · exact h0
      · change 0 < 1 - t
        linarith
    refine ⟨⟨fun R p ↦ (hpos R p).le, fun _ ↦ ?_⟩, hpos⟩
    change ∑ p : Bool, cond p (1 - t) t = 1
    rw [Fintype.sum_bool]
    simp
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set f : ℝ → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
      treeSkeleton.IsPositiveLaw Q} := fun t ↦
    if h : t ∈ Ioo (0 : ℝ) 1 then ⟨law t, hlaw t h⟩ else ⟨law (1 / 2), hlaw _ hhalf⟩ with hfdef
  have hfval : ∀ t ∈ Ioo (0 : ℝ) 1, (f t).1 = law t := fun t ht ↦ by
    simp only [hfdef, dif_pos ht]
  have hlawc : Continuous law :=
    continuous_pi fun _ ↦ continuous_pi fun p ↦ by
      cases p
      · exact continuous_id
      · exact continuous_const.sub continuous_id
  have hfc : ContinuousOn f (Ioo 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.mpr
      (hlawc.continuousOn.congr fun t ht ↦ hfval t ht)
  have hfinj : InjOn f (Ioo 0 1) := fun t ht t' ht' h ↦ by
    have := congrFun (congrFun (congrArg Subtype.val h) ()) false
    rwa [hfval t ht, hfval t' ht'] at this
  have hval : (f (1 / 2)).1 = fun _ _ ↦ 1 / 2 := by
    rw [hfval _ hhalf]
    funext _ p
    cases p <;> norm_num [hlawdef]
  have hrad : (treeSkeleton.meanMatrix (f (1 / 2)).1).realRadius = 1 := by
    rw [hval]
    exact closedForm_zero_halfLaw.2
  have hint : (1 / 2 : ℝ) ∈ interior (Ioo (0 : ℝ) 1) := by
    rw [isOpen_Ioo.interior_eq]
    exact hhalf
  refine ⟨hdim, f, fun t ht ↦ hfval t ht, hfc, hfinj, hint, hval, hrad, fun hmaps ↦ ?_⟩
  have := realRadius_lt_one_of_continuousOn_injOn_finishing
    treeSkeleton_productive hdim hfc hfinj hmaps _ hint
  rw [hrad] at this
  exact lt_irrefl _ this

/-- **The domain must have the right dimension.** On `R → a | ⟨R⟩⟨R⟩` the map from the zero space
`Fin 0 → ℝ` to the law `(1/2, 1/2)` is continuous and injective with values that finish, and its
only point, interior to the domain, goes to a law of spectral radius one.

Kept, though the proof does not read it: that the point is interior. The clause that the witness
shows sharp speaks of interior points; in the whole space every point is one. -/
theorem exists_coordinate_realRadius_eq_one_of_finrank_ne :
    finrank ℝ (Fin 0 → ℝ) ≠ ∑ R, (treeSkeleton.n R - 1) ∧
    ∃ f : (Fin 0 → ℝ) → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
        treeSkeleton.IsPositiveLaw Q},
      ContinuousOn f univ ∧ InjOn f univ ∧
      MapsTo f univ {Q | ∀ R, treeSkeleton.extinctionVector Q.1 R = 1} ∧
      ∀ x ∈ interior (univ : Set (Fin 0 → ℝ)),
        (f x).1 = (fun _ _ ↦ 1 / 2) ∧ (treeSkeleton.meanMatrix (f x).1).realRadius = 1 := by
  have hpos : treeSkeleton.IsPositiveLaw fun _ _ ↦ 1 / 2 := fun _ _ ↦ by norm_num
  have hprop : treeSkeleton.IsProperLaw fun _ _ ↦ 1 / 2 := by
    refine ⟨fun R p ↦ (hpos R p).le, fun _ ↦ ?_⟩
    change ∑ _p : Bool, (1 / 2 : ℝ) = 1
    rw [Fintype.sum_bool]
    norm_num
  refine ⟨by simp, fun _ ↦ ⟨fun _ _ ↦ 1 / 2, hprop, hpos⟩, continuousOn_const,
    fun x _ y _ _ ↦ Subsingleton.elim x y, ?_, fun _ _ ↦ ⟨rfl, closedForm_zero_halfLaw.2⟩⟩
  rw [finishing_positiveLaws_eq treeSkeleton_productive]
  intro _ _
  exact closedForm_zero_halfLaw.2.le

/-- **The coordinate must be injective.** On `R → a | ⟨R⟩⟨R⟩` the constant map from `ℝ`, a space of
the right dimension, to the law `(1/2, 1/2)` is continuous with values that finish and takes every
point to a law of spectral radius one; it is not injective.

Kept, though the proof does not read it: that the point is interior. The clause that the witness
shows sharp speaks of interior points; in the whole space every point is one. -/
theorem exists_coordinate_realRadius_eq_one_of_not_injOn :
    finrank ℝ ℝ = ∑ R, (treeSkeleton.n R - 1) ∧
    ∃ f : ℝ → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
        treeSkeleton.IsPositiveLaw Q},
      ContinuousOn f univ ∧
      MapsTo f univ {Q | ∀ R, treeSkeleton.extinctionVector Q.1 R = 1} ∧
      (∀ x ∈ interior (univ : Set ℝ),
        (f x).1 = (fun _ _ ↦ 1 / 2) ∧ (treeSkeleton.meanMatrix (f x).1).realRadius = 1) ∧
      ¬ InjOn f univ := by
  have hpos : treeSkeleton.IsPositiveLaw fun _ _ ↦ 1 / 2 := fun _ _ ↦ by norm_num
  have hprop : treeSkeleton.IsProperLaw fun _ _ ↦ 1 / 2 := by
    refine ⟨fun R p ↦ (hpos R p).le, fun _ ↦ ?_⟩
    change ∑ _p : Bool, (1 / 2 : ℝ) = 1
    rw [Fintype.sum_bool]
    norm_num
  refine ⟨by simp, fun _ ↦ ⟨fun _ _ ↦ 1 / 2, hprop, hpos⟩, continuousOn_const, ?_,
    fun _ _ ↦ ⟨rfl, closedForm_zero_halfLaw.2⟩, fun h ↦ ?_⟩
  · rw [finishing_positiveLaws_eq treeSkeleton_productive]
    intro _ _
    exact closedForm_zero_halfLaw.2.le
  · exact zero_ne_one (h (mem_univ (0 : ℝ)) (mem_univ 1) rfl)

/-- **The coordinate must be continuous.** On `R → a | ⟨R⟩⟨R⟩` the map from `ℝ`, a space of the
right dimension, that takes `0` to the law `(1/2, 1/2)` of spectral radius one and every `t ≠ 0` to
the law giving `⟨R⟩⟨R⟩` the probability `1/(2(1 + e^t))` is injective with values that finish, and
`0` is interior to its domain; it is not continuous. -/
theorem exists_coordinate_realRadius_eq_one_of_not_continuousOn :
    finrank ℝ ℝ = ∑ R, (treeSkeleton.n R - 1) ∧
    ∃ f : ℝ → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
        treeSkeleton.IsPositiveLaw Q},
      (∀ t ≠ (0 : ℝ), (f t).1 = fun _ p ↦
        cond p (1 / (2 * (1 + Real.exp t))) (1 - 1 / (2 * (1 + Real.exp t)))) ∧
      InjOn f univ ∧ MapsTo f univ {Q | ∀ R, treeSkeleton.extinctionVector Q.1 R = 1} ∧
      (0 : ℝ) ∈ interior (univ : Set ℝ) ∧
      (f 0).1 = (fun _ _ ↦ 1 / 2) ∧ (treeSkeleton.meanMatrix (f 0).1).realRadius = 1 ∧
      ¬ ContinuousOn f univ := by
  have hdim : finrank ℝ ℝ = ∑ R, (treeSkeleton.n R - 1) := by simp
  -- the probability of the doubling production
  set g : ℝ → ℝ := fun t ↦ if t = 0 then 1 / 2 else 1 / (2 * (1 + Real.exp t)) with hgdef
  have hg0 : g 0 = 1 / 2 := if_pos rfl
  have hg : ∀ t, t ≠ 0 → g t = 1 / (2 * (1 + Real.exp t)) := fun t ht ↦ if_neg ht
  have hglt : ∀ t, t ≠ 0 → g t < 1 / 2 := fun t ht ↦ by
    rw [hg t ht]
    exact one_div_lt_one_div_of_lt two_pos (by linarith [Real.exp_pos t])
  have hgpos : ∀ t, 0 < g t := fun t ↦ by
    by_cases ht : t = 0
    · rw [ht, hg0]
      norm_num
    · rw [hg t ht]
      have := Real.exp_pos t
      positivity
  have hgle : ∀ t, g t ≤ 1 / 2 := fun t ↦ by
    by_cases ht : t = 0
    · rw [ht, hg0]
    · exact (hglt t ht).le
  have hginj : Function.Injective g := fun t t' h ↦ by
    by_cases ht : t = 0 <;> by_cases ht' : t' = 0
    · rw [ht, ht']
    · exact absurd (hglt t' ht') (by rw [← h, ht, hg0]; exact lt_irrefl _)
    · exact absurd (hglt t ht) (by rw [h, ht', hg0]; exact lt_irrefl _)
    · rw [hg t ht, hg t' ht', one_div, one_div, inv_inj] at h
      exact Real.exp_injective (by linarith)
  set law : ℝ → treeSkeleton.ProdFun := fun t _ p ↦ cond p (g t) (1 - g t) with hlawdef
  have hpos : ∀ t, treeSkeleton.IsPositiveLaw (law t) := fun t _ p ↦ by
    cases p
    · change 0 < 1 - g t
      linarith [hgle t]
    · exact hgpos t
  have hprop : ∀ t, treeSkeleton.IsProperLaw (law t) := fun t ↦ by
    refine ⟨fun R p ↦ (hpos t R p).le, fun _ ↦ ?_⟩
    change ∑ p : Bool, cond p (g t) (1 - g t) = 1
    rw [Fintype.sum_bool]
    simp
  set f : ℝ → {Q : treeSkeleton.ProdFun // treeSkeleton.IsProperLaw Q ∧
      treeSkeleton.IsPositiveLaw Q} := fun t ↦ ⟨law t, hprop t, hpos t⟩ with hfdef
  have hinj : InjOn f univ := fun t _ t' _ h ↦
    hginj (congrFun (congrFun (congrArg Subtype.val h) ()) true)
  have hmaps : MapsTo f univ {Q | ∀ R, treeSkeleton.extinctionVector Q.1 R = 1} := fun t _ ↦
    (finishing_iff (hprop t) (hpos t)).mpr <| by
      change 1 / 2 ≤ 1 - g t
      linarith [hgle t]
  have hval : law 0 = fun _ _ ↦ 1 / 2 := by
    funext _ p
    cases p <;> norm_num [hlawdef, hg0]
  have hrad : (treeSkeleton.meanMatrix (law 0)).realRadius = 1 := by
    rw [hval]
    exact closedForm_zero_halfLaw.2
  have hint : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  refine ⟨hdim, f, fun t ht ↦ ?_, hinj, hmaps, hint, hval, hrad, fun hfc ↦ ?_⟩
  · rw [← hg t ht]
    rfl
  · have := realRadius_lt_one_of_continuousOn_injOn_finishing
      treeSkeleton_productive hdim hfc hinj hmaps _ hint
    exact this.ne hrad

end DoublingFinishingWitness

end PricedGrammars
