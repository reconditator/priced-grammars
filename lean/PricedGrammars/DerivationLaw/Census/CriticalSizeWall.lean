/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw

/-!
# The size transform of a critical law, and its tilts below one

Let `Q` be proper, strictly positive rows on a skeleton on which every rule is
productive, whose mean matrix has spectral radius at most one. Every derivation then finishes, so
the size transform `Z^x_R = Σ_τ x^{|τ|}·Q(τ)` equals one at `x = 1` from every rule. At an exactly
critical law (spectral radius one) the radius of convergence of the size transform from a start that
reaches every rule is exactly one: a finite transform at some `x > 1` would give every rule a finite
expected size, and a proper law of total mass one with finite expected sizes is subcritical. Below
one the size tilt `τ ↦ x^{|τ|}·Q(τ)/Z^x_R` is a proper, strictly positive, subcritical law.

## Main results

* `Skeleton.sizeTransform_one_eq_one_of_realRadius_le_one` — at proper, strictly positive rows
  with spectral radius at most one, on a productive skeleton, `Z^1_R = 1` at every
  rule.
* `Skeleton.sizeWall_eq_one_of_realRadius_eq_one` — at proper, strictly positive rows with
  spectral radius exactly one, on a productive skeleton preconditioned at `s`, the
  radius of convergence of the size transform from `s` is one.
* `Skeleton.sizeTiltRows_safe_of_realRadius_le_one` — at proper, strictly positive rows with
  spectral radius at most one, on a productive skeleton, the size tilt at every
  `x ∈ (0, 1)` is proper, strictly positive and subcritical.

## Modeling decisions

* The spectral radius is read through `Matrix.realRadius` of the mean matrix, as in
  `Skeleton.forall_extinctionVector_eq_one_iff`; "subcritical" is `Skeleton.IsSubcriticalLaw`.
* The radius of convergence is the library's `Skeleton.sizeWall`, an `ℝ≥0∞`-valued supremum of the
  positive parameters at which the transform from the start is finite.
* The rows are given; nothing here forms or edits a row. The size tilt is `Skeleton.sizeTiltRows`,
  read as the law it names.

## Scope

* The radius-one statement asks the spectral radius to be exactly one and the start to reach every
  rule (preconditioning); below spectral radius one the radius of convergence exceeds one
  (`Skeleton.one_lt_sizeWall_of_isSubcriticalLaw_restrict`, for a law subcritical on its
  preconditioned support) and is not computed here.
* Strict positivity and productivity are used to know that every derivation
  finishes; the statements are not claimed without them.
* Nothing is said about the tilt at or beyond `x = 1`.

## Tags

size transform, radius of convergence, critical law, size tilt
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A law that finishes has size transform one at one.** At proper, strictly positive rows whose
mean matrix has spectral radius at most one, on a productive skeleton, the size
transform at `x = 1` is the total derivation mass, which is one from every rule. -/
theorem sizeTransform_one_eq_one_of_realRadius_le_one (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) :
    BranchingGap.sizeTransform G Q 1 R = 1 := by
  rw [BranchingGap.sizeTransform_one, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R,
    (forall_extinctionVector_eq_one_iff hprod hQ hpos).2 hρ R, ENNReal.ofReal_one]

/-- **At a critical law the radius of convergence of the size transform is one.** At proper,
strictly positive rows whose mean matrix has spectral radius exactly one, on a productive skeleton
preconditioned at `s`: a finite transform at some `x > 1` would make the expected size
from every rule finite, and the law subcritical. -/
theorem sizeWall_eq_one_of_realRadius_eq_one (hprod : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 1) :
    G.sizeWall Q s = 1 := by
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one hprod hQ hpos hρ.le
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx0, h1x, hxw⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have h1x' : 1 < x := by
      rw [← ENNReal.ofReal_one] at h1x
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 h1x
    have hxpos : 0 < x := zero_lt_one.trans h1x'
    have hZ := sizeTransform_ne_top_of_start hprod hpre hpos hxpos
      (sizeTransform_ne_top_of_lt_sizeWall hxw)
    have hsub : G.IsSubcriticalLaw Q := by
      refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hQ (fun T => ?_) (fun T => ?_)
      · rw [← BranchingGap.sizeTransform_one]
        exact hone T
      · have hw : ENNReal.ofReal 1 < G.sizeWall Q T :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hxpos).2 h1x')
            (ofReal_le_sizeWall hxpos (hZ T))
        have h := tsum_nodeCount_mul_sizeTerm_ne_top zero_le_one hw
        simpa only [ENNReal.ofReal_one, one_pow, one_mul] using h
    have hlt1 : (G.meanMatrix Q).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 hsub
    exact absurd hρ hlt1.ne
  · have h := ofReal_le_sizeWall (Q := Q) (s := s) zero_lt_one
      (by rw [hone s]; exact ENNReal.one_ne_top)
    rwa [ENNReal.ofReal_one] at h

/-- **Below one the size tilt of a finishing law is safe.** At proper, strictly positive rows
whose mean matrix has spectral radius at most one, on a productive skeleton, the size
tilt at every `x ∈ (0, 1)` is proper, strictly positive and subcritical. -/
theorem sizeTiltRows_safe_of_realRadius_le_one (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    G.IsProperLaw (G.sizeTiltRows Q x) ∧ G.IsPositiveLaw (G.sizeTiltRows Q x) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows Q x) := by
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one hprod hQ hpos hρ
  have hntop : ∀ T, BranchingGap.sizeTransform G Q x T ≠ ⊤ := fun T =>
    ne_top_of_le_ne_top (by rw [hone T]; exact ENNReal.one_ne_top)
      (BranchingGap.sizeTransform_mono G Q hx1.le T)
  have hne0 : ∀ T, BranchingGap.sizeTransform G Q x T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hpos hx0 T).ne'
  have hprop := isProperLaw_sizeTiltRows hQ.1 hx0.le hntop hne0
  refine ⟨hprop, isPositiveLaw_sizeTiltRows hpos hx0 hntop hne0, ?_⟩
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hprop
    (tsum_ofReal_prob_sizeTiltRows hx0.le hntop hne0) (fun T => ?_)
  rw [← sizeTiltExpectedSize_eq_tsum hx0.le hntop hne0 T]
  refine sizeTiltExpectedSize_ne_top_of_lt_sizeWall hx0.le ?_ (hne0 T)
  have hw : ENNReal.ofReal 1 ≤ G.sizeWall Q T :=
    ofReal_le_sizeWall zero_lt_one (by rw [hone T]; exact ENNReal.one_ne_top)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hx1) hw

end Skeleton

end PricedGrammars
