/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Countable.FiniteSkeletonDialLimit
import PricedGrammars.Countable.FiniteSkeletonDialLimitReach
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.RadiusZeroLimit

/-!
# The dial limit of a finite skeleton as an end of the finite read-off

A finite skeleton is read as countable. At a positive charge and a proper strictly positive law, at
two kinds of rule its dial limit is the limit of the finite read-off at one end of the share scale:
at a rule whose reach has mean matrix of spectral radius zero, the dial limit is `L(R)/n_R` for a
closed share vector `L` of the skeleton preconditioned at `R`, and `L` is the limit of the read-off
of that skeleton as the share scale falls to zero; at a rule of a cyclic component of block radius
one, for a law whose mean matrix has spectral radius at most one, the global rate is one and the
dial limit is the profile of the size-biased share vector, which is also the limit of the finite
read-off as the share scale falls to one.

## Main results

* `Skeleton.exists_isDialLimitAt_precondition_and_tendsto_of_realRadius_eq_zero` — a
  positive charge, a proper strictly positive law, and spectral radius zero on the reach of `R`:
  some closed share vector `L` of `G↓R` is the limit of the read-off of `G↓R` at every rule and
  production as `𝔰 → 0⁺`, and `L(R)/n_R` is the dial limit at `R`.
* `Skeleton.isDialLimitAt_and_globalRate_eq_one_of_componentRadius_eq_one` — a positive
  charge, a proper strictly positive law `Q` with `ρ(M_Q) ≤ 1`, a cyclic component `C` with
  `ρ(M_Q|_C) = 1` and `R ∈ C`: the dial limit at `R` is the profile of `m^sb_C(Q)`, the global
  rate at `R` is one, and the finite read-off at `R` tends to `m^sb_C(Q)(R)` as `𝔰 → 1⁺`.

## Modeling decisions

* The countable reading is `Skeleton.toCountableSkeleton`, with the charge, the law and the
  shares carried by `toCountableCharge`, `toProperLaw` and `toCountableShares`; the dial limit is
  `CountableSkeleton.IsDialLimitAt`.
* `G↓R` is `Skeleton.precondition R` with the restricted charge and law
  (`Skeleton.restrictProdFun`); its start is `Skeleton.reachStart R`.
* The finite read-off is `Skeleton.shareScaleReadOff`; the ends of the share scale are the
  one-sided neighbourhoods `𝓝[>] 0` and `𝓝[>] 1`.
* No productivity of the skeleton is assumed in either result.

## Scope

* At radius zero the closed share vector `L` is given by existence; no formula for it is stated
  here.
* At a cyclic component the result is stated only where the block radius is one and the law's
  spectral radius is at most one; other radii are not treated here.

## Tags

dial limit, read-off, share scale, wall, critical component, finite skeleton
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **At radius zero of the reach, the dial limit is the end of the dial as the share scale falls
to zero.** On a skeleton, at a positive charge and a proper strictly positive law,
at a rule `R` whose reach has mean matrix of spectral radius zero, some closed share vector `L` of
the skeleton preconditioned at `R` is the limit of that skeleton's read-off as `𝔰 → 0⁺`, and the
dial limit at `R` is `L(R)/n_R`. -/
theorem exists_isDialLimitAt_precondition_and_tendsto_of_realRadius_eq_zero
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (R : V)
    (hρ : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius = 0) :
    ∃ L : (G.precondition R).ProdFun, (G.precondition R).IsClosedShare L ∧
      (∀ T (p : (G.precondition R).Production T),
        Tendsto (fun 𝔰 ↦ (G.precondition R).shareScaleReadOff (G.restrictProdFun R γ) 𝔰
          (G.restrictProdFun R Q) T p) (𝓝[>] 0) (𝓝 (L T p))) ∧
      (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ)
        (G.toProperLaw Q hQp) R (fun p ↦ ENNReal.ofReal (L (G.reachStart R) p) / G.n R) := by
  have hQK := hQp.restrictProdFun R
  have hQ' : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p ↦ hQ T.1 p
  obtain ⟨L, hL, hlim, -⟩ := exists_tendsto_shareScaleReadOff_of_realRadius_eq_zero _
    (G.restrictProdFun R γ) (fun T p ↦ hγ T.1 p) _ hQK hQ' hρ
  refine ⟨L, hL, hlim, ?_⟩
  rw [isDialLimitAt_toCountableSkeleton_iff_precondition γ hQp R hQK]
  refine isDialLimitAt_toCountableSkeleton_of_tendsto (G := G.precondition R)
    (fun T p ↦ (hγ T.1 p).le) hQK
    (globalRate_toProperLaw_of_isPreconditioned (G := G.precondition R) hQK hQ'
      (G.isPreconditioned_precondition R))
    fun p ↦ ?_
  rw [hρ]
  exact hlim _ p

/-- **At a critical component of a law of radius at most one, the dial limit is the size-biased
share vector and the global rate is one.** On a skeleton, at a positive charge and
a proper strictly positive law `Q` whose mean matrix has spectral radius at most one, at every
rule `R` of a cyclic component `C` whose block has radius one: the dial limit at `R` is the
profile of `m^sb_C(Q)`, the global rate at `R` is one, and the finite read-off at `R` tends to
`m^sb_C(Q)(R)` as the share scale falls to one. -/
theorem isDialLimitAt_and_globalRate_eq_one_of_componentRadius_eq_one
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hrad : (G.meanMatrix Q).componentRadius C = 1)
    {R : V} (hR : R ∈ C) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQp)
        R (G.toCountableShares (G.sizeBiasedShares Q C) R) ∧
      (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R = 1 ∧
      ∀ p : G.Production R, Tendsto (fun 𝔰 ↦ G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] 1)
        (𝓝 (G.sizeBiasedShares Q C R p)) := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p ↦ (hQ R p).le
  have hρ1 : (G.meanMatrix Q).realRadius = 1 :=
    le_antisymm hρ (hrad ▸ Matrix.componentRadius_le_realRadius hM C)
  have hCρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius :=
    hrad.trans hρ1.symm
  refine ⟨isDialLimitAt_toCountableSkeleton_of_mem hγ hQp hQ hC hCρ hR, ?_, fun p ↦ ?_⟩
  · rw [globalRate_toProperLaw_of_mem hQp hQ hC hCρ hR, hρ1, ENNReal.ofReal_one]
  · have h := tendsto_shareScaleReadOff_sizeBiasedShares G γ hγ Q hQp hQ C hC hCρ R hR p
    rwa [hρ1] at h

end Skeleton

end PricedGrammars
