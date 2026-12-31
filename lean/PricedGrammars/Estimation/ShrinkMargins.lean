/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ShareCeilingFence
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# A-priori margins of a share shrink

A share shrink replaces a closed share vector `m` by the mixture `m' = (1 − λ)·m + λ·m⁰` with a
base share vector `m⁰` and `λ ∈ (0, 1]`. Every share of `m'` is at least `λ` times the base share,
so the pricing at `m'` inherits margins that do not depend on `m`. This file proves them at a
general base, on either priced skeleton (the skeleton itself, or its cut skeleton), at every
admissible charge.

## Main results

* `ShrinkMargins.isShareVector_shrinkToward` — the shrink of a closed share vector toward a share
  vector is a share vector, and `ShrinkMargins.mul_le_shrinkToward` — it dominates `λ·m⁰`.
* `ShrinkMargins.mul_witnessShare_le_witnessShare_shrinkToward` — `λ·m^wit_{m⁰} ≤ m^wit_{m'}` for
  the witness share `m^wit`, on a productive skeleton.
* `ShrinkMargins.spectralRadius_meanMatrix_cutIf` — the mean matrix of a nonnegative
  assignment has the same spectral radius on either priced skeleton.
* `ShrinkMargins.spectralRadius_drawnChart_le_leakBound` — the leak ceiling
  `ρ ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}` for the drawn rows at a share vector, on either arm, with the
  witness share of the skeleton itself.
* `ShrinkMargins.chargedLfp_shrinkToward_le` — `Γ̄_{γ,m'} ≤ bnd_{γ,λ·m⁰}` on the priced
  skeleton.
* `ShrinkMargins.spectralRadius_drawnChart_le_one_sub_div` — the Collatz–Wielandt margin
  `ρ ≤ 1 − d_min/Γ̄_max` for the drawn rows at a share vector, on either arm.

## Modeling decisions

* **The base is general.** Every statement is made at an arbitrary base share vector `m⁰`; the
  equal shares are one instance.
* **Radii are read on the skeleton itself.** The drawn rows are a production function of the
  skeleton, and their mean matrix is formed with the skeleton's numbers of references on both arms.
  On the cut arm this matrix has the radius of the cut skeleton's mean matrix, since the references
  the cut removes join distinct components.
* **The witness share is the skeleton's.** The leak ceiling on the cut arm uses the witness
  choices of the skeleton itself, not those of the cut skeleton: the references of the cut
  skeleton are a subset, so a witness production of the skeleton still leaves every set of rules
  in which its rule has the least productive depth.
* **Extrema without instances.** A least charge per node and a largest solved charge
  enter as arbitrary lower and upper bounds.

## Scope

The margins are explicit, not sharp: no statement here claims one is attained, and none compares the
leak ceiling with the Collatz–Wielandt margin. The charge enters through its positivity only (the
admissibility clauses), and nothing here forms or modifies a probability row: shares, charges and
solved charges are the inputs, and the drawn rows are read as the pricing output.

## Tags

share shrink, leak ceiling, Collatz–Wielandt, structural bound
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace ShrinkMargins

open Skeleton ShareCeilingFence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The shrink is a share vector -/

omit [DecidableEq V] in
/-- **The shrink dominates the scaled base**: `λ·m⁰ ≤ (1 − λ)·m + λ·m⁰` at nonnegative `m` and
`λ ≤ 1`. -/
theorem mul_le_shrinkToward (G : Skeleton V) {m m0 : G.ProdFun}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {lam : ℝ} (hlam1 : lam ≤ 1) (R : V) (p : G.Production
        R) :
    lam * m0 R p ≤ G.shrinkToward m0 lam m R p := by
  rw [shrinkToward_apply]
  have : 0 ≤ (1 - lam) * m R p := mul_nonneg (by linarith) (hm R p)
  linarith

omit [DecidableEq V] in
/-- **The shrink of a closed share vector toward a share vector is a share vector** for
`λ ∈ (0, 1]`. -/
theorem isShareVector_shrinkToward (G : Skeleton V) {m m0 : G.ProdFun}
    (hm : G.IsClosedShare m) (hm0 : G.IsShareVector m0) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) : G.IsShareVector (G.shrinkToward m0 lam m) := by
  refine ⟨fun R p => lt_of_lt_of_le (mul_pos hlam0 (hm0.1 R p))
    (mul_le_shrinkToward G hm.1 hlam1 R p), ?_⟩
  have h := G.isShareNormalized_convex hm.2 hm0.2 (t := 1 - lam)
  intro R
  have h' := h R
  simp only [sub_sub_cancel] at h'
  exact h'

/-! ### The witness share of the shrink -/

omit [DecidableEq V] in
/-- **The witness share of the shrink** is at least `λ` times the witness share of the base, on a
productive skeleton, at nonnegative `m` and `λ ∈ [0, 1]`. -/
theorem mul_witnessShare_le_witnessShare_shrinkToward {G : Skeleton V}
    (hG : G.Productive) {m m0 : G.ProdFun} (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam * G.witnessShare m0 ≤ G.witnessShare (G.shrinkToward m0 lam m) := by
  classical
  obtain ⟨c, hc, hcle⟩ := exists_isWitnessChoice_witnessShare_le hG m0
  have hsup : ⨅ R : V, G.shrinkToward m0 lam m R (c R) / (G.n R : ℝ)
      ≤ G.witnessShare (G.shrinkToward m0 lam m) := by
    rw [witnessShare_eq]
    exact le_ciSup (f := fun c : {c : (R : V) → G.Production R //
      G.IsWitnessChoice c} => ⨅ R : V,
        G.shrinkToward m0 lam m R (c.1 R) / (G.n R : ℝ)) (Finite.bddAbove_range _) ⟨c, hc⟩
  refine le_trans ?_ hsup
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : G.witnessShare m0 ≤ 0 := by
      rw [witnessShare_eq]
      refine Real.iSup_le (fun _ => ?_) le_rfl
      rw [Real.iInf_of_isEmpty]
    rw [Real.iInf_of_isEmpty]
    exact mul_nonpos_of_nonneg_of_nonpos hlam0 h0
  · refine le_ciInf fun R => ?_
    have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero)
    calc lam * G.witnessShare m0 ≤ lam * (m0 R (c R) / (G.n R : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcle R) hlam0
      _ = lam * m0 R (c R) / (G.n R : ℝ) := by ring
      _ ≤ G.shrinkToward m0 lam m R (c R) / (G.n R : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_shrinkToward G hm hlam1 R (c R)) hn.le

/-! ### The radius on the two priced skeletons -/

/-- **The radius does not see the arm.** For a nonnegative assignment, the mean matrix formed with
the skeleton's numbers of references and the one formed on either priced skeleton have the same
spectral radius. -/
theorem spectralRadius_meanMatrix_cutIf (G : Skeleton V) (cut : Bool)
    {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ (((G.cutIf cut).meanMatrix P).map Complex.ofReal) =
      spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) := by
  cases cut
  · rfl
  · exact G.spectralRadius_meanMatrix_cutGraph_eq hP

/-! ### The leak ceiling on either arm -/

/-- **The leak ceiling for the drawn rows, on either arm.** At an admissible charge and a share
vector `m`, the mean matrix of the drawn rows has `ρ ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}`, where
`m^wit_m` is the witness share of the skeleton itself. On the cut arm the solved charges are those
of the cut skeleton, while the leak is carried by the skeleton's own witness productions, whose
references survive the cut only where they stay in a component. -/
theorem spectralRadius_drawnChart_le_leakBound {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    spectralRadius ℂ ((G.meanMatrix (G.drawnChart cut γ m)).map Complex.ofReal) ≤
      ENNReal.ofReal (leakBound (G.witnessShare m) (Fintype.card V)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact bot_le
  have hG : G.Productive := hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hH : (G.cutIf cut).Productive := G.cutIf_productive cut hG
  have hmH : ∀ R (p : (G.cutIf cut).Production R), 0 < m R p := hm.1
  have hθ1 : G.witnessShare m ≤ 1 := witnessShare_le_one G hm
  obtain ⟨R₀⟩ := id hV
  have hθ0 : 0 < G.witnessShare m := witnessShare_pos hG hm.1
  have hfix : (G.cutIf cut).IsNonnegFixedPoint γ m
      ((G.cutIf cut).chargedLfp γ m) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hmH hH
  have hW0 : ∀ S, 0 ≤ (G.cutIf cut).chargedLfp γ m S := hfix.1
  have hWpos : ∀ S, 0 < (G.cutIf cut).chargedLfp γ m S := fun S => by
    rw [← hfix.2 S]
    exact chargedPhiAtShares_pos hmH fun p => ChargedSolveDynamics.prodCharge_pos hγ hW0 p
  have hP : ∀ R (p : G.Production R), 0 ≤ G.drawnChart cut γ m R p :=
    (G.drawnChart_safe hadm cut hm).1.1
  have hsub : ∀ R (p : G.Production R) S, (G.cutIf cut).mult R p S ≠ 0 → G.mult R p S ≠ 0
      := by
    intro R p S h
    cases cut
    · exact h
    · by_cases hS : S ∈ Condensation.component G R
      · exact (Condensation.cutGraph_mult_of_mem G p hS).symm ▸ h
      · exact absurd (Condensation.cutGraph_mult_of_not_mem G p hS) h
  obtain ⟨c, hc, hcle⟩ := exists_isWitnessChoice_witnessShare_le hG m
  have hMnn : ∀ i j, 0 ≤ (G.cutIf cut).meanMatrix (G.drawnChart cut γ m) i j :=
    (G.cutIf cut).meanMatrix_nonneg hP
  have hrad : realRadius ((G.cutIf cut).meanMatrix (G.drawnChart cut γ m)) ≤
      leakBound (G.witnessShare m) (Fintype.card V) := by
    refine realRadius_le_leakBound_of_deficient_mulVec hMnn hWpos hθ0 hθ1 (fun i => ?_)
      fun C hC => ?_
    · rw [Matrix.mulVec_apply_eq_sum]
      exact sum_meanMatrix_chargedPAtShares_mul_le (G.cutIf cut) hγ
        (fun R p => (hmH R p).le) hW0 hm.2 i
    · obtain ⟨R, hRC, hp⟩ :=
        exists_mem_forall_mult_notMem hc hC
      refine ⟨R, hRC, ?_⟩
      have hle := sum_meanMatrix_chargedPAtShares_mul_le_of_avoiding (G.cutIf cut) hγ
        (fun R p => (hmH R p).le) hW0 hm.2 (c R)
        (C := C) fun S hS => hp S (hsub R _ S hS)
      have hθ : G.witnessShare m ≤ m R (c R) / ((G.cutIf cut).n R : ℝ) :=
        hcle R
      exact le_trans hle (mul_le_mul_of_nonneg_right (by linarith) (hW0 R))
  have hL : 0 ≤ leakBound (G.witnessShare m) (Fintype.card V) :=
    leakBound_nonneg hθ0.le hθ1 _
  rw [← spectralRadius_meanMatrix_cutIf G cut hP]
  exact (realRadius_le_iff_spectralRadius_le _ hL).mp hrad

/-! ### The solved charges of the shrink under the structural bound -/

/-- **The solved charges of the shrink are bounded by the structural bound at the scaled base.** At
an admissible charge `γ`, nonnegative shares `m`, a strictly positive base `m⁰` and `λ ∈ (0, 1]`, on
either priced skeleton the shrink `m' = (1 − λ)·m + λ·m⁰` has `Γ̄_{γ,m'} ≤ bnd_{γ,λ·m⁰}`: the
structural bound is a supersolution at the unnormalised shares `λ·m⁰ ≤ m'`, hence at `m'`, and the
from-zero solve lies below every supersolution.
-/
theorem chargedLfp_shrinkToward_le {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m m0 : G.ProdFun}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hm0 : ∀ R (p : G.Production R), 0 < m0 R p) {lam :
        ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (R : V) :
    (G.cutIf cut).chargedLfp γ (G.shrinkToward m0 lam m) R ≤
      (G.cutIf cut).shrinkStructuralBound γ m0 lam R := by
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hH : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  have hμ : ∀ R (p : G.Production R), 0 < lam * m0 R p := fun R p => mul_pos hlam0 (hm0 R p)
  have hle : ∀ R (p : G.Production R), lam * m0 R p ≤ G.shrinkToward m0 lam m R p :=
    mul_le_shrinkToward G hm hlam1
  have hsup := ChargedSolveBracket.isSupersolution_structuralBound (G := G.cutIf cut)
    (γ := γ) (m := fun R p => lam * m0 R p) hH hγ hμ
  have hsup' : (G.cutIf cut).IsSupersolution γ (G.shrinkToward m0 lam m)
      ((G.cutIf cut).structuralBound γ fun R p => lam * m0 R p) := by
    refine ⟨hsup.1, fun R => le_trans ?_ (hsup.2 R)⟩
    exact SolveSensitivity.chargedPhiAtShares_anti_mult (G := G.cutIf cut) hμ hle
      (fun _ p => ChargedSolveDynamics.prodCharge_pos hγ hsup.1 p) R
  exact ChargedLfp.chargedLfp_le_of_isSupersolution hγ
    (fun R p => lt_of_lt_of_le (hμ R p) (hle R p)) hsup' R

/-! ### The Collatz–Wielandt margin on either arm -/

/-- **The Collatz–Wielandt margin for the drawn rows, on either arm.** At an admissible charge and a
share vector `m`, if `d_min` is a lower bound for the charge per node and `Γ̄_max` an upper
bound for the from-zero solves of the priced skeleton, then the mean matrix of the drawn
rows has `ρ ≤ 1 − d_min/Γ̄_max` (from `M·Γ̄ = Γ̄ − d` at `Γ̄ > 0`). -/
theorem spectralRadius_drawnChart_le_one_sub_div {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {dmin Γmax : ℝ}
    (hd : ∀ R, dmin ≤ (G.cutIf cut).chargePerNodeOfOutput γ m
      ((G.cutIf cut).chargedLfp γ m) R)
    (hW : ∀ R, (G.cutIf cut).chargedLfp γ m R ≤ Γmax) :
    spectralRadius ℂ ((G.meanMatrix (G.drawnChart cut γ m)).map Complex.ofReal) ≤
      ENNReal.ofReal (1 - dmin / Γmax) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact bot_le
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hH : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  let P : (G.cutIf cut).PricedGrammar :=
    ⟨γ, m, (G.cutIf cut).chargedLfp γ m, hγ, hm,
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hH⟩
  have hWpos : ∀ R, 0 < P.solvedCharge R := P.solvedCharge_pos
  have hPnn : ∀ R (p : G.Production R), 0 ≤ G.drawnChart cut γ m R p :=
    (G.drawnChart_safe hadm cut hm).1.1
  have hMnn : ∀ i j, 0 ≤ P.meanMat i j := (G.cutIf cut).meanMatrix_nonneg hPnn
  have hMW : ∀ R,
      (P.meanMat *ᵥ P.solvedCharge) R = P.solvedCharge R - P.chargePerNode R := fun R => by
    have h := congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R
    rw [Pi.add_apply] at h
    linarith
  have hMW0 : ∀ R, 0 ≤ (P.meanMat *ᵥ P.solvedCharge) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hMnn R S) (P.solvedCharge_nonneg S)
  have hd0 : ∀ R, 0 ≤ P.chargePerNode R := fun R =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hPnn R p) (hγ R p).le
  obtain ⟨R₀⟩ := id hV
  have hΓmax : 0 < Γmax := lt_of_lt_of_le (hWpos R₀) (hW R₀)
  set c' : ℝ := max dmin 0 with hc'
  have hc'd : ∀ R, c' ≤ P.chargePerNode R := fun R => max_le (hd R) (hd0 R)
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'W : c' ≤ Γmax :=
    le_trans (hc'd R₀) (by linarith [hMW R₀, hMW0 R₀, hW R₀])
  have hθ : 1 - c' / Γmax ≤ 1 - dmin / Γmax :=
    sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) hΓmax.le) 1
  have hθ0 : 0 ≤ 1 - c' / Γmax := sub_nonneg.mpr ((div_le_one hΓmax).mpr hc'W)
  have hbound : spectralRadius ℂ (P.meanMat.map Complex.ofReal) ≤
      ENNReal.ofReal (1 - c' / Γmax) := by
    refine Matrix.spectralRadius_le_of_mulVec_le hMnn hWpos hθ0 fun R => ?_
    rw [hMW R]
    have hWR : P.solvedCharge R ≤ Γmax := hW R
    have h1 : c' / Γmax * P.solvedCharge R ≤ c' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hΓmax]
      exact mul_le_mul_of_nonneg_left hWR hc'0
    have h2 := hc'd R
    nlinarith
  have hchart : P.meanMat = (G.cutIf cut).meanMatrix (G.drawnChart cut γ m) := rfl
  rw [← spectralRadius_meanMatrix_cutIf G cut hPnn, ← hchart]
  exact hbound.trans (ENNReal.ofReal_le_ofReal hθ)

end ShrinkMargins

end PricedGrammars
