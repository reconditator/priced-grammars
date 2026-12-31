/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.BranchingProcess.PointwiseDerivationLaw
import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.SizeTargetParameter
import PricedGrammars.Pricing.WallDirections
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# The size tilt of a safe table at its radius of convergence

Let `P` be a proper, strictly positive, subcritical table on an admissible grammar with a finite
radius of convergence `x_P` of the size transform `Z^x_s` from the start (infinitely many
derivations). This module follows the size-tilt rows `P^{(x)} = sizeTiltRows P x` and the share
vectors the chart reads off them as `x ↑ x_P`.

## Main results

* `Skeleton.cutIf_sizeTilt_wall_limit_points` — every limit point of the share vectors of the
  tilts is a closed share vector whose support is not productive, and every limit point of the
  tilt rows is a proper table of spectral radius one.
* `Skeleton.sizeTiltRows_sizeWall_critical_of_ne_top` — if `Z^{x_P}_s` is finite, the tilt at
  `x_P` is proper, strictly positive and of spectral radius one, and `P^{(x)}` is its tilt at
  `x/x_P`.
* `Skeleton.cutIf_sizeWall_finite_normaliser_limits` — at a rule `R` with `Z^{x_P}_R` finite: the
  tilt at `x_P` is a proper row at the rules `R` reaches, `P^{(x)}` is its tilt at `x/x_P` there,
  and the share vectors at `R` converge to its read-off when the reachable blocks are subcritical,
  and to the wall share (resp. `m^sb_C`) when exactly one critical component `C` is maximal for `R`.
* `Skeleton.sizeTiltRows_sizeTiltRows_apply`, `Skeleton.sizeTransform_sizeTiltRows_of_ne_top` —
  the tilt of a tilt, rule by rule, where the transform is finite.
* `Skeleton.tendsto_toReal_sizeTransform_nhdsLT`, `Skeleton.tendsto_sizeTiltRows_apply_nhdsLT` —
  left continuity of the transform and of the tilt rows where the transform is finite.
* `Skeleton.tendsto_expectedCharge_unitCharge_sizeTiltRows_atTop` — the expected size of the
  tilts diverges as `x ↑ x_P`.
* `Skeleton.isSubcriticalLaw_of_tendsto_expectedCharge` — at a positive charge, if proper
  subcritical rows converge to proper rows and their expected charges converge, the limit rows are
  subcritical.

## Modeling decisions

* `x_P` is `G.sizeWall P s`, read in `ℝ` by `ENNReal.toReal` (it is finite by hypothesis);
  limit points are cluster points along `𝓝[<] x_P`.
* The size tilt is `Skeleton.sizeTiltRows`, read as the law it names; its share vector is
  `Skeleton.chartInv γ` of the skeleton chosen by the cut flag. Nothing here forms or edits a row.
* Where `Z^{x_P}_T` is infinite the tilt at `x_P` takes the junk value of `ENNReal.toReal`; the
  statements at `x_P` are read only at the rules where the transform is finite.

## Scope

* When `Z^{x_P}_s` is infinite, the rules where the transform first diverges are treated in
  `Pricing/LinearWallLimits.lean`; the convergence of the share vectors at a rule outside such
  components that reaches one is not claimed (their limit points are closed share vectors, by
  `Skeleton.cutIf_sizeTilt_wall_limit_points`).
* `P` is strictly positive throughout.
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

section TiltOfTilt

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The transform of the size tilt at a rule where the transform is finite**: if `Z^x_R` is
finite and nonzero, `x > 0`, at nonnegative rows, the transform of the size tilt at `z` is
`Z^{x·z}_R/Z^x_R`; nothing is asked at the other rules. -/
theorem sizeTransform_sizeTiltRows_of_ne_top {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : ℝ} (hx : 0 < x) {R : V}
    (hfin : BranchingGap.sizeTransform G Q x R ≠ ⊤)
    (hne : BranchingGap.sizeTransform G Q x R ≠ 0) (z : ℝ) :
    BranchingGap.sizeTransform G (G.sizeTiltRows Q x) z R =
      BranchingGap.sizeTransform G Q (x * z) R / BranchingGap.sizeTransform G Q x R := by
  have hC := ENNReal.toReal_pos hne hfin
  rw [BranchingGap.sizeTransform, BranchingGap.sizeTransform, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [prob_sizeTiltRows_of_ne_top hQ hx τ hfin, ENNReal.ofReal_div_of_pos hC,
    ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (pow_nonneg hx.le _), ENNReal.ofReal_pow hx.le,
    ENNReal.ofReal_mul hx.le, mul_pow, div_eq_mul_inv]
  ring

/-- **The size tilt of a size tilt**, rule by rule: at nonnegative rows and `x > 0`, at a
rule `T` where the transform at `x` is finite and nonzero at `T` and at every rule `T` references,
the tilt of the tilt at `x` by `z` is the tilt at `x·z`. -/
theorem sizeTiltRows_sizeTiltRows_apply {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : ℝ} (hx : 0 < x) (z : ℝ) {T : V}
    (hfin : ∀ S, (S = T ∨ Condensation.Refs G T S) → BranchingGap.sizeTransform G Q x S ≠ ⊤)
    (hne : ∀ S, (S = T ∨ Condensation.Refs G T S) → BranchingGap.sizeTransform G Q x S ≠ 0)
    (p : G.Production T) :
    G.sizeTiltRows (G.sizeTiltRows Q x) z T p = G.sizeTiltRows Q (x * z) T p := by
  have hZ : ∀ S, (S = T ∨ Condensation.Refs G T S) →
      (BranchingGap.sizeTransform G (G.sizeTiltRows Q x) z S).toReal =
        (BranchingGap.sizeTransform G Q (x * z) S).toReal /
          (BranchingGap.sizeTransform G Q x S).toReal := fun S hS => by
    rw [sizeTransform_sizeTiltRows_of_ne_top hQ hx (hfin S hS) (hne S hS) z, ENNReal.toReal_div]
  have hpos : ∀ S, (S = T ∨ Condensation.Refs G T S) →
      0 < (BranchingGap.sizeTransform G Q x S).toReal := fun S hS =>
    ENNReal.toReal_pos (hne S hS) (hfin S hS)
  have hprod : ∏ S, (BranchingGap.sizeTransform G (G.sizeTiltRows Q x) z S).toReal ^
      G.mult T p S = (∏ S, (BranchingGap.sizeTransform G Q (x * z) S).toReal ^ G.mult T p S) /
        ∏ S, (BranchingGap.sizeTransform G Q x S).toReal ^ G.mult T p S := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun S _ => ?_
    by_cases hm : G.mult T p S = 0
    · simp [hm]
    · rw [hZ S (Or.inr ⟨p, hm⟩), div_pow]
  have hprodpos : 0 < ∏ S, (BranchingGap.sizeTransform G Q x S).toReal ^ G.mult T p S :=
    Finset.prod_pos fun S _ => by
      by_cases hm : G.mult T p S = 0
      · simp [hm]
      · exact pow_pos (hpos S (Or.inr ⟨p, hm⟩)) _
  have hT := hpos T (Or.inl rfl)
  rw [sizeTiltRows_apply, sizeTiltRows_apply, sizeTiltRows_apply, hprod, hZ T (Or.inl rfl)]
  by_cases h0 : (BranchingGap.sizeTransform G Q (x * z) T).toReal = 0
  · simp [h0]
  · field_simp

/-- **The size transform is continuous from the left where it is finite**: at nonnegative rows,
if `Z^{x₀}_S` is finite, `x₀ > 0`, then `Z^x_S → Z^{x₀}_S` as `x ↑ x₀`, by dominated convergence
against the derivation masses. -/
theorem tendsto_toReal_sizeTransform_nhdsLT {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x₀ : ℝ} (hx₀ : 0 < x₀) {S : V}
    (hfin : BranchingGap.sizeTransform G Q x₀ S ≠ ⊤) :
    Tendsto (fun x => (BranchingGap.sizeTransform G Q x S).toReal) (𝓝[<] x₀)
      (𝓝 (BranchingGap.sizeTransform G Q x₀ S).toReal) := by
  have hnn : ∀ τ : G.Derivation S, 0 ≤ τ.prob Q := fun τ => Derivation.prob_nonneg hQ τ
  have hform : ∀ x : ℝ, 0 ≤ x → (BranchingGap.sizeTransform G Q x S).toReal =
      ∑' τ : G.Derivation S, x ^ DerivationLaw.nodeCount τ * τ.prob Q := by
    intro x hx
    rw [BranchingGap.sizeTransform, ENNReal.tsum_toReal_eq fun τ =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx,
      ENNReal.toReal_ofReal (hnn τ)]
  have hsum : Summable fun τ : G.Derivation S => x₀ ^ DerivationLaw.nodeCount τ * τ.prob Q := by
    have h := ENNReal.summable_toReal hfin
    refine h.congr fun τ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx₀.le,
      ENNReal.toReal_ofReal (hnn τ)]
  rw [hform x₀ hx₀.le]
  have hlim : Tendsto (fun x => ∑' τ : G.Derivation S, x ^ DerivationLaw.nodeCount τ * τ.prob Q)
      (𝓝[<] x₀) (𝓝 (∑' τ : G.Derivation S, x₀ ^ DerivationLaw.nodeCount τ * τ.prob Q)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun τ => ?_) ?_
    · exact (((continuous_pow (DerivationLaw.nodeCount τ)).tendsto x₀).mul_const
        (τ.prob Q)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hx₀] with x hx τ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (hnn τ))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le _) (hnn τ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hx₀] with x hx
  exact (hform x hx.1.le).symm

/-- **The size tilt is continuous from the left at a rule where the transform is finite**: at
nonnegative rows and `x₀ > 0`, if `Z(x₀)` is finite and nonzero at `T` and finite at every rule
`T` references, the tilt rows at `T` converge to the tilt rows at `x₀` as `x ↑ x₀`. -/
theorem tendsto_sizeTiltRows_apply_nhdsLT {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : V}
    (hfin : ∀ S, (S = T ∨ Condensation.Refs G T S) → BranchingGap.sizeTransform G Q x₀ S ≠ ⊤)
    (hne : BranchingGap.sizeTransform G Q x₀ T ≠ 0) (p : G.Production T) :
    Tendsto (fun x => G.sizeTiltRows Q x T p) (𝓝[<] x₀) (𝓝 (G.sizeTiltRows Q x₀ T p)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] x₀) (𝓝 x₀) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hprod : Tendsto (fun x => ∏ S, (BranchingGap.sizeTransform G Q x S).toReal ^
      G.mult T p S) (𝓝[<] x₀)
      (𝓝 (∏ S, (BranchingGap.sizeTransform G Q x₀ S).toReal ^ G.mult T p S)) := by
    refine tendsto_finsetProd _ fun S _ => ?_
    by_cases hm : G.mult T p S = 0
    · simp only [hm, pow_zero]
      exact tendsto_const_nhds
    · exact (tendsto_toReal_sizeTransform_nhdsLT hQ hx₀ (hfin S (Or.inr ⟨p, hm⟩))).pow _
  have hden := tendsto_toReal_sizeTransform_nhdsLT hQ hx₀ (hfin T (Or.inl rfl))
  have hpos := ENNReal.toReal_pos hne (hfin T (Or.inl rfl))
  simp only [sizeTiltRows_apply]
  exact ((tendsto_const_nhds.mul hx).mul hprod).div hden hpos.ne'

end TiltOfTilt

section Wall

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A finite normaliser at the radius: the tilt at the radius is critical.** On a productive
grammar, preconditioned at `s`, let `P` be proper, strictly positive and
subcritical with a finite radius of convergence `x_P` of the size transform from `s`, and with
`Z^{x_P}_s` finite. Then the size tilt at `x_P` is proper, strictly positive and of spectral
radius one, and for `0 < x < x_P` the tilt at `x` is the tilt of the tilt at `x_P` by `x/x_P`. -/
theorem sizeTiltRows_sizeWall_critical_of_ne_top (hprod : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤)
    (hZ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal s ≠ ⊤) :
    G.IsProperLaw (G.sizeTiltRows P (G.sizeWall P s).toReal) ∧
    G.IsPositiveLaw (G.sizeTiltRows P (G.sizeWall P s).toReal) ∧
    (G.meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal)).realRadius = 1 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (G.sizeWall P s).toReal,
      G.sizeTiltRows P x =
        G.sizeTiltRows (G.sizeTiltRows P (G.sizeWall P s).toReal)
          (x / (G.sizeWall P s).toReal) := by
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hfin : ∀ R, BranchingGap.sizeTransform G P xP R ≠ ⊤ :=
    sizeTransform_ne_top_of_start hprod hpre hP.2.1 hxP hZ
  have hne : ∀ R, BranchingGap.sizeTransform G P xP R ≠ 0 := fun R =>
    (BranchingGap.sizeTransform_pos hprod hP.2.1 hxP R).ne'
  obtain ⟨hprop, hρ⟩ := spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hprod hpre hP.2.1
    hxP hW hZ
  refine ⟨hprop, isPositiveLaw_sizeTiltRows hP.2.1 hxP hfin hne, ?_, fun x hx => ?_⟩
  · rw [Matrix.realRadius, hρ, ENNReal.toReal_one]
  · funext R p
    rw [sizeTiltRows_sizeTiltRows_apply (fun R p => (hP.2.1 R p).le) hxP (x / xP)
      (fun S _ => hfin S) (fun S _ => hne S) p, mul_div_cancel₀ x hxP.ne']

/-- **A block of a limit of subcritical rows has radius at most one**: if nonnegative subcritical
rows converge to `Q` on the rules of `A` along a nontrivial filter, the block of `M_Q` on `A` has
radius at most one. -/
theorem componentRadius_meanMatrix_le_one_of_tendsto [Nonempty V] {Q : G.ProdFun} {A : Finset V}
    {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → G.ProdFun}
    (hP : ∀ T ∈ A, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, (∀ T (p : G.Production T), 0 ≤ P t T p) ∧ G.IsSubcriticalLaw (P t)) :
    (G.meanMatrix Q).componentRadius A ≤ 1 := by
  have hB : Tendsto (fun t => (G.meanMatrix (P t)).blockOn (A : Set V)) l
      (𝓝 ((G.meanMatrix Q).blockOn (A : Set V))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    by_cases hi : i ∈ (A : Set V)
    · by_cases hj : j ∈ (A : Set V)
      · simp only [Matrix.blockOn_of_mem hi hj, meanMatrix_apply]
        exact tendsto_finsetSum _ fun q _ => (hP i hi q).mul_const _
      · simp only [Matrix.blockOn_of_notMem_right hj]
        exact tendsto_const_nhds
    · simp only [Matrix.blockOn_of_notMem_left hi]
      exact tendsto_const_nhds
  have h := (Matrix.continuous_spectralRadius_real.tendsto _).comp hB
  rw [Matrix.componentRadius_eq, Matrix.realRadius_le_one_iff]
  refine le_of_tendsto h ?_
  filter_upwards [hsafe] with t ht
  exact (Matrix.spectralRadius_blockOn_le (G.meanMatrix_nonneg ht.1) _).trans ht.2.le

/-- A reference of the skeleton chosen by the cut flag is a reference of `G`. -/
theorem refs_of_refs_cutIf {cut : Bool} {T S : V}
    (h : Condensation.Refs (G.cutIf cut) T S) : Condensation.Refs G T S := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun h0 => hp (Nat.le_zero.1 (h0 ▸ cutIf_mult_le G cut p S))⟩

/-- **A finite normaliser at a rule: the tilt at the radius there, and the limits it governs**, on
either arm. On an admissible grammar with start rule `s`, let `P` be proper, strictly positive and
subcritical with a finite radius of convergence x_P from `s`, and let `Z^{x_P}_R` be finite. Then at
every rule `T` reachable from `R` the transform at x_P is finite and the tilt at x_P is a proper
row; there the tilt at `0 < x < x_P` is the tilt of the tilt at x_P by `x/x_P`. If every component
reachable from `R` (on the skeleton chosen by the cut flag) has block radius below one at the tilt
at x_P, the read-off share vectors of the tilts converge at `R` to its read-off as `x ↑ x_P`; and
when exactly one critical component `C` of the tilt at x_P is maximal for `R`, a wall direction
exists, the read-off share vectors converge at `R` to the wall share in every wall direction, and to
`m^sb_C` at the rules of `C`. -/
theorem cutIf_sizeWall_finite_normaliser_limits {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R : V}
    (hR : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R ≠ ⊤) :
    (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤ ∧
      ∑ p : G.Production T, G.sizeTiltRows P (G.sizeWall P s).toReal T p = 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (G.sizeWall P s).toReal, ∀ T,
      Relation.ReflTransGen (Condensation.Refs G) R T →
      ∀ p : G.Production T, G.sizeTiltRows P x T p =
        G.sizeTiltRows (G.sizeTiltRows P (G.sizeWall P s).toReal)
          (x / (G.sizeWall P s).toReal) T p) ∧
    ((∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
        ((G.cutIf cut).meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius
          (Condensation.component (G.cutIf cut) T) < 1) →
      ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 ((G.cutIf cut).chartInv γ (G.sizeTiltRows P (G.sizeWall P s).toReal) R p))) ∧
    ∀ C : Finset V,
      ((C ∈ Condensation.cycComponents (G.cutIf cut) ∧ ((G.cutIf cut).meanMatrix
          (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius C = 1) ∧
        (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) ∧
        ∀ C', (C' ∈ Condensation.cycComponents (G.cutIf cut) ∧ ((G.cutIf cut).meanMatrix
            (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius C' = 1) →
          (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) → C' ≠ C →
          ¬ ∃ T ∈ C', ∃ T' ∈ C,
            Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T T') ∧
      (∀ C', ((C' ∈ Condensation.cycComponents (G.cutIf cut) ∧ ((G.cutIf cut).meanMatrix
          (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius C' = 1) ∧
        (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) ∧
        ∀ C'', (C'' ∈ Condensation.cycComponents (G.cutIf cut) ∧ ((G.cutIf cut).meanMatrix
            (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius C'' = 1) →
          (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) → C'' ≠ C' →
          ¬ ∃ T ∈ C'', ∃ T' ∈ C',
            Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T T') → C' = C) →
      (∃ y : V → ℝ,
        (G.cutIf cut).IsRightPerronVectorOn (G.sizeTiltRows P (G.sizeWall P s).toReal) C y ∧
        (∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
          ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → y T = 0) ∧
        ∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
          (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → T ∉ C →
            y T = ((G.cutIf cut).meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal) *ᵥ y) T) ∧
      (∀ y : V → ℝ,
        ((G.cutIf cut).IsRightPerronVectorOn (G.sizeTiltRows P (G.sizeWall P s).toReal) C y ∧
        (∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
          ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → y T = 0) ∧
        ∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
          (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → T ∉ C →
            y T = ((G.cutIf cut).meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal) *ᵥ y) T) →
        ∀ p : G.Production R,
          Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
            (𝓝[<] (G.sizeWall P s).toReal)
            (𝓝 ((G.cutIf cut).n R * G.sizeTiltRows P (G.sizeWall P s).toReal R p *
              (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R))) ∧
      (R ∈ C → ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 ((G.cutIf cut).sizeBiasedShares (G.sizeTiltRows P (G.sizeWall P s).toReal)
            C R p))) := by
  have hprod := hadm.productive
  set xP := (G.sizeWall P s).toReal with hxPdef
  set Pt := G.sizeTiltRows P xP with hPtdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hnn : ∀ T (p : G.Production T), 0 ≤ P T p := fun T p => (hP.2.1 T p).le
  have hfinG : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      BranchingGap.sizeTransform G P xP T ≠ ⊤ := fun T h =>
    sizeTransform_ne_top_of_reach_start hprod hP.2.1 hxP hR
      (Relation.reflTransGen_iff_eq_or_transGen.1 h)
  have hne : ∀ T, BranchingGap.sizeTransform G P xP T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hP.2.1 hxP T).ne'
  have hloc : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      ∀ S, (S = T ∨ Condensation.Refs G T S) → BranchingGap.sizeTransform G P xP S ≠ ⊤ :=
    fun T hT S hS => hfinG S (by rcases hS with rfl | h; exacts [hT, hT.tail h])
  have hHG : ∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
      Relation.ReflTransGen (Condensation.Refs G) R T := fun T h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h' ih => exact ih.tail (refs_of_refs_cutIf h')
  have hDH : ∀ T ∈ Condensation.downClosure (G.cutIf cut) R,
      Relation.ReflTransGen (Condensation.Refs G) R T := fun T hT =>
    hHG T (mem_downClosure_iff_reflTransGen.1 hT)
  have hPtpos : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      ∀ p : G.Production T, 0 < Pt T p := fun T hT p => by
    rw [hPtdef, sizeTiltRows_apply]
    refine div_pos (mul_pos (mul_pos (hP.2.1 T p) hxP) (Finset.prod_pos fun S _ => ?_))
      (ENNReal.toReal_pos (hne T) (hfinG T hT))
    by_cases hm : G.mult T p S = 0
    · simp [hm]
    · exact pow_pos (ENNReal.toReal_pos (hne S) (hloc T hT S (Or.inr ⟨p, hm⟩))) _
  have hconv : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p : G.Production T,
      Tendsto (fun x => G.sizeTiltRows P x T p) (𝓝[<] xP) (𝓝 (Pt T p)) := fun T hT p =>
    tendsto_sizeTiltRows_apply_nhdsLT hnn hxP (hloc T hT) (hne T) p
  have hsafeG : ∀ᶠ x in 𝓝[<] xP, G.IsProperLaw (G.sizeTiltRows P x) ∧
      G.IsPositiveLaw (G.sizeTiltRows P x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows P x) := by
    filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
    obtain ⟨h1, h2, h3, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s hprod
      hadm.preconditioned P hP.1 hP.2.1 hP.2.2 x hx.1
      (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2)
    exact ⟨h1, h2, h3⟩
  have hsafe : ∀ᶠ x in 𝓝[<] xP, (G.cutIf cut).IsProperLaw (G.sizeTiltRows P x) ∧
      (G.cutIf cut).IsSubcriticalLaw (G.sizeTiltRows P x) :=
    hsafeG.mono fun _ h => ⟨h.1, isSubcriticalLaw_cutIf G cut h.1.1 h.2.2⟩
  refine ⟨fun T hT => ⟨hfinG T hT, sum_sizeTiltRows hnn hxP.le (hfinG T hT) (hne T)⟩,
    fun x hx T hT p => ?_, fun hrad p => ?_, fun C hC => ?_⟩
  · rw [sizeTiltRows_sizeTiltRows_apply hnn hxP (x / xP) (hloc T hT) (fun S _ => hne S) p,
      mul_div_cancel₀ x hxP.ne']
  · exact tendsto_chartInv_of_componentRadius_lt_one (G := G.cutIf cut)
      hadm.charge_pos (fun T hT q => hPtpos T (hDH T hT) q)
      (fun T hT => hrad T (mem_downClosure_iff_reflTransGen.1 hT))
      (fun T hT q => hconv T (hDH T hT) q) p
  · have : Nonempty V := ⟨R⟩
    have hle : ∀ T ∈ Condensation.downClosure (G.cutIf cut) R,
        Matrix.componentRadius ((G.cutIf cut).meanMatrix Pt)
          (Condensation.component (G.cutIf cut) T) ≤ 1 := fun T hT =>
      componentRadius_meanMatrix_le_one_of_tendsto (G := G.cutIf cut)
        (fun T' hT' q => hconv T' (hDH T' (by
          rcases (Condensation.mem_component_iff _ _ _).1 hT' with rfl | ⟨h, -⟩
          · exact hT
          · exact mem_downClosure_of_reach hT h)) q)
        (hsafe.mono fun _ h => ⟨h.1.1, h.2⟩)
    have hsub := componentRadius_lt_one_of_unique_maximal (G := G.cutIf cut)
      (sizeTiltRows_nonneg hnn hxP.le) hC.2 hle
    refine ⟨exists_wallDirection (G := G.cutIf cut) hC.1.1.1 hC.1.2.1
      (fun T hT q => hPtpos T (hDH T hT) q) hsub, fun y hy p => ?_, fun hRC p => ?_⟩
    · exact tendsto_chartInv_wallShare (G := G.cutIf cut)
        hadm.charge_pos hC.1.1.1 hC.1.2.1 (fun T hT q => hPtpos T (hDH T hT) q) hC.1.1.2 hsub
        (fun T hT q => hconv T (hDH T hT) q) hsafe hy p
    · have hCD : ∀ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T := fun T hT =>
        hHG T (PoweredComponent.reach_of_mem_cycComponents hC.1.1.1 hRC hT).to_reflTransGen
      exact tendsto_chartInv_sizeBiasedShares_of_mem (G := G.cutIf cut)
        hadm.charge_pos hC.1.1.1 (fun T hT q => hPtpos T (hCD T hT) q) hC.1.1.2
        (fun T hT q => hconv T (hCD T hT) q) hsafe hRC p

/-- **The expected size of the tilts diverges at the radius**: on a productive grammar
preconditioned at `s`, at proper strictly positive subcritical rows with a finite radius of
convergence `x_P`, the expected size `Γ̄^{γ_u}_{P^{(x)}}(s)` of the size tilts tends to infinity as
`x ↑ x_P`. -/
theorem tendsto_expectedCharge_unitCharge_sizeTiltRows_atTop
    (hprod : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) :
    Tendsto (fun x => G.expectedCharge G.unitCharge (G.sizeTiltRows P x) s)
      (𝓝[<] (G.sizeWall P s).toReal) atTop := by
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hnn : ∀ T (p : G.Production T), 0 ≤ P T p := fun T p => (hP.2.1 T p).le
  have hE := tendsto_sizeTiltExpectedSize_wall hnn s xP hW
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  refine hE.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
  have hlt : ENNReal.ofReal x < G.sizeWall P s := by
    rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2
  obtain ⟨h1, -, h3, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s hprod hpre P hP.1
    hP.2.1 hP.2.2 x hx.1 hlt
  have hfin := sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw hprod hpre hP.2.1 hx.1 hlt
  have hne : ∀ T, BranchingGap.sizeTransform G P x T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hP.2.1 hx.1 T).ne'
  have hS := sizeTiltExpectedSize_ne_top_of_lt_sizeWall (Q := P) hx.1.le hlt (hne s)
  rw [expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount G h1 h3,
    derivationMeasure_eq_sum_smul_dirac h1 h3, MeasureTheory.lintegral_sum_measure]
  simp only [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul]
  rw [sizeTiltExpectedSize_eq_tsum hx.1.le hfin hne s] at hS ⊢
  rw [ENNReal.ofReal_toReal (by simpa only [mul_comm] using hS)]
  exact tsum_congr fun τ => mul_comm _ _

omit [DecidableEq V] in
/-- The proper laws on a skeleton form a closed set of rows. -/
theorem isClosed_setOf_isProperLaw : IsClosed {Q : G.ProdFun | G.IsProperLaw Q} := by
  have h1 : IsClosed {Q : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ Q R p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
  have h2 : IsClosed {Q : G.ProdFun | ∀ R, ∑ p : G.Production R, Q R p = 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun R => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun p _ => (continuous_apply p).comp (continuous_apply R)
  exact h1.inter h2

omit [DecidableEq V] in
/-- On a skeleton the proper laws form a compact set of rows. -/
theorem isCompact_setOf_isProperLaw :
    IsCompact {Q : G.ProdFun | G.IsProperLaw Q} := by
  refine (isCompact_univ_pi fun R => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ))
    (b := 1)).of_isClosed_subset isClosed_setOf_isProperLaw fun Q hQ => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro R p
  refine ⟨hQ.1 R p, ?_⟩
  rw [← hQ.2 R]
  exact Finset.single_le_sum (f := fun p => Q R p) (fun p _ => hQ.1 R p) (Finset.mem_univ p)

omit [DecidableEq V] in
/-- On a productive skeleton every rule derives through the family of all productions (the masked
productivity test `Skeleton.MaskProductive` at that family). -/
theorem productive_maskSub_univ (hprod : G.Productive) :
    G.MaskProductive (fun _ => Finset.univ) := fun R => by
  induction hprod R with
  | step p _ ih => exact IsMaskProductive.step p (Finset.mem_univ p) fun S h => ih S h

/-- **Converging expected charges force a subcritical limit.** On a skeleton, at a
positive charge, if proper subcritical rows converge to proper rows `Q` along a nontrivial filter
and their expected charges converge, then `Q` is subcritical: the limit of the expected charges is
a strictly positive vector strictly decreased by `M_Q`. -/
theorem isSubcriticalLaw_of_tendsto_expectedCharge {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {P : ι → G.ProdFun} (hP : Tendsto P l (𝓝 Q))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {L : V → ℝ}
    (hL : Tendsto (fun t => G.expectedCharge γ (P t)) l (𝓝 L)) :
    G.IsSubcriticalLaw Q := by
  have hM : Tendsto (fun t => G.meanMatrix (P t)) l (𝓝 (G.meanMatrix Q)) :=
    (continuous_meanMatrix.tendsto Q).comp hP
  have hd : ∀ T, Tendsto (fun t => G.chargePerNode γ (P t) T) l (𝓝 (G.chargePerNode γ Q T)) :=
    fun T => by
      simp only [chargePerNode_apply]
      exact tendsto_finsetSum _ fun q _ =>
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP T) q).mul_const _
  have hfixL : ∀ T, L T = G.chargePerNode γ Q T + (G.meanMatrix Q *ᵥ L) T := fun T => by
    have h1 := tendsto_pi_nhds.1 hL T
    have h2 : Tendsto (fun t => G.chargePerNode γ (P t) T +
        (G.meanMatrix (P t) *ᵥ G.expectedCharge γ (P t)) T) l
        (𝓝 (G.chargePerNode γ Q T + (G.meanMatrix Q *ᵥ L) T)) := by
      refine (hd T).add ?_
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun S _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM T) S).mul
        (tendsto_pi_nhds.1 hL S)
    refine tendsto_nhds_unique h1 (h2.congr' (hsafe.mono fun t ht => ?_))
    have := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2 γ) T
    rw [Pi.add_apply] at this
    exact this.symm
  have hL0 : ∀ T, 0 ≤ L T := fun T => ge_of_tendsto (tendsto_pi_nhds.1 hL T)
    (hsafe.mono fun _ h => (ChargedChartBijection.expectedCharge_pos hγ h.1 h.2 T).le)
  have hdpos : ∀ T, 0 < G.chargePerNode γ Q T := fun T => by
    rw [chargePerNode_apply]
    obtain ⟨q, hq⟩ : ∃ q : G.Production T, 0 < Q T q := by
      by_contra hall
      push Not at hall
      have h1 := hQp.2 T
      have : ∑ q : G.Production T, Q T q ≤ 0 := Finset.sum_nonpos fun q _ => hall q
      linarith
    exact lt_of_lt_of_le (mul_pos hq (hγ T q)) (Finset.single_le_sum (f := fun q =>
      Q T q * γ T q) (fun q _ => mul_nonneg (hQp.1 T q) (hγ T q).le) (Finset.mem_univ q))
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isSubcriticalLaw_of_isEmpty G Q
  refine (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt (G.meanMatrix_nonneg hQp.1)).2
    ⟨L, fun T => ?_, fun T => ?_⟩
  · rw [hfixL T]
    exact add_pos_of_pos_of_nonneg (hdpos T) (Finset.sum_nonneg fun S _ =>
      mul_nonneg (G.meanMatrix_nonneg hQp.1 T S) (hL0 S))
  · linarith [hfixL T, hdpos T]

/-- **The size tilt of every safe law ends on the wall**, on either arm. On an admissible grammar
with start rule `s`, let `P` be proper, strictly positive and subcritical with a finite radius of
convergence `x_P` of the size transform from `s`. Every limit point, as `x ↑ x_P`, of the read-off
share vectors of the size tilts is a closed share vector whose support is not productive on the
skeleton chosen by the cut flag, and every limit point of the tilt rows is a proper table of
spectral radius one. -/
theorem cutIf_sizeTilt_wall_limit_points {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) :
    (∀ mbar : G.ProdFun, MapClusterPt mbar (𝓝[<] (G.sizeWall P s).toReal)
        (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) →
      ∃ hcl : G.IsClosedShare mbar,
        ¬ ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hcl.2.isKeptSet_supportMask)).Productive) ∧
    ∀ Q : G.ProdFun, MapClusterPt Q (𝓝[<] (G.sizeWall P s).toReal)
        (fun x => G.sizeTiltRows P x) →
      G.IsProperLaw Q ∧ (G.meanMatrix Q).realRadius = 1 := by
  have hprod := hadm.productive
  have : Nonempty V := ⟨s⟩
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hsafeG : ∀ᶠ x in 𝓝[<] xP, G.IsProperLaw (G.sizeTiltRows P x) ∧
      G.IsPositiveLaw (G.sizeTiltRows P x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows P x) := by
    filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
    obtain ⟨h1, h2, h3, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s hprod
      hadm.preconditioned P hP.1 hP.2.1 hP.2.2 x hx.1
      (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2)
    exact ⟨h1, h2, h3⟩
  have hsafeH : ∀ᶠ x in 𝓝[<] xP, (G.cutIf cut).IsProperLaw (G.sizeTiltRows P x) ∧
      (G.cutIf cut).IsPositiveLaw (G.sizeTiltRows P x) ∧
      (G.cutIf cut).IsSubcriticalLaw (G.sizeTiltRows P x) :=
    hsafeG.mono fun _ h => ⟨h.1, h.2.1, isSubcriticalLaw_cutIf G cut h.1.1 h.2.2⟩
  have hcont : Continuous fun Q : G.ProdFun => (G.meanMatrix Q).realRadius :=
    Matrix.continuous_toReal_spectralRadius_real.comp continuous_meanMatrix
  -- the limit points of the rows
  have hrows : ∀ Q : G.ProdFun, MapClusterPt Q (𝓝[<] xP) (fun x => G.sizeTiltRows P x) →
      G.IsProperLaw Q ∧ (G.meanMatrix Q).realRadius = 1 := by
    intro Q hQ
    have hQp : G.IsProperLaw Q :=
      isClosed_setOf_isProperLaw.mem_of_mapClusterPt hQ (hsafeG.mono fun _ h => h.1)
    have hle : (G.meanMatrix Q).realRadius ≤ 1 :=
      (isClosed_le hcont continuous_const).mem_of_mapClusterPt hQ
        (hsafeG.mono fun _ h => ((Matrix.realRadius_lt_one_iff _).2 h.2.2).le)
    refine ⟨hQp, le_antisymm hle (not_lt.1 fun hlt => ?_)⟩
    obtain ⟨U, hU, hUQ⟩ := mapClusterPt_iff_ultrafilter.1 hQ
    have hsub := (Matrix.realRadius_lt_one_iff _).1 hlt
    have hdQ : G.chargePerNode G.unitCharge Q = fun _ => 1 := funext fun T => by
      rw [chargePerNode_apply]
      simp only [unitCharge, mul_one]
      exact hQp.2 T
    have hlim : Tendsto (fun x => G.expectedCharge G.unitCharge (G.sizeTiltRows P x) s)
        (U : Filter ℝ) (𝓝 (G.expectedCharge G.unitCharge Q s)) := by
      have hM := (continuous_meanMatrix.tendsto Q).comp hUQ
      have hN := Matrix.tendsto_neumannSolve (fun _ => (1 : ℝ))
        ((Matrix.spectralRadius_lt_one_iff_summable_pow_apply
          (G.meanMatrix_nonneg hQp.1)).1 hsub)
        ((hsafeG.filter_mono hU).mono fun _ h =>
          (Matrix.spectralRadius_lt_one_iff_summable_pow_apply
            (G.meanMatrix_nonneg h.1.1)).1 h.2.2) hM
      have hN' := tendsto_pi_nhds.1 hN s
      rw [expectedCharge, hdQ]
      refine hN'.congr' ((hsafeG.filter_mono hU).mono fun x h => ?_)
      have hd : G.chargePerNode G.unitCharge (G.sizeTiltRows P x) = fun _ => 1 := funext fun T => by
        rw [chargePerNode_apply]
        simp only [unitCharge, mul_one]
        exact h.1.2 T
      simp only [expectedCharge, hd]
    exact not_tendsto_atTop_of_tendsto_nhds hlim
      ((tendsto_expectedCharge_unitCharge_sizeTiltRows_atTop hprod hadm.preconditioned
        hP hinf).mono_left hU)
  refine ⟨fun mbar hm => ?_, hrows⟩
  have hcl : G.IsClosedShare mbar :=
    isClosedShare_of_mapClusterPt_chartInv (G := G.cutIf cut)
      hadm.charge_pos hsafeH hm
  refine ⟨hcl, fun hface => ?_⟩
  -- a productive face would keep the expected charges bounded
  obtain ⟨U, hU, hUm⟩ := mapClusterPt_iff_ultrafilter.1 hm
  obtain ⟨Q, -, hUQ⟩ := (isCompact_setOf_isProperLaw).ultrafilter_le_nhds
    (U.map (fun x => G.sizeTiltRows P x)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact (hsafeG.filter_mono hU).mono fun _ h => h.1)
  rw [Ultrafilter.coe_map] at hUQ
  have hQrows := hrows Q (mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hUQ⟩)
  have hQp : G.IsProperLaw Q := hQrows.1
  have hHprod : (G.cutIf cut).Productive := cutIf_productive G cut hprod
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  set S := {m : G.ProdFun | (G.cutIf cut).IsGatedClosedShare m} with hSdef
  have hmS : ∀ᶠ x in (U : Filter ℝ), (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) ∈ S := by
    filter_upwards [hsafeH.filter_mono hU] with x h
    have hsv := ChargedChartBijection.isShareVector_chartInv hγ h.1 h.2.1 h.2.2
    have huniv : (G.cutIf cut).supportMask ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) =
        fun _ => Finset.univ := funext fun R => Finset.eq_univ_of_forall fun p =>
      ((G.cutIf cut).mem_supportMask _ p).2 (hsv.1 R p)
    have hmp : (G.cutIf cut).MaskProductive
        ((G.cutIf cut).supportMask ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x))) := by
      rw [huniv]
      exact productive_maskSub_univ hHprod
    exact ⟨hsv.isClosedShare.1, hsv.isClosedShare.2,
      fun R => (G.cutIf cut).isProductive_maskSub_of_isMaskProductive _ (hmp R)⟩
  have hΓlim : Tendsto (fun x => (G.cutIf cut).expectedCharge γ (G.sizeTiltRows P x))
      (U : Filter ℝ) (𝓝 ((G.cutIf cut).chargedLfp γ mbar)) := by
    have hc := (continuousOn_chargedLfp_closedFace (G.cutIf cut) γ hγ) mbar
      ⟨hcl.1, hcl.2, hface⟩
    have h := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUm, hmS⟩)
    refine h.congr' ((hsafeH.filter_mono hU).mono fun x hx => ?_)
    exact CrossAgreement.chargedLfp_chartInv hHprod hγ hx.1 hx.2.1 hx.2.2
  have hHsub := isSubcriticalLaw_of_tendsto_expectedCharge (G := G.cutIf cut) hγ
    (Q := Q) hQp (l := (U : Filter ℝ)) (P := fun x => G.sizeTiltRows P x) hUQ
    ((hsafeH.filter_mono hU).mono fun _ h => ⟨h.1, h.2.2⟩) hΓlim
  have h1 : ((G.cutIf cut).meanMatrix Q).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 hHsub
  rw [realRadius_meanMatrix_cutIf cut hQp.1, hQrows.2] at h1
  exact lt_irrefl _ h1

end Wall

end Skeleton

end PricedGrammars
