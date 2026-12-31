/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChargeReadoutRecharge
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Solver.EmphasisSensitivity

/-!
# The Fisher information of the derivation law in emphasis coordinates

Fix an admissible grammar with charge `γ` and a share vector `m`, on either arm (the grammar itself,
or its cut skeleton). An emphasis `h` re-charges the priced skeleton by `γ̃ = γ·e^h` (the
`Recharge.rechargedCharge`), and the drawn rows are `P = χ_{γ̃}(m)`. Write `D_h` for the chart
differential in emphasis coordinates, the matrix whose column at a production `b` is the
derivative of the drawn rows along the coordinate direction of `b`, and `F_out` for the output
Fisher information `v_s(R)/P(p|R)`. This file shows:

* the score in the emphasis of a complete derivation is the additive statistic
  `Σ_a cnt_τ(a)·D_h(a, ·)/P(a)`, and the Fisher information in emphasis coordinates (the second
  moment of the score under the law at `(γ̃, m)`) is `D_hᵀ·F_out·D_h`;
* its kernel is exactly `{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, with `γ^m_dir` the candidate charge at shares
  `m` (the tangent of the cone of charges pricing the law at `m`), one dimension per rule;
* its rank is `Σ_R (n_R − 1)`, and the columns of `D_h` span the same space as those of the chart
  differential in local share coordinates, a space in which every direction sums to zero on every
  rule.

## Main results

* `EmphasisFisher.sum_fderiv_drawnChart_rechargedCharge` — every direction of the drawn rows in
  the emphasis sums to zero on every rule.
* `EmphasisFisher.fderiv_shareLogLik_rechargedCharge` — the score in the emphasis is an additive
  statistic of the derivation.
* `EmphasisFisher.integral_fderiv_shareLogLik_mul` — the second moments of the score are
  `Σ_a v_s(R_a)·dP(a)·dP'(a)/P(a)`.
* `EmphasisFisher.emphasisFisher_eq_transpose_mul` — the Fisher information in emphasis
  coordinates is `D_hᵀ·F_out·D_h`.
* `EmphasisFisher.setOf_emphasisFisher_mulVec_eq_zero`, `EmphasisFisher.finrank_ker_emphasisFisher`
  — its kernel is `{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, of dimension the number of rules reachable from the
  start (through `EmphasisFisher.emphasisFisher_mulVec_eq_zero_iff` and
  `EmphasisFisher.fderiv_drawnChart_mulVec_eq_zero_iff`).
* `EmphasisFisher.rank_emphasisFisher` — its rank is `Σ_R (n_R − 1)` over the reachable rules.
* `EmphasisFisher.range_fderiv_drawnChart_eq_range_chartCoordJacobian` — the columns of `D_h` span
  the same space as those of the chart differential in local share coordinates.

## Modeling decisions

* **Flat production coordinates.** An emphasis is unconstrained, so the coordinates are all the
  productions (no simplex chart); a partial derivative is Mathlib's derivative along the coordinate
  direction `prodBasis`.
* **The moments come from the linear moment system.** The score statistic is centred on every
  rule, so its second moments are the tree-law visitation paired with the per-rule covariance
  source, as for the shares.
* **The kernel is read off the emphasis calculus.** The output Fisher information is
  positive definite, so the kernel of the Fisher information is the kernel of `D_h`, which is the
  description of the law-fixing emphasis directions.

## Scope

Only the model at a fixed charge, emphasis and share vector is described: no estimator appears,
and no emphasis is installed as a probability move. Reachability enters only through
preconditioning (every rule is reachable from the start of an admissible grammar).

## Tags

emphasis, Fisher information, score, kernel, rank, candidate charge
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace EmphasisFisher

open Skeleton Recharge

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable [DecidableEq V]

/-- **Every direction of the drawn rows in the emphasis sums to zero on every rule**: at an
admissible grammar with charge `γ` and a share vector `m`, on either arm, the drawn rows at
`(γ·e^{h'}, m)` stay proper as `h'` moves. -/
theorem sum_fderiv_drawnChart_rechargedCharge {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (h dh : G.ProdFun) (R : V) :
    ∑ p : G.Production R,
      fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh R p = 0 := by
  have hΦ : DifferentiableAt ℝ
      (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h :=
    EmphasisSensitivity.differentiableAt_emphasisChart (G := G.cutIf cut)
      (G.cutIf_productive cut hadm.productive)
      hadm.charge_pos hm.1 h
  have hev : ∀ᶠ h' in 𝓝 h, ∀ R,
      ∑ p : G.Production R, G.drawnChart cut (rechargedCharge γ h') m R p = (fun _ => (1 : ℝ)) R :=
    Eventually.of_forall fun h' R =>
      (drawnChart_safe (isAdmissibleGrammar_rechargedCharge hadm h') cut hm).1.2 R
  exact sum_fderiv_apply_eq_zero hΦ hev dh R

/-- **The score in the emphasis is an additive statistic**: at an admissible grammar with charge `γ`
and a share vector `m`, on either arm, the derivative along `dh` of the log-likelihood of a
derivation `τ` under the drawn rows at `(γ·e^{h'}, m)` is `Σ_a cnt_τ(a)·dP(a)/P(a)`, with `P` the
drawn rows at the emphasis `h` and `dP` their derivative along `dh` there. -/
theorem fderiv_shareLogLik_rechargedCharge {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (h dh : G.ProdFun) {R : V} (τ : G.Derivation R) :
    fderiv ℝ (fun h' : G.ProdFun => G.shareLogLik cut (rechargedCharge γ h') m τ) h dh =
      τ.pathStat fun T p =>
        fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh T p /
          G.drawnChart cut (rechargedCharge γ h) m T p := by
  classical
  have hΦd : DifferentiableAt ℝ
      (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h :=
    EmphasisSensitivity.differentiableAt_emphasisChart (G := G.cutIf cut)
      (G.cutIf_productive cut hadm.productive)
      hadm.charge_pos hm.1 h
  have hQpos := (drawnChart_safe (isAdmissibleGrammar_rechargedCharge hadm h) cut hm).2.1
  have hll : (fun h' : G.ProdFun => G.shareLogLik cut (rechargedCharge γ h') m τ) = fun h' =>
      ∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ) *
        Real.log (G.drawnChart cut (rechargedCharge γ h') m a.1 a.2) := by
    funext h'
    rw [shareLogLik_eq, logLik_eq, pathStat_eq_sum_useCount]
  have hcomp : ∀ a : Σ T : V, G.Production T, HasFDerivAt
      (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m a.1 a.2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
          (fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h))) h :=
    fun a => hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hΦd.hasFDerivAt a.1) a.2
  have hlog : ∀ a : Σ T : V, G.Production T, HasFDerivAt
      (fun h' : G.ProdFun => (τ.useCount a : ℝ) *
        Real.log (G.drawnChart cut (rechargedCharge γ h') m a.1 a.2))
      ((τ.useCount a : ℝ) • ((G.drawnChart cut (rechargedCharge γ h) m a.1 a.2)⁻¹ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
            (fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h)))))
      h := fun a => ((hcomp a).log (hQpos a.1 a.2).ne').const_mul _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hlog a
  rw [hll, hsum.fderiv, pathStat_eq_sum_useCount]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_eq_inv_mul]

/-- **The second moments of the score in the emphasis**: at an admissible grammar with charge `γ`
and a share vector `m`, on either arm, for two emphasis directions `dh`, `dh'` with derivatives
`dP`, `dP'` of the drawn rows `P` at the emphasis `h`, and `v_s` the tree-law visitation of `P`,
`𝔼[ℓ̇_{dh}·ℓ̇_{dh'}] = Σ_a v_s(R_a)·dP(a)·dP'(a)/P(a)` under the law at `(γ·e^h, m)` from `s`. -/
theorem integral_fderiv_shareLogLik_mul {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (h dh dh' : G.ProdFun) :
    ∫ τ, fderiv ℝ (fun h' : G.ProdFun => G.shareLogLik cut (rechargedCharge γ h') m τ) h dh *
        fderiv ℝ (fun h' : G.ProdFun => G.shareLogLik cut (rechargedCharge γ h') m τ) h dh'
        ∂G.shareLaw cut (rechargedCharge γ h) m s =
      ∑ a : Σ R : V, G.Production R, G.drawnTreeLawVisitation cut (rechargedCharge γ h) m s a.1 *
        (fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh a.1 a.2 *
          fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh' a.1 a.2 /
          G.drawnChart cut (rechargedCharge γ h) m a.1 a.2) := by
  have hadm' := isAdmissibleGrammar_rechargedCharge hadm h
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm' cut hm
  set Q := G.drawnChart cut (rechargedCharge γ h) m with hQdef
  set dP := fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh
    with hdP
  set dP' := fderiv ℝ (fun h' : G.ProdFun => G.drawnChart cut (rechargedCharge γ h') m) h dh'
    with hdP'
  set gb : G.ProdFun := fun T p => dP T p / Q T p with hgb
  set gc : G.ProdFun := fun T p => dP' T p / Q T p with hgc
  have hcen : ∀ (X : G.ProdFun), (∀ R, ∑ p : G.Production R, X R p = 0) → ∀ R,
      G.pricedAvg Q R (fun p => X R p / Q R p) = 0 := by
    intro X hX R
    rw [pricedAvg_apply, ← hX R]
    exact Finset.sum_congr rfl fun p _ => mul_div_cancel₀ _ (hpos R p).ne'
  have hsb : ∀ R, ∑ p : G.Production R, dP R p = 0 :=
    sum_fderiv_drawnChart_rechargedCharge hadm cut hm h dh
  have hsc : ∀ R, ∑ p : G.Production R, dP' R p = 0 :=
    sum_fderiv_drawnChart_rechargedCharge hadm cut hm h dh'
  have hb0 : G.statMean Q hQ gb = 0 := statMean_eq_zero_of_pricedAvg hQ hsub (hcen dP hsb)
  have hc0 : G.statMean Q hQ gc = 0 := statMean_eq_zero_of_pricedAvg hQ hsub (hcen dP' hsc)
  have hcov := covariance_pathStat_eq_sum_treeLawVisitation hQ hsub gb gc s
  have hmb : ∫ τ, τ.pathStat gb ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, hb0]; rfl
  have hmc : ∫ τ, τ.pathStat gc ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, hc0]; rfl
  rw [covariance, hmb, hmc, hb0, hc0] at hcov
  simp only [sub_zero] at hcov
  rw [G.shareLaw_of_isProperLaw cut _ m s hQ]
  simp only [fderiv_shareLogLik_rechargedCharge hadm cut hm h]
  rw [hcov, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hsrc : G.covSource Q gb gc 0 0 R = ∑ p, dP R p * dP' R p / Q R p := by
    have e1 := hcen dP hsb R
    have e2 := hcen dP' hsc R
    rw [pricedAvg_apply] at e1 e2
    simp only [covSource, prodCharge, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e1, e2, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hq := (hpos R p).ne'
    simp only [hgb, hgc]
    field_simp
  rw [hsrc, Finset.mul_sum, drawnTreeLawVisitation_eq]

open Classical in
/-- **The Fisher information in emphasis coordinates is the pullback of the output Fisher
information**: at an admissible grammar with charge `γ`, on either arm, at an emphasis `h` and a
share vector `m`, the second moment `F` of the score in the emphasis under the law at
`(γ̃, m)` from `s` (`γ̃ = γ·e^h`) is `D_hᵀ·F_out·D_h`, with `D_h` the chart differential in
emphasis coordinates and `F_out` the output Fisher information. Decidability is classical. -/
theorem emphasisFisher_eq_transpose_mul {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m) :
    (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s) =
        (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2)ᵀ *
            G.outputFisher cut (Recharge.rechargedCharge γ h) m s *
          (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) := by
  ext b c
  rw [Matrix.of_apply, integral_fderiv_shareLogLik_mul hadm cut hm h, outputFisher_eq,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [Matrix.of_apply]
  ring

open Classical in
/-- **The Fisher information in emphasis coordinates and the chart differential have one kernel**:
at an admissible grammar, on either arm, at an emphasis `h` and a share vector `m`, a direction is
killed by the Fisher information exactly when it is killed by the chart differential `D_h` (the
output Fisher information is positive definite). -/
theorem emphasisFisher_mulVec_eq_zero_iff {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m)
    (v : (Σ R : V, G.Production R) → ℝ) :
    (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s) *ᵥ v = 0 ↔
      (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v = 0 := by
  have hadm' := isAdmissibleGrammar_rechargedCharge hadm h
  have h1 := emphasisFisher_eq_transpose_mul hadm cut h m hm
  have hFo : (G.outputFisher cut (Recharge.rechargedCharge γ h) m s).PosDef := by
    rw [outputFisher_eq]
    exact Matrix.posDef_diagonal_iff.2 fun a => div_pos (drawnTreeLawVisitation_pos hadm' cut hm
        a.1)
      ((drawnChart_safe hadm' cut hm).2.1 a.1 a.2)
  constructor
  · intro hv
    by_contra hne
    have hq : v ⬝ᵥ ((Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s) *ᵥ v) =
        ((Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v) ⬝ᵥ
          (G.outputFisher cut (Recharge.rechargedCharge γ h) m s *ᵥ
            ((Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v)) := by
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hpos := hFo.dotProduct_mulVec_pos hne
    rw [star_trivial, ← hq, hv, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  · intro hv
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      Matrix.mulVec_zero]

open Classical in
/-- **The kernel of the chart differential in emphasis coordinates**: at an admissible grammar, on
either arm, at an emphasis `h` and a share vector `m`, the chart differential `D_h` kills a
direction exactly when it is `γ^m_dir/γ̃` for some `dir ∈ ℝ^V`, with `γ̃ = γ·e^h`, `P` the drawn
rows at `(γ̃, m)` and `γ^m_dir(p) = m_p·dir(R)/(n_R·P(p|R)) − Σ_S c_p(S)·dir(S)` (the law-fixing
emphasis directions). -/
theorem fderiv_drawnChart_mulVec_eq_zero_iff {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m)
    (v : (Σ R : V, G.Production R) → ℝ) :
    (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v = 0 ↔
      ∃ E : V → ℝ, (Sigma.uncurry fun R p =>
        (m R p * E R / ((G.n R : ℝ) * G.drawnChart cut (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, ((G.cutIf cut).mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p) = v := by
  have hGp : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  set Φ' := fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
    with hΦ'
  have hDv : (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v = fun a => Φ' (Sigma.curry v) a.1 a.2 := by
    funext a
    rw [sigmaCurry_eq_sum_prodBasis v, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hiff := EmphasisSensitivity.fderiv_emphasisChart_eq_zero_iff
    (G := G.cutIf cut) hGp hadm.charge_pos hm.1 h (Sigma.curry v)
  rw [hDv]
  constructor
  · intro hv
    have h0 : Φ' (Sigma.curry v) = 0 := by
      funext R p
      exact congrFun hv ⟨R, p⟩
    obtain ⟨E, hE⟩ := hiff.1 h0
    refine ⟨E, ?_⟩
    funext a
    exact congrFun (congrFun hE a.1) a.2
  · rintro ⟨E, hE⟩
    have h0 : Φ' (Sigma.curry v) = 0 :=
      hiff.2 ⟨E, by funext R p; exact congrFun hE ⟨R, p⟩⟩
    funext a
    exact congrFun (congrFun h0 a.1) a.2

open Classical in
/-- **The kernel of the Fisher information in emphasis coordinates** is exactly
`{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, with `γ̃ = γ·e^h`, `P` the drawn rows at `(γ̃, m)` and
`γ^m_dir(p) = m_p·dir(R)/(n_R·P(p|R)) − Σ_S c_p(S)·dir(S)` the candidate charge at shares `m` (at an
admissible grammar, on either arm, at an emphasis `h` and a share vector `m`). -/
theorem setOf_emphasisFisher_mulVec_eq_zero {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m) :
    {v : (Σ R : V, G.Production R) → ℝ | (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s) *ᵥ v = 0} =
      Set.range (fun E : V → ℝ => (Sigma.uncurry fun R p =>
        (m R p * E R / ((G.n R : ℝ) * G.drawnChart cut (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, ((G.cutIf cut).mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [emphasisFisher_mulVec_eq_zero_iff hadm cut h m hm, fderiv_drawnChart_mulVec_eq_zero_iff hadm
      cut h m hm]

open Classical in
/-- **The kernel of the Fisher information in emphasis coordinates has one dimension per rule
reachable from the start** (at an admissible grammar, on either arm, at an emphasis `h` and a
share vector `m`). -/
theorem finrank_ker_emphasisFisher {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R =>
        ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s))) =
      (Finset.univ.filter fun R : V => G.Reach s R).card := by
  have hGp : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  have hγt : G.IsPositiveCharge (rechargedCharge γ h) :=
    rechargedCharge_pos (fun R p => hadm.charge_pos R p) h
  let L : (V → ℝ) →ₗ[ℝ] ((Σ R : V, G.Production R) → ℝ) :=
    { toFun := fun E => (Sigma.uncurry fun R p =>
        (m R p * E R / ((G.n R : ℝ) * G.drawnChart cut (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, ((G.cutIf cut).mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p)
      map_add' := fun E E' => by
        funext a
        simp only [Sigma.uncurry, Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib]
        ring
      map_smul' := fun c E => by
        funext a
        simp only [Sigma.uncurry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_div_assoc', mul_sub, mul_div_assoc']
        congr 2
        · ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring }
  have hLinj : Function.Injective L := by
    intro E E' hEE
    apply EmphasisSensitivity.shareCandidateCharge_injective (G := G.cutIf cut) hGp
      hγt hm.1
    funext R p
    have h2 := congrFun hEE ⟨R, p⟩
    exact (div_left_inj' (hγt R p).ne').mp h2
  have hkerF : LinearMap.ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s)) = LinearMap.range L := by
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, LinearMap.mem_range,
      emphasisFisher_mulVec_eq_zero_iff hadm cut h m hm, fderiv_drawnChart_mulVec_eq_zero_iff hadm
          cut h m hm]
    rfl
  have hreach : (Finset.univ.filter fun R : V => G.Reach s R) = Finset.univ :=
    Finset.filter_true_of_mem fun R _ => hadm.preconditioned R
  rw [hkerF, LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card, hreach,
    Finset.card_univ]

open Classical in
/-- **The rank of the Fisher information in emphasis coordinates is `Σ_R (n_R − 1)`** over the
rules reachable from the start (at an admissible grammar, on either arm, at an emphasis `h` and a
share vector `m`). -/
theorem rank_emphasisFisher {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m) :
    (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s).rank =
      ∑ R ∈ Finset.univ.filter (fun R : V => G.Reach s R), (G.n R - 1) := by
  have hreach : (Finset.univ.filter fun R : V => G.Reach s R) = Finset.univ :=
    Finset.filter_true_of_mem fun R _ => hadm.preconditioned R
  have hker := finrank_ker_emphasisFisher hadm cut h m hm
  rw [hreach, Finset.card_univ] at hker
  have hcardSig : Module.finrank ℝ ((Σ R : V, G.Production R) → ℝ) = ∑ R : V, G.n R := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    rfl
  have hn1 : ∀ R : V, 1 ≤ G.n R := fun R => Nat.one_le_iff_ne_zero.2 (G.n_ne_zero R)
  have hsumn : ∑ R : V, (G.n R - 1) + Fintype.card V = ∑ R : V, G.n R := by
    rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => Nat.sub_add_cancel (hn1 R)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V,
      G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s))
  rw [hker, hcardSig, Matrix.toLin'_apply'] at hrn
  rw [Matrix.rank, hreach]
  omega

open Classical in
/-- **The chart differentials in emphasis and in share coordinates span one space**: at an
admissible grammar, on either arm, at an emphasis `h` and a share vector `m`, the columns of the
chart differential `D_h` in emphasis coordinates span the same space as those of the chart
differential in local share coordinates at `(γ̃, m)`, with `γ̃ = γ·e^h`. Every direction in it sums
to zero on every rule (`sum_fderiv_drawnChart_rechargedCharge`). -/
theorem range_fderiv_drawnChart_eq_range_chartCoordJacobian {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun) (hm : G.IsShareVector m) :
    LinearMap.range (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2)) =
      LinearMap.range (Matrix.toLin'
        (G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m)) := by
  have hadm' := isAdmissibleGrammar_rechargedCharge hadm h
  have hreach : (Finset.univ.filter fun R : V => G.Reach s R) = Finset.univ :=
    Finset.filter_true_of_mem fun R _ => hadm.preconditioned R
  have hcardSig : Module.finrank ℝ ((Σ R : V, G.Production R) → ℝ) = ∑ R : V, G.n R := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    rfl
  have hkerFD : LinearMap.ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2)) =
      LinearMap.ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R => ∫ τ,
        fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis a) *
          fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
            (G.prodBasis b)
        ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s)) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply,
      emphasisFisher_mulVec_eq_zero_iff hadm cut h m hm]
  have hkerD : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V,
      G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2))) = Fintype.card V := by
    rw [hkerFD, finrank_ker_emphasisFisher hadm cut h m hm, hreach, Finset.card_univ]
  -- the space of directions summing to zero on every rule
  let rowSum : ((Σ R : V, G.Production R) → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v R => ∑ p : G.Production R, v ⟨R, p⟩
      map_add' := fun v v' => by
        funext R
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext R
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hsurj : LinearMap.range rowSum = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    refine ⟨fun a => u a.1 / (G.n a.1 : ℝ), ?_⟩
    funext R
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    change ∑ p : G.Production R, u R / (G.n R : ℝ) = u R
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (G.n R : ℝ) * (u R / (G.n R : ℝ)) = u R
    field_simp
  have hfinS : Module.finrank ℝ (LinearMap.ker rowSum) + Fintype.card V = ∑ R : V, G.n R := by
    have hrn := LinearMap.finrank_range_add_finrank_ker rowSum
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, hcardSig] at hrn
    omega
  have hDS : LinearMap.range (Matrix.toLin' (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2)) ≤ LinearMap.ker rowSum := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext R
    have hDv : (Matrix.of fun a b : Σ R : V, G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2) *ᵥ v = fun a =>
        fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
          (Sigma.curry v) a.1 a.2 := by
      funext a
      rw [sigmaCurry_eq_sum_prodBasis v, map_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hDv]
    exact sum_fderiv_drawnChart_rechargedCharge hadm cut hm h (Sigma.curry v) R
  have hCS : LinearMap.range (Matrix.toLin'
      (G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m)) ≤ LinearMap.ker rowSum := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext R
    change ∑ p : G.Production R, ∑ b, G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m
      ⟨R, p⟩ b * w b = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul, sum_chartCoordJacobian hadm' cut hm R b, zero_mul]
  have hfinD : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (Matrix.of fun a b : Σ R : V,
      G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2))) + Fintype.card V =
      ∑ R : V, G.n R := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Matrix.of fun a b : Σ R : V,
        G.Production R =>
            fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
              (G.prodBasis b) a.1 a.2))
    rw [hkerD, hcardSig] at hrn
    exact hrn
  have hfinC : ∑ R : V, G.n R ≤
      Module.finrank ℝ (LinearMap.range (Matrix.toLin'
        (G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m))) + Fintype.card V := by
    have hpivot : Fintype.card {a : Σ R : V, G.Production R // G.IsPivot a.2} ≤
        Fintype.card V := by
      refine Fintype.card_le_of_injective (fun a => a.1.1) ?_
      intro a b hab
      obtain ⟨⟨R, p⟩, hp⟩ := a
      obtain ⟨⟨R', p'⟩, hp'⟩ := b
      simp only at hab
      subst hab
      have hpp : p = p' := by
        exact hp.trans hp'.symm
      subst hpp
      rfl
    have hinj : Function.Injective (Matrix.toLin'
        (G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m)) := by
      rw [Matrix.toLin'_apply']
      exact injective_chartCoordJacobian hadm' cut hm
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
    have hc : Fintype.card G.CoordIdx =
        Fintype.card {a : Σ R : V, G.Production R // ¬ G.IsPivot a.2} :=
      Fintype.card_congr (Equiv.refl _)
    have hcompl := Fintype.card_subtype_compl (fun a : Σ R : V, G.Production R => G.IsPivot a.2)
    have hSig : Fintype.card (Σ R : V, G.Production R) = ∑ R : V, G.n R := by
      rw [Fintype.card_sigma]
      rfl
    have hle : Fintype.card {a : Σ R : V, G.Production R // G.IsPivot a.2} ≤
        Fintype.card (Σ R : V, G.Production R) := Fintype.card_subtype_le _
    omega
  rw [Submodule.eq_of_le_of_finrank_le hDS (by omega),
    Submodule.eq_of_le_of_finrank_le hCS (by omega)]

end EmphasisFisher

end PricedGrammars
