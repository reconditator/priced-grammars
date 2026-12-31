/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.WitnessPivotCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.Classical.Calculus.MatrixEntries
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Estimation.PivotChartJacobian
import PricedGrammars.Estimation.PivotJacobianFactors
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The Jacobian determinants of the expected uses and of the composite in pivot coordinates

Fix a choice of pivots `piv` on a skeleton and a start rule `s`. In pivot coordinates the expected
uses `t(p) = Gr_Q(s, R)·Q(p|R)` of rows `Q` (`Gr_Q(s, ·)` the tree-law visitation of `Q` from `s`)
are a map of the coordinate space to itself (`Skeleton.pivotUsesMap`), and so is their composite
with the chart (`Skeleton.pivotSharesUsesMap`). This module computes the derivative of the expected
uses at proper subcritical rows and, where the tree-law visitation vanishes at no rule, its
determinant, `det Dt = Π_R Gr_Q(s, R)^{n_R − 1} · det(I − C_piv) / det(I − M)` with
`C_piv(R, S) = c_{π_R}(S)` the reference matrix of the pivots and `M` the mean matrix of `Q`, and
shows that the composite's determinant is the product of the two. At the witness pivots of a
productive skeleton `C_piv` is nilpotent, so, where the tree-law visitation is positive at every
rule, `|det Dt| = Π_R Gr_Q(s, R)^{n_R − 1} / det(I − M)` and, at the pricing output of an admissible
grammar,
`|det D(t ∘ χ_γ)| = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · Π_R Gr_Q(s, R)^{n_R − 1} / det(I − J)`.

## Main definitions

* `Skeleton.pivotUsesJacobian` — the Jacobian matrix `D + E·(I − Mᵀ)⁻¹·S` of the expected uses in
  pivot coordinates.

## Main results

* `Skeleton.treeLawVisitation_eq_add_mulVec`, `Skeleton.treeLawVisitation_eq_inv_mulVec` — at rows
  whose mean matrix has spectral radius below one,
  `Gr_Q(s, ·) = 𝟙_s + Mᵀ·Gr_Q(s, ·) = (I − Mᵀ)⁻¹·𝟙_s`.
* `Skeleton.fderiv_pivotUsesMap_apply` — the derivative of the expected uses at proper
  subcritical rows is `Skeleton.pivotUsesJacobian`.
* `Skeleton.det_pivotUsesJacobian`, `Skeleton.pivotUsesJacDet_eq` — its determinant, at every
  choice of pivots, when the tree-law visitation vanishes at no rule.
* `Skeleton.abs_witnessUsesJacDet` — `|det Dt|` in witness-pivot coordinates at proper
  subcritical rows with positive tree-law visitation, on a productive skeleton.
* `Skeleton.pivotSharesUsesJacDet_eq_mul` — the chain rule: the composite's determinant is the
  expected uses' determinant at the pricing output times the chart's (productive skeleton,
  positive charge, share vector).
* `Skeleton.abs_witnessSharesUsesJacDet` — the closed form of the composite's `|det|` in
  witness-pivot coordinates, at an admissible grammar and a share vector.

## Modeling decisions

* `Gr_Q(s, ·)` is `Skeleton.treeLawVisitation`, the tree-law visitation; near subcritical rows it is
  the linear solve `(I − Mᵀ)⁻¹·𝟙_s`, hence differentiable in the rows. Subcriticality persists near
  proper subcritical rows because the spectral radius is continuous in the entries.
* The Jacobian matrix of the expected uses is diagonal, entry `Gr_Q(s, R)`, plus a correction
  through the tree-law visitation, `E·(I − Mᵀ)⁻¹·S`; the determinant follows from the matrix
  determinant lemma and the identity `I − Mᵀ + S·D⁻¹·E = I − C_pivᵀ`.
* The composite agrees with the expected uses after the chart near a share vector, where the
  pricing output has rows summing to one.

## Scope

The expected uses' closed form needs a nonvanishing tree-law visitation; the witness-pivot
statements need a positive one, which for the pricing output comes from admissibility (every rule
reachable from the start). At a choice of pivots other than the witness one the factor
`det(I − C_piv)` is kept and is not evaluated; `|det Dt|` and the composite's `|det|` are not
claimed to be independent of the pivots.

## Tags

pivot coordinates, Jacobian determinant, expected uses, tree-law visitation, chain rule
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Rows

variable (piv : G.PivotChoice)

/-- **The rows of pivot coordinates are affine** in the coordinates. -/
theorem pivotCoordRows_add_smul (θ w : G.PivotCoordIdx piv → ℝ) (t : ℝ) :
    G.pivotCoordRows piv (θ + t • w) =
      G.pivotCoordRows piv θ + t • (G.pivotCoordRows piv w - G.pivotCoordRows piv 0) := by
  have e : ∀ a, (θ + t • w) a = θ a + t * w a := fun a => rfl
  have e0 : ∀ a, (0 : G.PivotCoordIdx piv → ℝ) a = 0 := fun a => rfl
  funext R p
  by_cases h : G.IsPivotOf piv p
  · simp only [pivotCoordRows, dif_pos h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    classical
    rw [Finset.sum_congr rfl fun q _ => e ⟨⟨R, q.1⟩, q.2⟩,
      Finset.sum_congr rfl fun (q : {q : G.Production R // ¬ G.IsPivotOf piv q}) _ =>
        e0 ⟨⟨R, q.1⟩, q.2⟩, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const_zero]
    ring
  · simp only [pivotCoordRows, dif_neg h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [e ⟨⟨R, p⟩, h⟩, e0 ⟨⟨R, p⟩, h⟩]
    ring

/-- The rows of pivot coordinates depend differentiably on the coordinates. -/
theorem differentiable_pivotCoordRows : Differentiable ℝ (G.pivotCoordRows piv) := by
  rw [differentiable_pi]
  intro R
  rw [differentiable_pi]
  intro p
  by_cases h : G.IsPivotOf piv p
  · simp only [pivotCoordRows, dif_pos h]
    fun_prop
  · simp only [pivotCoordRows, dif_neg h]
    fun_prop

/-- The shares of pivot coordinates sum to `n_R` at every rule. -/
theorem isShareNormalized_pivotCoordShares (θ : G.PivotCoordIdx piv → ℝ) :
    G.IsShareNormalized (G.pivotCoordShares piv θ) := by
  classical
  intro R
  have hpv : G.IsPivotOf piv (piv R) := rfl
  have h := G.sum_not_isPivotOf piv hpv (G.pivotCoordShares piv θ R)
  rw [eq_sub_iff_add_eq] at h
  rw [← h, Finset.sum_congr rfl fun (q : {q : G.Production R // ¬ G.IsPivotOf piv q}) _ =>
    (show G.pivotCoordShares piv θ R q.1 = G.n R * θ ⟨⟨R, q.1⟩, q.2⟩ from dif_neg q.2),
    show G.pivotCoordShares piv θ R (piv R) = G.n R * (1 - ∑ q : {q : G.Production R //
      ¬ G.IsPivotOf piv q}, θ ⟨⟨R, q.1⟩, q.2⟩) from dif_pos hpv, ← Finset.mul_sum]
  ring

end Rows

section Visitation

variable [DecidableEq V]

/-- **The visitation equation** `Gr_Q(s, ·) = 𝟙_s + Mᵀ·Gr_Q(s, ·)` at rows whose mean matrix has
spectral radius below one. -/
theorem treeLawVisitation_eq_add_mulVec {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.treeLawVisitation Q s = Pi.single s 1 + (G.meanMatrix Q)ᵀ *ᵥ G.treeLawVisitation Q s := by
  have hρ := (Matrix.realRadius_lt_one_iff _).2 hsub
  have hsum : ∀ i j, Summable fun k => (((G.meanMatrix Q)ᵀ) ^ k) i j := fun i j => by
    simpa [← Matrix.transpose_pow] using Matrix.summable_pow_apply_of_realRadius_lt_one hρ j i
  have hfix := Matrix.neumannSolve_eq hsum (Pi.single s 1)
  rw [← G.treeLawVisitation_eq Q s] at hfix
  exact hfix

/-- **The tree-law visitation of subcritical rows is a linear solve**:
`Gr_Q(s, ·) = (I − Mᵀ)⁻¹·𝟙_s` at rows whose mean matrix has spectral radius below one. -/
theorem treeLawVisitation_eq_inv_mulVec {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.treeLawVisitation Q s = (1 - (G.meanMatrix Q)ᵀ)⁻¹ *ᵥ Pi.single s 1 := by
  have hρ := (Matrix.realRadius_lt_one_iff _).2 hsub
  have hfix := treeLawVisitation_eq_add_mulVec hsub s
  have hdet : IsUnit (1 - (G.meanMatrix Q)ᵀ).det := by
    rw [show (1 : Matrix V V ℝ) - (G.meanMatrix Q)ᵀ = (1 - G.meanMatrix Q)ᵀ by
      rw [Matrix.transpose_sub, Matrix.transpose_one], Matrix.det_transpose]
    exact Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ
  have h1 : (1 - (G.meanMatrix Q)ᵀ) *ᵥ G.treeLawVisitation Q s = Pi.single s 1 := by
    funext i
    have := congrFun hfix i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply] at this ⊢
    linarith
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

variable (piv : G.PivotChoice)

omit [DecidableEq V] in
/-- The mean matrix of the rows of pivot coordinates depends continuously on the
coordinates. -/
theorem continuous_meanMatrix_pivotCoordRows :
    Continuous fun θ : G.PivotCoordIdx piv → ℝ => G.meanMatrix (G.pivotCoordRows piv θ) := by
  have hr := (G.differentiable_pivotCoordRows piv).continuous
  refine continuous_pi fun R => continuous_pi fun S => ?_
  simp only [meanMatrix, Matrix.of_apply]
  exact continuous_finsetSum _ fun p _ =>
    ((continuous_apply p).comp ((continuous_apply R).comp hr)).mul continuous_const

/-- **Subcriticality persists near subcritical proper rows** in pivot coordinates. -/
theorem eventually_isSubcriticalLaw_pivotCoordRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    ∀ᶠ θ in 𝓝 (G.pivotCoords piv Q), G.IsSubcriticalLaw (G.pivotCoordRows piv θ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Filter.Eventually.of_forall fun θ => G.isSubcriticalLaw_of_isEmpty _
  have hc := (Matrix.continuous_spectralRadius_real.comp
    (G.continuous_meanMatrix_pivotCoordRows piv)).continuousAt (x := G.pivotCoords piv Q)
  have h0 : G.pivotCoordRows piv (G.pivotCoords piv Q) = Q :=
    G.pivotCoordRows_pivotCoords piv fun R => hQ.2 R
  have hlt : (fun θ : G.PivotCoordIdx piv → ℝ => spectralRadius ℂ
      ((G.meanMatrix (G.pivotCoordRows piv θ)).map Complex.ofReal)) (G.pivotCoords piv Q) < 1 := by
    simp only [h0]
    exact hsub
  exact hc.eventually (Iio_mem_nhds hlt)

/-- **The tree-law visitation of the rows of pivot coordinates is differentiable** at the
coordinates of proper subcritical rows. -/
theorem differentiableAt_treeLawVisitation_pivotCoordRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    DifferentiableAt ℝ (fun θ => G.treeLawVisitation (G.pivotCoordRows piv θ) s)
      (G.pivotCoords piv Q) := by
  have hev : (fun θ => G.treeLawVisitation (G.pivotCoordRows piv θ) s) =ᶠ[𝓝 (G.pivotCoords piv Q)]
      fun θ => (1 - (G.meanMatrix (G.pivotCoordRows piv θ))ᵀ)⁻¹ *ᵥ Pi.single s 1 :=
    (G.eventually_isSubcriticalLaw_pivotCoordRows piv hQ hsub).mono fun θ hθ =>
      treeLawVisitation_eq_inv_mulVec hθ s
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hr : ∀ j (p : G.Production j), Differentiable ℝ
      (fun θ : G.PivotCoordIdx piv → ℝ => G.pivotCoordRows piv θ j p) := fun j p =>
    differentiable_pi.1 (differentiable_pi.1 (G.differentiable_pivotCoordRows piv) j) p
  rw [differentiableAt_pi]
  intro i
  refine DifferentiableAt.matrix_inv_mulVec
    (A := fun θ => 1 - (G.meanMatrix (G.pivotCoordRows piv θ))ᵀ)
    (b := fun _ => Pi.single s 1) (fun k l => ?_) (fun _ => differentiableAt_const _) ?_ i
  · simp only [Matrix.sub_apply, Matrix.transpose_apply, meanMatrix, Matrix.of_apply]
    exact (differentiableAt_const _).sub
      (DifferentiableAt.fun_sum fun p _ => ((hr l p).differentiableAt).mul_const _)
  · rw [G.pivotCoordRows_pivotCoords piv fun R => hQ.2 R,
      show (1 : Matrix V V ℝ) - (G.meanMatrix Q)ᵀ = (1 - G.meanMatrix Q)ᵀ by
        rw [Matrix.transpose_sub, Matrix.transpose_one],
      Matrix.det_transpose]
    exact (Matrix.isUnit_det_one_sub_of_realRadius_lt_one
      ((Matrix.realRadius_lt_one_iff _).2 hsub)).ne_zero

/-- **The Jacobian matrix of the expected uses in pivot coordinates** at rows `Q` from a start
`s`: `D + E·(I − Mᵀ)⁻¹·S`, with `Gr_Q(s, ·)` the tree-law visitation of `Q`, `M` its mean matrix,
`D` diagonal with entry `Gr_Q(s, R)` at the coordinate of `p ∈ out(R)`, `E(p, S) = [R = S]·Q(p|R)`
and `S(S, q) = Gr_Q(s, T)·(c_q(S) − c_{π_T}(S))` for `q ∈ out(T)` (`π_T` the pivot of `T`). JUNK
VALUE: `(I − Mᵀ)⁻¹` is `0` where `I − Mᵀ` is singular. -/
noncomputable def pivotUsesJacobian (s : V) (Q : G.ProdFun) :
    Matrix (G.PivotCoordIdx piv) (G.PivotCoordIdx piv) ℝ :=
  Matrix.diagonal (fun a => G.treeLawVisitation Q s a.1.1) +
    Matrix.of (fun (a : G.PivotCoordIdx piv) (S : V) => if a.1.1 = S then Q a.1.1 a.1.2 else 0) *
      (1 - (G.meanMatrix Q)ᵀ)⁻¹ *
      Matrix.of (fun (S : V) (b : G.PivotCoordIdx piv) => G.treeLawVisitation Q s b.1.1 *
        ((G.mult b.1.1 b.1.2 S : ℝ) -
          G.mult b.1.1 (piv b.1.1) S))

/-- The expected uses in pivot coordinates are differentiable at the coordinates of proper
subcritical rows. -/
theorem differentiableAt_pivotUsesMap {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    DifferentiableAt ℝ (G.pivotUsesMap piv s) (G.pivotCoords piv Q) := by
  have hv := G.differentiableAt_treeLawVisitation_pivotCoordRows piv hQ hsub s
  have hr : ∀ j (p : G.Production j), Differentiable ℝ
      (fun θ : G.PivotCoordIdx piv → ℝ => G.pivotCoordRows piv θ j p) := fun j p =>
    differentiable_pi.1 (differentiable_pi.1 (G.differentiable_pivotCoordRows piv) j) p
  have hin : DifferentiableAt ℝ (fun θ : G.PivotCoordIdx piv → ℝ => fun R p =>
      G.treeLawVisitation (G.pivotCoordRows piv θ) s R * G.pivotCoordRows piv θ R p)
      (G.pivotCoords piv Q) := by
    rw [differentiableAt_pi]
    intro R
    rw [differentiableAt_pi]
    intro p
    exact (differentiableAt_pi.1 hv R).mul (hr R p).differentiableAt
  exact (G.differentiable_pivotCoords piv _).comp _ hin

/-- **The derivative of the expected uses in pivot coordinates** at proper subcritical rows on a
skeleton is the matrix `Skeleton.pivotUsesJacobian`. -/
theorem fderiv_pivotUsesMap_apply {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (w : G.PivotCoordIdx piv → ℝ) :
    fderiv ℝ (G.pivotUsesMap piv s) (G.pivotCoords piv Q) w =
      G.pivotUsesJacobian piv s Q *ᵥ w := by
  classical
  set θ0 := G.pivotCoords piv Q with hθ0
  have hrows0 : G.pivotCoordRows piv θ0 = Q :=
    G.pivotCoordRows_pivotCoords piv fun R => hQ.2 R
  set δ := G.pivotCoordRows piv w - G.pivotCoordRows piv 0 with hδ
  have hrl : ∀ t : ℝ, G.pivotCoordRows piv (θ0 + t • w) = Q + t • δ := fun t => by
    rw [pivotCoordRows_add_smul, hrows0]
  have hl : HasDerivAt (fun t : ℝ => θ0 + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ0
  have hvd := G.differentiableAt_treeLawVisitation_pivotCoordRows piv hQ hsub s
  set L := fderiv ℝ (fun θ => G.treeLawVisitation (G.pivotCoordRows piv θ) s) θ0 w with hL
  have hvline : HasDerivAt (fun t : ℝ => G.treeLawVisitation (Q + t • δ) s) L 0 := by
    have h := hvd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hθ0])
    simpa only [Function.comp_def, hrl] using h
  have ht : Filter.Tendsto (fun t : ℝ => θ0 + t • w) (𝓝 0) (𝓝 θ0) := by
    simpa using hl.continuousAt.tendsto
  have hevt : ∀ᶠ t in 𝓝 (0 : ℝ), G.treeLawVisitation (Q + t • δ) s =
      Pi.single s 1 + (G.meanMatrix (Q + t • δ))ᵀ *ᵥ G.treeLawVisitation (Q + t • δ) s :=
    (ht.eventually (G.eventually_isSubcriticalLaw_pivotCoordRows piv hQ hsub)).mono
      fun t htt => treeLawVisitation_eq_add_mulVec (by rwa [hrl] at htt) s
  have hM : ∀ (t : ℝ) R S, G.meanMatrix (Q + t • δ) R S =
      G.meanMatrix Q R S + t * G.meanMatrix δ R S := by
    intro t R S
    simp only [meanMatrix, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have h0 : G.treeLawVisitation (Q + (0 : ℝ) • δ) s = G.treeLawVisitation Q s := by
    rw [zero_smul, add_zero]
  have hLS : ∀ S, L S = ∑ R, (G.meanMatrix δ R S * G.treeLawVisitation Q s R +
      G.meanMatrix Q R S * L R) := by
    intro S
    have hR : HasDerivAt (fun t : ℝ => ((Pi.single s 1 + (G.meanMatrix (Q + t • δ))ᵀ *ᵥ
        G.treeLawVisitation (Q + t • δ) s : V → ℝ)) S)
          (∑ R, (G.meanMatrix δ R S * G.treeLawVisitation Q s R + G.meanMatrix Q R S * L R)) 0 := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM]
      have h :=
        (HasDerivAt.fun_sum (u := Finset.univ) fun R _ =>
        (((hasDerivAt_id (0 : ℝ)).mul_const (G.meanMatrix δ R S)).const_add
          (G.meanMatrix Q R S)).mul (hasDerivAt_pi.1 hvline R)).const_add
            ((Pi.single s 1 : V → ℝ) S)
      refine h.congr_deriv ?_
      simp only [h0, id, zero_mul, add_zero, one_mul]
    exact (hasDerivAt_pi.1 hvline S).unique
      (hR.congr_of_eventuallyEq (hevt.mono fun t htt => congrFun htt S))
  have hdet : IsUnit (1 - (G.meanMatrix Q)ᵀ).det := by
    rw [show (1 : Matrix V V ℝ) - (G.meanMatrix Q)ᵀ = (1 - G.meanMatrix Q)ᵀ by
      rw [Matrix.transpose_sub, Matrix.transpose_one], Matrix.det_transpose]
    exact Matrix.isUnit_det_one_sub_of_realRadius_lt_one ((Matrix.realRadius_lt_one_iff _).2 hsub)
  have hLsol : L = (1 - (G.meanMatrix Q)ᵀ)⁻¹ *ᵥ ((G.meanMatrix δ)ᵀ *ᵥ G.treeLawVisitation Q s) := by
    have h1 : (1 - (G.meanMatrix Q)ᵀ) *ᵥ L = (G.meanMatrix δ)ᵀ *ᵥ G.treeLawVisitation Q s := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      funext S
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hLS S, Finset.sum_add_distrib]
      ring
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hδoff : ∀ (T : V) (q : G.Production T) (h : ¬ G.IsPivotOf piv q),
      δ T q = w ⟨⟨T, q⟩, h⟩ := by
    intro T q h
    simp only [hδ, Pi.sub_apply, pivotCoordRows, dif_neg h]
    rw [show (0 : G.PivotCoordIdx piv → ℝ) ⟨⟨T, q⟩, h⟩ = 0 from rfl, sub_zero]
  have hδpiv : ∀ T : V, δ T (piv T) =
      -∑ q : {q : G.Production T // ¬ G.IsPivotOf piv q}, w ⟨⟨T, q.1⟩, q.2⟩ := by
    intro T
    have hpv : G.IsPivotOf piv (piv T) := rfl
    simp only [hδ, Pi.sub_apply, pivotCoordRows, dif_pos hpv]
    rw [Finset.sum_congr rfl fun (q : {q : G.Production T // ¬ G.IsPivotOf piv q}) _ =>
      (show (0 : G.PivotCoordIdx piv → ℝ) ⟨⟨T, q.1⟩, q.2⟩ = 0 from rfl), Finset.sum_const_zero]
    ring
  have hS' : Matrix.of (fun (S : V) (b : G.PivotCoordIdx piv) => G.treeLawVisitation Q s b.1.1 *
        ((G.mult b.1.1 b.1.2 S : ℝ) -
          G.mult b.1.1 (piv b.1.1) S)) *ᵥ w =
      (G.meanMatrix δ)ᵀ *ᵥ G.treeLawVisitation Q s := by
    funext S
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply]
    rw [G.sum_pivotCoordIdx piv]
    dsimp only
    refine Finset.sum_congr rfl fun R _ => ?_
    have hpv : G.IsPivotOf piv (piv R) := rfl
    have hsplit : ∀ f : G.Production R → ℝ, ∑ q, f q =
        ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, f q.1 + f (piv R) := by
      intro f
      rw [G.sum_not_isPivotOf piv hpv f]
      ring
    rw [show G.meanMatrix δ R S = ∑ p, δ R p * G.mult R p S from rfl, hsplit, hδpiv R,
      Finset.sum_congr rfl fun (q : {q : G.Production R // ¬ G.IsPivotOf piv q}) _ =>
        (show δ R q.1 * G.mult R q.1 S = w ⟨⟨R, q.1⟩, q.2⟩ * G.mult R q.1 S by
          rw [hδoff R q.1 q.2])]
    rw [Finset.sum_congr rfl fun (q : {q : G.Production R // ¬ G.IsPivotOf piv q}) _ =>
        (show G.treeLawVisitation Q s R * ((G.mult R q.1 S : ℝ) - G.mult R (piv R) S) *
          w ⟨⟨R, q.1⟩, q.2⟩ = G.treeLawVisitation Q s R * (w ⟨⟨R, q.1⟩, q.2⟩ * G.mult R q.1 S) -
            G.treeLawVisitation Q s R * G.mult R (piv R) S * w ⟨⟨R, q.1⟩, q.2⟩ by ring),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hUd := G.differentiableAt_pivotUsesMap piv hQ hsub s
  funext a
  have hline := hasDerivAt_pi.1
    (hUd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hθ0])) a
  have hfun : (fun t : ℝ => (G.pivotUsesMap piv s ∘ fun t => θ0 + t • w) t a) =
      fun t => G.treeLawVisitation (Q + t • δ) s a.1.1 * (Q + t • δ) a.1.1 a.1.2 := by
    funext t
    simp only [Function.comp_apply, pivotUsesMap, pivotCoords, hrl]
  rw [hfun] at hline
  have hQl : HasDerivAt (fun t : ℝ => (Q + t • δ) a.1.1 a.1.2) (δ a.1.1 a.1.2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ a.1.1 a.1.2)).const_add (Q a.1.1 a.1.2)
  rw [hline.unique ((hasDerivAt_pi.1 hvline a.1.1).mul hQl)]
  simp only [zero_smul, add_zero]
  rw [pivotUsesJacobian, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS',
    ← hLsol, Pi.add_apply, Matrix.mulVec_diagonal, hδoff a.1.1 a.1.2 a.2]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [show w ⟨⟨a.1.1, a.1.2⟩, a.2⟩ = w a from rfl]
  ring

/-- **The determinant of the expected uses' Jacobian matrix in pivot coordinates** at proper
subcritical rows whose tree-law visitation does not vanish, on a skeleton:
`Π_R Gr_Q(s, R)^{n_R − 1} · det(I − C_piv) / det(I − M)`, with `Gr_Q(s, ·)` the tree-law visitation
of the rows `Q` from `s`, `M` their mean matrix and `C_piv(R, S) = c_{π_R}(S)` the reference matrix
of the pivots. -/
theorem det_pivotUsesJacobian {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (hv : ∀ R, G.treeLawVisitation Q s R ≠ 0) :
    (G.pivotUsesJacobian piv s Q).det =
      (∏ R, G.treeLawVisitation Q s R ^ (G.n R - 1)) *
        (1 - Matrix.of fun R S => (G.mult R (piv R) S : ℝ)).det /
          (1 - G.meanMatrix Q).det := by
  classical
  set v := G.treeLawVisitation Q s with hvdef
  set d : G.PivotCoordIdx piv → ℝ := fun a => v a.1.1 with hd
  set E : Matrix (G.PivotCoordIdx piv) V ℝ :=
    Matrix.of (fun (a : G.PivotCoordIdx piv) (S : V) => if a.1.1 = S then Q a.1.1 a.1.2 else 0)
    with hE
  set Sm : Matrix V (G.PivotCoordIdx piv) ℝ :=
    Matrix.of (fun (S : V) (b : G.PivotCoordIdx piv) => v b.1.1 *
      ((G.mult b.1.1 b.1.2 S : ℝ) -
        G.mult b.1.1 (piv b.1.1) S)) with hSm
  set C : Matrix V V ℝ := Matrix.of fun R S => (G.mult R (piv R) S : ℝ) with hC
  set X := (1 - (G.meanMatrix Q)ᵀ)⁻¹ with hX
  have hρ := (Matrix.realRadius_lt_one_iff _).2 hsub
  have hT : (1 : Matrix V V ℝ) - (G.meanMatrix Q)ᵀ = (1 - G.meanMatrix Q)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  have hdet : IsUnit (1 - (G.meanMatrix Q)ᵀ).det := by
    rw [hT, Matrix.det_transpose]
    exact Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ
  have hDdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun a _ => hv _).isUnit
  have hDinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hv _)
  have key : Sm * Matrix.diagonal (fun a => (d a)⁻¹) * E = (G.meanMatrix Q)ᵀ - Cᵀ := by
    ext S T
    have hpv : G.IsPivotOf piv (piv T) := rfl
    set F : G.Production T → ℝ := fun q => v T * ((G.mult T q S : ℝ) -
      G.mult T (piv T) S) * (v T)⁻¹ * Q T q with hF
    have hlhs : (Sm * Matrix.diagonal (fun a => (d a)⁻¹) * E) S T = ∑ q, F q := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, hSm, hE, hd, Matrix.of_apply]
      rw [G.sum_pivotCoordIdx piv]
      dsimp only
      rw [Finset.sum_eq_single T]
      · have hFπ : F (piv T) = 0 := by simp [hF]
        rw [show ∑ q, F q = ∑ q, F q - F (piv T) by rw [hFπ, sub_zero],
          ← G.sum_not_isPivotOf piv hpv F]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [if_pos rfl]
      · intro R _ hR
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg hR, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ T) h
    rw [hlhs, Matrix.sub_apply, Matrix.transpose_apply, Matrix.transpose_apply, hC,
      Matrix.of_apply, show G.meanMatrix Q T S = ∑ q, Q T q * G.mult T q S from rfl]
    have hv0 := hv T
    have hF' : ∀ q, F q = Q T q * G.mult T q S - G.mult T (piv T) S * Q T q := by
      intro q
      simp only [hF]
      field_simp
    rw [Finset.sum_congr rfl fun q _ => hF' q, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hQ.2 T, mul_one]
  have hfac : 1 + Sm * (Matrix.diagonal d)⁻¹ * (E * X) = (1 - Cᵀ) * X := by
    rw [hDinv, ← Matrix.mul_assoc, key,
      show (1 : Matrix V V ℝ) - Cᵀ = (1 - (G.meanMatrix Q)ᵀ) + ((G.meanMatrix Q)ᵀ - Cᵀ) by abel,
      Matrix.add_mul, hX, Matrix.mul_nonsing_inv _ hdet]
  have hcard : ∀ R, Fintype.card {q : G.Production R // ¬ G.IsPivotOf piv q} = G.n R - 1 := by
    intro R
    rw [Fintype.card_subtype_compl]
    congr 1
    exact Fintype.card_eq_one_iff.2 ⟨⟨piv R, rfl⟩, fun x => Subtype.ext x.2⟩
  change (Matrix.diagonal d + E * X * Sm).det = _
  rw [Matrix.det_add_mul (E * X) Sm hDdet, hfac, Matrix.det_mul, Matrix.det_diagonal, hX,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    show (1 : Matrix V V ℝ) - Cᵀ = (1 - C)ᵀ by rw [Matrix.transpose_sub, Matrix.transpose_one],
    Matrix.det_transpose, hT, Matrix.det_transpose, G.prod_pivotCoordIdx piv]
  have hpow : ∀ R, ∏ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, d ⟨⟨R, q.1⟩, q.2⟩ =
      v R ^ (G.n R - 1) := by
    intro R
    change ∏ _q : {q : G.Production R // ¬ G.IsPivotOf piv q}, v R = _
    rw [Finset.prod_const, Finset.card_univ, hcard R]
  rw [Finset.prod_congr rfl fun R _ => hpow R]
  ring

/-- **The expected uses' Jacobian determinant in pivot coordinates** at proper subcritical rows
whose tree-law visitation does not vanish, on a skeleton:
`det Dt = Π_R Gr_Q(s, R)^{n_R − 1} · det(I − C_piv) / det(I − M)`, with `Gr_Q(s, ·)` the tree-law
visitation of the rows `Q` from `s`, `M` their mean matrix and `C_piv(R, S) = c_{π_R}(S)` the
reference matrix of the pivots. -/
theorem pivotUsesJacDet_eq {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (hv : ∀ R, G.treeLawVisitation Q s R ≠ 0) :
    G.pivotUsesJacDet piv s Q =
      (∏ R, G.treeLawVisitation Q s R ^ (G.n R - 1)) *
        (1 - Matrix.of fun R S => (G.mult R (piv R) S : ℝ)).det /
          (1 - G.meanMatrix Q).det := by
  have hlin : (fderiv ℝ (G.pivotUsesMap piv s) (G.pivotCoords piv Q) :
      (G.PivotCoordIdx piv → ℝ) →ₗ[ℝ] (G.PivotCoordIdx piv → ℝ)) =
        Matrix.toLin' (G.pivotUsesJacobian piv s Q) :=
    LinearMap.ext fun w => by
      rw [Matrix.toLin'_apply]
      exact G.fderiv_pivotUsesMap_apply piv hQ hsub s w
  rw [pivotUsesJacDet, hlin, LinearMap.det_toLin', G.det_pivotUsesJacobian piv hQ hsub s hv]

/-- **The expected uses' Jacobian determinant in witness-pivot coordinates**, in absolute value, at
proper subcritical rows whose tree-law visitation is positive, on a productive skeleton:
`|det Dt| = Π_R Gr_Q(s, R)^{n_R − 1} / det(I − M)`, with `Gr_Q(s, ·)` the tree-law visitation of the
rows `Q` from `s` and `M` their mean matrix (the witness pivots' reference matrix is nilpotent). -/
theorem abs_witnessUsesJacDet (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {s : V}
    (hv : ∀ R, 0 < G.treeLawVisitation Q s R) :
    |G.witnessUsesJacDet hG s Q| =
      (∏ R, G.treeLawVisitation Q s R ^ (G.n R - 1)) / (1 - G.meanMatrix Q).det := by
  have hM : 0 < (1 - G.meanMatrix Q).det :=
    Matrix.det_one_sub_pos_of_realRadius_lt_one
      (fun R S => Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 R p) (Nat.cast_nonneg _))
      ((Matrix.realRadius_lt_one_iff _).2 hsub)
  have hC : (1 - Matrix.of fun R S =>
      (G.mult R (G.witnessPivotChoice hG R) S : ℝ)).det = 1 :=
    Matrix.det_one_sub_of_isNilpotent (isNilpotent_witnessReferenceMatrix hG)
  rw [← pivotUsesJacDet_witnessPivotChoice,
    G.pivotUsesJacDet_eq _ hQ hsub s fun R => (hv R).ne', hC, mul_one]
  exact abs_of_pos (div_pos (Finset.prod_pos fun R _ => pow_pos (hv R) _) hM)

/-- **The composite's Jacobian determinant is the product** of the expected uses' and the chart's,
in pivot coordinates at a share vector: `det D(t ∘ χ_γ) = det Dt(P) · det Dχ_γ`. Here `G` is
productive and `γ` a positive charge. -/
theorem pivotSharesUsesJacDet_eq_mul (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) :
    G.pivotSharesUsesJacDet piv γ s m =
      G.pivotUsesJacDet piv s (G.chart γ m) * G.pivotChartJacDet piv γ m := by
  set θ0 := G.pivotShareCoords piv m with hθ0
  have hcs0 : G.pivotCoordShares piv θ0 = m := G.pivotCoordShares_pivotShareCoords piv hm.2
  obtain ⟨hP1, -, hP3⟩ := ChargedChartBijection.chart_mem hG hγ hm
  have hF := G.differentiableAt_pivotChartMap piv hG hγ hm
  have hF0 : G.pivotChartMap piv γ θ0 = G.pivotCoords piv (G.chart γ m) := by
    simp only [pivotChartMap, hcs0]
  have hU : DifferentiableAt ℝ (G.pivotUsesMap piv s) (G.pivotChartMap piv γ θ0) := by
    rw [hF0]
    exact G.differentiableAt_pivotUsesMap piv hP1 hP3 s
  have hpos : ∀ᶠ θ in 𝓝 θ0, ∀ R (p : G.Production R), 0 < G.pivotCoordShares piv θ R p := by
    refine Filter.eventually_all.2 fun R => Filter.eventually_all.2 fun p => ?_
    have hc : Continuous fun θ : G.PivotCoordIdx piv → ℝ => G.pivotCoordShares piv θ R p :=
      (differentiable_pi.1 (differentiable_pi.1
        (G.differentiable_pivotCoordShares piv) R) p).continuous
    exact hc.continuousAt.eventually (lt_mem_nhds (by
      change 0 < G.pivotCoordShares piv θ0 R p
      rw [hcs0]
      exact hm.1 R p))
  have heq : G.pivotSharesUsesMap piv γ s =ᶠ[𝓝 θ0]
      G.pivotUsesMap piv s ∘ G.pivotChartMap piv γ := by
    filter_upwards [hpos] with θ hθ
    have hsv : G.IsShareVector (G.pivotCoordShares piv θ) :=
      ⟨hθ, G.isShareNormalized_pivotCoordShares piv θ⟩
    have hrow := G.pivotCoordRows_pivotCoords piv
      fun R => (ChargedChartBijection.chart_mem hG hγ hsv).1.2 R
    simp only [Function.comp_apply, pivotSharesUsesMap, pivotUsesMap, pivotChartMap, hrow]
  rw [pivotSharesUsesJacDet, heq.fderiv_eq, fderiv_comp θ0 hU hF,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hF0, pivotUsesJacDet,
    pivotChartJacDet]

/-- **The composite's Jacobian determinant in witness-pivot coordinates**, in absolute value, at
an admissible grammar and a share vector:
`|det D(t ∘ χ_γ)| = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · Π_R v_s(R)^{n_R − 1} / det(I − J)`. -/
theorem abs_witnessSharesUsesJacDet {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    |G.witnessSharesUsesJacDet hadm.productive γ s m| =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (∏ R, G.treeLawVisitation (G.chart γ m) s R ^ (G.n R - 1)) /
        (1 - G.solverJacobian γ m).det := by
  obtain ⟨hP1, -, hP3⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hM := (det_one_sub_meanMatrix_chart_pos hadm.productive hadm.charge_pos
    hm).ne'
  rw [← pivotSharesUsesJacDet_witnessPivotChoice,
    G.pivotSharesUsesJacDet_eq_mul _ hadm.productive hadm.charge_pos hm s, abs_mul,
    pivotUsesJacDet_witnessPivotChoice, pivotChartJacDet_witnessPivotChoice,
    abs_witnessUsesJacDet hadm.productive hP1 hP3 (treeLawVisitation_chart_pos hadm hm),
    abs_witnessChartJacDet hadm.productive hadm.charge_pos hm]
  field_simp

end Visitation

end Skeleton

end PricedGrammars
