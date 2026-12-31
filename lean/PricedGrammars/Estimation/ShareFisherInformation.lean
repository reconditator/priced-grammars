/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The Fisher information of the shares is the output Fisher information pulled back by the chart

At an admissible charge and a share vector `m_true`, on either arm (the grammar itself, or its cut
skeleton), the likelihood of a complete derivation is differentiable in the local coordinates of
the shares at the share vector, its score is the additive statistic `Σ_p cnt_τ(p)·Dχ(p, ·)/P(p|R)`
of the derivation, and the Fisher information of the shares is `Dχᵀ·F_out·Dχ`, with `Dχ` the chart
differential in local coordinates and `F_out` the diagonal matrix `v_s(R)/P(p|R)`. The chart
differential is injective and every rule is visited, so the Fisher information is positive definite.

## Main results

* `Skeleton.sum_coordShares`, `Skeleton.coordShares_simplexCoords`,
  `Skeleton.simplexCoords_coordShares` — the local coordinates are a global affine chart of
  the normalised shares.
* `Skeleton.differentiableAt_drawnChart_coordShares` — the drawn rows are differentiable in
  the local coordinates at a share vector.
* `Skeleton.sum_chartCoordJacobian` — every column of the chart differential sums to zero on
  every rule.
* `Skeleton.injective_chartCoordJacobian` — the chart differential is injective.
* `Skeleton.score_eq_pathStat` — the score is an additive statistic of the derivation.
* `Skeleton.integral_score`, `Skeleton.memLp_score`,
  `Skeleton.integral_score_mul_score` — the score is centred, square integrable, and its
  second moments are `Σ_a v_s(R_a)·Dχ(a, b)·Dχ(a, c)/P(a)`.
* `Skeleton.meanPerTreeStats_inl_eq`, `Skeleton.drawnTreeLawVisitation_pos` — the mean counts are
  `v_s(R)·P(p|R)`, and every rule is visited.
* `Skeleton.fisherInfo_eq_chartCoordJacobian` — `I(m_true) = Dχᵀ·F_out·Dχ`.
* `Skeleton.posDef_fisherInfo` — `I(m_true)` is positive definite.

## Modeling decisions

* **Shares are the parameters.** The rows are the pricing output of the priced skeleton at the
  shares, with the solved charges (the chart); no row is formed otherwise. Local
  coordinates are the shares at the non-pivot productions.
* **One skeleton argument for both arms.** Differentiability and the inverse of the chart are read
  on the priced skeleton `cutIf cut`; the law and the moments are read on the grammar.
* **The moments come from the linear moment system.** The score is centred on every rule, so its
  mean vector vanishes and its covariance source is the per-rule second moment.

## Scope

* Only the model at a share vector is described: no estimator appears here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The local coordinates -/

open Classical in
/-- A sum over the productions of a rule splits into its value at the pivot and the sum over the
other productions. -/
theorem sum_eq_pivot_add {R : V} (f : G.Production R → ℝ) :
    ∑ p, f p =
      f (Classical.choice inferInstance) + ∑ q : {q : G.Production R // ¬ G.IsPivot q}, f q.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p => G.IsPivot p) f]
  congr 1
  refine Fintype.sum_eq_single
    (⟨Classical.choice inferInstance, rfl⟩ : {p : G.Production R // G.IsPivot p})
    fun q hq => ?_
  exact absurd (Subtype.ext
    (show (q.1 : G.Production R) = Classical.choice inferInstance from q.2)) hq

/-- **The shares of local coordinates are normalised**: at every rule they sum to the out-degree. -/
theorem sum_coordShares (ϑ : G.CoordIdx → ℝ) {R : V} :
    ∑ p, G.coordShares ϑ R p = G.n R := by
  rw [sum_eq_pivot_add, G.coordShares_of_isPivot ϑ rfl]
  have : ∀ q : {q : G.Production R // ¬ G.IsPivot q}, G.coordShares ϑ R q.1 = ϑ ⟨⟨R, q.1⟩, q.2⟩ :=
    fun q => G.coordShares_of_not_isPivot ϑ q.2
  rw [Finset.sum_congr rfl fun q _ => this q]
  ring

/-- The local coordinates of the shares of coordinates are the coordinates. -/
@[simp]
theorem simplexCoords_coordShares (ϑ : G.CoordIdx → ℝ) :
    G.simplexCoords (G.coordShares ϑ) = ϑ :=
  funext fun a => G.coordShares_of_not_isPivot ϑ a.2

open Classical in
/-- **Normalised shares are the shares of their local coordinates.** -/
theorem coordShares_simplexCoords {m : G.ProdFun} (hm : G.IsShareNormalized m) :
    G.coordShares (G.simplexCoords m) = m := by
  funext R p
  by_cases hp : G.IsPivot p
  · subst hp
    have hsum := hm R
    rw [sum_eq_pivot_add] at hsum
    rw [G.coordShares_of_isPivot _ rfl]
    have hc : ∑ q : {q : G.Production R // ¬ G.IsPivot q}, G.simplexCoords m ⟨⟨R, q.1⟩, q.2⟩ =
        ∑ q : {q : G.Production R // ¬ G.IsPivot q}, m R q.1 := rfl
    rw [hc]
    linarith
  · rw [G.coordShares_of_not_isPivot _ hp]
    rfl

open Classical in
/-- The shares of local coordinates depend affinely, hence differentiably, on the coordinates. -/
theorem differentiable_coordShares : Differentiable ℝ (G.coordShares) := by
  refine differentiable_pi.2 fun R => differentiable_pi.2 fun p => ?_
  by_cases hp : G.IsPivot p
  · have : (fun ϑ : G.CoordIdx → ℝ => G.coordShares ϑ R p) =
        fun ϑ => (G.n R : ℝ) - ∑ q : {q : G.Production R // ¬ G.IsPivot q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ :=
      funext fun ϑ => G.coordShares_of_isPivot ϑ hp
    rw [this]
    exact (differentiable_const _).sub
      (Differentiable.fun_sum fun q _ => differentiable_apply _)
  · have : (fun ϑ : G.CoordIdx → ℝ => G.coordShares ϑ R p) = fun ϑ => ϑ ⟨⟨R, p⟩, hp⟩ :=
      funext fun ϑ => G.coordShares_of_not_isPivot ϑ hp
    rw [this]
    exact differentiable_apply _

/-- Near the coordinates of a share vector, the shares of coordinates are a share vector. -/
theorem eventually_isShareVector_coordShares {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∀ᶠ ϑ in 𝓝 (G.simplexCoords m), G.IsShareVector (G.coordShares ϑ) := by
  have hc : Continuous (G.coordShares) := differentiable_coordShares.continuous
  have hpos : ∀ R (p : G.Production R), ∀ᶠ ϑ in 𝓝 (G.simplexCoords m), 0 < G.coordShares ϑ R p := by
    intro R p
    have hcp : Continuous fun ϑ : G.CoordIdx → ℝ => G.coordShares ϑ R p :=
      (continuous_apply p).comp ((continuous_apply R).comp hc)
    have h0 : 0 < G.coordShares (G.simplexCoords m) R p := by
      rw [coordShares_simplexCoords hm.2]
      exact hm.1 R p
    exact hcp.continuousAt.eventually (lt_mem_nhds h0)
  have hall : ∀ᶠ ϑ in 𝓝 (G.simplexCoords m), ∀ R (p : G.Production R), 0 < G.coordShares ϑ R p :=
    eventually_all.2 fun R => eventually_all.2 fun p => hpos R p
  filter_upwards [hall] with ϑ hϑ
  exact ⟨hϑ, fun R => sum_coordShares ϑ⟩

/-- The local coordinates depend linearly, hence differentiably, on the shares. -/
theorem differentiable_simplexCoords : Differentiable ℝ (G.simplexCoords) := by
  refine differentiable_pi.2 fun a => ?_
  change Differentiable ℝ ((fun f : G.Production a.1.1 → ℝ => f a.1.2) ∘ fun x : G.ProdFun => x
      a.1.1)
  exact (differentiable_apply a.1.2).comp (differentiable_apply a.1.1)

/-! ### Statistics of a derivation -/

/-! ### The chart in local coordinates -/

variable [DecidableEq V]

/-- **The drawn rows are differentiable in the local coordinates** at a share vector of an
admissible grammar, on either arm. -/
theorem differentiableAt_drawnChart_coordShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    DifferentiableAt ℝ (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m) := by
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  have hA := ChargedSolveAnalytic.analyticOnNhd_chart_charge (G := G.cutIf cut) hprod
    hadm.charge_pos
  have hd : DifferentiableAt ℝ ((G.cutIf cut).chart γ)
      (G.coordShares (G.simplexCoords m)) := by
    rw [coordShares_simplexCoords hm.2]
    exact (hA m hm.1).differentiableAt
  exact hd.comp _ (differentiable_coordShares _)

/-- **Every column of the chart differential sums to zero on every rule**, at a share vector of an
admissible grammar, on either arm: the drawn rows stay proper near the share vector. -/
theorem sum_chartCoordJacobian {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (b : G.CoordIdx) :
    ∑ p, G.chartCoordJacobian cut γ m ⟨R, p⟩ b = 0 := by
  have hev : ∀ᶠ ϑ in 𝓝 (G.simplexCoords m), ∀ R,
      ∑ p, G.drawnChart cut γ (G.coordShares ϑ) R p = (fun _ => (1 : ℝ)) R := by
    filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ R
    exact (drawnChart_safe hadm cut hϑ).1.2 R
  exact sum_fderiv_apply_eq_zero (differentiableAt_drawnChart_coordShares hadm cut hm) hev _ R

/-- The chart differential in local coordinates, applied to a coordinate vector, is the derivative
of the drawn rows along that vector. -/
theorem chartCoordJacobian_mulVec (cut : Bool) (γ m : G.ProdFun) (w : G.CoordIdx → ℝ)
    (a : Σ R : V, G.Production R) :
    (G.chartCoordJacobian cut γ m *ᵥ w) a =
      fderiv ℝ (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m) w a.1 a.2 := by
  set L := fderiv ℝ (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m)
  have hw : w = ∑ b, w b • (Pi.single b 1 : G.CoordIdx → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext c
    by_cases h : c = b
    · subst h; simp
    · simp [h]
  conv_rhs => rw [hw, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [chartCoordJacobian_apply, mul_comm]

/-- **The chart differential is injective.** At a share vector of an admissible grammar, on either
arm, the drawn rows determine the shares near the share vector (the inverse of the chart), so the
derivative of the drawn rows in the local coordinates has a left inverse. -/
theorem injective_chartCoordJacobian {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    Function.Injective (G.chartCoordJacobian cut γ m).mulVec := by
  set H := G.cutIf cut with hHdef
  have hprod : H.Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  set Φ : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hΦ
  set ϑ0 := G.simplexCoords m
  have hΦd : DifferentiableAt ℝ Φ ϑ0 := differentiableAt_drawnChart_coordShares hadm cut hm
  have hΦ0 : Φ ϑ0 = H.chart γ m := by
    simp only [hΦ, ϑ0, coordShares_simplexCoords hm.2]
    rfl
  obtain ⟨-, hQpos, hQsub⟩ := ChargedChartBijection.chart_mem (G := H) hprod hadm.charge_pos hm
  set Ψ : G.ProdFun → (G.CoordIdx → ℝ) := fun Q => G.simplexCoords (H.chartInv γ Q) with hΨ
  have hΨd : DifferentiableAt ℝ Ψ (Φ ϑ0) := by
    rw [hΦ0]
    exact differentiable_simplexCoords.differentiableAt.comp _
      (ChargedSolveAnalytic.analyticAt_chartInv (G := H) hadm.charge_pos hQpos
        hQsub).differentiableAt
  have hcomp := (hΨd.hasFDerivAt.comp ϑ0 hΦd.hasFDerivAt)
  have hid : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (G.CoordIdx → ℝ)) ϑ0 := by
    refine (hasFDerivAt_id ϑ0).congr_of_eventuallyEq ?_
    filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ
    simp only [hΦ, hΨ, id]
    change G.simplexCoords (H.chartInv γ (H.chart γ (G.coordShares ϑ))) = ϑ
    rw [ChargedChartBijection.chartInv_chart (G := H) hprod hadm.charge_pos hϑ,
      simplexCoords_coordShares]
  have huniq := hcomp.unique hid
  clear_value Ψ Φ
  have hker : ∀ w, G.chartCoordJacobian cut γ m *ᵥ w = 0 → w = 0 := by
    intro w hw
    have h0 : fderiv ℝ Φ ϑ0 w = 0 := by
      funext R p
      have := congrFun hw ⟨R, p⟩
      rw [chartCoordJacobian_mulVec, ← hΦ] at this
      exact this
    have h3 : (fderiv ℝ Ψ (Φ ϑ0)) ((fderiv ℝ Φ ϑ0) w) = w := DFunLike.congr_fun huniq w
    rw [h0, map_zero] at h3
    exact h3.symm
  intro x y hxy
  have := hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.1 this

/-! ### The score -/

/-- **The score is an additive statistic**: at a share vector of an admissible grammar, on either
arm, `ℓ̇_b(τ) = Σ_a cnt_τ(a)·Dχ(a, b)/P(a)`, with `Dχ` the chart differential in local coordinates
and `P` the drawn rows. -/
theorem score_eq_pathStat {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V} (τ : G.Derivation R)
    (b : G.CoordIdx) :
    G.score cut γ m τ b = τ.pathStat fun T p =>
      G.chartCoordJacobian cut γ m ⟨T, p⟩ b / G.drawnChart cut γ m T p := by
  classical
  set Φ : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hΦ
  set ϑ0 := G.simplexCoords m
  have hΦd : DifferentiableAt ℝ Φ ϑ0 := differentiableAt_drawnChart_coordShares hadm cut hm
  have hΦ0 : Φ ϑ0 = G.drawnChart cut γ m := by
    simp only [hΦ, ϑ0, coordShares_simplexCoords hm.2]
  have hQpos := (drawnChart_safe hadm cut hm).2.1
  have hll : G.coordLogLik cut γ τ = fun ϑ =>
      ∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ) * Real.log (Φ ϑ a.1 a.2) := by
    funext ϑ
    rw [coordLogLik_apply, shareLogLik_eq, logLik_eq, pathStat_eq_sum_useCount]
  have hcomp : ∀ a : Σ T : V, G.Production T, HasFDerivAt (fun ϑ => Φ ϑ a.1 a.2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
          (fderiv ℝ Φ ϑ0))) ϑ0 := fun a =>
    hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hΦd.hasFDerivAt a.1) a.2
  have hlog : ∀ a : Σ T : V, G.Production T, HasFDerivAt
      (fun ϑ => (τ.useCount a : ℝ) * Real.log (Φ ϑ a.1 a.2))
      ((τ.useCount a : ℝ) • ((Φ ϑ0 a.1 a.2)⁻¹ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
            (fderiv ℝ Φ ϑ0))))) ϑ0 := by
    intro a
    refine ((hcomp a).log ?_).const_mul _
    rw [hΦ0]
    exact (hQpos a.1 a.2).ne'
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hlog a
  rw [score_apply, hll, hsum.fderiv, pathStat_eq_sum_useCount]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hΦ0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chartCoordJacobian_apply, div_eq_inv_mul]

/-! ### Moments of the score -/

/-- **The covariance from a start is the tree-law visitation paired with the covariance source**,
for two statistics of either sign at a proper subcritical row assignment. -/
theorem covariance_pathStat_eq_sum_treeLawVisitation {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f f' : G.ProdFun) (s : V) :
    covariance (fun τ : G.Derivation s => τ.pathStat f) (fun τ => τ.pathStat f')
        (G.derivationMeasure Q hQ s)
      = ∑ R, (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) R
          * G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R := by
  have hsum : ∀ i j, Summable fun k => ((G.meanMatrix Q) ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have h := congrFun (covariance_pathStat_eq_inv_one_sub_mulVec hQ hsub f f') s
  rw [h, Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum,
    Matrix.neumannSolve_eq_sum_visitation _ hsum s]
  exact Finset.sum_congr rfl fun R _ => by
    rw [Matrix.neumannSolve_transpose_single_apply]

/-- **A statistic centred on every rule has mean zero** at a proper subcritical row assignment. -/
theorem statMean_eq_zero_of_pricedAvg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {f : G.ProdFun} (hf : ∀ R, G.pricedAvg Q R (f R) = 0) :
    G.statMean Q hQ f = 0 := by
  refine ((G.statistic_moment_system hQ hsub f f).2.1.2 0 ?_).symm
  funext R
  simp [hf, Matrix.mulVec_zero]

/-- The score statistic is centred on every rule: at a share vector of an admissible grammar, on
either arm, `Σ_p P(p|R)·Dχ(⟨R,p⟩, b)/P(p|R) = 0`, with `P` the drawn rows and `Dχ` the chart
differential in local coordinates. -/
theorem pricedAvg_scoreStat {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (b : G.CoordIdx) (R : V) :
    G.pricedAvg (G.drawnChart cut γ m) R
      (fun p => G.chartCoordJacobian cut γ m ⟨R, p⟩ b / G.drawnChart cut γ m R p) = 0 := by
  have hpos := (drawnChart_safe hadm cut hm).2.1
  rw [pricedAvg_apply, ← sum_chartCoordJacobian hadm cut hm R b]
  exact Finset.sum_congr rfl fun p _ => mul_div_cancel₀ _ (hpos R p).ne'

/-- **The score is centred** under the law at a share vector of an admissible grammar, on either
arm. -/
theorem integral_score {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (b : G.CoordIdx) :
    ∫ τ, G.score cut γ m τ b ∂G.shareLaw cut γ m s = 0 := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ]
  simp only [score_eq_pathStat hadm cut hm]
  rw [← statMean_eq, statMean_eq_zero_of_pricedAvg hQ hsub (pricedAvg_scoreStat hadm cut hm b)]
  rfl

/-- **The score is square integrable** under the law at a share vector of an admissible grammar, on
either arm. -/
theorem memLp_score {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (b : G.CoordIdx) :
    MemLp (fun τ => G.score cut γ m τ b) 2 (G.shareLaw cut γ m s) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ]
  simp only [score_eq_pathStat hadm cut hm]
  refine (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 ?_
  exact (G.statistic_moment_system hQ hsub _ (0 : G.ProdFun)).1 s 2

/-- **The second moments of the score**: `𝔼[ℓ̇_b ℓ̇_c] = Σ_a v_s(R_a)·Dχ(a, b)·Dχ(a, c)/P(a)`. Here
`G` is admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem integral_score_mul_score {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (b c : G.CoordIdx) :
    ∫ τ, G.score cut γ m τ b * G.score cut γ m τ c ∂G.shareLaw cut γ m s =
      ∑ a : Σ R : V, G.Production R, G.drawnTreeLawVisitation cut γ m s a.1 *
        (G.chartCoordJacobian cut γ m a b * G.chartCoordJacobian cut γ m a c /
          G.drawnChart cut γ m a.1 a.2) := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  set Q := G.drawnChart cut γ m with hQdef
  set J := G.chartCoordJacobian cut γ m with hJdef
  set gb : G.ProdFun := fun T p => J ⟨T, p⟩ b / Q T p with hgb
  set gc : G.ProdFun := fun T p => J ⟨T, p⟩ c / Q T p with hgc
  have hb0 : G.statMean Q hQ gb = 0 :=
    statMean_eq_zero_of_pricedAvg hQ hsub (pricedAvg_scoreStat hadm cut hm b)
  have hc0 : G.statMean Q hQ gc = 0 :=
    statMean_eq_zero_of_pricedAvg hQ hsub (pricedAvg_scoreStat hadm cut hm c)
  have hcov := covariance_pathStat_eq_sum_treeLawVisitation hQ hsub gb gc s
  have hmb : ∫ τ, τ.pathStat gb ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, hb0]; rfl
  have hmc : ∫ τ, τ.pathStat gc ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, hc0]; rfl
  rw [covariance, hmb, hmc, hb0, hc0] at hcov
  simp only [sub_zero] at hcov
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ]
  simp only [score_eq_pathStat hadm cut hm]
  rw [hcov, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hsrc : G.covSource Q gb gc 0 0 R = ∑ p, J ⟨R, p⟩ b * J ⟨R, p⟩ c / Q R p := by
    have e1 := pricedAvg_scoreStat (s := s) hadm cut hm b R
    have e2 := pricedAvg_scoreStat (s := s) hadm cut hm c R
    rw [pricedAvg_apply] at e1 e2
    simp only [covSource, prodCharge, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e1, e2, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hq := (hpos R p).ne'
    simp only [hgb, hgc]
    field_simp
  rw [hsrc, Finset.mul_sum, drawnTreeLawVisitation_eq]

/-- **The mean production counts are the tree-law visitation times the drawn rows**: at a share
vector of an admissible grammar, on either arm, `𝔼[cnt_τ(⟨R, p⟩)] = v_s(R)·P(p|R)`. -/
theorem meanPerTreeStats_inl_eq {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (a : Σ R : V, G.Production R) :
    meanPerTreeStats cut γ m s (Sum.inl a) =
      G.drawnTreeLawVisitation cut γ m s a.1 * G.drawnChart cut γ m a.1 a.2 := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  obtain ⟨R, p⟩ := a
  have hvnn : 0 ≤ G.drawnTreeLawVisitation cut γ m s R :=
    Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s R
  simp only [meanPerTreeStats, perTreeStats_inl]
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ]
  have hc : ∀ τ : G.Derivation s, (DerivationLaw.derivProductionCount G p τ).toReal =
      ((Derivation.useCount ⟨R, p⟩ τ : ℕ) : ENNReal).toReal := fun τ => by
    rw [VisitationNeumann.useCount_cast]
  simp only [hc]
  rw [integral_toReal Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun τ => ENNReal.natCast_lt_top _),
    VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p, ← drawnTreeLawVisitation_eq,
    ENNReal.toReal_ofReal (mul_nonneg hvnn (hQ.1 R p))]

/-- **Every rule is visited**: at a share vector of an admissible grammar, on either arm, the mean
tree-law visitation of the drawn rows is positive at every rule. -/
theorem drawnTreeLawVisitation_pos {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    0 < G.drawnTreeLawVisitation cut γ m s R := by
  obtain ⟨-, hpos, -⟩ := drawnChart_safe hadm cut hm
  have hne : Nonempty (G.Production R) := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact G.n_ne_zero R (Fintype.card_eq_zero (α := G.Production R))
  obtain p := Classical.choice hne
  obtain ⟨hv, hcnt, -⟩ := meanPerTreeStats_structure hadm cut hm
  have h1 := hcnt R p
  rw [meanPerTreeStats_inl_eq hadm cut hm ⟨R, p⟩] at h1
  have h2 := mul_right_cancel₀ (hpos R p).ne' h1
  rw [h2]
  exact hv R

/-! ### The Fisher information -/

/-- **The Fisher information is the output Fisher information pulled back by the chart**:
`I(m_true) = Dχᵀ·F_out·Dχ` at a share vector of an admissible grammar, on either arm, with `Dχ` the
chart differential in local coordinates and `F_out` the output Fisher information. -/
theorem fisherInfo_eq_chartCoordJacobian {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.fisherInfo cut γ m s =
      (G.chartCoordJacobian cut γ m)ᵀ * G.outputFisher cut γ m s *
        G.chartCoordJacobian cut γ m := by
  classical
  ext b c
  rw [fisherInfo_apply, integral_score_mul_score hadm cut hm, outputFisher_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- **The Fisher information is positive definite** at a share vector of an admissible grammar, on
either arm. -/
theorem posDef_fisherInfo {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    (G.fisherInfo cut γ m s).PosDef := by
  classical
  have hF : (G.outputFisher cut γ m s).PosDef := by
    rw [outputFisher_eq]
    refine Matrix.posDef_diagonal_iff.2 fun a => div_pos (drawnTreeLawVisitation_pos hadm cut hm
        a.1)
      ((drawnChart_safe hadm cut hm).2.1 a.1 a.2)
  have h := hF.conjTranspose_mul_mul_same (injective_chartCoordJacobian hadm cut hm)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [fisherInfo_eq_chartCoordJacobian hadm cut hm]
  exact h

/-- **A direction contracted with the gradient in the rows is an additive statistic**:
`Σ_a Δ(a)·cnt_τ(a)/Q(a) = X^{Δ/Q}(τ)`, for a direction `Δ` and rows `Q`, with `X^{Δ/Q}(τ)` the sum
of `Δ/Q` over the productions `τ` applies. -/
theorem dotProduct_outputScore_eq_pathStat {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q Δ : G.ProdFun) {R : V}
    (τ : G.Derivation R) : ∑ a, Δ a.fst a.snd * G.outputScore Q τ a =
    PricedGrammars.Skeleton.Derivation.pathStat (fun T p ↦ Δ T p / Q T p) τ := by
  rw [pathStat_eq_sum_useCount]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [outputScore_apply]
  ring

end Skeleton

end PricedGrammars
