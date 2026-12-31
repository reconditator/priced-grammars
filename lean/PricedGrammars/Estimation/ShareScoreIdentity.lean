/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The score identity: derivatives of expectations in the shares

At an admissible charge and a share vector `m`, on either arm, the expectation under the law at the
shares of local coordinates `ϑ` of a statistic of a derivation that grows at most polynomially in
the size is differentiable in `ϑ` at `ϑ(m)`, and its derivative along the coordinate direction `b`
is `𝔼_{m}[X·ℓ̇_b]`, the covariance of the statistic with the score.

The law of a derivation is the product of the drawn rows over its applications, so its derivative
in the coordinates is the law times the score; the exchange of derivative and sum over derivations
is justified by a finite exponential moment of the size near `m`.

## Main results

* `Skeleton.integrable_of_abs_le_pow` — under a proper subcritical law, statistics of polynomial
  growth in the size are integrable.
* `Skeleton.hasFDerivAt_integral_coordShares` — the score identity.
* `Skeleton.integral_eq_tsum_mul_prob` — the expectation of a statistic of polynomial growth is its
  sum against the probabilities of the derivations.
* `Skeleton.tendsto_tsum_mul_prob_of_support` — these sums converge along nonnegative rows that
  converge to proper subcritical rows without gaining a production.

The three facts on one derivation it reads are proved in
`PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`: the counts of a derivation sum
to its size (`Skeleton.sum_useCount_eq_nodeCount`); at positive rows the probability of a
derivation is the exponential of its log-likelihood (`Skeleton.prob_eq_exp_sum`); rows at
most `(1 + ε)` times other rows give derivations at most `(1 + ε)^{size}` times the probability
(`Skeleton.prob_le_pow_mul_prob`).

## Modeling decisions

* **Shares are the parameters.** The law is read at the shares of local coordinates, through the
  drawn rows (the chart of the priced skeleton); no row is perturbed directly.

## Scope

* Only first derivatives at a share vector, for statistics of polynomial growth in the size. The
  derivatives are read at strictly positive rows; integrability, the expectation as a sum and the
  convergence of the sums allow rows with zeros.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The probability of a derivation -/

/-! ### Polynomial growth against exponential moments -/

variable [DecidableEq V]

/-- **A summable exponential moment of the size**: under a proper subcritical row assignment there
is `t > 0` with `Σ_τ P(τ)·e^{t|τ|} < ∞` from every rule. -/
theorem exists_summable_prob_mul_exp {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    ∃ t : ℝ, 0 < t ∧ ∀ R : V, Summable fun τ : G.Derivation R =>
      τ.prob Q * Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)) := by
  obtain ⟨t, ht, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQ hsub
  refine ⟨t, ht, fun R => ?_⟩
  have h := hfin R
  rw [lintegral_countable'] at h
  simp only [RootConditioning.derivationMeasure_singleton G hQ hsub] at h
  have hs := ENNReal.summable_toReal h
  refine hs.congr fun τ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.toReal_ofReal
    (mul_nonneg (Real.exp_pos _).le (Derivation.prob_nonneg hQ.1 τ)), mul_comm]

/-- **Statistics of polynomial growth in the size are integrable** under a proper subcritical row
assignment. -/
theorem integrable_of_abs_le_pow {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} {X : G.Derivation R → ℝ} {c : ℝ} {k : ℕ}
    (hX : ∀ τ, |X τ| ≤ c * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k) :
    Integrable X (G.derivationMeasure Q hQ R) := by
  obtain ⟨t, ht, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQ hsub
  have hg : Integrable (fun τ : G.Derivation R =>
      (ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))).toReal)
      (G.derivationMeasure Q hQ R) :=
    integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable (hfin R)
  set A := (k.factorial / t ^ k * Real.exp t) with hA
  refine (hg.const_mul (|c| * A)).mono' Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hn : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
  calc |X τ| ≤ c * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k := hX τ
    _ ≤ |c| * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * (A * Real.exp (t * (DerivationLaw.nodeCount τ : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.add_one_pow_le_exp hn ht k) (abs_nonneg c)
    _ = |c| * A * Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)) := by ring

omit [DecidableEq V] in
open Classical in
/-- The shares of local coordinates are a continuously differentiable (affine) function of the
coordinates. -/
theorem contDiff_coordShares : ContDiff ℝ 1 (G.coordShares) := by
  refine contDiff_pi.2 fun R => contDiff_pi.2 fun p => ?_
  by_cases hp : G.IsPivot p
  · have : (fun ϑ : G.CoordIdx → ℝ => G.coordShares ϑ R p) =
        fun ϑ => (G.n R : ℝ) - ∑ q : {q : G.Production R // ¬ G.IsPivot q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ :=
      funext fun ϑ => G.coordShares_of_isPivot ϑ hp
    rw [this]
    exact contDiff_const.sub (ContDiff.sum fun q _ => contDiff_apply _ _ _)
  · have : (fun ϑ : G.CoordIdx → ℝ => G.coordShares ϑ R p) = fun ϑ => ϑ ⟨⟨R, p⟩, hp⟩ :=
      funext fun ϑ => G.coordShares_of_not_isPivot ϑ hp
    rw [this]
    exact contDiff_apply _ _ _

/-- **The drawn rows are continuously differentiable in the local coordinates** at a share vector
of an admissible grammar, on either arm. -/
theorem contDiffAt_drawnChart_coordShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    ContDiffAt ℝ 1 (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m) := by
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  have hA := ChargedSolveAnalytic.analyticOnNhd_chart_charge (G := G.cutIf cut) hprod
    hadm.charge_pos
  have hd : ContDiffAt ℝ 1 ((G.cutIf cut).chart γ)
      (G.coordShares (G.simplexCoords m)) := by
    rw [coordShares_simplexCoords hm.2]
    exact (hA m hm.1).contDiffAt
  exact hd.comp _ contDiff_coordShares.contDiffAt

omit [DecidableEq V] in
open Classical in
/-- **The derivative of the probability of a derivation** at rows `Q` differentiable in the local
coordinates at a point and positive near it: `∂P(τ) = P(τ)·Σ_a cnt_τ(a)·∂Q(a)/Q(a)`. -/
theorem hasFDerivAt_prob_comp {Φ : (G.CoordIdx → ℝ) → G.ProdFun} {y : G.CoordIdx → ℝ}
    (hΦ : DifferentiableAt ℝ Φ y) (hpos : ∀ᶠ z in 𝓝 y, ∀ T (p : G.Production T), 0 < Φ z T p)
    {R : V} (τ : G.Derivation R) :
    HasFDerivAt (fun z => τ.prob (Φ z))
      (τ.prob (Φ y) • ∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ) • ((Φ y a.1 a.2)⁻¹ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
            (fderiv ℝ Φ y))))) y := by
  have hy : ∀ T (p : G.Production T), 0 < Φ y T p := hpos.self_of_nhds
  have hcomp : ∀ a : Σ T : V, G.Production T, HasFDerivAt (fun z => Φ z a.1 a.2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
          (fderiv ℝ Φ y))) y := fun a =>
    hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hΦ.hasFDerivAt a.1) a.2
  have hS : HasFDerivAt (fun z => ∑ a : Σ T : V, G.Production T,
      (τ.useCount a : ℝ) * Real.log (Φ z a.1 a.2))
      (∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ) • ((Φ y a.1 a.2)⁻¹ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
            (fderiv ℝ Φ y))))) y :=
    HasFDerivAt.fun_sum fun a _ => ((hcomp a).log (hy a.1 a.2).ne').const_mul _
  have h := hS.exp
  rw [← prob_eq_exp_sum hy τ] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hpos] with z hz
  exact prob_eq_exp_sum hz τ

omit [DecidableEq V] in
/-- **The derivative sum of a probability is bounded by the node count.** Let `Q` be positive rows,
`q` rows with `Q/2 ≤ q ≤ (1 + ε)·Q` at every production, `L_a` elements of a seminormed space, one
for each production `a`, of norm at most `D`, and `τ` a derivation with `|τ|` nodes that uses the
production `a` exactly `cnt_τ(a)` times. Then `‖q(τ)·Σ_a cnt_τ(a)·L_a/q(a)‖` is at most
`2·(Σ_a 1/Q(a))·D·|τ|·(1 + ε)^{|τ|}·Q(τ)`. -/
theorem norm_prob_smul_sum_useCount_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Q q : G.ProdFun} {ε D : ℝ} (hQ : ∀ T (p : G.Production T), 0 < Q T p)
    (hlo : ∀ T (p : G.Production T), Q T p / 2 ≤ q T p)
    (hup : ∀ T (p : G.Production T), q T p ≤ (1 + ε) * Q T p)
    (L : (Σ T : V, G.Production T) → E) (hL : ∀ a, ‖L a‖ ≤ D) {R : V} (τ : G.Derivation R) :
    ‖τ.prob q • ∑ a : Σ T : V, G.Production T,
        (τ.useCount a : ℝ) • ((q a.1 a.2)⁻¹ • L a)‖ ≤
      2 * (∑ a : Σ T : V, G.Production T, (Q a.1 a.2)⁻¹) * D * (DerivationLaw.nodeCount τ : ℝ) *
        ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q) := by
  have hq : ∀ T (p : G.Production T), 0 < q T p := fun T p =>
    lt_of_lt_of_le (half_pos (hQ T p)) (hlo T p)
  set Ksum : ℝ := ∑ a : Σ T : V, G.Production T, (Q a.1 a.2)⁻¹ with hKsum
  have hKnn : ∀ a : Σ T : V, G.Production T, (Q a.1 a.2)⁻¹ ≤ Ksum := fun a =>
    Finset.single_le_sum (f := fun a : Σ T : V, G.Production T => (Q a.1 a.2)⁻¹)
      (fun a _ => (inv_pos.2 (hQ a.1 a.2)).le) (Finset.mem_univ a)
  have hsumnorm : ‖∑ a : Σ T : V, G.Production T,
      (τ.useCount a : ℝ) • ((q a.1 a.2)⁻¹ • L a)‖ ≤
        2 * Ksum * D * (DerivationLaw.nodeCount τ : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : Σ T : V, G.Production T,
        ‖(τ.useCount a : ℝ) • ((q a.1 a.2)⁻¹ • L a)‖ ≤ (τ.useCount a : ℝ) * (2 * Ksum * D) := by
      intro a
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (inv_pos.2 (hq a.1 a.2)).le]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h0 := hQ a.1 a.2
      have h1 : (q a.1 a.2)⁻¹ ≤ 2 * (Q a.1 a.2)⁻¹ := by
        have := inv_anti₀ (half_pos h0) (hlo a.1 a.2)
        rwa [inv_div, div_eq_mul_inv] at this
      have hD : 0 ≤ D := (norm_nonneg _).trans (hL a)
      calc (q a.1 a.2)⁻¹ * ‖L a‖ ≤ (2 * (Q a.1 a.2)⁻¹) * D :=
            mul_le_mul h1 (hL a) (norm_nonneg _) (by positivity)
        _ ≤ 2 * Ksum * D :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKnn a) zero_le_two) hD
    refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, sum_useCount_eq_nodeCount]
    ring
  have hP0 : 0 ≤ τ.prob q := Derivation.prob_nonneg (fun T p => (hq T p).le) τ
  have hP : τ.prob q ≤ (1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q :=
    prob_le_pow_mul_prob (fun T p => (hq T p).le) hup τ
  rw [norm_smul, Real.norm_of_nonneg hP0, mul_comm]
  exact mul_le_mul hsumnorm hP hP0 ((norm_nonneg _).trans hsumnorm)

/-- **A coordinate of the score is at most linear in the size of the derivation.** At a share vector
`m` of an admissible grammar, on either arm,
`|ℓ̇_b(τ)| ≤ (Σ_a |∂Q(a)/Q(a)|)·|τ|`, with `Q` the rows at `m` and `∂` the derivative in the
coordinate direction `b`. -/
theorem abs_score_le_mul_nodeCount {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V} (τ : G.Derivation R)
    (b : G.CoordIdx) :
    |G.score cut γ m τ b| ≤
      (∑ a : Σ T : V, G.Production T,
        |G.chartCoordJacobian cut γ m a b / G.drawnChart cut γ m a.1 a.2|) *
        (DerivationLaw.nodeCount τ : ℝ) := by
  rw [score_eq_pathStat hadm cut hm, pathStat_eq_sum_useCount]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_useCount_eq_nodeCount τ, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun a : Σ T : V, G.Production T =>
      |G.chartCoordJacobian cut γ m a b / G.drawnChart cut γ m a.1 a.2|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)) (Nat.cast_nonneg _)

open Classical in
/-- **The score identity.** At a share vector `m` of an admissible grammar, on either arm, for a
statistic `X` of a derivation from `s` with `|X(τ)| ≤ c·(|τ| + 1)^k`, the expectation of `X` under
the law at the shares of local coordinates `ϑ` is differentiable at `ϑ(m)`, with derivative along
the coordinate direction `b` equal to `𝔼_{m}[X·ℓ̇_b]`. -/
theorem hasFDerivAt_integral_coordShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {X : G.Derivation s → ℝ} {c : ℝ} {k : ℕ}
    (hX : ∀ τ, |X τ| ≤ c * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k) :
    DifferentiableAt ℝ (fun ϑ => ∫ τ, X τ ∂G.shareLaw cut γ (G.coordShares ϑ) s)
        (G.simplexCoords m) ∧
      ∀ b, fderiv ℝ (fun ϑ => ∫ τ, X τ ∂G.shareLaw cut γ (G.coordShares ϑ) s)
          (G.simplexCoords m) (Pi.single b 1) =
        ∫ τ, X τ * G.score cut γ m τ b ∂G.shareLaw cut γ m s := by
  set Φ : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hΦ
  set ϑ0 := G.simplexCoords m with hϑ0
  set Q := G.drawnChart cut γ m with hQdef
  have hΦ0 : Φ ϑ0 = Q := by simp only [hΦ, hϑ0, coordShares_simplexCoords hm.2, hQdef]
  obtain ⟨hQ, hQpos, hQsub⟩ := drawnChart_safe hadm cut hm
  have hQp : ∀ T (p : G.Production T), 0 < Q T p := hQpos
  obtain ⟨t, ht, hsumt⟩ := exists_summable_prob_mul_exp hQ hQsub
  have hC1 := contDiffAt_drawnChart_coordShares hadm cut hm
  set ε := Real.exp (t / 2) - 1 with hεdef
  have hε1 : 1 + ε = Real.exp (t / 2) := by rw [hεdef]; ring
  have hε : 0 < ε := by
    rw [hεdef, sub_pos]; linarith [Real.add_one_le_exp (t / 2)]
  set D0 := ‖fderiv ℝ Φ ϑ0‖ with hD0
  -- the neighbourhood of `ϑ(m)` on which everything is controlled
  have hΦc : ContinuousAt Φ ϑ0 := hC1.continuousAt
  have hcoordc : ∀ a : Σ T : V, G.Production T, ContinuousAt (fun y => Φ y a.1 a.2) ϑ0 := fun a =>
    (continuous_apply a.2).continuousAt.comp ((continuous_apply a.1).continuousAt.comp hΦc)
  have hev_up : ∀ᶠ y in 𝓝 ϑ0, ∀ a : Σ T : V, G.Production T, Φ y a.1 a.2 < (1 + ε) * Q a.1 a.2 :=
    eventually_all.2 fun a => (hcoordc a).eventually (gt_mem_nhds (by
      change Φ ϑ0 a.1 a.2 < (1 + ε) * Q a.1 a.2
      rw [hΦ0]; nlinarith [hQp a.1 a.2]))
  have hev_lo : ∀ᶠ y in 𝓝 ϑ0, ∀ a : Σ T : V, G.Production T, Q a.1 a.2 / 2 < Φ y a.1 a.2 :=
    eventually_all.2 fun a => (hcoordc a).eventually (lt_mem_nhds (by
      change Q a.1 a.2 / 2 < Φ ϑ0 a.1 a.2
      rw [hΦ0]; linarith [hQp a.1 a.2]))
  have hev_d : ∀ᶠ y in 𝓝 ϑ0, ContDiffAt ℝ 1 Φ y := hC1.eventually (by simp)
  have hev_n : ∀ᶠ y in 𝓝 ϑ0, ‖fderiv ℝ Φ y‖ < D0 + 1 :=
    (hC1.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds (by linarith))
  have hev_sv := eventually_isShareVector_coordShares hm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev_up.and (hev_lo.and (hev_d.and (hev_n.and hev_sv))))
  set B := Metric.ball ϑ0 r with hBdef
  have hposB : ∀ y ∈ B, ∀ T (p : G.Production T), 0 < Φ y T p := fun y hy T p =>
    lt_trans (half_pos (hQp T p)) ((hball y hy).2.1 ⟨T, p⟩)
  -- the terms of the series and their derivatives
  set L : (Σ T : V, G.Production T) → (G.CoordIdx → ℝ) → ((G.CoordIdx → ℝ) →L[ℝ] ℝ) := fun a y =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => G.Production T → ℝ) a.1).comp
        (fderiv ℝ Φ y)) with hL
  set g : G.Derivation s → (G.CoordIdx → ℝ) → ℝ := fun τ y => X τ * τ.prob (Φ y) with hg
  set g' : G.Derivation s → (G.CoordIdx → ℝ) → ((G.CoordIdx → ℝ) →L[ℝ] ℝ) := fun τ y =>
    X τ • (τ.prob (Φ y) • ∑ a : Σ T : V, G.Production T,
      (τ.useCount a : ℝ) • ((Φ y a.1 a.2)⁻¹ • L a y)) with hg'
  have hderiv : ∀ τ y, y ∈ B → HasFDerivAt (g τ) (g' τ y) y := fun τ y hy =>
    (hasFDerivAt_prob_comp (((hball y hy).2.2.1).differentiableAt one_ne_zero)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hposB z hz)
        τ).const_mul (X τ)
  -- the dominating series
  set n : G.Derivation s → ℝ := fun τ => (DerivationLaw.nodeCount τ : ℝ) with hn
  set Ksum : ℝ := ∑ a : Σ T : V, G.Production T, (Q a.1 a.2)⁻¹ with hKsum
  have hK0 : 0 ≤ Ksum := Finset.sum_nonneg fun a _ => (inv_pos.2 (hQp a.1 a.2)).le
  set C0 : ℝ := |c| * (2 * Ksum) * (D0 + 1) with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  set u : G.Derivation s → ℝ := fun τ =>
    C0 * ((n τ + 1) ^ (k + 1) * ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q))
    with hu
  have hLnorm : ∀ a y, ‖L a y‖ ≤ ‖fderiv ℝ Φ y‖ := fun a y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    calc ‖L a y v‖ = ‖fderiv ℝ Φ y v a.1 a.2‖ := rfl
      _ ≤ ‖fderiv ℝ Φ y v a.1‖ := norm_le_pi_norm _ _
      _ ≤ ‖fderiv ℝ Φ y v‖ := norm_le_pi_norm _ _
      _ ≤ ‖fderiv ℝ Φ y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
  have hbound : ∀ τ y, y ∈ B → ‖g' τ y‖ ≤ u τ := by
    intro τ y hy
    obtain ⟨hup, hlo, -, hnorm, -⟩ := hball y hy
    have hsum := norm_prob_smul_sum_useCount_le hQp (fun T p => (hlo ⟨T, p⟩).le)
      (fun T p => (hup ⟨T, p⟩).le) (fun a => L a y) (fun a => (hLnorm a y).trans hnorm.le) τ
    have hXb : |X τ| ≤ |c| * (n τ + 1) ^ k :=
      (hX τ).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))
    rw [hg', norm_smul, Real.norm_eq_abs]
    calc |X τ| * ‖τ.prob (Φ y) • ∑ a : Σ T : V, G.Production T,
          (τ.useCount a : ℝ) • ((Φ y a.1 a.2)⁻¹ • L a y)‖
        ≤ (|c| * (n τ + 1) ^ k) * (2 * Ksum * (D0 + 1) * n τ *
            ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q)) :=
          mul_le_mul hXb hsum (norm_nonneg _) (by positivity)
      _ ≤ u τ := by
          rw [hu, hC0]
          have hnn : n τ ≤ n τ + 1 := by
            linarith
          have hpq : 0 ≤ (1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q :=
            mul_nonneg (pow_nonneg (by linarith) _) (Derivation.prob_nonneg hQ.1 τ)
          have : (n τ + 1) ^ k * n τ ≤ (n τ + 1) ^ (k + 1) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left hnn (by positivity)
          calc |c| * (n τ + 1) ^ k * (2 * Ksum * (D0 + 1) * n τ *
                ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q))
              = |c| * (2 * Ksum) * (D0 + 1) * ((n τ + 1) ^ k * n τ *
                  ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q)) := by ring
            _ ≤ |c| * (2 * Ksum) * (D0 + 1) * ((n τ + 1) ^ (k + 1) *
                  ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q)) := by
                gcongr
  -- summability of the dominating series and of the series at `ϑ(m)`
  have hnn : ∀ τ, 0 ≤ n τ := fun τ => Nat.cast_nonneg _
  have hexp_half : ∀ τ, (1 + ε) ^ DerivationLaw.nodeCount τ = Real.exp (t / 2 * n τ) := by
    intro τ
    rw [hε1, ← Real.exp_nat_mul, hn]
    ring_nf
  set A : ℝ := ((k + 1).factorial / (t / 2) ^ (k + 1) * Real.exp (t / 2)) with hA
  have hu_le : ∀ τ, u τ ≤ C0 * A * (τ.prob Q * Real.exp (t * n τ)) := by
    intro τ
    have hpow := Real.add_one_pow_le_exp (hnn τ) (half_pos ht) (k + 1)
    have hP := Derivation.prob_nonneg hQ.1 τ
    change C0 * ((n τ + 1) ^ (k + 1) * ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q)) ≤ _
    rw [hexp_half]
    calc C0 * ((n τ + 1) ^ (k + 1) * (Real.exp (t / 2 * n τ) * τ.prob Q))
        ≤ C0 * ((A * Real.exp (t / 2 * n τ)) * (Real.exp (t / 2 * n τ) * τ.prob Q)) := by
          gcongr
      _ = C0 * A * (τ.prob Q * (Real.exp (t / 2 * n τ) * Real.exp (t / 2 * n τ))) := by ring
      _ = C0 * A * (τ.prob Q * Real.exp (t * n τ)) := by
          rw [← Real.exp_add]; ring_nf
  have hu0 : ∀ τ, 0 ≤ u τ := fun τ => by
    rw [hu]
    exact mul_nonneg hC0nn (mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (by linarith) _) (Derivation.prob_nonneg hQ.1 τ)))
  have hsumu : Summable u :=
    Summable.of_nonneg_of_le hu0 hu_le ((hsumt s).mul_left (C0 * A))
  set A' : ℝ := (k.factorial / t ^ k * Real.exp t) with hA'
  have hsum0 : Summable fun τ => g τ ϑ0 := by
    refine Summable.of_norm_bounded ((hsumt s).mul_left (|c| * A')) fun τ => ?_
    have hpow := Real.add_one_pow_le_exp (hnn τ) ht k
    have hP := Derivation.prob_nonneg hQ.1 τ
    have hXb : |X τ| ≤ |c| * (n τ + 1) ^ k :=
      (hX τ).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))
    rw [hg]
    simp only [hΦ0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
    calc |X τ| * τ.prob Q ≤ (|c| * (A' * Real.exp (t * n τ))) * τ.prob Q := by
          gcongr
          exact hXb.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg c))
      _ = |c| * A' * (τ.prob Q * Real.exp (t * n τ)) := by ring
  have hT := hasFDerivAt_tsum_of_isPreconnected hsumu Metric.isOpen_ball
    (convex_ball ϑ0 r).isPreconnected hderiv hbound (Metric.mem_ball_self hr) hsum0
    (Metric.mem_ball_self hr)
  -- the expectation is the series near `ϑ(m)`
  have hFeq : (fun ϑ => ∫ τ, X τ ∂G.shareLaw cut γ (G.coordShares ϑ) s) =ᶠ[𝓝 ϑ0]
      fun y => ∑' τ, g τ y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y hy
    obtain ⟨hQy, -, hsuby⟩ := drawnChart_safe hadm cut (hball y hy).2.2.2.2
    rw [G.shareLaw_of_isProperLaw cut γ _ s hQy,
      integral_countable (integrable_of_abs_le_pow hQy hsuby hX)]
    refine tsum_congr fun τ => ?_
    rw [measureReal_def, RootConditioning.derivationMeasure_singleton G hQy hsuby,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hQy.1 τ), smul_eq_mul, mul_comm]
  have hFd := hT.congr_of_eventuallyEq hFeq
  refine ⟨hFd.differentiableAt, fun b => ?_⟩
  rw [hFd.fderiv]
  have hsumg' : Summable fun τ => g' τ ϑ0 :=
    Summable.of_norm_bounded hsumu fun τ => hbound τ ϑ0 (Metric.mem_ball_self hr)
  rw [show (∑' τ, g' τ ϑ0) (Pi.single b 1) =
      ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1 : G.CoordIdx → ℝ) (∑' τ, g' τ ϑ0) from rfl,
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1 : G.CoordIdx → ℝ)).map_tsum hsumg']
  -- the right-hand side as a series
  have hscore : ∀ τ : G.Derivation s, G.score cut γ m τ b = ∑ a : Σ T : V, G.Production T,
      (τ.useCount a : ℝ) * (G.chartCoordJacobian cut γ m a b / Q a.1 a.2) := fun τ => by
    rw [score_eq_pathStat hadm cut hm, pathStat_eq_sum_useCount]
  set Kb : ℝ := ∑ a : Σ T : V, G.Production T,
    |G.chartCoordJacobian cut γ m a b / Q a.1 a.2| with hKb
  have hXs : ∀ τ, |X τ * G.score cut γ m τ b| ≤
      (|c| * Kb) * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ (k + 1) := by
    intro τ
    have hsb : |G.score cut γ m τ b| ≤ Kb * n τ := abs_score_le_mul_nodeCount hadm cut hm τ b
    have hXb : |X τ| ≤ |c| * (n τ + 1) ^ k :=
      (hX τ).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))
    rw [abs_mul]
    calc |X τ| * |G.score cut γ m τ b| ≤ (|c| * (n τ + 1) ^ k) * (Kb * n τ) :=
          mul_le_mul hXb hsb (abs_nonneg _) (by positivity)
      _ ≤ (|c| * Kb) * (n τ + 1) ^ (k + 1) := by
          have : n τ ≤ n τ + 1 := by linarith
          have hK : 0 ≤ Kb := Finset.sum_nonneg fun a _ => abs_nonneg _
          rw [pow_succ]
          calc |c| * (n τ + 1) ^ k * (Kb * n τ) = (|c| * Kb) * ((n τ + 1) ^ k * n τ) := by ring
            _ ≤ (|c| * Kb) * ((n τ + 1) ^ k * (n τ + 1)) := by gcongr
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ,
    integral_countable (integrable_of_abs_le_pow hQ hQsub hXs)]
  refine tsum_congr fun τ => ?_
  rw [measureReal_def, RootConditioning.derivationMeasure_singleton G hQ hQsub,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ), smul_eq_mul, hscore]
  simp only [hg', hL, ContinuousLinearMap.apply_apply, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hΦ0]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chartCoordJacobian_apply]
  ring

end Skeleton

end PricedGrammars

/-! ### Expectations along rows that gain no production -/

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **Expectations converge along rows that gain no production.** Let `Q` be proper and
subcritical, let nonnegative rows `Q_x` tend to `Q` along a filter and vanish, eventually, wherever
`Q` does, and let `|X(τ)| ≤ c·(|τ| + 1)^k`. Then `Σ_τ X(τ)·Q_x(τ)` tends to `Σ_τ X(τ)·Q(τ)`, the
sums over the derivations from `s`. -/
theorem tendsto_tsum_mul_prob_of_support {ι : Type*} {l : Filter ι} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {Qx : ι → G.ProdFun}
    (h0 : ∀ᶠ x in l, ∀ R p, 0 ≤ Qx x R p) (hlim : Tendsto Qx l (𝓝 Q))
    (hz : ∀ᶠ x in l, ∀ R p, Q R p = 0 → Qx x R p = 0)
    {X : G.Derivation s → ℝ} {c : ℝ} {k : ℕ}
    (hX : ∀ τ, |X τ| ≤ c * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k) :
    Tendsto (fun x => ∑' τ, X τ * τ.prob (Qx x)) l (𝓝 (∑' τ, X τ * τ.prob Q)) := by
  obtain ⟨t, ht, hsumt⟩ := exists_summable_prob_mul_exp hQ hsub
  set ε := Real.exp (t / 2) - 1 with hεdef
  have hε1 : 1 + ε = Real.exp (t / 2) := by rw [hεdef]; ring
  have hε : 0 < ε := by
    rw [hεdef, sub_pos]; linarith [Real.add_one_le_exp (t / 2)]
  have hcoord : ∀ R p, Tendsto (fun x => Qx x R p) l (𝓝 (Q R p)) := fun R p =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R) p
  have hle : ∀ᶠ x in l, ∀ R p, Qx x R p ≤ (1 + ε) * Q R p := by
    refine eventually_all.2 fun R => eventually_all.2 fun p => ?_
    rcases (hQ.1 R p).eq_or_lt with h | h
    · filter_upwards [hz] with x hx
      rw [hx R p h.symm, ← h, mul_zero]
    · exact ((hcoord R p).eventually_lt_const (show Q R p < (1 + ε) * Q R p by nlinarith)).mono
        fun x hx => hx.le
  set n : G.Derivation s → ℝ := fun τ => (DerivationLaw.nodeCount τ : ℝ) with hn
  have hnn : ∀ τ, 0 ≤ n τ := fun τ => Nat.cast_nonneg _
  set A : ℝ := k.factorial / (t / 2) ^ k * Real.exp (t / 2) with hA
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun τ => |c| * A * (τ.prob Q * Real.exp (t * n τ)))
    ((hsumt s).mul_left (|c| * A)) (fun τ => ?_) ?_
  · refine Tendsto.const_mul _ ?_
    simp_rw [Derivation.prob_eq_prod_pow_useCount]
    exact tendsto_finsetProd _ fun R _ => tendsto_finsetProd _ fun p _ => (hcoord R p).pow _
  · filter_upwards [h0, hle] with x hx0 hx τ
    have hP0 : 0 ≤ τ.prob (Qx x) := Derivation.prob_nonneg hx0 τ
    have hP := Derivation.prob_nonneg hQ.1 τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
    have hpow := Real.add_one_pow_le_exp (hnn τ) (half_pos ht) k
    have hexp : (1 + ε) ^ DerivationLaw.nodeCount τ = Real.exp (t / 2 * n τ) := by
      rw [hε1, ← Real.exp_nat_mul, hn]
      ring_nf
    calc |X τ| * τ.prob (Qx x)
        ≤ (|c| * (n τ + 1) ^ k) * ((1 + ε) ^ DerivationLaw.nodeCount τ * τ.prob Q) :=
          mul_le_mul ((hX τ).trans (mul_le_mul_of_nonneg_right (le_abs_self c)
            (pow_nonneg (by linarith [hnn τ]) _))) (prob_le_pow_mul_prob hx0 hx τ) hP0
            (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [hnn τ]) _))
      _ ≤ (|c| * (A * Real.exp (t / 2 * n τ))) * (Real.exp (t / 2 * n τ) * τ.prob Q) := by
          rw [hexp]
          gcongr
      _ = |c| * A * (τ.prob Q * (Real.exp (t / 2 * n τ) * Real.exp (t / 2 * n τ))) := by ring
      _ = |c| * A * (τ.prob Q * Real.exp (t * n τ)) := by
          rw [← Real.exp_add]; ring_nf

/-- The expectation of a statistic of polynomial growth in the size is its sum against the
probabilities of the derivations, at proper subcritical rows. -/
theorem integral_eq_tsum_mul_prob {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {X : G.Derivation s → ℝ} {c : ℝ} {k : ℕ}
    (hX : ∀ τ, |X τ| ≤ c * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ k) :
    ∫ τ, X τ ∂G.derivationMeasure Q hQ s = ∑' τ, X τ * τ.prob Q := by
  rw [integral_countable (integrable_of_abs_le_pow hQ hsub hX)]
  refine tsum_congr fun τ => ?_
  rw [measureReal_def, RootConditioning.derivationMeasure_singleton G hQ hsub,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ), smul_eq_mul, mul_comm]

end Skeleton

end PricedGrammars
