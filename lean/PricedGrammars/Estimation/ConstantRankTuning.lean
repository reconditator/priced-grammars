/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.MinimumNormSolve
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
import PricedGrammars.Estimation.FiberLimitDependence
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.RankDeficientTuning
import PricedGrammars.Estimation.ResidualJacobianRank
import PricedGrammars.Estimation.SolvedChargeFiberChart
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The second-order tuning iterations under constant rank: the solution fiber, local convergence, and
  the gain below one

On a productive skeleton, at a positive charge with `C²` solved charges, take logits `ηtrue` and the
target `Γ̄^tgt = Γ̄(ηtrue)`, the solved charges at these logits, and suppose the residual Jacobian
has, at every point near `ηtrue`, the rank it has at `ηtrue`. Near `ηtrue` the set of rules whose
productions carry unequal solved charges through them can only grow (by continuity), and the rank
counts that set, so constant rank keeps every rule whose productions carry equal production charges
at `Γ̄^tgt` equal near `ηtrue` (`Skeleton.eventually_prodChargeFun_eq_of_rank`, in
`PricedGrammars.Estimation.ResidualJacobianRank`). So, under constant rank:

* the gauge-fixed slice of the solution fiber `{η : Γ̄(η) = Γ̄(ηtrue)}` inside a neighbourhood of
  `ηtrue` is the image of a smooth embedding of `ℝ^d`, `d = Σ_R (n_R − 1) − r`, `n_R` the number of
  productions of `R` and `r` the rank;
* from every start near `ηtrue`, the minimum-norm Gauss–Newton iteration `η ↦ η − J_res⁺ e_η`, with
  `e_η = Γ̄(η) − Γ̄^tgt` the residual and `J_res⁺` the pseudo-inverse of its Jacobian, converges
  quadratically to a point of the fiber, measured by the distance to the gauge orbit of that point;
* every Levenberg–Marquardt iteration with damping `0 ≤ μ_t ≤ K‖e_{η_t}‖`, positive where the
  residual is nonzero, converges superlinearly to a point of the fiber;
* the gain-`α` minimum-norm iteration `η ↦ η − α·J_res⁺ e_η`, `α ∈ (0, 1]`, converges to a point
  of the fiber linearly with factor `1 − α`: for every `ε > 0`, eventually
  `d_{t+1} ≤ (1 − α + ε)·d_t`, `d_t` the distance to the gauge orbit of the limit.

## Main results

### The solution fiber

* `Skeleton.exists_fiber_chart_of_rank` — the chart, on a productive skeleton at
  a positive charge, under constant rank on an open, gauge-invariant neighbourhood of `ηtrue`.
* `Skeleton.cutIf_fiber_chart_of_rank` — the chart at an admissible grammar, on either
  arm.
* `Skeleton.cutIf_lmIter_limit_depends_on_start_of_rank`,
  `Skeleton.cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank` — at an
  admissible grammar, with `r` the rank at `ηtrue` and `d > 0`, every neighbourhood of `ηtrue` holds
  two starts whose runs converge to fiber points with different shares.

### Local convergence of Gauss–Newton and Levenberg–Marquardt

* `Skeleton.exists_local_rank_structure_of_rank` — near `ηtrue`, a uniform bound for the
  minimum-norm solution of the linearised system and the continuity of the kernel.
* `Skeleton.exists_rankDeficient_constants_of_rank` — the local constants (Taylor, Lipschitz,
  minimum-norm bound, local error bound for the fiber, kernel continuity).
* `Skeleton.minNormGaussNewtonIter_rankDeficient_of_rank`,
  `Skeleton.lmIter_rankDeficient_of_rank` — quadratic and superlinear convergence, on a
  productive skeleton.
* `Skeleton.cutIf_minNormGaussNewtonIter_rankDeficient_of_rank`,
  `Skeleton.cutIf_lmIter_rankDeficient_of_rank` — at an admissible grammar, on either
  arm, with every iterate pricing safely (fixed point, proper, strictly positive and subcritical
  drawn rows).

### The gain below one

* `Skeleton.minNormGaussNewtonIter_gain_rankDeficient_of_rank` — the linear rate `1 − α` on a
  productive skeleton, run from
  the local constants above; `Skeleton.minNormGaussNewtonIter_gain_rankDeficient` below is derived
  from it.
* `Skeleton.cutIf_minNormGaussNewtonIter_gain_rankDeficient_of_rank` — at an
  admissible grammar, on either arm.

### The kind hypothesis of the rules

The same conclusions under a hypothesis read at the target only: every rule whose solved charges
through the productions are equal at `Γ̄(ηtrue)` has equal production charges at every state (at an
admissible grammar: every rule reachable from the start with at least two productions either carries
one charge and one multiset of references of the priced skeleton on all its productions, or has two
productions of different production charges at the target).

* `Skeleton.eventually_rank_residualJacobian_eq_of_kind` — that hypothesis keeps the rank constant.
* `Skeleton.exists_local_rank_structure`, `Skeleton.exists_rankDeficient_constants` — the rank
  structure and the local constants.
* `Skeleton.minNormGaussNewtonIter_rankDeficient`, `Skeleton.lmIter_rankDeficient`,
  `Skeleton.minNormGaussNewtonIter_gain_rankDeficient` — the three rates on a productive skeleton.
* `Skeleton.cutIf_minNormGaussNewtonIter_rankDeficient`, `Skeleton.cutIf_lmIter_rankDeficient`,
  `Skeleton.cutIf_minNormGaussNewtonIter_gain_rankDeficient` — at an admissible grammar, on either
  arm.

## Modeling decisions

* **Norms** as in `PricedGrammars.Estimation.RankDeficientTuning`: sup norms on logits and
  solved charges, flat dot products for the linear algebra of the steps.
* **The constant-rank hypothesis.** On a skeleton it is that the rank near `ηtrue` equals the rank
  at `ηtrue`; for the iterations at an admissible grammar it is an open neighbourhood of `ηtrue`
  with rank `r` on it; for the chart that neighbourhood is gauge-invariant too, since the
  neighbourhood of its conclusion is and lies inside it, so the rank clause of the conclusion
  restates the hypothesis on a smaller set. That the limit depends on the start asks the rank at
  `ηtrue` only.
* **The gauge quotient is the gauge-fixed slice**, and a submanifold of dimension `d` is the image
  of a smooth map of `EuclideanSpace ℝ (Fin d)` with injective derivative everywhere that is a
  topological embedding, as in `PricedGrammars.Estimation.SolvedChargeFiberChart`; that
  module's
  chart is cut down to a ball of its parameter space whose image lies in the given neighbourhood,
  and the ball is reparametrised onto the whole space.
* **The dimension count** `d = Σ_R (n_R − 1) − r` is taken in natural numbers.
* **The neighbourhood** of the convergence conclusions is a ball around `ηtrue`, chosen after the
  damping constant `K`.

## Scope

* Every statement is local near `ηtrue` at the exact target `Γ̄(ηtrue)`; inexact targets are not
  treated. For the chart and for convergence the constant-rank hypothesis is assumed, or obtained
  from the kind hypothesis of the rules; it is not derived from the grammar alone. Where the rank
  changes arbitrarily near `ηtrue` neither a chart nor convergence from every nearby start is
  claimed; that the limit depends on the start is claimed there too.
* The neighbourhoods are not described beyond what the statements say.
* The start-dependence statements choose their starts on the fiber, where the runs are constant.
* The gain statements carry no safety clause for the iterates; the safety clause is stated only for
  the Gauss–Newton and Levenberg–Marquardt iterations at an admissible grammar.

## Tags

Gauss–Newton, Levenberg–Marquardt, minimum-norm step, constant rank, solution fiber, gauge,
submanifold chart, local convergence, gain

-/

@[expose] public section
section FibreChart

open Filter Topology
open scoped BigOperators ContDiff

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

section Skeleton

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The solution fiber is a smooth submanifold of the gauge quotient under constant rank.** On a
productive skeleton, at a positive charge, with target the solved charges `E = Γ̄(ηtrue)` at logits
`ηtrue`: if the residual Jacobian has rank `r` on an open, gauge-invariant `U₁ ∋ ηtrue`, then with
`d = Σ_R (n_R − 1) − r`, `n_R` the number of productions of `R`, there are an open, gauge-invariant
`U ∋ ηtrue` on which the rank is `r` and a smooth map of `ℝ^d` with injective derivative everywhere,
a topological embedding, whose image is the gauge-fixed slice of the solution fiber inside `U`. -/
theorem exists_fiber_chart_of_rank (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (ηtrue : H.ProdFun) (r d : ℕ)
    (hrank : ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → H.gaugeShift η c ∈ U) ∧ ∀ η ∈ U, (H.residualJacobian γ η).rank = r)
    (hd : d = (∑ R : V, (H.n R - 1)) - r) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ (∀ η c, η ∈ U → H.gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, (H.residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → H.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ H.IsGaugeFixed η ∧
          H.momentMap γ η = H.momentMap γ ηtrue} := by
  classical
  obtain ⟨U₁, hU₁, hηU₁, hU₁g, hU₁r⟩ := hrank
  set E := H.momentMap γ ηtrue with hEdef
  have hE : ∀ R, 0 < E R := fun R => by
    obtain ⟨p⟩ := H.nonempty R
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  have hfix : H.IsNonnegFixedPoint γ (H.softmaxShare ηtrue) E :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
        (H.softmaxShare_pos ηtrue) hprod
  obtain ⟨piv, hpiv⟩ := exists_fiberPivot γ E
  obtain ⟨qs, hqs⟩ := exists_anchor piv (fiberDefect_momentMap hprod hγ ηtrue)
  have hS2 : ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 ↔
      (∃ p q : H.Production R, H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q) := by
    intro R
    have h := fiberCoeff_eq_zero_iff (H.softmaxShare_isShareNormalized ηtrue) hfix (R := R)
    constructor
    · intro ha
      by_contra hall
      push Not at hall
      exact ha (h.mpr hall (piv R))
    · intro hex
      refine hpiv R ?_
      by_contra hall
      push Not at hall
      obtain ⟨p, q, hpq⟩ := hex
      exact hpq (h.mp hall p q)
  -- the rank at `ηtrue` counts the rules with unequal values
  have hr : r = (Finset.univ.filter fun R : V => ∃ p q : H.Production R,
      H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q).card := by
    rw [← hU₁r ηtrue hηU₁]
    convert rank_residualJacobian hprod hγ ηtrue
  -- the chart on the free coordinates
  obtain ⟨U₀, hU₀, hηU₀, hU₀g, ψ₀, hψ₀, hψ₀inj, hψ₀emb, hψ₀range⟩ :=
    exists_fiber_chart hprod hγ ηtrue piv hpiv qs hqs
  have hcard : Fintype.card (Σ R, {p : H.Production R // p ≠ qs R ∧
      (H.fiberCoeff γ E R (piv R) ≠ 0 → p ≠ piv R)}) = d := by
    rw [Fintype.card_sigma]
    have h1 : ∀ R, Fintype.card {p : H.Production R // p ≠ qs R ∧
        (H.fiberCoeff γ E R (piv R) ≠ 0 → p ≠ piv R)} =
        H.n R - 1 - if H.fiberCoeff γ E R (piv R) ≠ 0 then 1 else 0 :=
      fun R => card_chartFree (qs R) (piv R) _ (hqs R)
    rw [Finset.sum_congr rfl fun R _ => h1 R, Finset.sum_tsub_distrib]
    · rw [hd, hr, ← Finset.card_filter]
      congr 2
      exact Finset.filter_congr fun R _ => hS2 R
    · intro R _
      split_ifs with ha
      · obtain ⟨p, q, hpq⟩ := (hS2 R).mp ha
        have h2 : 1 < H.n R := Fintype.one_lt_card_iff.mpr ⟨p, q, fun h => hpq (by rw [h])⟩
        omega
      · exact Nat.zero_le _
  -- the transport to `Fin d`
  set e := Fintype.equivFinOfCardEq hcard with he
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm with hL
  set ψ₁ := ψ₀ ∘ L with hψ₁def
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := hψ₀.comp L.contDiff
  have hψ₁emb : IsEmbedding ψ₁ := hψ₀emb.comp L.toHomeomorph.isEmbedding
  have hψ₁range : Set.range ψ₁ = {η | η ∈ U₀ ∧ H.IsGaugeFixed η ∧ H.momentMap γ η = E} := by
    rw [hψ₁def, L.surjective.range_comp, hψ₀range]
  have hψ₁inj : ∀ x, Function.Injective (fderiv ℝ ψ₁ x) := by
    intro x
    have hfd : fderiv ℝ (ψ₀ ∘ L) x = (fderiv ℝ ψ₀ (L x)).comp
        (L.toContinuousLinearEquiv : _ →L[ℝ] _) :=
      ContinuousLinearEquiv.comp_right_fderiv L.toContinuousLinearEquiv
    rw [hψ₁def, hfd, ContinuousLinearMap.coe_comp]
    exact (hψ₀inj _).comp L.injective
  -- a ball of the chart around the representative of `ηtrue` lands in `U₁`
  have hc0 : H.gaugeCenter ηtrue ∈ Set.range ψ₁ := by
    rw [hψ₁range]
    exact ⟨hU₀g ηtrue _ hηU₀, isGaugeFixed_gaugeCenter ηtrue, momentMap_gaugeCenter γ ηtrue⟩
  obtain ⟨x₀, hx₀⟩ := hc0
  have hx₀U₁ : x₀ ∈ ψ₁ ⁻¹' U₁ := by
    rw [Set.mem_preimage, hx₀]
    exact hU₁g ηtrue _ hηU₁
  obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.mp (hU₁.preimage hψ₁.continuous) x₀ hx₀U₁
  obtain ⟨t, ht, hteq⟩ := hψ₁emb.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := x₀) (ε := ε))
  set f := OpenPartialHomeomorph.univBall x₀ ε with hfdef
  have hfrange : Set.range f = Metric.ball x₀ ε := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source x₀ ε, ← hfdef,
      f.image_source_eq_target, hfdef, OpenPartialHomeomorph.univBall_target x₀ hε]
  have hfC : ContDiff ℝ ∞ f := OpenPartialHomeomorph.contDiff_univBall
  have hfinj : ∀ x, Function.Injective (fderiv ℝ f x) := by
    intro x
    have hfx : f x ∈ Metric.ball x₀ ε := hfrange ▸ Set.mem_range_self x
    have hsymm : DifferentiableAt ℝ f.symm (f x) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hfx)).differentiableAt (by simp)
    have hdf : DifferentiableAt ℝ f x := (hfC.differentiable (by simp)).differentiableAt
    have hid : f.symm ∘ f = id := by
      funext y
      exact f.left_inv (by rw [hfdef, OpenPartialHomeomorph.univBall_source]; trivial)
    have hcomp := fderiv_comp x hsymm hdf
    rw [hid, fderiv_id] at hcomp
    intro a b hab
    have := congrArg (fderiv ℝ f.symm (f x)) hab
    simpa [← ContinuousLinearMap.comp_apply, ← hcomp] using this
  refine ⟨U₁ ∩ U₀ ∩ H.gaugeCenter ⁻¹' t,
    (hU₁.inter hU₀).inter (ht.preimage (contDiff_gaugeCenter (n := 0)).continuous), ?_,
    fun η c hη => ⟨⟨hU₁g η c hη.1.1, hU₀g η c hη.1.2⟩, ?_⟩, fun η hη => hU₁r η hη.1.1,
    ψ₁ ∘ f, hψ₁.comp hfC, fun x => ?_,
    hψ₁emb.comp (f.isOpenEmbedding (OpenPartialHomeomorph.univBall_source x₀ ε)).isEmbedding,
    ?_⟩
  · refine ⟨⟨hηU₁, hηU₀⟩, ?_⟩
    change H.gaugeCenter ηtrue ∈ t
    rw [← hx₀]
    change x₀ ∈ ψ₁ ⁻¹' t
    rw [hteq]
    exact Metric.mem_ball_self hε
  · change H.gaugeCenter (H.gaugeShift η c) ∈ t
    rw [gaugeCenter_gaugeShift]
    exact hη.2
  · rw [fderiv_comp x (hψ₁.differentiable (by simp)).differentiableAt
      (hfC.differentiable (by simp)).differentiableAt, ContinuousLinearMap.coe_comp]
    exact (hψ₁inj _).comp (hfinj x)
  · rw [Set.range_comp, hfrange]
    ext η
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyr : ψ₁ y ∈ Set.range ψ₁ := Set.mem_range_self y
      rw [hψ₁range] at hyr
      refine ⟨⟨⟨hballε hy, hyr.1⟩, ?_⟩, hyr.2⟩
      rw [gaugeCenter_of_isGaugeFixed hyr.2.1]
      change y ∈ ψ₁ ⁻¹' t
      rw [hteq]
      exact hy
    · rintro ⟨⟨⟨-, hη₀⟩, hηt⟩, hfx, hW⟩
      have hηr : η ∈ Set.range ψ₁ := by
        rw [hψ₁range]
        exact ⟨hη₀, hfx, hW⟩
      obtain ⟨y, rfl⟩ := hηr
      refine ⟨y, ?_, rfl⟩
      rw [← hteq]
      change ψ₁ y ∈ t
      rwa [gaugeCenter_of_isGaugeFixed hfx] at hηt

end Skeleton

/-! ### The admissible grammar, on either arm -/

section Admissible

variable [DecidableEq V]

open Classical in
/-- **The solution fiber is a smooth submanifold of the gauge quotient under constant rank**, at an
admissible grammar, on either arm (the priced skeleton `G.cutIf cut`), target the solved charges
`Γ̄(ηtrue)` at logits `ηtrue`: if the residual Jacobian has rank `r` on an open, gauge-invariant
neighbourhood of `ηtrue`, then with `d = Σ_R (n_R − 1) − r`, `n_R` the number of productions of `R`,
there are an open, gauge-invariant `U ∋ ηtrue` on which the residual Jacobian has rank `r`, and a
smooth map of `ℝ^d` with injective derivative everywhere, a topological embedding, whose image is
the gauge-fixed slice of the solution fiber inside `U`. -/
theorem cutIf_fiber_chart_of_rank (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r d : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → G.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ G.IsGaugeFixed η ∧
          (G.cutIf cut).momentMap γ η = (G.cutIf cut).momentMap γ ηtrue} :=
  exists_fiber_chart_of_rank (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos ηtrue r d hrank hd

open Classical in
/-- **The limit of the Levenberg–Marquardt iteration depends on the start, by the rank at the
target.** At an admissible grammar, on either arm, with target the solved charges `Γ̄(ηtrue)` at
logits `ηtrue`: if the residual Jacobian has rank `r` at `ηtrue` and `d = Σ_R (n_R − 1) − r` is
positive, `n_R` the number of productions of `R`, then for every damping rule every neighbourhood of
`ηtrue` holds two starts whose runs (gain one) converge to the gauge orbits of two fiber points with
different shares. The rank near `ηtrue` is not assumed constant: the two starts lie on the fiber. -/
theorem cutIf_lmIter_limit_depends_on_start_of_rank (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r d : ℕ)
    (hrank : ((G.cutIf cut).residualJacobian γ ηtrue).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) :
    ∀ damp : ℕ → G.ProdFun → ℝ,
      ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀' t)
            {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
        (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact cutIf_lmIter_limit_depends_on_start G s γ hadm cut ηtrue r d
    (hrank.symm.trans (cutIf_rank_residualJacobian_eq_card G s γ hadm cut ηtrue))
    hd hdpos

open Classical in
/-- **The limit of the minimum-norm Gauss–Newton iteration depends on the start, by the rank at the
target.** At an admissible grammar, on either arm, with target the solved charges `Γ̄(ηtrue)` at
logits `ηtrue`: if the residual Jacobian has rank `r` at `ηtrue` and `d = Σ_R (n_R − 1) − r` is
positive, `n_R` the number of productions of `R`, then at every gain every neighbourhood of `ηtrue`
holds two starts whose runs converge to the gauge orbits of two fiber points with different shares.
The rank near `ηtrue` is not assumed constant: the two starts lie on the fiber. -/
theorem cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r d : ℕ)
    (hrank : ((G.cutIf cut).residualJacobian γ ηtrue).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) (α : ℝ) :
    ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
      (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
      (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
          {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀' t)
          {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
      (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact cutIf_minNormGaussNewtonIter_limit_depends_on_start G s γ hadm cut ηtrue r d
    (hrank.symm.trans (cutIf_rank_residualJacobian_eq_card G s γ hadm cut ηtrue))
    hd hdpos α

end Admissible

end Skeleton

end PricedGrammars

end FibreChart

section LocalConvergence

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### Block rows -/

/-- **Extension by zero along one chosen column per block.** Let `pc i` choose a column in each
block and let `β` be a vector on the blocks satisfying `P`. A matrix applied to the extension of `β`
by zero to all columns is the matrix of the chosen columns applied to `β`. -/
theorem _root_.Matrix.mulVec_extendAlong_eq {ι n : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (P : ι → Prop) [DecidablePred P] (pc : ∀ i, κ i)
    (β : {i // P i} → ℝ) (J : Matrix n (Σ i, κ i) ℝ) :
    J *ᵥ (fun a => if h : P a.1 then (if a.2 = pc a.1 then β ⟨a.1, h⟩ else 0) else 0) =
      (Matrix.of fun S (i : {i // P i}) => J S ⟨i.1, pc i.1⟩) *ᵥ β := by
  funext S
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Matrix.of_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h0 : ∑ i : {i // ¬ P i}, ∑ p : κ i.1, J S ⟨i.1, p⟩ *
      (if h : P i.1 then (if p = pc i.1 then β ⟨i.1, h⟩ else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => by simp [dif_neg i.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dif_pos i.2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The extension by zero of a vector along one chosen column per block has the same dot product
with itself as the vector. -/
theorem _root_.Matrix.dotProduct_self_extendAlong {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (P : ι → Prop) [DecidablePred P] (pc : ∀ i, κ i)
    (β : {i // P i} → ℝ) :
    (fun a : Σ i, κ i => if h : P a.1 then (if a.2 = pc a.1 then β ⟨a.1, h⟩ else 0) else 0) ⬝ᵥ
        (fun a : Σ i, κ i => if h : P a.1 then (if a.2 = pc a.1 then β ⟨a.1, h⟩ else 0) else 0) =
      β ⬝ᵥ β := by
  simp only [dotProduct, Fintype.sum_sigma]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h0 : ∑ i : {i // ¬ P i}, ∑ p : κ i.1,
      (if h : P i.1 then (if p = pc i.1 then β ⟨i.1, h⟩ else 0) else 0) *
      (if h : P i.1 then (if p = pc i.1 then β ⟨i.1, h⟩ else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => by simp [dif_neg i.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dif_pos i.2, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **Orthogonality to block rows is stable.** Let `ℓ`, `ℓ'` be families of rows over the blocks
with `ℓ'` nonzero on every block satisfying `P`. Every `k` orthogonal to `ℓ` on each such block has
a `k'` orthogonal to `ℓ'` on each such block with
`(k − k')·(k − k') ≤ (Σ_{P i} |ℓ'_i − ℓ_i|² / |ℓ'_i|²)·(k·k)`. -/
theorem _root_.exists_blockwise_orthogonal_near {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (P : ι → Prop) [DecidablePred P] (ℓ ℓ' : ∀ i, κ i → ℝ)
    (hℓ' : ∀ i, P i → 0 < ∑ p, ℓ' i p ^ 2) (k : (Σ i, κ i) → ℝ)
    (hk : ∀ i, P i → ∑ p, ℓ i p * k ⟨i, p⟩ = 0) :
    ∃ k' : (Σ i, κ i) → ℝ, (∀ i, P i → ∑ p, ℓ' i p * k' ⟨i, p⟩ = 0) ∧
      (k - k') ⬝ᵥ (k - k') ≤ (∑ i, if P i then
        (∑ p, (ℓ' i p - ℓ i p) ^ 2) / (∑ p, ℓ' i p ^ 2) else 0) * (k ⬝ᵥ k) := by
  set t : ι → ℝ := fun R => ∑ q, ℓ' R q * k ⟨R, q⟩ with htdef
  set N : ι → ℝ := fun R => ∑ q, ℓ' R q ^ 2 with hNdef
  set k' : (Σ i, κ i) → ℝ := fun a =>
    k a - if P a.1 then t a.1 / N a.1 * ℓ' a.1 a.2 else 0 with hk'def
  refine ⟨k', fun R hR => ?_, ?_⟩
  · have hN := (hℓ' R hR).ne'
    simp only [hk'def, if_pos hR, mul_sub, Finset.sum_sub_distrib]
    have : ∑ p, ℓ' R p * (t R / N R * ℓ' R p) = t R / N R * N R := by
      rw [hNdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this, div_mul_cancel₀ _ hN]
    exact sub_self _
  · have hdiff : (k - k') ⬝ᵥ (k - k') = ∑ R, if P R then t R ^ 2 / N R else 0 := by
      simp only [dotProduct, Fintype.sum_sigma, hk'def, Pi.sub_apply, sub_sub_cancel]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hR : P R
      · have hN := (hℓ' R hR).ne'
        simp only [if_pos hR]
        have : ∑ p, t R / N R * ℓ' R p * (t R / N R * ℓ' R p) = (t R / N R) ^ 2 * N R := by
          rw [hNdef, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [this]
        field_simp
      · simp [if_neg hR]
    rw [hdiff, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases hR : P R
    · have hN := hℓ' R hR
      simp only [if_pos hR]
      have htR : t R = ∑ q, (ℓ' R q - ℓ R q) * k ⟨R, q⟩ := by
        have h0 := hk R hR
        simp only [htdef, sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      have hcs : t R ^ 2 ≤ (∑ q, (ℓ' R q - ℓ R q) ^ 2) * ∑ q, k ⟨R, q⟩ ^ 2 := by
        rw [htR]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hkR : ∑ q, k ⟨R, q⟩ ^ 2 ≤ k ⬝ᵥ k := by
        simp only [dotProduct, Fintype.sum_sigma]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun R' =>
          ∑ q, k ⟨R', q⟩ * k ⟨R', q⟩) (fun R' _ => Finset.sum_nonneg fun q _ =>
            mul_self_nonneg _) (Finset.mem_univ R))
        exact Finset.sum_congr rfl fun q _ => sq _
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN]
      calc t R ^ 2 ≤ (∑ q, (ℓ' R q - ℓ R q) ^ 2) * ∑ q, k ⟨R, q⟩ ^ 2 := hcs
        _ ≤ (∑ q, (ℓ' R q - ℓ R q) ^ 2) * (k ⬝ᵥ k) :=
            mul_le_mul_of_nonneg_left hkR (Finset.sum_nonneg fun q _ => sq_nonneg _)
    · simp [if_neg hR]

/-! ### The Jacobian near a point of constant rank -/

section Local

variable [DecidableEq (Σ R : V, H.Production R)]

open Classical in
/-- **The residual Jacobian near a point of constant rank.** On a productive skeleton, at a positive
charge with `C¹` solved charges, let the residual Jacobian `J_res` have, at every point near the
logits `ηtrue`, the rank it has at `ηtrue`. Then near `ηtrue`: every value `J_res x` is also
`J_res x'` with `x'·x' ≤ c·(J_res x)·(J_res x)` (one `c`); and a vector killed by `J_res` at `η` is
within `ω(η, η')` (in squared flat length, relative) of a vector killed by `J_res` at `η'`, where
`ω` is continuous on the diagonal and vanishes there. -/
theorem exists_local_rank_structure_of_rank (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hW : ContDiff ℝ 1 (H.momentMap γ)) (ηtrue : H.ProdFun)
    (hrank : ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank) :
    ∃ r > 0, ∃ c ≥ 0, ∃ ω : H.ProdFun → H.ProdFun → ℝ,
      (∀ η, dist η ηtrue < r → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
          H.residualJacobian γ η *ᵥ x ∧
          x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x))) ∧
      (∀ η η', dist η ηtrue < r → dist η' ηtrue < r → ∀ k, H.residualJacobian γ η *ᵥ k = 0 →
          ∃ k', H.residualJacobian γ η' *ᵥ k' = 0 ∧ (k - k') ⬝ᵥ (k - k') ≤ ω η η' * (k ⬝ᵥ k)) ∧
      (∀ η, dist η ηtrue < r →
        ContinuousAt (fun z : H.ProdFun × H.ProdFun => ω z.1 z.2) (η, η) ∧ ω η η = 0) := by
  classical
  set E := H.momentMap γ ηtrue with hEdef
  set P : V → Prop := fun R => ∃ p q : H.Production R,
      H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q
    with hPdef
  set M : H.ProdFun → Matrix V V ℝ := fun η => (1 - H.solverJacobian γ (H.softmaxShare η))⁻¹
    with hMdef
  set L : H.ProdFun → H.ProdFun := fun η => H.logitSource γ (H.softmaxShare η) with hLdef
  set J : H.ProdFun → Matrix V (Σ R : V, H.Production R) ℝ := fun η => H.residualJacobian γ η
    with hJdef
  have hM : ∀ η, IsUnit (M η).det := fun η => isUnit_det_inv_one_sub_solverJacobian hprod hγ η
  have hJ : ∀ η S R p, J η S ⟨R, p⟩ = M η S R * L η R p := fun η S R p =>
    residualJacobian_apply_eq_mul hprod hγ η S R p
  have hloc := eventually_prodChargeFun_eq_of_rank hprod hγ hW.continuous hrank
  have hP : ∀ η, (∀ R, (∀ p q : H.Production R, H.prodChargeFun γ E R p =
      H.prodChargeFun γ E R q) → ∀ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p =
          H.prodChargeFun γ (H.momentMap γ η) R q) →
      ∀ R, ¬ P R → ∀ p, L η R p = 0 := by
    intro η hη R hR p
    by_contra hne
    obtain ⟨p', q', h⟩ := (exists_logitSource_ne_zero_iff hprod hγ η R).mp ⟨p, hne⟩
    have hR' : ∀ p q : H.Production R, H.prodChargeFun γ E R p = H.prodChargeFun γ E R q
        := by
      intro p q
      by_contra h'
      exact hR ⟨p, q, h'⟩
    exact h (hη R hR' p' q')
  -- the columns and rows chosen at `ηtrue`
  have hne : ∀ R, Nonempty (H.Production R) := fun R =>
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
  have hLtrue : ∀ R, P R → ∃ p, L ηtrue R p ≠ 0 := fun R hR =>
    (exists_logitSource_ne_zero_iff hprod hγ ηtrue R).mpr hR
  set pc : ∀ R, H.Production R := fun R => if h : P R then (hLtrue R h).choose else (hne R).some
    with hpcdef
  have hpc : ∀ R, P R → L ηtrue R (pc R) ≠ 0 := fun R h => by
    simp only [hpcdef, dif_pos h]
    exact (hLtrue R h).choose_spec
  have hMcol : ∀ R, ∃ S, M ηtrue S R ≠ 0 := by
    intro R
    by_contra hall
    push Not at hall
    have h0 : M ηtrue *ᵥ Pi.single R 1 = 0 := by
      funext S
      rw [mulVec_single_one]
      exact hall S
    have := congrFun (eq_zero_of_mulVec_eq_zero (hM ηtrue).ne_zero h0) R
    simp at this
  choose Srow hSrow using hMcol
  have hJtrue : ∀ R, P R → J ηtrue (Srow R) ⟨R, pc R⟩ ≠ 0 := fun R h => by
    rw [hJ]
    exact mul_ne_zero (hSrow R) (hpc R h)
  have hJc : Continuous J := continuous_residualJacobian hW
  have hentry : ∀ S a, Continuous fun η => J η S a := fun S a =>
    (continuous_apply a).comp ((continuous_apply S).comp hJc)
  -- the chosen entries stay nonzero near `ηtrue`
  have hev1 : ∀ᶠ η in 𝓝 ηtrue, ∀ R, P R → J η (Srow R) ⟨R, pc R⟩ ≠ 0 := by
    refine eventually_all.mpr fun R => ?_
    by_cases hR : P R
    · exact ((hentry (Srow R) ⟨R, pc R⟩).continuousAt.eventually_ne (hJtrue R hR)).mono
        fun η h _ => h
    · exact Eventually.of_forall fun η h => absurd h hR
  -- the column matrix and its uniform injectivity
  set C : H.ProdFun → Matrix V {R // P R} ℝ := fun η => Matrix.of fun S R => J η S ⟨R.1, pc R.1⟩
    with hCdef
  have hCc : Continuous C := continuous_matrix fun S R => hentry S _
  set lift : ({R // P R} → ℝ) → (Σ R : V, H.Production R) → ℝ := fun β a =>
    if h : P a.1 then (if a.2 = pc a.1 then β ⟨a.1, h⟩ else 0) else 0 with hliftdef
  have hlift_mul : ∀ η β, J η *ᵥ lift β = C η *ᵥ β := fun η β =>
    Matrix.mulVec_extendAlong_eq P pc β (J η)
  have hlift_dot : ∀ β, lift β ⬝ᵥ lift β = β ⬝ᵥ β := fun β =>
    Matrix.dotProduct_self_extendAlong P pc β
  have hCinj : ∀ β, C ηtrue *ᵥ β = 0 → β = 0 := by
    intro β hβ
    rw [← hlift_mul] at hβ
    have hker := (mulVec_eq_zero_iff_of_factor (hM ηtrue) (hJ ηtrue) (hP ηtrue hloc.self_of_nhds)
      (fun R _ => hSrow R) (lift β)).mp hβ
    funext R
    have h := hker R.1 R.2
    rw [Finset.sum_eq_single (pc R.1)] at h
    · simp only [hliftdef, dif_pos R.2, if_true] at h
      exact (mul_eq_zero.mp h).resolve_left (hJtrue R.1 R.2)
    · intro p _ hp
      simp only [hliftdef, dif_pos R.2, if_neg hp, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  obtain ⟨lam, hlam, hev2⟩ := eventually_coercive hCc hCinj
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hev1.and hev2).and hloc)
  -- the rows of the blocks
  set ℓ : H.ProdFun → ∀ R, H.Production R → ℝ := fun η R p => J η (Srow R) ⟨R, p⟩ with hℓdef
  have hrowM : ∀ η, dist η ηtrue < r → ∀ R, P R → M η (Srow R) R ≠ 0 := fun η hη R hR => by
    have h := (hball hη).1.1 R hR
    rw [hJ] at h
    exact left_ne_zero_of_mul h
  have hcolL : ∀ η, dist η ηtrue < r → ∀ R, P R → L η R (pc R) ≠ 0 := fun η hη R hR => by
    have h := (hball hη).1.1 R hR
    rw [hJ] at h
    exact right_ne_zero_of_mul h
  have hker : ∀ η, dist η ηtrue < r → ∀ u, J η *ᵥ u = 0 ↔
      ∀ R, P R → ∑ p : H.Production R, ℓ η R p * u ⟨R, p⟩ = 0 := fun η hη u =>
    mulVec_eq_zero_iff_of_factor (hM η) (hJ η) (hP η (hball hη).2) (hrowM η hη) u
  have hℓpos : ∀ η, dist η ηtrue < r → ∀ R, P R → 0 < ∑ p : H.Production R, ℓ η R p ^ 2 := by
    intro η hη R hR
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun p => ℓ η R p ^ 2)
      (fun p _ => sq_nonneg _) (Finset.mem_univ (pc R)))
    exact pow_two_pos_of_ne_zero ((hball hη).1.1 R hR)
  set ω : H.ProdFun → H.ProdFun → ℝ := fun η η' => ∑ R, if P R then
      (∑ p : H.Production R, (ℓ η' R p - ℓ η R p) ^ 2) / (∑ p : H.Production R, ℓ η' R p ^ 2) else 0
    with hωdef
  refine ⟨r, hr, lam⁻¹, (inv_pos.mpr hlam).le, ω, ?_, ?_, ?_⟩
  · -- the uniform bound for the minimum-norm solution
    intro η hη x
    set β : {R // P R} → ℝ := fun R =>
      (∑ p : H.Production R.1, L η R.1 p * x ⟨R.1, p⟩) / L η R.1 (pc R.1) with hβ
    have hJx : J η *ᵥ x = C η *ᵥ β :=
      mulVec_eq_col_of_factor (hJ η) (hP η (hball hη).2) (hcolL η hη) x
    refine ⟨lift β, by rw [hlift_mul, ← hJx], ?_⟩
    rw [hlift_dot, hJx]
    have h := (hball hη).1.2 β
    rw [inv_mul_eq_div, le_div_iff₀ hlam]
    linarith
  · -- continuity of the kernel
    intro η η' hη hη' k hk
    obtain ⟨k', hk', hle⟩ := exists_blockwise_orthogonal_near P (ℓ η) (ℓ η') (hℓpos η' hη') k
      ((hker η hη k).mp hk)
    exact ⟨k', (hker η' hη' k').mpr hk', hle⟩
  · -- `ω` on the diagonal
    intro η hη
    refine ⟨?_, ?_⟩
    · have hℓc : ∀ R p, Continuous fun η : H.ProdFun => ℓ η R p := fun R p =>
        hentry (Srow R) ⟨R, p⟩
      change Tendsto _ _ _
      refine tendsto_finsetSum _ fun R _ => ?_
      by_cases hR : P R
      · simp only [if_pos hR]
        refine ContinuousAt.div ?_ ?_ (hℓpos η hη R hR).ne'
        · exact (continuous_finsetSum _ fun p _ => (((hℓc R p).comp continuous_snd).sub
            ((hℓc R p).comp continuous_fst)).pow 2).continuousAt
        · exact (continuous_finsetSum _ fun p _ =>
            ((hℓc R p).comp continuous_snd).pow 2).continuousAt
      · simp only [if_neg hR]
        exact continuousAt_const
    · simp only [hωdef, sub_self]
      refine Finset.sum_eq_zero fun R _ => ?_
      split_ifs
      · simp
      · rfl

end Local

/-! ### The local constants -/

section Setup

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The local constants of a rank-deficient zero-residual problem.** On a productive skeleton, at
a positive charge with `C²` solved charges, with target the solved charges `Γ̄^tgt = Γ̄(ηtrue)` at
logits `ηtrue`, let the residual Jacobian have, at every point near `ηtrue`, the rank it has at
`ηtrue`. Then on a ball of radius `ρ > 0` about `ηtrue`: the solved charges obey a second-order
Taylor bound (`L₂`) and are Lipschitz (`L₁`); every value of the residual Jacobian is the image of a
vector bounded by it (`c`); every point is within `K_E·‖e_η‖` of the fiber over `Γ̄^tgt`, with
`e_η = Γ̄(η) − Γ̄^tgt` the residual; and a vector killed by the Jacobian at one point is within `ω`
of a vector killed at another, `ω` continuous on the diagonal and zero there. -/
theorem exists_rankDeficient_constants_of_rank (hprod : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hW : ContDiff ℝ 2 (H.momentMap γ))
    (ηtrue : H.ProdFun)
    (hrank : ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank) :
    ∃ ρ > 0, ∃ L₂ ≥ 0, ∃ L₁ ≥ 0, ∃ c ≥ 0, ∃ KE ≥ 0, ∃ ω : H.ProdFun → H.ProdFun → ℝ,
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
        ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
          L₂ * ‖η' - η‖ ^ 2) ∧
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
        ‖H.momentMap γ η - H.momentMap γ η'‖ ≤ L₁ * ‖η - η'‖) ∧
      (∀ η, dist η ηtrue < ρ → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
        H.residualJacobian γ η *ᵥ x ∧
        x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x))) ∧
      (∀ η, dist η ηtrue < ρ → ∃ ηb, H.momentMap γ ηb = H.momentMap γ ηtrue ∧
        ‖η - ηb‖ ≤ KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖) ∧
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ → ∀ k, H.residualJacobian γ η *ᵥ k = 0 →
        ∃ k', H.residualJacobian γ η' *ᵥ k' = 0 ∧ (k - k') ⬝ᵥ (k - k') ≤ ω η η' * (k ⬝ᵥ k)) ∧
      (∀ η, dist η ηtrue < ρ →
        ContinuousAt (fun z : H.ProdFun × H.ProdFun => ω z.1 z.2) (η, η) ∧ ω η η = 0) := by
  classical
  obtain ⟨rT, hrT, L₂, hL₂, hT⟩ := exists_taylor_near hW ηtrue
  obtain ⟨rS, hrS, c, hc, ω, hσ, hker, hω⟩ :=
    exists_local_rank_structure_of_rank hprod hγ (hW.of_le (by norm_num)) ηtrue hrank
  obtain ⟨piv, hpiv⟩ := exists_fiberPivot γ (H.momentMap γ ηtrue)
  obtain ⟨rE, hrE, KE, hKE, hEb⟩ :=
    exists_norm_fiberProjection_sub_le hprod hγ hW.continuous ηtrue piv
  have hE0 : ∀ R, 0 < H.momentMap γ ηtrue R := fun R => by
    obtain ⟨p⟩ := H.nonempty R
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  obtain ⟨L₁, tL, htL, hlip⟩ :=
    ((hW.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (x := ηtrue)).exists_lipschitzOnWith
  obtain ⟨rL, hrL, hballL⟩ := Metric.mem_nhds_iff.mp htL
  refine ⟨min (min rT rS) (min rE rL), lt_min (lt_min hrT hrS) (lt_min hrE hrL), L₂, hL₂, L₁,
    L₁.coe_nonneg, c, hc, KE, hKE, ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun η η' hη hη' => hT η η' (lt_of_lt_of_le hη ((min_le_left _ _).trans
      (min_le_left _ _))) (lt_of_lt_of_le hη' ((min_le_left _ _).trans (min_le_left _ _)))
  · intro η η' hη hη'
    have h1 : η ∈ tL := hballL (lt_of_lt_of_le hη ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : η' ∈ tL := hballL (lt_of_lt_of_le hη' ((min_le_right _ _).trans (min_le_right _ _)))
    exact hlip.norm_sub_le h1 h2
  · exact fun η hη => hσ η (lt_of_lt_of_le hη ((min_le_left _ _).trans (min_le_right _ _)))
  · intro η hη
    have hηE : dist η ηtrue < rE := lt_of_lt_of_le hη ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨hhalf, hle⟩ := hEb η hηE
    refine ⟨H.fiberProjection γ (H.momentMap γ ηtrue) piv η, ?_, ?_⟩
    · refine (momentMap_eq_iff_fiberDefect_eq_zero hprod hγ hE0 _).mpr (funext fun R => ?_)
      exact fiberDefect_fiberProjection η (fiberCoeff_piv_ne_zero_or hpiv R)
        (lt_of_lt_of_le (by norm_num) (hhalf R))
    · rw [norm_sub_rev]
      exact hle
  · exact fun η η' hη hη' => hker η η' (lt_of_lt_of_le hη ((min_le_left _ _).trans
      (min_le_right _ _))) (lt_of_lt_of_le hη' ((min_le_left _ _).trans (min_le_right _ _)))
  · exact fun η hη => hω η (lt_of_lt_of_le hη ((min_le_left _ _).trans (min_le_right _ _)))

end Setup

/-! ### The two iterations -/

section TwoIterations

variable [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] {γ ηtrue : H.ProdFun}

omit [DecidableEq V] in
/-- **Quadratic local convergence of the minimum-norm Gauss–Newton iteration without full rank.** On
a productive skeleton, at a positive charge with `C²` solved charges, with target the solved charges
`Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`, let the residual Jacobian have, at every point near `ηtrue`,
the rank it has at `ηtrue`. Then from every start in a ball about `ηtrue`, the minimum-norm
Gauss–Newton iteration (gain one) converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance
`d_t` to the gauge orbit of `ηlim` tends to `0` and `d_{t+1} ≤ C·d_t²`. -/
theorem minNormGaussNewtonIter_rankDeficient_of_rank (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hW : ContDiff ℝ 2 (H.momentMap γ))
    (hrank : ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U, ∃ ηlim : H.ProdFun,
      H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ t)
        {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ t, Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ (t + 1))
          {η | H.IsGaugeShift ηlim η} ≤
        C * Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ t)
          {η | H.IsGaugeShift ηlim η} ^ 2 := by
  obtain ⟨ρ, hρ, L₂, hL₂, L₁, hL₁, c, hc, KE, hKE, ω, hT, hlip, hσ, hE, -, -⟩ :=
    exists_rankDeficient_constants_of_rank hprod hγ hW ηtrue hrank
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set A := Real.sqrt c * Real.sqrt (Fintype.card V) with hAdef
  set B := L₂ * A ^ 2 + Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set Φ : H.ProdFun → ℝ := fun η => ‖H.solvedChargeResidual γ E η‖ with hΦdef
  have hΦc : Continuous Φ := by
    have : Φ = fun η => ‖H.momentMap γ η - E‖ := by
      funext η
      simp only [hΦdef, hres]
    rw [this]
    exact (hW.continuous.sub continuous_const).norm
  have hΦx : Φ ηtrue = 0 := by
    change ‖H.solvedChargeResidual γ E ηtrue‖ = 0
    rw [hres, hEdef, sub_self, norm_zero]
  obtain ⟨r, hr, hrρ, r₁, hr₁, hball, hball₁⟩ :=
    exists_radii (β := 1 / 2) (M := 2) (fun _ => norm_nonneg _) hΦc.continuousAt hΦx hρ hA hKE
      hB (by norm_num) (by norm_num)
  refine ⟨Metric.ball ηtrue r₁, Metric.isOpen_ball, Metric.mem_ball_self hr₁, fun η₀ hη₀ => ?_⟩
  set x := H.minNormGaussNewtonIter γ E 1 η₀ with hxdef
  have hstep : ∀ t, dist (x t) ηtrue < r → ‖x (t + 1) - x t‖ ≤ A * Φ (x t) ∧
      Φ (x (t + 1)) ≤ B * Φ (x t) ^ 2 := by
    intro t ht
    have h := minNormGaussNewtonStep_bounds hc hL₂ hKE hT hσ hE zero_le_one le_rfl
      (hball (x t) ht).1
    rw [sub_self, zero_mul, zero_add] at h
    exact h
  have hgf : ∀ t, H.IsGaugeFixed (x (t + 1) - x t) := fun t => by
    rw [hxdef, minNormGaussNewtonIter_succ, minNormGaussNewtonStep_eq, add_sub_cancel_left,
      one_smul]
    exact isGaugeFixed_minNormGaussNewtonDirection γ E _
  obtain ⟨hs0, hs1⟩ := hball₁ η₀ hη₀
  obtain ⟨xl, hxl, htend, hrate⟩ := exists_quadratic_limit hW.continuous hrρ hA hB hL₁.le hlip
    hstep hgf hs1 hs0
  exact ⟨xl, hxl, htend, _, hrate⟩

/-- **Superlinear local convergence of Levenberg–Marquardt without full rank.** On a productive
skeleton, at a positive charge with `C²` solved charges, with target the solved charges `Γ̄^tgt =
Γ̄(ηtrue)` at logits `ηtrue`, let the residual Jacobian have, at every point near `ηtrue`, the rank
it has at `ηtrue`. Then for a damping constant `K ≥ 0` there is a ball about `ηtrue` from every
start of which every Levenberg–Marquardt iteration (gain one) with damping `0 ≤ μ_t ≤ K·‖e_{η_t}‖`,
positive where the residual `e_{η_t}` is nonzero, converges up to gauge to logits `ηlim` with
`Γ̄(ηlim) = Γ̄^tgt`: the distance `d_t` to the gauge orbit of `ηlim` tends to `0` and `d_{t+1} ≤
e_t·d_t` with `e_t → 0`. -/
theorem lmIter_rankDeficient_of_rank (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hW : ContDiff ℝ 2 (H.momentMap γ))
    (hrank : ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U,
      ∀ damp : ℕ → H.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
          damp t η ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ∧
          (H.solvedChargeResidual γ (H.momentMap γ ηtrue) η ≠ 0 → 0 < damp t η)) →
        ∃ ηlim : H.ProdFun, H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ t)
            {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t,
            Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | H.IsGaugeShift ηlim η} ≤
              e t * Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ t)
                {η | H.IsGaugeShift ηlim η} := by
  obtain ⟨ρ, hρ, L₂, hL₂, L₁, hL₁, c, hc, KE, hKE, ω, hT, hlip, hσ, hE, -, -⟩ :=
    exists_rankDeficient_constants_of_rank hprod hγ hW ηtrue hrank
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set A := Real.sqrt c * Real.sqrt (Fintype.card V) with hAdef
  set B := L₂ * A ^ 2 + Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 +
    K * c * Real.sqrt (Fintype.card V) with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set Φ : H.ProdFun → ℝ := fun η => ‖H.solvedChargeResidual γ E η‖ with hΦdef
  have hΦc : Continuous Φ := by
    have : Φ = fun η => ‖H.momentMap γ η - E‖ := by
      funext η
      simp only [hΦdef, hres]
    rw [this]
    exact (hW.continuous.sub continuous_const).norm
  have hΦx : Φ ηtrue = 0 := by
    change ‖H.solvedChargeResidual γ E ηtrue‖ = 0
    rw [hres, hEdef, sub_self, norm_zero]
  obtain ⟨r, hr, hrρ, r₁, hr₁, hball, hball₁⟩ :=
    exists_radii (β := 1 / 2) (M := 2) (fun _ => norm_nonneg _) hΦc.continuousAt hΦx hρ hA hKE
      hB (by norm_num) (by norm_num)
  refine ⟨Metric.ball ηtrue r₁, Metric.isOpen_ball, Metric.mem_ball_self hr₁,
    fun η₀ hη₀ damp hdamp => ?_⟩
  set x := H.lmIter γ E damp 1 η₀ with hxdef
  have hstep : ∀ t, dist (x t) ηtrue < r → ‖x (t + 1) - x t‖ ≤ A * Φ (x t) ∧
      Φ (x (t + 1)) ≤ B * Φ (x t) ^ 2 := by
    intro t ht
    obtain ⟨h0, hK', hpos⟩ := hdamp t (x t)
    rw [hxdef, lmIter_succ]
    exact lmStep_bounds hc hL₂ hKE hK hT hσ hE h0 hK' hpos (hball (x t) ht).1
  have hgf : ∀ t, H.IsGaugeFixed (x (t + 1) - x t) := fun t => by
    rw [hxdef, lmIter_succ]
    exact isGaugeFixed_lmStep_sub E _ (hdamp t _).2.2
  obtain ⟨hs0, hs1⟩ := hball₁ η₀ hη₀
  obtain ⟨xl, hxl, htend, hrate⟩ := exists_quadratic_limit hW.continuous hrρ hA hB hL₁.le hlip
    hstep hgf hs1 hs0
  refine ⟨xl, hxl, htend, fun t => 8 * A * B * L₁ ^ 2 *
    Metric.infDist (x t) {η | H.IsGaugeShift xl η}, ?_, fun t => ?_⟩
  · simpa using htend.const_mul (8 * A * B * L₁ ^ 2)
  · refine (hrate t).trans (le_of_eq ?_)
    ring

end TwoIterations

/-! ### The admissible grammar, on either arm -/

section Admissible

variable [DecidableEq V]

/-- **Quadratic local convergence of the minimum-norm Gauss–Newton iteration at an admissible
grammar, under constant rank**, on either arm (the priced skeleton `G.cutIf cut`), target the solved
charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`. If the residual Jacobian has rank `r` on an open
neighbourhood of `ηtrue`, there is an open `U ∋ ηtrue` such that from every start in `U` the
minimum-norm Gauss–Newton iteration (gain one) converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`,
the distance `d_t` to the gauge orbit of `ηlim` tending to `0` with `d_{t+1} ≤ C·d_t²`; and every
iterate at every gain prices safely: the solved charges at its shares are a fixed point and the
drawn rows are proper, strictly positive and subcritical. -/
theorem cutIf_minNormGaussNewtonIter_rankDeficient_of_rank (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∃ ηlim : G.ProdFun,
          (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
            C * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ^ 2) ∧
        ∀ (α' : ℝ) (t : ℕ),
          (G.cutIf cut).IsNonnegFixedPoint γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))
              ((G.cutIf cut).chargedLfp γ
                ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter
                  γ ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsProperLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsPositiveLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsSubcriticalLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) := by
  obtain ⟨U₁, hU₁, hηU₁, hU₁r⟩ := hrank
  obtain ⟨U, hU, hmem, hconv⟩ := minNormGaussNewtonIter_rankDeficient_of_rank
    (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos
    (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (eventually_rank_residualJacobian_eq hU₁ hηU₁ hU₁r)
  refine ⟨U, hU, hmem, fun η₀ h₀ => ⟨hconv η₀ h₀, fun α' t => ?_⟩⟩
  have hm : G.IsShareVector ((G.cutIf cut).softmaxShare
      ((G.cutIf cut).minNormGaussNewtonIter γ
        ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t)) :=
    ⟨(G.cutIf cut).softmaxShare_pos _,
      (G.cutIf cut).softmaxShare_isShareNormalized _⟩
  exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos
    ((G.cutIf cut).softmaxShare_pos _) (G.cutIf_productive cut hadm.productive),
    drawnChart_safe hadm cut hm⟩

/-- **Superlinear local convergence of Levenberg–Marquardt at an admissible grammar, under constant
rank**, on either arm (the priced skeleton `G.cutIf cut`), target the solved charges
`Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`. If the residual Jacobian has rank `r` on an open
neighbourhood of `ηtrue`, then for every damping constant `K ≥ 0` there is an open `U ∋ ηtrue` such
that from every start in `U`, every Levenberg–Marquardt iteration (gain one) with damping
`0 ≤ μ_t ≤ K·‖e_{η_t}‖`, positive where the residual `e_{η_t}` is nonzero, converges up to gauge to
logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance `d_t` to the gauge orbit of `ηlim` tends to `0`
and `d_{t+1} ≤ e_t·d_t` with `e_t → 0`; and every iterate of every damping rule and gain prices
safely: the solved charges at its shares are a fixed point and the drawn rows are proper, strictly
positive and subcritical. -/
theorem cutIf_lmIter_rankDeficient_of_rank (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖ ∧
            ((G.cutIf cut).solvedChargeResidual γ ((G.cutIf cut).momentMap
                γ ηtrue) η ≠
              0 → 0 < damp t η)) →
          ∃ ηlim : G.ProdFun,
            (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
            Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
            ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
              e t * Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ),
          (G.cutIf cut).IsNonnegFixedPoint γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))
              ((G.cutIf cut).chargedLfp γ
                ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                  ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsProperLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsPositiveLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsSubcriticalLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) := by
  obtain ⟨U₁, hU₁, hηU₁, hU₁r⟩ := hrank
  obtain ⟨U, hU, hmem, hconv⟩ := lmIter_rankDeficient_of_rank (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    hadm.charge_pos (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (eventually_rank_residualJacobian_eq hU₁ hηU₁ hU₁r) hK
  refine ⟨U, hU, hmem, fun η₀ h₀ => ⟨hconv η₀ h₀, fun damp α' t => ?_⟩⟩
  have hm : G.IsShareVector ((G.cutIf cut).softmaxShare
      ((G.cutIf cut).lmIter γ ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) :=
    ⟨(G.cutIf cut).softmaxShare_pos _,
      (G.cutIf cut).softmaxShare_isShareNormalized _⟩
  exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos
    ((G.cutIf cut).softmaxShare_pos _) (G.cutIf_productive cut hadm.productive),
    drawnChart_safe hadm cut hm⟩

end Admissible

end Skeleton

end PricedGrammars

end LocalConvergence

section GainBelowOne

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### A geometric bound for the tail -/

/-- **Sums of terms under a geometric majorant.** If `a i ≤ A Φ i` and `Φ (i + 1) ≤ ρ Φ i` for all
`i`, with `A ≥ 0`, `0 ≤ ρ < 1` and `Φ t ≥ 0`, then every finite sum of the terms from `t` on is at
most `A Φ t / (1 − ρ)`. -/
theorem _root_.sum_range_le_of_le_mul_geometric {a Φ : ℕ → ℝ} {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (t : ℕ) (hΦ0 : 0 ≤ Φ t) (ha : ∀ i, a i ≤ A * Φ i)
    (hΦ : ∀ i, Φ (i + 1) ≤ ρ * Φ i) (N : ℕ) :
    ∑ j ∈ Finset.range N, a (t + j) ≤ A * Φ t * (1 / (1 - ρ)) := by
  have hgeom : ∀ j, Φ (t + j) ≤ ρ ^ j * Φ t := fun j =>
    le_geom (u := fun j => Φ (t + j)) hρ0 j fun i _ => hΦ (t + i)
  calc ∑ j ∈ Finset.range N, a (t + j)
      ≤ ∑ j ∈ Finset.range N, A * Φ t * ρ ^ j := Finset.sum_le_sum fun j _ =>
        (ha _).trans (by
          calc A * Φ (t + j) ≤ A * (ρ ^ j * Φ t) := mul_le_mul_of_nonneg_left (hgeom j) hA
            _ = A * Φ t * ρ ^ j := by ring)
    _ = A * Φ t * ∑ j ∈ Finset.range N, ρ ^ j := by rw [Finset.mul_sum]
    _ ≤ A * Φ t * (1 / (1 - ρ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA hΦ0)
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hρ0 hρ1
        simpa using this

section Gain

variable [DecidableEq (Σ R : V, H.Production R)] {γ ηtrue : H.ProdFun}

/-- **Linear local convergence of the gain-`α` minimum-norm iteration without full rank.** On a
productive skeleton, at a positive charge with `C²` solved charges, with target the solved charges
`Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`, let the residual Jacobian have, at every point near `ηtrue`,
the rank it has at `ηtrue`, and let `α ∈ (0, 1]`. Then from every start in a ball about `ηtrue`, the
gain-`α` minimum-norm iteration converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance
`d_t` to the gauge orbit of `ηlim` tends to `0` and, for every `ε > 0`, eventually `d_{t+1} ≤ (1 − α
+ ε)·d_t`. -/
theorem minNormGaussNewtonIter_gain_rankDeficient_of_rank (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hW : ContDiff ℝ 2 (H.momentMap γ))
    (hrank : ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U, ∃ ηlim : H.ProdFun,
      H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ t)
        {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
        Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ (t + 1))
            {η | H.IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ t)
            {η | H.IsGaugeShift ηlim η} := by
  obtain ⟨ρ, hρ, L₂, hL₂, L₁, hL₁, c, hc, KE, hKE, ω, hT, hlip, hσ, hE, hker, hω⟩ :=
    exists_rankDeficient_constants_of_rank hprod hγ hW ηtrue hrank
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set sV := Real.sqrt (Fintype.card V) with hsV
  set A := Real.sqrt c * sV with hAdef
  set B := L₂ * A ^ 2 + sV * L₂ * KE ^ 2 with hBdef
  have hsV0 : 0 ≤ sV := Real.sqrt_nonneg _
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set Φ : H.ProdFun → ℝ := fun η => ‖H.solvedChargeResidual γ E η‖ with hΦdef
  have hΦc : Continuous Φ := by
    have : Φ = fun η => ‖H.momentMap γ η - E‖ := by
      funext η
      simp only [hΦdef, hres]
    rw [this]
    exact (hW.continuous.sub continuous_const).norm
  have hΦx : Φ ηtrue = 0 := by
    change ‖H.solvedChargeResidual γ E ηtrue‖ = 0
    rw [hres, hEdef, sub_self, norm_zero]
  obtain ⟨r, hr, hrρ, r₁, hr₁, hball, hball₁⟩ :=
    exists_radii (β := α / 2) (M := 2 / α) (fun _ => norm_nonneg _) hΦc.continuousAt hΦx hρ hA
      hKE hB (by positivity) (by positivity)
  refine ⟨Metric.ball ηtrue r₁, Metric.isOpen_ball, Metric.mem_ball_self hr₁, fun η₀ hη₀ => ?_⟩
  set x := H.minNormGaussNewtonIter γ E α η₀ with hxdef
  set sv : ℕ → (Σ R : V, H.Production R) → ℝ := fun t =>
    MoorePenrose.matrixPseudoInverse (H.residualJacobian γ (x t)) *ᵥ
      H.solvedChargeResidual γ E (x t) with hsvdef
  have hxs : ∀ t, x (t + 1) = x t - α • Sigma.curry (sv t) := fun t => by
    rw [hxdef, minNormGaussNewtonIter_succ, minNormGaussNewtonStep_eq,
      minNormGaussNewtonDirection_eq, smul_neg, ← sub_eq_add_neg]
  have hstep : ∀ t, dist (x t) ηtrue < r → ‖x (t + 1) - x t‖ ≤ A * Φ (x t) ∧
      Φ (x (t + 1)) ≤ (1 - α) * Φ (x t) + B * Φ (x t) ^ 2 := fun t ht =>
    minNormGaussNewtonStep_bounds hc hL₂ hKE hT hσ hE hα0.le hα1 (hball (x t) ht).1
  have hgf : ∀ t, H.IsGaugeFixed (x (t + 1) - x t) := fun t => by
    have hd := isGaugeFixed_minNormGaussNewtonDirection γ E (x t)
    have hsv : H.IsGaugeFixed (Sigma.curry (sv t)) := fun R => by
      have := hd R
      simp only [minNormGaussNewtonDirection_eq, Pi.neg_apply, Finset.sum_neg_distrib,
        neg_eq_zero] at this
      exact this
    rw [hxs t, sub_sub_cancel_left]
    intro R
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hsv R, mul_zero, neg_zero]
  obtain ⟨hs0, hs1⟩ := hball₁ η₀ hη₀
  obtain ⟨xl, hWxl, hxlr, hxl, hin, hcontr, htail, hgft, htend, hd⟩ :=
    exists_fiber_limit (q := 1 - α) hW.continuous hA hB (by linarith) (by linarith) hstep hgf
      (by rw [sub_sub_cancel]; exact hs1) (by rw [sub_sub_cancel]; exact hs0)
  refine ⟨xl, hWxl, htend, fun ε hε => ?_⟩
  set O := {η | H.IsGaugeShift xl η} with hOdef
  set ρg := (1 + (1 - α)) / 2 with hρg
  have hρg0 : 0 ≤ ρg := by rw [hρg]; linarith
  have hρg1 : ρg < 1 := by rw [hρg]; linarith
  have h1ρg : 1 / (1 - ρg) = 2 / α := by
    rw [hρg, show 1 - (1 + (1 - α)) / 2 = α / 2 by ring, one_div_div]
  have hinρ : ∀ t, dist (x t) ηtrue < ρ := fun t => (hin t).trans hrρ
  have hxlρ : dist xl ηtrue < ρ := lt_of_le_of_lt hxlr hrρ
  have hsvlen : ∀ t, ‖WithLp.toLp 2 (sv t)‖ ≤ A * Φ (x t) := fun t => by
    have h1 := norm_toLp_le_of_dotProduct_le
      (MoorePenrose.matrixPseudoInverse_dotProduct_le hc (hσ (x t) (hinρ t))
          (H.solvedChargeResidual γ E (x t)))
    refine h1.trans ?_
    rw [hAdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_card_mul _) (Real.sqrt_nonneg _)
  have hsum : ∀ t N, ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (sv (t + j))‖ ≤
      A * Φ (x t) * (2 / α) := fun t N => by
    have h := sum_range_le_of_le_mul_geometric (a := fun i => ‖WithLp.toLp 2 (sv i)‖)
      (Φ := fun i => Φ (x i)) hA hρg0 hρg1 t (norm_nonneg _) hsvlen hcontr N
    rwa [h1ρg] at h
  -- the displacement is the sum of the later steps
  have huncurry_add : ∀ a b : H.ProdFun,
      Sigma.uncurry (a + b) = Sigma.uncurry a + Sigma.uncurry b := fun a b => rfl
  have htele : ∀ t N, Sigma.uncurry (x t - x (t + N)) =
      ∑ j ∈ Finset.range N, α • sv (t + j) := by
    intro t N
    induction N with
    | zero =>
      funext a
      simp [Sigma.uncurry]
    | succ N ih =>
      have hsplit : x t - x (t + (N + 1)) = (x t - x (t + N)) + α • Sigma.curry (sv (t + N)) := by
        rw [show t + (N + 1) = t + N + 1 by ring, hxs (t + N)]
        abel
      rw [hsplit, huncurry_add, ih, Finset.sum_range_succ]
      rfl
  have hunc : Continuous fun y : H.ProdFun => Sigma.uncurry y :=
    continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1)
  -- the rate
  set δ := ε / (8 * (α * A * L₁) + 1) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδε : α * (4 * δ * A * L₁) ≤ ε / 2 := by
    rw [hδdef]
    have hpos : 0 < 8 * (α * A * L₁) + 1 := by positivity
    rw [show α * (4 * (ε / (8 * (α * A * L₁) + 1)) * A * L₁) =
      ε * (4 * (α * A * L₁)) / (8 * (α * A * L₁) + 1) by ring, div_le_iff₀ hpos]
    linarith [mul_nonneg (mul_nonneg hα0.le hA) hL₁.le]
  obtain ⟨hωc, hω0⟩ := hω xl hxlρ
  obtain ⟨θ, hθ, hθω⟩ := Metric.continuousAt_iff.mp hωc (δ ^ 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hxl θ hθ
  set κ := sV * L₂ * 4 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hdsmall : ∀ᶠ t in atTop, α * (Real.sqrt c * κ * Metric.infDist (x t) O) ≤ ε / 2 := by
    have hlim : Tendsto (fun t => α * (Real.sqrt c * κ * Metric.infDist (x t) O)) atTop (𝓝 0) := by
      simpa using (htend.const_mul (Real.sqrt c * κ)).const_mul α
    exact hlim.eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop N₀, hdsmall] with t ht hdt
  -- the kernel moves little along the tail
  have hωt : ∀ j, ω (x t) (x (t + j)) ≤ δ ^ 2 := by
    intro j
    have hz : dist (x t, x (t + j)) (xl, xl) < θ := by
      rw [Prod.dist_eq]
      exact max_lt (hN₀ t ht) (hN₀ (t + j) (by omega))
    have := hθω hz
    rw [hω0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  -- the objects at `x t`
  set η := x t with hηdef
  set J := H.residualJacobian γ η with hJdef
  set u := Sigma.uncurry (η - xl) with hudef
  set P := MoorePenrose.matrixPseudoInverse J with hPdef
  set ρ' := H.momentMap γ xl - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (xl - η) with hρ'def
  have hρ' : ‖ρ'‖ ≤ L₂ * ‖xl - η‖ ^ 2 := hT η xl (hinρ t) hxlρ
  have hJu : J *ᵥ u = fderiv ℝ (H.momentMap γ) η (η - xl) := by
    rw [hJdef, residualJacobian_mulVec, hudef, Sigma.curry_uncurry]
  have he : H.solvedChargeResidual γ E η = J *ᵥ u - ρ' := by
    rw [hres, hJu, hρ'def, hEdef, ← hWxl,
      show xl - η = -(η - xl) by abel, map_neg]
    abel
  set k := u - P *ᵥ (J *ᵥ u) with hkdef
  have hsvt : sv t = P *ᵥ (J *ᵥ u) - P *ᵥ ρ' := by
    simp only [hsvdef]
    rw [← hηdef, ← hJdef, ← hPdef, he, mulVec_sub]
  have hus : u - sv t = k + P *ᵥ ρ' := by
    rw [hsvt, hkdef]
    abel
  have hk : J *ᵥ k = 0 := by
    rw [hkdef, mulVec_sub, MoorePenrose.mulVec_matrixPseudoInverse_mulVec J ⟨u, rfl⟩, sub_self]
  have hkk : k ⬝ᵥ k = k ⬝ᵥ u := by
    have h0 : (P *ᵥ (J *ᵥ u)) ⬝ᵥ k = 0 :=
      MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero J _ hk
    calc k ⬝ᵥ k = k ⬝ᵥ (u - P *ᵥ (J *ᵥ u)) := by rw [hkdef]
      _ = k ⬝ᵥ u := by rw [dotProduct_sub, dotProduct_comm k (P *ᵥ (J *ᵥ u)), h0, sub_zero]
  -- the kernel component of the displacement
  have hks : ∀ j, |k ⬝ᵥ sv (t + j)| ≤ δ * ‖WithLp.toLp 2 k‖ * ‖WithLp.toLp 2 (sv (t + j))‖ := by
    intro j
    obtain ⟨k', hk', hkk'⟩ := hker η (x (t + j)) (hinρ t) (hinρ (t + j)) k hk
    exact abs_dotProduct_matrixPseudoInverse_le hk' hδ0.le
      (hkk'.trans (mul_le_mul_of_nonneg_right (hωt j)
        (Matrix.GaussNewton.dotProduct_self_nonneg k))) _
  have hu : Tendsto (fun N => ∑ j ∈ Finset.range N, α • sv (t + j)) atTop (𝓝 u) := by
    have h1 : Tendsto (fun N => x (t + N)) atTop (𝓝 xl) :=
      hxl.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have h2 : Continuous fun y : H.ProdFun => Sigma.uncurry (η - y) :=
      hunc.comp (continuous_const.sub continuous_id)
    refine ((h2.tendsto xl).comp h1).congr fun N => ?_
    rw [Function.comp_apply, hηdef, htele t N]
  have hklen : ‖WithLp.toLp 2 k‖ ≤ 2 * δ * A * Φ η := by
    refine (norm_toLp_le_of_dotProduct_self_eq_of_tendsto hα0.le hδ0.le (hsum t) hks hu
      hkk).trans (le_of_eq ?_)
    rw [hηdef]
    field_simp
  -- the curvature term
  have hPρ : ‖WithLp.toLp 2 (P *ᵥ ρ')‖ ≤ Real.sqrt c * (sV * (L₂ * ‖xl - η‖ ^ 2)) := by
    refine (norm_toLp_le_of_dotProduct_le
      (MoorePenrose.matrixPseudoInverse_dotProduct_le hc (hσ η (hinρ t)) ρ')).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_toLp_le_sqrt_card_mul _).trans ?_)
      (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left hρ' hsV0
  -- assemble
  set d := Metric.infDist η O with hddef
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hηxl : ‖η - xl‖ ≤ 2 * d := (hd t).2
  have hΦη : Φ η ≤ L₁ * (2 * d) := by
    change ‖H.solvedChargeResidual γ E η‖ ≤ _
    rw [hres, hEdef, ← hWxl]
    exact (hlip η xl (hinρ t) hxlρ).trans (mul_le_mul_of_nonneg_left hηxl hL₁.le)
  have hconv : x (t + 1) = (1 - α) • η + α • (η - Sigma.curry (sv t)) := by
    rw [hxs t, smul_sub, sub_smul, one_smul]
    abel
  have h1 : Metric.infDist (x (t + 1)) O ≤ (1 - α) * d +
      α * Metric.infDist (η - Sigma.curry (sv t)) O := by
    rw [hconv]
    exact infDist_convex_le (ηtrue := xl) hα0.le hα1 _ _
  have h2 : Metric.infDist (η - Sigma.curry (sv t)) O ≤ ‖WithLp.toLp 2 (u - sv t)‖ := by
    refine (Metric.infDist_le_dist_of_mem (mem_gaugeOrbit_self H xl)).trans ?_
    rw [dist_eq_norm]
    have : η - Sigma.curry (sv t) - xl = Sigma.curry (u - sv t) := by
      funext R p
      simp only [hudef, Pi.sub_apply, Sigma.curry, Sigma.uncurry]
      ring
    rw [this]
    exact norm_sigmaCurry_le _
  have h3 : ‖WithLp.toLp 2 (u - sv t)‖ ≤
      2 * δ * A * (L₁ * (2 * d)) + Real.sqrt c * (sV * (L₂ * (2 * d) ^ 2)) := by
    rw [hus, WithLp.toLp_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hk2 : 2 * δ * A * Φ η ≤ 2 * δ * A * (L₁ * (2 * d)) :=
        mul_le_mul_of_nonneg_left hΦη (mul_nonneg (mul_nonneg (by norm_num) hδ0.le) hA)
      exact hklen.trans hk2
    · have hn : ‖xl - η‖ ≤ 2 * d := by
        rw [norm_sub_rev]
        exact hηxl
      have hsq : ‖xl - η‖ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      exact hPρ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq hL₂) hsV0) (Real.sqrt_nonneg _))
  calc Metric.infDist (x (t + 1)) O
      ≤ (1 - α) * d + α * (2 * δ * A * (L₁ * (2 * d)) +
          Real.sqrt c * (sV * (L₂ * (2 * d) ^ 2))) :=
        h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (h2.trans h3) hα0.le) _)
    _ = (1 - α) * d + (α * (4 * δ * A * L₁)) * d +
          (α * (Real.sqrt c * κ * d)) * d := by rw [hκ]; ring
    _ ≤ (1 - α) * d + ε / 2 * d + ε / 2 * d :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδε hd0))
          (mul_le_mul_of_nonneg_right hdt hd0)
    _ = (1 - α + ε) * d := by ring

end Gain

/-! ### The admissible grammar, on either arm -/

section Admissible

variable [DecidableEq V]

/-- **Linear local convergence of the gain-`α` minimum-norm iteration at an admissible grammar,
under constant rank**, on either arm (the priced skeleton `G.cutIf cut`), target the solved charges
`Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`, gain `α ∈ (0, 1]`. If the residual Jacobian has rank `r` on
an open neighbourhood of `ηtrue`, there is an open `U ∋ ηtrue` such that from every start in `U` the
gain-`α` minimum-norm iteration converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance
`d_t` to the gauge orbit of `ηlim` tends to `0` and, for every `ε > 0`, eventually
`d_{t+1} ≤ (1 − α + ε)·d_t`. -/
theorem cutIf_minNormGaussNewtonIter_gain_rankDeficient_of_rank (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U, ∃ ηlim : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter
            γ ((G.cutIf cut).momentMap γ ηtrue) α η₀ (t + 1))
            {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η} := by
  obtain ⟨U₁, hU₁, hηU₁, hU₁r⟩ := hrank
  exact minNormGaussNewtonIter_gain_rankDeficient_of_rank (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    hadm.charge_pos (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (eventually_rank_residualJacobian_eq hU₁ hηU₁ hU₁r) hα0 hα1

end Admissible

end Skeleton

end PricedGrammars

end GainBelowOne

section UnderKind

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### The kind hypothesis of the rules as a case of constant rank -/

section Kind

variable [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] {γ ηtrue : H.ProdFun}

omit [DecidableEq V] in
/-- **The kind hypothesis of the rules keeps the rank constant.** On a productive skeleton, at a
positive charge with continuous solved charges, let every rule whose solved charges through the
productions are all equal at the solved charges `Γ̄(ηtrue)` at logits `ηtrue` have equal production
charges at every state. Then the residual Jacobian has, at every point near `ηtrue`, the rank it has
at `ηtrue`. -/
theorem eventually_rank_residualJacobian_eq_of_kind
    (hprod : H.Productive) (hγ : H.IsPositiveCharge γ)
    (hWc : Continuous (H.momentMap γ))
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ R q) :
    ∀ᶠ η in 𝓝 ηtrue,
      (H.residualJacobian γ η).rank = (H.residualJacobian γ ηtrue).rank := by
  classical
  have hpwc : ∀ R (p : H.Production R), Continuous fun η : H.ProdFun =>
      H.prodChargeFun γ (H.momentMap γ η) R p := by
    intro R p
    simp only [prodChargeFun_apply]
    exact continuous_const.add (continuous_finsetSum _ fun S _ =>
      continuous_const.mul ((continuous_apply S).comp hWc))
  have hopen : ∀ᶠ η in 𝓝 ηtrue, ∀ R, (∃ p q : H.Production R,
      H.prodChargeFun γ (H.momentMap γ ηtrue) R p ≠
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ η) R q := by
    refine eventually_all.mpr fun R => ?_
    by_cases hR : ∃ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p ≠
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q
    · obtain ⟨p, q, hpq⟩ := hR
      exact (((hpwc R p).sub (hpwc R q)).continuousAt.eventually_ne
        (sub_ne_zero.mpr hpq)).mono fun η h _ => ⟨p, q, sub_ne_zero.mp h⟩
    · exact Eventually.of_forall fun η h => absurd h hR
  filter_upwards [hopen] with η hη
  rw [rank_residualJacobian hprod hγ, rank_residualJacobian hprod hγ]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨p, q, h⟩ => ?_, hη R⟩
  by_contra hc
  push Not at hc
  exact h (hfirst R hc _ p q)

omit [DecidableEq V] in
open Classical in
/-- **The residual Jacobian near a point of constant rank.** On a productive skeleton, at a positive
charge with `C¹` solved charges, let every rule whose production charges at the solved charges
`Γ̄(ηtrue)` at logits `ηtrue` are equal have equal production charges at every state. Then near
`ηtrue`: every value `J_res x` of the residual Jacobian `J_res` is also `J_res x'` with
`x'·x' ≤ c·(J_res x)·(J_res x)` (one `c`); and a vector killed by `J_res` at `η` is within
`ω(η, η')` (in squared flat length, relative) of a vector killed by `J_res` at `η'`, where `ω` is
continuous on the diagonal and vanishes there. -/
theorem exists_local_rank_structure (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hΓ : ContDiff ℝ 1 (H.momentMap γ)) (ηtrue : H.ProdFun)
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ
          R q) :
    ∃ r > 0, ∃ c ≥ 0, ∃ ω : H.ProdFun → H.ProdFun → ℝ,
      (∀ η, dist η ηtrue < r → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
          H.residualJacobian γ η *ᵥ x ∧
          x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x))) ∧
      (∀ η η', dist η ηtrue < r → dist η' ηtrue < r → ∀ k, H.residualJacobian γ η *ᵥ k = 0 →
          ∃ k', H.residualJacobian γ η' *ᵥ k' = 0 ∧ (k - k') ⬝ᵥ (k - k') ≤ ω η η' * (k ⬝ᵥ k)) ∧
      (∀ η, dist η ηtrue < r →
        ContinuousAt (fun z : H.ProdFun × H.ProdFun => ω z.1 z.2) (η, η) ∧ ω η η = 0) := by
  classical
  exact exists_local_rank_structure_of_rank hprod hγ hΓ ηtrue
    (eventually_rank_residualJacobian_eq_of_kind hprod hγ hΓ.continuous hfirst)

omit [DecidableEq V] in
/-- **The local constants of a rank-deficient zero-residual problem.** On a productive skeleton, at
a positive charge with `C²` solved charges, let every rule whose solved charges through the
productions at the solved charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue` are equal keep them equal
at every state. Then on a ball of radius `ρ > 0` about `ηtrue`: the solved charges obey a
second-order Taylor bound (`L₂`) and are Lipschitz (`L₁`); every value of the residual Jacobian is
the image of a vector bounded by it (`c`); every point is within `K_E·‖e_η‖` of the fiber over
`Γ̄^tgt`, with `e_η = Γ̄(η) − Γ̄^tgt` the residual; and a vector killed by the Jacobian at one point
is within `ω` of a vector killed at another, `ω` continuous on the diagonal and zero there. -/
theorem exists_rankDeficient_constants (hprod : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hΓ : ContDiff ℝ 2 (H.momentMap γ))
    (ηtrue : H.ProdFun)
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ
          R q) :
    ∃ ρ > 0, ∃ L₂ ≥ 0, ∃ L₁ ≥ 0, ∃ c ≥ 0, ∃ KE ≥ 0, ∃ ω : H.ProdFun → H.ProdFun → ℝ,
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
        ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
          L₂ * ‖η' - η‖ ^ 2) ∧
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
        ‖H.momentMap γ η - H.momentMap γ η'‖ ≤ L₁ * ‖η - η'‖) ∧
      (∀ η, dist η ηtrue < ρ → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
        H.residualJacobian γ η *ᵥ x ∧
        x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x))) ∧
      (∀ η, dist η ηtrue < ρ → ∃ ηb, H.momentMap γ ηb = H.momentMap γ ηtrue ∧
        ‖η - ηb‖ ≤ KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖) ∧
      (∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ → ∀ k, H.residualJacobian γ η *ᵥ k = 0 →
        ∃ k', H.residualJacobian γ η' *ᵥ k' = 0 ∧ (k - k') ⬝ᵥ (k - k') ≤ ω η η' * (k ⬝ᵥ k)) ∧
      (∀ η, dist η ηtrue < ρ →
        ContinuousAt (fun z : H.ProdFun × H.ProdFun => ω z.1 z.2) (η, η) ∧ ω η η = 0) := by
  classical
  exact exists_rankDeficient_constants_of_rank hprod hγ hΓ ηtrue
    (eventually_rank_residualJacobian_eq_of_kind hprod hγ hΓ.continuous hfirst)

omit [DecidableEq V] in
/-- **Quadratic local convergence of the minimum-norm Gauss–Newton iteration without full rank.** On
a productive skeleton, at a positive charge with `C²` solved charges, let every rule whose
production charges at the solved charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue` are equal keep them
equal at every state. Then from every start in a ball about `ηtrue`, the minimum-norm Gauss–Newton
iteration (gain one) converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance `d_t` to the
gauge orbit of `ηlim` tends to `0` and `d_{t+1} ≤ C·d_t²`. -/
theorem minNormGaussNewtonIter_rankDeficient (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hΓ : ContDiff ℝ 2 (H.momentMap γ))
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ
          R q) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U, ∃ ηlim : H.ProdFun,
      H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ t)
        {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ t, Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ (t + 1))
          {η | H.IsGaugeShift ηlim η} ≤
        C * Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) 1 η₀ t)
          {η | H.IsGaugeShift ηlim η} ^ 2 := by
  classical
  exact minNormGaussNewtonIter_rankDeficient_of_rank hprod hγ hΓ
    (eventually_rank_residualJacobian_eq_of_kind hprod hγ hΓ.continuous hfirst)

/-- **Superlinear local convergence of Levenberg–Marquardt without full rank.** On a productive
skeleton, at a positive charge with `C²` solved charges, let every rule whose production charges at
the solved charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue` are equal keep them equal at every state.
Then for a damping constant `K ≥ 0` there is a ball about `ηtrue` from every start of which every
Levenberg–Marquardt iteration (gain one) with damping `0 ≤ μ_t ≤ K·‖e_{η_t}‖`, positive where the
residual `e_{η_t}` is nonzero, converges up to gauge to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the
distance `d_t` to the gauge orbit of `ηlim` tends to `0` and `d_{t+1} ≤ e_t·d_t` with `e_t → 0`. -/
theorem lmIter_rankDeficient (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hΓ : ContDiff ℝ 2 (H.momentMap γ))
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ
          R q)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U,
      ∀ damp : ℕ → H.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
          damp t η ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ∧
          (H.solvedChargeResidual γ (H.momentMap γ ηtrue) η ≠ 0 → 0 < damp t η)) →
        ∃ ηlim : H.ProdFun, H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ t)
            {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t,
            Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | H.IsGaugeShift ηlim η} ≤
              e t * Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp 1 η₀ t)
                {η | H.IsGaugeShift ηlim η} := by
  classical
  exact lmIter_rankDeficient_of_rank hprod hγ hΓ
    (eventually_rank_residualJacobian_eq_of_kind hprod hγ hΓ.continuous hfirst) hK

omit [DecidableEq V] in
/-- **Linear local convergence of the gain-`α` minimum-norm iteration without full rank.** On a
productive skeleton, at a positive charge with `C²` solved charges, let every rule whose production
charges at the solved charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue` are equal keep equal production
charges `γ_x(p)` at every state `x`, and let `α ∈ (0, 1]`. Then from every start in a ball about
`ηtrue`, the gain-`α` minimum-norm iteration converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`:
the distance `d_t` to the gauge orbit of `ηlim` tends to `0` and, for every `ε > 0`, eventually
`d_{t+1} ≤ (1 − α + ε)·d_t`. -/
theorem minNormGaussNewtonIter_gain_rankDeficient (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hΓ : ContDiff ℝ 2 (H.momentMap γ))
    (hfirst : ∀ R, (∀ p q : H.Production R, H.prodChargeFun γ (H.momentMap γ ηtrue) R p =
        H.prodChargeFun γ (H.momentMap γ ηtrue) R q) →
      ∀ (Γ : V → ℝ) (p q : H.Production R), H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ
          R q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ ∀ η₀ ∈ U, ∃ ηlim : H.ProdFun,
      H.momentMap γ ηlim = H.momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ t)
        {η | H.IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
        Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ (t + 1))
            {η | H.IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist (H.minNormGaussNewtonIter γ (H.momentMap γ ηtrue) α η₀ t)
            {η | H.IsGaugeShift ηlim η} := by
  classical
  exact minNormGaussNewtonIter_gain_rankDeficient_of_rank hprod hγ hΓ
    (eventually_rank_residualJacobian_eq_of_kind hprod hγ hΓ.continuous hfirst) hα0 hα1

end Kind

/-! ### The kind hypothesis at an admissible grammar, on either arm -/

section Accepted

variable [DecidableEq V]

/-- **Quadratic local convergence of the minimum-norm Gauss–Newton iteration at an admissible
grammar, without full rank**, on either arm (the priced skeleton `G.cutIf cut`), target the solved
charges `Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`. If every rule reachable from the start with at least
two productions either carries one charge and one multiset of references of the priced skeleton on
all its productions or has two productions of different production charges at `Γ̄^tgt`, there is an
open `U ∋ ηtrue` such that from every start in `U` the minimum-norm Gauss–Newton iteration (gain
one) converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`, the distance `d_t` to the gauge orbit of
`ηlim` tending to `0` with `d_{t+1} ≤ C·d_t²`; and every iterate at every gain prices safely: the
solved charges at its shares are a fixed point and the drawn rows are proper, strictly positive and
subcritical. -/
theorem cutIf_minNormGaussNewtonIter_rankDeficient (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              ηtrue) R q) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∃ ηlim : G.ProdFun,
          (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
            C * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ^ 2) ∧
        ∀ (α' : ℝ) (t : ℕ),
          (G.cutIf cut).IsNonnegFixedPoint γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))
              ((G.cutIf cut).chargedLfp γ
                ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter
                  γ ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsProperLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsPositiveLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) ∧
            G.IsSubcriticalLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
                ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t))) := by
  obtain ⟨U, hU, hmem, hconv⟩ := minNormGaussNewtonIter_rankDeficient (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    hadm.charge_pos (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (forall_prodChargeFun_eq_of_kind (G.Reach s) hadm.preconditioned hkind)
  refine ⟨U, hU, hmem, fun η₀ h₀ => ⟨hconv η₀ h₀, fun α' t => ?_⟩⟩
  have hm : G.IsShareVector ((G.cutIf cut).softmaxShare
      ((G.cutIf cut).minNormGaussNewtonIter γ
        ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t)) :=
    ⟨(G.cutIf cut).softmaxShare_pos _,
      (G.cutIf cut).softmaxShare_isShareNormalized _⟩
  exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos
    ((G.cutIf cut).softmaxShare_pos _) (G.cutIf_productive cut hadm.productive),
    drawnChart_safe hadm cut hm⟩

/-- **Superlinear local convergence of Levenberg–Marquardt at an admissible grammar, without full
rank**, on either arm (the priced skeleton `G.cutIf cut`), target `Γ̄^tgt = Γ̄(ηtrue)`. Under the
kind hypothesis of the rules, for every damping constant `K ≥ 0` there is an open `U ∋ ηtrue` such
that from every start in `U`, every Levenberg–Marquardt iteration (gain one) with damping `0 ≤ μ_t ≤
K·‖e_{η_t}‖`, positive where the residual is nonzero, converges up to gauge to logits `ηlim` with
`Γ̄(ηlim) = Γ̄^tgt`: the distance `d_t` to the gauge orbit of `ηlim` tends to `0` and `d_{t+1} ≤
e_t·d_t` with `e_t → 0`; and every iterate of every damping rule and gain prices safely. -/
theorem cutIf_lmIter_rankDeficient (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖ ∧
            ((G.cutIf cut).solvedChargeResidual γ ((G.cutIf cut).momentMap
                γ ηtrue) η ≠
              0 → 0 < damp t η)) →
          ∃ ηlim : G.ProdFun,
            (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
            Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
            ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
              e t * Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ),
          (G.cutIf cut).IsNonnegFixedPoint γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))
              ((G.cutIf cut).chargedLfp γ
                ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                  ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsProperLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsPositiveLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsSubcriticalLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) := by
  obtain ⟨U, hU, hmem, hconv⟩ := lmIter_rankDeficient (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    hadm.charge_pos (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (forall_prodChargeFun_eq_of_kind (G.Reach s) hadm.preconditioned hkind) hK
  refine ⟨U, hU, hmem, fun η₀ h₀ => ⟨hconv η₀ h₀, fun damp α' t => ?_⟩⟩
  have hm : G.IsShareVector ((G.cutIf cut).softmaxShare
      ((G.cutIf cut).lmIter γ ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) :=
    ⟨(G.cutIf cut).softmaxShare_pos _,
      (G.cutIf cut).softmaxShare_isShareNormalized _⟩
  exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos
    ((G.cutIf cut).softmaxShare_pos _) (G.cutIf_productive cut hadm.productive),
    drawnChart_safe hadm cut hm⟩

/-- **Linear local convergence of the gain-`α` minimum-norm iteration at an admissible grammar,
without full rank**, on either arm (the priced skeleton `G.cutIf cut`), target the solved charges
`Γ̄^tgt = Γ̄(ηtrue)` at logits `ηtrue`, gain `α ∈ (0, 1]`. If every rule reachable from the start
with at least two productions either carries one charge and one multiset of references of the priced
skeleton on all its productions or has two productions of different production charges at `Γ̄^tgt`,
there is an open `U ∋ ηtrue` such that from every start in `U` the gain-`α` minimum-norm iteration
converges to logits `ηlim` with `Γ̄(ηlim) = Γ̄^tgt`: the distance `d_t` to the gauge orbit of `ηlim`
tends to `0` and, for every `ε > 0`, eventually `d_{t+1} ≤ (1 − α + ε)·d_t`. -/
theorem cutIf_minNormGaussNewtonIter_gain_rankDeficient (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U, ∃ ηlim : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter
            γ ((G.cutIf cut).momentMap γ ηtrue) α η₀ (t + 1))
            {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η} :=
  minNormGaussNewtonIter_gain_rankDeficient (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    hadm.charge_pos (contDiff_momentMap_cutIf hadm cut)
    (ηtrue := ηtrue)
    (forall_prodChargeFun_eq_of_kind (G.Reach s) hadm.preconditioned hkind) hα0 hα1

end Accepted

end Skeleton

end PricedGrammars

end UnderKind
