/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.MinimumNormSolve
public import PricedGrammars.Estimation.SolvedChargeFiber
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# The limit of a tuning run depends on its start

At an admissible grammar, on either arm, take the target solved charges `Γ̄^tgt = Γ̄(ηtrue)` of
logits `ηtrue`. When the solution fiber `{η : Γ̄(η) = Γ̄^tgt}` has positive dimension on the gauge
quotient — the number of free logit directions `Σ_R (n_R − 1)` exceeds the number of rules whose
production charges at `Γ̄^tgt` are not all equal — every neighbourhood of `ηtrue` contains
two fiber points with different shares. A run started on the fiber does not move (zero residual,
zero step), so the Levenberg–Marquardt iteration under any damping rule, and the minimum-norm
Gauss–Newton iteration at any gain, started at those two points converge (trivially) to fiber points
with different shares: the method returns one of the share vectors the target cannot tell apart, the
one its start selects.

## Main results

* `Skeleton.cutIf_exists_free_rule` — positive fiber dimension gives a rule with a
  free fiber direction.
* `Skeleton.cutIf_lmIter_limit_depends_on_start`,
  `Skeleton.cutIf_minNormGaussNewtonIter_limit_depends_on_start` — two starts in
  every neighbourhood of `ηtrue` whose runs converge to fiber points with different shares.

## Modeling decisions

* **Convergence is to the gauge orbit of the limit** (`Metric.infDist`, sup norm on logits), as
  for the local convergence statements of the iterations.
* **The dimension count** is `d = Σ_R (n_R − 1) − r` in natural numbers,
  with `r` the number of rules reachable from the start with at least two productions and two
  productions of different production charges at `Γ̄^tgt`.

## Scope

The starts are chosen on the fiber, where the runs are constant; nothing here says which fiber
point a run from a general start reaches.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **A rule with a free fiber direction.** At an admissible grammar, on either arm, if the count
`d = Σ_R (n_R − 1) − r` is positive, `r` the number of rules reachable from the start with at least
two productions of different production charges at `Γ̄^tgt = Γ̄(ηtrue)`, then some rule has at least
two productions and all its fiber coefficients zero, or at least three productions. -/
theorem cutIf_exists_free_rule (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun) (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) :
    ∃ R₀ : V, (2 ≤ G.n R₀ ∧ ∀ p, (G.cutIf cut).fiberCoeff γ
        ((G.cutIf cut).momentMap γ ηtrue) R₀ p = 0) ∨ 3 ≤ G.n R₀ := by
  have hprod : (G.cutIf cut).Productive :=
    G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hE : ∀ R, 0 < (G.cutIf cut).momentMap γ ηtrue R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ((G.cutIf cut).n_ne_zero R))
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  have hfix : (G.cutIf cut).IsNonnegFixedPoint γ ((G.cutIf
      cut).softmaxShare ηtrue)
      ((G.cutIf cut).momentMap γ ηtrue) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      ((G.cutIf cut).softmaxShare_pos ηtrue) hprod
  by_contra hcon
  push Not at hcon
  have hle : ∀ R, G.n R - 1 ≤ if G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q
      then 1 else 0 := by
    intro R
    obtain ⟨h2, h3⟩ := hcon R
    rcases Nat.lt_or_ge (G.n R) 2 with hlt | hge
    · omega
    · obtain ⟨p, hp⟩ := h2 hge
      have hne : ∃ p q : G.Production R,
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
            (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
                ηtrue) R q := by
        by_contra hall
        push Not at hall
        exact hp ((fiberCoeff_eq_zero_iff
          ((G.cutIf cut).softmaxShare_isShareNormalized ηtrue) hfix).mpr hall p)
      rw [if_pos ⟨hadm.preconditioned R, hge, hne⟩]
      omega
  have hsum : ∑ R : V, (G.n R - 1) ≤ r := by
    refine (Finset.sum_le_sum fun R _ => hle R).trans ?_
    rw [Finset.sum_boole, hr]
    simp
  omega

open Classical in
/-- **The limit of the Levenberg–Marquardt iteration depends on the start.** At an admissible
grammar, on either arm, with target `Γ̄^tgt = Γ̄(ηtrue)` and positive fiber dimension
`d = Σ_R (n_R − 1) − r > 0`, `r` the number of rules reachable from the start with two productions
of different production charges at the target: for every damping rule, every neighbourhood of
`ηtrue` contains two starts whose runs (gain one) converge, in distance to the gauge orbit, to fiber
points with different shares. -/
theorem cutIf_lmIter_limit_depends_on_start (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) (damp : ℕ → G.ProdFun → ℝ) :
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
  intro N hN
  have hprod : (G.cutIf cut).Productive :=
    G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  obtain ⟨R₀, hR₀⟩ := cutIf_exists_free_rule G s γ hadm cut ηtrue r d hr hd hdpos
  obtain ⟨η', hN', hW', hng⟩ := exists_fiber_not_isGaugeShift hprod hγ ηtrue hR₀ N hN
  have hres : ∀ η : G.ProdFun, (G.cutIf cut).momentMap γ η =
      (G.cutIf cut).momentMap γ ηtrue → (G.cutIf cut).solvedChargeResidual γ
        ((G.cutIf cut).momentMap γ ηtrue) η = 0 := fun η h => by
    funext R
    exact sub_eq_zero.mpr (congrFun h R)
  have horb : ∀ η : G.ProdFun,
      Metric.infDist η {η' | (G.cutIf cut).IsGaugeShift η η'} = 0 := fun η =>
    Metric.infDist_zero_of_mem (mem_gaugeOrbit_self (G.cutIf cut) η)
  refine ⟨ηtrue, mem_of_mem_nhds hN, η', hN', ηtrue, η', rfl, hW', ?_, ?_, ?_⟩
  rotate_left 2
  · intro h
    exact hng (((G.cutIf cut).softmaxShare_eq_iff_isGaugeShift _ _).mp h)
  · simp only [lmIter_of_solvedChargeResidual_eq_zero (H := G.cutIf cut) γ _ damp 1
      (hres ηtrue rfl)]
    exact tendsto_const_nhds.congr fun t => (horb _).symm
  · simp only [lmIter_of_solvedChargeResidual_eq_zero (H := G.cutIf cut) γ _ damp 1
      (hres η' hW')]
    exact tendsto_const_nhds.congr fun t => (horb _).symm

open Classical in
/-- **The limit of the minimum-norm Gauss–Newton iteration depends on the start.** At an admissible
grammar, on either arm, with target `Γ̄^tgt = Γ̄(ηtrue)` and positive fiber dimension `d = Σ_R (n_R
− 1) − r > 0`, `r` the number of rules reachable from the start with two productions of different
production charges at the target: at every gain, every neighbourhood of `ηtrue` contains two starts
whose runs converge, in distance to the gauge orbit, to fiber points with different shares. -/
theorem cutIf_minNormGaussNewtonIter_limit_depends_on_start (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun) (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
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
  intro N hN
  have hprod : (G.cutIf cut).Productive :=
    G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  obtain ⟨R₀, hR₀⟩ := cutIf_exists_free_rule G s γ hadm cut ηtrue r d hr hd hdpos
  obtain ⟨η', hN', hW', hng⟩ := exists_fiber_not_isGaugeShift hprod hγ ηtrue hR₀ N hN
  have hres : ∀ η : G.ProdFun, (G.cutIf cut).momentMap γ η =
      (G.cutIf cut).momentMap γ ηtrue → (G.cutIf cut).solvedChargeResidual γ
        ((G.cutIf cut).momentMap γ ηtrue) η = 0 := fun η h => by
    funext R
    exact sub_eq_zero.mpr (congrFun h R)
  have horb : ∀ η : G.ProdFun,
      Metric.infDist η {η' | (G.cutIf cut).IsGaugeShift η η'} = 0 := fun η =>
    Metric.infDist_zero_of_mem (mem_gaugeOrbit_self (G.cutIf cut) η)
  refine ⟨ηtrue, mem_of_mem_nhds hN, η', hN', ηtrue, η', rfl, hW', ?_, ?_, ?_⟩
  rotate_left 2
  · intro h
    exact hng (((G.cutIf cut).softmaxShare_eq_iff_isGaugeShift _ _).mp h)
  · simp only [minNormGaussNewtonIter_of_solvedChargeResidual_eq_zero (G.cutIf cut) γ _ α
      (hres ηtrue rfl)]
    exact tendsto_const_nhds.congr fun t => (horb _).symm
  · simp only [minNormGaussNewtonIter_of_solvedChargeResidual_eq_zero (G.cutIf cut) γ _ α
      (hres η' hW')]
    exact tendsto_const_nhds.congr fun t => (horb _).symm

end Skeleton

end PricedGrammars
