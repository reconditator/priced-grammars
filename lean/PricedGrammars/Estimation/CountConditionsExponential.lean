/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Pricing.NamedLawDoor
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Convex.Farkas
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountConditionsRefusal
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The closest pricing under count conditions: its exponential form and duality

Count conditions `Σ_p a_i(p)·t_s(p) ≤ a_{i,0}` (`i < k`) bound the expected uses `t_s` of a law on
the derivations from a start rule `s`. This module establishes the exponential form of the closest
pricing under such conditions and the duality of the closest-law problem. Standing assumptions for
the main statements: an admissible grammar at a charge `γ` with start `s`, and a base law `P⁰` —
the drawn rows of a base share vector `mb` at a positive base charge `γb`, on either arm.

**Exponential form.** At the share vector `m⋆` closest to `P⁰` among those whose expected uses meet
the conditions, there are multipliers `ζ ≥ 0` (zero at the conditions met strictly) and potentials
`π` on rules with `ln(P⋆(p|R)/P⁰(p|R)) = −Σ_i ζ_i·a_i(p) + Σ_S c_p(S)·π(S) − π(R)` at every
production, where `P⋆` are the drawn rows of `m⋆`. Equivalently the law of `m⋆` has the exponential
form `P⋆(τ) = P⁰(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}/e^{π(s)}`, with `e^{π(R)}` the convergent tree
total at every rule, and `P⋆` is the named law of the weights
`P⁰(p|R)·e^{−Σ_i ζ_i·a_i(p)}`. For every law on derivations with finite expected uses meeting the
conditions, the relative entropy to the base law splits as a Pythagorean identity with a
nonnegative slack term.

**Duality.** The weights have the tree total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}` over the
derivations `τ` from `s` (`X^f` the statistic `Derivation.pathStat`), and the dual value is
`dual(ζ) = −ln Z_ζ(s) − Σ_i ζ_i a_{i,0}`. The dual value bounds the relative entropy of every law
meeting the conditions from below (weak duality); a candidate share vector `m̂` is certified within
the gap `g = 𝒦(t^{m̂}_s) − dual(ζ)` (`𝒦` the count function of `P⁰`); a real supersolution of the
tree system of the weights may stand for `Z_ζ(s)`; the gap is a slackness residual when the
candidate's rows are the named law of the weights; and every multiplier pair of the exponential
form makes the gap vanish.

## Main results

### First-order conditions and the exponential form

* `Skeleton.sum_log_mul_nonneg_of_isLeast` — on a grammar, the first-order
  condition at a strictly positive flow minimising the count function among the strictly positive
  flows meeting the conditions;
* `Skeleton.exists_multipliers_of_isLeast` — the multipliers and potentials there, with
  complementary slackness;
* `Skeleton.hasSum_toReal_mul_pathStat` — expected path statistics of a law with finite
  expected uses as sums over derivations;
* `Skeleton.countConditions_exponential_theory` — at an admissible grammar, a base law at a
  positive charge, and `m⋆` minimising among the share vectors meeting the conditions: the
  multipliers at the closest share vector, the logarithmic form, the exponential form of the law,
  the tree totals, the named-law reading, and the Pythagorean identity with its slack
  term;
* `Skeleton.countConditions_multiplier_not_unique` — repeating a condition changes no
  constraint, and when two indices carry the same condition with positive total multiplier, a
  second multiplier `ζ′ ≠ ζ` satisfies every clause with the same potentials.

### Duality

* `Skeleton.countConditions_weakDuality` — at `ζ ≥ 0` with `Z_ζ(s)` finite (a `HasSum` to a
  real `Z`), every probability law `μ` on the derivations from `s` with finite expected uses meeting
  the conditions has `ofReal (−ln Z − Σ_i ζ_i a_{i,0}) ≤ KL_s(μ ‖ P⁰)`;
* `Skeleton.countConditions_supersolution` — at every real `ζ`, a nonnegative real `b` with
  the tree operator of the weights (`DerivationLaw.weightedTreeOp` of `WeightedTreeSystem`) at most
  `b` makes `Z_ζ(s)` finite with `0 < Z_ζ(s) ≤ b(s)`, so
  `−ln b(s) − Σ_i ζ_i a_{i,0} ≤ dual(ζ)` and the gap read from `b` is at least `g`;
* `Skeleton.countConditions_dualityGap` — at `ζ ≥ 0` and a share vector `m̂` (no condition on
  its uses): `KL_s(P_{γ,m̂} ‖ P⁰) = 𝒦(t^{m̂}_s)`, and `𝒦(t^{m̂}_s) ≤ KL_s(μ ‖ P⁰) + g` in the
  reals at every `μ` meeting the conditions with finite divergence, for the real (possibly negative)
  `g`;
* `Skeleton.countConditions_dualityGap_closest` — at `ζ ≥ 0`, with `m⋆` a share vector
  meeting the conditions and minimising the divergence among those that do, and `m̂` meeting the
  conditions: `g ≥ 0` and `KL_s(P_{γ,m̂} ‖ P_{γ,m⋆}) ≤ ofReal g`;
* `Skeleton.countConditions_tiltedGap` — at every real `ζ`, if the weights have a finite
  tree total (`NamedLaw.treeTotal`) at every rule and the drawn rows of `m̂` are their
  named-law reading (`Skeleton.namedRows` of `SizeTilt`), then at the value
  `Z` of `Z_ζ(s)` the gap is
  `g = Σ_i ζ_i·(a_{i,0} − Σ_p a_i(p)·t^{m̂}_s(p))`, with no condition on `t^{m̂}_s`;
* `Skeleton.countConditions_strongDuality` — for a share vector `m⋆` whose expected uses
  meet the conditions, every real `ζ` and potential `π` with complementary slackness and the log
  form `ln(P⋆(p|R)/P⁰(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S)·π(S) − π(R)` give
  `Z_ζ(s) = e^{π(s)}`, `𝒦(t^{m⋆}_s) = dual(ζ)` and `KL_s(P⋆ ‖ P⁰) = ofReal dual(ζ)`.

Supporting lemmas: `Skeleton.Derivation.prob_mul_exp` (the likelihood of rows times an
exponential factor), `Skeleton.Derivation.prob_mul_exp_neg_sum` (the weights' likelihood
is `P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}`), `Skeleton.usesMeetCountConditions_shareLaw` (a share
law meets the conditions when its expected uses do).

## Modeling decisions

* The multipliers come from Farkas' lemma (`LinearMap.exists_nonneg_eq_sum_of_forall_nonneg`)
  applied on the directions that keep the flow balance and do not increase a condition met with
  equality; the potentials are the multipliers of the flow balance.
* The exponential form describes the law the closest share vector prices: the share vector
  is `m⋆` and no row is edited. The weights `P⁰(p|R)·e^{−Σ_i ζ_i a_i(p)}` are a coefficient table
  read by the tree system and by `Skeleton.namedRows`; their law is named, never
  installed. The laws compared are `shareLaw` outputs of share vectors and arbitrary probability
  laws `μ`.
* `X^a(τ)` is `Derivation.pathStat a`, `t^μ_s` is `Skeleton.expectedCountsUnder μ`, and the
  divergence `KL_s` is `InformationTheory.discreteRelEntropy`, valued in `[0, ∞]`. Where a bound
  is stated in `[0, ∞]` through `ENNReal.ofReal`, a negative real reads as `0`; the gap certificate
  is stated in the reals at laws of finite divergence instead, so a negative gap keeps its force.
* "`Z_ζ(s)` finite" is a `HasSum` of the real terms to a real `Z`; statements at a given `Z` hold
  at every value the terms sum to.
* "Finite expected uses meeting the conditions" is `UsesMeetCountConditions`; for a share law it
  follows from `MeetsCountConditions` at its expected uses `drawnUses`.
* The supersolution is real and nonnegative, for `DerivationLaw.weightedTreeOp`; the identification
  of the tree total with the sum over derivations is `TreeSystem.tsum_ofReal_prob_eq_treeTotal`.

## Scope

* The multipliers are shown to exist at the closest share vector and are not unique in general
  (`countConditions_multiplier_not_unique`, at a repeated condition). The first-order results need
  a grammar with strictly positive rows; the exponential form needs an admissible
  grammar, a base law at a positive charge, and `m⋆` minimising among the share vectors meeting the
  conditions — its existence is not proved here.
* The Pythagorean identity covers only probability laws whose expected uses are finite and meet the
  conditions.
* Weak duality, the gap certificate and the closest-law bound use `ζ ≥ 0`; the supersolution
  bounds, the slackness identity at a named law and strong duality hold at every real `ζ`.
* `countConditions_dualityGap_closest` takes the minimality of `m⋆` as a hypothesis; it does not
  produce `m⋆`. `countConditions_strongDuality` takes `(ζ, π)` as data — at a minimising `m⋆` such a
  pair is supplied by `countConditions_exponential_theory` — and it does not claim that `m⋆` is the
  minimiser.
* Multipliers are checked, not computed: no algorithm for `ζ` or for `b` is claimed.
* The gap certificate says nothing at a law `μ` of infinite divergence.

## Tags

exponential family, Lagrange multipliers, complementary slackness, Pythagorean identity,
relative entropy, count conditions, weak duality, strong duality, duality gap

-/

@[expose] public section
section ExponentialForm

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The first-order condition at a closest flow.** Let `P` be strictly positive rows and `N⋆` a
strictly positive flow from `s` meeting count conditions at which the count function `𝒦_P` is least
among such flows. Then along every direction `d` that keeps the flow balance
(`d(R) = inflow of d at R`) and does not increase any condition met with equality, the slope
`Σ_p ln(N⋆(p)/(N⋆(R)·P(p|R)))·d(p)` is nonnegative. -/
theorem sum_log_mul_nonneg_of_isLeast [DecidableEq V] {P : G.ProdFun}
    (hP : G.IsPositiveLaw P) {s : V} {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    {Nstar : G.ProdFun}
    (hpos : ∀ R (p : G.Production R), 0 < Nstar R p) (hflow : G.ConservesFlow Nstar (Pi.single s 1))
    (hmeet : G.MeetsCountConditions a abar Nstar)
    (hmin : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) →
      G.ConservesFlow N (Pi.single s 1) → G.MeetsCountConditions a abar N →
      G.countDivergence P Nstar ≤ G.countDivergence P N)
    {d : G.ProdFun} (hd : ∀ R, G.ruleMass d R = G.countInflow d R)
    (hact : ∀ i, ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i →
      ∑ R, ∑ p : G.Production R, a i R p * d R p ≤ 0) :
    0 ≤ ∑ R, ∑ p : G.Production R,
      Real.log (Nstar R p / (G.ruleMass Nstar R * P R p)) * d R p := by
  have hmpos : ∀ R, 0 < G.ruleMass Nstar R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hpos R p) (Finset.single_le_sum (fun q _ => (hpos R q).le)
      (Finset.mem_univ p))
  -- the count function along the line, in entropy form
  set F : G.ProdFun → ℝ := fun N => ∑ R, (∑ p : G.Production R,
      (N R p * Real.log (N R p) - N R p * Real.log (P R p)) -
        G.ruleMass N R * Real.log (G.ruleMass N R)) with hF
  set h : ℝ → ℝ := fun ε => F (Nstar + ε • d) with hh
  have hmassline : ∀ (ε : ℝ) R, G.ruleMass (Nstar + ε • d) R =
      G.ruleMass Nstar R + ε * G.ruleMass d R := fun ε R => by
    simp only [ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hderiv : HasDerivAt h (∑ R, ∑ p : G.Production R,
      Real.log (Nstar R p / (G.ruleMass Nstar R * P R p)) * d R p) 0 := by
    have hφ : ∀ {x y : ℝ}, x ≠ 0 → HasDerivAt (fun ε : ℝ => (x + ε * y) * Real.log (x + ε * y))
        ((Real.log x + 1) * y) 0 := fun {x y} hx => by
      have h1 : HasDerivAt (fun ε : ℝ => x + ε * y) y 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
      have h2 := (Real.hasDerivAt_mul_log hx).comp_of_eq (0 : ℝ) h1 (by simp)
      exact h2
    have hlin : ∀ {x y c : ℝ}, HasDerivAt (fun ε : ℝ => (x + ε * y) * c) (y * c) 0 :=
      fun {x y c} => by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).mul_const c)
    have hsum : HasDerivAt h (∑ R, (∑ p : G.Production R,
        ((Real.log (Nstar R p) + 1) * d R p - d R p * Real.log (P R p)) -
          (Real.log (G.ruleMass Nstar R) + 1) * G.ruleMass d R)) 0 := by
      have e : h = fun ε => ∑ R, (∑ p : G.Production R,
          ((Nstar R p + ε * d R p) * Real.log (Nstar R p + ε * d R p) -
            (Nstar R p + ε * d R p) * Real.log (P R p)) -
          (G.ruleMass Nstar R + ε * G.ruleMass d R) *
            Real.log (G.ruleMass Nstar R + ε * G.ruleMass d R)) := by
        funext ε
        simp only [hh, hF, hmassline]
        rfl
      rw [e]
      exact HasDerivAt.fun_sum fun R _ => HasDerivAt.sub (HasDerivAt.fun_sum fun p _ =>
        (hφ (hpos R p).ne').sub hlin) (hφ (hmpos R).ne')
    convert hsum using 1
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [ruleMass_apply G d, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_div (hpos R p).ne' (mul_pos (hmpos R) (hP R p)).ne',
      Real.log_mul (hmpos R).ne' (hP R p).ne']
    ring
  -- small steps along `d` stay among the flows meeting the conditions
  have hline : ∀ (ε : ℝ) R (p : G.Production R), (Nstar + ε • d) R p = Nstar R p + ε * d R p :=
    fun ε R p => rfl
  have hcond : ∀ (ε : ℝ) i, ∑ R, ∑ p : G.Production R, a i R p * (Nstar + ε • d) R p =
      ∑ R, ∑ p : G.Production R, a i R p * Nstar R p + ε * ∑ R, ∑ p : G.Production R, a i R p * d R
          p :=
    fun ε i => by
      simp only [hline, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring)
  have hevpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R (p : G.Production R), 0 < Nstar R p + ε * d R p := by
    refine eventually_all.2 fun R => eventually_all.2 fun p => ?_
    have ht : Tendsto (fun ε : ℝ => Nstar R p + ε * d R p) (𝓝[>] 0) (𝓝 (Nstar R p)) := by
      have : Tendsto (fun ε : ℝ => Nstar R p + ε * d R p) (𝓝 0) (𝓝 (Nstar R p + 0 * d R p)) :=
        tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht.eventually_const_lt (hpos R p)
  have hevmeet : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∑ R, ∑ p : G.Production R, a i R p * Nstar R p +
      ε * ∑ R, ∑ p : G.Production R, a i R p * d R p ≤ abar i := by
    refine eventually_all.2 fun i => ?_
    rcases (hmeet i).lt_or_eq with hlt | heq
    · have ht : Tendsto (fun ε : ℝ => ∑ R, ∑ p : G.Production R, a i R p * Nstar R p +
          ε * ∑ R, ∑ p : G.Production R, a i R p * d R p) (𝓝[>] 0)
          (𝓝 (∑ R, ∑ p : G.Production R, a i R p * Nstar R p)) := by
        have : Tendsto (fun ε : ℝ => ∑ R, ∑ p : G.Production R, a i R p * Nstar R p +
            ε * ∑ R, ∑ p : G.Production R, a i R p * d R p) (𝓝 0)
            (𝓝 (∑ R, ∑ p : G.Production R, a i R p * Nstar R p +
              0 * ∑ R, ∑ p : G.Production R, a i R p * d R p)) :=
          tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
        rw [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually_lt_const hlt).mono fun ε h => h.le
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [heq]
      nlinarith [hact i heq]
  have hevmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h 0 ≤ h ε := by
    filter_upwards [hevpos, hevmeet] with ε hεpos hεmeet
    have hflowε : G.ConservesFlow (Nstar + ε • d) (Pi.single s 1) := by
      refine ⟨fun R p => (hline ε R p).symm ▸ (hεpos R p).le, hflow.root_nonneg, fun R => ?_⟩
      rw [hmassline, hflow.balance R, hd R]
      simp only [countInflow_apply, hline, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_assoc]
      congr 1
      exact congrArg _ (Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun q _ => by ring)
    have h1 := hmin (Nstar + ε • d) (fun R p => (hline ε R p).symm ▸ hεpos R p) hflowε
      (fun i => (hcond ε i).symm ▸ hεmeet i)
    rw [countDivergence_eq_sum_mul_log hP (fun R p => (hpos R p).le),
      countDivergence_eq_sum_mul_log hP fun R p => (hline ε R p).symm ▸ (hεpos R p).le] at h1
    simpa [hh, hF] using h1
  have hslope := hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [hevmin, self_mem_nhdsWithin] with ε hε (hεpos : 0 < ε)
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hεpos.le) (sub_nonneg.2 hε)

/-- **The multipliers at a closest flow** (the first-order conditions with complementary slackness).
Let `P` be strictly positive rows on a grammar and `N⋆` a strictly positive flow from `s` meeting
count conditions at which the count function `𝒦_P` is least among such flows. There are `ζ ≥ 0`,
zero at every condition `N⋆` meets strictly, and potentials `π` on rules with
`ln(N⋆(p)/(N⋆(R)·P(p|R))) = −Σ_i ζ_i·a_i(p) + Σ_S c_p(S)·π(S) − π(R)` at every production. -/
theorem exists_multipliers_of_isLeast [DecidableEq V] {P : G.ProdFun}
    (hP : G.IsPositiveLaw P) {s : V} {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    {Nstar : G.ProdFun} (hpos : ∀ R (p : G.Production R), 0 < Nstar R p)
    (hflow : G.ConservesFlow Nstar (Pi.single s 1)) (hmeet : G.MeetsCountConditions a abar Nstar)
    (hmin : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) →
      G.ConservesFlow N (Pi.single s 1) → G.MeetsCountConditions a abar N →
      G.countDivergence P Nstar ≤ G.countDivergence P N) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ i, ∑ R, ∑ p : G.Production R, a i R p * Nstar R p < abar i → ζ i = 0) ∧
      ∀ R (p : G.Production R), Real.log (Nstar R p / (G.ruleMass Nstar R * P R p)) =
        -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R := by
  classical
  set g : G.ProdFun := fun R p => Real.log (Nstar R p / (G.ruleMass Nstar R * P R p)) with hg
  let Act := {i : Fin k // ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i}
  let bF : V → G.ProdFun →ₗ[ℝ] ℝ := fun R =>
    { toFun := fun d => G.ruleMass d R - G.countInflow d R
      map_add' := fun u v => by
        simp only [ruleMass_apply, countInflow_apply, Pi.add_apply, Finset.sum_add_distrib,
          add_mul]
        ring
      map_smul' := fun c u => by
        simp only [ruleMass_apply, countInflow_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }
  let bA : Act → G.ProdFun →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun d => -∑ R, ∑ p : G.Production R, a i.1 R p * d R p
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }
  let f : G.ProdFun →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ R, ∑ p : G.Production R, g R p * d R p
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring }
  let b : (V ⊕ V) ⊕ Act → G.ProdFun →ₗ[ℝ] ℝ := Sum.elim (Sum.elim bF fun R => -bF R) bA
  have hfar : ∀ d, (∀ j, 0 ≤ b j d) → 0 ≤ f d := by
    intro d hd
    have hbal : ∀ R, G.ruleMass d R = G.countInflow d R := fun R => by
      have h1 := hd (Sum.inl (Sum.inl R))
      have h2 := hd (Sum.inl (Sum.inr R))
      simp only [b, bF, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply] at h1 h2
      linarith
    have hact : ∀ i, ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i →
        ∑ R, ∑ p : G.Production R, a i R p * d R p ≤ 0 := fun i hi => by
      have := hd (Sum.inr ⟨i, hi⟩)
      simp only [b, bA, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk] at this
      linarith
    exact sum_log_mul_nonneg_of_isLeast hP hpos hflow hmeet hmin hbal hact
  obtain ⟨z, hz, hzf⟩ := LinearMap.exists_nonneg_eq_sum_of_forall_nonneg b f hfar
  set y : V → ℝ := fun R => z (Sum.inl (Sum.inl R)) - z (Sum.inl (Sum.inr R)) with hy
  set ζ : Fin k → ℝ := fun i =>
    if h : ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i then z (Sum.inr ⟨i, h⟩) else 0
    with hζ
  have hζnn : ∀ i, 0 ≤ ζ i := fun i => by
    simp only [hζ]
    split_ifs
    · exact hz _
    · exact le_rfl
  -- the multiplier identity, read coordinate by coordinate
  set κ : G.ProdFun := fun R p =>
    g R p - (y R - ∑ S, (G.mult R p S : ℝ) * y S - ∑ i, ζ i * a i R p) with hκ
  have hexp : ∀ d : G.ProdFun, ∑ R, ∑ p : G.Production R, d R p * κ R p = 0 := by
    intro d
    have h := hzf d
    simp only [Fintype.sum_sum_type, b, f, bF, bA, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.neg_apply] at h
    have hyy : ∑ R, z (Sum.inl (Sum.inl R)) * (G.ruleMass d R - G.countInflow d R) +
        ∑ R, z (Sum.inl (Sum.inr R)) * -(G.ruleMass d R - G.countInflow d R) =
        ∑ R, ∑ p : G.Production R, d R p * y R -
          ∑ R, ∑ p : G.Production R, d R p * ∑ S, (G.mult R p S : ℝ) * y S := by
      rw [sum_mul_sum_mult_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [ruleMass_apply, ← Finset.sum_mul]
      simp only [hy]
      ring
    have hact : ∑ i : Act, z (Sum.inr i) * -∑ R, ∑ p : G.Production R, a i.1 R p * d R p =
        -∑ R, ∑ p : G.Production R, d R p * ∑ i, ζ i * a i R p := by
      have e1 : ∑ R, ∑ p : G.Production R, d R p * ∑ i, ζ i * a i R p =
          ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * d R p := by
        symm
        calc ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * d R p
            = ∑ i, ∑ R, ∑ p : G.Production R, d R p * (ζ i * a i R p) := by
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ =>
                Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ R, ∑ i, ∑ p : G.Production R, d R p * (ζ i * a i R p) := Finset.sum_comm
          _ = ∑ R, ∑ p : G.Production R, ∑ i, d R p * (ζ i * a i R p) :=
              Finset.sum_congr rfl fun R _ => Finset.sum_comm
          _ = ∑ R, ∑ p : G.Production R, d R p * ∑ i, ζ i * a i R p := by
              simp only [Finset.mul_sum]
      rw [e1, ← Fintype.sum_subtype_add_sum_subtype
        (fun i => ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i)]
      have e2 : ∑ i : {i // ¬ (∑ R, ∑ p : G.Production R, a i R p * Nstar R p = abar i)},
          ζ i.1 * ∑ R, ∑ p : G.Production R, a i.1 R p * d R p = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hζ, i.2]
      have e3 : ∑ i : Act, ζ i.1 * ∑ R, ∑ p : G.Production R, a i.1 R p * d R p =
          ∑ i : Act, z (Sum.inr i) * ∑ R, ∑ p : G.Production R, a i.1 R p * d R p :=
        Finset.sum_congr rfl fun i _ => by simp [hζ, i.2]
      rw [e2, add_zero, e3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hyy, hact] at h
    have e4 : ∑ R, ∑ p : G.Production R, d R p * κ R p = ∑ R, ∑ p : G.Production R, g R p * d R p -
        (∑ R, ∑ p : G.Production R, d R p * y R -
          ∑ R, ∑ p : G.Production R, d R p * ∑ S, (G.mult R p S : ℝ) * y S -
          ∑ R, ∑ p : G.Production R, d R p * ∑ i, ζ i * a i R p) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by
        simp only [hκ]; ring
    rw [e4, h]
    ring
  have hκ0 : ∀ R (p : G.Production R), κ R p = 0 := by
    have h := hexp κ
    have hsq : ∀ R, ∑ p : G.Production R, κ R p * κ R p = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun R _ =>
        Finset.sum_nonneg fun p _ => mul_self_nonneg (κ R p)).1 h
      exact fun R => this R (Finset.mem_univ R)
    intro R p
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      mul_self_nonneg (κ R q)).1 (hsq R) p (Finset.mem_univ p))
  refine ⟨ζ, fun R => -y R, hζnn, fun i hi => ?_, fun R p => ?_⟩
  · simp [hζ, hi.ne]
  · have := hκ0 R p
    simp only [hκ, hg] at this
    have e : ∑ S, (G.mult R p S : ℝ) * -y S = -∑ S, (G.mult R p S : ℝ) * y S := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [e]
    linarith

/-- **Expected path statistics as sums over derivations.** For a probability law `ν` on `Der(s)`
with finite expected uses `t^ν_s`, `Σ_τ ν{τ}·X^w(τ) = Σ_p w(p)·t^ν_s(p)` for every `w` on
productions. Here `X^w(τ)` is the sum of `w` over the productions used in `τ`. -/
theorem hasSum_toReal_mul_pathStat [DecidableEq V] {s : V}
    (ν : MeasureTheory.Measure (G.Derivation s)) [MeasureTheory.IsProbabilityMeasure ν]
    (hfin : ∀ R (p : G.Production R),
      ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤) (w : G.ProdFun) :
    HasSum (fun τ => (ν {τ}).toReal * τ.pathStat w)
      (∑ R, ∑ p : G.Production R, w R p * G.expectedCountsUnder ν R p) := by
  have h := hasSum_sum fun R (_ : R ∈ Finset.univ) => hasSum_sum fun p (_ : p ∈ Finset.univ) =>
    (hasSum_toReal_mul_useCount ν p (hfin R p)).mul_left (w R p)
  refine h.congr_fun fun τ => ?_
  rw [pathStat_eq_sum_useCount, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Rows of exponential form are a named law.** Let `a_i` (`i < k`) be real functions on the
productions, `ζ` real multipliers, `π` a real function on the rules, `P` positive row weights, and
`Q` positive, proper and subcritical rows with
`ln(Q(p|R)/P(p|R)) = −Σ_i ζ_i·a_i(p) + Σ_S c_p(S)·π(S) − π(R)` at every production, `c_p(S)` the
number of references to `S` in `p`. Then every derivation `τ` from `R` has
`Q(τ) = P(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}/e^{π(R)}`, where `X^{a_i}(τ)` is the sum of `a_i` over the
productions `τ` uses; the sum `Σ_{τ∈Der(R)} P(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}` converges to `e^{π(R)}`
at every rule; and `Q` is the named law of the weights `P(p|R)·e^{−Σ_i ζ_i·a_i(p)}`. -/
theorem eq_namedRows_of_log_div_eq [DecidableEq V] {k : ℕ} {a : Fin k → G.ProdFun}
    {P Q : G.ProdFun} (hPpos : ∀ R (p : G.Production R), 0 < P R p) (hQ : G.IsProperLaw Q)
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (hQsub : G.IsSubcriticalLaw Q)
    {ζ : Fin k → ℝ} {π : V → ℝ}
    (hlog : ∀ R (p : G.Production R), Real.log (Q R p / P R p) =
      -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) :
    (∀ (R : V) (τ : G.Derivation R), τ.prob Q =
      τ.prob P * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) / Real.exp (π R)) ∧
      (∀ R, HasSum (fun τ : G.Derivation R =>
        τ.prob P * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) (Real.exp (π R))) ∧
      Q = G.namedRows (fun R p => P R p * Real.exp (-∑ i, ζ i * a i R p)) := by
  -- the rows are the tilt of the weights by the potentials
  set ω : G.ProdFun := fun R p => P R p * Real.exp (-∑ i, ζ i * a i R p) with hω
  set Z : V → ℝ := fun S => Real.exp (π S) with hZ
  have hωpos : ∀ R (p : G.Production R), 0 < ω R p := fun R p => mul_pos (hPpos R p) (Real.exp_pos
      _)
  have hQtilt : Q = G.tiltProb ω 1 Z := by
    funext R p
    have h1 : Q R p / P R p = Real.exp (-∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S -
        π R) := by
      rw [← hlog R p, Real.exp_log (div_pos (hQpos R p) (hPpos R p))]
    have h2 : Real.exp (∑ S, (G.mult R p S : ℝ) * π S) = ∏ S, Z S ^ G.mult R p S := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun S _ => by rw [hZ, ← Real.exp_nat_mul]
    rw [div_eq_iff (hPpos R p).ne'] at h1
    rw [h1, tiltProb, Real.exp_sub, Real.exp_add, h2]
    simp only [hω, hZ]
    ring
  have hprobQ : ∀ {R : V} (τ : G.Derivation R), τ.prob Q = τ.prob ω / Z R := fun τ => by
    rw [hQtilt, Derivation.prob_tiltProb (fun S => (Real.exp_pos (π S)).ne') τ, one_pow,
      one_mul]
  have hprobω : ∀ {R : V} (τ : G.Derivation R), τ.prob ω =
      τ.prob P * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) := fun τ => by
    rw [prob_eq_exp_sum hωpos, prob_eq_exp_sum hPpos, ← Real.exp_add]
    congr 1
    have e : ∀ x : (T : V) × G.Production T, Real.log (ω x.1 x.2) =
        Real.log (P x.1 x.2) - ∑ i, ζ i * a i x.1 x.2 := fun x => by
      rw [hω, Real.log_mul (hPpos x.1 x.2).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    simp only [e, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [pathStat_eq_sum_useCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hZsum : ∀ R, HasSum (fun τ : G.Derivation R =>
      τ.prob P * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) (Real.exp (π R)) := by
    intro R
    have h := (hasSum_prob_one hQ hQsub R).mul_left (Real.exp (π R))
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    rw [hprobQ, hprobω, hZ]
    field_simp
  refine ⟨fun R τ => by rw [hprobQ, hprobω], hZsum, ?_⟩
  have hT : ∀ S, (BranchingGap.sizeTransform G ω 1 S).toReal = Z S := fun S => by
    have h1 : BranchingGap.sizeTransform G ω 1 S = ENNReal.ofReal (Z S) := by
      rw [BranchingGap.sizeTransform]
      simp only [ENNReal.ofReal_one, one_pow, one_mul]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => (Derivation.prob_nonneg
        (fun T q => (hωpos T q).le) τ)) ?_]
      · congr 1
        exact (tsum_congr fun τ => hprobω τ).trans (hZsum S).tsum_eq
      · exact (hZsum S).summable.congr fun τ => (hprobω τ).symm
    rw [h1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hQtilt]
  funext R p
  rw [namedRows_apply, tiltProb]
  simp only [hT, mul_one]

/-- **The Pythagorean identity for a law of exponential form.** Let `s` be a rule, `a_i` (`i < k`)
real functions on the productions with bounds `a_{i,0}`, `ζ ≥ 0` multipliers and `c` a real number.
Let `P` be positive, proper and subcritical rows and `Q` proper and subcritical rows with
`Q(τ) = P(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}/e^{c}` on the derivations `τ` from `s`, `X^{a_i}(τ)` the sum
of `a_i` over the productions `τ` uses, and let the divergence of the law of `Q` from the law of `P`
be `−(Σ_i ζ_i·a_{i,0} + c) ≥ 0`. For every probability law `μ` on `Der(s)` with finite expected
uses `t^μ_s` meeting the count conditions `a_i·t^μ_s ≤ a_{i,0}`, the slack
`Σ_i ζ_i·(a_{i,0} − a_i·t^μ_s)` is nonnegative,
`KL_s(μ ‖ P) = KL_s(μ ‖ Q) + KL_s(Q ‖ P) + slack`, and the slack term drops out when every
condition with `ζ_i > 0` is met with equality. -/
theorem discreteRelEntropy_eq_add_of_exponential_form [DecidableEq V] {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hPpos : ∀ R (p : G.Production R), 0 < P R p) (hPsub : G.IsSubcriticalLaw P)
    (hQ : G.IsProperLaw Q) (hQsub : G.IsSubcriticalLaw Q) {ζ : Fin k → ℝ} (hζ : ∀ i, 0 ≤ ζ i)
    {c : ℝ} (hprob : ∀ τ : G.Derivation s, τ.prob Q =
      τ.prob P * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) / Real.exp c)
    (hD0 : 0 ≤ -(∑ i, ζ i * abar i + c))
    (hKL : InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
      (G.derivationMeasure P hP s) = ENNReal.ofReal (-(∑ i, ζ i * abar i + c)))
    {μ : MeasureTheory.Measure (G.Derivation s)} [MeasureTheory.IsProbabilityMeasure μ]
    (huse : G.UsesMeetCountConditions a abar μ) :
    0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p) ∧
      InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) =
        InformationTheory.discreteRelEntropy μ (G.derivationMeasure Q hQ s) +
          InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
            (G.derivationMeasure P hP s) +
          ENNReal.ofReal (∑ i, ζ i *
            (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
      ((∀ i, 0 < ζ i →
          ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
        InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) =
          InformationTheory.discreteRelEntropy μ (G.derivationMeasure Q hQ s) +
            InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
              (G.derivationMeasure P hP s)) := by
  set U := G.expectedCountsUnder μ with hUdef
  set slack := ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * U R p) with hslackdef
  have hslack0 : 0 ≤ slack := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hζ i) (sub_nonneg.2 (huse.2 i))
  -- the split of the divergence along the exponential form
  have hxs : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal) 1 := by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton μ
    have h := ENNReal.hasSum_toReal (h1.symm ▸ ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq fun τ => MeasureTheory.measure_ne_top _ _, h1,
      ENNReal.toReal_one] at h
  have hxL : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal *
      (-∑ i, ζ i * τ.pathStat (a i) - c))
      (-∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * U R p - c) := by
    have h := (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      (hasSum_toReal_mul_pathStat μ huse.1 (a i)).mul_left (ζ i)).neg.sub (hxs.mul_left c)
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    simp only [Finset.mul_sum, mul_sub, mul_neg]
    rw [mul_comm c]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have hval : -∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * U R p - c =
      -(∑ i, ζ i * abar i + c) + slack := by
    rw [hslackdef]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsplit := InformationTheory.tsum_klTerm_eq_add (x := fun τ : G.Derivation s =>
      (μ {τ}).toReal) (y := fun τ => τ.prob P) (z := fun τ => τ.prob Q)
    (fun τ => ENNReal.toReal_nonneg)
    (fun τ => Derivation.prob_pos_of_useCount fun T p _ => hPpos T p)
    (hasSum_prob_one hP hPsub s) (fun τ => Derivation.prob_nonneg hQ.1 τ)
    (hasSum_prob_one hQ hQsub s).summable ((hasSum_prob_one hQ hQsub s).tsum_eq.le)
    (fun τ _ => by
      rw [hprob τ]
      exact div_pos (mul_pos (Derivation.prob_pos_of_useCount fun T p _ => hPpos T p)
        (Real.exp_pos _)) (Real.exp_pos _))
    (fun τ _ => by
      rw [hprob τ, Real.log_div (mul_pos (Derivation.prob_pos_of_useCount fun T p _ =>
          hPpos T p) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (Derivation.prob_pos_of_useCount fun T p _ => hPpos T p).ne'
          (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      ring)
    hxL.summable (by rw [hxL.tsum_eq, hval]; exact add_nonneg hD0 hslack0)
  rw [hxL.tsum_eq, hval, (hasSum_prob_one hQ hQsub s).tsum_eq, sub_self, ENNReal.ofReal_zero,
    add_zero, ENNReal.ofReal_add hD0 hslack0] at hsplit
  have hKLb : InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) =
      ∑' τ, InformationTheory.klTerm (μ {τ}).toReal (τ.prob P) := by
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv]
    exact tsum_congr fun τ => by
      rw [RootConditioning.derivationMeasure_singleton G hP hPsub τ,
        ENNReal.toReal_ofReal (Derivation.prob_nonneg hP.1 τ)]
  have hKLs : InformationTheory.discreteRelEntropy μ (G.derivationMeasure Q hQ s) =
      ∑' τ, InformationTheory.klTerm (μ {τ}).toReal (τ.prob Q) := by
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv]
    exact tsum_congr fun τ => by
      rw [RootConditioning.derivationMeasure_singleton G hQ hQsub τ,
        ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)]
  have hmain : InformationTheory.discreteRelEntropy μ (G.derivationMeasure P hP s) =
      InformationTheory.discreteRelEntropy μ (G.derivationMeasure Q hQ s) +
        InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
          (G.derivationMeasure P hP s) + ENNReal.ofReal slack := by
    rw [hKLb, hKLs, hKL, hsplit, add_assoc]
  refine ⟨hslack0, hmain, fun htight => ?_⟩
  have hs0 : slack = 0 := Finset.sum_eq_zero fun i _ => by
    rcases (hζ i).lt_or_eq with hpos | hzero
    · rw [htight i hpos, sub_self, mul_zero]
    · rw [← hzero, zero_mul]
  rw [hmain, hs0, ENNReal.ofReal_zero, add_zero]

/-- **The exponential form and the Pythagorean identity.** At an admissible grammar with start `s`
and charge `γ`, on either arm, a base law `P⁰` priced at a positive charge and a share vector on
either arm, and a share vector `m⋆` meeting count conditions and minimising `KL_s(P_{γ,m} ‖ P⁰)`
among the share vectors meeting them, with rows `P⋆`: there are `ζ ≥ 0`, zero at every condition met
strictly, and potentials `π` with `ln(P⋆(p|R)/P⁰(p|R)) = −Σ_i ζ_i·a_i(p) + Σ_S c_p(S)·π(S) − π(R)`;
equivalently `P⋆(τ) = P⁰(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}/e^{π(s)}`, with `X^{a_i}(τ)` the total of `a_i`
over the applications of `τ` (`pathStat`), where `Σ_{τ∈Der(R)} P⁰(τ)·e^{−Σ_i ζ_i·X^{a_i}(τ)}`
converges to `e^{π(R)}` at every rule, and `P⋆` is the named law of the weights `P⁰(p|R)·e^{−Σ_i
ζ_i·a_i(p)}`. For every probability law `μ` on `Der(s)` with finite expected uses meeting the
conditions, `KL_s(μ ‖ P⁰) = KL_s(μ ‖ P⋆) + KL_s(P⋆ ‖ P⁰) + Σ_i ζ_i·(a_{i,0} − a_i·t^μ_s)` with a
nonnegative slack term, and the slack term vanishes when every condition with `ζ_i > 0` is met with
equality. -/
theorem countConditions_exponential_theory [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s)) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ),
      (∀ i, 0 ≤ ζ i) ∧
      (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0) ∧
      (∀ R (p : G.Production R),
        Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
          -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
      (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
        τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) /
          Real.exp (π s)) ∧
      (∀ R, HasSum (fun τ : G.Derivation R =>
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
        (Real.exp (π R))) ∧
      G.drawnChart cut γ mstar =
        G.namedRows (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
      ∀ μ : MeasureTheory.Measure (G.Derivation s), MeasureTheory.IsProbabilityMeasure μ →
        G.UsesMeetCountConditions a abar μ →
        0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p) ∧
        InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
          InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
            InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
              (G.shareLaw cutb γb mb s) +
            ENNReal.ofReal (∑ i, ζ i *
              (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
        ((∀ i, 0 < ζ i →
            ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s)) := by
  obtain ⟨hPb, hPbpos, hPbsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  obtain ⟨hQ, hQpos, hQsub⟩ := drawnChart_safe hadm cut hmstar
  set Pb := G.drawnChart cutb γb mb with hPbdef
  set Q := G.drawnChart cut γ mstar with hQdef
  set Nstar := G.drawnUses cut γ mstar s with hNstar
  -- `m⋆` is the minimiser of the closest-pricing theorem
  obtain ⟨m₁, ⟨hm₁, hm₁A⟩, hm₁min, hm₁uniq, -, -, hclos₁, -, -⟩ :=
    countConditions_closest_theory G s γ hadm cut cutb γb mb hγb hmb k a abar ⟨mstar, hmstar, hmeet⟩
  have hsame : mstar = m₁ :=
    hm₁uniq mstar hmstar hmeet (le_antisymm (hmin m₁ hm₁ hm₁A) (hm₁min mstar hmstar hmeet))
  subst hsame
  have hNpos := drawnUses_pos hadm cut hmstar (s := s)
  have hNflow := conservesFlow_drawnUses hadm cut hmstar (s := s)
  have hleast : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) →
      G.ConservesFlow N (Pi.single s 1) → G.MeetsCountConditions a abar N →
      G.countDivergence Pb Nstar ≤ G.countDivergence Pb N := fun N hpos hflow hmeetN =>
    (hclos₁ N (subset_closure ⟨hpos, hflow, hmeetN⟩)).1
  obtain ⟨ζ, π, hζ, hslack, hlog⟩ :=
    exists_multipliers_of_isLeast hPbpos hNpos hNflow hmeet hleast
  have hmass : ∀ R, 0 < G.ruleMass Nstar R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hNpos R p) (Finset.single_le_sum (fun q _ => (hNpos R q).le)
      (Finset.mem_univ p))
  have hratio : ∀ R (p : G.Production R), Nstar R p / (G.ruleMass Nstar R * Pb R p) = Q R p / Pb R p
      :=
    fun R p => by
      rw [hNstar, drawnUses_eq_ruleMass_mul hadm cut hmstar R p, ← hNstar,
        mul_div_mul_left _ _ (hmass R).ne']
  have hlog' : ∀ R (p : G.Production R), Real.log (Q R p / Pb R p) =
      -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R := fun R p => by
    rw [← hratio R p]; exact hlog R p
  obtain ⟨hprobR, hZsum, hpart⟩ := eq_namedRows_of_log_div_eq hPbpos hQ hQpos hQsub hlog'
  have hprob : ∀ τ : G.Derivation s, τ.prob Q =
      τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) / Real.exp (π s) := hprobR s
  -- the count function at the closest flow, through the multipliers
  have hr : ∀ R (p : G.Production R), Real.log (Q R p / Pb R p) = -G.refusalReducedCost a ζ π R p :=
    fun R p => by rw [hlog' R p, refusalReducedCost_apply]; ring
  have hDstar : G.countDivergence Pb Nstar =
      -(∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * Nstar R p + π s) := by
    rw [← sum_refusalReducedCost_mul hNflow a ζ π, countDivergence_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hratio R p, hr R p]; ring
  have hcs : ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = ∑ i, ζ i * abar i :=
    Finset.sum_congr rfl fun i _ => by
      rcases (hmeet i).lt_or_eq with hlt | heq
      · rw [hslack i hlt, zero_mul, zero_mul]
      · rw [heq]
  have hD0 : 0 ≤ G.countDivergence Pb Nstar :=
    countDivergence_drawnUses_nonneg hadm cut hmstar hPb hPbpos
  have hbase : G.shareLaw cutb γb mb s = G.derivationMeasure Pb hPb s :=
    G.shareLaw_of_isProperLaw cutb γb mb s hPb
  have hstarlaw : G.shareLaw cut γ mstar s = G.derivationMeasure Q hQ s :=
    G.shareLaw_of_isProperLaw cut γ mstar s hQ
  have hKLstar : InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
      (G.shareLaw cutb γb mb s) = ENNReal.ofReal (G.countDivergence Pb Nstar) :=
    discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hmstar hγb hmb
  refine ⟨ζ, π, hζ, hslack, hlog', hprob, hZsum, hpart, fun μ hμ huse => ?_⟩
  rw [hbase, hstarlaw]
  rw [hstarlaw, hbase] at hKLstar
  have hD : G.countDivergence Pb Nstar = -(∑ i, ζ i * abar i + π s) := by rw [hDstar, hcs]
  exact discreteRelEntropy_eq_add_of_exponential_form hPb hPbpos hPbsub hQ hQsub hζ hprob
    (hD ▸ hD0) (hD ▸ hKLstar) huse

section

open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The multiplier of a doubled condition is not unique.** A vector meets a list of count
conditions with condition `j` repeated in front exactly when it meets the list; and whenever two
distinct indices carry the same condition, a multiplier pair `(ζ, π)` satisfying every clause of
the exponential form and the Pythagorean identity at a share vector `m⋆`, with positive total
`ζ_{i₁} + ζ_{i₂}` on the two copies, has a second multiplier `ζ′ ≠ ζ` satisfying every clause with
the same `π`. -/
theorem countConditions_multiplier_not_unique (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (cut cutb : Bool) (γb mb mstar : G.ProdFun) :
    (∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (j : Fin k) (N : G.ProdFun),
      G.MeetsCountConditions (Matrix.vecCons (a j) a) (Matrix.vecCons (abar j) abar) N ↔
        G.MeetsCountConditions a abar N) ∧
    ∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (i₁ i₂ : Fin k), i₁ ≠ i₂ →
      a i₁ = a i₂ → abar i₁ = abar i₂ → ∀ (ζ : Fin k → ℝ) (π : V → ℝ), 0 < ζ i₁ + ζ i₂ →
      ((∀ i, 0 ≤ ζ i) ∧
        (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0)
            ∧
        (∀ R (p : G.Production R),
          Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
            -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) /
            Real.exp (π s)) ∧
        (∀ R, HasSum (fun τ : G.Derivation R =>
            τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
          (Real.exp (π R))) ∧
        G.drawnChart cut γ mstar = G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          G.UsesMeetCountConditions a abar μ →
          0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)
              ∧
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s) +
              ENNReal.ofReal (∑ i, ζ i *
                (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
          ((∀ i, 0 < ζ i →
              ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
            InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
              InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
                InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                  (G.shareLaw cutb γb mb s))) →
      ∃ ζ' : Fin k → ℝ, ζ' ≠ ζ ∧
        (∀ i, 0 ≤ ζ' i) ∧
        (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ' i
            = 0) ∧
        (∀ R (p : G.Production R),
          Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
            -∑ i, ζ' i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ' i * τ.pathStat (a i)) /
            Real.exp (π s)) ∧
        (∀ R, HasSum (fun τ : G.Derivation R =>
            τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ' i * τ.pathStat (a i)))
          (Real.exp (π R))) ∧
        G.drawnChart cut γ mstar = G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ' i * a i R p)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          G.UsesMeetCountConditions a abar μ →
          0 ≤ ∑ i, ζ' i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R
              p) ∧
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s) +
              ENNReal.ofReal (∑ i, ζ' i *
                (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
          ((∀ i, 0 < ζ' i →
              ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
            InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
              InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
                InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                  (G.shareLaw cutb γb mb s)) := by
  refine ⟨fun k a abar j N => ?_, ?_⟩
  · simp only [MeetsCountConditions, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    exact ⟨fun h => h.2, fun h => ⟨h j, h⟩⟩
  intro k a abar i₁ i₂ hne ha habar ζ π hpos hform
  wlog h2 : ζ i₂ ≠ 0 generalizing i₁ i₂
  · have h1 : ζ i₁ ≠ 0 := by
      intro h1
      rw [not_not.1 h2, h1, add_zero] at hpos
      exact lt_irrefl _ hpos
    exact this i₂ i₁ hne.symm ha.symm habar.symm (by rwa [add_comm]) h1
  obtain ⟨hnn, hslack, hrow, hpath, hsum, hpart, hpy⟩ := hform
  set ζ' : Fin k → ℝ :=
    fun i => ζ i + (if i = i₁ then ζ i₂ else 0) - (if i = i₂ then ζ i₂ else 0) with hζ'
  have hmove : ∀ g : Fin k → ℝ, g i₁ = g i₂ → ∑ i, ζ' i * g i = ∑ i, ζ i * g i := by
    intro g hg
    simp only [hζ', sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hg]
    ring
  have h1' : ζ' i₁ = ζ i₁ + ζ i₂ := by simp [hζ', hne]
  have h2' : ζ' i₂ = 0 := by simp [hζ', hne.symm]
  have hother : ∀ i, i ≠ i₁ → i ≠ i₂ → ζ' i = ζ i := by
    intro i h h'
    simp [hζ', h, h']
  refine ⟨ζ', fun h => h2 ?_, fun i => ?_, fun i hi => ?_, fun R p => ?_, fun τ => ?_,
    fun R => ?_, ?_, fun μ hμ hU => ?_⟩
  · rw [← h2', h]
  · rcases eq_or_ne i i₁ with rfl | hi1
    · rw [h1']
      exact add_nonneg (hnn _) (hnn _)
    rcases eq_or_ne i i₂ with rfl | hi2
    · rw [h2']
    rw [hother i hi1 hi2]
    exact hnn i
  · rcases eq_or_ne i i₁ with rfl | hi1
    · have hi2 : ∑ R, ∑ p : G.Production R, a i₂ R p * G.drawnUses cut γ mstar s R p < abar i₂ := by
        rwa [← ha, ← habar]
      rw [h1', hslack _ hi, hslack _ hi2, add_zero]
    rcases eq_or_ne i i₂ with rfl | hi2
    · exact h2'
    rw [hother i hi1 hi2]
    exact hslack i hi
  · rw [hmove (fun i => a i R p) (by rw [ha])]
    exact hrow R p
  · rw [hmove (fun i => τ.pathStat (a i)) (by rw [ha])]
    exact hpath τ
  · have e : (fun τ : G.Derivation R => τ.prob (G.drawnChart cutb γb mb) *
          Real.exp (-∑ i, ζ' i * τ.pathStat (a i))) =
        fun τ => τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) := by
      funext τ
      rw [hmove (fun i => τ.pathStat (a i)) (by rw [ha])]
    rw [e]
    exact hsum R
  · refine hpart.trans ?_
    congr 1
    funext R p
    rw [hmove (fun i => a i R p) (by rw [ha])]
  · obtain ⟨h0, hpy1, hpy2⟩ := hpy μ hμ hU
    have e := hmove
      (fun i => abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)
      (by rw [ha, habar])
    refine ⟨by rw [e]; exact h0, by rw [e]; exact hpy1, fun h => hpy2 fun i hi => ?_⟩
    have h1pos : 0 < ζ i₁ + ζ i₂ → ∑ R, ∑ p : G.Production R, a i₂ R p * G.expectedCountsUnder μ R p
        =
        abar i₂ := fun hp => by
      rw [← ha, ← habar]
      exact h i₁ (h1' ▸ hp)
    rcases eq_or_ne i i₁ with rfl | hi1
    · rw [ha, habar]
      exact h1pos (by linarith [hnn i₂])
    rcases eq_or_ne i i₂ with rfl | hi2
    · exact h1pos (by linarith [hnn i])
    exact h i (by rwa [hother i hi1 hi2])

end

end Skeleton

end PricedGrammars

end ExponentialForm

section CountConditionsDuality

open scoped ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

namespace Derivation

variable {G : Skeleton V}

/-- **The likelihood of rows times an exponential factor**: `(Q·e^f)(τ) = Q(τ)·e^{X^f(τ)}`, with
`X^f(τ)` the sum of `f` over the productions used in `τ`. -/
theorem prob_mul_exp (Q f : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob (fun T p => Q T p * Real.exp (f T p)) = τ.prob Q * Real.exp (τ.pathStat f) := by
  rw [prob, prob, pathStat, Multiset.prod_map_mul, Real.exp_multiset_sum, Multiset.map_map]
  rfl

/-- **The likelihood of the weights of count conditions**: under the rows
`Q(p|T)·e^{−Σ_i ζ_i a_i(p)}` a derivation has likelihood `Q(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}`, with
`X^{a_i}(τ)` the sum of `a_i` over the productions used in `τ`. -/
theorem prob_mul_exp_neg_sum (Q : G.ProdFun) {k : ℕ} (a : Fin k → G.ProdFun) (ζ : Fin k → ℝ)
    {R : V} (τ : G.Derivation R) :
    τ.prob (fun T p => Q T p * Real.exp (-∑ i, ζ i * a i T p)) =
      τ.prob Q * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) := by
  rw [prob_mul_exp Q (fun T p => -∑ i, ζ i * a i T p)]
  congr 2
  simp only [pathStat, Multiset.sum_map_neg, Multiset.sum_map_sum, Multiset.sum_map_mul_left]

end Derivation

variable [DecidableEq V]

/-- **A share law meets the conditions when its expected uses do.** Here `G` is admissible from `s`
at the charge `γ` and `m` is a share vector. -/
theorem usesMeetCountConditions_shareLaw {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) :
    G.UsesMeetCountConditions a abar (G.shareLaw cut γ m s) := by
  refine ⟨fun R p => ?_, by rwa [expectedCountsUnder_shareLaw hadm cut hm]⟩
  have hc : ∀ τ : G.Derivation s, DerivationLaw.derivProductionCount G p τ =
      ((Derivation.useCount ⟨R, p⟩ τ : ℕ) : ℝ≥0∞) := fun τ =>
    (VisitationNeumann.useCount_cast p τ).symm
  simp only [hc]
  rw [lintegral_useCount_shareLaw hadm cut hm R p]
  exact ENNReal.ofReal_ne_top

/-- **Weak duality for count conditions.** At an admissible grammar with start `s`, a base law `P⁰`
priced at a positive charge and a share vector on either arm, count conditions `(a, ā)`, multipliers
`ζ ≥ 0` and the tilted total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}` summing to the real `Z`,
with `X^{a_i}(τ)` the sum of `a_i` over the productions used in `τ`: every probability law `μ` on
the derivations from `s` whose expected uses are finite and meet the conditions has
`KL_s(μ ‖ P⁰) ≥ −ln Z − Σ_i ζ_i a_{i,0}`, by the Gibbs inequality against the named law
`P⁰·e^{−ζ·X}/Z`. -/
theorem countConditions_weakDuality {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {ζ : Fin k → ℝ} (hζ : ∀ i, 0 ≤ ζ i) {Z : ℝ}
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      G.UsesMeetCountConditions a abar μ →
      ENNReal.ofReal (-Real.log Z - ∑ i, ζ i * abar i) ≤
        InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) := by
  intro μ hμ huse
  obtain ⟨hPb, hPbpos, hPbsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  set Pb := G.drawnChart cutb γb mb with hPbdef
  set U := G.expectedCountsUnder μ with hUdef
  have hy : ∀ τ : G.Derivation s, 0 < τ.prob Pb := fun τ =>
    Derivation.prob_pos_of_useCount fun T p _ => hPbpos T p
  have hys := hasSum_prob_one hPb hPbsub s
  have : Nonempty (G.Derivation s) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hys)
  have hterm : ∀ τ : G.Derivation s,
      0 < τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) := fun τ =>
    mul_pos (hy τ) (Real.exp_pos _)
  have hZpos : 0 < Z := by
    obtain ⟨τ₀⟩ := ‹Nonempty (G.Derivation s)›
    rw [← hZ.tsum_eq]
    exact hZ.summable.tsum_pos (fun τ => (hterm τ).le) τ₀ (hterm τ₀)
  set z : G.Derivation s → ℝ := fun τ =>
    τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) / Z with hzdef
  have hzs : HasSum z 1 := by
    have h := hZ.div_const Z
    rwa [div_self hZpos.ne'] at h
  set L : G.Derivation s → ℝ := fun τ => -∑ i, ζ i * τ.pathStat (a i) - Real.log Z with hLdef
  have hL : ∀ τ : G.Derivation s, Real.log (z τ) - Real.log (τ.prob Pb) = L τ := fun τ => by
    rw [hzdef, hLdef]
    simp only
    rw [Real.log_div (hterm τ).ne' hZpos.ne', Real.log_mul (hy τ).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have hxs : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal) 1 := by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton μ
    have h := ENNReal.hasSum_toReal (h1.symm ▸ ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq fun τ => MeasureTheory.measure_ne_top _ _, h1,
      ENNReal.toReal_one] at h
  set S := -∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * U R p - Real.log Z with hSdef
  have hxL : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal * L τ) S := by
    have h := (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      (hasSum_toReal_mul_pathStat μ huse.1 (a i)).mul_left (ζ i)).neg.sub
        (hxs.mul_left (Real.log Z))
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    simp only [hLdef, Finset.mul_sum, mul_sub, mul_neg]
    rw [mul_comm (Real.log Z)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdualS : -Real.log Z - ∑ i, ζ i * abar i ≤ S := by
    have : ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * U R p ≤ ∑ i, ζ i * abar i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (huse.2 i) (hζ i)
    rw [hSdef]; linarith
  have hKLb : InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
      ∑' τ, InformationTheory.klTerm (μ {τ}).toReal (τ.prob Pb) := by
    rw [G.shareLaw_of_isProperLaw cutb γb mb s hPb, InformationTheory.discreteRelEntropy_eq,
      InformationTheory.discDiv]
    exact tsum_congr fun τ => by
      rw [RootConditioning.derivationMeasure_singleton G hPb hPbsub τ,
        ENNReal.toReal_ofReal (Derivation.prob_nonneg hPb.1 τ)]
  refine le_trans (ENNReal.ofReal_le_ofReal hdualS) ?_
  rcases lt_or_ge S 0 with hneg | hS0
  · rw [ENNReal.ofReal_of_nonpos hneg.le]; exact zero_le
  have hsplit := InformationTheory.tsum_klTerm_eq_add (x := fun τ : G.Derivation s =>
      (μ {τ}).toReal) (y := fun τ => τ.prob Pb) (z := z) (L := L)
    (fun τ => ENNReal.toReal_nonneg) hy hys
    (fun τ => (div_pos (hterm τ) hZpos).le) hzs.summable hzs.tsum_eq.le
    (fun τ _ => div_pos (hterm τ) hZpos) (fun τ _ => hL τ) hxL.summable
    (by rw [hxL.tsum_eq]; exact hS0)
  rw [hKLb, hsplit, hxL.tsum_eq]
  calc ENNReal.ofReal S ≤ ∑' τ, InformationTheory.klTerm (μ {τ}).toReal (z τ) + ENNReal.ofReal S :=
        le_add_self
    _ ≤ _ := le_self_add

/-- **A real supersolution stands for the tilted total.** At an admissible grammar with start `s`
and a base law `P⁰` priced at a positive charge and a share vector on either arm, at every real `ζ`:
a nonnegative real `b` with `weightedTreeOp` of the weights `P⁰(p|R)·e^{−Σ_i ζ_i a_i(p)}` at most
`b` at every rule makes the tilted total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}` finite, with
`X^{a_i}(τ)` the sum of `a_i` over the productions used in `τ`; every value `Z` it sums to has
`0 < Z ≤ b(s)`, hence `−ln b(s) − Σ_i ζ_i a_{i,0} ≤ −ln Z − Σ_i ζ_i a_{i,0}`, and at every arm `cut`
and production function `m̂` the gap read from `b` is at least the gap read from `Z`. -/
theorem countConditions_supersolution {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {ζ : Fin k → ℝ} {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hsuper : ∀ R, DerivationLaw.weightedTreeOp G
      (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) b R ≤ b R) :
    (∃ Z : ℝ, HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) ∧
    ∀ Z : ℝ, HasSum (fun τ : G.Derivation s =>
        τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z →
      0 < Z ∧ Z ≤ b s ∧
      -Real.log (b s) - ∑ i, ζ i * abar i ≤ -Real.log Z - ∑ i, ζ i * abar i ∧
      ∀ (cut : Bool) {mhat : G.ProdFun},
        G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
            (-Real.log Z - ∑ i, ζ i * abar i) ≤
          G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) +
            Real.log (b s) + ∑ i, ζ i * abar i := by
  obtain ⟨hPb, hPbpos, hPbsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  set Pb := G.drawnChart cutb γb mb with hPbdef
  set ω : G.ProdFun := fun R p => Pb R p * Real.exp (-∑ i, ζ i * a i R p) with hω
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p =>
    mul_nonneg (hPbpos T p).le (Real.exp_pos _).le
  set f : G.Derivation s → ℝ := fun τ =>
    τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) with hfdef
  have hfω : ∀ τ : G.Derivation s, f τ = τ.prob ω := fun τ =>
    (Derivation.prob_mul_exp_neg_sum Pb a ζ τ).symm
  have hf0 : ∀ τ, 0 ≤ f τ := fun τ =>
    mul_nonneg (Derivation.prob_nonneg hPb.1 τ) (Real.exp_pos _).le
  have hle : ∑' τ : G.Derivation s, ENNReal.ofReal (f τ) ≤ ENNReal.ofReal (b s) := by
    simp only [hfω]
    rw [TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω0 s]
    exact TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed ω hω0 hb hsuper s
  have hsum : Summable f := by
    refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
      fun τ => ?_
    exact ENNReal.toReal_ofReal (hf0 τ)
  refine ⟨⟨_, hsum.hasSum⟩, fun Z hZ => ?_⟩
  -- positivity: a derivation from `s` exists and every term is positive
  have hys := hasSum_prob_one hPb hPbsub s
  have : Nonempty (G.Derivation s) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hasSum_empty.unique hys)
  have hterm : ∀ τ : G.Derivation s, 0 < f τ := fun τ =>
    mul_pos (Derivation.prob_pos_of_useCount fun T p _ => hPbpos T p) (Real.exp_pos _)
  have hZpos : 0 < Z := by
    obtain ⟨τ₀⟩ := ‹Nonempty (G.Derivation s)›
    rw [← hZ.tsum_eq]
    exact hZ.summable.tsum_pos (fun τ => (hterm τ).le) τ₀ (hterm τ₀)
  have hZb : Z ≤ b s := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hb s), ← hZ.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hf0 hZ.summable]
    exact hle
  have hlog := Real.log_le_log hZpos hZb
  exact ⟨hZpos, hZb, by linarith, fun _ _ => by linarith⟩

/-- **The duality gap.** At an admissible grammar with start `s`, a base law `P⁰` priced at a
positive charge and a share vector on either arm, count conditions `(a, ā)`, multipliers `ζ ≥ 0` and
the tilted total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}` summing to the real `Z`, with
`X^{a_i}(τ)` the sum of `a_i` over the productions used in `τ`, let `m̂` be a share vector on either
arm, with no condition on its expected uses `t^{m̂}_s`. Then `KL_s(P_{γ,m̂} ‖ P⁰) = 𝒦(t^{m̂}_s)`,
with `𝒦` the count function of `P⁰`, and at every probability law `μ` on the derivations from `s`
with finite expected uses meeting the conditions and finite divergence,
`𝒦(t^{m̂}_s) ≤ KL_s(μ ‖ P⁰) + g` in the reals, with the real (possibly negative) gap
`g = 𝒦(t^{m̂}_s) − (−ln Z − Σ_i ζ_i a_{i,0})`. -/
theorem countConditions_dualityGap {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cut cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {mhat : G.ProdFun} (hmhat : G.IsShareVector mhat)
    {ζ : Fin k → ℝ} (hζ : ∀ i, 0 ≤ ζ i) {Z : ℝ}
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    InformationTheory.discreteRelEntropy (G.shareLaw cut γ mhat s) (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s)) ∧
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      G.UsesMeetCountConditions a abar μ →
      InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ≠ ⊤ →
      G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) ≤
        (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s)).toReal +
          (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
            (-Real.log Z - ∑ i, ζ i * abar i)) := by
  refine ⟨discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hmhat hγb hmb (s := s),
    fun μ hμ huse hfin => ?_⟩
  have hwd := countConditions_weakDuality hadm hγb hmb hζ hZ μ hμ huse
  have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hwd
  linarith

/-- **The answer is within the gap of the closest law.** At an admissible grammar with start `s`, a
base law `P⁰` priced at a positive charge and a share vector on either arm, count conditions
`(a, ā)`, multipliers `ζ ≥ 0` and the tilted total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}`
summing to the real `Z`, with `X^{a_i}(τ)` the sum of `a_i` over the productions used in `τ`, and,
on either arm, `m⋆` a share vector whose expected uses meet the conditions and whose law is closest
to `P⁰` among the share vectors that do, and with the answer `m̂` a share vector whose expected uses
`t^{m̂}_s` meet the conditions: the gap `g = 𝒦(t^{m̂}_s) − (−ln Z − Σ_i ζ_i a_{i,0})` is
nonnegative, with `𝒦` the count function of `P⁰`, and `KL_s(P_{γ,m̂} ‖ P_{γ,m⋆}) ≤ g`. -/
theorem countConditions_dualityGap_closest {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cut cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s))
    {mhat : G.ProdFun} (hmhat : G.IsShareVector mhat)
    (hmeethat : G.MeetsCountConditions a abar (G.drawnUses cut γ mhat s))
    {ζ : Fin k → ℝ} (hζ : ∀ i, 0 ≤ ζ i) {Z : ℝ}
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    0 ≤ G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
        (-Real.log Z - ∑ i, ζ i * abar i) ∧
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mhat s)
          (G.shareLaw cut γ mstar s) ≤
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
          (-Real.log Z - ∑ i, ζ i * abar i)) := by
  obtain ⟨hPb, hPbpos, -⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  have hμs : IsProbabilityMeasure (G.shareLaw cut γ mstar s) :=
    isProbabilityMeasure_shareLaw hadm cut hmstar s
  have hμh : IsProbabilityMeasure (G.shareLaw cut γ mhat s) :=
    isProbabilityMeasure_shareLaw hadm cut hmhat s
  obtain ⟨ζ₀, π₀, -, -, -, -, -, -, hpyth⟩ :=
    countConditions_exponential_theory G s γ hadm cut cutb γb mb hγb hmb k a abar mstar hmstar
      hmeet hmin
  have hsplit := (hpyth _ hμh (usesMeetCountConditions_shareLaw hadm cut hmhat hmeethat)).2.1
  have hwd := countConditions_weakDuality hadm hγb hmb hζ hZ
    (G.shareLaw cut γ mstar s) hμs (usesMeetCountConditions_shareLaw hadm cut hmstar hmeet)
  have hwdh := countConditions_weakDuality hadm hγb hmb hζ hZ
    (G.shareLaw cut γ mhat s) hμh (usesMeetCountConditions_shareLaw hadm cut hmhat hmeethat)
  have hKLh := discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hmhat hγb hmb (s := s)
  rw [hKLh] at hsplit hwdh
  have hD0 := countDivergence_drawnUses_nonneg hadm cut hmhat hPb hPbpos (s := s)
  set D := G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s)
  set A := InformationTheory.discreteRelEntropy (G.shareLaw cut γ mhat s)
    (G.shareLaw cut γ mstar s)
  set B := InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
    (G.shareLaw cutb γb mb s)
  set d := -Real.log Z - ∑ i, ζ i * abar i
  refine ⟨sub_nonneg.2 ((ENNReal.ofReal_le_ofReal_iff hD0).1 hwdh), ?_⟩
  -- `ofReal D = A + B + slack ≥ A + ofReal d`, and `ofReal (D − d) ≥ ofReal D − ofReal d`
  have h1 : A + ENNReal.ofReal d ≤ ENNReal.ofReal D := by
    rw [hsplit]
    calc A + ENNReal.ofReal d ≤ A + B := add_le_add_right hwd _
      _ ≤ _ := le_self_add
  rcases le_or_gt d 0 with hd | hd
  · calc A ≤ ENNReal.ofReal D := le_self_add.trans h1
      _ ≤ ENNReal.ofReal (D - d) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_sub _ hd.le]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h1

/-- **The gap at an answer read from the weights is the slackness residual.** At every real `ζ`: if
the weights `ω_ζ = P⁰(p|R)·e^{−Σ_i ζ_i a_i(p)}` have a finite tree total (`NamedLaw.treeTotal`) at
every rule and the drawn rows of `m̂` are their named-law reading (`namedRows`), then for the value
`Z` of the tilted total at `s` the gap is `𝒦(t^{m̂}_s) − (−ln Z − Σ_i ζ_i a_{i,0}) = Σ_i
ζ_i·(a_{i,0} − Σ_p a_i(p)·t^{m̂}_s(p))`, with no condition on `t^{m̂}_s`. Here `G` is admissible
from `s` at the charge `γ`, the base law `P⁰` is priced at a positive charge `γb` and a share vector
`mb`, `m̂` is a share vector, each on either arm, `𝒦` is the count function of `P⁰`
(`countDivergence`) and `t^{m̂}_s` the expected uses at `m̂` from `s`. -/
theorem countConditions_tiltedGap {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cut cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {mhat : G.ProdFun} (hmhat : G.IsShareVector mhat) {ζ : Fin k → ℝ}
    (hfin : ∀ R, NamedLaw.treeTotal (G := G)
      (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤)
    (htilt : G.drawnChart cut γ mhat =
      G.namedRows (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)))
    {Z : ℝ} (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
        (-Real.log Z - ∑ i, ζ i * abar i) =
      ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mhat s R p) := by
  obtain ⟨-, hPbpos, -⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm cut hmhat
  set Pb := G.drawnChart cutb γb mb with hPbdef
  set ω : G.ProdFun := fun R p => Pb R p * Real.exp (-∑ i, ζ i * a i R p) with hω
  have hωpos : ∀ R (p : G.Production R), 0 < ω R p := fun R p => mul_pos (hPbpos R p) (Real.exp_pos
      _)
  set T : V → ℝ := fun S => (NamedLaw.treeTotal (G := G) ω S).toReal with hT
  have hTst : ∀ S, (BranchingGap.sizeTransform G ω 1 S).toReal = T S := fun S => by
    simp only [hT]
    rw [NamedLaw.treeTotal_eq_sizeTransform ω fun T p => (hωpos T p).le]
  have hTpos : ∀ S, 0 < T S := fun S =>
    ENNReal.toReal_pos (NamedLaw.treeTotal_pos hadm.productive hωpos S).ne' (hfin S)
  set π : V → ℝ := fun S => Real.log (T S) with hπ
  -- the log form of the rows read from the weights
  have hlog' : ∀ R (p : G.Production R), Real.log (G.drawnChart cut γ mhat R p / Pb R p) =
      -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R := fun R p => by
    rw [htilt, namedRows_apply]
    simp only [hTst]
    have hprod : 0 < ∏ S, T S ^ G.mult R p S :=
      Finset.prod_pos fun S _ => pow_pos (hTpos S) _
    rw [show ω R p * (∏ S, T S ^ G.mult R p S) / T R / Pb R p =
        Real.exp (-∑ i, ζ i * a i R p) * (∏ S, T S ^ G.mult R p S) / T R by
      rw [hω]; field_simp [(hPbpos R p).ne']]
    rw [Real.log_div (mul_pos (Real.exp_pos _) hprod).ne' (hTpos R).ne',
      Real.log_mul (Real.exp_pos _).ne' hprod.ne', Real.log_exp, Real.log_prod
        (fun S _ => (pow_pos (hTpos S) _).ne')]
    simp only [Real.log_pow, hπ]
  -- the tilted total from `s` is the tree total
  have hfinST : ∀ S, BranchingGap.sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    rw [← NamedLaw.treeTotal_eq_sizeTransform ω fun T p => (hωpos T p).le]; exact hfin S
  have hneST : ∀ S, BranchingGap.sizeTransform G ω 1 S ≠ 0 := fun S => by
    rw [← NamedLaw.treeTotal_eq_sizeTransform ω fun T p => (hωpos T p).le]
    exact (NamedLaw.treeTotal_pos hadm.productive hωpos S).ne'
  have hZT : HasSum (fun τ : G.Derivation s =>
      τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) (T s) := by
    have h := (hasSum_prob_one hQ hQsub s).mul_left (T s)
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    rw [htilt, prob_namedRows hfinST hneST τ, hTst, hω,
      Derivation.prob_mul_exp_neg_sum Pb a ζ τ]
    field_simp [(hTpos s).ne']
  have hZeq : Z = T s := hZ.unique hZT
  -- the count function along the log form
  set N := G.drawnUses cut γ mhat s with hN
  have hNpos := drawnUses_pos hadm cut hmhat (s := s)
  have hNflow := conservesFlow_drawnUses hadm cut hmhat (s := s)
  have hmass : ∀ R, 0 < G.ruleMass N R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hNpos R p) (Finset.single_le_sum (fun q _ => (hNpos R q).le)
      (Finset.mem_univ p))
  have hratio : ∀ R (p : G.Production R), N R p / (G.ruleMass N R * Pb R p) =
      G.drawnChart cut γ mhat R p / Pb R p := fun R p => by
    rw [hN, drawnUses_eq_ruleMass_mul hadm cut hmhat R p, ← hN,
      mul_div_mul_left _ _ (hmass R).ne']
  have hr : ∀ R (p : G.Production R), Real.log (G.drawnChart cut γ mhat R p / Pb R p) =
      -G.refusalReducedCost a ζ π R p := fun R p => by
    rw [hlog' R p, refusalReducedCost_apply]; ring
  have hD : G.countDivergence Pb N =
      -(∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p + π s) := by
    rw [← sum_refusalReducedCost_mul hNflow a ζ π, countDivergence_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hratio R p, hr R p]; ring
  rw [hD, hZeq]
  simp only [hπ, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Strong duality at every multiplier pair of the exponential form.** At an admissible grammar
with start `s`, a base law `P⁰` priced at a positive charge and a share vector on either arm, and a
share vector `m⋆` whose expected uses `t^{m⋆}_s` meet the conditions, with drawn rows `P⋆`: every
real `ζ` (of any sign) and potential `π` with complementary slackness (`ζ_i = 0` where `t^{m⋆}_s`
meets condition `i` strictly) and the log form
`ln(P⋆(p|R)/P⁰(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S)·π(S) − π(R)` at every production give the tilted
total `Z_ζ(s) = Σ_τ P⁰(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}`, with `X^{a_i}(τ)` the sum of `a_i` over the
productions used in `τ`, the value `e^{π(s)}`, and close the gap: the count function `𝒦` of `P⁰` has
`𝒦(t^{m⋆}_s) = −ln e^{π(s)} − Σ_i ζ_i a_{i,0}`, and `KL_s(P⋆ ‖ P⁰)` is its extended value. -/
theorem countConditions_strongDuality {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {cut cutb : Bool} {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s)) :
    ∀ (ζ : Fin k → ℝ) (π : V → ℝ),
      (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0) →
      (∀ R (p : G.Production R),
        Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
          -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) →
      HasSum (fun τ : G.Derivation s =>
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
        (Real.exp (π s)) ∧
      G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) =
        -Real.log (Real.exp (π s)) - ∑ i, ζ i * abar i ∧
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (-Real.log (Real.exp (π s)) - ∑ i, ζ i * abar i) := by
  intro ζ π hslack hlog'
  obtain ⟨-, hPbpos, -⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  obtain ⟨hQ, hQpos, hQsub⟩ := drawnChart_safe hadm cut hmstar
  have hKL := discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hmstar hγb hmb (s := s)
  set Pb := G.drawnChart cutb γb mb with hPbdef
  set Q := G.drawnChart cut γ mstar with hQdef
  -- the rows `P⋆` are the potential reading of the weights `P⁰·e^{−ζ·a}` at `e^π`
  have hQeq : Q = G.tiltProb (fun R p => Pb R p * Real.exp (-∑ i, ζ i * a i R p)) 1
      (fun S => Real.exp (π S)) := by
    funext R p
    have hQRp : Q R p = Pb R p * Real.exp (-∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S
        - π R) := by
      rw [← hlog' R p, Real.exp_log (div_pos (hQpos R p) (hPbpos R p))]
      field_simp [(hPbpos R p).ne']
    rw [hQRp, tiltProb, Real.exp_sub, Real.exp_add, Real.exp_sum]
    simp only [Real.exp_nat_mul]
    ring
  -- the likelihood telescopes: `P⋆(τ) = P⁰(τ)·e^{−ζ·X(τ)}/e^{π(s)}`
  have hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob Pb * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) (Real.exp (π s)) := by
    have h := (hasSum_prob_one hQ hQsub s).mul_left (Real.exp (π s))
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    rw [hQeq, Derivation.prob_tiltProb (fun S => (Real.exp_pos (π S)).ne') τ, one_pow,
      one_mul, Derivation.prob_mul_exp_neg_sum Pb a ζ τ]
    field_simp
  -- the count function along the log form, and complementary slackness
  set Nstar := G.drawnUses cut γ mstar s with hNstar
  have hNpos := drawnUses_pos hadm cut hmstar (s := s)
  have hNflow := conservesFlow_drawnUses hadm cut hmstar (s := s)
  have hmass : ∀ R, 0 < G.ruleMass Nstar R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hNpos R p) (Finset.single_le_sum (fun q _ => (hNpos R q).le)
      (Finset.mem_univ p))
  have hratio : ∀ R (p : G.Production R), Nstar R p / (G.ruleMass Nstar R * Pb R p) =
      Q R p / Pb R p := fun R p => by
    rw [hNstar, drawnUses_eq_ruleMass_mul hadm cut hmstar R p, ← hNstar,
      mul_div_mul_left _ _ (hmass R).ne']
  have hr : ∀ R (p : G.Production R), Real.log (Q R p / Pb R p) =
      -G.refusalReducedCost a ζ π R p := fun R p => by
    rw [hlog' R p, refusalReducedCost_apply]; ring
  have hDstar : G.countDivergence Pb Nstar =
      -(∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * Nstar R p + π s) := by
    rw [← sum_refusalReducedCost_mul hNflow a ζ π, countDivergence_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hratio R p, hr R p]; ring
  have hcs : ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * Nstar R p = ∑ i, ζ i * abar i :=
    Finset.sum_congr rfl fun i _ => by
      rcases (hmeet i).lt_or_eq with hlt | heq
      · rw [hslack i hlt, zero_mul, zero_mul]
      · rw [heq]
  have hD : G.countDivergence Pb Nstar = -Real.log (Real.exp (π s)) - ∑ i, ζ i * abar i := by
    rw [hDstar, hcs, Real.log_exp]; ring
  exact ⟨hZ, hD, by rw [hKL, hD]⟩

end Skeleton

end PricedGrammars

end CountConditionsDuality
