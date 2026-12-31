/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.LadderVarentropy
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution

/-!
# The exponential progeny tail discharges the premises of the floor

The statement that the floor of the ladder of effective counts lies strictly below one is
proved in general from two premises: a strictly positive lower bound on the production
probabilities, and a finite exponential moment of the total progeny at some multiplier
strictly above one. This file discharges both for a strictly positive assignment of a
subcritical grammar, so that the floor — and with it the left half of the window around
order one that the varentropy results use (the graded mass is finite at `1 − η` for some
`η > 0`), the limit at order one, and the slope there — hold with nothing assumed beyond the
hypotheses on the assignment itself.

The first premise is elementary: a grammar has finitely many productions, so a strictly
positive assignment has a strictly positive least production probability.

The second is not elementary; it is
`TiltSupersolution.exists_mgf_ne_top_gt_one_assign`, which builds, from subcriticality alone, a
finite tilt supersolution at a multiplier strictly above one, and hence a finite exponential
moment of the total progeny there. Nothing in this file re-proves it.

## Main results

* `DerivationLaw.exists_productionLaw_pos_lower_bound` — the positive floor under the
  production probabilities.
* `DerivationLaw.weight_ne_zero_of_lower_bound`,
  `DerivationLaw.forall_weight_ne_zero_of_pos` — no derivation is null.
* `DerivationLaw.criticalOrder_lt_one_of_pos` — the floor of the ladder is strictly below
  one, with no premises past the assignment.
* `DerivationLaw.exists_window_of_pos` — the left half of the window around exponent one:
  the graded mass is finite at `1 − η` for some `η > 0`.
* `DerivationLaw.tendsto_log_renyiOrder_one_of_pos`,
  `DerivationLaw.hasDerivAt_log_renyiOrder_one_of_pos` — the limit and the slope at order one,
  on the same hypotheses.

## Modeling decisions

* **The law is given by an assignment** `Q`: strictly positive on every production,
  normalized at every rule, with mean-matrix spectral radius below one; the offspring
  law is `ResidualLedger.lawOf G Q`. Nothing here builds or changes an assignment, and
  nothing here checks that a given pricing output meets these hypotheses.
* **The floor** under the production probabilities is taken in `ℝ≥0∞`, so a grammar with no
  productions needs no special case.

## Scope

Every production probability must be strictly positive; with a zero-probability production
there is no positive floor and nothing here applies. Subcriticality is the strict condition
`ρ < 1`; the critical case is not covered. The window around order one is shown to exist, with
no explicit width; the limit and slope are at order one only.

## Implementation notes

Strict positivity of the assignment is used through the floor `pmin`: every derivation's
probability is at least `pmin` to the power of its number of expansions
(`TiltSupersolution.pow_nodeCount_le_weight`), so no derivation is null, which the limit and
slope at order one require.

The floor under the production probabilities is built as a `Finset.inf` over the sigma type
of all productions, valued in the extended nonnegative reals, so that no nonemptiness
hypothesis is needed: a grammar with no productions gets `⊤`, and the bound below every
production probability is then vacuous.

## Tags

branching process, total progeny, exponential moment, tilt supersolution, effective number,
critical exponent
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped BigOperators ENNReal Topology

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationLaw

open GradedMass LadderVarentropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### A positive floor under the production probabilities -/

omit [DecidableEq V] in
/-- **A strictly positive assignment has a strictly positive floor under its production
probabilities.** The floor is the infimum of the finitely many production probabilities, taken in
the extended nonnegative reals so that a grammar with no productions at all receives `⊤` and the
bound is vacuously true there. Here the rows of the assignment sum to one. -/
theorem exists_productionLaw_pos_lower_bound (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) :
    ∃ pmin : ℝ≥0∞, 0 < pmin ∧
      ∀ (T : V) (q : G.Production T), pmin ≤ (ResidualLedger.lawOf G Q).productionLaw T q := by
  classical
  refine ⟨Finset.univ.inf (fun e : Σ T : V, G.Production T => ENNReal.ofReal (Q e.1 e.2)), ?_, ?_⟩
  · rw [Finset.lt_inf_iff (by simp)]
    intro e _
    exact ENNReal.ofReal_pos.2 (hQpos e.1 e.2)
  · intro T q
    refine le_trans (Finset.inf_le (Finset.mem_univ (⟨T, q⟩ : Σ T : V, G.Production T))) ?_
    exact ResidualLedger.ofReal_le_productionLaw G (fun R p => (hQpos R p).le)
      (fun R => Or.inl (hQnorm R)) q

omit [DecidableEq V] in
/-- **No derivation is null under a law with a positive floor**: a derivation with `n`
expanding nodes weighs at least the floor to the `n`. -/
theorem weight_ne_zero_of_lower_bound (L : ProperLaw G) {pmin : ℝ≥0∞} (hpmin : 0 < pmin)
    (hedge : ∀ (T : V) (q : G.Production T), pmin ≤ L.productionLaw T q) {R : V}
    (w : G.Derivation R) : DerivationLaw.derivMass L w ≠ 0 :=
  (lt_of_lt_of_le (pos_iff_ne_zero.2 (pow_ne_zero _ hpmin.ne'))
    (TiltSupersolution.pow_nodeCount_le_weight L hedge w)).ne'

omit [DecidableEq V] in
/-- **No derivation is null under a strictly positive assignment.** Here the rows of the assignment
sum to one. -/
theorem forall_weight_ne_zero_of_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) {R : V}
    (w : G.Derivation R) : DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0 := by
  obtain ⟨pmin, hpmin, hedge⟩ := exists_productionLaw_pos_lower_bound G Q hQpos hQnorm
  exact weight_ne_zero_of_lower_bound _ hpmin hedge w

/-! ### The floor of the ladder, with no premises past the assignment -/

/-- **The floor of the ladder is strictly below one for every strictly positive assignment of a
subcritical grammar.** The two premises that the general statement carries — a positive lower bound
on the production probabilities, and a finite exponential moment of the total progeny at some
multiplier past one — both hold here: the first by the finiteness of the grammar, the second by the
tilt supersolution the grammar's own subcriticality builds. Here the rows of the assignment sum to
one. -/
theorem criticalOrder_lt_one_of_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    criticalOrder (ResidualLedger.lawOf G Q) R < (1 : EReal) := by
  obtain ⟨pmin, hpmin, hedge⟩ := exists_productionLaw_pos_lower_bound G Q hQpos hQnorm
  obtain ⟨z, hz1, hzfin⟩ := TiltSupersolution.exists_mgf_ne_top_gt_one_assign Q
    (fun R p => (hQpos R p).le) hQnorm hrho
  have hsub := ScoreRay.isSubcritical_lawOf (fun R p => (hQpos R p).le) hQnorm hrho
  exact criticalOrder_lt_one _ hpmin hedge (ENNReal.one_lt_ofReal.2 hz1) (hzfin R)

/-- **The left half of the window around exponent one, with no premises past the assignment:** the
graded mass is finite at `1 − η` for some `η > 0`. Here `Q` is strictly positive, every row of `Q`
sums to one and `Q` is subcritical. -/
theorem exists_window_of_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    ∃ η : ℝ, 0 < η ∧ GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤ :=
  LadderVarentropy.exists_window_of_criticalOrder_lt_one _
    (criticalOrder_lt_one_of_pos G Q hQpos hQnorm hrho R)

/-! ### The ladder near order one, with no premises past the assignment -/

/-- **The order-one rung is the limit of the ladder**, for every strictly positive assignment of a
subcritical grammar. Here the rows of the assignment sum to one. -/
theorem tendsto_log_renyiOrder_one_of_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    Tendsto (fun k : ℝ => Real.log (renyiOrder G Q k R).toReal) (𝓝[≠] 1)
      (𝓝 (Real.log (diversity G Q R))) := by
  obtain ⟨η, hη, hlo⟩ := exists_window_of_pos G Q hQpos hQnorm hrho R
  exact LadderVarentropy.tendsto_log_renyiOrder_one G Q (fun R p => (hQpos R p).le) hQnorm hrho
    (fun w => forall_weight_ne_zero_of_pos G Q hQpos hQnorm w) hη hlo

/-- **The slope of the ladder at order one is minus half the varentropy**, for every strictly
positive assignment of a subcritical grammar. Here the rows of the assignment sum to one. -/
theorem hasDerivAt_log_renyiOrder_one_of_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R
    → ℝ)
    (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    HasDerivAt (fun k : ℝ => Real.log (renyiOrder G Q k R).toReal)
      (-(LadderVarentropy.varentropy (ResidualLedger.lawOf G Q)
          (ScoreRay.isSubcritical_lawOf (fun R p => (hQpos R p).le) hQnorm hrho) R)
        / 2) 1 := by
  obtain ⟨η, hη, hlo⟩ := exists_window_of_pos G Q hQpos hQnorm hrho R
  exact LadderVarentropy.hasDerivAt_log_renyiOrder_one G Q (fun R p => (hQpos R p).le) hQnorm hrho
    (fun w => forall_weight_ne_zero_of_pos G Q hQpos hQnorm w) hη hlo

end DerivationLaw

end PricedGrammars
