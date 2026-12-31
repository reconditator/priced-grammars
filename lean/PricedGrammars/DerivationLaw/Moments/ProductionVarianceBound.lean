/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.ProductionAverages

/-!
# The variance of a bounded per-rule statistic

The classical Bhatia–Davis bound, on the assignment-average layer: a statistic
confined to `[m, M]` on the productions of a rule has variance at most
`(M − μ)(μ − m)`, with `μ` its assignment average. The only standing assumption is
that the assignment row of the rule is nonnegative and sums to one; no independence,
distributional assumption or property of the skeleton is used.

## Main results

* `le_pricedAvg` — a lower bound on a statistic is a lower bound on its average (nonnegative
  normalized row).
* `pricedCov_self_eq_sub_mul_sub_sub_pricedAvg` — the shortfall identity the
  bound is read off: the variance is the ceiling `(M − μ)(μ − m)` less the
  assignment average of the product `(M − f)·(f − m)`. It assumes only that the row
  sums to one: no bounds on the statistic and no sign condition on the row.
* `pricedCov_self_le_of_bounded` — the bound itself, for a nonnegative normalized row and
  `m ≤ f ≤ M` on every production.
* `pricedCov_self_eq_iff_of_bounded` — the equality case, both directions: under the same
  hypotheses the ceiling is attained exactly when the statistic takes only the values `m`
  and `M` at every production of positive probability.
* `pricedCov_self_eq_iff_ne_zero_of_bounded` — the same equality case with the
  support read as the nonvanishing of the row rather than its strict positivity.

## Modeling decisions

* The row `P R` is an arbitrary real function on the productions of one rule; nonnegativity
  (`hP`) and normalization (`hnorm`) are explicit hypotheses, so the statements apply to any
  probability vector on the productions of a rule, however it was obtained.
* Variance and average are the finite sums `pricedCov` and `pricedAvg` over the productions of
  the rule, not `ProbabilityTheory.variance` on a measure space.
* Endpoint-valuedness in the equality case is carried as the disjunction
  `f p = m ∨ f p = M` under a hypothesis `0 < P R p` (or `Q R p ≠ 0`), not as membership in a
  two-element set; off the support the statistic is unconstrained and the bound does not see it.
  No relation between `m` and `M` is assumed beyond what the confinement hypotheses imply.

## Scope

* The equality case is stated for the assignment variance of a statistic, not for the
  variance source `d_V` of a rule; the source is the assignment variance of the conditional
  means (`varSource_eq_pricedCov`), but its equality case is not stated here.
* The measure-theoretic equality case (an almost-everywhere endpoint-valuedness statement for
  `ProbabilityTheory.variance`) is not proved here; the equality case is taken on the finite
  family of productions of a rule.
* No multiplicative-window form of the bound and no `χ²` reading (a likelihood ratio against a
  strictly positive probability vector, `Σ_i (q i − P i)²/P i ≤ (M − 1)(1 − m)`) is stated here.
* The bound is stated on the productions of a rule only, not for a random variable on an abstract
  probability space.
* The variance bounds are one-sided upper bounds, apart from the equality cases.

## References

* R. Bhatia and C. Davis, *A better bound on the variance*, Amer. Math. Monthly 107 (2000),
  353–357

## Tags

Bhatia–Davis inequality, variance bound, bounded statistic, skeleton,
assignment average
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
  (P : ∀ R, G.Production R → ℝ) (R : V)

section Bounded

variable (f : G.Production R → ℝ) (hP : ∀ p, 0 ≤ P R p)
  (hnorm : ∑ p : G.Production R, P R p = 1) {m M : ℝ}

include hP hnorm

/-- A lower bound on a statistic is a lower bound on its assignment average. Here the row at the
rule is nonnegative and sums to one. -/
lemma le_pricedAvg (hm : ∀ p, m ≤ f p) : m ≤ G.pricedAvg P R f := by
  rw [pricedAvg, ← G.pricedAvg_const P R hnorm m, pricedAvg]
  exact Finset.sum_le_sum fun p _ => by
    exact mul_le_mul_of_nonneg_left (hm p) (hP p)

end Bounded

section Shortfall

variable (f : G.Production R → ℝ) (hnorm : ∑ p : G.Production R, P R p = 1)

include hnorm

/-- **The variance shortfall.** Under a normalized assignment the variance of
a statistic is the Bhatia–Davis ceiling at the endpoints `m`, `M` less the
assignment average of `(M − f)·(f − m)`. No confinement is assumed: the
identity holds for every statistic and every pair of endpoints. -/
lemma pricedCov_self_eq_sub_mul_sub_sub_pricedAvg (m M : ℝ) :
    G.pricedCov P R f f
      = (M - G.pricedAvg P R f) * (G.pricedAvg P R f - m)
        - G.pricedAvg P R (fun p => (M - f p) * (f p - m)) := by
  have hexp : G.pricedAvg P R (fun p => (M - f p) * (f p - m))
      = (M + m) * G.pricedAvg P R f
        - G.pricedAvg P R (fun p => f p * f p)
        - m * M * ∑ p : G.Production R, P R p := by
    simp only [pricedAvg, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hnorm] at hexp
  rw [pricedCov, hexp]
  ring

end Shortfall

section Bounded

variable (f : G.Production R → ℝ) (hP : ∀ p, 0 ≤ P R p)
  (hnorm : ∑ p : G.Production R, P R p = 1) {m M : ℝ}

include hP hnorm

/-- **The Bhatia–Davis bound.** A statistic confined to `[m, M]` on the productions of a rule has
assignment variance at most `(M − μ)(μ − m)`, where `μ` is its assignment average. Here the row at
the rule is nonnegative and sums to one. -/
theorem pricedCov_self_le_of_bounded (hm : ∀ p, m ≤ f p) (hM : ∀ p, f p ≤ M) :
    G.pricedCov P R f f
      ≤ (M - G.pricedAvg P R f) * (G.pricedAvg P R f - m) := by
  have hshort : 0 ≤ G.pricedAvg P R (fun p => (M - f p) * (f p - m)) := by
    rw [pricedAvg]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hP p)
      (mul_nonneg (sub_nonneg.mpr (hM p)) (sub_nonneg.mpr (hm p)))
  rw [G.pricedCov_self_eq_sub_mul_sub_sub_pricedAvg P R f hnorm m M]
  linarith

/-- **The equality case of the Bhatia–Davis bound.** A statistic confined to `[m, M]` on the
productions of a rule has assignment variance equal to `(M − μ)(μ − m)`, with `μ` its assignment
average, exactly when it takes only the values `m` and `M` at the productions of positive
probability. Here the row at the rule is nonnegative and sums to one. -/
theorem pricedCov_self_eq_iff_of_bounded (hm : ∀ p, m ≤ f p) (hM : ∀ p, f p ≤ M) :
    G.pricedCov P R f f
        = (M - G.pricedAvg P R f) * (G.pricedAvg P R f - m)
      ↔ ∀ p, 0 < P R p → f p = m ∨ f p = M := by
  have hterm : ∀ p ∈ (Finset.univ : Finset (G.Production R)),
      0 ≤ P R p * ((M - f p) * (f p - m)) := fun p _ =>
    mul_nonneg (hP p)
      (mul_nonneg (sub_nonneg.mpr (hM p)) (sub_nonneg.mpr (hm p)))
  rw [G.pricedCov_self_eq_sub_mul_sub_sub_pricedAvg P R f hnorm m M, sub_eq_self,
    pricedAvg, Finset.sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h p hp
    rcases mul_eq_zero.mp (h p (Finset.mem_univ p)) with h0 | h0
    · exact absurd h0 (ne_of_gt hp)
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inr (sub_eq_zero.mp h1).symm
      · exact Or.inl (sub_eq_zero.mp h1)
  · intro h p _
    rcases (hP p).lt_or_eq with h0 | h0
    · rcases h p h0 with h1 | h1
      · rw [h1, sub_self, mul_zero, mul_zero]
      · rw [h1, sub_self, zero_mul, mul_zero]
    · rw [← h0, zero_mul]

end Bounded

section Support

/-- **The equality case of the row variance ceiling, on the support.** A statistic confined to
`[m, M]` on the productions of a rule has row variance equal to `(M − μ)(μ − m)`, with `μ` its row
average, exactly when it takes only the values `m` and `M` at the productions the row does not
annihilate. Here the row at the rule is nonnegative and sums to one. -/
theorem pricedCov_self_eq_iff_ne_zero_of_bounded (Q : ∀ R : V, G.Production R → ℝ) (R : V)
    (f : G.Production R → ℝ) (hQ : ∀ p : G.Production R, 0 ≤ Q R p)
    (hnorm : ∑ p : G.Production R, Q R p = 1) {m M : ℝ}
    (hm : ∀ p, m ≤ f p) (hM : ∀ p, f p ≤ M) :
    G.pricedCov Q R f f = (M - G.pricedAvg Q R f) * (G.pricedAvg Q R f - m)
      ↔ ∀ p, Q R p ≠ 0 → f p = m ∨ f p = M := by
  rw [G.pricedCov_self_eq_iff_of_bounded Q R f hQ hnorm hm hM]
  exact ⟨fun h p hp => h p ((hQ p).lt_of_ne (Ne.symm hp)),
    fun h p hp => h p hp.ne'⟩

end Support

end Skeleton

end PricedGrammars
