/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import PricedGrammars.Countable.CountVectorLaw

/-!
# A witness: one mean matrix, two fates, and a second factorial moment that tells them apart

On the climb with returns of `PricedGrammars.CountableSkeleton.TwoFatesClimbWitness` (rules `R_n =
n`, the five productions `⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ⟨R_0⟩ | a`, at most two
references per production), the law A finishes and the law B does not, while their mean matrices
agree. Since with at most `2` references per production the mixed factorial moments of order at most
`2` of the rows fix finishing (`CountableSkeleton.isFinishing_iff_of_mixedFactorialMoment_eq`), the
two laws differ in a moment of order at most `2`; the moments of order `0` (the row masses) and of
order `1` (the mean matrix) agree, so they differ in a moment of order exactly `2`.

## Main results

* `CountableSkeleton.TwoFatesClimbWitness.refsBoundedBy_climbSkeleton` — at most two references per
  production.
* `CountableSkeleton.TwoFatesClimbWitness.exists_secondFactorialMoment_ne` — at some rule, a mixed
  factorial moment of order of total `2` of the two laws' rows differs.

## Modeling decisions

* The moments are written on the rows, `Σ_p Q(p|R) Π_S (c_p(S))_{(α S)}`, as in
  `CountableSkeleton.isFinishing_iff_of_mixedFactorialMoment_eq`; the two laws are
  `CountableSkeleton.TwoFatesClimbWitness.finishingLaw` and
  `CountableSkeleton.TwoFatesClimbWitness.survivingLaw`.

## Scope

* The rule and the multi-index at which the moments differ are not computed; the statement is an
  existence, read from the two fates.

## Tags

witness, countable skeleton, factorial moment, finishing, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesClimbWitness

/-- Every production of the climb with returns has at most two references. -/
theorem refsBoundedBy_climbSkeleton : climbSkeleton.RefsBoundedBy 2 := by
  intro n p
  fin_cases p <;> simp [refCount]

/-- The rows of the finishing law A and the surviving law B on the climb with returns agree in every
mixed factorial moment of order of total at most one. -/
theorem mixedFactorialMoment_eq_of_degree_le_one (n : ℕ) {α : ℕ →₀ ℕ} (hα : α.degree ≤ 1) :
    ∑' p, finishingLaw.rows n p *
        ((α.prod fun S k => (climbSkeleton.mult n p S).descFactorial k : ℕ) : ℝ≥0∞) =
      ∑' p, survivingLaw.rows n p *
        ((α.prod fun S k => (climbSkeleton.mult n p S).descFactorial k : ℕ) : ℝ≥0∞) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hα with h0 | h1
  · rw [(Finsupp.degree_eq_zero_iff α).1 h0]
    simp only [Finsupp.prod_zero_index, Nat.cast_one, mul_one]
    exact (finishingLaw.tsum_rows n).trans (survivingLaw.tsum_rows n).symm
  · obtain ⟨S, rfl⟩ : α ∈ Set.range fun a : ℕ => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]; exact h1
    have hS := congrFun (congrFun meanMatrix_finishingLaw_eq n) S
    rw [meanMatrix_apply, meanMatrix_apply] at hS
    have e : ∀ p, ((Finsupp.single S 1).prod fun S' k =>
        (climbSkeleton.mult n p S').descFactorial k) = climbSkeleton.mult n p S := fun p => by
      rw [Finsupp.prod_single_index (by simp), Nat.descFactorial_one]
    simp_rw [e]
    exact hS

/-- **The two fates are told apart by a second factorial moment**: at some rule, the rows of the
finishing law A and the surviving law B on the climb with returns differ in a mixed factorial moment
of order of total `2`. -/
theorem exists_secondFactorialMoment_ne :
    ∃ n : ℕ, ∃ α : ℕ →₀ ℕ, α.degree = 2 ∧
      ∑' p, finishingLaw.rows n p *
          ((α.prod fun S k => (climbSkeleton.mult n p S).descFactorial k : ℕ) : ℝ≥0∞) ≠
        ∑' p, survivingLaw.rows n p *
          ((α.prod fun S k => (climbSkeleton.mult n p S).descFactorial k : ℕ) : ℝ≥0∞) := by
  by_contra hne
  push Not at hne
  have h := isFinishing_iff_of_mixedFactorialMoment_eq refsBoundedBy_climbSkeleton
    refsBoundedBy_climbSkeleton (Q := finishingLaw.rows) (Q' := survivingLaw.rows)
    (fun R => by rw [ProperLaw.tsum_rows]; exact ENNReal.one_ne_top) fun n α hα => by
      rcases Nat.lt_or_ge α.degree 2 with hlt | hge
      · exact mixedFactorialMoment_eq_of_degree_le_one n (by omega)
      · exact hne n α (by omega)
  exact not_isFinishing_survivingLaw (h.1 isFinishing_finishingLaw)

end TwoFatesClimbWitness

end CountableSkeleton

end PricedGrammars
