/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ComponentLocalExtinction

/-!
# A growth vector on a reducible finite set, and no local survival at its rule `o`

A vector `cv > 0` on a finite set `F′` of rules with `M_Q|_{F′} cv ≥ c·cv`, `c > 1`, does not by
itself certify local survival at a rule of `F′` when the restricted mean matrix is reducible. The
grammar `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`, at the law `1/2` on
each production: on `F′ = {o, S}` the vector `cv = (1/10, 1)` and the factor `6/5` satisfy
`M_Q|_{F′} cv ≥ (6/5)·cv` (the supercritical rule `S` carries it), the restricted mean matrix is
not irreducible, no production references `o`, the local rate at `o` is zero, and the local
extinction probability at `{o}` is one from `o` and from `S`: there is no local survival at `o`.

## Main definitions

* `rootFeed` — the skeleton on `Bool` (`false = o`, `true = S`): at each rule the productions
  `true` (`⟨S⟩` at `o`, `⟨S⟩⟨S⟩⟨S⟩` at `S`) and `false` (`ε`).
* `halfLaw` — the law `1/2` on each production of each rule.
* `growthVector` — the vector `cv = (1/10, 1)`.
(All names are in the witness namespace
`PricedGrammars.CountableSkeleton.ReducibleCertificateWitness`.)

## Main results

* `productive_rootFeed`, `isPositiveLaw_halfLaw` — the skeleton is productive and the law
  strictly positive.
* `mult_apply_false` — no production references `o`.
* `meanMatrix_halfLaw` — the mean matrix: `M(o, S) = 1/2`, `M(S, S) = 3/2`, the column of `o`
  zero.
* `smul_growthVector_le` — `(6/5)·cv ≤ M_Q|_{F′} cv` on `F′ = {o, S}`, with `cv > 0` finite.
* `not_isIrreducible_truncation` — `M_Q|_{F′}` is not irreducible.
* `localRate_eq_zero`, `convergenceNorm_truncation_eq_zero` — the local rate at `o` is zero, for
  the mean matrix and for its restriction to `F′`.
* `localExtinctionProb_eq_one`, `not_hasLocalSurvival` — the local extinction probability at
  `{o}` is one from both rules: no local survival at `o`.

## Modeling decisions

* The restriction `M_Q|_{F′}` is `NonnegKernel.truncation` at the finite set `F′`, here all of
  `Bool`; the local rate is `CountableSkeleton.localRate`, the convergence norm of the mean matrix.
* The law is assembled by `PMF.ofFintype`; the values `1/10`, `6/5` are read in `[0, ∞]`.

## Scope

This module is a witness: one hand-built grammar with two rules and one law; nothing here is a
result about every admissible grammar.

## Tags

witness, countable skeleton, local survival, certificate, irreducibility, local rate
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReducibleCertificateWitness

/-- **The skeleton `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`** on the rules `Bool` (`false = o`,
`true = S`); at each rule the production `true` is the one with references, `false` is `ε`. -/
abbrev rootFeed : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult r p := cond p (Finsupp.single true (cond r 3 1)) 0

/-- **The law `1/2` on each production** of each rule. -/
def halfLaw : rootFeed.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

theorem halfLaw_rows (r : Bool) (p : rootFeed.Production r) : halfLaw.rows r p = 2⁻¹ := rfl

/-- The law `1/2` on each production of `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε` is strictly positive. -/
theorem isPositiveLaw_halfLaw : IsPositiveLaw halfLaw := fun _ _ => by
  change 0 < (2⁻¹ : ℝ≥0∞)
  simp

/-- The skeleton `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε` is productive: every rule has the terminal
production `ε`. -/
theorem productive_rootFeed : rootFeed.Productive := fun _ =>
  .step (false : Bool) fun _ h => absurd rfl h

/-- **No production references `o`.** Here the skeleton is `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem mult_apply_false (r : Bool) (p : rootFeed.Production r) : rootFeed.mult r p false = 0 := by
  cases p <;> simp

/-- **The mean matrix**: `M(o, S) = 1/2`, `M(S, S) = 3/2` and the column of `o` is zero. Here the
law is `1/2` on each production of `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem meanMatrix_halfLaw (r s : Bool) :
    rootFeed.meanMatrix halfLaw.rows r s = cond s (cond r (3 / 2) 2⁻¹) 0 := by
  rw [meanMatrix_apply, tsum_fintype, Fintype.sum_bool]
  simp only [halfLaw_rows]
  cases r <;> cases s <;> simp [ENNReal.div_eq_inv_mul, mul_comm]

/-- **The growth vector** `cv = (1/10, 1)` on `F′ = {o, S}`. -/
def growthVector : Bool → ℝ≥0∞ := fun r => cond r 1 10⁻¹

/-- **The growth inequality holds on `F′ = {o, S}`**: `cv` is positive and finite, and
`(6/5)·cv ≤ M_Q|_{F′} cv`. Here the law is `1/2` on each production of `o → ⟨S⟩ | ε`,
`S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem smul_growthVector_le :
    (∀ r, 0 < growthVector r ∧ growthVector r ≠ ⊤) ∧
      (6 / 5 : ℝ≥0∞) • growthVector ≤
        (rootFeed.meanMatrix halfLaw.rows).truncation Finset.univ • growthVector := by
  refine ⟨fun r => by cases r <;> simp [growthVector], fun r => ?_⟩
  rw [NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_bool,
    NonnegKernel.truncation_apply_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _),
    NonnegKernel.truncation_apply_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _),
    meanMatrix_halfLaw, meanMatrix_halfLaw]
  cases r
  · simp only [growthVector, Pi.smul_apply, smul_eq_mul, cond_true, cond_false,
      mul_one]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num
  · simp only [growthVector, Pi.smul_apply, smul_eq_mul, cond_true, cond_false,
      mul_one]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num

/-- **`M_Q|_{F′}` is not irreducible**: nothing leads back to `o`. Here the law is `1/2` on each
production of `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem not_isIrreducible_truncation :
    ¬((rootFeed.meanMatrix halfLaw.rows).truncation Finset.univ).IsIrreducible := by
  intro h
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 (h true false)
  apply hb
  rw [NonnegKernel.truncation_apply_of_mem _ (Finset.mem_univ _) (Finset.mem_univ _),
    meanMatrix_halfLaw]
  rfl

theorem meanMatrix_pow_succ_apply_false (n : ℕ) (r : Bool) :
    (rootFeed.meanMatrix halfLaw.rows ^ (n + 1)) r false = 0 := by
  rw [pow_succ, NonnegKernel.mul_apply]
  exact ENNReal.tsum_eq_zero.2 fun j => by rw [meanMatrix_halfLaw]; simp

/-- **The local rate at `o` is zero.** Here the law is `1/2` on each production of `o → ⟨S⟩ | ε`,
`S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem localRate_eq_zero : rootFeed.localRate halfLaw.rows false = 0 := by
  rw [localRate, NonnegKernel.convergenceNorm]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [meanMatrix_pow_succ_apply_false, ENNReal.zero_rpow_of_pos (by positivity)]

/-- **The restriction to `F′` has convergence norm zero at `o`.** Here the law is `1/2` on each
production of `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem convergenceNorm_truncation_eq_zero :
    ((rootFeed.meanMatrix halfLaw.rows).truncation Finset.univ).convergenceNorm false = 0 :=
  le_antisymm ((NonnegKernel.convergenceNorm_mono (NonnegKernel.truncation_le _ _) _).trans
    (localRate_eq_zero ▸ le_rfl)) zero_le

/-- **The local extinction probability at `{o}` is one from every rule.** Here the law is `1/2` on
each production of `o → ⟨S⟩ | ε`, `S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem localExtinctionProb_eq_one (R : Bool) :
    rootFeed.localExtinctionProb halfLaw.rows {false} R = 1 := by
  cases R
  · exact (localExtinctionProb_singleton_self_eq_one_iff productive_rootFeed isPositiveLaw_halfLaw
      false).2 (localRate_eq_zero ▸ zero_le)
  · refine localExtinctionProb_singleton_eq_one_of_not_reach halfLaw fun h => ?_
    obtain ⟨b, -, ⟨p, hp⟩⟩ := Relation.ReflTransGen.cases_tail_iff _ _ _ |>.1 h |>.resolve_left
      (by simp)
    exact hp (mult_apply_false b p)

/-- **No local survival at `o`.** Here the law is `1/2` on each production of `o → ⟨S⟩ | ε`,
`S → ⟨S⟩⟨S⟩⟨S⟩ | ε`. -/
theorem not_hasLocalSurvival : ¬rootFeed.HasLocalSurvival halfLaw.rows false := by
  rintro ⟨R, hR⟩
  rw [localExtinctionProb_eq_one] at hR
  exact lt_irrefl _ hR

end ReducibleCertificateWitness

end CountableSkeleton

end PricedGrammars

end
