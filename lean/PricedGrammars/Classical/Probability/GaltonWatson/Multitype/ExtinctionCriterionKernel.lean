/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
import PricedGrammars.Classical.NonnegKernel.FiniteIndex

/-!
# The finite-type extinction criterion in one condition

For a multitype branching process with finitely many types and any offspring laws `μ`, read the
mean matrix `lmeanMatrix μ` (entries in `[0, ∞]`) as a nonnegative kernel. With no final set,
extinction is certain from every type exactly when every convergence norm of that kernel is at
most one: the two conditions of `MultitypeGaltonWatson.extinctionVector_eq_one_iff` (no infinite
mean on a cycle, spectral radius of the finite means at most one) become one condition on the
kernel.

## Main definitions

* `MultitypeGaltonWatson.meanKernel μ` — the mean matrix as a nonnegative kernel.

## Main results

* `MultitypeGaltonWatson.exists_hasMeanMatrixWhereFinite` — a real matrix agreeing with the finite
  means and positive at the infinite ones always exists.
* `MultitypeGaltonWatson.extinctionVector_eq_one_iff_convergenceNorm` — finite types, probability
  offspring laws, no final set:
  `extinctionVector μ = 1 ↔ ∀ i, convergenceNorm (meanKernel μ) i ≤ 1`.

## Modeling decisions

* The kernel is the mean matrix itself (same entries, read in `NonnegKernel`), so an infinite mean
  is an infinite entry; no placeholder enters the statement.

## Scope

* The hypothesis "no final set" is that of `MultitypeGaltonWatson.extinctionVector_eq_one_iff` and
  cannot be dropped (a type with exactly one child almost surely never dies out,
  `MultitypeGaltonWatson.extinctionVector_dirac_one_eq_zero`).

## Tags

branching process, extinction, mean matrix, convergence norm

-/

@[expose] public section

noncomputable section

open scoped ENNReal

open MeasureTheory

namespace MultitypeGaltonWatson

variable {V : Type*}

/-- The **mean kernel**: the mean matrix `lmeanMatrix μ` read as a nonnegative kernel, entries in
`[0, ∞]`. -/
def meanKernel (μ : V → Measure (V → ℕ)) : NonnegKernel V := fun R S => lmeanMatrix μ R S

theorem meanKernel_apply (μ : V → Measure (V → ℕ)) (R S : V) :
    meanKernel μ R S = lmeanMatrix μ R S := rfl

/-- A real matrix with `HasMeanMatrixWhereFinite` always exists: the finite means, and `1` at the
infinite ones. -/
theorem exists_hasMeanMatrixWhereFinite (μ : V → Measure (V → ℕ)) :
    ∃ M : Matrix V V ℝ, HasMeanMatrixWhereFinite μ M := by
  classical
  refine ⟨Matrix.of fun R S => if lmeanMatrix μ R S = ⊤ then 1 else (lmeanMatrix μ R S).toReal,
    ⟨fun R S => ?_, fun R S h => ?_, fun R S h => ?_⟩⟩
  · simp only [Matrix.of_apply]
    split_ifs
    · exact zero_le_one
    · exact ENNReal.toReal_nonneg
  · simp only [Matrix.of_apply, if_neg h, ENNReal.ofReal_toReal h]
  · simp only [Matrix.of_apply, if_pos h]
    exact zero_lt_one

/-- **The criterion in one condition**: with finitely many types, probability offspring laws and
no final set, extinction is certain from every type iff every convergence norm of the mean kernel
is at most one. -/
theorem extinctionVector_eq_one_iff_convergenceNorm [Fintype V]
    {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
    (hfinal : ∀ C, ¬ IsFinalSet μ C) :
    extinctionVector μ = 1 ↔ ∀ i, NonnegKernel.convergenceNorm (meanKernel μ) i ≤ 1 := by
  classical
  obtain ⟨M, hM⟩ := exists_hasMeanMatrixWhereFinite μ
  rw [extinctionVector_eq_one_iff hM hfinal,
    NonnegKernel.forall_convergenceNorm_le_one_iff (K := meanKernel μ) hM.nonneg hM.lmeanMatrix_eq
      hM.pos_of_eq_top, Matrix.realRadius_le_one_iff]
  rfl

end MultitypeGaltonWatson
