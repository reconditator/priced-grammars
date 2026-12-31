/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.InformationTheory.DataProcessing

/-!
# The row divergence of two proper rows

For two proper rows `A`, `B` of a grammar, the row divergence `VisitKL.rowKL G A B R` is the sum of
the Gibbs terms `a·log(a/b) − a + b`; it is nonnegative when `B` is strictly positive, and it
vanishes only when the two rows agree.

## Main results

* `DivergenceRigidity.rowKL_eq_sum_klReal` — for proper rows, the row divergence is the sum of the
  Gibbs terms.
* `DivergenceRigidity.rowKL_nonneg` — Gibbs' inequality for one row: a proper row against a proper,
  strictly positive row.
* `DivergenceRigidity.eq_of_rowKL_eq_zero` — a zero row divergence makes the rows equal, for a
  proper row and a proper, strictly positive row.

## Modeling decisions

* The rows are real-valued production functions `G.ProdFun`; properness supplies nonnegativity and
  the unit row sums that turn `Σ a log(a/b)` into the sum of Gibbs terms.

## Scope

* Strict positivity of the second row is assumed for the inequality and the rigidity; a second
  row with zeros is not covered. Nothing about the visit-weighted sum of row divergences is stated
  here (`PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL`).

## Tags

relative entropy, Gibbs inequality, row divergence
-/

@[expose] public section

namespace PricedGrammars.DivergenceRigidity

open Matrix PricedGrammars.Skeleton in
open scoped ENNReal in
/-- The row divergence of two proper rows is the sum of the Gibbs terms `a·log(a/b) − a + b`. -/
theorem rowKL_eq_sum_klReal {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {A B : G.ProdFun} (hA : G.IsProperLaw A) (hB : G.IsProperLaw B) (R : V) :
    PricedGrammars.VisitKL.rowKL G A B R = ∑ p, (A R p * Real.log (A R p / B R p) - A R p +
    B R p) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold VisitKL.rowKL
  rw [hA.2 R, hB.2 R]
  ring

open Matrix PricedGrammars.Skeleton in
open scoped ENNReal in
/-- **A zero row divergence makes the rows equal.** For a proper row and a proper, strictly
positive row. -/
theorem eq_of_rowKL_eq_zero {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {A B : G.ProdFun} (hA : G.IsProperLaw A) (hB : G.IsProperLaw B) (hBpos : G.IsPositiveLaw B)
    {R : V} (h : PricedGrammars.VisitKL.rowKL G A B R = (0 : ℝ)) (p : G.Production R) : A R
    p = B R p :=
    by
  rw [rowKL_eq_sum_klReal hA hB R] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    InformationTheory.klReal_nonneg (hA.1 R q) (hBpos R q)).1 h p (Finset.mem_univ p)
  have hkl : InformationTheory.klTerm (A R p) (B R p) = 0 := by
    rw [InformationTheory.klTerm_eq_ofReal (hA.1 R p) (hBpos R p), hterm, ENNReal.ofReal_zero]
  exact (InformationTheory.klTerm_eq_zero_iff (hA.1 R p) (hBpos R p).le).1 hkl

open Matrix PricedGrammars.Skeleton in
open scoped ENNReal in
/-- **Gibbs' inequality for one row.** The divergence of a proper row from a proper, strictly
positive row is nonnegative. -/
theorem rowKL_nonneg {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {A B : G.ProdFun} (hA : G.IsProperLaw A) (hB : G.IsProperLaw B) (hBpos : G.IsPositiveLaw B)
    (R : V) : (0 : ℝ) ≤ PricedGrammars.VisitKL.rowKL G A B R := by
  rw [rowKL_eq_sum_klReal hA hB R]
  exact Finset.sum_nonneg fun p _ => InformationTheory.klReal_nonneg (hA.1 R p) (hBpos R p)

end PricedGrammars.DivergenceRigidity
