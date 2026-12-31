/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.Diversity.DiversityIterationBrackets

/-!
# Spectral radius zero: nilpotency, and a lost production below a reachable cycle

A real square matrix whose spectral radius is `0` is nilpotent: every eigenvalue of its
complexification is `0`, so its characteristic polynomial is a power of `X`, and the
Cayley–Hamilton theorem kills a power of the matrix. For the mean matrix of a law on a grammar
this says that no closed path of references survives through the productions of positive value;
in particular, when a cyclic component is reachable from a start `s`, some production of a rule
reachable from `s` has value `0`.

## Main results

* `Skeleton.exists_eq_zero_of_realRadius_meanMatrix_eq_zero` — for nonnegative rows `Q`
  whose mean matrix has real spectral radius `0`, if a cyclic component is reachable from `s`
  (`¬ Condensation.IsAcyclicBelow G s`), some production of a rule in
  `Condensation.downClosure G s` has value `0`.

The nilpotency of a matrix of spectral radius `0` is
`Matrix.isNilpotent_of_spectralRadius_eq_zero` (complex, in
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius`) and
`Matrix.isNilpotent_of_realRadius_eq_zero` (real, no sign hypothesis, in
`PricedGrammars.Classical.NonnegMatrix.RealRadius`); this module uses them and does not
restate them.

## Modeling decisions

* The spectral radius of a real matrix is `Matrix.realRadius`, the `toReal` of the spectral radius
  of
  its complexification; this value is finite for every real square matrix over a finite index,
  so `realRadius A = 0` is exactly a zero spectral radius.
* The rows `Q` are only required nonnegative; no normalisation, positivity, subcriticality or
  skeleton hypothesis (productive, preconditioned) is used. A proper law satisfies the
  hypothesis through its nonnegativity clause.
* The lost production is located by contradiction: rows positive on every rule reachable from
  `s` give the block of the mean matrix on that reach a positive spectral radius, which the whole
  matrix's radius bounds from above.

## Scope

* Only the radius `0` is treated. Nothing is said about laws at a radius target `0 < r < 1`
  (whether a maximiser of entropy there can lose a production is not addressed here).
* The production of value `0` is shown to exist on some rule of the reach; which rule, and
  whether it lies on a particular cycle, is not stated.
* The converse direction (a nilpotent nonnegative matrix has radius below one) is
  `Matrix.realRadius_lt_one_of_isNilpotent`, not restated here.

## Tags

spectral radius, nilpotent matrix, characteristic polynomial, mean matrix, cyclic component
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Skeleton

/-- **Spectral radius `0` loses a production on the reach of a cycle.** For nonnegative rows
`Q` whose mean matrix has real spectral radius `0`, when a cyclic component is reachable from
`s`, some production of a rule reachable from `s` has value `0`. -/
theorem exists_eq_zero_of_realRadius_meanMatrix_eq_zero (G : Skeleton V) (s : V)
    {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hr : Matrix.realRadius (G.meanMatrix Q) = 0) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, Q R p = 0 := by
  classical
  by_contra hne
  push Not at hne
  have : Nonempty V := ⟨s⟩
  set C := Condensation.downClosure G s
  let Q' : G.ProdFun := fun R p => if R ∈ C then Q R p else 1
  have hQ' : ∀ R (p : G.Production R), 0 < Q' R p := by
    intro R p
    by_cases hR : R ∈ C
    · simp only [Q', if_pos hR]
      exact lt_of_le_of_ne (hQ R p) (hne R hR p).symm
    · simp only [Q', if_neg hR, zero_lt_one]
  have hpos := PathClassPressure.componentRadius_pos_of_not_isAcyclicBelow hQ' 1 hcyc
  rw [poweredMatrix_one, Matrix.componentRadius_eq] at hpos
  have hblock : (G.meanMatrix Q').blockOn (C : Set V) = (G.meanMatrix Q).blockOn (C : Set V) :=
    DiversityIterationBrackets.blockOn_congr_rows fun i hi j => by
      simp only [meanMatrix_apply, Q', if_pos hi]
  rw [hblock] at hpos
  have hnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := fun i j => by
    rw [meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ i p) (Nat.cast_nonneg _)
  have hM := (Matrix.realRadius_le_iff_spectralRadius_le (G.meanMatrix Q) le_rfl).1 hr.le
  have hB : Matrix.realRadius ((G.meanMatrix Q).blockOn (C : Set V)) ≤ 0 :=
    (Matrix.realRadius_le_iff_spectralRadius_le _ le_rfl).2
      ((Matrix.spectralRadius_blockOn_le hnn _).trans hM)
  exact absurd hpos (not_lt.2 hB)

end Skeleton

end PricedGrammars
