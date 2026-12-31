/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Countable.ConditionedLawContraction
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LumpedQuotient

/-!
# Lumpable laws finish through the quotient without a productive skeleton

A reading of finishing stated elsewhere on a productive skeleton, here with the productive
skeleton dropped (the other such reading, `ρ_loc > 1` forcing the law not to finish, is in
`PricedGrammars.Countable.PhaseCells`).

* **Lumpable laws finish through the quotient** whenever the finishing probability is positive at
  every rule (a strictly positive law on a productive skeleton has it): with finitely many classes
  along a surjective class map, the law finishes iff the mean matrix of the class counts `M_𝔓` has
  convergence norm at most one at every class, iff `ρ(M_𝔓) ≤ 1` when `M_𝔓` has finite entries. So
  on a skeleton with finitely many productions at every rule, `ρ(M_𝔓) > 1` forces the law not to
  finish, and with `M_𝔓` irreducible its conditioned law has finite expected size from every rule.

## Main results

* For a strictly positive law with irreducible mean matrix, `ρ_loc > 1` forces the law not to
  finish, on any skeleton: this is
  `CountableSkeleton.IsPositiveLaw.not_isFinishing_of_one_lt_localRate`, in
  `PricedGrammars.Countable.PhaseCells`.
* `CountableSkeleton.IsLumpable.isFinishing_iff_forall_convergenceNorm_le_one_of_pos` — finitely
  many classes, `π` surjective, `q > 0` at every rule: finishing iff every class has convergence
  norm of `M_𝔓` at most one.
* `CountableSkeleton.IsLumpable.isFinishing_iff_realRadius_le_one_of_pos` — the same with `M_𝔓`
  of finite entries: finishing iff `ρ(M_𝔓) ≤ 1`.
* `CountableSkeleton.IsLumpable.not_isFinishing_of_one_lt_realRadius` — skeleton with finitely many
  productions at every rule, the same hypotheses, `ρ(M_𝔓) > 1`: the law does not finish.
* `CountableSkeleton.IsLumpable.hasFiniteExpectedSize_extinctionDualRows_of_one_lt_realRadius` —
  skeleton with finitely many productions at every rule, `q > 0` at every rule, `M_𝔓` irreducible,
  `ρ(M_𝔓) > 1`: the conditioned rows have finite expected size from every rule.

## Modeling decisions

* `q > 0` at every rule is `∀ R, 0 < G.extinctionVector Q.rows R`; in the lumpable statements it
  replaces the productive skeleton and the strictly positive law, which serve only to give it.
* `ρ(M_𝔓)` is `Matrix.realRadius` of `NonnegKernel.toMatrix` of
  `CountableSkeleton.lumpedMeanMatrix`; on a skeleton with finitely many productions at every rule
  its entries are finite (`CountableSkeleton.lumpedMeanMatrix_ne_top`).

## Scope

* Without `q > 0` at some rule the quotient statements are not claimed (a law that surely doubles
  has `q = 0` and `ρ(M_𝔓) = 2`).

## Tags

finishing, local rate, productive, lumpable, quotient, spectral radius, conditioned law
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

variable {Q : G.ProperLaw} {π : V → W}

/-- **Finishing through the quotient at `q > 0`**: for `Q` lumpable along a surjective class map `π`
onto finitely many classes, with the finishing probability positive at every rule, `Q` finishes iff
the mean matrix of the class counts has convergence norm at most one at every class. -/
theorem IsLumpable.isFinishing_iff_forall_convergenceNorm_le_one_of_pos [Finite W]
    (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    G.IsFinishing Q.rows ↔ ∀ a, (G.lumpedMeanMatrix Q.rows π).convergenceNorm a ≤ 1 := by
  have hL := ProperLaw.isLumpingOf_lumpedLaw h
  have hq' : ∀ a, 0 < (Q.lumpedSkeleton π).extinctionVector (Q.lumpedLaw π).rows a := fun a => by
    obtain ⟨R, rfl⟩ := hπ a
    have := hq R
    rwa [hL.extinctionVector_eq_comp] at this
  rw [hL.isFinishing_iff hπ, isFinishing_iff_forall_localRate_le_one_of_pos _ hq',
    ← Q.meanMatrix_lumpedLaw π]
  rfl

/-- **Finishing iff `ρ(M_𝔓) ≤ 1` at `q > 0`**: for `Q` lumpable along a surjective class map `π`
onto finitely many classes, with the finishing probability positive at every rule and the mean
matrix `M_𝔓` of the class counts with finite entries. -/
theorem IsLumpable.isFinishing_iff_realRadius_le_one_of_pos [Fintype W] [DecidableEq W]
    (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤) :
    G.IsFinishing Q.rows ↔ (G.lumpedMeanMatrix Q.rows π).toMatrix.realRadius ≤ 1 := by
  rw [h.isFinishing_iff_forall_convergenceNorm_le_one_of_pos hπ hq, ← iSup_le_iff,
    NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius hfin, ENNReal.ofReal_le_one]

/-- **A lumpable law whose quotient root exceeds one does not finish**: on a skeleton with finitely
many productions at every rule, with finitely many classes, `π` surjective, the finishing
probability positive at every rule and `ρ(M_𝔓) > 1`. -/
theorem IsLumpable.not_isFinishing_of_one_lt_realRadius [Fintype W] [DecidableEq W]
    (hG : G.HasFiniteProductions) (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hρ : 1 < (G.lumpedMeanMatrix Q.rows π).toMatrix.realRadius) : ¬ G.IsFinishing Q.rows := by
  rw [h.isFinishing_iff_realRadius_le_one_of_pos hπ hq (lumpedMeanMatrix_ne_top hG Q π)]
  exact not_le.mpr hρ

/-- **The conditioned law of a lumpable law above one has finite expected size**: on a skeleton
with finitely many productions at every rule, a law lumpable along a surjective class map onto
finitely many classes, with the finishing probability positive at every rule, `M_𝔓` irreducible and
`ρ(M_𝔓) > 1`. -/
theorem IsLumpable.hasFiniteExpectedSize_extinctionDualRows_of_one_lt_realRadius [Fintype W]
    [DecidableEq W] (hG : G.HasFiniteProductions) (h : G.IsLumpable Q.rows π)
    (hπ : Function.Surjective π) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.lumpedMeanMatrix Q.rows π).IsIrreducible)
    (hρ : 1 < (G.lumpedMeanMatrix Q.rows π).toMatrix.realRadius) :
    G.HasFiniteExpectedSize (G.extinctionDualRows Q.rows) :=
  hasFiniteExpectedSize_extinctionDualRows_of_isLumpable h hπ hq hirr
    (h.not_isFinishing_of_one_lt_realRadius hG hπ hq hρ)

end CountableSkeleton

end PricedGrammars
