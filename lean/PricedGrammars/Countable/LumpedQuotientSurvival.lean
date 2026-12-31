/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.ConditionedLawContraction
import PricedGrammars.Countable.FinishingWithoutProductivity
import PricedGrammars.Countable.LumpedQuotient

/-!
# A lumpable law with an irreducible supercritical quotient: no rule finishes with probability one

Let `Q` be a proper law on a countable skeleton with finitely many productions at every rule,
lumpable along a surjective map `π` onto a finite set of classes, at which every rule can finish
(`q > 0`). If the lumped mean matrix `M_𝔓` is irreducible with spectral radius above one, then
`q(R) < 1` at every rule: the reading of "irreducible and supercritical forces survival from every
type" at the quotient. The finishing probabilities are constant on the classes and are the finishing
probabilities of the lumped law (`CountableSkeleton.IsLumpingOf.extinctionVector_eq_comp`), whose
mean matrix is `M_𝔓` (`CountableSkeleton.ProperLaw.meanMatrix_lumpedLaw`); the lumped law does not
finish, and on an irreducible kernel a law that does not finish finishes with probability one from
no rule.

## Main results

* `CountableSkeleton.IsLumpable.extinctionVector_lt_one_of_isIrreducible` — finitely many
  productions at every rule, lumpable along a surjection onto finitely many classes, `q > 0`
  everywhere, `M_𝔓` irreducible with `ρ(M_𝔓) > 1`: `q(R) < 1` at every rule.

## Modeling decisions

* `M_𝔓` is `CountableSkeleton.lumpedMeanMatrix`, its spectral radius the `realRadius` of its real
  matrix; the hypotheses are those of
  `CountableSkeleton.IsLumpable.not_isFinishing_of_one_lt_realRadius` plus irreducibility.

## Scope

* The hypothesis `q > 0` at every rule is inherited from
  `CountableSkeleton.IsLumpable.not_isFinishing_of_one_lt_realRadius`; whether it can be dropped is
  not addressed here.

## Tags

countable skeleton, lumpable law, quotient, finishing, irreducible, supercritical
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

/-- **Survival from every rule at an irreducible supercritical quotient.** A proper law with
finitely many productions at every rule, lumpable along a surjection onto finitely many classes,
with `q > 0` at every rule and an irreducible lumped mean matrix of spectral radius above one, has
`q(R) < 1` at every rule. -/
theorem IsLumpable.extinctionVector_lt_one_of_isIrreducible [Fintype W] [DecidableEq W]
    (hG : G.HasFiniteProductions) {Q : G.ProperLaw} {π : V → W} (h : G.IsLumpable Q.rows π)
    (hπ : Function.Surjective π) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.lumpedMeanMatrix Q.rows π).IsIrreducible)
    (hρ : 1 < (G.lumpedMeanMatrix Q.rows π).toMatrix.realRadius) (R : V) :
    G.extinctionVector Q.rows R < 1 := by
  have hL := ProperLaw.isLumpingOf_lumpedLaw h
  have hnf : ¬ (Q.lumpedSkeleton π).IsFinishing (Q.lumpedLaw π).rows := fun hf =>
    h.not_isFinishing_of_one_lt_realRadius hG hπ hq hρ ((hL.isFinishing_iff hπ).2 hf)
  have hirr' : ((Q.lumpedSkeleton π).meanMatrix (Q.lumpedLaw π).rows).IsIrreducible := by
    rw [ProperLaw.meanMatrix_lumpedLaw]; exact hirr
  rw [hL.extinctionVector_eq_comp, Function.comp_apply]
  exact CountableSkeleton.extinctionVector_lt_one_of_isIrreducible _ hirr' hnf (π R)

end CountableSkeleton

end PricedGrammars
