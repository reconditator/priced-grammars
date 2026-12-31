/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.EnumeratedPresentation
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.ExpectedSizeCoreRuleSet
import PricedGrammars.Countable.HypothesisLevels
import PricedGrammars.Countable.QuestionLevels

/-!
# The levels of finishing and finite expected size, read on a core rule set

Inlining onto a set `V₀` of rules turns "the law finishes" into "every row on `V₀` has total mass
one and the first-entrance kernel has rate at most one", and "the expected size is finite" into "the
potential of the first-entrance kernel at the pieces' expected sizes is finite on `V₀`". On a
productive skeleton, at a strictly positive law, the first reads finishing from the rules of a
finite `V₀` (`CountableSkeleton.extinctionVector_eq_one_on_iff`); at a strictly positive law the
second reads finiteness of the expected size where every rule is reached from `V₀`
(`CountableSkeleton.expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach`). The core rule
set may vary with the parameter in any way: the level bounds hold at every choice.

## Main results

* `EnumeratedPresentation.isPi_two_rowMass_and_convergenceNorm_le_one` — "every rule is productive,
  the law is strictly positive with an irreducible mean matrix, and it finishes, read on the core
  rule set" is `Π⁰₂`, on finite nonempty core rule sets.
* `EnumeratedPresentation.isPi_three_potential_firstEntranceKernel_ne_top` — a strictly positive law
  with a finite expected size, read on sets of rules from which every rule is reached, is `Π⁰₃`.
* `EnumeratedPresentation.isSigma_two_potential_firstEntranceKernel_ne_top` — and `Σ⁰₂` where a
  start computable from the parameter reaches every rule.

## Modeling decisions

* **The core rule sets are any family of sets**, not a computable one: no level depends on them.
* **What the reading on the core rule set needs is part of the question.** Productive rules, a
  strictly positive law and an irreducible mean matrix are at most `Π⁰₂` themselves, so asking for
  them does not raise the level, and nothing is assumed of the family.

## Scope

* Upper bounds. That inlining is itself a computable operation is not claimed.
* For finite expected size every rule is reached from the core rule set. Without that the question
  on a family of core rule sets can lie at no level at all:
  `PricedGrammars.Witness.CountableCoreRuleSetReachWitness`.

## Tags

countable skeleton, core rule set, inlining, finishing, expected size, arithmetical hierarchy
-/

@[expose] public section

open ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

include E

/-- **Finishing read on a core rule set is `Π⁰₂`**: on an enumerated presentation, at proper laws
with computable rows, for any family of finite nonempty sets of rules. That every rule is
productive, that the law is strictly positive and that its mean matrix is irreducible are part of
the question, not hypotheses on the family. -/
theorem EnumeratedPresentation.isPi_two_rowMass_and_convergenceNorm_le_one
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows) (V₀ : α → Set V)
    [∀ a, Finite (V₀ a)] (hV₀ : ∀ a, (V₀ a).Nonempty) :
    IsPi 2 fun a ↦ ((G a).Productive ∧ IsPositiveLaw (Q a) ∧
        ((G a).meanMatrix (Q a).rows).IsIrreducible) ∧
      (∀ R ∈ V₀ a, (G a).rowMass (Q a).rows (V₀ a) R = 1) ∧
        ∀ R : V₀ a, (((G a).meanMatrix (Q a).rows).firstEntranceKernel (V₀ a)).convergenceNorm R ≤
          1 :=
  ((E.isPi_two_productive.and (E.isPi_two_isPositiveLaw_and_isIrreducible hQ)).and
    (E.isPi_two_isFinishing hQ)).of_eq fun a ↦ and_congr_right fun ⟨hG, hpos, hirr⟩ ↦
      ⟨fun h ↦ (extinctionVector_eq_one_on_iff hG hpos (V₀ a)).1 fun R _ ↦ congrFun h R,
        fun h ↦ funext fun R ↦ extinctionVector_eq_one_of_reach hpos
          ((isIrreducible_meanMatrix_iff hpos).1 hirr (hV₀ a).some R).to_reflTransGen
          ((extinctionVector_eq_one_on_iff hG hpos (V₀ a)).2 h _ (hV₀ a).some_mem)⟩

/-- **Finite expected size read on a core rule set is `Π⁰₃`**: on an enumerated presentation, at
proper laws with computable rows, for any family of sets of rules from which every rule is reached.
That the law is strictly positive is part of the question. -/
theorem EnumeratedPresentation.isPi_three_potential_firstEntranceKernel_ne_top
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows) (V₀ : α → Set V)
    (hreach : ∀ a T, ∃ S ∈ V₀ a, (G a).Reach S T) :
    IsPi 3 fun a ↦ IsPositiveLaw (Q a) ∧
      ∀ R : V₀ a, (((G a).meanMatrix (Q a).rows).firstEntranceKernel (V₀ a)).potential
        ((G a).pieceExpectedCharge (G a).unitCharge (Q a).rows (V₀ a)) R ≠ ⊤ :=
  ((E.isPi_one_forall_pos hQ).succ.succ.and (E.isPi_three_hasFiniteExpectedSize hQ)).of_eq fun a ↦
    and_congr_right fun hpos ↦
      expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach hpos (V₀ a) (hreach a)

/-- **Finite expected size read on a core rule set is `Σ⁰₂` where a start reaches every rule**, the
start computable from the parameter: on an enumerated presentation, at proper laws with computable
rows, for any family of sets of rules from which every rule is reached. That the law is strictly
positive is part of the question. -/
theorem EnumeratedPresentation.isSigma_two_potential_firstEntranceKernel_ne_top
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows) {S : α → V}
    (hS : Computable S) (hreach : ∀ a R, (G a).Reach (S a) R) (V₀ : α → Set V)
    (hreach' : ∀ a T, ∃ R ∈ V₀ a, (G a).Reach R T) :
    IsSigma 2 fun a ↦ IsPositiveLaw (Q a) ∧ ∀ R : V₀ a,
      (((G a).meanMatrix (Q a).rows).firstEntranceKernel (V₀ a)).potential
        ((G a).pieceExpectedCharge (G a).unitCharge (Q a).rows (V₀ a)) R ≠ ⊤ :=
  ((E.isPi_one_forall_pos hQ).isSigma_succ.and
    (((E.isSigma_two_expectedCharge_ne_top E.isComputableRow_unitCharge hQ).comp
      (Computable.id.pair hS)).of_eq fun a ↦ by
        rw [expectedCharge_unitCharge]; exact Iff.rfl)).of_eq fun a ↦ and_congr_right fun hpos ↦
      (hasFiniteExpectedSize_iff_of_reach hpos (hreach a)).symm.trans
        (expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach hpos (V₀ a) (hreach' a))

end CountableSkeleton

end PricedGrammars
