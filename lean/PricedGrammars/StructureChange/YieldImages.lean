/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.StructureChange.YieldAutomatonInstances
import PricedGrammars.StructureChange.PosteriorForest

/-!
# The yield as a forgetting map: exponents, unambiguity, yield-neutral cycles, parse counts

A grammar with bodies sends each complete derivation `τ` from `s` to its word, the ordered yield
`β.yield τ`; reading a derivation law through the yield gives the string law, one instance of the
image of a law under a map out of the derivations. This module names the objects through which the
string level is stated: the exponent of a derivation law read as the exponent of a law on a
countable set, unambiguity (the yield is injective on the derivations from `s`, or on a given set
of them such as the support of a law), the number of parses of a word, the parse forest of a word
(the constrained grammar of its yield automaton), and the rules lying on a yield-neutral cycle (a
cycle of the dependency graph along which every side branch can yield the empty word).

## Main definitions

* `Skeleton.BodyAssignment.Unambiguous` — the yield is injective on the derivations from `s`.
* `Skeleton.BodyAssignment.UnambiguousOn` — the yield is injective on a set of derivations.
* `Skeleton.BodyAssignment.parseCount` — the number of derivations from `s` yielding `w`, in `ℕ∞`.
* `Skeleton.BodyAssignment.parseForest`, `Skeleton.BodyAssignment.parseForestStart` — the
  constrained grammar of the yield automaton of the sentence `w`, the restriction of its product
  skeleton along the transitions at the fresh start under the proof that the automaton is not
  refused, and that start.
* `Skeleton.BodyAssignment.YieldNeutralStep` — a production of `R` has a reference to `S` and
  every other position of its body is a reference to a rule that derives the empty word.
* `Skeleton.BodyAssignment.OnYieldNeutralCycle` — `R` returns to itself along yield-neutral steps.

## Main results

* `Skeleton.lawExponent_derivationMeasure` — at proper subcritical rows, the exponent of the
  derivation measure from `s` is the discovery exponent `Skeleton.discoveryExponent`.
* `Skeleton.BodyAssignment.unambiguousOn_univ_iff`,
  `Skeleton.BodyAssignment.Unambiguous.unambiguousOn` — unambiguity on every derivation is
  unambiguity, and it gives unambiguity on every set.
* `Skeleton.BodyAssignment.unambiguous_iff_parseCount_le_one` — unambiguous from `s` exactly when
  every word has at most one parse.
* `Skeleton.BodyAssignment.not_isConstrainRefused_sentenceChecker` — a word in the
  language of `s` makes the yield automaton of its sentence checker not
  refused at `s`.
* `Skeleton.BodyAssignment.parseCount_eq_card_parseForest` — on a grammar, for a
  word in the language of `s`, the number of parses is the number of derivations of the parse
  forest from its start.
* `Skeleton.BodyAssignment.YieldNeutralStep.refs`,
  `Skeleton.BodyAssignment.OnYieldNeutralCycle.reach` — a yield-neutral step is a reference of
  the dependency graph, so a rule on a yield-neutral cycle lies on a cycle of the dependency graph.

## Modeling decisions

* **The parse count is read on the grammar itself**: `parseCount β s w` is the `Set.encard` of
  the string observation `β.stringObs s w`, so it is `0` for a word outside the language and `⊤`
  for a word with infinitely many parses; no junk value occurs. The parse forest is a separate
  object, formed only under the proof that the automaton is not refused, which a word in the
  language supplies (`not_isConstrainRefused_sentenceChecker`); it is related to the count by
  `parseCount_eq_card_parseForest` for words in the language.
* **The parse forest** is the constrained grammar `𝒜.constrainedGrammar s hs` at the yield
  automaton `𝒜` of the sentence checker of `w`, from its start `𝒜.constrainedStart s hs`, the form
  in which `Skeleton.TreeAutomaton.exists_forget_constrainedForest` relates its derivations to the
  parses.
* **Unambiguity is a property of the bodies at a start**, not of a law; at a law, unambiguity on
  its support is `UnambiguousOn` at the set of derivations of positive mass, supplied by the caller.
* **Yield-neutral steps are read syntactically on the body**: the body of the production consists of
  the chosen reference and of references to rules that have a complete derivation yielding the empty
  word (`InLanguage S []`). A token anywhere in the body makes the step not neutral. A derivation
  visiting a rule on such a cycle shares its word with infinitely many derivations, which is what
  the cycle is for; this is proved in another module
  (`Skeleton.BodyAssignment.infinite_stringObs_of_visit`).
* The dependency graph is `Condensation.Refs` and its cycles `Condensation.ReachByStep G R R`.
* **Two law-level exponents.** `ProbabilityTheory.Occupancy.lawExponent` is an infimum over
  nonnegative orders in `ℝ`, the shape of `Skeleton.discoveryExponent`;
  `StageClock.lawCriticalOrder` is a different object, an infimum over all real orders in `EReal`,
  which is `⊥` when every real order gives a finite powered sum.

## Scope

Only definitions and the elementary facts listed are proved. Not proved here: the chain rule, the
entropy and divergence comparisons between a derivation law and its string law and their equality
cases; identification of shares from strings; the equivalence of finitely many parses with the
absence of yield-neutral cycles on a parse or with an acyclic reach of the parse forest (the
dichotomy `DerivationCount.finite_derivation_iff_acyclicBelow` needs the forest to be absorbing,
which is not established here). `parseCount_eq_card_parseForest` asks a
word in the language.

## Tags

yield, string law, unambiguous grammar, parse forest, parse count, yield-neutral cycle
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

/-- **The exponent of a derivation law is the discovery exponent**: at proper subcritical rows `Q`,
the exponent of the derivation measure from `s`, read as a law on a countable set, is
`β* = inf {β ≥ 0 : Y_β(s) < ∞}`, `Y_β(s)` the powered sum of order `β`. -/
theorem lawExponent_derivationMeasure {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    ProbabilityTheory.Occupancy.lawExponent (G.derivationMeasure Q hQ s) =
      G.discoveryExponent Q s := by
  rw [ProbabilityTheory.Occupancy.lawExponent, discoveryExponent_eq]
  simp_rw [poweredSum_eq, RootConditioning.derivationMeasure_singleton G hQ hsub]

namespace BodyAssignment

section Ambiguity

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*} (β : G.BodyAssignment T)

/-- **Unambiguous bodies from `s`**: distinct complete derivations from `s` yield distinct words,
so every word has at most one parse. -/
def Unambiguous (s : V) : Prop :=
  Function.Injective (β.yield (R := s))

/-- **Unambiguous bodies on a set of derivations** from `s` (for instance the support of a law):
distinct derivations of the set yield distinct words. -/
def UnambiguousOn (s : V) (S : Set (G.Derivation s)) : Prop :=
  Set.InjOn (β.yield (R := s)) S

/-- Unambiguity on every derivation from `s` is unambiguity from `s`. -/
theorem unambiguousOn_univ_iff {s : V} : β.UnambiguousOn s Set.univ ↔ β.Unambiguous s :=
  Set.injOn_univ

/-- Bodies unambiguous from `s` are unambiguous on every set of derivations from `s`. -/
theorem Unambiguous.unambiguousOn {β : G.BodyAssignment T} {s : V} (h : β.Unambiguous s)
    (S : Set (G.Derivation s)) : β.UnambiguousOn s S :=
  h.injOn

/-- **The number of parses** of a word `w` from `s`: the number of complete derivations from `s`
whose ordered yield is `w`, in `ℕ∞` (`⊤` when there are infinitely many). -/
noncomputable def parseCount (s : V) (w : List T) : ℕ∞ :=
  (β.stringObs s w).encard

/-- **Unambiguous from `s` exactly when every word has at most one parse from `s`.** -/
theorem unambiguous_iff_parseCount_le_one {s : V} :
    β.Unambiguous s ↔ ∀ w, β.parseCount s w ≤ 1 := by
  simp_rw [parseCount, Set.encard_le_one_iff]
  exact ⟨fun h w a b ha hb => h (ha.trans hb.symm), fun h a b hab => h _ a b hab rfl⟩

/-- **A yield-neutral step** from `R` to `S`: some production `p` of `R` has a reference
`⟨S, i⟩` such that every other position of the body of `p` is a reference to a rule with a
complete derivation yielding the empty word. -/
def YieldNeutralStep (R S : V) : Prop :=
  ∃ (p : G.Production R) (i : Fin (G.mult R p S)), ∀ x ∈ (β.body p).items,
    x ≠ BodyItem.ref ⟨S, i⟩ → ∃ y, x.ref? = some y ∧ β.InLanguage y.1 []

/-- **`R` lies on a yield-neutral cycle**: a nonempty chain of yield-neutral steps leads from `R`
back to `R`. -/
def OnYieldNeutralCycle (R : V) : Prop :=
  Relation.TransGen β.YieldNeutralStep R R

/-- A yield-neutral step is a reference of the dependency graph. -/
theorem YieldNeutralStep.refs {β : G.BodyAssignment T} {R S : V}
    (h : β.YieldNeutralStep R S) : Condensation.Refs G R S :=
  let ⟨p, i, _⟩ := h
  ⟨p, i.pos.ne'⟩

/-- A rule on a yield-neutral cycle lies on a cycle of the dependency graph. -/
theorem OnYieldNeutralCycle.reach {β : G.BodyAssignment T} {R : V}
    (h : β.OnYieldNeutralCycle R) : Condensation.ReachByStep G R R :=
  Relation.TransGen.mono (fun _ _ hs => YieldNeutralStep.refs hs) _ _ h

end Ambiguity

section Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {T : Type*} [DecidableEq T]
  (β : G.BodyAssignment T)

/-- **The parse forest** of a word `w` from `s`: the constrained grammar of the yield automaton
of the sentence checker of `w` (the surviving copies of its rules), formed under the proof `hs`
that the automaton is not refused at `s`. -/
noncomputable def parseForest (s : V) (w : List T)
    (hs : ¬ ((TokenChecker.sentenceChecker w).yieldAutomaton β).IsConstrainRefused s) :=
  ((TokenChecker.sentenceChecker w).yieldAutomaton β).constrainedGrammar s hs

/-- The start of the parse forest of `w` from `s`: its fresh start. -/
noncomputable def parseForestStart (s : V) (w : List T)
    (hs : ¬ ((TokenChecker.sentenceChecker w).yieldAutomaton β).IsConstrainRefused s) :=
  ((TokenChecker.sentenceChecker w).yieldAutomaton β).constrainedStart s hs

/-- **A word of the language gives a parse forest**: on a grammar, for a word `w` in
the language of `s`, the yield automaton of the sentence checker of `w` is not refused at `s`
(the fresh start of the product skeleton derives along the transitions). -/
theorem not_isConstrainRefused_sentenceChecker {s : V} {w : List T}
    (hw : β.InLanguage s w) :
    ¬ ((TokenChecker.sentenceChecker w).yieldAutomaton β).IsConstrainRefused s :=
  TreeAutomaton.not_isConstrainRefused_of_setOf_eq _ s
    (TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs β s w)
    (β.stringObs_nonempty_iff.2 hw)

/-- **The parses of a word are the derivations of its parse forest**, counted: for a word `w` in
the language of `s`, the number of parses of `w` is the number of derivations of the parse forest
from its start. -/
theorem parseCount_eq_card_parseForest {s : V} {w : List T}
    (hw : β.InLanguage s w) :
    β.parseCount s w = ENat.card ((β.parseForest s w
      (β.not_isConstrainRefused_sentenceChecker hw)).Derivation
        (β.parseForestStart s w (β.not_isConstrainRefused_sentenceChecker hw))) := by
  obtain ⟨F, hFinj, hF, hsurj⟩ := TreeAutomaton.exists_forget_constrainedForest
    ((TokenChecker.sentenceChecker w).yieldAutomaton β) s
    (TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs β s w)
    (β.stringObs_nonempty_iff.2 hw)
  have hrange : Set.range F = β.stringObs s w :=
    Set.Subset.antisymm (Set.range_subset_iff.2 fun t => (hF t).2) fun σ hσ => hsurj σ hσ
  rw [parseCount, ← hrange, ← Set.image_univ, hFinj.encard_image, Set.encard_univ]
  rfl

end Forest

end BodyAssignment

end Skeleton

end PricedGrammars
