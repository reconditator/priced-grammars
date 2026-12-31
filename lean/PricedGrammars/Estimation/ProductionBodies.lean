/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Skeleton.DerivationNodes

/-!
# Production bodies, the ordered yield and string observations

The skeleton of a grammar keeps, for each production, only how many times it references each
rule. The *body* of a production is the word it expands to: its tokens and its references, in
order. This file adds bodies to a grammar as extra data, reads the *ordered yield* of a complete
derivation off them, and forms the *string observation* of a token word: the set of complete
derivations from a start rule whose yield is that word, with its mass under the derivation law
of the pricing of a closed share vector. No hypothesis on the grammar or the charge is used.

## Main definitions

The positions `Skeleton.BodyItem`, the bodies `Skeleton.Body` with their filling
`Skeleton.Body.fill`, the body assignments `Skeleton.BodyAssignment`, the ordered
yield `Skeleton.BodyAssignment.yield` and the language predicate
`Skeleton.BodyAssignment.InLanguage` are in
`PricedGrammars.Skeleton.DerivationNodes`.

* `Skeleton.BodySymbol` — one position of a body, a reference read as the rule it is to: a token or
  a rule.
* `Skeleton.Body.word` — the body as a word of tokens and rules.
* `Skeleton.BodyAssignment.stringObs` — the derivations from `s` yielding a word `w`.
* `Skeleton.BodyAssignment.stringObservation` — the string observation as a partial
  observation, given that it is nonempty.
* `Skeleton.BodyAssignment.stringProb`, `Skeleton.BodyAssignment.cutStringProb` — the
  mass of the string observation under the derivation law at a closed share vector, full and cut
  arms.

## Main results

Definitional lemmas only:

* `Skeleton.BodyAssignment.yield_node` — the yield at a node is the body of its production
  filled with the yields of its children.
* `Skeleton.BodyAssignment.mem_stringObs`,
  `Skeleton.BodyAssignment.stringObs_nonempty_iff`,
  `Skeleton.BodyAssignment.stringObs_eq_empty_iff`,
  `Skeleton.BodyAssignment.stringObservation_carrier`, and the unfolding equations of
  `stringProb` and `cutStringProb`.

## Modeling decisions

* **Bodies are extra data.** A `Skeleton` carries no tokens and no order of references; a
  body is therefore supplied by a `BodyAssignment` over a token type `T` (any type). Different body
  assignments over the same skeleton are different grammars with the same skeleton.
* **Positions name references.** A reference position of a body of `p` names a reference
  `⟨S, k⟩ : Σ S, Fin (G.mult R p S)` — the type of the references of `p` (`Skeleton.ChildRef`,
  written out here because that abbreviation fixes the rule type in `Type`). The well-formedness
  (`Body.mem_refs`, `Body.ordered`) says every reference occurs and the references to one rule
  occur in increasing index order; together these say that the `k`-th occurrence of `S`, read left
  to right, is the reference `⟨S, k⟩`, with the child standing at each occurrence fixed. That each
  rule `S` occurs exactly `G.mult R p S` times in the word is not stated as a lemma here.
* **The yield** is defined by structural recursion on the derivation: at a node expanded by `p`
  the body of `p` is read left to right, a token giving itself and a reference giving the yield of
  the child standing there. A body with no positions yields the empty word.
* **The string observation** is a set of derivations from `s`; it becomes a
  `PartialObservation` only with a proof that it is nonempty, that is, that `w` is in the language
  of `s` (`stringObs_nonempty_iff`). It may hold any number of derivations; nothing here assumes it
  finite.
* **The probability of a word** is a measurement of the derivation law: the mass of the string
  observation under `repricedMeasure γ m s` (the law at the closed share vector `m`, its support
  mask re-priced) or under `cutRepricedMeasure γ m s` (the cut arm). No law on strings is formed
  or installed, and no probability is edited; the junk values of those measures pass through.
  Both read decidable equality of rules, as those measures do.

## Scope

Objects and definitional lemmas only. Nothing here proves that string observations of words in
the language are valid observation data for expectation-maximisation in shares, that a round of
that procedure on string data terminates or does not lower the string fit, any finiteness or
infiniteness of a string observation, or anything about ambiguity. A body assignment is not
required to be consistent with any charge or share vector, and no statement relates bodies to
the pricing.

## Tags

production body, token, ordered yield, string observation, derivation law
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*}

/-- **A symbol of a word over tokens and rules**: a token, or a reference to a rule. -/
inductive BodySymbol (V : Type*) (T : Type*)
  | token (a : T)
  | ref (S : V)
  deriving DecidableEq

namespace BodyItem

variable {R : V} {p : G.Production R}

/-- A position read as a symbol: a reference is read as the rule it is to. -/
def symbol : G.BodyItem T p → BodySymbol V T
  | token a => .token a
  | ref x => .ref x.1

end BodyItem

namespace Body

variable {R : V} {p : G.Production R}

/-- The body as a word of tokens and rules (each reference read as the rule it is to). -/
def word (b : G.Body T p) : List (BodySymbol V T) :=
  b.items.map BodyItem.symbol

lemma word_eq (b : G.Body T p) : b.word = b.items.map BodyItem.symbol := rfl

lemma fill_eq (b : G.Body T p) (f : ∀ S, Fin (G.mult R p S) → List T) :
    b.fill f = b.items.flatMap (BodyItem.fill f) := rfl

end Body

namespace BodyAssignment

variable (β : G.BodyAssignment T)

/-- The yield unfolds one level: the body of the root production filled with the yields of the
children. -/
lemma yield_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    β.yield (.node p ch) = (β.body p).fill fun S i => β.yield (ch S i) := by
  rw [yield]

/-- **The string observation** of a token word `w` from `s`: the complete derivations from `s`
whose ordered yield is `w`. -/
def stringObs (s : V) (w : List T) : Set (G.Derivation s) :=
  {τ | β.yield τ = w}

/-- Membership in a string observation is yielding the word. -/
@[simp]
lemma mem_stringObs {s : V} {w : List T} {τ : G.Derivation s} :
    τ ∈ β.stringObs s w ↔ β.yield τ = w := Iff.rfl

/-- A string observation is nonempty exactly when its word is in the language of `s`. -/
lemma stringObs_nonempty_iff {s : V} {w : List T} :
    (β.stringObs s w).Nonempty ↔ β.InLanguage s w := Iff.rfl

/-- A string observation is empty exactly when its word is not in the language of `s`. -/
lemma stringObs_eq_empty_iff {s : V} {w : List T} :
    β.stringObs s w = ∅ ↔ ¬ β.InLanguage s w := by
  rw [← β.stringObs_nonempty_iff, Set.not_nonempty_iff_eq_empty]

/-- **The string observation as a partial observation**, for a word in the language of `s`. -/
def stringObservation {s : V} {w : List T} (hw : β.InLanguage s w) : G.PartialObservation s :=
  ⟨β.stringObs s w, hw⟩

/-- The derivations of the partial observation of a word are those yielding it. -/
@[simp]
lemma stringObservation_carrier {s : V} {w : List T} (hw : β.InLanguage s w) :
    (β.stringObservation hw).carrier = β.stringObs s w := rfl

/-- **The probability of a token word** under the pricing of the share vector `m` at the charge `γ`:
the mass of its string observation from the start `s` under the derivation law at `m`, its support
mask re-priced. Inherits the junk values of `Skeleton.repricedMeasure`. -/
noncomputable def stringProb [DecidableEq V] (γ m : G.ProdFun) (s : V) (w : List T) : ENNReal :=
  G.repricedMeasure γ m s (β.stringObs s w)

/-- Unfolding the probability of a word. -/
lemma stringProb_eq [DecidableEq V] (γ m : G.ProdFun) (s : V) (w : List T) :
    β.stringProb γ m s w = G.repricedMeasure γ m s (β.stringObs s w) := rfl

/-- **The probability of a token word on the cut arm**: the mass of its string observation from the
start `s` under the cut derivation law at `m`. Inherits the junk values of
`Skeleton.cutRepricedMeasure`. -/
noncomputable def cutStringProb [DecidableEq V] (γ m : G.ProdFun) (s : V) (w : List T) : ENNReal :=
  G.cutRepricedMeasure γ m s (β.stringObs s w)

/-- Unfolding the probability of a word on the cut arm. -/
lemma cutStringProb_eq [DecidableEq V] (γ m : G.ProdFun) (s : V) (w : List T) :
    β.cutStringProb γ m s w = G.cutRepricedMeasure γ m s (β.stringObs s w) := rfl

end BodyAssignment

end Skeleton

end PricedGrammars
