/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.StructureChange.YieldAutomaton

/-!
# Token checkers: one sentence, a prefix, a token-length window

Three token checkers whose yield automata (`TokenChecker.yieldAutomaton`) test the commonest
conditions on the ordered yield of a derivation.

* **One sentence** `w = t₁ … tₙ`: the states are the positions `0, …, n` of `w` and a dead state;
  from position `i` the token `tᵢ₊₁` advances to `i + 1` and every other token (and every token at
  the end) leads to the dead state, which absorbs; the start is `0`, the accepting state `n`. A word
  read from position `i` ends at position `j` exactly when it is spelt by `w` from `i` to `j`.
* **A prefix** `u`: the sentence checker of `u` whose end state absorbs every token; it accepts
  the words beginning with `u`.
* **A token-length window** `[a, b]`: a counter on tokens saturated at `b + 1`, accepting the
  counts `a, …, b`; it accepts the words of length between `a` and `b`.

A general regular pattern is any `TokenChecker` (see
`TokenChecker.exists_tokenChecker_of_isRegular`). For the sentence checker the accepted set of
the yield automaton is the string observation of the sentence
(`Skeleton.BodyAssignment.stringObs`).

## Main definitions

* `TokenChecker.sentenceChecker w`, `TokenChecker.prefixChecker u`,
  `TokenChecker.tokenWindowChecker a b`.

## Main results

* `TokenChecker.effect_sentenceChecker_some_eq_some_iff`, `TokenChecker.effect_sentenceChecker_none`
  — the effect of a word on the sentence checker: from position `i` it reaches position `j` exactly
  when it is a prefix of the rest of the sentence after `i` and `j = i + |word|`; the dead state
  absorbs; `TokenChecker.effect_sentenceChecker_eq_none_of_not_prefix` — a word spelt from no
  position of the sentence has the dead map as its effect.
  `TokenChecker.sentenceChecker_accepts_iff` — the sentence checker accepts exactly the sentence.
* `TokenChecker.effect_prefixChecker_eq_last_iff`, `TokenChecker.effect_prefixChecker_eq_some` —
  from position `i` a word reaches the end position of the prefix checker exactly when it begins
  with the rest of `u` after `i`, and it reaches a position `j` only at the end or by being spelt by
  `u` from `i`, with `j = i + |word|`.
* `TokenChecker.prefixChecker_accepts_iff` — the prefix checker of `u` accepts exactly the words
  that begin with `u`.
* `TokenChecker.effect_tokenWindowChecker_val`, `TokenChecker.tokenWindowChecker_accepts_iff` —
  the window counter adds the length of the word, saturating at `b + 1`, and accepts exactly the
  words of length in `[a, b]`.
* `TokenChecker.isAcceptedBy_sentenceChecker_iff`, `TokenChecker.isAcceptedBy_prefixChecker_iff`,
  `TokenChecker.isAcceptedBy_tokenWindowChecker_iff` — on every grammar with bodies, a derivation
  is accepted by the yield automaton of the instance exactly when its yield is
  the sentence, begins with the prefix, or has its length in the window.
* `TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs` — on a grammar the
  accepted set of the sentence instance from a rule `s` is the string observation of the sentence.

## Modeling decisions

* **States.** The sentence and prefix checkers of a word of length `n` have the states
  `Option (Fin (n + 1))`: `none` is the dead state and `some i` the position `i`. The window
  checker has the states `Fin (b + 2)`, the count saturated at `b + 1`.
* **Tokens are compared by decidable equality** (`[DecidableEq T]`) in the sentence and prefix
  checkers; the window checker reads no token.
* **The string observation** is the library's `BodyAssignment.stringObs s w`, the derivations from
  `s` yielding `w`.

## Scope

Only the three checkers and their accepted sets are treated. The number of reachable effects of each
instance is not bounded here, and nothing is said about the constrained grammars, laws or
probabilities of these conditions; in particular the probability of a sentence is not related here
to the evaluation probabilities of its yield automaton.

## Tags

token checker, sentence, prefix, length window, string observation, yield automaton
-/

@[expose] public section

namespace PricedGrammars

open Skeleton

namespace TokenChecker

variable {T : Type*}

/-! ### One sentence -/

section Sentence

variable [DecidableEq T] (w : List T)

/-- **The sentence checker** of `w`: the positions `some i` of `w` and the dead state `none`; from
position `i` the token `w[i]` advances to `i + 1`, every other token dies; start `0`, accepting the
end position. -/
def sentenceChecker : TokenChecker T (Option (Fin (w.length + 1))) where
  start := some 0
  step k t := k.bind fun i =>
    if h : w[(i : ℕ)]? = some t then
      some ⟨i + 1, by have := (List.getElem?_eq_some_iff.1 h).1; omega⟩
    else none
  accepting := {some (Fin.last _)}

/-- The dead state of the sentence checker absorbs every word. -/
@[simp]
theorem effect_sentenceChecker_none (u : List T) : (sentenceChecker w).effect u none = none := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

/-- **The effect of a word on the sentence checker** of `w`: from position `i` the word `u` reaches
the position `j` exactly when `u` is spelt by `w` from position `i` and `j = i + |u|`. -/
theorem effect_sentenceChecker_some_eq_some_iff (u : List T) (i j : Fin (w.length + 1)) :
    (sentenceChecker w).effect u (some i) = some j ↔
      u <+: w.drop i ∧ (j : ℕ) = i + u.length := by
  induction u generalizing i with
  | nil =>
    simp only [effect_nil, id, Option.some.injEq, List.nil_prefix, true_and, List.length_nil,
      add_zero]
    exact ⟨fun h => by rw [h], fun h => Fin.ext h.symm⟩
  | cons a u ih =>
    rw [effect_cons, Function.comp_apply]
    by_cases h : w[(i : ℕ)]? = some a
    · have hi := (List.getElem?_eq_some_iff.1 h).1
      have hstep : (sentenceChecker w).step (some i) a = some ⟨i + 1, by omega⟩ := by
        simp [sentenceChecker, h]
      rw [hstep, ih, List.drop_eq_getElem_cons hi, List.cons_prefix_cons]
      have ha : w[(i : ℕ)] = a := (List.getElem?_eq_some_iff.1 h).2
      simp only [ha, true_and, List.length_cons]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · have hstep : (sentenceChecker w).step (some i) a = none := by
        simp [sentenceChecker, h]
      rw [hstep, effect_sentenceChecker_none]
      simp only [reduceCtorEq, false_iff, not_and]
      intro hp
      exfalso
      obtain ⟨t, ht⟩ := hp
      apply h
      rw [← Nat.add_zero (i : ℕ), ← List.getElem?_drop, ← ht]
      rfl

/-- A word that is spelt by `w` from no position kills every state of the sentence checker of `w`.
-/
theorem effect_sentenceChecker_eq_none_of_not_prefix (u : List T)
    (hu : ∀ i : Fin (w.length + 1), ¬ u <+: w.drop i) :
    (sentenceChecker w).effect u = fun _ => none := by
  funext k
  rcases k with _ | i
  · exact effect_sentenceChecker_none w u
  · cases h : (sentenceChecker w).effect u (some i) with
    | none => rfl
    | some j => exact absurd ((effect_sentenceChecker_some_eq_some_iff w u i j).1 h).1 (hu i)

/-- **The sentence checker accepts exactly the sentence.** -/
theorem sentenceChecker_accepts_iff (u : List T) : (sentenceChecker w).Accepts u ↔ u = w := by
  have key := effect_sentenceChecker_some_eq_some_iff w u 0 (Fin.last _)
  simp only [Fin.val_zero, List.drop_zero, Fin.val_last, zero_add] at key
  change (sentenceChecker w).effect u (some 0) ∈ ({some (Fin.last _)} : Finset _) ↔ u = w
  rw [Finset.mem_singleton, key]
  constructor
  · rintro ⟨hp, hl⟩
    exact hp.eq_of_length hl.symm
  · rintro rfl
    exact ⟨List.prefix_refl _, rfl⟩

end Sentence

/-! ### A prefix -/

section Prefix

variable [DecidableEq T] (u : List T)

/-- **The prefix checker** of `u`: the sentence checker of `u` whose end position absorbs every
token; it accepts at the end position. -/
def prefixChecker : TokenChecker T (Option (Fin (u.length + 1))) where
  start := some 0
  step k t := k.bind fun i =>
    if (i : ℕ) = u.length then some i
    else if h : u[(i : ℕ)]? = some t then
      some ⟨i + 1, by have := (List.getElem?_eq_some_iff.1 h).1; omega⟩
    else none
  accepting := {some (Fin.last _)}

/-- The dead state of the prefix checker absorbs every word. -/
@[simp]
theorem effect_prefixChecker_none (v : List T) : (prefixChecker u).effect v none = none := by
  induction v with
  | nil => rfl
  | cons a v ih => exact ih

/-- The end position of the prefix checker absorbs every word. -/
@[simp]
theorem effect_prefixChecker_last (v : List T) :
    (prefixChecker u).effect v (some (Fin.last _)) = some (Fin.last _) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [effect_cons, Function.comp_apply]
    have : (prefixChecker u).step (some (Fin.last _)) a = some (Fin.last _) := by
      simp [prefixChecker]
    rw [this, ih]

/-- From position `i`, a word reaches the end position of the prefix checker of `u` exactly when it
begins with the rest of `u` after `i`. -/
theorem effect_prefixChecker_eq_last_iff (v : List T) (i : Fin (u.length + 1)) :
    (prefixChecker u).effect v (some i) = some (Fin.last _) ↔ u.drop i <+: v := by
  induction v generalizing i with
  | nil =>
    simp only [effect_nil, id, Option.some.injEq, List.prefix_nil, List.drop_eq_nil_iff]
    constructor
    · rintro rfl; simp
    · intro h; exact Fin.ext (by have := i.2; simp; omega)
  | cons a v ih =>
    rw [effect_cons, Function.comp_apply]
    by_cases hl : (i : ℕ) = u.length
    · have hi : i = Fin.last _ := Fin.ext hl
      subst hi
      simp only [Fin.val_last, List.drop_length, List.nil_prefix, iff_true]
      exact effect_prefixChecker_last u (a :: v)
    · by_cases h : u[(i : ℕ)]? = some a
      · have hi := (List.getElem?_eq_some_iff.1 h).1
        have hstep : (prefixChecker u).step (some i) a = some ⟨i + 1, by omega⟩ := by
          simp [prefixChecker, h, hl]
        rw [hstep, ih, List.drop_eq_getElem_cons hi, List.cons_prefix_cons]
        have ha : u[(i : ℕ)] = a := (List.getElem?_eq_some_iff.1 h).2
        simp [ha]
      · have hstep : (prefixChecker u).step (some i) a = none := by
          simp [prefixChecker, h, hl]
        rw [hstep, effect_prefixChecker_none]
        simp only [reduceCtorEq, false_iff]
        intro hp
        have hi : (i : ℕ) < u.length := by have := i.2; omega
        rw [List.drop_eq_getElem_cons hi, List.cons_prefix_cons] at hp
        exact h (by rw [List.getElem?_eq_getElem hi, hp.1])

/-- From position `i` of the prefix checker of `u`, a word `v` reaches a position `j` only at the
end position or by being spelt by `u` from `i`, to `j = i + |v|`. -/
theorem effect_prefixChecker_eq_some (v : List T) (i j : Fin (u.length + 1))
    (h : (prefixChecker u).effect v (some i) = some j) :
    j = Fin.last _ ∨ (v <+: u.drop i ∧ (j : ℕ) = i + v.length) := by
  induction v generalizing i with
  | nil =>
    refine Or.inr ⟨List.nil_prefix, ?_⟩
    rw [effect_nil, id, Option.some.injEq] at h
    simp [h]
  | cons a v ih =>
    rw [effect_cons, Function.comp_apply] at h
    by_cases hl : (i : ℕ) = u.length
    · have hi : i = Fin.last _ := Fin.ext hl
      subst hi
      have hs : (prefixChecker u).step (some (Fin.last _)) a = some (Fin.last _) := by
        simp [prefixChecker]
      rw [hs, effect_prefixChecker_last, Option.some.injEq] at h
      exact Or.inl h.symm
    · by_cases ha : u[(i : ℕ)]? = some a
      · have hi := (List.getElem?_eq_some_iff.1 ha).1
        have hs : (prefixChecker u).step (some i) a = some ⟨i + 1, by omega⟩ := by
          simp [prefixChecker, ha, hl]
        rw [hs] at h
        rcases ih _ h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨?_, by simp only [List.length_cons] at h2 ⊢; omega⟩
          rw [List.drop_eq_getElem_cons hi, List.cons_prefix_cons]
          exact ⟨(List.getElem?_eq_some_iff.1 ha).2.symm, h1⟩
      · have hs : (prefixChecker u).step (some i) a = none := by
          simp [prefixChecker, ha, hl]
        rw [hs, effect_prefixChecker_none] at h
        exact absurd h (by simp)

/-- **The prefix checker of `u` accepts exactly the words beginning with `u`.** -/
theorem prefixChecker_accepts_iff (v : List T) : (prefixChecker u).Accepts v ↔ u <+: v := by
  change (prefixChecker u).effect v (some 0) ∈ ({some (Fin.last _)} : Finset _) ↔ u <+: v
  rw [Finset.mem_singleton, effect_prefixChecker_eq_last_iff]
  simp

end Prefix

/-! ### A token-length window -/

section Window

/-- **The token-length window checker** `[a, b]`: a counter on tokens saturated at `b + 1`
(states `0, …, b + 1`), starting at `0` and accepting the counts `a, …, b`. -/
def tokenWindowChecker (a b : ℕ) : TokenChecker T (Fin (b + 2)) where
  start := ⟨0, by omega⟩
  step k _ := ⟨min (k + 1) (b + 1), by omega⟩
  accepting := Finset.univ.filter fun k => a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b

/-- The counter of the window checker `[a, b]` adds the length of the word, saturating at `b + 1`.
-/
theorem effect_tokenWindowChecker_val (a b : ℕ) (u : List T) (k : Fin (b + 2)) :
    ((tokenWindowChecker a b).effect u k : ℕ) = min (k + u.length) (b + 1) := by
  induction u generalizing k with
  | nil => simp; omega
  | cons t u ih =>
    rw [effect_cons, Function.comp_apply, ih]
    simp only [tokenWindowChecker, List.length_cons]
    omega

/-- **The window checker `[a, b]` accepts exactly the words of length between `a` and `b`.** -/
theorem tokenWindowChecker_accepts_iff (a b : ℕ) (u : List T) :
    (tokenWindowChecker a b).Accepts u ↔ a ≤ u.length ∧ u.length ≤ b := by
  have h := effect_tokenWindowChecker_val a b u ⟨0, by omega⟩
  simp only [zero_add] at h
  change (tokenWindowChecker a b).effect u ⟨0, _⟩ ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter, h]
  simp only [Finset.mem_univ, true_and]
  omega

end Window

/-! ### Acceptance on a grammar with bodies -/

section Derivations

variable {V : Type} [Fintype V] {G : Skeleton V} (β : G.BodyAssignment T)

/-- **The sentence instance**: a derivation is accepted by the yield automaton of the sentence
checker of `w` exactly when it yields `w`. -/
theorem isAcceptedBy_sentenceChecker_iff [DecidableEq T] (w : List T) {R : V}
    (τ : G.Derivation R) :
    ((sentenceChecker w).yieldAutomaton β).IsAcceptedBy τ ↔ β.yield τ = w := by
  rw [isAcceptedBy_yieldAutomaton_iff_accepts, sentenceChecker_accepts_iff]

/-- **The sentence instance is the string observation**: on a grammar, the
derivations from `s` accepted by the yield automaton of the sentence checker of `w` are exactly
the derivations from `s` yielding `w`. -/
theorem setOf_isAcceptedBy_sentenceChecker_eq_stringObs [DecidableEq T]
    (s : V) (w : List T) :
    {τ : G.Derivation s | ((sentenceChecker w).yieldAutomaton β).IsAcceptedBy τ} =
      β.stringObs s w := by
  ext τ
  rw [Set.mem_ofPred_eq, isAcceptedBy_yieldAutomaton_iff_accepts _ _,
    sentenceChecker_accepts_iff, BodyAssignment.mem_stringObs]

/-- **The prefix instance**: a derivation is accepted by the yield automaton of the prefix checker
of `u` exactly when its yield begins with `u`. -/
theorem isAcceptedBy_prefixChecker_iff [DecidableEq T] (u : List T) {R : V}
    (τ : G.Derivation R) :
    ((prefixChecker u).yieldAutomaton β).IsAcceptedBy τ ↔ u <+: β.yield τ := by
  rw [isAcceptedBy_yieldAutomaton_iff_accepts, prefixChecker_accepts_iff]

/-- **The token-length window instance**: a derivation is accepted by the yield automaton of the
window checker `[a, b]` exactly when its yield has between `a` and `b`
tokens. -/
theorem isAcceptedBy_tokenWindowChecker_iff (a b : ℕ) {R : V} (τ : G.Derivation R) :
    ((tokenWindowChecker (T := T) a b).yieldAutomaton β).IsAcceptedBy τ ↔
      a ≤ (β.yield τ).length ∧ (β.yield τ).length ≤ b := by
  rw [isAcceptedBy_yieldAutomaton_iff_accepts, tokenWindowChecker_accepts_iff]

end Derivations

end TokenChecker

end PricedGrammars
