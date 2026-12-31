/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.DFA
public import PricedGrammars.StructureChange.GrammarOps

/-!
# The yield automaton of a token checker

A grammar carrying production bodies reads every complete derivation as a token word, its ordered
yield (`Skeleton.BodyAssignment.yield`). A condition on that word given by a deterministic
finite automaton on the tokens — a *token checker* — is a condition a deterministic bottom-up tree
automaton over the productions can test: the state of a subtree is "what its yield does to the
checker", the map sending each checker state to the state reached after reading the yield. At a
node expanded by `p` that map is the composition, along the body of `p`, of one checker step per
token and of the children's maps at the references. This file builds that tree automaton, the *yield
automaton*, and proves that it evaluates every derivation to the effect of its yield,
so that it accepts exactly the derivations whose yield the checker accepts.

## Main definitions

* `TokenChecker T K` — a deterministic finite automaton on the token type `T` with states `K`.
* `TokenChecker.effect` — the effect of a token word: the map `K → K` running the checker over it.
* `TokenChecker.Accepts` — the checker accepts a word from its start.
* `TokenChecker.toDFA` — the checker as a `DFA` of Mathlib.
* `TokenChecker.itemEffect`, `TokenChecker.bodyEffect` — the effect of one body position and of a
  whole body, given an effect for every reference.
* `TokenChecker.yieldAutomaton` — the yield automaton: states `K → K`, the transition at `p` the
  body effect of `p`, accepting the maps sending the start into the accepting states.
* `TokenChecker.reachableEffects` — the reachable effects: the effects of the yields of the
  derivations of the grammar.

## Main results

* `TokenChecker.effect_nil`, `TokenChecker.effect_cons`, `TokenChecker.effect_append` — the empty
  word has the identity effect, and the effect of a concatenation is the composition of the
  effects (the first word acting first).
* `TokenChecker.bodyEffect_effect_fill` — the body effect at the children's word effects is the
  effect of the filled body.
* `TokenChecker.evalState_yieldAutomaton_eq_some_iff` — a derivation from any rule has the state `f`
  under the yield automaton exactly when `f` is the effect of its yield;
  `TokenChecker.evalState_yieldAutomaton` — every derivation has the effect of its yield as its
  state.
* `TokenChecker.isAcceptedBy_yieldAutomaton_iff_accepts` — a derivation is accepted exactly when
  the checker accepts its yield; `TokenChecker.setOf_isAcceptedBy_yieldAutomaton` — so the
  accepted derivations from a rule are those whose yield the checker accepts.
* `TokenChecker.accepts_iff_mem_toDFA_accepts`, `TokenChecker.isRegular_toDFA_accepts`,
  `TokenChecker.exists_tokenChecker_of_isRegular`, `TokenChecker.isRegular_iff_exists_tokenChecker`
  — the languages of token checkers on a finite state type are exactly the regular languages: a
  language of token words is regular exactly when some token checker on a finite state type with
  decidable equality accepts exactly it.
* `TokenChecker.mem_reachableEffects_iff_evalState` — on a grammar the reachable
  effects are the states the yield automaton gives the derivations.

## Modeling decisions

* **The checker is data on its own states.** `TokenChecker T K` carries a start, a step `K → T → K`
  and a finite set of accepting states; finiteness and decidable equality of `K` are instance
  arguments, asked only where the yield automaton needs a finite state type `K → K`
  (`Fintype (K → K)` comes from `[Fintype K] [DecidableEq K]`) and where a language is said to be
  regular. The state type lives in `Type`, as the tree automata of the library require.
* **Effects compose in reading order.** `effect u k` runs the checker over `u` from `k`
  (Mathlib's `DFA.evalFrom`); `effect (u ++ v) = effect v ∘ effect u`.
* **The body effect is structural over the body's positions**: the positions are folded right to
  left, a token contributing one checker step, a reference `⟨S, i⟩` the supplied effect of that
  reference. Since `Skeleton.Body.fill` reads the same positions left to right, the body effect at
  the children's word effects is the effect of the filled word; nothing here depends on the order
  constraint on references in `Skeleton.Body`.
* **Every derivation has a state.** The evaluation is stated for every derivation of the grammar.
* **Reachable effects** are the effects of the yields of all derivations from all rules; on a
  grammar they are the states reached.

## Scope

Definitions and their evaluation on derivations only: no charge, share vector or law enters.
The size of the reachable effects for particular checkers is not bounded here, and none of the
operations of the constrained grammar (refusal, the conditional share vector, the conditional
law, the cost of conditioning, the product with another automaton) is restated for the yield
automaton: they apply to it as to any tree automaton, but no statement here says so. The
concrete checkers — one sentence, a prefix, a token-length window — are in
`PricedGrammars.StructureChange.YieldAutomatonInstances`.

## Tags

token checker, deterministic finite automaton, ordered yield, tree automaton, regular language
-/

@[expose] public section

namespace PricedGrammars

open Skeleton

/-- **A token checker**: a deterministic finite automaton on the token type `T` with states `K` —
a start state, a step reading one token, and the accepting states. -/
structure TokenChecker (T : Type*) (K : Type) where
  /-- The start state. -/
  start : K
  /-- The state after reading one token. -/
  step : K → T → K
  /-- The accepting states. -/
  accepting : Finset K

namespace TokenChecker

variable {T : Type*} {K : Type} (𝒟 : TokenChecker T K)

/-! ### The effect of a token word -/

/-- **The effect of a token word** `u` on the checker: the map sending each state `k` to the state
reached by reading `u` from `k`. -/
def effect (u : List T) : K → K :=
  fun k => u.foldl 𝒟.step k

/-- **The effect of the empty word** on the checker is the identity. -/
@[simp]
theorem effect_nil : 𝒟.effect [] = id := rfl

/-- **The effect of a word with a first token**: the checker's step at the token, followed by the
effect of the rest of the word. -/
@[simp]
theorem effect_cons (a : T) (u : List T) :
    𝒟.effect (a :: u) = 𝒟.effect u ∘ fun k => 𝒟.step k a := rfl

/-- The effect of a concatenation is the composition of the effects, the first word acting
first. -/
theorem effect_append (u v : List T) : 𝒟.effect (u ++ v) = 𝒟.effect v ∘ 𝒟.effect u := by
  funext k
  simp [effect, List.foldl_append]

/-- The checker **accepts** a token word when reading it from the start ends in an accepting
state. -/
def Accepts (u : List T) : Prop :=
  𝒟.effect u 𝒟.start ∈ 𝒟.accepting

/-- Acceptance of a word by a checker whose states have decidable equality is decidable. -/
instance decidableAccepts [DecidableEq K] (u : List T) : Decidable (𝒟.Accepts u) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- **The checker as a Mathlib `DFA`**, with the same start, step and accepting states. -/
def toDFA : DFA T K where
  step := 𝒟.step
  start := 𝒟.start
  accept := ↑𝒟.accepting

theorem effect_apply_eq_evalFrom (u : List T) (k : K) : 𝒟.effect u k = 𝒟.toDFA.evalFrom k u :=
  rfl

/-- **Acceptance is that of the `DFA`**: the checker accepts a token word exactly when the word is
in the language of the checker read as a Mathlib `DFA`. -/
theorem accepts_iff_mem_toDFA_accepts (u : List T) : 𝒟.Accepts u ↔ u ∈ 𝒟.toDFA.accepts :=
  Iff.rfl

/-- The language of a checker on a finite state type is regular. -/
theorem isRegular_toDFA_accepts [Finite K] : 𝒟.toDFA.accepts.IsRegular :=
  ⟨K, Fintype.ofFinite K, 𝒟.toDFA, rfl⟩

/-- **Every regular language is the language of a token checker** on a finite state type with
decidable equality. -/
theorem exists_tokenChecker_of_isRegular {L : Language T} (hL : L.IsRegular) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (𝒟 : TokenChecker T K),
      ∀ u, 𝒟.Accepts u ↔ u ∈ L := by
  classical
  obtain ⟨σ, hσ, M, rfl⟩ := hL
  refine ⟨σ, hσ, inferInstance, ⟨M.start, M.step, Finset.univ.filter (· ∈ M.accept)⟩, ?_⟩
  intro u
  simp [Accepts, effect, DFA.mem_accepts, DFA.eval, DFA.evalFrom]

/-- **The regular languages are the checkers' languages**: a language of token words is regular
exactly when some token checker on a finite state type with decidable equality accepts exactly
its words. -/
theorem isRegular_iff_exists_tokenChecker (L : Language T) :
    L.IsRegular ↔
      ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (𝒟 : TokenChecker T K),
        ∀ u, 𝒟.Accepts u ↔ u ∈ L := by
  refine ⟨exists_tokenChecker_of_isRegular, ?_⟩
  rintro ⟨K, _, _, 𝒟, h⟩
  have hL : L = 𝒟.toDFA.accepts :=
    Set.ext fun u => (h u).symm.trans (𝒟.accepts_iff_mem_toDFA_accepts u)
  rw [hL]
  exact 𝒟.isRegular_toDFA_accepts

/-! ### The effect of a body -/

section Body

variable {V : Type*} [Fintype V] {G : Skeleton V} {R : V} {p : G.Production R}

/-- **The effect of one body position**, given an effect `c x` for every reference `x`: one
checker step for a token, the reference's effect for a reference. -/
def itemEffect (c : (Σ S : V, Fin (G.mult R p S)) → K → K) : G.BodyItem T p → K → K
  | .token a => fun k => 𝒟.step k a
  | .ref x => c x

/-- **The effect of a body**, given an effect `c x` for every reference `x`: the composition of
the effects of its positions in reading order. -/
def bodyEffect (b : G.Body T p) (c : (Σ S : V, Fin (G.mult R p S)) → K → K) : K → K :=
  b.items.foldr (fun it f => f ∘ 𝒟.itemEffect c it) id

/-- The effect of a filled body: the body effect at the effects of the children's words is the
effect of the word obtained by filling the body with them. -/
theorem bodyEffect_effect_fill (b : G.Body T p) (g : ∀ S, Fin (G.mult R p S) → List T) :
    𝒟.bodyEffect b (fun x => 𝒟.effect (g x.1 x.2)) = 𝒟.effect (b.fill g) := by
  rw [bodyEffect, Body.fill]
  induction b.items with
  | nil => rfl
  | cons it rest ih =>
    rw [List.foldr_cons, ih, List.flatMap_cons, effect_append]
    cases it <;> rfl

end Body

/-! ### The yield automaton -/

section Automaton

variable {V : Type} [Fintype V] {G : Skeleton V} [Fintype K] [DecidableEq K]

/-- **The yield automaton** of the checker on a grammar with bodies `β`: its states are the maps
`K → K` ("what my yield does to the checker"), its transition at a production `p` is the effect
of the body of `p` with the children's states at the references, and it accepts the maps sending the
start into an accepting state. -/
def yieldAutomaton (β : G.BodyAssignment T) : G.TreeAutomaton (K → K) where
  step _ p c := 𝒟.bodyEffect (β.body p) c
  accepting := Finset.univ.filter fun f => f 𝒟.start ∈ 𝒟.accepting

variable (β : G.BodyAssignment T)

theorem yieldAutomaton_step (R : V) (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => K → K) p) :
    (𝒟.yieldAutomaton β).step R p c = 𝒟.bodyEffect (β.body p) c := rfl

@[simp]
theorem mem_yieldAutomaton_accepting (f : K → K) :
    f ∈ (𝒟.yieldAutomaton β).accepting ↔ f 𝒟.start ∈ 𝒟.accepting := by
  simp [yieldAutomaton]

/-- **Every derivation's state under the yield automaton** is the effect of its yield. -/
theorem evalState_yieldAutomaton {R : V} (τ : G.Derivation R) :
    (𝒟.yieldAutomaton β).evalState τ = some (𝒟.effect (β.yield τ)) := by
  induction τ with
  | @node R p ch ih =>
    have hch : ∀ x : Σ S, Fin (G.mult R p S),
        (𝒟.yieldAutomaton β).evalState (ch x.1 x.2) = some (𝒟.effect (β.yield (ch x.1 x.2))) :=
      fun x => ih x.1 x.2
    have hs : ∀ x : Σ S, Fin (G.mult R p S),
        ((𝒟.yieldAutomaton β).evalState (ch x.1 x.2)).isSome := fun x => by rw [hch x]; rfl
    simp only [TreeAutomaton.evalState, dif_pos hs, BodyAssignment.yield]
    congr 1
    rw [yieldAutomaton_step, ← bodyEffect_effect_fill]
    congr 1
    funext x
    simp [hch x]

/-- **The state of a derivation** under the yield automaton: a derivation from any rule has the
state `f` exactly when `f` is the effect of its yield. -/
theorem evalState_yieldAutomaton_eq_some_iff {R : V} (τ : G.Derivation R) (f : K → K) :
    (𝒟.yieldAutomaton β).evalState τ = some f ↔ f = 𝒟.effect (β.yield τ) := by
  constructor
  · intro h
    rw [𝒟.evalState_yieldAutomaton β τ] at h
    exact (Option.some_injective _ h).symm
  · rintro rfl
    exact 𝒟.evalState_yieldAutomaton β τ

/-- **Acceptance by the yield automaton**: a derivation is accepted exactly when the checker
accepts its yield. -/
theorem isAcceptedBy_yieldAutomaton_iff_accepts {R : V} (τ : G.Derivation R) :
    (𝒟.yieldAutomaton β).IsAcceptedBy τ ↔ 𝒟.Accepts (β.yield τ) := by
  constructor
  · rintro ⟨f, hf, he⟩
    obtain rfl := (𝒟.evalState_yieldAutomaton_eq_some_iff β τ f).1 he
    exact (𝒟.mem_yieldAutomaton_accepting β _).1 hf
  · intro ha
    exact ⟨_, (𝒟.mem_yieldAutomaton_accepting β _).2 ha, 𝒟.evalState_yieldAutomaton β τ⟩


end Automaton

/-! ### Reachable effects -/

section Live

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The reachable effects** of the yield automaton: the effects on the checker of the yields of
the derivations of the grammar, from every rule. -/
def reachableEffects (β : G.BodyAssignment T) : Set (K → K) :=
  Set.range fun τ : Σ R : V, G.Derivation R => 𝒟.effect (β.yield τ.2)

theorem mem_reachableEffects_iff (β : G.BodyAssignment T) (f : K → K) :
    f ∈ 𝒟.reachableEffects β ↔ ∃ (R : V) (τ : G.Derivation R), 𝒟.effect (β.yield τ) = f := by
  simp [reachableEffects]

end Live

/-- **On a grammar the reachable effects are the states reached**: a map is a reachable
effect exactly when some derivation from some rule evaluates to it under the yield automaton. -/
theorem mem_reachableEffects_iff_evalState {V : Type} [Fintype V] {G : Skeleton V}
    [Fintype K] [DecidableEq K] (β : G.BodyAssignment T) (f : K → K) :
    f ∈ 𝒟.reachableEffects β ↔
      ∃ (R : V) (τ : G.Derivation R), (𝒟.yieldAutomaton β).evalState τ = some f := by
  simp only [mem_reachableEffects_iff, 𝒟.evalState_yieldAutomaton β, Option.some.injEq]

/-- On a grammar, the derivations from `s` accepted by the yield automaton are those
whose yield the checker accepts. -/
theorem setOf_isAcceptedBy_yieldAutomaton {V : Type} [Fintype V] {G : Skeleton V} {K : Type}
    [Fintype K] [DecidableEq K]
    (𝒟 : TokenChecker T K) (β : G.BodyAssignment T) (s : V) :
    {τ : G.Derivation s | (𝒟.yieldAutomaton β).IsAcceptedBy τ} =
      {τ | 𝒟.Accepts (β.yield τ)} :=
  Set.ext fun τ => 𝒟.isAcceptedBy_yieldAutomaton_iff_accepts β τ

end TokenChecker

end PricedGrammars
