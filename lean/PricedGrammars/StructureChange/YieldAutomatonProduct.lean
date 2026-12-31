/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.YieldAutomaton

/-!
# The product of two token checkers

Two conditions on the ordered yield of a derivation, each given by a token checker, are tested
together by one token checker: the product, which runs both checkers side by side on the pairs of
their states and accepts when both accept. Its effect on a token word is the pair of the two
effects, so its yield automaton accepts a derivation exactly when both yield automata accept it.

## Main definitions

* `TokenChecker.prod` — the product of two token checkers on the same token type.

## Main results

* `TokenChecker.effect_prod` — the effect of a word on the product is the componentwise map of the
  two effects.
* `TokenChecker.prod_accepts_iff` — the product accepts a word exactly when both checkers do.
* `TokenChecker.evalState_yieldAutomaton_prod` — a derivation evaluates under
  the yield automaton of the product to the componentwise map of the two effects of its yield.
* `TokenChecker.isAcceptedBy_yieldAutomaton_prod_iff` — on every grammar with bodies, a derivation
  is accepted by the yield automaton of the product exactly when it is accepted by both yield
  automata.

## Modeling decisions

* **States are pairs.** The product has the states `K × K'`, the pair of starts as start, the
  componentwise step, and the accepting states `accepting ×ˢ accepting'`; its yield automaton has
  the states `K × K' → K × K'`, of which the effects of yields are the maps `Prod.map f g`.

## Scope

The product of token checkers and its acceptance only. Its relation to the product of the two
yield automata as tree automata (whose states are pairs of maps rather than maps on pairs) is not
stated here, and no charge, share vector or law enters.

## Tags

token checker, product automaton, intersection, ordered yield, yield automaton
-/

@[expose] public section

namespace PricedGrammars

open Skeleton

namespace TokenChecker

variable {T : Type*} {K K' : Type} (𝒟 : TokenChecker T K) (𝒟' : TokenChecker T K')

/-- **The product of two token checkers** on the same tokens: the pairs of states, the pair of
starts, the two steps side by side, and the pairs of accepting states. -/
def prod : TokenChecker T (K × K') where
  start := (𝒟.start, 𝒟'.start)
  step k t := (𝒟.step k.1 t, 𝒟'.step k.2 t)
  accepting := 𝒟.accepting ×ˢ 𝒟'.accepting

/-- The effect of a word on the product is the componentwise map of the two effects. -/
theorem effect_prod (u : List T) :
    (𝒟.prod 𝒟').effect u = Prod.map (𝒟.effect u) (𝒟'.effect u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext k
    rw [effect_cons, Function.comp_apply, ih]
    rfl

/-- **The product accepts a word exactly when both checkers accept it.** -/
theorem prod_accepts_iff (u : List T) :
    (𝒟.prod 𝒟').Accepts u ↔ 𝒟.Accepts u ∧ 𝒟'.Accepts u := by
  change (𝒟.prod 𝒟').effect u (𝒟.start, 𝒟'.start) ∈ 𝒟.accepting ×ˢ 𝒟'.accepting ↔ _
  rw [effect_prod, Prod.map_apply, Finset.mem_product]
  rfl

section Automaton

variable {V : Type} [Fintype V] {G : Skeleton V} [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] (β : G.BodyAssignment T)

/-- A derivation evaluates under the yield automaton of the product to the
componentwise map of the two effects of its yield. -/
theorem evalState_yieldAutomaton_prod {R : V} (τ : G.Derivation R) :
    ((𝒟.prod 𝒟').yieldAutomaton β).evalState τ =
      some (Prod.map (𝒟.effect (β.yield τ)) (𝒟'.effect (β.yield τ))) := by
  rw [evalState_yieldAutomaton _ β τ, effect_prod]

/-- **Acceptance by the product**, on every grammar: a derivation is accepted by the yield
automaton of the product exactly when it is accepted by both yield automata. -/
theorem isAcceptedBy_yieldAutomaton_prod_iff {R : V} (τ : G.Derivation R) :
    ((𝒟.prod 𝒟').yieldAutomaton β).IsAcceptedBy τ ↔
      (𝒟.yieldAutomaton β).IsAcceptedBy τ ∧ (𝒟'.yieldAutomaton β).IsAcceptedBy τ := by
  rw [isAcceptedBy_yieldAutomaton_iff_accepts, isAcceptedBy_yieldAutomaton_iff_accepts,
    isAcceptedBy_yieldAutomaton_iff_accepts, prod_accepts_iff]

end Automaton

end TokenChecker

end PricedGrammars
