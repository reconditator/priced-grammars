/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CounterAutomata
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible

/-!
# The grammar constrained by the height automaton: exact heights and linear solved charges

The height automaton with bound `K` reads the height of a derivation bottom-up, saturating above
`K`, and accepts the heights at most `K`. Its constrained grammar copies every rule `R` once per
state, as `⟨R, i⟩` (the index `i` standing for the height `i + 1`), adds a fresh start with one
production per accepting state, and restricts this product skeleton along the transitions: a copy
keeps only the productions whose child states give back the copy's state and all of whose
referenced copies derive along the transitions, and the copies reached from the fresh start along
those productions survive. This file shows that these surviving copies
are unsaturated, and that at every charge bounded below by `c > 0` and every share vector the
from-zero solves grow at least linearly in the height: every production of a surviving copy
of height `i + 1`, and the fresh start production to the height `i + 1`, has solved charge through
it at least `(i + 1)·c`.

## Main results

* `Skeleton.heightAutomaton_lt_of_reach` — every copy that survives the pruning in the
  constrained grammar is unsaturated.
* `Skeleton.heightAutomaton_prodChargeFun_lower` — the linear lower bound on the solved charges
  through the productions at the from-zero solves, at every charge bounded below by a positive
  number and every share vector.

## Modeling decisions

* **The constrained grammar.** Solved charges are read on the constrained grammar, the
  restriction of the product skeleton with a fresh start along the transitions, preconditioned
  at its fresh start; it is the grammar where admissibility is read.
* **The constraint is not refused.** The constrained grammar is formed only when the constraint
  is not refused (`hs`: some derivation of the start has height at most `K`); every statement is
  made under that hypothesis.

## Scope

Lower bounds only. The exact solved charges, the start row and its limit as `K` grows are not
treated here.

## Tags

tree automaton, height, constrained grammar, solved charge, harmonic mean
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Constrained

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every surviving copy is unsaturated**: in the grammar constrained by the height automaton with
bound `K`, formed when the constraint is not refused (`hs`), a copy `⟨R, i⟩` that survives the
pruning has `i < K`. -/
theorem heightAutomaton_lt_of_reach (s : V) (K : ℕ)
    (hs : ¬ (G.heightAutomaton K).IsConstrainRefused s)
    {y : Option (Σ _ : V, Fin (K + 1))}
    (hy : y ∈ (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
      ((G.heightAutomaton K).constraintKept s) none
      ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs)) :
    ∀ x, y = some x → (x.2 : ℕ) < K := by
  have hy' := (mem_keptReachSet _ _ _).1 hy
  clear hy
  induction hy' with
  | refl => exact fun x h => absurd h (by simp)
  | @step T S hT q hq hm ih =>
    intro x hx
    subst hx
    cases T with
    | none =>
      have hm' : (if some x = some (TreeAutomaton.stateTarget s (show Fin (K + 1) from q))
          then 1 else 0 : ℕ) ≠ 0 := hm
      have hx : x = TreeAutomaton.stateTarget s (show Fin (K + 1) from q) := by
        by_contra hne
        exact hm' (if_neg (fun h => hne (Option.some_injective _ h)))
      subst hx
      exact (mem_heightAutomaton_accepting K q).1 ((mem_keptProductiveMask _ _).1 hq).1
    | some x' =>
      obtain ⟨z, hz⟩ :=
        TreeAutomaton.exists_of_productStart_mult_ne_zero s q (y := some x) hm
      have hx' := ih x' rfl
      have hstep : (G.heightAutomaton K).step x'.1 q.1 q.2 = x'.2 :=
        (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 hq).1).2
      have hlt := heightAutomaton_step_lt hstep hx' z
      rw [Option.some_injective _ hz]
      exact lt_trans hlt hx'

/-- **The solved charges grow at least linearly in the height.** On the grammar constrained by the
height automaton with a bound `K`, preconditioned at the fresh start, at every charge `γ'` bounded
below by `c > 0` and every share vector `m'`: at the from-zero solves `Γ̄ = chargedLfp γ' m'`, every
production of a surviving copy `⟨R, i⟩` (height `i + 1`) has solved charge through it at least
`(i + 1)·c`, and so has every fresh start production to the accepting index `i`. Here the constraint
is not refused. -/
theorem heightAutomaton_prodChargeFun_lower (s : V) (K : ℕ)
    (hs : ¬ (G.heightAutomaton K).IsConstrainRefused s)
    (γ' : ((G.heightAutomaton K).constrainedGrammar s hs).ProdFun)
    (c : ℝ) (hc : 0 < c) (hγ : ∀ x e, c ≤ γ' x e)
    (m' : ((G.heightAutomaton K).constrainedGrammar s hs).ProdFun)
    (hm :
      ((G.heightAutomaton K).constrainedGrammar s hs).IsShareVector m') :
    (∀ (R : V) (i : Fin (K + 1))
      (h : some ⟨R, i⟩ ∈ (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
          ((G.heightAutomaton K).constraintKept s) none
          ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs))
      (e : ((G.heightAutomaton K).constrainedGrammar s hs).Production
        ⟨some ⟨R, i⟩, h⟩),
      (((i : ℕ) : ℝ) + 1) * c ≤
        ((G.heightAutomaton K).constrainedGrammar s hs).prodChargeFun γ'
          (((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp
            γ' m') ⟨some ⟨R, i⟩, h⟩ e) ∧
    ∀ (h : none ∈ (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
        ((G.heightAutomaton K).constraintKept s) none
        ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs))
      (e : ((G.heightAutomaton K).constrainedGrammar s hs).Production ⟨none,
          h⟩),
      ((((show Fin (K + 1) from e.1) : ℕ) : ℝ) + 1) * c ≤
        ((G.heightAutomaton K).constrainedGrammar s hs).prodChargeFun γ'
          (((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp
            γ' m') ⟨none, h⟩ e := by
  obtain ⟨⟨-, hprod⟩, -⟩ := ((G.heightAutomaton K).constrained_admissible s).2 hs
  have hpos : ((G.heightAutomaton K).constrainedGrammar s hs).IsPositiveCharge γ' :=
    fun x e => lt_of_lt_of_le hc (hγ x e)
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hpos hm.1 hprod
  have floor : ∀ y (L : ℝ), 0 < L →
      (∀ e, L ≤ ((G.heightAutomaton K).constrainedGrammar s hs).prodChargeFun
        γ' (((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp
          γ' m') y e) →
      L ≤ ((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp
        γ' m' y :=
    fun y L hL h => (hfix.2 y) ▸ le_chargedPhiAtShares_of_le_prodCharge hm hL h
  have child := fun y e S (hS : _ ≠ 0) =>
    add_le_prodChargeFun_of_mult_ne_zero (γ := γ')
      (Γ := ((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp γ' m') hfix.1 (R := y)
      (p := e) (S := S) hS
  have key : ∀ j : ℕ, ∀ (R : V) (i : Fin (K + 1)), (i : ℕ) = j →
      ∀ (h : some ⟨R, i⟩ ∈ (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
          ((G.heightAutomaton K).constraintKept s) none
          ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs))
        (e : ((G.heightAutomaton K).constrainedGrammar s hs).Production
          ⟨some ⟨R, i⟩, h⟩),
        ((j : ℝ) + 1) * c ≤
          ((G.heightAutomaton K).constrainedGrammar s hs).prodChargeFun γ'
            (((G.heightAutomaton K).constrainedGrammar s hs).chargedLfp
              γ' m') ⟨some ⟨R, i⟩, h⟩ e := by
    intro j
    induction j with
    | zero =>
      intro R i _ h e
      have h1 := hγ ⟨some ⟨R, i⟩, h⟩ e
      have h2 := charge_le_prodChargeFun_of_nonneg (γ := γ') hfix.1 (R := ⟨some ⟨R, i⟩, h⟩) e
      push_cast
      linarith
    | succ j ih =>
      intro R i hi h e
      have hiK : (i : ℕ) < K :=
        heightAutomaton_lt_of_reach s K hs h ⟨R, i⟩ rfl
      have hstep : (G.heightAutomaton K).step R e.1.1 e.1.2 = i :=
        (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 e.2).1).2
      obtain ⟨z, hz⟩ := exists_heightAutomaton_step_eq hstep hiK hi
      have hm0 := TreeAutomaton.productStart_mult_ne_zero s e.1 z
      have hS : some ⟨z.1, e.1.2 z⟩ ∈ (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
          ((G.heightAutomaton K).constraintKept s) none
          ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs) :=
        (mem_keptReachSet _ _ _).2 (((mem_keptReachSet _ _ _).1 h).step e.1 e.2 hm0)
      have hW0 := floor ⟨_, hS⟩ (((j : ℝ) + 1) * c) (by positivity) fun e' => ih z.1 _ hz hS e'
      have h1 := child ⟨some ⟨R, i⟩, h⟩ e ⟨_, hS⟩ hm0
      have h2 := hγ ⟨some ⟨R, i⟩, h⟩ e
      push_cast
      linarith
  refine ⟨fun R i h e => key _ R i rfl h e, fun h e => ?_⟩
  have hm0 : (TreeAutomaton.productStart G (Fin (K + 1)) s).mult none e.1
      (some (TreeAutomaton.stateTarget s e.1)) ≠ 0 := by
    change (if _ = _ then 1 else 0 : ℕ) ≠ 0
    split_ifs with hx
    · exact one_ne_zero
    · exact absurd rfl hx
  have hS : some (TreeAutomaton.stateTarget s e.1) ∈
      (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
        ((G.heightAutomaton K).constraintKept s) none
        ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs) :=
    (mem_keptReachSet _ _ _).2 (((mem_keptReachSet _ _ _).1 h).step e.1 e.2 hm0)
  have hW0 := floor ⟨_, hS⟩ _ (by positivity) fun e' => key _ s _ rfl hS e'
  have h1 := child ⟨none, h⟩ e ⟨_, hS⟩ hm0
  have h2 := hγ ⟨none, h⟩ e
  linarith

end Constrained

end Skeleton

end PricedGrammars
