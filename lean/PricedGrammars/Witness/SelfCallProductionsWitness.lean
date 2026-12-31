/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.RecursiveMarkovChainWitness

/-!
# The productions of the vertex skeleton of a routine that calls itself twice

The recursive Markov chain `RecursiveMarkovChain.SelfCallWitness.chain pc` of one routine with the
inlet `e`, the outlet `x` and the call vertices `c₁`, `c₂` (the vertices `0, 1, 2, 3` of `Fin 4`):
from `e` the run steps to `c₁` with probability `pc` and to `x` with probability `1 − pc`; `c₁`
calls `e` with return vertex `c₂`, and `c₂` calls `e` with return vertex `x`. This module reads off
its vertex skeleton: at `0 < pc < 1` it is `e → ⟨c₁⟩ | ⟨x⟩`, `c₁ → ⟨e⟩⟨c₂⟩`, `c₂ → ⟨e⟩⟨x⟩`,
`x → ε`. At every `pc ∈ [0, 1]` the production `⟨c₁⟩` of `e` is present exactly when `pc > 0` and
the production `⟨x⟩` exactly when `pc < 1`.

## Main results

* `RecursiveMarkovChain.SelfCallWitness.isVertexStep_iff` — at every `pc ∈ [0, 1]`: the steps of
  the vertex skeleton are `e` to `c₁` (when `0 < pc`), `e` to `x` (when `pc < 1`), and every other
  vertex to itself.
* `RecursiveMarkovChain.SelfCallWitness.vertexSkeleton_productions` — at `0 < pc < 1`: `e` steps
  to `c₁` or `x` and every other vertex to itself, and the references of the productions are
  `⟨v′⟩` at `e`, `⟨e⟩⟨c₂⟩` at `c₁`, `⟨e⟩⟨x⟩` at `c₂` and none at `x`.

## Modeling decisions

* A production of the vertex skeleton at `v` is a vertex `v′` with `IsVertexStep v v′`
  (`RecursiveMarkovChain.vertexSkeleton`); its references are the finitely supported count
  `vertexSkeleton.mult v p`, written as a sum of `Finsupp.single` terms (`⟨e⟩⟨c₂⟩` is
  `single e 1 + single c₂ 1`). The chain's conventions (one routine, the row of every vertex
  being the row of `e`, read only at `e`) are those of
  `RecursiveMarkovChain.SelfCallWitness.chain`.

## Scope

* A witness: the single chain `RecursiveMarkovChain.SelfCallWitness.chain` at each parameter. The
  production table is stated at `0 < pc < 1`; at `pc = 0` or `pc = 1` the entry vertex has one
  production only, which `RecursiveMarkovChain.SelfCallWitness.isVertexStep_iff` records.

## Tags

witness, recursive Markov chain, vertex skeleton, productions
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace SelfCallWitness

variable {pc : ℝ} {h0 : 0 ≤ pc} {h1 : pc ≤ 1}

/-- The steps of the vertex skeleton at every `pc ∈ [0, 1]`: `e` steps to `c₁` when `0 < pc` and to
`x` when `pc < 1`; `c₁`, `c₂` and `x` step to themselves. Here the chain is
`RecursiveMarkovChain.SelfCallWitness.chain pc`. -/
theorem isVertexStep_iff (v w : Fin 4) : (chain pc h0 h1).IsVertexStep v w ↔
    (v = 0 ∧ ((w = 1 ∧ 0 < pc) ∨ (w = 3 ∧ pc < 1))) ∨ (v ≠ 0 ∧ w = v) := by
  unfold IsVertexStep
  fin_cases v <;> fin_cases w <;>
    simp [chain, kindOf, entryRow_apply, ENNReal.ofReal_eq_zero]

/-- **The vertex skeleton of a routine that calls itself twice**: at `0 < pc < 1` it is
`e → ⟨c₁⟩ | ⟨x⟩`, `c₁ → ⟨e⟩⟨c₂⟩`, `c₂ → ⟨e⟩⟨x⟩`, `x → ε`: the steps from each vertex, then the
references of each production. Here the chain is `RecursiveMarkovChain.SelfCallWitness.chain pc`. -/
theorem vertexSkeleton_productions (hp : 0 < pc) (hp1 : pc < 1) :
    (∀ v', (chain pc h0 h1).IsVertexStep 0 v' ↔ v' = 1 ∨ v' = 3) ∧
      (∀ v', (chain pc h0 h1).IsVertexStep 1 v' ↔ v' = 1) ∧
      (∀ v', (chain pc h0 h1).IsVertexStep 2 v' ↔ v' = 2) ∧
      (∀ v', (chain pc h0 h1).IsVertexStep 3 v' ↔ v' = 3) ∧
      (∀ p : (chain pc h0 h1).vertexSkeleton.Production 0,
        (chain pc h0 h1).vertexSkeleton.mult 0 p = Finsupp.single p.1 1) ∧
      (∀ p : (chain pc h0 h1).vertexSkeleton.Production 1,
        (chain pc h0 h1).vertexSkeleton.mult 1 p = Finsupp.single 0 1 + Finsupp.single 2 1) ∧
      (∀ p : (chain pc h0 h1).vertexSkeleton.Production 2,
        (chain pc h0 h1).vertexSkeleton.mult 2 p = Finsupp.single 0 1 + Finsupp.single 3 1) ∧
      ∀ p : (chain pc h0 h1).vertexSkeleton.Production 3,
        (chain pc h0 h1).vertexSkeleton.mult 3 p = 0 := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_,
    fun p => vertexSkeleton_mult_ordinary rfl p, fun p => ?_, fun p => ?_,
    fun p => vertexSkeleton_mult_outlet rfl p⟩
  · rw [isVertexStep_iff]
    simp [hp, hp1]
  · rw [isVertexStep_iff]
    simp
  · rw [isVertexStep_iff]
    simp
  · rw [isVertexStep_iff]
    simp
  · rw [vertexSkeleton_mult_call rfl, callReturnMult_eq_of_mem atMostOneOutlet mem_outlets]
    rfl
  · rw [vertexSkeleton_mult_call rfl, callReturnMult_eq_of_mem atMostOneOutlet mem_outlets]
    rfl

end SelfCallWitness

end RecursiveMarkovChain

end PricedGrammars

end
