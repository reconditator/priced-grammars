/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Reduce
public import PricedGrammars.Witness.CountableHaltingChainWitness
import PricedGrammars.Classical.Computability.HaltingReduction
import PricedGrammars.Classical.Computability.SemicomputableFiniteness
import PricedGrammars.Witness.CountableComputablePresentationWitness

/-!
# On the code chains, the gate at one rule is as hard as the halting problem

The code chain of a code `c` at the input `n` has the rules `R_k`; `R_k → ⟨R_{k+1}⟩` before `c`
halts on `n` within `k` steps, and `R_k → a` after. Every rule is productive exactly when `c` halts
on `n`, and at the unit charge and share one its least fixed point is infinite exactly when `c` does
not halt. Read over the codes, both questions are as hard as the halting problem under many-one
reductions: every recursively enumerable predicate reduces to "`R_k` of the code chain is
productive", and every predicate with a recursively enumerable complement reduces to "the least
fixed point at `R_k` is infinite".

## Main results

* `ComputablePresentationWitness.manyOneReducible_isProductive_codeChain`: for every input `n`
  and every rule `R_k`, every recursively enumerable predicate many-one reduces to "`R_k` of the
  code chain of `c` at `n` is productive". With the membership
  `ComputablePresentation.rePred_isProductive` (here through
  `HaltingChainWitness.codeChain_gate_undecidable`), the gate at one rule is as hard as the
  halting problem.
* `ComputablePresentationWitness.manyOneReducible_chargedLfp_codeChain_eq_top`: at the unit
  charge and share one, the complement of every recursively enumerable predicate many-one
  reduces to "the least fixed point at `R_k` is `∞`".
* `ComputablePresentationWitness.rePred_chargedLfp_codeChain_ne_top`: the membership half, "the
  least fixed point at `R_k` is finite" is recursively enumerable over the codes, read off the
  computability of the least fixed point over the code chains
  (`ComputablePresentationWitness.isComputable_chargedLfp_codeChain`).

## Modeling decisions

* The grammars are the code chains `HaltingChainWitness.codeChain c n`, indexed by the codes
  `c` of `Nat.Partrec.Code`; the reduction is Mathlib's `ManyOneReducible`, a computable map from
  the predicate's coded type to the codes.
* The least fixed point is `chargedLfp` at the unit charge `unitCharge` and the share `1` on
  every production; at a rule of a code that never halts it is `∞`, so the rule carries no
  solved charge (a solved charge is finite at every rule).
* The reductions go through `REPred.manyOneReducible_eval_dom` and its complement form, then through
  the readings of productivity and of the least fixed point on the code chain as halting.

## Scope

* Statements on the code chains, a witness family
  (`CountableSkeleton.ComputablePresentationWitness.manyOneReducible_isProductive_codeChain`,
  `CountableSkeleton.ComputablePresentationWitness.manyOneReducible_chargedLfp_codeChain_eq_top`,
  `CountableSkeleton.ComputablePresentationWitness.rePred_chargedLfp_codeChain_ne_top`); nothing
  here says that every grammar is hard.
* "As hard as the halting problem" is stated as a many-one reduction together with membership;
  the levels, and complete at a level, are in
  `PricedGrammars.Classical.Computability.ArithmeticalHierarchy`, and those of this chain in
  `PricedGrammars.Witness.CountableHaltingLevelWitness`.
* The reading of the least fixed point is at the unit charge and share one only.

## Tags

witness, countable skeleton, code chain, halting problem
-/

@[expose] public section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness

/-- **The gate at one rule is as hard as the halting problem**: on the code chains at any input
`n`, every recursively enumerable predicate many-one reduces to "`R_k` is productive". -/
theorem manyOneReducible_isProductive_codeChain {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) (n k : ℕ) :
    ManyOneReducible p fun c : Code ↦ (codeChain c n).IsProductive k := by
  rw [isProductive_codeChain_eq n k]
  exact hp.manyOneReducible_eval_dom n

/-- **An infinite least fixed point at one rule is as hard as the complement of the halting
problem**: on the code chains at any input `n`, at the unit charge and share one, the complement
of every recursively enumerable predicate many-one reduces to "the least fixed point at `R_k` is
`∞`". -/
theorem manyOneReducible_chargedLfp_codeChain_eq_top {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : REPred p) (n k : ℕ) :
    ManyOneReducible (fun a ↦ ¬ p a) fun c : Code ↦
      (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k = ⊤ := by
  obtain ⟨f, hf, hfp⟩ := hp.manyOneReducible_not_eval_dom n
  exact ⟨f, hf, fun a ↦ (hfp a).trans (chargedLfp_codeChain_eq_top_iff (f a) n k).symm⟩

/-- **A finite least fixed point at one rule is semi-decidable** over the code chains at any
input `n`, at the unit charge and share one: the least fixed point is computable over the codes
and the rules, and the finite values of an upper semicomputable family form a recursively
enumerable set. -/
theorem rePred_chargedLfp_codeChain_ne_top (n k : ℕ) :
    REPred fun c : Code ↦
      (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k ≠ ⊤ :=
  ((isComputable_chargedLfp_codeChain n).2.comp
    (Computable.id.pair (Computable.const k))).rePred_ne_top

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
