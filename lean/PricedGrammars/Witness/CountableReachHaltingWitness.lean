/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Reduce
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Witness.CountableHaltingChainWitness
import PricedGrammars.Classical.Computability.HaltingReduction
import PricedGrammars.Countable.ComputableReach

/-!
# On the target chains, which rules the start reaches is as hard as the halting problem

The target chain of a code `c` at the input `n` has the rules `R_0, R_1, …`: `R_0 → a`, and
`R_{k+1} → a | ⟨R_{k+2}⟩` before `c` halts on `n` within `k` steps, `R_{k+1} → a | ⟨R_0⟩` after.
Every rule has the terminal production, so the skeleton is productive, and the family is
computably presented over the codes. The start `R_1` reaches `R_0` exactly when `c` halts on
`n`. Read over the codes, "`R_1` reaches `R_0`" is semi-decidable and as hard as the halting
problem under many-one reductions, and "`R_1` does not reach `R_0`" is not semi-decidable.

Since `R_0` is a rule of the preconditioned skeleton at `R_1` exactly when `R_1` reaches it, this
says what preconditioning is on a computably presented family: the rows of the rules it keeps
are the presented rows (`CountableSkeleton.mapDomain_precondition_mult`), but the set of rules
it keeps is not decidable uniformly in the parameter, and whether it removes `R_0` is not even
semi-decidable.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ReachHaltingWitness`.

* `targetRefLists` — the reference lists of the rules of the target chain.
* `targetChain` — the target chain of a code at an input.
* `targetChainComputablePresentation` — its computable presentation over the codes.

## Main results

* `reach_targetChain_iff`: `R_1` reaches `R_0` in the target chain of `c` at `n` exactly when
  `c` halts on `n`.
* `productive_targetChain`: every target chain is productive.
* `manyOneReducible_reach_targetChain`: every recursively enumerable predicate many-one reduces
  to "`R_1` reaches `R_0`", and `rePred_reach_targetChain`: that predicate is recursively
  enumerable, read off `CountableSkeleton.ComputablePresentation.rePred_reach`.
* `not_computablePred_mem_reachSet_targetChain`: membership of a rule in the rule set of the
  preconditioned skeleton at `R_1` is not a computable predicate of the code and the rule.
* `not_rePred_not_reach_targetChain`: "`R_1` does not reach `R_0`", the removal of `R_0` by
  preconditioning, is not a recursively enumerable predicate of the code.

## Modeling decisions

* The target chain is built on the rules `ℕ`, `R_k` being `k`, with productions the positions of
  the rule's list of reference lists, position `0` the terminal production; the presentation is
  the identity on positions.
* Halting within `k` steps is the library's `HaltingChainWitness.halted`, Mathlib's bounded
  evaluation `Nat.Partrec.Code.evaln`; the halting problem and many-one reductions are Mathlib's.
* The preconditioned skeleton at `s` has the rule type `{R // Reach s R}`, whose members are the
  rules of `reachSet s`; the statements on preconditioning are stated through `reachSet`.

## Scope

* Statements on the target chains, a witness family indexed by the codes: they show that the
  reach is not decidable uniformly over a computably presented family
  (`CountableSkeleton.ReachHaltingWitness.not_computablePred_mem_reachSet_targetChain`), not that
  every family is hard. The statements are uniform in the parameter; a single computably presented
  skeleton with an undecidable reach is not built here.
* "As hard as the halting problem" is a many-one reduction together with membership; the levels,
  and that of reach on this chain, are in `PricedGrammars.Witness.CountableHaltingLevelWitness`.
* No charge or share enters: the statements are on the skeletons alone.

## Tags

witness, countable skeleton, reachability, halting problem
-/

@[expose] public section

noncomputable section

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ReachHaltingWitness

open HaltingChainWitness

/-- **The reference lists of the target chain** of `c` at `n`: `R_0` has the terminal production
only; `R_{k+1}` has the terminal production and one production referencing `R_{k+2}` before `c`
halts on `n` within `k` steps, `R_0` after. -/
def targetRefLists (c : Code) (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => [[], [bif halted c n k then 0 else k + 2]]

/-- Every rule of the target chain has a production. -/
theorem length_targetRefLists_pos (c : Code) (n R : ℕ) : 0 < (targetRefLists c n R).length := by
  cases R <;> simp [targetRefLists]

/-- **The target chain** of a code `c` at the input `n`: `R_0 → a`, and
`R_{k+1} → a | ⟨R_{k+2}⟩` before `c` halts on `n` within `k` steps, `R_{k+1} → a | ⟨R_0⟩`
after. -/
def targetChain (c : Code) (n : ℕ) : CountableSkeleton ℕ where
  Production R := Fin (targetRefLists c n R).length
  countable _ := inferInstance
  nonempty R := ⟨⟨0, length_targetRefLists_pos c n R⟩⟩
  mult R p := (((targetRefLists c n R).get p).map fun S ↦ Finsupp.single S 1).sum

/-- The reference lists of the target chain are primitive recursive in the code and the rule. -/
theorem primrec_targetRefLists (n : ℕ) :
    Primrec fun q : Code × ℕ ↦ targetRefLists q.1 n q.2 := by
  have hh : Primrec₂ fun (q : Code × ℕ) (k : ℕ) ↦
      [([] : List ℕ), [bif halted q.1 n k then 0 else k + 2]] :=
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.const n))))
        (Primrec.const 0) (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))
        (Primrec.const [])) (Primrec.const []))).to₂
  refine (Primrec.nat_casesOn Primrec.snd (Primrec.const [[]]) hh).of_eq fun q ↦ ?_
  cases q.2 <;> rfl

/-- **The computable presentation of the target chains** at input `n`, over the codes: the list
of reference lists of a rule is `targetRefLists`, and the productions are its positions. -/
def targetChainComputablePresentation (n : ℕ) :
    ComputablePresentation fun c : Code ↦ targetChain c n where
  refLists c R := targetRefLists c n R
  computable_rows := (primrec_targetRefLists n).to_comp.to₂
  prodEquiv _ _ := Equiv.refl _
  mult_eq _ _ _ := rfl

/-- **Every target chain is productive**: every rule has the terminal production. -/
theorem productive_targetChain (c : Code) (n : ℕ) : (targetChain c n).Productive := by
  intro R
  refine (targetChain c n).isProductive_of_mem_prodStage (k := 1)
    ⟨⟨0, length_targetRefLists_pos c n R⟩, fun S hS ↦ absurd ?_ hS⟩
  cases R <;> rfl

/-- In the target chain, a rule references `R_0` only when `c` halts on `n` within some number `k`
of steps. -/
theorem halted_of_refs_zero {c : Code} {n R : ℕ} (h : (targetChain c n).Refs R 0) :
    ∃ k, halted c n k = true := by
  rw [(targetChainComputablePresentation n).refs_iff_mem_flatten] at h
  cases R with
  | zero => simp [targetChainComputablePresentation, targetRefLists] at h
  | succ k =>
    refine ⟨k, ?_⟩
    simp only [targetChainComputablePresentation, targetRefLists, List.flatten_cons,
      List.flatten_nil, List.nil_append, List.append_nil, List.mem_singleton] at h
    cases hk : halted c n k
    · simp [hk] at h
    · rfl

/-- **The start `R_1` reaches `R_0` exactly when the code halts**: in the target chain of `c` at
`n`, `R_1` reaches `R_0` if and only if `c` halts on `n`. -/
theorem reach_targetChain_iff (c : Code) (n : ℕ) :
    (targetChain c n).Reach 1 0 ↔ (c.eval n).Dom := by
  have hrefs : ∀ {R S : ℕ}, S ∈ (targetRefLists c n R).flatten → (targetChain c n).Refs R S :=
    fun h ↦ ((targetChainComputablePresentation n).refs_iff_mem_flatten c _ _).2 h
  rw [← exists_halted_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨T, -, hT⟩
    · exact absurd h (by decide)
    · exact halted_of_refs_zero hT
  · intro h
    classical
    have hstep : ∀ j, (∀ i < j, halted c n i = false) → (targetChain c n).Reach 1 (j + 1) := by
      intro j
      induction j with
      | zero => exact fun _ ↦ Relation.ReflTransGen.refl
      | succ j ih =>
        intro hj
        refine (ih fun i hi ↦ hj i (Nat.lt_succ_of_lt hi)).tail (hrefs ?_)
        simp [targetRefLists, hj j (Nat.lt_succ_self j)]
    refine (hstep (Nat.find h) fun i hi ↦ ?_).tail (hrefs ?_)
    · simpa using Nat.find_min h hi
    · simp [targetRefLists, Nat.find_spec h]

/-- On the target chains at the input `n`, the predicate "`R_1` reaches `R_0`" of the code is the
predicate that the code halts on `n`. -/
theorem reach_targetChain_eq (n : ℕ) :
    (fun c ↦ (targetChain c n).Reach 1 0) = fun c ↦ (c.eval n).Dom :=
  funext fun c ↦ propext (reach_targetChain_iff c n)

/-- **Reaching a rule is as hard as the halting problem**: on the target chains at any input `n`,
every recursively enumerable predicate many-one reduces to "`R_1` reaches `R_0`". -/
theorem manyOneReducible_reach_targetChain {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) (n : ℕ) :
    ManyOneReducible p fun c : Code ↦ (targetChain c n).Reach 1 0 := by
  rw [reach_targetChain_eq n]
  exact hp.manyOneReducible_eval_dom n

/-- **Reaching a rule is semi-decidable** on the target chains: "`R_1` reaches `R_0`" is a
recursively enumerable predicate of the code, by the semi-decision on every computable
presentation. -/
theorem rePred_reach_targetChain (n : ℕ) :
    REPred fun c : Code ↦ (targetChain c n).Reach 1 0 :=
  (targetChainComputablePresentation n).rePred_reach.comp
    (Computable.id.pair (Computable.const ((1, 0) : ℕ × ℕ)))

/-- **The rules kept by preconditioning are not decidable**: on the target chains at any input
`n`, membership of a rule in the reach of `R_1`, the rule set of the preconditioned skeleton at
`R_1`, is not a computable predicate of the code and the rule. -/
theorem not_computablePred_mem_reachSet_targetChain (n : ℕ) :
    ¬ ComputablePred fun q : Code × ℕ ↦ q.2 ∈ (targetChain q.1 n).reachSet 1 := by
  intro h
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 h
  refine ComputablePred.halting_problem n ?_
  rw [← reach_targetChain_eq n]
  exact ComputablePred.computable_iff.2 ⟨fun c ↦ f (c, 0),
    hf.comp (Computable.id.pair (Computable.const 0)), funext fun c ↦ congrFun hfeq (c, 0)⟩

/-- **The rules removed by preconditioning are not semi-decidable**: on the target chains at any
input `n`, "`R_1` does not reach `R_0`" is not a recursively enumerable predicate of the code. -/
theorem not_rePred_not_reach_targetChain (n : ℕ) :
    ¬ REPred fun c : Code ↦ ¬ (targetChain c n).Reach 1 0 := by
  simp_rw [reach_targetChain_iff]
  exact ComputablePred.halting_problem_not_re n

end ReachHaltingWitness

end CountableSkeleton

end PricedGrammars
