/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableHaltingChainWitness

/-!
# The code chain packaged: one production per rule, the gate undecidable and r.e., as one name

The code chain `CountableSkeleton.HaltingChainWitness.codeChain c n` of a code `c` of a partial
recursive function at an input `n` has rules `R_0, R_1, …`, one production per rule:
`R_k → ⟨R_{k+1}⟩` before `c` halts on `n` within `k` steps, `R_k → a` after. This module states
its facts as one theorem: the family is a computable family of deterministic chains whose gate
predicate is the halting problem.

## Main results

* `HaltingChainWitness.codeChain_gate_facts` — every rule of every code chain has one production;
  `R_k` is productive iff `c` halts on `n`; at every input and level the predicate "`R_k` is
  productive" of the code is not computable and is recursively enumerable; the number of references
  of `R_k` is primitive recursive in the code and the level.

## Modeling decisions

* The code chain stands for a deterministic machine, as in
  `PricedGrammars/Witness/CountableHaltingChainWitness.lean`: the configuration is replaced by the
  step count of Mathlib's bounded evaluation; no two-counter machine is modelled.
* Computability is Mathlib's: `ComputablePred`, `REPred` and `Primrec`, on the type of codes.

## Scope

One family of chains. No completeness at a level of the arithmetical hierarchy is stated (only
"not computable" and "recursively enumerable"); no computable presentation of a skeleton and no
two-counter pattern is defined.

## Tags

witness, countable skeleton, chain grammar, halting problem, productive, computability
-/

@[expose] public section

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace HaltingChainWitness

/-- **The gate is undecidable on a computable family of deterministic chains**: every rule of a
code chain has one production; `R_k` is productive iff `c` halts on `n`; the predicate "`R_k` is
productive" of the code is not computable and is recursively enumerable; and the number of
references of `R_k` is primitive recursive in the code and the level. -/
theorem codeChain_gate_facts :
    (∀ (c : Code) (n k : ℕ), Subsingleton ((codeChain c n).Production k)) ∧
      (∀ (c : Code) (n k : ℕ), (codeChain c n).IsProductive k ↔ (c.eval n).Dom) ∧
      (∀ n k : ℕ, ¬ ComputablePred (fun c => (codeChain c n).IsProductive k) ∧
        REPred (fun c => (codeChain c n).IsProductive k)) ∧
      ∀ n : ℕ, Primrec fun a : Code × ℕ => codeRefs a.1 n a.2 :=
  ⟨fun _ _ _ => inferInstanceAs (Subsingleton Unit), isProductive_codeChain_iff,
    codeChain_gate_undecidable, primrec_codeRefs⟩

end HaltingChainWitness

end CountableSkeleton

end PricedGrammars
