/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Countable.OneProductionProductive
import PricedGrammars.Countable.WalkSkeleton

/-!
# The code chain: the gate is undecidable on countable skeletons

Fix a code `c` of a partial recursive function (Mathlib's `Nat.Partrec.Code`) and an input `n`.
The *code chain* has rules `R_0, R_1, …`; the rule `R_k` reads whether `c` halts on `n` within `k`
steps (Mathlib's bounded evaluation `Code.evaln k c n`): before halting `R_k → ⟨R_{k+1}⟩`, after
halting `R_k → a`. Every rule has one production, and `R_k` is productive iff `c` halts on `n`. The
numbers of references of the chain are a primitive recursive function of the code and the level, so
the references of the family are computable; yet the predicate "`R_0` is productive" on this family
is the halting problem: it is not computable, and it is recursively enumerable.

The *binary code chain* has the same levels with `R_k → ⟨R_{k+1}⟩⟨R_{k+1}⟩ | a` before halting and
`R_k → a` after; its law reads the rows `(3/4, 1/4)` before halting and `1` after. It is productive
and the law is proper and strictly positive whatever the code; the law finishes iff `c` halts on
`n`, and otherwise its finishing probabilities are `1/3` at every rule (it survives with probability
`2/3`), the least root of `q = 1/4 + 3/4·q²`. So finishing is not computable on this family either.

## Main definitions

* `CountableSkeleton.HaltingChainWitness.halted` — `c` halts on `n` within `k` steps.
* `CountableSkeleton.HaltingChainWitness.codeChain` — the code chain, one production per rule.
* `CountableSkeleton.HaltingChainWitness.binaryCodeChain`,
  `CountableSkeleton.HaltingChainWitness.binaryLaw` — the binary code chain and its law.

## Main results

* `CountableSkeleton.HaltingChainWitness.isProductive_codeChain_iff` — every rule `R_k` of the
  code chain is productive iff `c` halts on `n`.
* `CountableSkeleton.HaltingChainWitness.primrec_codeRefs` — the number of references of `R_k` is
  primitive recursive in the code and `k`.
* `CountableSkeleton.HaltingChainWitness.codeChain_gate_undecidable` — on the code chains the
  predicate "`R_k` is productive", as a predicate of the code, is not computable
  (`ComputablePred`) and is recursively enumerable (`REPred`).
* `CountableSkeleton.HaltingChainWitness.binaryLaw_finishing_hard` — the binary code chain is
  productive, its law strictly positive; the law finishes iff `c` halts on `n`, its finishing
  probabilities are `1/3` at every rule otherwise, and finishing is not computable and is
  recursively enumerable as a predicate of the code.

## Modeling decisions

* **The code chain stands for a deterministic machine.** A configuration of a machine is replaced
  by the step count `k` of Mathlib's bounded evaluation, which is monotone in `k` and reaches every
  halting computation; no two-counter machine is modelled. The undecidability is Mathlib's
  `ComputablePred.halting_problem`, transported along an equality of predicates.
* **Rows after halting.** After halting `R_k` has the one terminal production `a`; the productions
  of `R_k` in the binary chain are `{b : Bool // halted → b = false}`, `true` the binary production
  and `false` the terminal one, so that the halted rules have exactly one production.
* **The law is read, not installed.** `binaryLaw` is a law on the binary chain given by its rows;
  no row is formed from another.

## Scope

This module is a witness: one family of chains indexed by a code and an input. It states no
completeness for a level of the arithmetical hierarchy (only "not computable" and "recursively
enumerable"), defines no computable presentation of a skeleton and no two-counter pattern; the
charge plays no role in the statements (productivity and finishing read no charge).

## Tags

witness, countable skeleton, chain grammar, halting problem, productive, finishing, computability
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace HaltingChainWitness

/-- **`c` halts on `n` within `k` steps**: Mathlib's bounded evaluation `Code.evaln k c n` returns a
value. -/
def halted (c : Code) (n k : ℕ) : Bool := (Code.evaln k c n).isSome

/-- Halting within some number of steps is halting. -/
theorem exists_halted_iff (c : Code) (n : ℕ) : (∃ k, halted c n k = true) ↔ (c.eval n).Dom := by
  simp only [halted, Option.isSome_iff_exists, Part.dom_iff_mem, Code.evaln_complete]
  exact ⟨fun ⟨k, x, hx⟩ => ⟨x, k, hx⟩, fun ⟨x, k, hx⟩ => ⟨k, x, hx⟩⟩

/-- Once halted, halted at every later step. -/
theorem halted_mono {c : Code} {n k k' : ℕ} (hk : k ≤ k') (h : halted c n k = true) :
    halted c n k' = true := by
  simp only [halted, Option.isSome_iff_exists] at h ⊢
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Code.evaln_mono hk hx⟩

/-! ### The code chain -/

/-- **The references of `R_k`** in the code chain: one reference to `R_{k+1}` before halting,
none after. -/
def codeRefs (c : Code) (n k : ℕ) : ℕ := bif halted c n k then 0 else 1

/-- **The code chain** of `c` at input `n`: `R_k → ⟨R_{k+1}⟩` before `c` halts on `n` within `k`
steps, `R_k → a` after; one production per rule. -/
abbrev codeChain (c : Code) (n : ℕ) : CountableSkeleton ℕ :=
  chain (fun _ => Unit) fun k _ => codeRefs c n k

/-- **A rule of the code chain is productive iff the code halts**: at every level `k`, `R_k` is
productive iff `c` halts on `n`. -/
theorem isProductive_codeChain_iff (c : Code) (n k : ℕ) :
    (codeChain c n).IsProductive k ↔ (c.eval n).Dom := by
  rw [chain_isProductive_iff, ← exists_halted_iff]
  constructor
  · rintro ⟨j, -, -, hj⟩
    refine ⟨j, ?_⟩
    simp only [codeRefs] at hj
    cases h : halted c n j <;> simp_all
  · rintro ⟨j, hj⟩
    refine ⟨max k j, le_max_left _ _, (), ?_⟩
    simp [codeRefs, halted_mono (le_max_right k j) hj]

/-- **The run of the code chain ends iff the code halts**: no infinite path of references
starts at `R_k` iff `c` halts on `n` (the code chain has one production per rule). -/
theorem not_exists_refs_path_codeChain_iff (c : Code) (n k : ℕ) :
    (¬ ∃ f : ℕ → ℕ, f 0 = k ∧ ∀ i, (codeChain c n).Refs (f i) (f (i + 1))) ↔ (c.eval n).Dom :=
  (@isProductive_iff_not_exists_refs_path _ (codeChain c n)
    (fun _ => inferInstanceAs (Subsingleton Unit)) k).symm.trans (isProductive_codeChain_iff c n k)

/-- **The code chain is a computable family**: the number of references of `R_k` is primitive
recursive in the code and the level. -/
theorem primrec_codeRefs (n : ℕ) : Primrec fun a : Code × ℕ => codeRefs a.1 n a.2 :=
  Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.pair Primrec.snd Primrec.fst).pair (Primrec.const n))))
    (Primrec.const 0) (Primrec.const 1)

/-- The gate's predicate on the code chains is the halting predicate. -/
theorem isProductive_codeChain_eq (n k : ℕ) :
    (fun c => (codeChain c n).IsProductive k) = fun c => (c.eval n).Dom :=
  funext fun c => propext (isProductive_codeChain_iff c n k)

/-- **The gate is undecidable on the code chains**: at every input `n` and level `k`, the
predicate "`R_k` is productive" of the code is not computable and is recursively enumerable. -/
theorem codeChain_gate_undecidable (n k : ℕ) :
    ¬ ComputablePred (fun c => (codeChain c n).IsProductive k) ∧
      REPred (fun c => (codeChain c n).IsProductive k) := by
  rw [isProductive_codeChain_eq]
  exact ⟨ComputablePred.halting_problem n, ComputablePred.halting_problem_re n⟩

/-! ### The binary code chain and its law -/

/-- **The productions of `R_k`** in the binary code chain: `true` is `⟨R_{k+1}⟩⟨R_{k+1}⟩`, `false`
is the terminal production `a`; after halting only `false`. -/
abbrev BinaryProd (c : Code) (n k : ℕ) : Type := {b : Bool // halted c n k = true → b = false}

/-- Every rule of the binary code chain has a production: the terminal one. -/
instance (c : Code) (n k : ℕ) : Nonempty (BinaryProd c n k) := ⟨⟨false, fun _ => rfl⟩⟩

/-- The terminal production `a` of `R_k`. -/
def stopProd (c : Code) (n k : ℕ) : BinaryProd c n k := ⟨false, fun _ => rfl⟩

/-- The binary production `⟨R_{k+1}⟩⟨R_{k+1}⟩` of `R_k` before halting. -/
def branchProd {c : Code} {n k : ℕ} (h : halted c n k = false) : BinaryProd c n k :=
  ⟨true, fun h' => by simp_all⟩

/-- The references of a production of the binary code chain: two for `true`, none for `false`. -/
def binaryRefs (c : Code) (n k : ℕ) (p : BinaryProd c n k) : ℕ := bif p.1 then 2 else 0

/-- **The binary code chain**: `R_k → ⟨R_{k+1}⟩⟨R_{k+1}⟩ | a` before halting, `R_k → a` after. -/
abbrev binaryCodeChain (c : Code) (n : ℕ) : CountableSkeleton ℕ :=
  chain (BinaryProd c n) (binaryRefs c n)

/-- The rows of the binary law: `(3/4, 1/4)` before halting, `1` on `a` after. -/
def binaryRow (c : Code) (n k : ℕ) (p : BinaryProd c n k) : ℝ≥0∞ :=
  bif halted c n k then 1 else bif p.1 then 3 / 4 else 1 / 4

/-- After halting a sum over the productions of `R_k` is its value at `a`. -/
theorem tsum_binaryProd_of_halted {c : Code} {n k : ℕ} (h : halted c n k = true)
    (f : BinaryProd c n k → ℝ≥0∞) : ∑' p, f p = f (stopProd c n k) :=
  tsum_eq_single _ fun p hp => absurd (Subtype.ext (p.2 h)) hp

/-- Before halting a sum over the productions of `R_k` is the sum of its two values. -/
theorem tsum_binaryProd_of_not_halted {c : Code} {n k : ℕ} (h : halted c n k = false)
    (f : BinaryProd c n k → ℝ≥0∞) : ∑' p, f p = f (branchProd h) + f (stopProd c n k) := by
  let e : Bool ≃ BinaryProd c n k :=
    { toFun b := ⟨b, fun h' => by simp_all⟩
      invFun p := p.1
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← e.tsum_eq, tsum_fintype, Fintype.sum_bool]
  rfl

/-- The rows of the binary law sum to one at every rule. -/
theorem tsum_binaryRow (c : Code) (n k : ℕ) : ∑' p, binaryRow c n k p = 1 := by
  cases h : halted c n k
  · rw [tsum_binaryProd_of_not_halted h]
    simp only [binaryRow, h, branchProd, stopProd, cond_false, cond_true]
    rw [ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [tsum_binaryProd_of_halted h]
    simp [binaryRow, h]

/-- **The binary law**: the law on the binary code chain whose rows are `binaryRow`. -/
def binaryLaw (c : Code) (n : ℕ) : (binaryCodeChain c n).ProperLaw where
  productionLaw k := ⟨binaryRow c n k, ENNReal.summable.hasSum_iff.mpr (tsum_binaryRow c n k)⟩

theorem binaryLaw_rows (c : Code) (n k : ℕ) (p : BinaryProd c n k) :
    (binaryLaw c n).rows k p = binaryRow c n k p := rfl

/-- The binary code chain is productive: every rule has the terminal production `a`. -/
theorem productive_binaryCodeChain (c : Code) (n : ℕ) : (binaryCodeChain c n).Productive :=
  fun k => (chain_isProductive_iff (binaryRefs c n)).mpr ⟨k, le_rfl, stopProd c n k, rfl⟩

/-- The binary law is strictly positive. -/
theorem isPositiveLaw_binaryLaw (c : Code) (n : ℕ) : IsPositiveLaw (binaryLaw c n) := by
  intro k p
  change 0 < binaryRow c n k p
  have key : ∀ a b : Bool, (0 : ℝ≥0∞) < bif a then 1 else bif b then 3 / 4 else 1 / 4 := by
    intro a b
    cases a <;> cases b <;> norm_num
  exact key _ _

/-- The tree system of the binary law on the binary code chain, at `R_k`. -/
theorem generatingMap_binaryLaw_apply (c : Code) (n : ℕ) (s : ℕ → ℝ≥0∞) (k : ℕ) :
    (binaryCodeChain c n).generatingMap (binaryLaw c n).rows s k =
      bif halted c n k then 1 else 3 / 4 * s (k + 1) ^ 2 + 1 / 4 := by
  rw [chain_generatingMap_apply]
  cases h : halted c n k
  · rw [tsum_binaryProd_of_not_halted h]
    change binaryRow c n k (branchProd h) * _ + binaryRow c n k (stopProd c n k) * _ = _
    simp [binaryRow, binaryRefs, branchProd, stopProd, h]
  · rw [tsum_binaryProd_of_halted h]
    change binaryRow c n k (stopProd c n k) * _ = _
    simp [binaryRow, binaryRefs, stopProd, h]

/-- **If the code `c` halts on the input `n`, the binary law on the binary code chain finishes.** -/
theorem extinctionVector_binaryLaw_of_dom {c : Code} {n : ℕ} (hc : (c.eval n).Dom) :
    (binaryCodeChain c n).extinctionVector (binaryLaw c n).rows = 1 := by
  set q := (binaryCodeChain c n).extinctionVector (binaryLaw c n).rows
  have hfix : ∀ k, q k = bif halted c n k then 1 else 3 / 4 * q (k + 1) ^ 2 + 1 / 4 := fun k => by
    rw [← generatingMap_binaryLaw_apply]
    exact (congrFun (generatingMap_extinctionVector _) k).symm
  have hstep : ∀ k, q (k + 1) = 1 → q k = 1 := fun k hk => by
    rw [hfix k, hk]
    cases halted c n k
    · simp only [one_pow, mul_one, cond_false]
      rw [ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
      norm_num
    · rfl
  obtain ⟨T, hT⟩ := (exists_halted_iff c n).mpr hc
  have hdesc : ∀ d k, q (k + d) = 1 → q k = 1 := fun d => by
    induction d with
    | zero => exact fun k h => h
    | succ d ih => exact fun k h => ih k (hstep _ (by rw [← h]; ring_nf))
  funext k
  refine hdesc T k ?_
  rw [hfix, halted_mono (by omega) hT]
  rfl

/-- **If the code `c` does not halt on the input `n`, the binary law on the binary code chain
survives with probability `2/3`**: its finishing probabilities are `1/3` at every rule. -/
theorem extinctionVector_binaryLaw_of_not_dom {c : Code} {n : ℕ} (hc : ¬ (c.eval n).Dom) :
    (binaryCodeChain c n).extinctionVector (binaryLaw c n).rows = fun _ => 1 / 3 := by
  have hnot : ∀ k, halted c n k = false := fun k => by
    cases h : halted c n k
    · rfl
    · exact absurd ((exists_halted_iff c n).mp ⟨k, h⟩) hc
  let f : ℝ≥0∞ →o ℝ≥0∞ := ⟨fun s => 3 / 4 * s ^ 2 + 1 / 4, fun a b hab => by dsimp only; gcongr⟩
  rw [extinctionVector_eq_const_lfp f fun k s => by
    rw [generatingMap_binaryLaw_apply, hnot k]
    rfl]
  have hle : OrderHom.lfp f ≤ 1 / 3 := by
    refine OrderHom.lfp_le f (le_of_eq ?_)
    change (3 / 4 : ℝ≥0∞) * (1 / 3) ^ 2 + 1 / 4 = 1 / 3
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hfix : 3 / 4 * OrderHom.lfp f ^ 2 + 1 / 4 = OrderHom.lfp f := OrderHom.map_lfp f
  funext _
  set s := OrderHom.lfp f
  have hs : s ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hle
  have hr := congrArg ENNReal.toReal hfix
  have hler := ENNReal.toReal_mono (by finiteness) hle
  rw [← ENNReal.toReal_eq_toReal_iff' hs (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_pow] at hr
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr hler ⊢
  nlinarith [ENNReal.toReal_nonneg (a := s)]

/-- **The binary law on the binary code chain finishes iff the code `c` halts on the input `n`.** -/
theorem isFinishing_binaryLaw_iff (c : Code) (n : ℕ) :
    (binaryCodeChain c n).IsFinishing (binaryLaw c n).rows ↔ (c.eval n).Dom := by
  refine ⟨fun h => by_contra fun hc => ?_, extinctionVector_binaryLaw_of_dom⟩
  have h0 := congrFun h 0
  rw [extinctionVector_binaryLaw_of_not_dom hc] at h0
  change (1 / 3 : ℝ≥0∞) = 1 at h0
  rw [ENNReal.div_eq_one_iff (by norm_num) (by norm_num)] at h0
  norm_num at h0

/-- **Finishing on the binary code chains is the halting problem**: the binary code chain is
productive and its law strictly positive; the law finishes iff `c` halts on `n`, and otherwise its
finishing probabilities are `1/3` at every rule; as a predicate of the code, finishing is not
computable and is recursively enumerable. -/
theorem binaryLaw_finishing_hard (n : ℕ) :
    (∀ c, (binaryCodeChain c n).Productive ∧ IsPositiveLaw (binaryLaw c n)) ∧
      (∀ c, (binaryCodeChain c n).IsFinishing (binaryLaw c n).rows ↔ (c.eval n).Dom) ∧
      (∀ c, ¬ (c.eval n).Dom →
        (binaryCodeChain c n).extinctionVector (binaryLaw c n).rows = fun _ => 1 / 3) ∧
      ¬ ComputablePred (fun c => (binaryCodeChain c n).IsFinishing (binaryLaw c n).rows) ∧
      REPred (fun c => (binaryCodeChain c n).IsFinishing (binaryLaw c n).rows) := by
  have heq : (fun c => (binaryCodeChain c n).IsFinishing (binaryLaw c n).rows) =
      fun c => (c.eval n).Dom := funext fun c => propext (isFinishing_binaryLaw_iff c n)
  refine ⟨fun c => ⟨productive_binaryCodeChain c n, isPositiveLaw_binaryLaw c n⟩,
    fun c => isFinishing_binaryLaw_iff c n, fun _ hc => extinctionVector_binaryLaw_of_not_dom hc,
    ?_, ?_⟩
  · rw [heq]; exact ComputablePred.halting_problem n
  · rw [heq]; exact ComputablePred.halting_problem_re n

end HaltingChainWitness

end CountableSkeleton

end PricedGrammars

end
