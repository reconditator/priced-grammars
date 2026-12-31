/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import PricedGrammars.Classical.Probability.ConfidenceBox
import Mathlib.Algebra.BigOperators.Field

/-!
# The capped sampler, its two protocol properties, and the stream coupling

The **capped protocol** is a sampling model: it fixes a per-derivation expansion cap, draws
derivations one node at a time, records the production drawn at every expansion, and emits a
derivation that reaches the cap **truncated, with its counts intact**. Here a run is modeled
only through its `Trace`. Two properties of the generator matter:

* **no rejection** — every draw the sampler consumes enters the counts;
  truncation ends consumption, it never deletes a consumed draw;
* **non-anticipation** — the next node expanded is chosen as a function
  of the draws already consumed, so "the `k`-th expansion of a node labelled
  `R` reads `Y_{R,k}`" is well defined.

This module is the *combinatorial* half of the capped-protocol certificate: it
models a generator run, states no rejection and in-order reading (the form of
non-anticipation the coupling uses) as definitions that a run can fail, and
proves the **coupling** — that under no rejection and in-order reading the batch's recorded
counts at a rule are the histogram of a **prefix** of that rule's draw stream, of length the
rule's visit count. No probability measure appears here; the deviation half is proved in
`PricedGrammars.Estimation.PrefixDeviation`.

## Main definitions

* `Trace` — a generator run: how many steps it consumed, which rule each step expanded, which stream
  index the step read, and whether the draw was kept. The last two fields are what make the protocol
  properties falsifiable: a trace that skips stream indices or discards consumed draws is a
  perfectly good `Trace`, and the coupling can fail for it.
* `NoRejection`, `InOrder` — no rejection, and in-order reading (the form of
  non-anticipation the coupling uses), as predicates on a trace.
* `prefixCount`, `prefixFreq`, `countUpTo`, `count`, `visitsUpTo`, `visits`,
  `empFreq` — the stream-prefix histogram and the trace's own counts.
* `stackStep`, `stackState` — the step and the state of the LIFO generator from a single root.

## Main results

* `CappedSampler.sum_prefixCount` — the histogram of a stream prefix, summed over the values,
  is the prefix length.

* `countUpTo_eq_prefixCount` — **the coupling.** Under no rejection and in-order
  reading, the recorded count of production `p` at rule `R` is
  `#{k < v_R : Y_{R,k} = p}`.
* `sum_visitsUpTo`, `sum_visits_le` — the visit counts sum to the number of steps, and the cap
  bounds the total expansion budget of a batch of at most `N·v_cap` steps: `Σ_R v_R ≤ N·v_cap`,
  deterministically and whatever the environment is.
* `empFreq_eq_prefixFreq` — under no rejection and in-order reading the estimator `P̂(p|R)` **is**
  the stream-prefix relative frequency, which is the form the deviation bound reads.
* `countUpTo_succ` — the step law of the counts, used by the likelihood
  factorisation of `PricedGrammars.Estimation.CappedTransfer`.
* `isRow_prefixFreq` — the value frequencies of a nonempty stream prefix form a probability row
  (`ProbabilityTheory.ConfidenceBox.IsRow`: nonnegative entries summing to one).

## Modeling decisions

* **Streams, not laws.** Each rule `R` owns a draw stream `Y R : ℕ → ι R` of production labels,
  an arbitrary function; nothing here says how the streams are drawn. A generator run is a
  `Trace`: a step count, the rule expanded and the stream index read at each step, and a keep
  flag.
* **The protocol properties are predicates.** `NoRejection` and `InOrder` are properties of a
  trace, and the coupling consumes exactly these two.
* **The cap is a bound on the step count.** `sum_visits_le` takes `T.length ≤ N · v_cap` as a
  hypothesis; derivations and their truncation are not modeled separately.
* **The estimator is a count ratio.** `empFreq` is the recorded count of a production at a rule
  divided by the rule's visit count, as a real number.

## Scope

Combinatorics only: no probability measure, no deviation bound, and no statement about a law built
from the counts. Non-anticipation as a property of a map from stream families to traces is not
defined here; the coupling takes in-order reading as a hypothesis. The LIFO generator is defined
(`stackStep`, `stackState`) but no trace is built from it and it is not shown to satisfy
`NoRejection` or `InOrder`. A batch of several derivations, each truncated at its own cap, is not
built as a generator here.

## Tags

sampler, capped protocol, trace, coupling, stream prefix, empirical frequency
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace CappedSampler

variable {V : Type*} {ι : V → Type*}

/-! ### The generator run -/

/-- A **generator trace**: the record of one batch of the capped protocol.

`length` is the number of expansion steps the batch consumed — under the cap
it is at most `N · v_cap`. At step `t` the generator expands a node labelled
`ruleAt t` and reads the entry `readIdx t` of that rule's draw stream; `keep t`
records whether the draw so consumed is retained in the counts.

The `readIdx` and `keep` fields carry the generality that makes the protocol properties
*properties*: a run that reads out of order, or that discards a consumed draw when a derivation
fails to complete, is a `Trace`, and the coupling (`countUpTo_eq_prefixCount`) can fail for it. -/
structure Trace (V : Type*) where
  /-- The number of expansion steps the batch consumed. -/
  length : ℕ
  /-- The rule expanded at each step. -/
  ruleAt : ℕ → V
  /-- The index into that rule's draw stream that the step reads. -/
  readIdx : ℕ → ℕ
  /-- Whether the draw consumed at that step is retained in the counts. -/
  keep : ℕ → Bool

/-- The draw the batch reads at step `t`, tagged by the rule that read it. -/
def draw (Y : ∀ R, ℕ → ι R) (T : Trace V) (t : ℕ) : Σ R : V, ι R :=
  ⟨T.ruleAt t, Y (T.ruleAt t) (T.readIdx t)⟩

/-- **No rejection.** Every draw the batch consumed enters the counts:
truncation ends consumption, it never deletes a consumed draw, and no
derivation is discarded for failing to complete. -/
def NoRejection (T : Trace V) : Prop := ∀ t < T.length, T.keep t = true

/-! ### The stream prefix -/

section Prefix

variable [∀ R, DecidableEq (ι R)]

/-- The histogram of a **prefix** of a rule's own draw stream:
`#{k < v : Y_{R,k} = p}`. -/
def prefixCount (Y : ∀ R, ℕ → ι R) (v : ℕ) (R : V) (p : ι R) : ℕ :=
  ((Finset.range v).filter fun k => Y R k = p).card

/-- One more stream entry adds one to the histogram of the value it takes. -/
theorem prefixCount_succ (Y : ∀ R, ℕ → ι R) (v : ℕ) (R : V) (p : ι R) :
    prefixCount Y (v + 1) R p = prefixCount Y v R p + (if Y R v = p then 1 else 0) := by
  rw [prefixCount, prefixCount, Finset.range_add_one, Finset.filter_insert]
  by_cases h : Y R v = p
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp), if_pos h]
  · rw [if_neg h, if_neg h, add_zero]

/-- The relative frequency of a value in a stream prefix. JUNK VALUE: `0` at `v = 0`. -/
noncomputable def prefixFreq (Y : ∀ R, ℕ → ι R) (v : ℕ) (R : V) (p : ι R) : ℝ :=
  (prefixCount Y v R p : ℝ) / (v : ℝ)

end Prefix

/-! ### Visit counts -/

section Visits

variable [DecidableEq V]

/-- The number of steps before `n` that expanded rule `R` — the rule's visit
count over the first `n` steps of the batch. -/
def visitsUpTo (T : Trace V) (n : ℕ) (R : V) : ℕ :=
  ((Finset.range n).filter fun t => T.ruleAt t = R).card

/-- The rule's visit count `v_R` over the whole batch. -/
def visits (T : Trace V) (R : V) : ℕ := visitsUpTo T T.length R

/-- No rule has been visited before the first step. -/
@[simp] theorem visitsUpTo_zero (T : Trace V) (R : V) : visitsUpTo T 0 R = 0 := by
  simp [visitsUpTo]

/-- One more step adds one visit exactly to the rule it expanded. -/
theorem visitsUpTo_succ (T : Trace V) (n : ℕ) (R : V) :
    visitsUpTo T (n + 1) R = visitsUpTo T n R + (if T.ruleAt n = R then 1 else 0) := by
  rw [visitsUpTo, visitsUpTo, Finset.range_add_one, Finset.filter_insert]
  by_cases h : T.ruleAt n = R
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp), if_pos h]
  · rw [if_neg h, if_neg h, add_zero]

/-- **In-order reading**, the form of non-anticipation that the coupling uses (taken as a
property of the trace, not derived from a generator): the `k`-th expansion of a node
labelled `R` reads entry `k` of `R`'s stream. Equivalently, the index a step reads is the
number of earlier steps that expanded the same rule. -/
def InOrder (T : Trace V) : Prop :=
  ∀ t < T.length, T.readIdx t = visitsUpTo T t (T.ruleAt t)

end Visits

/-! ### The coupling -/

section Coupling

variable [DecidableEq V] [∀ R, DecidableEq (ι R)]

/-- The batch's recorded count of the production `p` at the rule `R` over the
first `n` steps: the steps that expanded `R`, kept their draw, and read `p`. -/
def countUpTo (Y : ∀ R, ℕ → ι R) (T : Trace V) (n : ℕ) (R : V) (p : ι R) : ℕ :=
  ((Finset.range n).filter fun t => T.keep t = true ∧ draw Y T t = ⟨R, p⟩).card

/-- The batch's recorded count of the production `p` at the rule `R` over the whole batch. -/
def count (Y : ∀ R, ℕ → ι R) (T : Trace V) (R : V) (p : ι R) : ℕ :=
  countUpTo Y T T.length R p

/-- One more step adds one to the count of exactly the pair it records. -/
theorem countUpTo_succ (Y : ∀ R, ℕ → ι R) (T : Trace V) (n : ℕ) (R : V) (p : ι R) :
    countUpTo Y T (n + 1) R p
      = countUpTo Y T n R p
        + (if T.keep n = true ∧ draw Y T n = ⟨R, p⟩ then 1 else 0) := by
  rw [countUpTo, countUpTo, Finset.range_add_one, Finset.filter_insert]
  by_cases h : T.keep n = true ∧ draw Y T n = ⟨R, p⟩
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp), if_pos h]
  · rw [if_neg h, if_neg h, add_zero]

/-- **The coupling.** Under no rejection and in-order reading, the batch's recorded count of a
production at a rule, over its first `n` steps, is the histogram of a **prefix** of that rule's draw
stream, of length the rule's visit count over those steps, with no hypothesis on termination, the
tree law, or the spectral radius of the environment. Truncation is a *stopping* rule on consumption
and never a *rejection* of what was consumed. -/
theorem countUpTo_eq_prefixCount {T : Trace V} (hkeep : NoRejection T) (horder : InOrder T)
    (Y : ∀ R, ℕ → ι R) {n : ℕ} (hn : n ≤ T.length) (R : V) (p : ι R) :
    countUpTo Y T n R p = prefixCount Y (visitsUpTo T n R) R p := by
  induction n with
  | zero => simp [countUpTo, prefixCount]
  | succ m ih =>
      have hm : m < T.length := lt_of_lt_of_le (Nat.lt_succ_self m) hn
      have ihm := ih (le_of_lt hm)
      by_cases hR : T.ruleAt m = R
      · subst hR
        have hread : T.readIdx m = visitsUpTo T m (T.ruleAt m) := horder m hm
        have hvis : visitsUpTo T (m + 1) (T.ruleAt m)
            = visitsUpTo T m (T.ruleAt m) + 1 := by
          rw [visitsUpTo_succ, if_pos rfl]
        have hdraw : (draw Y T m = ⟨T.ruleAt m, p⟩)
            ↔ Y (T.ruleAt m) (visitsUpTo T m (T.ruleAt m)) = p := by
          rw [draw, hread]
          simp
        rw [countUpTo, Finset.range_add_one, Finset.filter_insert, hvis, prefixCount_succ]
        by_cases hy : Y (T.ruleAt m) (visitsUpTo T m (T.ruleAt m)) = p
        · rw [if_pos ⟨hkeep m hm, hdraw.mpr hy⟩, Finset.card_insert_of_notMem (by simp),
            ← countUpTo, ihm, if_pos hy]
        · rw [if_neg fun h => hy (hdraw.mp h.2), ← countUpTo, ihm, if_neg hy, add_zero]
      · have hne : draw Y T m ≠ ⟨R, p⟩ := fun h => hR (congrArg Sigma.fst h)
        rw [countUpTo, Finset.range_add_one, Finset.filter_insert,
          if_neg fun h => hne h.2, ← countUpTo, ihm, visitsUpTo_succ, if_neg hR, add_zero]

/-- The estimator `P̂(p|R)`: the batch's recorded relative frequency of the
production at the rule. JUNK VALUE: `0` at a rule the batch never visits. -/
noncomputable def empFreq (Y : ∀ R, ℕ → ι R) (T : Trace V) (R : V) (p : ι R) : ℝ :=
  (count Y T R p : ℝ) / (visits T R : ℝ)

/-- **The estimator is a stream-prefix frequency.** `P̂(p|R)` is the relative frequency of `p` in
the first `v_R` entries of `R`'s draw stream, `v_R` the visit count of the rule `R` — which is the
object the deviation bound is stated for. Here the trace has no rejection and reads in order. -/
theorem empFreq_eq_prefixFreq {T : Trace V} (hkeep : NoRejection T) (horder : InOrder T)
    (Y : ∀ R, ℕ → ι R) (R : V) (p : ι R) :
    empFreq Y T R p = prefixFreq Y (visits T R) R p := by
  rw [empFreq, prefixFreq, count, visits, countUpTo_eq_prefixCount hkeep horder Y le_rfl R p]

end Coupling

/-! ### The cap -/

section Total

variable [Fintype V] [DecidableEq V]

/-- **The visit counts over the first `n` steps sum to `n`.** -/
theorem sum_visitsUpTo (T : Trace V) (n : ℕ) : ∑ R : V, visitsUpTo T n R = n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun t => T.ruleAt t)
    (s := Finset.range n) (t := (Finset.univ : Finset V)) fun t _ => Finset.mem_univ _
  simpa [visitsUpTo] using hfib.symm

/-- **The cap bounds the batch's total expansion budget**, deterministically and whatever the
environment is: `Σ_R v_R ≤ N · v_cap` for a batch of at most `N · v_cap` steps, `v_R` the visit
count of the rule `R`. -/
theorem sum_visits_le (T : Trace V) {N vcap : ℕ} (hlen : T.length ≤ N * vcap) :
    ∑ R : V, visits T R ≤ N * vcap := by
  simpa [visits, sum_visitsUpTo] using hlen

end Total

/-! ### The LIFO generator

The LIFO stack order as a generator: a stack of pending rule labels, a
per-rule counter of how many of that rule's draws have been consumed, and one
step that pops a label, reads that rule's next unread draw, and pushes the
labels of the offspring the draw selects. -/

section Stack

variable [DecidableEq V]

/-- One step of the LIFO generator: pop the top pending label, read that
rule's next unread draw, push the labels of the offspring it selects, and advance that rule's
counter. An empty stack is a fixed point — the batch is complete. -/
def stackStep (children : ∀ R, ι R → List V) (Y : ∀ R, ℕ → ι R) :
    List V × (V → ℕ) → List V × (V → ℕ)
  | ([], c) => ([], c)
  | (R :: rest, c) => (children R (Y R (c R)) ++ rest, fun S => if S = R then c S + 1 else c S)

/-- The generator's state after `t` steps from a single root. -/
def stackState (children : ∀ R, ι R → List V) (Y : ∀ R, ℕ → ι R) (root : V) (t : ℕ) :
    List V × (V → ℕ) :=
  (stackStep children Y)^[t] ([root], fun _ => 0)

/-- The LIFO generator starts with the root alone on the stack and all counts at
zero. -/
@[simp] theorem stackState_zero (children : ∀ R, ι R → List V) (Y : ∀ R, ℕ → ι R) (root : V) :
    stackState children Y root 0 = ([root], fun _ => 0) := rfl

variable [Inhabited V]

/-- The histogram of a stream prefix, summed over the values, is the prefix length. -/
theorem sum_prefixCount {V : Type*} {ι : V → Type*} [(R : V) → DecidableEq (ι R)]
    [(R : V) → Fintype (ι R)] (Y : (R : V) → ℕ → ι R) (v : ℕ) (R : V) : ∑ p,
    PricedGrammars.CappedSampler.prefixCount Y v R p = v := by
  simp only [prefixCount]
  rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_coe.mpr (Finset.mem_univ _)),
    Finset.card_range]

end Stack

section Frequencies

variable [∀ R, DecidableEq (ι R)]

/-- The value frequencies of a nonempty stream prefix form a probability row. -/
theorem isRow_prefixFreq [∀ R, Fintype (ι R)] (Y : ∀ R, ℕ → ι R) {v : ℕ} (hv : 0 < v)
    (R : V) : ProbabilityTheory.ConfidenceBox.IsRow (fun p => prefixFreq Y v R p) := by
  refine ⟨fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [prefixFreq]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_prefixCount, div_self hv']

end Frequencies

end CappedSampler

end PricedGrammars
