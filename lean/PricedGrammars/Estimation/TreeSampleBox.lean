/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.Estimation.PrefixDeviation

/-!
# The visit-level confidence box for a batch of complete derivations

`PricedGrammars.Estimation.PrefixDeviation` states the two probabilistic steps for an
abstract
generator: Hoeffding at a fixed prefix length, and the telescoped union that makes the
deviation event **uniform in the prefix length** — which is why it may be read at a
data-dependent visit count with no stopping-time machinery. This file supplies the *tree* side:
the identification of a batch of complete derivations with a generator that reads each rule's
draw stream in order and discards nothing.

## Main definitions

* `TreeSampleBox.record`, `TreeSampleBox.batchRecord` — the preorder expansion
  record of one derivation and of a batch.
* `TreeSampleBox.batchCount`, `TreeSampleBox.batchVisits`,
  `TreeSampleBox.empFreq` — the pooled statistics and the estimator.
* `TreeSampleBox.recRule`, `TreeSampleBox.batchTrace` — the rule expanded at a
  step, and the generator the batch is.
* `TreeSampleBox.StreamGenerated` — the coupling, as a property of the batch.

### The expansion record

A complete derivation is turned into the list of its `(rule, production)` pairs
in preorder (`record`): the root's production, then the records of its offspring in
the offspring's own enumeration order. Two identifications make that list the right
object:

* `countP_record_eq_prodCount` — the number of entries equal to `(R,p)` is the
  derivation's count of the production `p`;
* `countP_record_eq_visitCount` — the number of entries at the rule `R` is the
  derivation's visit count at `R`, **for every rule**.

`batchRecord` concatenates the records of the batch in batch order, and
`batchCount`, `batchVisits`, `empFreq` are the pooled statistics
`Σ_i count_p(τ_i)`, `v_R = Σ_i visits_R(τ_i)` and `P̂(p|R)`.

### The coupling, taken as a hypothesis on the batch

`StreamGenerated` says that the batch's `t`-th expansion uses exactly the draw
its rule's stream carries at the position that rule's earlier expansions have
reached. It is a property of the batch, assumed by the box theorem: every consumed draw is
counted, and no derivation is discarded after the fact.

`batchTrace` is the generator the batch is: it expands the rules of its own record, in order, reads
each rule's stream at that rule's running count, and keeps everything. `noRejection_batchTrace` and
`inOrder_batchTrace` hold **by construction**, and `visits_batchTrace` / `count_batchTrace` identify
the generator's bookkeeping with the batch's pooled tree statistics (the second under
`StreamGenerated`).

## Main results

* `measure_tree_deviation_le` — **the box**. For a batch satisfying `StreamGenerated` against
  independent per-rule draw streams with law `P`, with probability at least `1 − δ` (`δ ∈ (0,1]`),
  simultaneously for every rule with `v_R ≥ 1` and every production, `|P̂(p|R) − P(p|R)| ≤ h_R` at
  the telescoped radius `h_R = sqrt(ln(2·n_tot·v_R·(v_R+1)/δ)/(2·v_R))`, `n_tot` the number of
  productions of all rules.

## Modeling decisions

* **What is estimated.** `P` is the row of the environment that generates the data: per-rule
  i.i.d. draw streams with law `P R` on an arbitrary probability space. The file measures that
  row from observed derivations; it neither builds nor changes a law.
* **The data.** A batch of `N` complete derivations of a `Skeleton` from a fixed root `s`;
  statistics are pooled per rule. The coupling to the
  streams is `StreamGenerated`, a hypothesis on the batch.
* **Standing instances.** Each rule's production type carries a measurable singleton component, and
  the box theorem assumes `Nonempty ((R : V) × G.Production R)`: some rule has a production.

## Scope

The box applies only to batches satisfying `StreamGenerated`; nothing here proves that the output
of a given sampler satisfies it, and a batch filtered after the fact is not covered. It is a
Hoeffding-type bound at confidence `1 − δ`, `δ ∈ (0,1]`, for the rows of rules with at
least one visit; a rule with no visits carries only the trivial claim. The box is stated for the
rows as probabilities and is not translated into charges or share vectors. No batch satisfying
`StreamGenerated` is constructed in this module.

## Implementation notes

The hypotheses of the box are the independent, identically distributed draw streams, the
coupling `StreamGenerated`, and measurability side conditions.

## Tags

confidence box, Hoeffding, derivation tree, expansion record, coupling,
empirical frequency
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped BigOperators ENNReal NNReal

namespace PricedGrammars

namespace TreeSampleBox

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ResidualLedger

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The expansion record of a complete derivation -/

/-- **The expansion record of a complete derivation**: the list of its
`(rule, production)` pairs in preorder — the root's production first, then the
records of the offspring in the offspring's own enumeration order. -/
noncomputable def record : ∀ {R : V}, G.Derivation R → List (Σ T : V, G.Production T)
  | R, .node p ch =>
      ⟨R, p⟩ :: (Finset.univ : Finset (Σ S : V, Fin (G.mult R p S))).toList.flatMap
        fun c => record (ch c.1 c.2)

/-- A node records its own production first, then its offspring's records in the
offspring's enumeration order. -/
theorem record_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    record G (.node p ch)
      = ⟨R, p⟩ :: (Finset.univ : Finset (Σ S : V, Fin (G.mult R p S))).toList.flatMap
        fun c => record G (ch c.1 c.2) := by rw [record]

/-- The offspring's records, counted: the number of entries with a given property in the joined
records of the offspring is the sum over the offspring of the numbers in each record. -/
theorem countP_record_offspring {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (Pr : (Σ T : V, G.Production T) → Bool) :
    (((Finset.univ : Finset (Σ S : V, Fin (G.mult R p S))).toList.flatMap
        fun c => record G (ch c.1 c.2)).countP Pr)
      = ∑ c : Σ S : V, Fin (G.mult R p S), (record G (ch c.1 c.2)).countP Pr := by
  rw [List.countP_flatMap, Finset.sum_map_toList]
  rfl

/-! ### The batch and its pooled statistics -/

/-- The expansion record of a batch of `N` complete derivations, in batch
order. -/
noncomputable def batchRecord {s : V} {N : ℕ} (w : Fin N → G.Derivation s) :
    List (Σ T : V, G.Production T) :=
  (List.finRange N).flatMap fun i => record G (w i)

/-- A count over the batch record is the batch sum of the per-derivation
counts. -/
theorem countP_batchRecord {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) (Pr : (Σ T : V, G.Production T) → Bool) :
    (batchRecord G w).countP Pr = ∑ i : Fin N, (record G (w i)).countP Pr := by
  rw [batchRecord, List.countP_flatMap, Fin.sum_univ_def]
  rfl

/-- **The pooled production count** `Σ_i count_p(τ_i)` of a production `p` over the derivations
`τ_i` of a batch. -/
noncomputable def batchCount {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) {T : V} (q : G.Production T) : ℕ :=
  ∑ i : Fin N, prodCount G q (w i)

/-- **The pooled visit count** `v_R = Σ_i visits_R(τ_i)`. -/
noncomputable def batchVisits {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) (R : V) : ℕ :=
  ∑ i : Fin N, visitCount G R (w i)

/-- **The estimator** `P̂(p|R)`: the pooled relative production frequency. JUNK VALUE: `0` at a rule
the batch never visits. -/
noncomputable def empFreq {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) (R : V) (p : G.Production R) : ℝ :=
  (batchCount G w p : ℝ) / (batchVisits G w R : ℝ)

/-- The rule expanded at step `t` of the batch, read off the batch's own expansion record. JUNK
VALUE: the start rule at a step past the end of the record. -/
noncomputable def recRule {s : V} {N : ℕ} (w : Fin N → G.Derivation s) (t : ℕ) : V :=
  ((batchRecord G w)[t]?).elim s Sigma.fst

/-- Inside the record, the rule expanded at a step is that entry's rule. -/
theorem recRule_of_lt {s : V} {N : ℕ} (w : Fin N → G.Derivation s)
    {t : ℕ} (h : t < (batchRecord G w).length) :
    recRule G w t = ((batchRecord G w)[t]'h).1 := by
  rw [recRule, List.getElem?_eq_getElem h]
  rfl

/-! ### The batch as a generator -/

section Decide

variable [DecidableEq V]

/-- **The record's rule count is the derivation's visit count**, at every
rule. -/
theorem countP_record_eq_visitCount {S : V} :
    ∀ {R : V} (w : G.Derivation R),
      (record G w).countP (fun e => decide (e.1 = S)) = visitCount G S w
  | R, .node p ch => by
      rw [record_node, visitCount, List.countP_cons, countP_record_offspring,
        Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) =>
          countP_record_eq_visitCount (ch c.1 c.2)]
      by_cases h : R = S
      · subst h
        simp [add_comm]
      · rw [if_neg fun hc : S = R => h hc.symm]
        simp [h]

/-- The batch record's rule count is the pooled visit count, at every
rule. -/
theorem countP_batchRecord_eq_batchVisits {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) {R : V} :
    (batchRecord G w).countP (fun e => decide (e.1 = R)) = batchVisits G w R := by
  rw [countP_batchRecord]
  simp only [batchVisits]
  exact Finset.sum_congr rfl fun i _ => countP_record_eq_visitCount G (w i)

/-- **The batch is a generator.** It expands the rules of its own record, in
order, reads each rule's stream at the position that rule's earlier expansions
have reached, and keeps every draw. -/
noncomputable def batchTrace {s : V} {N : ℕ} (w : Fin N → G.Derivation s) :
    CappedSampler.Trace V where
  length := (batchRecord G w).length
  ruleAt := recRule G w
  readIdx t := ((Finset.range t).filter fun u => recRule G w u = recRule G w t).card
  keep _ := true

/-- **No rejection, by construction**: nothing the batch consumes is discarded. -/
theorem noRejection_batchTrace {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) : CappedSampler.NoRejection (batchTrace G w) :=
  fun _ _ => rfl

/-- **In-order reading holds by construction**: the `k`-th expansion of a rule
reads entry `k` of that rule's stream. -/
theorem inOrder_batchTrace {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) : CappedSampler.InOrder (batchTrace G w) :=
  fun _ _ => rfl

/-- The number of times the batch's generator expands a rule in its first `n` steps is the number of
entries at that rule among the first `n` of the batch record, for `n` at most the length of the
record. -/
theorem visitsUpTo_batchTrace {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) (R : V) :
    ∀ {n : ℕ}, n ≤ (batchRecord G w).length →
      CappedSampler.visitsUpTo (batchTrace G w) n R
        = ((batchRecord G w).take n).countP (fun e => decide (e.1 = R))
  | 0, _ => by simp [CappedSampler.visitsUpTo]
  | n + 1, hn => by
      have hlt : n < (batchRecord G w).length := lt_of_lt_of_le (Nat.lt_succ_self n) hn
      rw [CappedSampler.visitsUpTo_succ, visitsUpTo_batchTrace w R (le_of_lt hlt),
        List.take_add_one, List.getElem?_eq_getElem hlt, List.countP_append]
      congr 1
      have hrule : (batchTrace G w).ruleAt n = ((batchRecord G w)[n]'hlt).1 :=
        recRule_of_lt G w hlt
      rw [hrule]
      by_cases h : ((batchRecord G w)[n]'hlt).1 = R <;> simp [h]

/-- The generator's visit bookkeeping is the batch's pooled visit count. -/
theorem visits_batchTrace {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) {R : V} :
    CappedSampler.visits (batchTrace G w) R = batchVisits G w R := by
  simp only [CappedSampler.visits]
  rw [visitsUpTo_batchTrace G w R (le_refl (batchTrace G w).length)]
  rw [show (batchTrace G w).length = (batchRecord G w).length from rfl, List.take_length,
    countP_batchRecord_eq_batchVisits G w]

section Edges

variable [∀ R : V, DecidableEq (G.Production R)]

/-- **The record's production count is the derivation's.** -/
theorem countP_record_eq_prodCount {T : V} (q : G.Production T) :
    ∀ {R : V} (w : G.Derivation R),
      (record G w).countP (fun e => decide (e = (⟨T, q⟩ : Σ U : V, G.Production U)))
        = prodCount G q w
  | R, .node p ch => by
      rw [record_node, prodCount, List.countP_cons, countP_record_offspring,
        Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) =>
          countP_record_eq_prodCount q (ch c.1 c.2)]
      by_cases h : (⟨R, p⟩ : Σ U : V, G.Production U) = ⟨T, q⟩ <;> simp [h, add_comm]

/-- The batch record's production count is the pooled production count. -/
theorem countP_batchRecord_eq_batchCount {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) {T : V} (q : G.Production T) :
    (batchRecord G w).countP (fun e => decide (e = (⟨T, q⟩ : Σ U : V, G.Production U)))
      = batchCount G w q := by
  rw [countP_batchRecord]
  simp only [batchCount]
  exact Finset.sum_congr rfl fun i _ => countP_record_eq_prodCount G q (w i)

/-- **The coupling**, as a property of the batch: the
batch's `t`-th expansion uses exactly the draw its rule's stream carries at the
position that rule's earlier expansions have reached. Nothing is skipped and
nothing is discarded, so each rule's records are the histogram of a stream
*prefix*. -/
def StreamGenerated (Y : ∀ R : V, ℕ → G.Production R) {s : V} {N : ℕ}
    (w : Fin N → G.Derivation s) : Prop :=
  ∀ (t : ℕ) (h : t < (batchRecord G w).length),
    ((batchRecord G w)[t]'h)
      = ⟨recRule G w t, Y (recRule G w t) ((batchTrace G w).readIdx t)⟩

omit [∀ R : V, DecidableEq (G.Production R)] in
/-- Under the coupling, the generator's draw at a step is the batch record's
entry there. -/
theorem draw_batchTrace {Y : ∀ R : V, ℕ → G.Production R} {s : V} {N : ℕ}
    {w : Fin N → G.Derivation s} (hgen : StreamGenerated G Y w) {t : ℕ}
    (h : t < (batchRecord G w).length) :
    CappedSampler.draw Y (batchTrace G w) t = ((batchRecord G w)[t]'h) := by
  rw [hgen t h]
  rfl

/-- Under the coupling, the generator's count of a production over its first `n` steps is the number
of entries equal to it among the first `n` of the batch record, for `n` at most the length of the
record. -/
theorem countUpTo_batchTrace {Y : ∀ R : V, ℕ → G.Production R} {s : V} {N : ℕ}
    {w : Fin N → G.Derivation s} (hgen : StreamGenerated G Y w) (R : V) (p : G.Production R) :
    ∀ {n : ℕ}, n ≤ (batchRecord G w).length →
      CappedSampler.countUpTo Y (batchTrace G w) n R p
        = ((batchRecord G w).take n).countP
            (fun e => decide (e = (⟨R, p⟩ : Σ U : V, G.Production U)))
  | 0, _ => by simp [CappedSampler.countUpTo]
  | n + 1, hn => by
      have hlt : n < (batchRecord G w).length := lt_of_lt_of_le (Nat.lt_succ_self n) hn
      rw [CappedSampler.countUpTo_succ, countUpTo_batchTrace hgen R p (le_of_lt hlt),
        List.take_add_one, List.getElem?_eq_getElem hlt, List.countP_append,
        draw_batchTrace G hgen hlt]
      congr 1
      by_cases h : ((batchRecord G w)[n]'hlt) = (⟨R, p⟩ : Σ U : V, G.Production U) <;>
        simp [h, batchTrace]

/-- Under the coupling, the generator's production bookkeeping is the batch's pooled production
count. -/
theorem count_batchTrace {Y : ∀ R : V, ℕ → G.Production R} {s : V} {N : ℕ}
    {w : Fin N → G.Derivation s} (hgen : StreamGenerated G Y w) (R : V) (p : G.Production R) :
    CappedSampler.count Y (batchTrace G w) R p = batchCount G w p := by
  simp only [CappedSampler.count]
  rw [countUpTo_batchTrace G hgen R p (le_refl (batchTrace G w).length)]
  rw [show (batchTrace G w).length = (batchRecord G w).length from rfl, List.take_length,
    countP_batchRecord_eq_batchCount G w p]

/-- **Under the coupling, the generator's estimator is the batch's estimator.** -/
theorem empFreq_batchTrace {Y : ∀ R : V, ℕ → G.Production R} {s : V} {N : ℕ}
    {w : Fin N → G.Derivation s} (hgen : StreamGenerated G Y w) {R : V}
    (p : G.Production R) :
    CappedSampler.empFreq Y (batchTrace G w) R p = empFreq G w R p := by
  simp only [CappedSampler.empFreq, empFreq]
  rw [count_batchTrace G hgen R p, visits_batchTrace G w]

end Edges

/-! ### The confidence box -/

section VisitConfidenceBox

variable [∀ R : V, MeasurableSpace (G.Production R)] [∀ R : V, MeasurableSingletonClass
    (G.Production R)]
variable [Nonempty ((R : V) × G.Production R)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The visit-level confidence box.** From a batch of `N` complete `s`-rooted derivations coupled
to the environment's per-rule i.i.d. draw streams of laws `P*(·|R)`, all draws jointly independent
(the hypothesis `hgen : StreamGenerated …`), with probability at least `1 − δ` (`0 < δ ≤ 1`),
simultaneously for every rule with `v_R ≥ 1` and every production,

`|P̂(p|R) − P*(p|R)| ≤ h_R = sqrt(ln(2 n_tot v_R (v_R+1)/δ)/(2 v_R))`.

Here `P̂(p|R)` is the batch's pooled relative frequency of `p`, `v_R` its pooled visit count at `R`
and `n_tot` the number of productions of all rules. The statement is read at the data-dependent
`v_R` for free: the underlying deviation event of `PricedGrammars.Estimation.PrefixDeviation`
quantifies over **all** prefix lengths, so no optional-stopping argument is invoked or needed. -/
theorem measure_tree_deviation_le {N : ℕ} {s : V}
    {Y : ∀ R : V, ℕ → Ω → G.Production R} {P : ∀ R : V, G.Production R → ℝ}
    (hindep : iIndepFun (fun rk : V × ℕ => fun ω => Y rk.1 rk.2 ω) μ)
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, μ.real {ω | Y R k ω = p} = P R p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (w : Ω → Fin N → G.Derivation s)
    (hgen : ∀ ω, StreamGenerated G (fun R k => Y R k ω) (w ω)) :
    μ {ω | ∃ (R : V) (p : G.Production R), 0 < batchVisits G (w ω) R ∧
        ConfidenceBox.radiusTel (PrefixDeviation.numParameters V G.Production) δ (batchVisits G (w
            ω) R)
          < |empFreq G (w ω) R p - P R p|}
      ≤ ENNReal.ofReal δ := by
  classical
  refine le_trans (measure_mono ?_)
    (PrefixDeviation.measure_capped_deviation_le hindep hmeas hlaw hδ0 hδ1
      (fun ω => batchTrace G (w ω))
      (fun ω => noRejection_batchTrace G (w ω)) (fun ω => inOrder_batchTrace G (w ω)))
  rintro ω ⟨R, p, hv, hdev⟩
  refine ⟨R, p, ?_, ?_⟩
  · rw [visits_batchTrace G (w ω)]
    exact hv
  · rw [visits_batchTrace G (w ω),
      show PrefixDeviation.streamAt Y ω = fun R k => Y R k ω from rfl,
      empFreq_batchTrace G (hgen ω) p]
    exact hdev

end VisitConfidenceBox

end Decide

end TreeSampleBox

end PricedGrammars
