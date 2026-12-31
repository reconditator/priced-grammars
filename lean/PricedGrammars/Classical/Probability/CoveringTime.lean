/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ENat.Lattice
public import PricedGrammars.Classical.Probability.RejectionSampling
import Mathlib.Order.BourbakiWitt

/-!
# The covering time of a finite family of events

Draw `ω 0, ω 1, ω 2, …` from a set `T` and watch a finite family of events `E i ⊆ T`, `i ∈ s`.
The covering time is the number of draws needed until every event of the family has been hit
at least once: the least `n` such that, for every `i ∈ s`, some draw among `ω 0, …, ω (n - 1)`
lies in `E i`, and `⊤` when some event is never hit. It is the many-event companion of the
first acceptance index `ProbabilityTheory.RejectionSampling.firstHit`, counted as a number of
draws, the convention of `ProbabilityTheory.RejectionSampling.costUntilAccept` at unit cost.
Everything here is pathwise, for an arbitrary sequence; no law is fixed.

## Main definitions

* `ProbabilityTheory.RejectionSampling.coverTime` — the number of draws until every event of a
  finite family has been hit, `⊤` when some event is never hit.

## Main results

* `ProbabilityTheory.RejectionSampling.coverTime_le_iff` — the covering time is at most `n`
  exactly when every event of the family is hit among the first `n` draws;
  `ProbabilityTheory.RejectionSampling.natCast_lt_coverTime_iff` — it exceeds `n` exactly when
  some event of the family is missed by the first `n` draws.
* `ProbabilityTheory.RejectionSampling.coverTime_eq_top_iff` — it is `⊤` exactly when some event
  of the family is hit by no draw.
* `ProbabilityTheory.RejectionSampling.coverTime_eq_sup` — it is the largest, over the family,
  of the first acceptance index plus one; `ProbabilityTheory.RejectionSampling.coverTime_empty`
  — the empty family is covered after no draw.
* `ProbabilityTheory.RejectionSampling.coverTime_singleton`,
  `ProbabilityTheory.RejectionSampling.coverTime_singleton_eq_costUntilAccept` — for one event,
  the covering time is the first acceptance index plus one, which is the cost until acceptance
  at unit cost.
* `ProbabilityTheory.RejectionSampling.measurableSet_coverTime_le`,
  `ProbabilityTheory.RejectionSampling.measurable_coverTime` — when every event of the family is
  measurable, the events `{covering time ≤ n}` and the covering time itself are measurable for
  the product structure on sequences.
* `ProbabilityTheory.RejectionSampling.firstHit_lt_natCast_iff` — the first acceptance index is
  below `n` exactly when some draw before `n` is accepted.

## Modeling decisions

* **Counted in draws.** The covering time counts draws, not indices: a family covered by the
  draw `ω k` and no earlier draw has covering time `k + 1`. This matches the cost until
  acceptance at unit cost, `firstHit + 1`, so the one-event covering time is that cost.
* **An indexed finite family.** The family is a `Finset` of indices `s` and a map `E` from
  indices to events, so that several indices may carry the same event and the events are read
  off any labelling (for instance, the event that a draw carries a given label). Nothing is
  assumed of `E` off `s`.
* **Never covering is `⊤`.** The covering time lives in `ℕ∞`; it is `⊤` exactly when some event
  of the family is hit by no draw.
* **Pathwise, law-free.** Nothing is assumed of `T` or of the draws; the law of a draw and the
  independence of the draws are hypotheses of the statements that use the covering time.

## Scope

* No probabilistic statement is proved here: neither the law of the covering time, nor its
  expectation, nor its finiteness almost surely under independent draws.
* The family is finite; for an infinite family the covering time is not defined here.

## Tags

covering time, coupon collector, first hitting time, rejection sampling
-/

@[expose] public section

open scoped ENNReal

namespace ProbabilityTheory.RejectionSampling

variable {T ι : Type*}

open scoped Classical in
/-- **The covering time** of the finite family of events `E i`, `i ∈ s`, along the draws `ω`:
the least number `n` of draws such that every event of the family contains one of the draws
`ω 0, …, ω (n - 1)`, and `⊤` when some event of the family contains no draw. -/
noncomputable def coverTime (s : Finset ι) (E : ι → Set T) (ω : ℕ → T) : ℕ∞ :=
  if h : ∃ n, ∀ i ∈ s, ∃ j < n, ω j ∈ E i then (Nat.find h : ℕ∞) else ⊤

/-- **The covering time is at most `n`** exactly when every event of the family is hit among the
first `n` draws. -/
theorem coverTime_le_iff (s : Finset ι) (E : ι → Set T) (ω : ℕ → T) (n : ℕ) :
    coverTime s E ω ≤ n ↔ ∀ i ∈ s, ∃ j < n, ω j ∈ E i := by
  classical
  have hmono : ∀ m ≤ n, (∀ i ∈ s, ∃ j < m, ω j ∈ E i) → ∀ i ∈ s, ∃ j < n, ω j ∈ E i :=
    fun m hm hQ i hi => (hQ i hi).imp fun j hj => ⟨lt_of_lt_of_le hj.1 hm, hj.2⟩
  unfold coverTime
  split_ifs with h
  · rw [Nat.cast_le]
    exact ⟨fun hle => hmono _ hle (by convert Nat.find_spec h),
      fun hQ => by convert Nat.find_min' h hQ⟩
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    exact fun hQ => h ⟨n, hQ⟩

/-- **The covering time exceeds `n`** exactly when some event of the family contains none of the
first `n` draws. -/
theorem natCast_lt_coverTime_iff (s : Finset ι) (E : ι → Set T) (ω : ℕ → T) (n : ℕ) :
    (n : ℕ∞) < coverTime s E ω ↔ ∃ i ∈ s, ∀ j < n, ω j ∉ E i := by
  rw [← not_le, coverTime_le_iff]
  push Not
  rfl

/-- **The covering time is `⊤`** exactly when some event of the family contains no draw. -/
theorem coverTime_eq_top_iff (s : Finset ι) (E : ι → Set T) (ω : ℕ → T) :
    coverTime s E ω = ⊤ ↔ ∃ i ∈ s, ∀ k, ω k ∉ E i := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    choose! k hk using hne
    have hcov := (coverTime_le_iff s E ω (s.sup k + 1)).mpr fun i hi =>
      ⟨k i, Nat.lt_succ_of_le (Finset.le_sup (f := k) hi), hk i hi⟩
    rw [h, top_le_iff] at hcov
    exact ENat.natCast_ne_top _ hcov
  · rintro ⟨i, hi, hmiss⟩
    induction h : coverTime s E ω using ENat.recTopCoe with
    | top => rfl
    | coe k =>
      obtain ⟨j, -, hj⟩ := (coverTime_le_iff s E ω k).mp h.le i hi
      exact absurd hj (hmiss j)

/-- **The first acceptance index is below `n`** exactly when some draw before `n` is
accepted. -/
theorem firstHit_lt_natCast_iff (A : Set T) (ω : ℕ → T) (n : ℕ) :
    firstHit A ω < n ↔ ∃ j < n, ω j ∈ A := by
  rw [← not_le, natCast_le_firstHit_iff]
  push Not
  rfl

/-- The first acceptance index plus one is at most `n` exactly when some draw before `n` is
accepted. -/
theorem firstHit_add_one_le_natCast_iff (A : Set T) (ω : ℕ → T) (n : ℕ) :
    firstHit A ω + 1 ≤ n ↔ ∃ j < n, ω j ∈ A := by
  rw [← firstHit_lt_natCast_iff]
  induction h : firstHit A ω using ENat.recTopCoe with
  | top => simp
  | coe k => exact_mod_cast Nat.succ_le_iff

/-- **The covering time is the largest first acceptance index plus one** over the family: the
family is covered once its last event to be hit is hit. -/
theorem coverTime_eq_sup (s : Finset ι) (E : ι → Set T) (ω : ℕ → T) :
    coverTime s E ω = s.sup fun i => firstHit (E i) ω + 1 := by
  have hle : ∀ n : ℕ, coverTime s E ω ≤ n ↔ (s.sup fun i => firstHit (E i) ω + 1) ≤ n := by
    intro n
    rw [coverTime_le_iff, Finset.sup_le_iff]
    exact forall₂_congr fun i _ => (firstHit_add_one_le_natCast_iff (E i) ω n).symm
  refine le_antisymm ?_ ?_
  · induction h : s.sup (fun i => firstHit (E i) ω + 1) using ENat.recTopCoe with
    | top => exact le_top
    | coe k => exact (hle k).mpr (h ▸ le_rfl)
  · induction h : coverTime s E ω using ENat.recTopCoe with
    | top => exact le_top
    | coe k => exact (hle k).mp (h ▸ le_rfl)

/-- The empty family is covered after no draw. -/
theorem coverTime_empty (E : ι → Set T) (ω : ℕ → T) : coverTime ∅ E ω = 0 := by
  rw [coverTime_eq_sup, Finset.sup_empty]
  rfl

/-- **The covering time of one event** is its first acceptance index plus one: the number of
draws spent until it is hit. -/
theorem coverTime_singleton (i : ι) (E : ι → Set T) (ω : ℕ → T) :
    coverTime {i} E ω = firstHit (E i) ω + 1 := by
  rw [coverTime_eq_sup, Finset.sup_singleton]

/-- **The covering time of one event is the cost until acceptance at unit cost.** -/
theorem coverTime_singleton_eq_costUntilAccept (i : ι) (E : ι → Set T) (ω : ℕ → T) :
    (coverTime {i} E ω : ℝ≥0∞) = costUntilAccept (fun _ => 1) (E i) ω := by
  rw [coverTime_singleton, costUntilAccept_one_eq, ENat.toENNReal_add, ENat.toENNReal_one]

/-- **The events `{covering time ≤ n}` are measurable** for the product structure on sequences,
when every event of the family is measurable. -/
theorem measurableSet_coverTime_le [MeasurableSpace T] {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (n : ℕ) :
    MeasurableSet {ω : ℕ → T | coverTime s E ω ≤ n} := by
  have hset : {ω : ℕ → T | coverTime s E ω ≤ n} =
      ⋂ i ∈ s, ⋃ j ∈ Finset.range n, {ω | ω j ∈ E i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, coverTime_le_iff, Set.mem_iInter, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun i hi =>
    Finset.measurableSet_biUnion _ fun j _ => measurable_pi_apply j (hE i hi)

/-- **The covering time is measurable** when every event of the family is measurable. -/
theorem measurable_coverTime [MeasurableSpace T] {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) : Measurable (coverTime s E) := by
  have hpi : Measurable fun ω : ℕ → T => fun i : s => firstHit (E i) ω :=
    measurable_pi_lambda _ fun i => measurable_firstHit (hE i i.2)
  have hg : Measurable fun x : s → ℕ∞ => s.attach.sup fun i => x i + 1 :=
    measurable_of_countable _
  convert hg.comp hpi using 1
  funext ω
  rw [coverTime_eq_sup, Function.comp_apply,
    Finset.sup_attach s fun i => firstHit (E i) ω + 1]

end ProbabilityTheory.RejectionSampling
