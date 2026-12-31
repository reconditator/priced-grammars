/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Rejection sampling: the first accepted draw of a sequence

Draw `ω 0, ω 1, ω 2, …` from a set `T` and keep the first draw that lies in a set `A`. This file
names the three quantities of that procedure, pathwise, for an arbitrary sequence: the index of
the first draw in `A`, the first accepted draw itself, and the total cost of the draws spent up to
and including it. No law is fixed here; a law of the draws (independent, identically distributed)
is put on `ℕ → T` by the statements that use these objects.

## Main definitions

* `ProbabilityTheory.RejectionSampling.firstHit` — the index (counting from `0`) of the first draw
  in `A`, `⊤` when
  no draw lies in `A`.
* `ProbabilityTheory.RejectionSampling.firstAccepted` — the first draw in `A`.
* `ProbabilityTheory.RejectionSampling.costUntilAccept` — the total cost of the draws up to and
  including the first
  draw in `A`.

## Main results

* `ProbabilityTheory.RejectionSampling.firstHit_eq_coe_iff`,
  `ProbabilityTheory.RejectionSampling.firstHit_eq_top_iff` — the first
  index is `k` exactly when draw `k` is in `A` and no earlier one is; it is `⊤` exactly when no
  draw is in `A`.
* `ProbabilityTheory.RejectionSampling.firstAccepted_eq_of_firstHit_eq` — the first accepted draw is
  the draw at
  the first index.
* `ProbabilityTheory.RejectionSampling.costUntilAccept_of_firstHit_eq`,
  `ProbabilityTheory.RejectionSampling.costUntilAccept_of_firstHit_eq_top` — the cost is the finite
  sum over the
  draws `0, …, k` when the first index is `k`, and the sum over all draws when there is none.
* `ProbabilityTheory.RejectionSampling.measurableSet_firstHit_eq` — each level set of the first
  index is
  measurable for the product structure on sequences when `A` is measurable;
  `ProbabilityTheory.RejectionSampling.measurableSet_firstHit_eq_top`,
  `ProbabilityTheory.RejectionSampling.measurable_firstHit`,
  `ProbabilityTheory.RejectionSampling.measurable_firstAccepted` — so is the event of never
  accepting, and the first
  index and (on a countable `T`) the first accepted draw are measurable.
* `ProbabilityTheory.RejectionSampling.natCast_le_firstHit_iff`,
  `ProbabilityTheory.RejectionSampling.firstAccepted_eq_apply_toNat`,
  `ProbabilityTheory.RejectionSampling.costUntilAccept_one_eq` — the first index is at least `i`
  exactly when no
  earlier draw is in `A`; the first accepted draw read at the first index; at unit cost the cost
  is the number of draws spent.

## Modeling decisions

* **Indices count from `0`.** The draws are a sequence `ℕ → T`; the first index is the least `k`
  with `ω k ∈ A`, so the number of draws spent is `firstHit A ω + 1`.
* **Never accepting is an honest value where it can be.** The first index lives in `ℕ∞` and is
  `⊤` when no draw lies in `A`; the cost is then the total over all draws. The first accepted draw
  must be a point of `T`: its junk value is `ω 0` when no draw lies in `A` (an event of
  probability zero under independent draws from a law with `P(A) > 0`).
* **Pathwise, law-free.** Nothing is assumed of `T` or of the draws; countability of `T`, the
  law of a draw and independence are hypotheses of the statements about the procedure. The
  procedure edits no law: it reads the draws and discards those outside `A`.

## Scope

* No probabilistic statement is proved here: neither the geometric law of the first index, nor
  the conditional law of the first accepted draw, nor the expected cost.

## Tags

rejection sampling, first hitting time, geometric distribution, conditioning
-/

@[expose] public section

open scoped ENNReal

namespace ProbabilityTheory.RejectionSampling

variable {T : Type*}

open scoped Classical in
/-- **The first acceptance index** of the draws `ω` for the set `A`: the least `k` (counting from
`0`) with `ω k ∈ A`, and `⊤` when no draw lies in `A`. -/
noncomputable def firstHit (A : Set T) (ω : ℕ → T) : ℕ∞ :=
  if h : ∃ k, ω k ∈ A then (Nat.find h : ℕ∞) else ⊤

open scoped Classical in
/-- **The first accepted draw**: the draw at the first acceptance index. Junk value: `ω 0` when no
draw lies in `A`. -/
noncomputable def firstAccepted (A : Set T) (ω : ℕ → T) : T :=
  if h : ∃ k, ω k ∈ A then ω (Nat.find h) else ω 0

/-- **The cost spent until acceptance**: the total of the cost `c` over the draws up to and
including the first draw in `A`, and over all draws when no draw lies in `A`. -/
noncomputable def costUntilAccept (c : T → ℝ≥0∞) (A : Set T) (ω : ℕ → T) : ℝ≥0∞ :=
  ∑' i : ℕ, if (i : ℕ∞) ≤ firstHit A ω then c (ω i) else 0

/-- The first acceptance index is `k` exactly when draw `k` lies in `A` and no earlier draw
does. -/
theorem firstHit_eq_coe_iff (A : Set T) (ω : ℕ → T) (k : ℕ) :
    firstHit A ω = k ↔ ω k ∈ A ∧ ∀ j < k, ω j ∉ A := by
  classical
  unfold firstHit
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
  · simp only [ENat.top_ne_natCast, false_iff, not_and]
    exact fun hk => absurd ⟨k, hk⟩ h

/-- The first acceptance index is `⊤` exactly when no draw lies in `A`. -/
theorem firstHit_eq_top_iff (A : Set T) (ω : ℕ → T) :
    firstHit A ω = ⊤ ↔ ∀ k, ω k ∉ A := by
  classical
  unfold firstHit
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact fun k hk => h ⟨k, hk⟩

/-- The first accepted draw is the draw at the first acceptance index. -/
theorem firstAccepted_eq_of_firstHit_eq {A : Set T} {ω : ℕ → T} {k : ℕ}
    (h : firstHit A ω = k) : firstAccepted A ω = ω k := by
  classical
  have hk := (firstHit_eq_coe_iff A ω k).mp h
  have hex : ∃ j, ω j ∈ A := ⟨k, hk.1⟩
  rw [firstAccepted, dif_pos hex, (Nat.find_eq_iff hex).mpr hk]

/-- When the first acceptance index is `k`, the cost is the total over the draws `0, …, k`. -/
theorem costUntilAccept_of_firstHit_eq (c : T → ℝ≥0∞) {A : Set T} {ω : ℕ → T} {k : ℕ}
    (h : firstHit A ω = k) :
    costUntilAccept c A ω = ∑ i ∈ Finset.range (k + 1), c (ω i) := by
  rw [costUntilAccept, h, tsum_eq_sum (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
  · intro i hi
    rw [if_neg]
    rw [Finset.mem_range, not_lt] at hi
    exact fun hle => absurd (Nat.cast_le.mp hle) (by omega)

/-- When no draw lies in `A`, the cost is the total over all draws. -/
theorem costUntilAccept_of_firstHit_eq_top (c : T → ℝ≥0∞) {A : Set T} {ω : ℕ → T}
    (h : firstHit A ω = ⊤) : costUntilAccept c A ω = ∑' i, c (ω i) := by
  rw [costUntilAccept, h]
  simp only [le_top, if_true]

/-- **The level sets of the first acceptance index are measurable** for the product structure on
sequences, when `A` is measurable. -/
theorem measurableSet_firstHit_eq [MeasurableSpace T] {A : Set T} (hA : MeasurableSet A)
    (k : ℕ) : MeasurableSet {ω : ℕ → T | firstHit A ω = k} := by
  have hset : {ω : ℕ → T | firstHit A ω = k} =
      {ω | ω k ∈ A} ∩ ⋂ j ∈ Finset.range k, {ω | ω j ∉ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstHit_eq_coe_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
  rw [hset]
  refine (measurable_pi_apply k hA).inter (Finset.measurableSet_biInter _ fun j _ => ?_)
  exact (measurable_pi_apply j hA).compl

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- **At the unit cost, the cost until acceptance is the number of draws spent**, `firstHit + 1`,
and `⊤` when no draw is accepted. -/
theorem costUntilAccept_one_eq {T : Type*} (A : Set T) (ω : ℕ → T) :
    ProbabilityTheory.RejectionSampling.costUntilAccept (fun _ ↦ (1 : ENNReal)) A ω =
    (↑(ProbabilityTheory.RejectionSampling.firstHit A ω) : ENNReal) + (1 : ENNReal) := by
  induction h : firstHit A ω using ENat.recTopCoe with
  | top =>
    rw [costUntilAccept_of_firstHit_eq_top _ h, ENat.toENNReal_top, top_add]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe k =>
    rw [costUntilAccept_of_firstHit_eq _ h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ENat.toENNReal_coe, Nat.cast_add, Nat.cast_one]

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- **The first accepted draw is the draw at the index read as a natural number**; on no
acceptance the index is `⊤`, read as `0`, which is the junk value `ω 0`. -/
theorem firstAccepted_eq_apply_toNat {T : Type*} (A : Set T) (ω : ℕ → T) :
    ProbabilityTheory.RejectionSampling.firstAccepted A ω = ω
    (ProbabilityTheory.RejectionSampling.firstHit A ω).toNat := by
  induction h : firstHit A ω using ENat.recTopCoe with
  | top =>
    have hno : ¬ ∃ k, ω k ∈ A := fun ⟨k, hk⟩ => (firstHit_eq_top_iff A ω).mp h k hk
    rw [ENat.toNat_top]
    unfold firstAccepted
    rw [dif_neg hno]
  | coe k => rw [ENat.toNat_natCast, firstAccepted_eq_of_firstHit_eq h]

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- The event that no draw is accepted is measurable when `A` is. -/
theorem measurableSet_firstHit_eq_top {T : Type*} [MeasurableSpace T] {A : Set T}
    (hA : MeasurableSet A) : MeasurableSet {ω | ProbabilityTheory.RejectionSampling.firstHit A
    ω = ⊤} := by
  have hset : {ω : ℕ → T | firstHit A ω = ⊤} = ⋂ k, {ω | ω k ∈ Aᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstHit_eq_top_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [hset]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k hA.compl

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- **The first acceptance index is measurable** when `A` is. -/
theorem measurable_firstHit {T : Type*} [MeasurableSpace T] {A : Set T} (hA : MeasurableSet A) :
    Measurable (ProbabilityTheory.RejectionSampling.firstHit A) := by
  refine measurable_to_countable' fun n => ?_
  induction n using ENat.recTopCoe with
  | top => exact measurableSet_firstHit_eq_top hA
  | coe k => exact measurableSet_firstHit_eq hA k

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- **The first accepted draw is measurable**, on a countable type with measurable singletons,
when `A` is measurable. -/
theorem measurable_firstAccepted {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {A : Set T} (hA : MeasurableSet A) : Measurable
    (ProbabilityTheory.RejectionSampling.firstAccepted A) := by
  refine measurable_to_countable' fun t => ?_
  have hset : firstAccepted A ⁻¹' {t} =
      ⋃ n : ℕ, (fun ω : ℕ → T => (firstHit A ω).toNat) ⁻¹' {n} ∩ {ω | ω n ∈ ({t} : Set T)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, firstAccepted_eq_apply_toNat,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    ((Measurable.of_discrete.comp (measurable_firstHit hA)) (measurableSet_singleton n)).inter
      (measurable_pi_apply n (measurableSet_singleton t))

open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
/-- **The first acceptance index is at least `i`** exactly when no draw before `i` lies in
`A`. -/
theorem natCast_le_firstHit_iff {T : Type*} (A : Set T) (ω : ℕ → T) (i : ℕ) : (↑i : ℕ∞) ≤
    ProbabilityTheory.RejectionSampling.firstHit A ω ↔ ∀ j < i, ω j ∉ A := by
  induction h : firstHit A ω using ENat.recTopCoe with
  | top => exact ⟨fun _ j _ => (firstHit_eq_top_iff A ω).mp h j, fun _ => le_top⟩
  | coe k =>
    obtain ⟨hk, hlt⟩ := (firstHit_eq_coe_iff A ω k).mp h
    rw [Nat.cast_le]
    exact ⟨fun hik j hj => hlt j (lt_of_lt_of_le hj hik),
      fun hall => not_lt.mp fun hki => hall k hki hk⟩

end ProbabilityTheory.RejectionSampling
