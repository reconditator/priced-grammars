/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.RejectionSampling

/-!
# The law of rejection sampling under independent draws

Draw `ω 0, ω 1, ω 2, …` independently from a law `P` on a countable set `T` and keep the first
draw that lies in a set `A` of positive mass `p = P(A)`. Under the product law of the draws
(`Measure.infinitePi` of copies of `P` on `ℕ → T`):

* the first acceptance index is finite almost surely and geometric,
  `Pr(firstHit A = k) = (1 − p)^k · p`, and the number of draws spent has mean `1/p`;
* the first accepted draw has the conditional law `P(· | A)` and is independent of the index;
* the total cost of the draws spent, for a cost `c : T → [0, ∞]` per draw, has mean
  `𝔼_P[c] / p` (Wald's identity, in `[0, ∞]`; it needs no positivity of `p`).

## Main results

* `ProbabilityTheory.RejectionSampling.infinitePi_noHitBefore_inter` — the cylinder mass: no draw
  before `i` in `A`
  and draw `i` in `B` has probability `(1 − p)^i · P(B)`.
* `ProbabilityTheory.RejectionSampling.infinitePi_forall_lt_notMem` — the first `n` draws all
  miss a measurable set `A` with probability `(1 − P(A))^n`.
* `ProbabilityTheory.RejectionSampling.infinitePi_firstHit_eq_top` — never accepting is a null
  event.
* `ProbabilityTheory.RejectionSampling.infinitePi_firstHit_preimage_inter` — the joint law of the
  index and the
  accepted draw: the event `{firstHit ∈ S, firstAccepted ∈ B}` has probability
  `(Σ_{k ∈ S} (1 − p)^k) · P(A ∩ B)`.
* `ProbabilityTheory.RejectionSampling.geometric_law` — the index is finite almost surely,
  geometric, and the
  number of draws has mean `1/p`.
* `ProbabilityTheory.RejectionSampling.conditional_law` — the accepted draw has law `P(· | A)` and
  is independent of
  the index.
* `ProbabilityTheory.RejectionSampling.lintegral_costUntilAccept` — Wald's identity for the cost
  until acceptance.

## Modeling decisions

* **Countable outcomes.** The three laws are stated on a countable `T` with measurable
  singletons, so every set of outcomes and every cost is measurable and they carry no
  measurability side conditions. The cylinder masses, the probability that the first `n` draws
  all miss `A` and the null event of no acceptance hold on any measurable space, for measurable
  sets.
* **Lower integrals.** Means are lower integrals in `[0, ∞]`, so Wald's identity holds also when
  the mean cost of one draw is infinite.
* **Indices count from `0`.** The number of draws spent is `firstHit A + 1`.

## Scope

* Identically distributed draws only: the draws are copies of one law `P`.
* The first accepted draw is a junk value (`ω 0`) on the null event of no acceptance; that value
  carries no mass and the laws above do not see it.

## References

* J. von Neumann, *Various techniques used in connection with random digits*, National Bureau of
  Standards Applied Mathematics Series 12 (1951), 36–38.
* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944), 283–296.
* L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986.

## Tags

rejection sampling, geometric distribution, conditional law, independence, Wald's identity
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.RejectionSampling

variable {T : Type*}

variable [MeasurableSpace T]

/-! ### Cylinder masses under independent draws -/

variable (P : Measure T) [IsProbabilityMeasure P]

/-- **The cylinder mass.** Under independent draws from `P`, the probability that no draw before
`i` lies in `A` and draw `i` lies in `B` is `(1 − P(A))^i · P(B)`. -/
theorem infinitePi_noHitBefore_inter {A B : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (i : ℕ) :
    Measure.infinitePi (fun _ : ℕ => P) {ω | (∀ j < i, ω j ∉ A) ∧ ω i ∈ B} =
      (1 - P A) ^ i * P B := by
  have hset : {ω : ℕ → T | (∀ j < i, ω j ∉ A) ∧ ω i ∈ B} =
      Set.pi (↑(Finset.range (i + 1))) (fun j => if j < i then Aᶜ else B) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      split_ifs with hji
      · exact h1 j hji
      · obtain rfl : j = i := by omega
        exact h2
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj' := h j (by omega)
        rwa [if_pos hj] at hj'
      · have hi' := h i (by omega)
        rwa [if_neg (lt_irrefl i)] at hi'
  rw [hset, Measure.infinitePi_pi _ fun j _ => by split_ifs; exacts [hA.compl, hB],
    Finset.prod_range_succ, if_neg (lt_irrefl i),
    Finset.prod_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)],
    Finset.prod_const, Finset.card_range, prob_compl_eq_one_sub hA]

/-- **The index with the accepted draw constrained.** Under independent draws from `P`, the
probability that the first acceptance index is `k` and draw `k` lies in `B` is
`(1 − P(A))^k · P(A ∩ B)`. -/
theorem infinitePi_firstHit_eq_and_mem {A B : Set T} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = k ∧ ω k ∈ B} =
      (1 - P A) ^ k * P (A ∩ B) := by
  have hset : {ω : ℕ → T | firstHit A ω = k ∧ ω k ∈ B} =
      {ω | (∀ j < k, ω j ∉ A) ∧ ω k ∈ A ∩ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstHit_eq_coe_iff, Set.mem_inter_iff]
    tauto
  rw [hset, infinitePi_noHitBefore_inter P hA (hA.inter hB)]

/-- **Never accepting is a null event** when `A` has positive mass: it lies in the event that the
first `i` draws miss `A`, of probability `(1 − P(A))^i → 0`. Here the draws are independent from
`P`. -/
theorem infinitePi_firstHit_eq_top {A : Set T} (hA : MeasurableSet A) (hpos : P A ≠ 0) :
    Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = ⊤} = 0 := by
  have hle : ∀ i : ℕ,
      Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = ⊤} ≤ (1 - P A) ^ i := by
    intro i
    calc Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = ⊤}
        ≤ Measure.infinitePi (fun _ : ℕ => P) {ω | (∀ j < i, ω j ∉ A) ∧ ω i ∈ Set.univ} :=
          measure_mono fun ω hω =>
            ⟨fun j _ => (firstHit_eq_top_iff A ω).mp hω j, Set.mem_univ _⟩
      _ = (1 - P A) ^ i := by
          rw [infinitePi_noHitBefore_inter P hA MeasurableSet.univ, measure_univ, mul_one]
  have hlt : 1 - P A < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  exact le_antisymm
    (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Eventually.of_forall hle))
    (zero_le)

/-- **A measurable event splits over the values of the first acceptance index**, up to the null
event of no acceptance. Here the draws are independent from `P` and `P(A) > 0`. -/
theorem infinitePi_eq_tsum_firstHit {A : Set T} (hA : MeasurableSet A) (hpos : P A ≠ 0)
    {X : Set (ℕ → T)} (hX : MeasurableSet X) :
    Measure.infinitePi (fun _ : ℕ => P) X =
      ∑' k : ℕ, Measure.infinitePi (fun _ : ℕ => P) (X ∩ {ω | firstHit A ω = k}) := by
  set μ := Measure.infinitePi (fun _ : ℕ => P)
  have hnull : μ (X ∩ {ω | firstHit A ω = ⊤}) = 0 :=
    measure_mono_null Set.inter_subset_right (infinitePi_firstHit_eq_top P hA hpos)
  have hdiff : X \ {ω | firstHit A ω = ⊤} = ⋃ k : ℕ, X ∩ {ω | firstHit A ω = k} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, htop⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      exact ⟨k, hx, hk.symm⟩
    · rintro ⟨k, hx, hk⟩
      exact ⟨hx, hk ▸ ENat.natCast_ne_top k⟩
  rw [← measure_inter_add_sdiff X (measurableSet_firstHit_eq_top hA), hnull, zero_add, hdiff,
    measure_iUnion]
  · intro k l hkl
    refine Set.disjoint_left.mpr fun ω hk hl => hkl ?_
    exact Nat.cast_injective (hk.2.symm.trans hl.2)
  · exact fun k => hX.inter (measurableSet_firstHit_eq hA k)

open scoped Classical in
/-- **The joint law of the index and the accepted draw.** Under independent draws from `P` with
`P(A) > 0`, the event that the first acceptance index lies in `S` and the first accepted draw in
`B` has probability `(Σ_{k ∈ S} (1 − P(A))^k) · P(A ∩ B)`. -/
theorem infinitePi_firstHit_preimage_inter [MeasurableSingletonClass T] [Countable T]
    {A : Set T} (hA : MeasurableSet A) (hpos : P A ≠ 0) (S : Set ℕ∞) {B : Set T}
    (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ => P) (firstHit A ⁻¹' S ∩ firstAccepted A ⁻¹' B) =
      (∑' k : ℕ, if (k : ℕ∞) ∈ S then (1 - P A) ^ k else 0) * P (A ∩ B) := by
  rw [infinitePi_eq_tsum_firstHit P hA hpos
    (((measurable_firstHit hA) MeasurableSet.of_discrete).inter
      ((measurable_firstAccepted hA) hB)), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  by_cases hk : (k : ℕ∞) ∈ S
  · have hset : (firstHit A ⁻¹' S ∩ firstAccepted A ⁻¹' B) ∩ {ω | firstHit A ω = k} =
        {ω | firstHit A ω = k ∧ ω k ∈ B} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨-, hB'⟩, hh⟩
        exact ⟨hh, firstAccepted_eq_of_firstHit_eq hh ▸ hB'⟩
      · rintro ⟨hh, hB'⟩
        exact ⟨⟨hh ▸ hk, (firstAccepted_eq_of_firstHit_eq hh).symm ▸ hB'⟩, hh⟩
    rw [hset, infinitePi_firstHit_eq_and_mem P hA hB k, if_pos hk]
  · have hset : (firstHit A ⁻¹' S ∩ firstAccepted A ⁻¹' B) ∩ {ω | firstHit A ω = k} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨hS, -⟩, hh⟩
      rw [hh] at hS
      exact hk hS
    rw [hset, measure_empty, if_neg hk, zero_mul]

/-- The geometric series of the miss probability sums to `1/P(A)`. -/
theorem tsum_one_sub_pow (A : Set T) :
    ∑' k : ℕ, (1 - P A) ^ k = (P A)⁻¹ := by
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-! ### The three laws of rejection sampling -/

/-- **Wald's identity for rejection sampling.** Under independent draws from `P`, the mean total
cost of the draws up to and including the first accepted one is the mean cost of one draw divided
by `P(A)`, as lower integrals in `[0, ∞]`. No positivity of `P(A)` is needed: at `P(A) = 0` both
sides are `∞`, or both `0` when the cost vanishes almost surely. -/
theorem lintegral_costUntilAccept [MeasurableSingletonClass T] [Countable T] (A : Set T)
    (c : T → ℝ≥0∞) :
    ∫⁻ ω, costUntilAccept c A ω ∂Measure.infinitePi (fun _ : ℕ => P) = (∫⁻ t, c t ∂P) / P A := by
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  set μ := Measure.infinitePi (fun _ : ℕ => P)
  have hE : ∀ i : ℕ, MeasurableSet {ω : ℕ → T | (i : ℕ∞) ≤ firstHit A ω} :=
    fun i => (measurable_firstHit hAm)
      (MeasurableSet.of_discrete : MeasurableSet {n : ℕ∞ | (i : ℕ∞) ≤ n})
  have hterm : ∀ i : ℕ, ∫⁻ ω, (if (i : ℕ∞) ≤ firstHit A ω then c (ω i) else 0) ∂μ =
      (1 - P A) ^ i * ∫⁻ t, c t ∂P := by
    intro i
    have hind : (fun ω : ℕ → T => if (i : ℕ∞) ≤ firstHit A ω then c (ω i) else 0) =
        {ω : ℕ → T | (i : ℕ∞) ≤ firstHit A ω}.indicator fun ω => c (ω i) := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hmap : Measure.map (fun ω : ℕ → T => ω i) (μ.restrict {ω | (i : ℕ∞) ≤ firstHit A ω}) =
        (1 - P A) ^ i • P := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply (measurable_pi_apply i) hB, Measure.restrict_apply
        (measurable_pi_apply i hB), Measure.smul_apply, smul_eq_mul,
        ← infinitePi_noHitBefore_inter P hAm hB i]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        natCast_le_firstHit_iff]
      exact and_comm
    rw [hind, lintegral_indicator (hE i),
      ← lintegral_map (f := c) Measurable.of_discrete (measurable_pi_apply i), hmap,
      lintegral_smul_measure, smul_eq_mul]
  have hmeas : ∀ i : ℕ,
      AEMeasurable (fun ω : ℕ → T => if (i : ℕ∞) ≤ firstHit A ω then c (ω i) else 0) μ :=
    fun i => (Measurable.ite (hE i) (Measurable.of_discrete.comp (measurable_pi_apply i))
      measurable_const).aemeasurable
  simp only [costUntilAccept]
  rw [lintegral_tsum hmeas]
  simp only [hterm]
  rw [ENNReal.tsum_mul_right, tsum_one_sub_pow P A, div_eq_mul_inv, mul_comm]

/-- **The first acceptance index is finite almost surely and geometric.** Under independent draws
from `P` with `P(A) > 0`: no acceptance is a null event, the index is `k` with probability
`(1 − P(A))^k · P(A)`, and the number of draws spent, `firstHit A + 1`, has mean `1/P(A)`. -/
theorem geometric_law [MeasurableSingletonClass T] [Countable T] (A : Set T) (hA : 0 < P A) :
    Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = ⊤} = 0 ∧
    (∀ k : ℕ, Measure.infinitePi (fun _ : ℕ => P) {ω | firstHit A ω = k} =
      (1 - P A) ^ k * P A) ∧
    ∫⁻ ω, ((firstHit A ω : ℝ≥0∞) + 1) ∂Measure.infinitePi (fun _ : ℕ => P) = (P A)⁻¹ := by
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  refine ⟨infinitePi_firstHit_eq_top P hAm hA.ne', fun k => ?_, ?_⟩
  · have hset : {ω : ℕ → T | firstHit A ω = k} = {ω | firstHit A ω = k ∧ ω k ∈ Set.univ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [hset, infinitePi_firstHit_eq_and_mem P hAm MeasurableSet.univ k, Set.inter_univ]
  · simp only [← costUntilAccept_one_eq]
    rw [lintegral_costUntilAccept P A, lintegral_const, measure_univ, mul_one, one_div]

/-- **The first accepted draw has the conditional law and is independent of the index.** Under
independent draws from `P` with `P(A) > 0`, the first accepted draw has law `P(· | A)`, and it is
independent of the first acceptance index. -/
theorem conditional_law [MeasurableSingletonClass T] [Countable T] (A : Set T) (hA : 0 < P A) :
    Measure.map (firstAccepted A) (Measure.infinitePi fun _ : ℕ => P) = cond P A ∧
    IndepFun (firstHit A) (firstAccepted A) (Measure.infinitePi fun _ : ℕ => P) := by
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  have hpos : P A ≠ 0 := hA.ne'
  have hlaw : ∀ {B : Set T}, MeasurableSet B →
      Measure.infinitePi (fun _ : ℕ => P) (firstAccepted A ⁻¹' B) = (P A)⁻¹ * P (A ∩ B) := by
    intro B hB
    have h := infinitePi_firstHit_preimage_inter P hAm hpos Set.univ hB
    rw [Set.preimage_univ, Set.univ_inter] at h
    rw [h]
    simp only [Set.mem_univ, if_true, tsum_one_sub_pow]
  refine ⟨Measure.ext fun B hB => ?_, ?_⟩
  · rw [Measure.map_apply (measurable_firstAccepted hAm) hB, cond_apply hAm, hlaw hB]
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B _ hB
    have hS := infinitePi_firstHit_preimage_inter P hAm hpos S MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at hS
    rw [infinitePi_firstHit_preimage_inter P hAm hpos S hB, hS, hlaw hB, mul_assoc,
      ← mul_assoc (P A), ENNReal.mul_inv_cancel hpos (measure_ne_top P A), one_mul]

open Finset in
/-- **No hit among the first `n` draws.** Under independent draws from `P`, the first `n` draws
all miss the measurable set `A` with probability `(1 − P(A))^n`. -/
theorem infinitePi_forall_lt_notMem {T : Type*} [MeasurableSpace T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] {A : Set T} (hA : MeasurableSet A) (n : ℕ) :
    (MeasureTheory.Measure.infinitePi fun _ ↦ P : Set (ℕ → T) → ENNReal) {ω | ∀ j < n, ω j ∉ A} =
    ((1 : ENNReal) - (P : Set T → ENNReal) A) ^ n := by
  have h := infinitePi_noHitBefore_inter P hA MeasurableSet.univ n
  simpa only [Set.mem_univ, and_true, measure_univ, mul_one] using h

end ProbabilityTheory.RejectionSampling
