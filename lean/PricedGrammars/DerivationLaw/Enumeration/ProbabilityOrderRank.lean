/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SizeEnumeration
import PricedGrammars.Classical.Order.PredecessorCount
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The derivations in order of probability, and a finite certificate for the first ones

Fix proper, strictly positive, subcritical rows `Q` and order the derivations from a start `s` by
decreasing probability `τ.prob Q`, ties broken by the global index (`SizeEnumeration.ProbBefore`).
Only finitely many derivations have probability at least a given `ε > 0` (the probabilities sum to
one), so every derivation has finitely many predecessors in this order, and the probability rank
(`SizeEnumeration.probRank`, the number of predecessors) numbers the derivations `0, 1, 2, …`
without gaps: the `k`-th most probable derivation exists for every `k` below the number of
derivations.

The first `k` of the order can be certified from a finite search. Among the derivations of size at
most `L`, take the `k` first in the order (`SizeEnumeration.probRankUpTo`). A derivation longer than
`L` has probability at most the tail mass `P(|τ| > L)`; so if each of the `k` beats a number `T`
bounding the tail mass from above, nothing longer than `L` can come before them, and they are the
first `k` of the whole order. The tail mass is `1 − Σ_{n ≤ L} P(|τ| = n)` and decreases to `0`, so
for every `k` up to the number of derivations some `L` certifies the first `k`.

## Main results

* `SizeEnumeration.finite_setOf_le_prob` — the derivations of probability at least `ε > 0` are
  finitely many.
* `SizeEnumeration.finite_probBefore` — every derivation has finitely many predecessors in the
  probability order.
* Read at the probability order, the probability rank is injective with range the initial segment
  below the number of derivations (all of `ℕ` when they are infinitely many); the order-theoretic
  facts (`Order.injective_natCard`, `Order.range_natCard_eq_Iio`, `Order.surjective_natCard`) are
  proved in `PricedGrammars.Classical.Order.PredecessorCount`.
* `SizeEnumeration.prob_le_toReal_derivationMeasure` — a derivation's probability is at most the
  mass of any set of derivations containing it.
* `SizeEnumeration.derivationMeasure_lt_nodeCount_eq` — the tail mass is `1` minus the masses of
  the sizes up to `L`.
* `SizeEnumeration.tendsto_derivationMeasure_lt_nodeCount` — the tail mass tends to `0`.
* `SizeEnumeration.setOf_probRank_lt_eq` — the certificate: the first `k` of size at most `L`,
  when they all beat a bound on the tail mass, are the first `k` of the order.
* `SizeEnumeration.exists_certifying_size` — some size certifies the first `k`, for every `k`
  up to the number of derivations.
* `SizeEnumeration.injective_probRank`, `SizeEnumeration.surjective_probRank` — the rank in the
  order of decreasing likelihood is injective, and onto the naturals when there are infinitely many
  derivations.

## Modeling decisions

* **Probabilities are read, never edited.** The order compares the likelihoods `τ.prob Q` of the
  rows `Q` (the pricing output); the masses are those of `G.derivationMeasure Q hQp s`.
* **The probability order is registered as a strict total order** (`IsStrictTotalOrder`), so the
  order-theoretic counting of `PredecessorCount` applies to `probRank` and `probRankUpTo` as they
  are defined, with no restatement.
* **The certificate is stated at any real `T` bounding the tail mass from above**, so an
  outward-rounded reading of the tail certifies as well as the exact one.

## Scope

* The rows are proper, strictly positive and subcritical: positivity makes every probability a
  positive threshold, subcriticality makes the probabilities sum to one. No property of the
  grammar beyond these is used.
* No algorithm is analysed: the statements say what a search over sizes certifies and that it
  stops, not how long it runs.

## Tags

probability order, most probable derivations, rank, tail mass, certificate, enumeration
-/

@[expose] public section

namespace PricedGrammars

namespace SizeEnumeration

open DerivationLaw DerivationSizeCount MeasureTheory Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Few derivations are likely -/

/-- **Few derivations are likely**: at proper subcritical rows, the derivations from `s` of
probability at least `ε > 0` are finitely many (the probabilities sum to one). -/
theorem finite_setOf_le_prob {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (s : V) {ε : ℝ} (hε : 0 < ε) :
    {τ : G.Derivation s | ε ≤ τ.prob Q}.Finite := by
  have hsum : Summable fun τ : G.Derivation s => τ.prob Q := by
    by_contra h
    have h0 := tsum_eq_zero_of_not_summable h
    rw [Skeleton.tsum_prob_eq_one hQp hQsub s] at h0
    exact one_ne_zero h0
  have hfin := ProbabilityTheory.Occupancy.finite_heavySet hsum (one_div_pos.mpr hε)
  convert hfin using 1
  ext τ
  rw [ProbabilityTheory.Occupancy.mem_heavySet_iff, one_div_one_div]
  rfl

/-- **Every derivation has finitely many predecessors in the probability order**, at proper,
strictly positive, subcritical rows: a predecessor is at least as likely, and the derivation's
own probability is a positive threshold. -/
theorem finite_probBefore {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (o : EnumOrder G) {s : V} (τ : G.Derivation s) :
    Finite {τ' : G.Derivation s // ProbBefore o Q τ' τ} := by
  have hfin := finite_setOf_le_prob hQp hQsub s (RootConditioning.prob_pos hQpos τ)
  refine Set.finite_coe_iff (s := {τ' | ProbBefore o Q τ' τ}) |>.mpr (hfin.subset ?_)
  intro τ' h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge


/-! ### The tail mass -/

/-- **A derivation is at most as likely as any set containing it**: at proper subcritical rows,
`P(τ) ≤ P(A)` read in `ℝ`, for every set `A` of derivations with `τ ∈ A`. -/
theorem prob_le_toReal_derivationMeasure {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} {A : Set (G.Derivation s)} {τ : G.Derivation s}
    (hτ : τ ∈ A) : τ.prob Q ≤ (G.derivationMeasure Q hQp s A).toReal := by
  have := Skeleton.isProbabilityMeasure_derivationMeasure hQp hQsub s
  rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ← RootConditioning.derivationMeasure_singleton G hQp hQsub τ]
  exact measure_mono (Set.singleton_subset_iff.mpr hτ)

/-- **The tail mass is one minus the masses of the short sizes**: at proper subcritical rows,
`P(|τ| > L) = 1 − Σ_{n ≤ L} P(|τ| = n)` in `[0, ∞]`. -/
theorem derivationMeasure_lt_nodeCount_eq {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (s : V) (L : ℕ) :
    G.derivationMeasure Q hQp s {τ | L < nodeCount τ} =
      1 - ∑ n ∈ Finset.range (L + 1), G.derivationMeasure Q hQp s {τ | nodeCount τ = n} := by
  have := Skeleton.isProbabilityMeasure_derivationMeasure hQp hQsub s
  have hcompl : {τ : G.Derivation s | L < nodeCount τ} = {τ | nodeCount τ ≤ L}ᶜ := by
    ext τ
    exact (not_le (a := nodeCount τ) (b := L)).symm
  have hunion : {τ : G.Derivation s | nodeCount τ ≤ L} =
      ⋃ n ∈ Finset.range (L + 1), {τ | nodeCount τ = n} := by
    ext τ
    simp
  rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.of_discrete), hunion,
    measure_biUnion_finset _ fun _ _ => MeasurableSet.of_discrete]
  intro m _ n _ hmn
  exact Set.disjoint_left.mpr fun τ hm hn => hmn (hm.symm.trans hn)

/-- **The tail mass tends to zero**: at proper subcritical rows, `P(|τ| > L) → 0` as `L → ∞`. -/
theorem tendsto_derivationMeasure_lt_nodeCount {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (s : V) :
    Tendsto (fun L : ℕ => G.derivationMeasure Q hQp s {τ | L < nodeCount τ}) atTop (𝓝 0) := by
  have := Skeleton.isProbabilityMeasure_derivationMeasure hQp hQsub s
  have hinter : (⋂ L : ℕ, {τ : G.Derivation s | L < nodeCount τ}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun τ hτ =>
      lt_irrefl (nodeCount τ) (Set.mem_iInter.mp hτ (nodeCount τ))
  have h := tendsto_measure_iInter_atTop (μ := G.derivationMeasure Q hQp s)
    (s := fun L : ℕ => {τ : G.Derivation s | L < nodeCount τ})
    (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
    (fun _ _ hab _ hτ => lt_of_le_of_lt hab hτ) ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at h
  exact h

/-! ### The certificate -/

/-- **The certificate.** At proper, strictly positive, subcritical rows, let `T` bound the tail
mass `P(|τ| > L)` from above, let at least `k` derivations have size at most `L`, and let every
derivation of size at most `L` with fewer than `k` predecessors of size at most `L` have
probability above `T`. Then the derivations with probability rank below `k` are exactly those of
size at most `L` with fewer than `k` predecessors of size at most `L`. -/
theorem setOf_probRank_lt_eq {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (o : EnumOrder G) {s : V} {L k : ℕ} {T : ℝ}
    (hT : (G.derivationMeasure Q hQp s {τ | L < nodeCount τ}).toReal ≤ T)
    (hk : k ≤ sizeCount G s L)
    (hbeat : ∀ τ : G.Derivation s, nodeCount τ ≤ L → probRankUpTo o Q L τ < k → T < τ.prob Q) :
    {τ : G.Derivation s | probRank o Q τ < k} =
      {τ | nodeCount τ ≤ L ∧ probRankUpTo o Q L τ < k} :=
  Order.setOf_natCard_lt_eq (finite_probBefore hQp hQpos hQsub o)
    (p := fun τ : G.Derivation s => nodeCount τ ≤ L) hk
    fun a ha hka c hc => Or.inl (calc
      c.prob Q ≤ (G.derivationMeasure Q hQp s {τ | L < nodeCount τ}).toReal :=
        prob_le_toReal_derivationMeasure hQp hQsub
          (lt_of_not_ge (show ¬ nodeCount c ≤ L from hc))
      _ ≤ T := hT
      _ < a.prob Q := hbeat a ha hka)

/-- **Some size certifies the first `k`.** At proper, strictly positive, subcritical rows, for
every `k` up to the number of derivations from `s`, some size `L` has at least `k` derivations
of size at most `L`, and the first `k` of those in the probability order are all strictly more
likely than the tail mass `P(|τ| > L)`. -/
theorem exists_certifying_size {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) (o : EnumOrder G) (s : V) {k : ℕ}
    (hk : (k : ℕ∞) ≤ ENat.card (G.Derivation s)) :
    ∃ L : ℕ, k ≤ sizeCount G s L ∧
      ∀ τ : G.Derivation s, nodeCount τ ≤ L → probRankUpTo o Q L τ < k →
        (G.derivationMeasure Q hQp s {τ' | L < nodeCount τ'}).toReal < τ.prob Q := by
  have hfin := finite_probBefore hQp hQpos hQsub o (s := s)
  have hrange : ∀ m < k, ∃ a : G.Derivation s, Nat.card {x // ProbBefore o Q x a} = m :=
    fun _ hm => Order.exists_natCard_eq_of_lt hfin hk hm
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨0, Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨σ, hσ⟩ := hrange (k - 1) (by omega)
  obtain ⟨L, hL⟩ := ((tendsto_derivationMeasure_lt_nodeCount hQp hQsub s).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (RootConditioning.prob_pos hQpos σ)))).exists
  have hLσ := ENNReal.toReal_lt_of_lt_ofReal hL
  have hsub : ∀ a : G.Derivation s, Nat.card {x // ProbBefore o Q x a} < k →
      nodeCount a ≤ L := by
    intro a ha
    by_contra hla
    have hlong : a ∈ {τ : G.Derivation s | L < nodeCount τ} :=
      lt_of_not_ge (show ¬ nodeCount a ≤ L from hla)
    have hσa := Order.natCard_lt_natCard hfin (Or.inl
      (lt_of_le_of_lt (prob_le_toReal_derivationMeasure hQp hQsub hlong) hLσ) :
        ProbBefore o Q σ a)
    omega
  refine ⟨L, Order.le_natCard_of_forall hfin hrange hsub, fun τ _ hτk => ?_⟩
  have hτ := Order.natCard_lt_of_natCard_and_lt hfin hrange hsub hτk
  refine lt_of_lt_of_le hLσ ?_
  rcases eq_or_ne τ σ with rfl | hne
  · exact le_rfl
  rcases probBefore_trichotomous o Q hne with (h | ⟨h, -⟩) | h
  · exact h.le
  · exact h.ge
  · have hστ := Order.natCard_lt_natCard hfin h
    omega


section

open scoped BigOperators ENNReal

/-- At proper, strictly positive, subcritical rows the rank of a derivation in the order of
decreasing likelihood is injective. -/
theorem injective_probRank {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (o : EnumOrder G) {s : V} :
    Function.Injective (probRank o Q : G.Derivation s → ℕ) :=
  Order.injective_natCard (finite_probBefore hQp hQpos hQsub o)

/-- At proper, strictly positive, subcritical rows, with infinitely many derivations from the
start, every natural number is the rank of a derivation. -/
theorem surjective_probRank {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (o : EnumOrder G) {s : V} (h : Infinite (G.Derivation s)) :
    Function.Surjective (probRank o Q : G.Derivation s → ℕ) :=
  Order.surjective_natCard (finite_probBefore hQp hQpos hQsub o)

end

end SizeEnumeration

end PricedGrammars
