/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
import PricedGrammars.Classical.Probability.ReverseSupermartingaleLimit

/-!
# A maximal inequality for statistics of independent draws, by leaving one draw out

The law of a sequence of independent draws from one law does not change when the draws are permuted,
nor when one of them is drawn afresh. So the mean of a function of the first draws is the mean of
its average over the ways to leave one draw out. A statistic that does not depend on the order of
the first `n` draws, and whose average over the draws left out exceeds it by at most an error, is a
reverse supermartingale up to errors, and it obeys a maximal inequality with the means of the errors
in the bound.

## Main definitions

* `MeasureTheory.permutationInvariantSets` — the events of a sequence that do not change when its
  first `n` terms are permuted.

## Main results

* `MeasureTheory.lintegral_infinitePi_comp_perm`, `MeasureTheory.lintegral_infinitePi_update` — the
  draws permuted, and one draw drawn afresh.
* `MeasureTheory.mul_lintegral_eq_lintegral_sum_swap` — the mean as a mean over the draws left out.
* `MeasureTheory.mul_measure_exists_ge_le_of_leaveOneOut` — the maximal inequality of a statistic
  compared with its average over the draws left out.
* `MeasureTheory.lintegral_add_le_of_sum_swap_add_le`,
  `MeasureTheory.lintegral_le_add_of_le_sum_swap_add` — a pointwise bound of the average over the
  draws left out, integrated.

## Modeling decisions

* The draws are the coordinates of the product measure on `ℕ → D`. Leaving out the draw `i` of the
  first `m + 1` is exchanging it with the last one, `Equiv.swap i m`.
* The later information at the time `n` is `MeasureTheory.permutationInvariantSets D n`.
* The errors enter the maximal inequality through their means only.

## Scope

* The draws are independent with one law; nothing is stated for dependent draws.

## Tags

maximal inequality, independent draws, permutation, leave one out, reverse supermartingale
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### The law of a sequence of independent draws -/

section Sequence

variable {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]

/-- The law of a sequence of independent draws from one law does not change when the draws are
permuted. -/
theorem lintegral_infinitePi_comp_perm (σ : Equiv.Perm ℕ) {F : (ℕ → D) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u, F (u ∘ σ) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫⁻ u, F u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have hσ : Measurable fun u : ℕ → D => u ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have h : (Measure.infinitePi fun _ : ℕ => ρ).map (fun u : ℕ → D => u ∘ σ) =
      Measure.infinitePi fun _ : ℕ => ρ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have h1 : (fun u : ℕ → D => u ∘ σ) ⁻¹' Set.pi s t =
        Set.pi (s.map σ.toEmbedding : Finset ℕ) fun i => t (σ.symm i) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Function.comp_apply,
        Finset.mem_map_equiv]
      exact ⟨fun h i hi => by simpa using h _ hi, fun h i hi => by simpa using h (σ i) (by simpa)⟩
    rw [Measure.map_apply hσ (MeasurableSet.pi s.countable_toSet fun i _ => ht i), h1,
      Measure.infinitePi_pi _ fun i _ => ht _, Finset.prod_map]
    simp
  conv_rhs => rw [← h, lintegral_map hF hσ]

/-- One draw of a sequence of independent draws from one law may be drawn afresh. -/
theorem lintegral_infinitePi_update (j : ℕ) {F : (ℕ → D) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫⁻ u, ∫⁻ d, F (update u j d) ∂ρ ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have hup : Measurable fun z : (ℕ → D) × D => update z.1 j z.2 := measurable_update'
  have h : ((Measure.infinitePi fun _ : ℕ => ρ).prod ρ).map (fun z => update z.1 j z.2) =
      Measure.infinitePi fun _ : ℕ => ρ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have h1 : (fun z : (ℕ → D) × D => update z.1 j z.2) ⁻¹' Set.pi s t =
        Set.pi (s.erase j : Finset ℕ) t ×ˢ (if j ∈ s then t j else Set.univ) := by
      ext ⟨u, d⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => by simpa [update_of_ne hi.1] using h i hi.2, ?_⟩
        split_ifs with hj
        · simpa using h j hj
        · trivial
      · rintro ⟨h, h'⟩ i hi
        by_cases hij : i = j
        · subst hij
          simpa [hi] using h'
        · simpa [update_of_ne hij] using h i ⟨hij, hi⟩
    rw [Measure.map_apply hup (MeasurableSet.pi s.countable_toSet fun i _ => ht i), h1,
      Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht _]
    split_ifs with hj
    · rw [Finset.prod_erase_mul _ _ hj]
    · rw [Finset.erase_eq_of_notMem hj, measure_univ, mul_one]
  conv_lhs => rw [← h, lintegral_map hF hup]
  exact lintegral_prod _ (hF.comp hup).aemeasurable

/-- The mean of a function of a sequence of independent draws from one law is the mean of its
average over the draw left out of the first `m + 1`, the draw `i` exchanged with the last of them;
both sides are multiplied by `m + 1`. -/
theorem mul_lintegral_eq_lintegral_sum_swap (m : ℕ) {F : (ℕ → D) → ℝ≥0∞} (hF : Measurable F) :
    (m + 1 : ℝ≥0∞) * ∫⁻ u, F u ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫⁻ u, ∑ i ∈ range (m + 1), F (u ∘ Equiv.swap i m) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have h : ∀ i, Measurable fun u : ℕ → D => F (u ∘ Equiv.swap i m) := fun i => hF.comp
    (measurable_pi_iff.2 fun k => measurable_pi_apply (Equiv.swap i m k))
  rw [lintegral_finsetSum _ fun i _ => h i]
  simp_rw [lintegral_infinitePi_comp_perm ρ _ hF]
  simp

/-- The measurable events of a sequence that do not change when its first `n` terms are permuted. -/
@[instance_reducible]
def permutationInvariantSets (D : Type*) [MeasurableSpace D] (n : ℕ) :
    MeasurableSpace (ℕ → D) where
  MeasurableSet' A := MeasurableSet A ∧
    ∀ σ : Equiv.Perm ℕ, (∀ k, n ≤ k → σ k = k) → ∀ u : ℕ → D, u ∘ σ ∈ A ↔ u ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl A hA := ⟨hA.1.compl, fun σ hσ u => not_congr (hA.2 σ hσ u)⟩
  measurableSet_iUnion A hA := ⟨MeasurableSet.iUnion fun i => (hA i).1, fun σ hσ u => by
    simp only [Set.mem_iUnion, fun i => (hA i).2 σ hσ u]⟩

/-- **The maximal inequality of a statistic that changes little when one draw is left out**: let
`X n` be a function of a sequence that does not change when the first `n` terms are permuted, whose
average over the `n + 1` ways to leave one of the first `n + 1` terms out is at most `X (n + 1)`
plus an error `δ n`. Over independent draws from one law, if the mean of `X m` plus the means of
the errors before `m` is at most `C` for every `m`, the level `r` times the probability that some
`X n` reaches it is at most `C`. -/
theorem mul_measure_exists_ge_le_of_leaveOneOut {X δ : ℕ → (ℕ → D) → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n)) (hδ : ∀ n, Measurable (δ n))
    (hsymm : ∀ n (σ : Equiv.Perm ℕ), (∀ k, n ≤ k → σ k = k) → ∀ u, X n (u ∘ σ) = X n u)
    (hdrop : ∀ n u, ∑ i ∈ range (n + 1), X n (u ∘ Equiv.swap i n) ≤
      (n + 1 : ℝ≥0∞) * (X (n + 1) u + δ n u)) {C : ℝ≥0∞}
    (hC : ∀ m, ∫⁻ u, X m u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
      ∑ k ∈ range m, ∫⁻ u, δ k u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤ C) (r : ℝ≥0∞) :
    r * (Measure.infinitePi fun _ : ℕ => ρ) {u | ∃ n, r ≤ X n u} ≤ C := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  have hstep : ∀ n B, MeasurableSet[permutationInvariantSets D (n + 1)] B →
      ∫⁻ u in B, X n u ∂ν ≤ ∫⁻ u in B, X (n + 1) u ∂ν + ∫⁻ u, δ n u ∂ν := by
    rintro n B ⟨hB, hBσ⟩
    have h0 : (n + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have ht : (n + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    refine (ENNReal.mul_le_mul_iff_right h0 ht).1 ?_
    have hsw : ∀ i ∈ range (n + 1), ∀ u : ℕ → D,
        B.indicator (X n) (u ∘ Equiv.swap i n) =
          B.indicator (fun u => X n (u ∘ Equiv.swap i n)) u := fun i hi u => by
      have h := hBσ (Equiv.swap i n) (fun k hk => Equiv.swap_apply_of_ne_of_ne
        (by have := mem_range.1 hi; omega) (by omega)) u
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (h.2 hu)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt h.1 hu)]
    calc (n + 1 : ℝ≥0∞) * ∫⁻ u in B, X n u ∂ν
        = ∫⁻ u, ∑ i ∈ range (n + 1), B.indicator (X n) (u ∘ Equiv.swap i n) ∂ν := by
          rw [← lintegral_indicator hB, mul_lintegral_eq_lintegral_sum_swap ρ n
            ((hX n).indicator hB)]
      _ = ∫⁻ u in B, ∑ i ∈ range (n + 1), X n (u ∘ Equiv.swap i n) ∂ν := by
          rw [← lintegral_indicator hB]
          refine lintegral_congr fun u => ?_
          rw [Finset.sum_congr rfl fun i hi => hsw i hi u]
          by_cases hu : u ∈ B
          · simp only [Set.indicator_of_mem hu]
          · simp only [Set.indicator_of_notMem hu, sum_const_zero]
      _ ≤ ∫⁻ u in B, (n + 1 : ℝ≥0∞) * (X (n + 1) u + δ n u) ∂ν :=
          lintegral_mono fun u => hdrop n u
      _ = (n + 1 : ℝ≥0∞) * (∫⁻ u in B, X (n + 1) u ∂ν + ∫⁻ u in B, δ n u ∂ν) := by
          have h : Measurable fun u => X (n + 1) u + δ n u := (hX _).add (hδ _)
          rw [lintegral_const_mul _ h, lintegral_add_left (hX _)]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have hfin : ∀ m, r * ν {u | ∃ k ≤ m, r ≤ X k u} ≤ C := fun m =>
    (mul_measure_exists_ge_le_add_sum (𝒢 := permutationInvariantSets D)
      (fun a b hab A hA => ⟨hA.1, fun σ hσ => hA.2 σ fun k hk => hσ k (hab.trans hk)⟩)
      (fun n A hA => hA.1)
      (fun n A hA => ⟨hX n hA, fun σ hσ u => by simp only [Set.mem_preimage, hsymm n σ hσ u]⟩)
      hstep r m).trans (hC m)
  have hU : {u : ℕ → D | ∃ n, r ≤ X n u} = ⋃ m, {u | ∃ k ≤ m, r ≤ X k u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, k, _, h⟩ => ⟨k, h⟩⟩
  have hmono : Monotone fun m => {u : ℕ → D | ∃ k ≤ m, r ≤ X k u} :=
    fun a b hab u ⟨k, h1, h2⟩ => ⟨k, h1.trans hab, h2⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hfin

/-- The mean of a statistic of one draw times a quantity that does not read this draw is the product
of the means. Here the draws are independent, from one law. -/
theorem lintegral_apply_mul {f : D → ℝ≥0} (hf : Measurable f) (j : ℕ) {K : (ℕ → D) → ℝ≥0}
    (hK : Measurable K) (hKj : ∀ u d, K (update u j d) = K u) :
    ∫⁻ u, (f (u j) * K u : ℝ≥0) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      (∫⁻ d, f d ∂ρ) * ∫⁻ u, K u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  rw [lintegral_infinitePi_update ρ j (by fun_prop)]
  simp only [update_self, hKj, ENNReal.coe_mul]
  rw [← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr fun u => lintegral_mul_const _ (by fun_prop)

end Sequence

/-! ### Bounds of the average over the draws left out -/

section Average

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]

/-- A pointwise upper bound of the average over the terms left out, integrated: if the average of
`F` plus `A` is at most `B`, the mean of `F` plus that of `A` is at most that of `B`. Here the means
are over independent draws from one law. -/
theorem lintegral_add_le_of_sum_swap_add_le (m : ℕ) {F A B : (ℕ → D) → ℝ≥0∞} (hF : Measurable F)
    (hA : Measurable A) (hB : Measurable B)
    (h : ∀ u, ∑ i ∈ range (m + 1), F (u ∘ Equiv.swap i m) + (m + 1 : ℝ≥0∞) * A u ≤
      (m + 1 : ℝ≥0∞) * B u) :
    ∫⁻ u, F u ∂(Measure.infinitePi fun _ : ℕ => ρ) + ∫⁻ u, A u ∂(Measure.infinitePi fun _ => ρ) ≤
      ∫⁻ u, B u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  refine (ENNReal.mul_le_mul_iff_right (a := (m + 1 : ℝ≥0∞)) (by positivity) (by finiteness)).1 ?_
  rw [mul_add, mul_lintegral_eq_lintegral_sum_swap ρ m hF, ← lintegral_const_mul _ hA,
    ← lintegral_const_mul _ hB, ← lintegral_add_right _ (hA.const_mul _)]
  exact lintegral_mono h

/-- A pointwise lower bound of the average over the terms left out, integrated: if `B` is at most
the average of `F` plus `A`, the mean of `B` is at most that of `F` plus that of `A`. Here the means
are over independent draws from one law. -/
theorem lintegral_le_add_of_le_sum_swap_add (m : ℕ) {F A B : (ℕ → D) → ℝ≥0∞} (hF : Measurable F)
    (hA : Measurable A) (hB : Measurable B)
    (h : ∀ u, (m + 1 : ℝ≥0∞) * B u ≤
      ∑ i ∈ range (m + 1), F (u ∘ Equiv.swap i m) + (m + 1 : ℝ≥0∞) * A u) :
    ∫⁻ u, B u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤ ∫⁻ u, F u ∂(Measure.infinitePi fun _ => ρ) +
      ∫⁻ u, A u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  refine (ENNReal.mul_le_mul_iff_right (a := (m + 1 : ℝ≥0∞)) (by positivity) (by finiteness)).1 ?_
  rw [mul_add, mul_lintegral_eq_lintegral_sum_swap ρ m hF, ← lintegral_const_mul _ hA,
    ← lintegral_const_mul _ hB, ← lintegral_add_right _ (hA.const_mul _)]
  exact lintegral_mono h

end Average

end MeasureTheory
