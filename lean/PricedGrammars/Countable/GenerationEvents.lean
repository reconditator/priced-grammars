/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw

/-!
# A generation of the derivation tree: nonempty, its size, and two or more nodes

Three readings of generation `n` of the derivation tree of a proper law, from a start rule `R`,
on every countable skeleton. The derivation has a node at depth `n` with probability
`1 − heightMass n R`; the expected number of nodes at depth `n` is the row sum
`(M^n 𝟙)(R)` of the `n`-th power of the mean matrix; and the probability of two or more nodes at
depth `n` is at most the excess of that expectation over the probability of one node at least.
The last reading turns a conditioned mean tending to one into a conditioned law of the generation
size tending to the point mass at one: for every normalisation `a` and every `|φ| ≤ M`, the
expectation of `φ(#generation n/a)` on the event of a nonempty generation differs from
`P(generation n ≠ ∅)·φ(1/a)` by at most `2M·P(#generation n ≥ 2)`.

## Main results

* `PricedGrammars.CountableSkeleton.productionArrayLaw_generation_ne_empty` —
  `P(generation n ≠ ∅) = 1 − heightMass n R`.
* `PricedGrammars.CountableSkeleton.lintegral_card_generation` —
  `𝔼[#generation n] = (M^n 𝟙)(R)`, in `[0, ∞]`.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_two_le_card_generation_add_le` —
  `P(#generation n ≥ 2) + P(generation n ≠ ∅) ≤ 𝔼[#generation n]`.
* `PricedGrammars.CountableSkeleton.abs_setIntegral_comp_card_generation_sub_le` —
  `|𝔼[φ(#generation n/a) ; generation n ≠ ∅] − P(generation n ≠ ∅)·φ(1/a)| ≤
  2M·P(#generation n ≥ 2)` for every `a` and every `φ` with `|φ| ≤ M`.
* `PricedGrammars.CountableSkeleton.measurableSet_generation_mem`,
  `PricedGrammars.CountableSkeleton.measurable_comp_generation` — every event about, and every
  function of, generation `n` is measurable.

## Modeling decisions

* The tree law is the production array of the proper law
  (`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`); generation `n` is
  `MarkedGaltonWatson.generation` of the reference multisets, a finite set of addresses at depth
  `n`.
* Height is counted in nodes, so "generation `n` empty" is "height at most `n`"
  (`PricedGrammars.CountableSkeleton.productionArrayLaw_generation_eq_empty`).

## Scope

Every statement holds for every proper law on a skeleton with countably many rules (the
measurability of the nodes at each depth uses countability); nothing here is asymptotic.

## Tags

derivation tree, generation, height, expected generation size, many-to-one
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} [Countable V] {G : CountableSkeleton V}

/-- Every event about generation `n` of the tree from `R` (a set of finite sets of addresses) is
measurable for the production array. -/
theorem measurableSet_generation_mem (n : ℕ) (R : V) (P : Finset (Address V) → Prop) :
    MeasurableSet {ω : Sample G.Production | P (generation G.mult n R ω)} := by
  have h : {ω : Sample G.Production | P (generation G.mult n R ω)} =
      ⋃ t ∈ {t | P t}, {ω | generation G.mult n R ω = t} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t _ =>
    (filtration.le n) _ (measurableSet_generation_eq measurableChildren_mult n R t)

/-- **A node at depth `n`**: generation `n` of the derivation tree from `R` is nonempty, under a
proper law, with probability `1 − heightMass n R`. -/
theorem productionArrayLaw_generation_ne_empty (Q : G.ProperLaw) (n : ℕ) (R : V) :
    Q.productionArrayLaw {ω | generation G.mult n R ω ≠ ∅} = 1 - G.heightMass Q.rows n R := by
  have hm : MeasurableSet {ω : Sample G.Production | generation G.mult n R ω = ∅} :=
    (filtration.le n) _ (measurableSet_generation_eq measurableChildren_mult n R ∅)
  rw [← productionArrayLaw_generation_eq_empty, ← prob_compl_eq_one_sub hm]
  rfl

/-- **The expected size of generation `n`** is the row sum `(M^n 𝟙)(R)` of the `n`-th power of the
mean matrix, in `[0, ∞]`, under a proper law. -/
theorem lintegral_card_generation (Q : G.ProperLaw) (n : ℕ) (R : V) :
    ∫⁻ ω, ((generation G.mult n R ω).card : ℝ≥0∞) ∂Q.productionArrayLaw =
      (G.meanMatrix Q.rows ^ n • fun _ => (1 : ℝ≥0∞)) R := by
  have h := lintegral_sum_generation Q.productionMeasure measurableChildren_mult
    (f := fun _ _ => (1 : ℝ≥0∞)) (fun _ => measurable_const) n R
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, lintegral_const, measure_univ] at h
  rw [ProperLaw.productionArrayLaw, h, meanMatrix_offspringLaw_mult]

/-- **Two or more nodes at depth `n`**: `P(#generation n ≥ 2) + P(generation n ≠ ∅)` is at most the
expected size of generation `n`, under a proper law. -/
theorem productionArrayLaw_two_le_card_generation_add_le (Q : G.ProperLaw) (n : ℕ) (R : V) :
    Q.productionArrayLaw {ω | 2 ≤ (generation G.mult n R ω).card} +
        Q.productionArrayLaw {ω | generation G.mult n R ω ≠ ∅} ≤
      ∫⁻ ω, ((generation G.mult n R ω).card : ℝ≥0∞) ∂Q.productionArrayLaw := by
  have h2 := measurableSet_generation_mem (G := G) n R fun t => 2 ≤ t.card
  have h1 := measurableSet_generation_mem (G := G) n R fun t => t ≠ ∅
  rw [← lintegral_indicator_one h2, ← lintegral_indicator_one h1,
    ← lintegral_add_left (measurable_one.indicator h2)]
  refine lintegral_mono fun ω => ?_
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, Pi.one_apply]
  generalize generation G.mult n R ω = t
  rcases Nat.lt_or_ge t.card 1 with h | h
  · have ht : t = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [ht]
  · have ht : t ≠ ∅ := fun e => by simp [e] at h
    rcases Nat.lt_or_ge t.card 2 with h' | h'
    · rw [if_neg (by omega), if_pos ht, zero_add]
      exact_mod_cast h
    · rw [if_pos h', if_pos ht]
      exact_mod_cast (show 1 + 1 ≤ t.card by omega)

/-- Every function of the nodes at depth `n` of the tree from `R` is measurable for the production
array. -/
theorem measurable_comp_generation {β : Type*} [MeasurableSpace β] (n : ℕ) (R : V)
    (g : Finset (Address V) → β) :
    Measurable fun ω : Sample G.Production => g (generation G.mult n R ω) :=
  fun t _ => measurableSet_generation_mem n R fun s => g s ∈ t

/-- **The size of generation `n` given that it is nonempty is one, up to the mass of two or more
nodes**: under a proper law, for every normalisation `a` and every function `φ` with `|φ| ≤ M`,
`|𝔼[φ(#generation n/a) ; generation n ≠ ∅] − P(generation n ≠ ∅)·φ(1/a)|` is at most
`2M·P(#generation n ≥ 2)`. -/
theorem abs_setIntegral_comp_card_generation_sub_le (Q : G.ProperLaw) (n : ℕ) (R : V) (a : ℝ)
    {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    |∫ ω in {ω | generation G.mult n R ω ≠ ∅},
        φ ((generation G.mult n R ω).card / a) ∂Q.productionArrayLaw -
      (Q.productionArrayLaw {ω | generation G.mult n R ω ≠ ∅}).toReal * φ (1 / a)| ≤
      2 * M * (Q.productionArrayLaw {ω | 2 ≤ (generation G.mult n R ω).card}).toReal := by
  set μ := Q.productionArrayLaw
  set S1 := {ω : Sample G.Production | generation G.mult n R ω ≠ ∅}
  set S2 := {ω : Sample G.Production | 2 ≤ (generation G.mult n R ω).card}
  have h1 : MeasurableSet S1 := measurableSet_generation_mem n R fun t => t ≠ ∅
  have h2 : MeasurableSet S2 := measurableSet_generation_mem n R fun t => 2 ≤ t.card
  have hm : Measurable fun ω : Sample G.Production => φ ((generation G.mult n R ω).card / a) :=
    measurable_comp_generation n R fun t => φ (t.card / a)
  have hint : Integrable (fun ω : Sample G.Production =>
      φ ((generation G.mult n R ω).card / a)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have e : ∫ ω in S1, φ ((generation G.mult n R ω).card / a) ∂μ - (μ S1).toReal * φ (1 / a) =
      ∫ ω, S1.indicator (fun ω => φ ((generation G.mult n R ω).card / a) - φ (1 / a)) ω ∂μ := by
    rw [integral_indicator h1, integral_sub hint.integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul, measureReal_def]
  rw [e, ← Real.norm_eq_abs]
  have hg : Integrable (S2.indicator fun _ => 2 * M) μ :=
    (integrable_const (2 * M)).indicator h2
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun ω => ?_)).trans
    (le_of_eq ?_)
  · simp only [Set.indicator, S1, S2, Set.mem_ofPred_eq]
    split_ifs with ha hb hb
    · rw [Real.norm_eq_abs]
      calc |φ _ - φ (1 / a)| ≤ |φ _| + |φ (1 / a)| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hM ((generation G.mult n R ω).card / a), hM (1 / a)]
    · have hcard : (generation G.mult n R ω).card = 1 := by
        have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ha)
        omega
      rw [hcard, Nat.cast_one, sub_self, norm_zero]
    · rw [norm_zero]; linarith
    · rw [norm_zero]
  · rw [integral_indicator h2, setIntegral_const, smul_eq_mul, measureReal_def]
    ring

end CountableSkeleton

end PricedGrammars
