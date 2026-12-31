/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# The collision bound for a family of independent draws

A finite family of independent draws comes in stages: `n_k` draws from a law `μ_k` for each
stage `k`. Two draws coincide on an outcome `τ` with probability `μ_i{τ}·μ_k{τ}`, so the expected
number of coinciding pairs is
`Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩`, with `⟨μ, ν⟩ = Σ_τ μ{τ} ν{τ}` the
cross collision mass. This file names that sum for any family with ordered stages and proves the
second Bonferroni inequality for the product formula: the expected repeats `N − E U` are at most
the expected coinciding pairs, and reads the bound through the repeat fraction `1 − E U / N`: the
fraction lies between `1 − N⁻¹ Σ_τ min(1, Σ_k n_k μ_k{τ})` and the expected coinciding pairs over
`N`.

## Main definitions

* `Occupancy.DrawFamily.expectedCollisions F` — `Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ +
  Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩`, the expected number of coinciding pairs of the family, by formula.

## Main results

* `Occupancy.DrawFamily.expectedRepeats_le_expectedCollisions` — for probability laws the
  expected repeats are at most the expected coinciding pairs.
* `Occupancy.DrawFamily.expectedCollisions_ne_top` — for probability laws the collision sum is
  finite.
* `Occupancy.DrawFamily.repeatFraction_le_toReal_expectedCollisions_div`,
  `repeatFraction_le_of_expectedCollisions_le`, `one_sub_tsum_min_div_le_repeatFraction` — for
  probability laws the repeat fraction is, with at least one draw, at most the expected coinciding
  pairs per draw (so a collision sum at most `δ·N`, `δ ≥ 0`, meets the budget `δ`), and at least
  `1 − N⁻¹ Σ_τ min(1, Σ_k n_k μ_k{τ})`.

## Modeling decisions

* **The expected coinciding pairs are a formula.** `expectedCollisions` is the sum in
  `ℝ≥0∞`, computable from the laws and the counts alone, like the product formula
  `expectedDistinct`; that it is the mean number of coinciding pairs of independent draws is a
  theorem about a sampling law, proved elsewhere for a run of a stage schedule. The pairs of
  distinct stages are listed once, by the order of the stages.
* **Laws, not probability edits.** Every law is an argument; nothing here forms a law from another.
* **Hypotheses.** The bounds that sum a law's point masses to one ask the laws of the family to be
  probability laws on a countable set with measurable points; the pointwise bounds need only point
  masses at most one.

## Scope

Inequalities of the product formula against the collision sum, and their reading through the
repeat fraction. Nothing here computes the expected collision count of a sampling law or bounds
the collision sum of any particular family.

## Tags

occupancy, distinct count, repeats, collision, Bonferroni, union bound, independent draws
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Occupancy

/-! ### Pointwise bounds -/

namespace DrawFamily

variable {T : Type*} [MeasurableSpace T] {ι : Type*}

/-! ### Adding a stage -/

variable [MeasurableSingletonClass T] [Countable T]

/-! ### The expected coinciding pairs of a family -/

omit [MeasurableSingletonClass T] [Countable T]

section Ordered

variable [LinearOrder ι]

/-- **The expected number of coinciding pairs** of a family with ordered stages, `n_k` draws from
the law `μ_k` at the stage `k`, by formula: `Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩`,
in `ℝ≥0∞` (`⟨μ, ν⟩` the cross collision mass). Each pair of distinct stages is listed once, the
earlier stage first. -/
noncomputable def expectedCollisions (F : DrawFamily T ι) : ℝ≥0∞ :=
  ∑ k ∈ F.stages, ((F.count k).choose 2 : ℝ≥0∞) * crossCollisionMass (F.law k) (F.law k) +
    ∑ i ∈ F.stages, ∑ k ∈ F.stages.filter (fun k => i < k),
      (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * crossCollisionMass (F.law i) (F.law k)

/-- **Bonferroni at order two for the draws of a set of stages, pointwise**: the expected hits of an
outcome are at most the probability that it is hit plus the expected coinciding pairs on it,
`Σ_k n_k p_k ≤ (1 − ∏_k (1 − p_k)^{n_k}) + Σ_k C(n_k, 2) p_k² + Σ_{i<k} n_i n_k p_i p_k`, `n_k` the
draws of the stage `k` and `p_k = μ_k{τ} ≤ 1` the mass of its law on the outcome `τ`. -/
lemma sum_count_mul_le (F : DrawFamily T ι) (τ : T) (s : Finset ι)
    (hs : ∀ k ∈ s, F.law k {τ} ≤ 1) :
    ∑ k ∈ s, (F.count k : ℝ≥0∞) * F.law k {τ} ≤
      (1 - ∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) +
        ∑ k ∈ s, ((F.count k).choose 2 : ℝ≥0∞) * F.law k {τ} ^ 2 +
        ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
          (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ}) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
    have hunion := ({ F with stages := s } : DrawFamily T ι).one_sub_missProb_le τ
    have hx : ∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k ≤ 1 :=
      Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self
    have hext : (1 - ∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) + (F.count a : ℝ≥0∞) * F.law a {τ} ≤
        (1 - (∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) * (1 - F.law a {τ}) ^ F.count a) +
          ((F.count a).choose 2 : ℝ≥0∞) * F.law a {τ} ^ 2 +
          (F.count a : ℝ≥0∞) * F.law a {τ} * ∑ k ∈ s, (F.count k : ℝ≥0∞) * F.law k {τ} :=
      one_sub_add_mul_le hx (hs a (Finset.mem_insert_self a s)) hunion (F.count a)
    have hfa : (insert a s).filter (fun k => a < k) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact lt_irrefl k
        · exact not_lt.2 (hlt k hk).le
    have hfi : ∀ i ∈ s, (insert a s).filter (fun k => i < k) =
        insert a (s.filter fun k => i < k) := fun i hi => by
      rw [Finset.filter_insert, if_pos (hlt i hi)]
    have hcross : ∑ i ∈ insert a s, ∑ k ∈ (insert a s).filter (fun k => i < k),
          (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ}) =
        (F.count a : ℝ≥0∞) * F.law a {τ} * ∑ k ∈ s, (F.count k : ℝ≥0∞) * F.law k {τ} +
          ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
            (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ}) := by
      rw [Finset.sum_insert ha, hfa, Finset.sum_empty, zero_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hfi i hi, Finset.sum_insert fun h => ha (Finset.mem_filter.1 h).1]
      ring
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, hcross,
      mul_comm ((1 - F.law a {τ}) ^ F.count a)]
    calc (F.count a : ℝ≥0∞) * F.law a {τ} + ∑ k ∈ s, (F.count k : ℝ≥0∞) * F.law k {τ}
        ≤ (F.count a : ℝ≥0∞) * F.law a {τ} + ((1 - ∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) +
            ∑ k ∈ s, ((F.count k).choose 2 : ℝ≥0∞) * F.law k {τ} ^ 2 +
            ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
              (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ})) :=
          add_le_add le_rfl ih
      _ = ((1 - ∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) + (F.count a : ℝ≥0∞) * F.law a {τ}) +
            ∑ k ∈ s, ((F.count k).choose 2 : ℝ≥0∞) * F.law k {τ} ^ 2 +
            ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
              (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ}) := by ring
      _ ≤ ((1 - (∏ k ∈ s, (1 - F.law k {τ}) ^ F.count k) * (1 - F.law a {τ}) ^ F.count a) +
            ((F.count a).choose 2 : ℝ≥0∞) * F.law a {τ} ^ 2 +
            (F.count a : ℝ≥0∞) * F.law a {τ} * ∑ k ∈ s, (F.count k : ℝ≥0∞) * F.law k {τ}) +
            ∑ k ∈ s, ((F.count k).choose 2 : ℝ≥0∞) * F.law k {τ} ^ 2 +
            ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
              (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ}) :=
          add_le_add (add_le_add hext le_rfl) le_rfl
      _ = _ := by ring

variable [MeasurableSingletonClass T] [Countable T]

/-- **The expected repeats are at most the expected coinciding pairs** (Bonferroni at order two
for the product formula): for a family of probability laws, `N − E U ≤ Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ +
Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩`. -/
theorem expectedRepeats_le_expectedCollisions (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    F.expectedRepeats ≤ F.expectedCollisions := by
  have h1 : ∀ k ∈ F.stages, ∑' τ, F.law k {τ} = 1 := fun k hk => by
    have := hF k hk
    exact ProbabilityTheory.Occupancy.tsum_measure_singleton (F.law k)
  have hN : (F.drawCount : ℝ≥0∞) = ∑' τ, ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} := by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, drawCount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ENNReal.tsum_mul_left, h1 k hk, mul_one]
  have hle : (F.drawCount : ℝ≥0∞) ≤ F.expectedDistinct + F.expectedCollisions := by
    rw [hN]
    calc ∑' τ, ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ}
        ≤ ∑' τ, ((1 - F.missProb τ) +
            ∑ k ∈ F.stages, ((F.count k).choose 2 : ℝ≥0∞) * F.law k {τ} ^ 2 +
            ∑ i ∈ F.stages, ∑ k ∈ F.stages.filter (fun k => i < k),
              (F.count i : ℝ≥0∞) * (F.count k : ℝ≥0∞) * (F.law i {τ} * F.law k {τ})) :=
          ENNReal.tsum_le_tsum fun τ => F.sum_count_mul_le τ F.stages fun k hk => by
            have := hF k hk
            exact prob_le_one
      _ = F.expectedDistinct + F.expectedCollisions := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, add_assoc, expectedDistinct, expectedCollisions,
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_)
            (Finset.sum_congr rfl fun i _ => ?_))
          · rw [ENNReal.tsum_mul_left, crossCollisionMass_eq]
            simp_rw [pow_two]
          · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ENNReal.tsum_mul_left, crossCollisionMass_eq]
  rw [expectedRepeats, tsub_le_iff_left]
  exact hle

end Ordered

/-! ### Reading the bounds through the repeat fraction -/

variable [MeasurableSingletonClass T] [Countable T]

/-- For probability laws the expected hits of the outcomes, each capped at one, add up to at most
the number of draws. -/
lemma tsum_min_le_drawCount (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    ∑' τ, min 1 (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ}) ≤ F.drawCount := by
  calc ∑' τ, min 1 (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ})
      ≤ ∑' τ, ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} :=
        ENNReal.tsum_le_tsum fun _ => min_le_right _ _
    _ = F.drawCount := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, drawCount, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := hF k hk
        rw [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton (F.law k),
            mul_one]

/-- **The capped expected hits bound the repeat fraction from below**: for `N` draws in stages,
`n_k` of them from the probability law `μ_k`, with `U` distinct outcomes,
`1 − N⁻¹ Σ_τ min(1, Σ_k n_k μ_k{τ}) ≤ 1 − E U / N`. -/
theorem one_sub_tsum_min_div_le_repeatFraction (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    1 - (∑' τ, min 1 (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ})).toReal /
        F.drawCount ≤ F.repeatFraction := by
  rw [repeatFraction]
  have hfin : ∑' τ, min 1 (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ}) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (F.tsum_min_le_drawCount hF)
  have h := ENNReal.toReal_mono hfin F.expectedDistinct_le_tsum_min
  gcongr

variable [LinearOrder ι]

/-- For probability laws the expected coinciding pairs are finite. -/
lemma expectedCollisions_ne_top (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) : F.expectedCollisions ≠ ⊤ := by
  have hc : ∀ i ∈ F.stages, ∀ k ∈ F.stages, crossCollisionMass (F.law i) (F.law k) ≠ ⊤ :=
    fun i hi k hk => by
      have := hF i hi
      have := hF k hk
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (crossCollisionMass_le_one _ _)
  rw [expectedCollisions]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k hk => ?_,
    ENNReal.sum_ne_top.2 fun i hi => ENNReal.sum_ne_top.2 fun k hk => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hc k hk k hk)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top _)) (hc i hi k (Finset.mem_filter.1 hk).1)

/-- **The repeat fraction is at most the expected coinciding pairs per draw**: for `N ≥ 1` draws in
stages, `n_k` of them from the probability law `μ_k`, with `U` distinct outcomes,
`1 − E U / N ≤ (Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩) / N`. -/
theorem repeatFraction_le_toReal_expectedCollisions_div (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hN : F.drawCount ≠ 0) :
    F.repeatFraction ≤ F.expectedCollisions.toReal / F.drawCount := by
  rw [F.repeatFraction_eq_toReal_expectedRepeats_div hF hN]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (F.expectedCollisions_ne_top hF)
    (F.expectedRepeats_le_expectedCollisions hF)) (Nat.cast_nonneg _)

/-- **A collision sum within the budget meets the budget**: for probability laws, `N ≥ 1` draws and
`δ ≥ 0`, if the expected coinciding pairs are at most `δ·N` then the repeat fraction is at most `δ`.
-/
theorem repeatFraction_le_of_expectedCollisions_le (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hN : F.drawCount ≠ 0) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : F.expectedCollisions ≤ ENNReal.ofReal (δ * F.drawCount)) :
    F.repeatFraction ≤ δ := by
  have hD : (0 : ℝ) < F.drawCount := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hc : F.expectedCollisions.toReal ≤ δ * F.drawCount :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hδ hD.le) h
  calc F.repeatFraction ≤ F.expectedCollisions.toReal / F.drawCount :=
        F.repeatFraction_le_toReal_expectedCollisions_div hF hN
    _ ≤ δ := (div_le_iff₀ hD).2 hc

end DrawFamily

end Occupancy

end PricedGrammars
