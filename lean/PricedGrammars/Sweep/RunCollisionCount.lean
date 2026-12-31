/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.DrawFamilyCollision
import PricedGrammars.Classical.Combinatorics.FinCardSum
import PricedGrammars.DerivationLaw.Collision.DiversityLadder

/-!
# The expected collision count of a staged run

A run draws independently, the draw of index `i` from the law of its stage (the product
law `StageClock.sweepMeasure N law`). Two draws `i ≠ j` coincide with probability
`⟨μ_i, μ_j⟩ = Σ_τ μ_i{τ} μ_j{τ}` (the cross collision mass), so by linearity over the pairs
of positions the expected number of coinciding pairs among the first `M` draws is the sum of
these masses over the pairs `i < j < M`. Grouping the pairs by the stages of their two draws gives
`Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩` with `n_k` the number of draws of stage `k`:
the expected coinciding pairs of the run's draw family (`DrawFamily.expectedCollisions`). With
the collision bound of the product formula this bounds the run's expected repeats, and it brackets
the run's repeat fraction.

## Main results

* `StageClock.collisionCount_prefixSample_eq` — the coinciding pairs of the first `M` draws,
  counted over index pairs `i < j < M` in `ℕ`.
* `StageClock.lintegral_collisionCount_sweepMeasure` — the expected number of coinciding pairs
  among the first `M` draws of the run is `(runDrawFamily N law M).expectedCollisions`.
* `StageClock.runDrawFamily_expectedRepeats_le_lintegral_collisionCount` — the expected repeats
  are at most the expected coinciding pairs.
* `StageClock.sub_distinctCountUpto_le_collisionCount` — pathwise, `M − U(M)` is at most the
  coinciding pairs.
* `StageClock.run_repeatFraction_bracket` — a collision sum at most `δ·M` meets the budget
  `δ`, and the repeat fraction lies between `1 − M⁻¹ Σ_τ min(1, Σ_k n_k μ_k{τ})` and the collision
  sum over `M`.

The regrouping of a sum over pairs `i < j` of a symmetric function of the labels by labels
(`Finset.sum_pairs_lt_eq`) is proved in
`PricedGrammars.Classical.Combinatorics.FinCardSum`.

## Modeling decisions

* **Pairs are counted by position.** The collision count is the `Draws.collisionCount` of
  the first `M` draws (`ProbabilityTheory.Occupancy.prefixSample`); its expectation is taken under
  the product law of the run, in `ℝ≥0∞`.
* **No regularity of the checkpoints is used.** The grouping by stages uses only the symmetry of
  the cross collision mass, so the identities hold for every sequence of checkpoints and every
  sequence of stage laws.
* **Laws, not probability edits.** The stage laws are arguments; nothing here forms a law.

## Scope

The expected collision count of the first `M` draws of a staged run of independent draws, and the
bounds it gives on the run's expected repeats and repeat fraction. Nothing here bounds the
collision sum of a particular sequence of laws, or the variance of the collision count.

## Tags

collision, coinciding pairs, repeats, independent draws, stage, product measure
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Occupancy

/-! ### Pairs grouped by labels -/

/-! ### Two coordinates of independent draws -/

end Occupancy

namespace StageClock

variable {T : Type*} [MeasurableSpace T]

/-! ### The coinciding pairs of the first draws -/

omit [MeasurableSpace T] in
open scoped Classical in
/-- **The coinciding pairs of the first `M` draws, by index**: the pairs `i < j < M` of `ℕ` with
`ω i = ω j`. -/
theorem collisionCount_prefixSample_eq (M : ℕ) (ω : ℕ → T) :
    Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) =
      ((Finset.range M ×ˢ Finset.range M).filter fun p => p.1 < p.2 ∧ ω p.1 = ω p.2).card := by
  rw [Draws.collisionCount_eq]
  refine Finset.card_bij (fun q _ => ((q.1 : ℕ), (q.2 : ℕ))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨q.1.2, q.2.2⟩, Fin.lt_def.1 hq.1, hq.2⟩
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.lt_def.2 hp.2.1, hp.2.2⟩

omit [MeasurableSpace T] in
/-- **The coinciding pairs of the first `M` draws as a sum of indicators** over the index pairs
`i < j < M`, in `ℝ≥0∞`. -/
theorem natCast_collisionCount_prefixSample (M : ℕ) (ω : ℕ → T) :
    (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 < p.2),
        {ω' : ℕ → T | ω' p.1 = ω' p.2}.indicator 1 ω := by
  classical
  rw [collisionCount_prefixSample_eq, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : ω p.1 = ω p.2
  · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω' : ℕ → T | ω' p.1 = ω' p.2} from h)]
    simp
  · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω' : ℕ → T | ω' p.1 = ω' p.2} from h)]
    simp

variable [MeasurableSingletonClass T] [Countable T]

/-- **The expected collision count of the run**: under the product law `sweepMeasure N law`, the
expected number of coinciding pairs among the first `M` draws is
`Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩`, the expected coinciding pairs of the run's
draw family, `n_k` the draws of stage `k` among them, `μ_k` its law and `⟨μ, ν⟩ = Σ_τ μ{τ} ν{τ}`,
for every sequence of checkpoints and of stage laws. -/
theorem lintegral_collisionCount_sweepMeasure (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (M : ℕ) :
    ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞)
        ∂sweepMeasure N law = (runDrawFamily N law M).expectedCollisions := by
  have hmeas : ∀ p : ℕ × ℕ, MeasurableSet {ω' : ℕ → T | ω' p.1 = ω' p.2} := fun p => by
    have hset : {ω' : ℕ → T | ω' p.1 = ω' p.2} =
        ⋃ τ : T, (fun ω' : ℕ → T => ω' p.1) ⁻¹' {τ} ∩ (fun ω' : ℕ → T => ω' p.2) ⁻¹' {τ} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h => ⟨ω' p.2, h, rfl⟩, fun ⟨τ, h1, h2⟩ => h1.trans h2.symm⟩
    rw [hset]
    exact MeasurableSet.iUnion fun τ =>
      ((measurable_pi_apply p.1) (measurableSet_singleton τ)).inter
        ((measurable_pi_apply p.2) (measurableSet_singleton τ))
  simp_rw [natCast_collisionCount_prefixSample]
  rw [lintegral_finsetSum _ fun p _ => (measurable_one.indicator (hmeas p)), sweepMeasure_eq]
  have hpair : ∀ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 < p.2),
      ∫⁻ ω, {ω' : ℕ → T | ω' p.1 = ω' p.2}.indicator 1 ω
          ∂Measure.infinitePi (fun i => (stageLawAt N law i : Measure T)) =
        Occupancy.crossCollisionMass (law (stageOf N p.1) : Measure T)
          (law (stageOf N p.2) : Measure T) := fun p hp => by
    rw [lintegral_indicator_one (hmeas p),
      Occupancy.infinitePi_eq_eq_crossCollisionMass _ (Finset.mem_filter.1 hp).2.ne]
    rfl
  rw [Finset.sum_congr rfl hpair,
    Finset.sum_pairs_lt_eq (Finset.range M) (stageOf N)
      (fun a b => Occupancy.crossCollisionMass (law a : Measure T) (law b : Measure T))
      fun a b => Occupancy.crossCollisionMass_comm _ _]
  rfl

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- **Repeats never exceed collisions, pathwise**: for every sequence of draws, `M − U(M)` is at
most the number of coinciding pairs among the first `M` draws, `U(M)` their distinct count. -/
theorem sub_distinctCountUpto_le_collisionCount (M : ℕ) (ω : ℕ → T) :
    (M : ℝ) - ProbabilityTheory.Occupancy.distinctCountUpto M ω ≤
      (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ) := by
  have h := BatchCollision.repeats_le_collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω)
  rw [Draws.repeats_eq] at h
  have h' : M ≤ Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) +
      ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample M ω) := by
          omega
  rw [ProbabilityTheory.Occupancy.distinctCountUpto, sub_le_iff_le_add]
  exact_mod_cast h'

/-- **The run's expected repeats are at most its expected coinciding pairs.** Under the product law
of a staged run, for every sequence of checkpoints and stage laws and every count `M`, the expected
repeats `M − E U(M)` (product formula), `U(M)` the distinct count of the first `M` draws, are at
most the expected number of coinciding pairs among the first `M` draws. -/
theorem runDrawFamily_expectedRepeats_le_lintegral_collisionCount (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure T) (M : ℕ) :
    (runDrawFamily N law M).expectedRepeats ≤
      ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞)
        ∂sweepMeasure N law := by
  rw [lintegral_collisionCount_sweepMeasure]
  exact (runDrawFamily N law M).expectedRepeats_le_expectedCollisions fun k _ =>
    (inferInstance : IsProbabilityMeasure (law k : Measure T))

/-- **The run's repeat fraction bracketed by its collision sum.** For a staged run with any
checkpoints and stage laws, a count `M ≥ 1`, a budget `δ ≥ 0`, and `coll` the collision sum
`Σ_k C(n_k, 2)⟨μ_k, μ_k⟩ + Σ_{i<k} n_i n_k ⟨μ_i, μ_k⟩` of the first `M` draws, `n_k` the draws of
stage `k` among them, `μ_k` its law and `⟨μ, ν⟩ = Σ_τ μ{τ} ν{τ}`: if `coll ≤ δ·M` the repeat
fraction is at most `δ`; the repeat fraction is at most `coll / M`; and it is at least
`1 − M⁻¹ Σ_τ min(1, Σ_k n_k μ_k{τ})`. -/
theorem run_repeatFraction_bracket (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ)
    (hM : 1 ≤ M) (δ : ℝ) (hδ : 0 ≤ δ) (coll : ℝ≥0∞)
    (hcoll : coll =
      ∑ k ∈ (runDrawFamily N law M).stages,
          (((runDrawFamily N law M).count k).choose 2 : ℝ≥0∞) *
            Occupancy.crossCollisionMass (law k : Measure T) (law k : Measure T) +
        ∑ i ∈ (runDrawFamily N law M).stages,
          ∑ k ∈ (runDrawFamily N law M).stages.filter (fun k => i < k),
            ((runDrawFamily N law M).count i : ℝ≥0∞) *
              ((runDrawFamily N law M).count k : ℝ≥0∞) *
              Occupancy.crossCollisionMass (law i : Measure T) (law k : Measure T)) :
    (coll ≤ ENNReal.ofReal (δ * M) → (runDrawFamily N law M).repeatFraction ≤ δ) ∧
    (runDrawFamily N law M).repeatFraction ≤ coll.toReal / M ∧
    1 - (∑' τ : T, min 1
        (∑ k ∈ (runDrawFamily N law M).stages,
          ((runDrawFamily N law M).count k : ℝ≥0∞) * (law k : Measure T) {τ})).toReal / M ≤
      (runDrawFamily N law M).repeatFraction := by
  have hF : ∀ k ∈ (runDrawFamily N law M).stages,
      IsProbabilityMeasure ((runDrawFamily N law M).law k) := fun k _ =>
    (inferInstance : IsProbabilityMeasure (law k : Measure T))
  have hD : (runDrawFamily N law M).drawCount = M := drawCount_runDrawFamily N law M
  have hN : (runDrawFamily N law M).drawCount ≠ 0 := by rw [hD]; omega
  have hc : coll = (runDrawFamily N law M).expectedCollisions := hcoll
  have h3 := (runDrawFamily N law M).one_sub_tsum_min_div_le_repeatFraction hF
  rw [hc]
  rw [hD] at hN h3
  refine ⟨fun h => ?_, ?_, h3⟩
  · have h' := (runDrawFamily N law M).repeatFraction_le_of_expectedCollisions_le hF
      (by rw [hD]; omega) hδ (by rw [hD]; exact h)
    exact h'
  · have h' := (runDrawFamily N law M).repeatFraction_le_toReal_expectedCollisions_div hF
      (by rw [hD]; omega)
    rwa [hD] at h'

end StageClock

end PricedGrammars
