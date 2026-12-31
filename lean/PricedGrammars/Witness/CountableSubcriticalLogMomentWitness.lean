/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMomentConditionsTreeWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.Probability.GaltonWatson.SubcriticalSurvival
import PricedGrammars.Countable.OneClassGenerations

/-!
# Witness: a subcritical one-rule law whose survival constant is zero

On the one-rule skeleton `R → ε | ⟨R⟩^k` (`CountableSkeleton.FamilyOfALawWitness.powerSkeleton`),
the law `CountableSkeleton.MomentConditionsWitness.halfDyadicLaw` gives the production `⟨R⟩^{2^j}`
(`j ≥ 1`) the probability `2^{−j}/(2j²)` and `ε` the rest. Its mean is `π²/12 < 1` and its `ξ log ξ`
series diverges. Read on the law of the derivation tree, the probability that a node exists at depth
`n` is positive at every `n`, and divided by `(π²/12)^n` it tends to `0`: the subcritical survival
law `ℙ(Z_n > 0) ~ c·m^n` holds only with `c = 0`. So on a grammar with a rule with infinitely many
productions a positive constant `c` can fail without `𝔼[ξ log ξ] < ∞`.

## Main definitions

* `CountableSkeleton.MomentConditionsWitness.halfDyadicRow` — the row in `ℝ`.
* `CountableSkeleton.MomentConditionsWitness.halfDyadicLaw` — that row as a law on the power
  skeleton.

## Main results

* `CountableSkeleton.MomentConditionsWitness.halfDyadicLaw_survival_constant_eq_zero` — the mean
  is `π²/12 < 1`, the `ξ log ξ` series diverges, and under the law of the derivation tree
  `ℙ(Z_n > 0)` is positive at every `n` while `ℙ(Z_n > 0)/(π²/12)^n → 0`.

## Modeling decisions

* `Z_n` is the number of nodes at depth `n` of the derivation tree from the one rule
  (`CountableSkeleton.MomentConditionsWitness.treeSizes`). The statements transfer from the
  single-type process through `CountableSkeleton.IsLumpable.map_productionArrayLaw_card_generation`
  (a one-rule law is lumpable onto one class) and the classical criterion
  `GaltonWatson.tendsto_survivalProb_div_pow_zero` (Heathcote–Seneta–Vere-Jones).
* The law is read, given by its rows; the identity `halfDyadicRow_eq` relates its values to those
  of `MomentConditionsWitness.dyadicRow` and is used only in proofs.
* The `ξ log ξ` series is stated in `ℝ` as `¬ Summable (k ↦ k·log k·p_k)`, the hypothesis of the
  classical criterion.

## Scope

One law on one skeleton. The limit of `ℙ(Z_n > 0)/m^n` is shown to be zero; its rate is not
studied.

## Tags

witness, countable skeleton, infinitely many productions, derivation tree, subcritical, `L log L`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MeasureTheory Filter Topology MarkedGaltonWatson

namespace PricedGrammars

namespace CountableSkeleton

namespace MomentConditionsWitness

open FamilyOfALawWitness

open scoped ProductionSpace

/-- **The row** `2^{−j}/(2j²)` at the production with `2^j` references (`j ≥ 1`), the remaining mass
at `0`. -/
def halfDyadicRow (k : ℕ) : ℝ :=
  Function.extend (fun j : ℕ => 2 ^ (j + 1)) (fun j => dyadicMass j / 2) 0 k +
    if k = 0 then 1 - (∑' j, dyadicMass j) / 2 else 0

/-- **The row `halfDyadicRow` is half of `MomentConditionsWitness.dyadicRow`**, plus `1/2` at `0`.
-/
theorem halfDyadicRow_eq (k : ℕ) :
    halfDyadicRow k = dyadicRow k / 2 + if k = 0 then 1 / 2 else 0 := by
  by_cases hk : k ∈ Set.range fun j : ℕ => 2 ^ (j + 1)
  · obtain ⟨j, rfl⟩ := hk
    rw [halfDyadicRow, dyadicRow_dyadicRefCount, two_pow_succ_injective.extend_apply,
      if_neg (pow_ne_zero _ two_ne_zero), if_neg (pow_ne_zero _ two_ne_zero)]
  · rw [halfDyadicRow, dyadicRow_of_not_mem hk, Function.extend_apply' _ _ _ (by simpa using hk)]
    split_ifs <;> simp; ring

theorem halfDyadicRow_nonneg (k : ℕ) : 0 ≤ halfDyadicRow k := by
  rw [halfDyadicRow_eq]
  have := dyadicRow_nonneg k
  split_ifs <;> positivity

theorem hasSum_halfDyadicRow : HasSum halfDyadicRow 1 := by
  have h := (hasSum_dyadicRow.div_const 2).add (hasSum_ite_eq 0 (1 / 2 : ℝ))
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at h
  exact h.congr_fun fun k => by rw [halfDyadicRow_eq]

theorem hasSum_mul_halfDyadicRow :
    HasSum (fun k : ℕ => (k : ℝ) * halfDyadicRow k) (Real.pi ^ 2 / 12) := by
  have h := hasSum_mul_dyadicRow.div_const 2
  rw [show Real.pi ^ 2 / 6 / 2 = Real.pi ^ 2 / 12 by ring] at h
  refine h.congr_fun fun k => ?_
  rw [halfDyadicRow_eq]
  split_ifs with hk <;> simp [hk]; ring

theorem pi_sq_div_twelve_lt_one : Real.pi ^ 2 / 12 < 1 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  rw [div_lt_one (by norm_num)]
  nlinarith

/-- The `ξ log ξ` series of the row `halfDyadicRow` diverges. -/
theorem not_summable_mul_log_mul_halfDyadicRow :
    ¬ Summable fun k : ℕ => (k : ℝ) * Real.log k * halfDyadicRow k := by
  intro hs
  refine not_summable_mul_log_mul_dyadicRow ((hs.mul_left 2).congr fun k => ?_)
  rw [halfDyadicRow_eq]
  split_ifs with hk <;> simp [hk]; ring

/-- **The law** `Q(⟨R⟩^{2^j}) = 2^{−j}/(2j²)` (`j ≥ 1`), `Q(ε)` the rest, on the power skeleton. -/
def halfDyadicLaw : powerSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun k => ENNReal.ofReal (halfDyadicRow k), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg halfDyadicRow_nonneg hasSum_halfDyadicRow.summable,
      hasSum_halfDyadicRow.tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem halfDyadicLaw_rows (k : ℕ) :
    halfDyadicLaw.rows () k = ENNReal.ofReal (halfDyadicRow k) := rfl

/-- The mean of the law `halfDyadicLaw` on the power skeleton is `π²/12`. -/
theorem meanMatrix_halfDyadicLaw :
    powerSkeleton.meanMatrix halfDyadicLaw.rows () () = ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  rw [meanMatrix_apply, ← hasSum_mul_halfDyadicRow.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg k.cast_nonneg (halfDyadicRow_nonneg k))
      hasSum_mul_halfDyadicRow.summable]
  refine tsum_congr fun k => ?_
  change ENNReal.ofReal (halfDyadicRow k) * ((Finsupp.single () k () : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_eq_same, mul_comm, ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast]

theorem measureReal_halfDyadicLaw (k : ℕ) :
    ((halfDyadicLaw.productionLaw ()).toMeasure).real {k} = halfDyadicRow k := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k)]
  change (ENNReal.ofReal (halfDyadicRow k)).toReal = _
  exact ENNReal.toReal_ofReal (halfDyadicRow_nonneg k)

/-- The generation sizes of the derivation tree of `halfDyadicLaw` are the single-type process,
in law. -/
theorem map_productionArrayLaw_treeSizes_halfDyadicLaw :
    halfDyadicLaw.productionArrayLaw.map treeSizes =
      (GaltonWatson.offspringArrayLaw (halfDyadicLaw.productionLaw ()).toMeasure).map
        fun ω k => GaltonWatson.generationSize k ω := by
  have hlump : powerSkeleton.IsLumpable halfDyadicLaw.rows fun _ : Unit => () :=
    fun R R' _ c => by rw [Subsingleton.elim R R']
  refine hlump.map_productionArrayLaw_card_generation () () _ ?_
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  have h : (fun p : powerSkeleton.Production () => powerSkeleton.refCount p) ⁻¹' {k} = {k} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [refCount_powerSkeleton]
  rw [h, ProperLaw.productionMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

/-- **A subcritical law with infinite `ξ log ξ` moment has survival constant zero, on the derivation
tree.** For the law `halfDyadicLaw` on the power skeleton, `ξ` the number of references of a node,
the mean is `π²/12 < 1` and the `ξ log ξ` series diverges; under the law of the derivation tree a
node at depth `n` exists with positive probability at every `n`, and that probability divided by
`(π²/12)^n` tends to `0`. -/
theorem halfDyadicLaw_survival_constant_eq_zero :
    powerSkeleton.meanMatrix halfDyadicLaw.rows () () = ENNReal.ofReal (Real.pi ^ 2 / 12) ∧
      Real.pi ^ 2 / 12 < 1 ∧
      ¬ Summable (fun k : ℕ => (k : ℝ) * Real.log k * halfDyadicRow k) ∧
      (∀ n, 0 < (halfDyadicLaw.productionArrayLaw {ω | 0 < treeSizes ω n}).toReal) ∧
      Tendsto (fun n => (halfDyadicLaw.productionArrayLaw {ω | 0 < treeSizes ω n}).toReal /
        (Real.pi ^ 2 / 12) ^ n) atTop (𝓝 0) := by
  have hm0 : 0 < Real.pi ^ 2 / 12 := by positivity
  have hset : ∀ n, halfDyadicLaw.productionArrayLaw {ω | 0 < treeSizes ω n} =
      GaltonWatson.offspringArrayLaw (halfDyadicLaw.productionLaw ()).toMeasure
        {ω | 0 < GaltonWatson.generationSize n ω} := fun n => by
    have hS : MeasurableSet {z : ℕ → ℕ | 0 < z n} :=
      measurableSet_lt measurable_const (measurable_pi_apply n)
    rw [show {ω | 0 < treeSizes ω n} = treeSizes ⁻¹' {z | 0 < z n} from rfl,
      ← Measure.map_apply measurable_treeSizes hS, map_productionArrayLaw_treeSizes_halfDyadicLaw,
      Measure.map_apply measurable_generationSizes hS]
    rfl
  refine ⟨meanMatrix_halfDyadicLaw, pi_sq_div_twelve_lt_one,
    not_summable_mul_log_mul_halfDyadicRow, fun n => ?_, ?_⟩
  · rw [hset, GaltonWatson.measure_generationSize_pos_toReal measureReal_halfDyadicLaw]
    exact GaltonWatson.survivalProb_pos halfDyadicRow_nonneg hasSum_halfDyadicRow
      hasSum_mul_halfDyadicRow hm0 n
  · simp_rw [hset, GaltonWatson.measure_generationSize_pos_toReal measureReal_halfDyadicLaw]
    exact GaltonWatson.tendsto_survivalProb_div_pow_zero halfDyadicRow_nonneg
      hasSum_halfDyadicRow hasSum_mul_halfDyadicRow hm0 pi_sq_div_twelve_lt_one
      not_summable_mul_log_mul_halfDyadicRow

end MomentConditionsWitness

end CountableSkeleton

end PricedGrammars
