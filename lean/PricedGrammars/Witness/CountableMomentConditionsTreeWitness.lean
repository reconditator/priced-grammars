/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableMomentConditionsWitness
import PricedGrammars.Countable.OneClassGenerations

/-!
# Witness: survival with `W = 0` on the derivation tree of a one-rule grammar

On the one-rule skeleton `R → ε | ⟨R⟩^k` with the law
`CountableSkeleton.MomentConditionsWitness.dyadicLaw` (`Q(⟨R⟩^{2^j}) = 2^{−j}/j²`, `j ≥ 1`, the rest
at `ε`; mean `π²/6`, infinite `ξ log ξ` moment), read on the law of the derivation tree
(`CountableSkeleton.ProperLaw.productionArrayLaw`): the number `Z_k` of nodes at depth `k` has
mean `(π²/6)^k`, the derivation survives with positive probability (it dies with probability the
extinction probability of the row, below one), and yet `Z_k/(π²/6)^k → 0` almost surely.

## Main results

* `CountableSkeleton.MomentConditionsWitness.dyadicLaw_treeLaw_survival_limit_eq_zero` — the three
  statements above, on the derivation tree of the grammar.

## Modeling decisions

* `Z_k` is the size of generation `k` of the tree, `(MarkedGaltonWatson.generation
  powerSkeleton.mult k () ω).card`; the statements transfer from the single-type process through
  `CountableSkeleton.IsLumpable.map_productionArrayLaw_card_generation` (a one-rule law is
  lumpable onto one class), by equality of the laws of the generation-size sequences.
* "`W = 0` almost surely" is read as the almost sure convergence of `Z_k/(π²/6)^k` to `0`.

## Scope

* One law on one skeleton. Survival is stated as an event of positive probability and through the
  extinction probability of the row; the extinction probability itself is not computed.

## Tags

witness, countable skeleton, rule with infinitely many productions, derivation tree, Kesten–Stigum,
`L log L`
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

/-- The generation sizes of the derivation tree from the one rule. -/
abbrev treeSizes (ω : Sample powerSkeleton.Production) (k : ℕ) : ℕ :=
  (generation powerSkeleton.mult k () ω).card

theorem measurable_treeSizes : Measurable treeSizes :=
  measurable_pi_iff.2 fun k => measurable_to_countable' fun x =>
    MarkedGaltonWatson.filtration.le k _
      (measurableSet_comp_generation_eq measurableChildren_mult k () Finset.card x)

/-- The law `dyadicLaw` on the power skeleton is lumpable onto one class. -/
theorem isLumpable_dyadicLaw : powerSkeleton.IsLumpable dyadicLaw.rows fun _ : Unit => () :=
  fun R R' _ c => by rw [Subsingleton.elim R R']

/-- The law of the number of references under the row of `dyadicLaw`, on the power skeleton, is the
row itself. -/
theorem map_productionMeasure_refCount :
    (dyadicLaw.productionMeasure ()).map (fun p => powerSkeleton.refCount p) =
      (dyadicLaw.productionLaw ()).toMeasure := by
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  have h : (fun p : powerSkeleton.Production () => powerSkeleton.refCount p) ⁻¹' {k} = {k} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [refCount_powerSkeleton]
  rw [h, ProperLaw.productionMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

/-- **The generation sizes of the derivation tree are the single-type process, in law.** Here the
derivation tree is that of the law `dyadicLaw` on the power skeleton, and the process has the row of
`dyadicLaw` as its offspring law. -/
theorem map_productionArrayLaw_treeSizes :
    dyadicLaw.productionArrayLaw.map treeSizes =
      (GaltonWatson.offspringArrayLaw (dyadicLaw.productionLaw ()).toMeasure).map
        fun ω k => GaltonWatson.generationSize k ω :=
  isLumpable_dyadicLaw.map_productionArrayLaw_card_generation () () _
    map_productionMeasure_refCount

theorem measurable_generationSizes :
    Measurable fun (ω : ℕ → ℕ → ℕ) (k : ℕ) => GaltonWatson.generationSize k ω :=
  measurable_pi_iff.2 GaltonWatson.measurable_generationSize

/-- Events of the generation-size sequence have the same probability on the tree and for the
single-type process. Here the derivation tree is that of the law `dyadicLaw` on the power skeleton,
and the process has the row of `dyadicLaw` as its offspring law. -/
theorem productionArrayLaw_treeSizes_preimage {S : Set (ℕ → ℕ)} (hS : MeasurableSet S) :
    dyadicLaw.productionArrayLaw (treeSizes ⁻¹' S) =
      GaltonWatson.offspringArrayLaw (dyadicLaw.productionLaw ()).toMeasure
        ((fun ω k => GaltonWatson.generationSize k ω) ⁻¹' S) := by
  rw [← Measure.map_apply measurable_treeSizes hS, map_productionArrayLaw_treeSizes,
    Measure.map_apply measurable_generationSizes hS]

/-- **Survival with `W = 0` on the grammar's derivation tree.** For the one-rule law
`MomentConditionsWitness.dyadicLaw` (mean `π²/6 > 1`, infinite `ξ log ξ` moment), under the law of
the derivation tree: the generation sizes `Z_k` have mean `(π²/6)^k`; the derivation dies with
probability the extinction probability of the row, which is below one, so it survives with positive
probability; and `Z_k/(π²/6)^k → 0` almost surely. -/
theorem dyadicLaw_treeLaw_survival_limit_eq_zero :
    (∀ k, ∫ ω, (treeSizes ω k : ℝ) ∂dyadicLaw.productionArrayLaw = (Real.pi ^ 2 / 6) ^ k) ∧
      dyadicLaw.productionArrayLaw {ω | ∃ k, treeSizes ω k = 0} =
        ENNReal.ofReal (GaltonWatson.extinctionProb dyadicRow) ∧
      GaltonWatson.extinctionProb dyadicRow < 1 ∧
      0 < dyadicLaw.productionArrayLaw {ω | ∀ k, treeSizes ω k ≠ 0} ∧
      ∀ᵐ ω ∂dyadicLaw.productionArrayLaw,
        Tendsto (fun k => (treeSizes ω k : ℝ) / (Real.pi ^ 2 / 6) ^ k) atTop (𝓝 0) := by
  set μ := (dyadicLaw.productionLaw ()).toMeasure
  have hext : MeasurableSet {z : ℕ → ℕ | ∃ k, z k = 0} := by
    have h : {z : ℕ → ℕ | ∃ k, z k = 0} = ⋃ k, (fun z : ℕ → ℕ => z k) ⁻¹' {0} := by
      ext z; simp
    rw [h]
    exact MeasurableSet.iUnion fun k => measurable_pi_apply k (measurableSet_singleton 0)
  have hdie : dyadicLaw.productionArrayLaw {ω | ∃ k, treeSizes ω k = 0} =
      ENNReal.ofReal (GaltonWatson.extinctionProb dyadicRow) := by
    rw [show {ω | ∃ k, treeSizes ω k = 0} = treeSizes ⁻¹' {z | ∃ k, z k = 0} from rfl,
      productionArrayLaw_treeSizes_preimage hext]
    exact GaltonWatson.measure_exists_generationSize_eq_zero μ measureReal_dyadicLaw
  have hq := dyadicLaw_kestenStigum_limit_eq_zero
  refine ⟨fun k => ?_, hdie, hq.1, ?_, ?_⟩
  · have hk : Measurable fun z : ℕ → ℕ => (z k : ℝ) :=
      measurable_from_nat.comp (measurable_pi_apply k)
    have h1 := integral_map (μ := dyadicLaw.productionArrayLaw)
      measurable_treeSizes.aemeasurable hk.aestronglyMeasurable
    rw [map_productionArrayLaw_treeSizes, integral_map measurable_generationSizes.aemeasurable
        hk.aestronglyMeasurable] at h1
    exact h1.symm.trans
      (GaltonWatson.integral_generationSize μ measureReal_dyadicLaw hasSum_mul_dyadicRow k)
  · have hc : {ω | ∀ k, treeSizes ω k ≠ 0} = {ω | ∃ k, treeSizes ω k = 0}ᶜ := by
      ext ω; simp
    have : IsProbabilityMeasure dyadicLaw.productionArrayLaw := ⟨by
      rw [← Set.preimage_univ (f := treeSizes),
        productionArrayLaw_treeSizes_preimage MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [hc, prob_compl_eq_one_sub (s := {ω | ∃ k, treeSizes ω k = 0})
      (measurable_treeSizes hext), hdie]
    refine tsub_pos_of_lt ?_
    rw [ENNReal.ofReal_lt_one]
    exact hq.1
  · set S := {z : ℕ → ℕ | Tendsto (fun k => (z k : ℝ) / (Real.pi ^ 2 / 6) ^ k) atTop (𝓝 0)}
    have hS : MeasurableSet S :=
      measurableSet_tendsto_fun (fun k => (measurable_from_nat.comp
        (measurable_pi_apply k)).div_const _) measurable_const
    have hGW : ∀ᵐ ω ∂GaltonWatson.offspringArrayLaw μ,
        (fun k => GaltonWatson.generationSize k ω) ∈ S := by
      filter_upwards [GaltonWatson.ae_tendsto_generationSize_div μ measureReal_dyadicLaw
        hasSum_mul_dyadicRow (by positivity), hq.2] with ω h1 h2
      rw [h2, Pi.zero_apply] at h1
      exact h1
    rw [ae_iff] at hGW ⊢
    rw [show {ω | ¬ Tendsto (fun k => (treeSizes ω k : ℝ) / (Real.pi ^ 2 / 6) ^ k) atTop (𝓝 0)} =
      treeSizes ⁻¹' Sᶜ from rfl, productionArrayLaw_treeSizes_preimage hS.compl]
    exact hGW

end MomentConditionsWitness

end CountableSkeleton

end PricedGrammars
