/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Process
public import PricedGrammars.Countable.ClassDLimitTheorems
public import PricedGrammars.Witness.CountableDoublingResetWitness
public import PricedGrammars.Witness.CountableSameFirstMomentsWitness
import PricedGrammars.Countable.OneClassGenerations

/-!
# Witness: facts of two class-D witnesses, one name each

* **One mean matrix and one charge per node.** On the one rule `R → ε | ⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩⟨R⟩`
  the laws `(1/2, 0, 1/2, 0)` and `(1/2, 1/4, 0, 1/4)`
  (`CountableSkeleton.SameFirstMomentsWitness.twoChildLaw`, `…oneOrThreeChildLaw`) both have mean
  matrix `1` and charge per node `1` at the unit charge.
* **Doubling or resetting.** `R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε` at `(1/4, 1/4, 1/2)`
  (`CountableSkeleton.DoublingResetWitness.doublingResetLaw`): `v ≡ 1` is a right eigenvector of
  the mean matrix at eigenvalue `1`, and every choice of the class-D Perron triple has
  `ρ_pf = 1`; every rule draws a production with two references or with none with probability `1/2`
  each, so the generation sizes from every rule are, in law, the critical binary Galton–Watson
  process with offspring law `½δ_0 + ½δ_2`.

## Main results

* `CountableSkeleton.SameFirstMomentsWitness.meanMatrix_eq_one_and_chargePerNode_eq_one` — mean
  matrix `1` and charge per node `1` at both laws.
* `CountableSkeleton.DoublingResetWitness.meanMatrix_smul_one_and_radius_eq_one` — `M 𝟙 = 𝟙`
  and `ρ_pf = 1`.
* `CountableSkeleton.DoublingResetWitness.map_productionArrayLaw_card_generation` — the
  generation sizes from `R_i` have the law of the critical binary process.

## Modeling decisions

* The generation sizes are the numbers of nodes at each depth of the derivation tree under the
  tree law, finished or not; their law is an image measure on `ℕ → ℕ`, compared with the image of
  the single-type offspring array law (`GaltonWatson.offspringArrayLaw`) under its generation
  sizes.

## Scope

* Witness facts at the stated laws only.

## Tags

witness, class D, mean matrix, charge per node, Perron vector, Galton–Watson process
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SameFirstMomentsWitness

/-- **One mean matrix and one charge per node**: the laws `(1/2, 0, 1/2, 0)` and
`(1/2, 1/4, 0, 1/4)` on `R → ε | ⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩⟨R⟩` both have mean matrix `1` and charge per
node `1` at the unit charge. -/
theorem meanMatrix_eq_one_and_chargePerNode_eq_one :
    (∀ R S, refCountSkeleton.meanMatrix twoChildLaw.rows R S = 1) ∧
      (∀ R S, refCountSkeleton.meanMatrix oneOrThreeChildLaw.rows R S = 1) ∧
      refCountSkeleton.chargePerNode refCountSkeleton.unitCharge twoChildLaw.rows = 1 ∧
      refCountSkeleton.chargePerNode refCountSkeleton.unitCharge oneOrThreeChildLaw.rows = 1 :=
  ⟨meanMatrix_refCountLaw_eq_one (by norm_num [Fin.sum_univ_four, twoChildRow]),
    meanMatrix_refCountLaw_eq_one (by norm_num [Fin.sum_univ_four, oneOrThreeChildRow]),
    chargePerNode_unitCharge _, chargePerNode_unitCharge _⟩

end SameFirstMomentsWitness

namespace DoublingResetWitness

open MeasureTheory MarkedGaltonWatson

open scoped ProductionSpace

/-- **`v ≡ 1` at eigenvalue `1`**: at the law `(1/4, 1/4, 1/2)` on
`R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε`, `M 𝟙 = 𝟙`, and every choice of the class-D Perron
triple has `ρ_pf = 1`. -/
theorem meanMatrix_smul_one_and_radius_eq_one :
    (doublingReset.meanMatrix doublingResetLaw.rows • fun _ : ℕ => (1 : ℝ≥0∞)) =
        (fun _ : ℕ => (1 : ℝ≥0∞)) ∧
      ∀ hD : doublingReset.IsClassD doublingResetLaw.rows, hD.perronVector.radius = 1 :=
  ⟨boundedPerronVector.eq.trans (one_smul _ _),
    fun hD => ((hD.perronTriple).2.2.2.2.2.1 boundedPerronVector).1.symm⟩

/-- **The law of the number of references at a rule**: two references with probability `1/2`, none
with `1/2`, under the law `(1/4, 1/4, 1/2)` on `R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε` (read at
`R_0`). -/
theorem map_productionMeasure_refCount :
    (doublingResetLaw.productionMeasure 0).map (fun p => doublingReset.refCount p) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 := by
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    ProperLaw.productionMeasure, PMF.toMeasure_apply_fintype]
  have hb : ∀ p : Fin 3, doublingReset.refCount (R := 0) p = ![2, 2, 0] p := by
    intro p
    fin_cases p <;> simp [refCount]
  have e : ∀ p : doublingReset.Production 0, doublingResetLaw.productionLaw 0 p =
      ENNReal.ofReal (doublingResetRow p) := fun _ => rfl
  have hq : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by rw [← mul_two, four_inv_mul_two]
  simp only [Fin.sum_univ_three, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Set.indicator_apply, Set.mem_singleton_iff, hb,
    Measure.dirac_apply' _ (measurableSet_singleton k), Pi.one_apply]
  rcases (show k = 0 ∨ k = 2 ∨ (k ≠ 0 ∧ k ≠ 2) by omega) with rfl | rfl | ⟨h0, h2⟩
  · simp [e, doublingResetRow]
  · simp [e, doublingResetRow, hq]
  · simp [Ne.symm h0, Ne.symm h2]

/-- **The generation sizes are a critical binary Galton–Watson process, in law**: under the law
`(1/4, 1/4, 1/2)` on `R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε`, from every rule `R_i`, the numbers
of nodes at the depths of the derivation tree have the law of the generation sizes of the
single-type process with offspring law `½δ_0 + ½δ_2`. -/
theorem map_productionArrayLaw_card_generation (i : ℕ) :
    doublingResetLaw.productionArrayLaw.map
        (fun ω k => (generation doublingReset.mult k i ω).card) =
      (GaltonWatson.offspringArrayLaw ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℕ) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)).map fun ω k => GaltonWatson.generationSize k ω := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℕ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  exact isLumpable.map_productionArrayLaw_card_generation i 0 _ map_productionMeasure_refCount

end DoublingResetWitness

end CountableSkeleton

end PricedGrammars
