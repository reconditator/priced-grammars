/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PricedGrammars.Classical.Combinatorics.SetPartitionCumulants
import Mathlib.Probability.Independence.Integration

/-!
# Moments of a shifted sum of independent coordinates

Under a product of probability measures the coordinates are independent. For real functions of
the coordinates with integrable powers, the mixed moments of a shifted sum `a + Σ_z X_z` are the
partition exponential of the sum of the cumulant set functions of the coordinates plus the
constant's set function: the cumulants of independent summands add, and a constant shift enters
the first cumulant only.

## Main definitions

* `SetPartition.momentSet μ Y` — the moment set function of a real function: `D ↦ ∫ Π_{i∈D} Y`.
* `SetPartition.constCumulant a` — the cumulant set function of the constant `a`.

## Main results

* `SetPartition.expSum_of_card_ne_one` — a set function carried by singletons has product
  partition exponential.
* `SetPartition.integral_prod_const_add_sum` — the moment formula for a shifted independent sum,
  with integrability of every product.

## Modeling decisions

* **Independence from the product measure.** Independence of the coordinates is mathlib's
  `iIndepFun_pi`; nothing else about the factors is used than probability, measurability and
  integrable powers.
* **Moments of copies.** A moment of a finite set `D` of copies of one variable is the integral
  of the product over `D`, so that its partition logarithm is a cumulant of order `|D|`.

## Scope

Finitely many coordinates, real-valued measurable functions, all powers integrable. No
exponential moment is
assumed or used.

## References

* V. P. Leonov and A. N. Shiryaev, *On a method of calculation of semi-invariants*, Theory Probab.
  Appl. 4 (1959), 319–329.
* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983), 378–388.

## Tags

independence, cumulant, moment, product measure
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SetPartition

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **The partition exponential of a function carried by singletons** is the product over the
points: only the partition into singletons contributes. -/
theorem expSum_of_card_ne_one {R : Type*} [CommRing R] (K : Finset ι → R)
    (hK : ∀ C : Finset ι, C.card ≠ 1 → K C = 0) (B : Finset ι) :
    expSum K B = ∏ i ∈ B, K {i} := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [expSum_insert K hb, Finset.prod_insert hb, ← ih,
      Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T)]
    · rw [Finset.sdiff_empty]
      rfl
    · intro E _ hE
      rw [hK, zero_mul]
      rw [Finset.card_insert_of_notMem fun h => hb ?_]
      · intro h
        exact hE (Finset.card_eq_zero.mp (by omega))
      · exact (Finset.mem_powerset.mp ‹E ∈ T.powerset›) h

section Independent

variable {Z : Type*} [Fintype Z] {Ω : Z → Type*}
  [∀ z, MeasurableSpace (Ω z)] (ν : ∀ z, Measure (Ω z)) [∀ z, IsProbabilityMeasure (ν z)]
  (X : ∀ z, Ω z → ℝ)

/-- **The moment set function** of a real function under a measure: at `D`, the mixed moment
`∫ Π_{i∈D} X` of `|D|` copies of `X`. It is `0` where the product is not integrable. -/
noncomputable def momentSet {α : Type*} [MeasurableSpace α] (μ : Measure α) (Y : α → ℝ)
    (D : Finset ι) : ℝ :=
  ∫ ω, ∏ _i ∈ D, Y ω ∂μ

/-- The set function of a constant: `a` on singletons, `0` elsewhere. -/
def constCumulant (a : ℝ) (C : Finset ι) : ℝ :=
  if C.card = 1 then a else 0

/-- **Moments of a shifted sum of independent coordinates.** Under the product of probability
measures `ν z`, let every coordinate function `X z` have integrable powers. Then the mixed moment
`∫ Π_{i∈B} (a + Σ_z X_z)` is the partition exponential at `B` of the sum of the constant's set
function and of the partition logarithms of the coordinates' moment set functions: the
cumulants of a shifted independent sum add, the shift entering the first cumulant only. The
product is integrable. -/
theorem integral_prod_const_add_sum (hX : ∀ z, Measurable (X z))
    (hint : ∀ z (n : ℕ), Integrable (fun ω => X z ω ^ n) (ν z)) (a : ℝ) (B : Finset ι) :
    Integrable (fun x : ∀ z, Ω z => ∏ _i ∈ B, (a + ∑ z, X z (x z))) (Measure.pi ν) ∧
      ∫ x, ∏ _i ∈ B, (a + ∑ z, X z (x z)) ∂Measure.pi ν =
        expSum (fun C => constCumulant a C +
          ∑ z, logSum (momentSet (ν z) (X z)) C) B := by
  classical
  have hind : iIndepFun (fun z (x : ∀ z, Ω z) => X z (x z)) (Measure.pi ν) :=
    iIndepFun_pi fun z => (hX z).aemeasurable
  have hYm : ∀ z, Measurable fun x : ∀ z, Ω z => X z (x z) := fun z =>
    (hX z).comp (measurable_pi_apply z)
  suffices h : ∀ Z₀ : Finset Z, ∀ B : Finset ι,
      Integrable (fun x : ∀ z, Ω z => ∏ _i ∈ B, (a + ∑ z ∈ Z₀, X z (x z))) (Measure.pi ν) ∧
      ∫ x, ∏ _i ∈ B, (a + ∑ z ∈ Z₀, X z (x z)) ∂Measure.pi ν =
        expSum (fun C => constCumulant a C + ∑ z ∈ Z₀, logSum (momentSet (ν z) (X z)) C) B from
    h Finset.univ B
  intro Z₀
  induction Z₀ using Finset.induction_on with
  | empty =>
    intro B
    simp only [Finset.sum_empty, add_zero, Finset.prod_const]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    change a ^ B.card = expSum (constCumulant a) B
    rw [expSum_of_card_ne_one (constCumulant a) (fun C hC => if_neg hC)]
    simp [constCumulant]
  | insert z₀ Z₀ hz₀ ih =>
    intro B
    have hexp : ∀ x : ∀ z, Ω z, ∏ _i ∈ B, (a + ∑ z ∈ insert z₀ Z₀, X z (x z)) =
        ∑ t ∈ B.powerset, (∏ _i ∈ t, X z₀ (x z₀)) *
          ∏ _i ∈ B \ t, (a + ∑ z ∈ Z₀, X z (x z)) := by
      intro x
      rw [Finset.sum_insert hz₀]
      have := Finset.prod_add (fun _ : ι => X z₀ (x z₀)) (fun _ : ι => a + ∑ z ∈ Z₀, X z (x z)) B
      rw [← this]
      exact Finset.prod_congr rfl fun _ _ => by ring
    simp_rw [hexp]
    have hpair : ∀ t : Finset ι,
        IndepFun (fun x : ∀ z, Ω z => ∏ _i ∈ t, X z₀ (x z₀))
          (fun x : ∀ z, Ω z => ∏ _i ∈ B \ t, (a + ∑ z ∈ Z₀, X z (x z))) (Measure.pi ν) := by
      intro t
      have h1 : IndepFun (fun x : ∀ z, Ω z => ∑ z ∈ Z₀, X z (x z))
          (fun x : ∀ z, Ω z => X z₀ (x z₀)) (Measure.pi ν) := by
        convert hind.indepFun_finsetSum_of_notMem hYm hz₀ using 1
        funext x
        rw [Finset.sum_apply]
      exact h1.symm.comp (φ := fun y : ℝ => ∏ _i ∈ t, y)
        (ψ := fun s : ℝ => ∏ _i ∈ B \ t, (a + s)) (by fun_prop) (by fun_prop)
    have hW1 : ∀ t : Finset ι, Integrable (fun x : ∀ z, Ω z => ∏ _i ∈ t, X z₀ (x z₀))
        (Measure.pi ν) := by
      intro t
      simp only [Finset.prod_const]
      exact (measurePreserving_eval ν z₀).integrable_comp_of_integrable (hint z₀ t.card)
    have hterm : ∀ t : Finset ι, Integrable (fun x : ∀ z, Ω z =>
        (∏ _i ∈ t, X z₀ (x z₀)) * ∏ _i ∈ B \ t, (a + ∑ z ∈ Z₀, X z (x z))) (Measure.pi ν) :=
      fun t => (hpair t).integrable_mul (hW1 t) (ih (B \ t)).1
    refine ⟨integrable_finsetSum _ fun t _ => hterm t, ?_⟩
    rw [integral_finsetSum _ fun t _ => hterm t]
    have hval : ∀ t ∈ B.powerset,
        ∫ x, (∏ _i ∈ t, X z₀ (x z₀)) * ∏ _i ∈ B \ t, (a + ∑ z ∈ Z₀, X z (x z)) ∂Measure.pi ν =
          expSum (logSum (momentSet (ν z₀) (X z₀))) t *
            expSum (fun C => constCumulant a C +
              ∑ z ∈ Z₀, logSum (momentSet (ν z) (X z)) C) (B \ t) := by
      intro t _
      rw [(hpair t).integral_fun_mul_eq_mul_integral (hW1 t).aestronglyMeasurable
        (ih (B \ t)).1.aestronglyMeasurable, (ih (B \ t)).2, expSum_logSum]
      congr 1
      have hmap : ∫ x, ∏ _i ∈ t, X z₀ (x z₀) ∂Measure.pi ν = ∫ ω, ∏ _i ∈ t, X z₀ ω ∂ν z₀ := by
        rw [← (measurePreserving_eval ν z₀).map_eq, integral_map
          (measurable_pi_apply z₀).aemeasurable
          (Finset.measurable_prod _ fun _ _ => hX z₀).aestronglyMeasurable]
      rw [hmap]
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp
      · rw [withEmpty_of_nonempty _ ht]
        rfl
    rw [Finset.sum_congr rfl hval, ← expSum_add]
    congr 1
    funext C
    simp only [Pi.add_apply, Finset.sum_insert hz₀]
    ring

end Independent

end SetPartition
