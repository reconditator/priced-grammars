/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.RowsOn
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion

/-!
# The block of a polynomial system on a set of types

`U` is a set of types of a probabilistic polynomial system. The block system on `U` keeps the types
of `U` and, of their children, those in `U`; the other types have no children. Its mean matrix is
the block of the mean matrix on `U`. When `U` holds the start and every type that lies on a walk
from the start to a type of `U`, the generations of the block system are almost surely the
generations of the system, read on `U`.

## Main definitions

* `blockSystem` — the block system on `U`.
* `blockArray` — the same operation on an offspring array.

## Main results

* `meanMatrix_blockSystem` — its mean matrix is the block of the mean matrix on `U`.
* `map_blockArray` — the law of the offspring array of the block system.
* `ae_generationVector_blockArray` — from one individual of a type `R₀ ∈ U`, when `U` holds every
  type reached from `R₀` that has a child in `U`, the generations of the block system are almost
  surely those of the system, read on `U`.
* `ae_offspring_eq_zero_of_meanMatrix_eq_zero`, `ae_pow_pos_of_generationVector_ne_zero` — almost
  surely a type has children only where the mean matrix is positive, and a type present in
  generation `n` is reached from the start in `n` steps.

## Modeling decisions

* The block system has the same types as the system; types outside `U` are childless, not removed.

## Scope

* Finitely many types, probabilistic systems.

## Tags

branching process, polynomial system, block
-/

@[expose] public section

open Matrix MonotonePolySystem MeasureTheory MultitypeGaltonWatson

namespace MultitypeGaltonWatson

section

variable {V : Type*}

open Classical in
/-- The offspring vector of a type, read on `U`; empty when the type is not in `U`. -/
noncomputable def blockRow (U : Set V) (R : V) (x : V → ℕ) : V → ℕ :=
  fun S => if R ∈ U ∧ S ∈ U then x S else 0

/-- Inside the set nothing changes. -/
theorem blockRow_of_mem {U : Set V} {R S : V} (hR : R ∈ U) (hS : S ∈ U) (x : V → ℕ) :
    blockRow U R x S = x S := if_pos ⟨hR, hS⟩

/-- A type outside the set has no children in the block system. -/
theorem blockRow_of_notMem_left {U : Set V} {R : V} (hR : R ∉ U) (x : V → ℕ) (S : V) :
    blockRow U R x S = 0 := if_neg fun h => hR h.1

/-- No type has a child outside the set in the block system. -/
theorem blockRow_of_notMem_right {U : Set V} {S : V} (hS : S ∉ U) (R : V) (x : V → ℕ) :
    blockRow U R x S = 0 := if_neg fun h => hS h.2

/-- Reading an offspring vector on `U` is measurable. -/
theorem measurable_blockRow (U : Set V) (R : V) : Measurable (blockRow U R) := by
  classical
  refine measurable_pi_lambda _ fun S => ?_
  by_cases h : R ∈ U ∧ S ∈ U
  · have e : (fun x : V → ℕ => blockRow U R x S) = fun x => x S := funext fun x => if_pos h
    rw [e]
    exact measurable_pi_apply S
  · have e : (fun x : V → ℕ => blockRow U R x S) = fun _ => 0 := funext fun x => if_neg h
    rw [e]
    exact measurable_const

/-- An offspring array read on `U`. -/
noncomputable def blockArray (U : Set V) (ω : ℕ → V × ℕ → V → ℕ) : ℕ → V × ℕ → V → ℕ :=
  fun n j => blockRow U j.1 (ω n j)

/-- Reading an offspring array on `U` is measurable. -/
theorem measurable_blockArray (U : Set V) : Measurable (blockArray U) :=
  measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun j =>
    (measurable_blockRow U j.1).comp ((measurable_pi_apply j).comp (measurable_pi_apply n))

/-- **Almost surely a type has children only where the mean matrix is positive.** Here the system
`F` is probabilistic. -/
theorem ae_offspring_eq_zero_of_meanMatrix_eq_zero [Finite V] (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n (R : V) (i : ℕ) (S : V),
      F.meanMatrix R S = 0 → ω n (R, i) S = 0 := by
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro R
  rw [ae_all_iff]; intro i
  have h : ∀ᵐ x ∂F.offspringMeasure R, ∀ S : V, F.meanMatrix R S = 0 → x S = 0 := by
    rw [MonotonePolySystem.ae_offspringMeasure_iff]
    intro k hk S hS
    by_contra hne
    exact ((F.meanMatrix_pos_iff R S).2 ⟨k, hk, Nat.pos_of_ne_zero hne⟩).ne' hS
  rw [← MultitypeGaltonWatson.map_offspring (μ := F.offspringMeasure) n R i] at h
  exact ae_of_ae_map ((measurable_pi_apply (R, i)).comp (measurable_pi_apply n)).aemeasurable h

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Almost surely a type present in generation `n` is reached from the start in `n` steps.** Here
the system `F` is probabilistic. -/
theorem ae_pow_pos_of_generationVector_ne_zero (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n T, generationVector z₀ n ω T ≠ 0 →
      ∃ R, z₀ R ≠ 0 ∧ 0 < (F.meanMatrix ^ n) R T := by
  filter_upwards [ae_offspring_eq_zero_of_meanMatrix_eq_zero F] with ω hω n
  induction n with
  | zero =>
    intro T hT
    exact ⟨T, hT, by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
  | succ n ih =>
    intro T hT
    rw [generationVector_succ] at hT
    obtain ⟨R', -, hR'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    obtain ⟨i, hi, hiT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR'
    obtain ⟨R, hR, hp⟩ := ih R' (fun h0 => by rw [h0] at hi; simp at hi)
    refine ⟨R, hR, Matrix.pow_add_apply_pos F.meanMatrix_nonneg hp ?_⟩
    rw [pow_one]
    exact lt_of_le_of_ne (F.meanMatrix_nonneg R' T) fun h0 => hiT (hω n R' i T h0.symm)

/-- **The generations of the block system are the generations of the system, read on `U`**, when `U`
holds the start `R₀` and every type reached from `R₀` that has a child in `U`. This holds almost
surely from one individual of type `R₀`. Here the system `F` is probabilistic. -/
theorem ae_generationVector_blockArray (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {U : Set V} {R₀ : V} (hR₀ : R₀ ∈ U)
    (hU : ∀ R T, (R = R₀ ∨ F.meanMatrix.Reachable R₀ R) → 0 < F.meanMatrix R T → T ∈ U → R ∈ U) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n,
      (∀ T ∈ U, generationVector (Pi.single R₀ 1) n (blockArray U ω) T =
        generationVector (Pi.single R₀ 1) n ω T) ∧
      ∀ T, T ∉ U → generationVector (Pi.single R₀ 1) n (blockArray U ω) T = 0 := by
  filter_upwards [ae_offspring_eq_zero_of_meanMatrix_eq_zero F,
    ae_pow_pos_of_generationVector_ne_zero F (Pi.single R₀ 1)] with ω hω hpos n
  induction n with
  | zero =>
    refine ⟨fun T _ => rfl, fun T hT => ?_⟩
    rw [generationVector_zero]
    exact Pi.single_eq_of_ne (fun h => hT (by rw [h]; exact hR₀)) 1
  | succ n ih =>
    constructor
    · intro T hT
      rw [generationVector_succ, generationVector_succ]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hR : R ∈ U
      · rw [ih.1 R hR]
        exact Finset.sum_congr rfl fun i _ => blockRow_of_mem hR hT _
      · rw [ih.2 R hR, Finset.range_zero, Finset.sum_empty]
        refine (Finset.sum_eq_zero fun i hi => by_contra fun hne => hR ?_).symm
        have hgen : generationVector (Pi.single R₀ 1) n ω R ≠ 0 := fun h0 => by
          rw [h0] at hi; simp at hi
        obtain ⟨R', hR', hp⟩ := hpos n R hgen
        have e : R' = R₀ := by_contra fun h => hR' (Pi.single_eq_of_ne h 1)
        rw [e] at hp
        refine hU R T ?_ (lt_of_le_of_ne (F.meanMatrix_nonneg R T)
          fun h0 => hne (hω n R i T h0.symm)) hT
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [pow_zero, Matrix.one_apply] at hp
          by_cases h : R₀ = R
          · exact Or.inl h.symm
          · rw [if_neg h] at hp; exact absurd hp (lt_irrefl 0)
        · exact Or.inr ⟨n, hn, hp⟩
    · intro T hT
      rw [generationVector_succ]
      exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun i _ =>
        blockRow_of_notMem_right hT R _

/-! ### Systems -/

/-- Almost surely the generations from `R` hold only types reached from `R`, or `R` itself. Here the
system `F` is probabilistic. -/
theorem ae_mem_reachFinset (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (R : V) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n S,
      generationVector (Pi.single R 1) n ω S ≠ 0 → S ∈ F.meanMatrix.reachFinset R := by
  filter_upwards [ae_pow_pos_of_generationVector_ne_zero F (Pi.single R 1)] with ω hω n S hS
  obtain ⟨R', hR', hp⟩ := hω n S hS
  have e : R' = R := by_contra fun h => hR' (Pi.single_eq_of_ne h 1)
  rw [e] at hp
  exact mem_reachFinset_of_pow_pos F.meanMatrix_nonneg (Matrix.self_mem_reachFinset _ R) hp

end

end MultitypeGaltonWatson

namespace MonotonePolySystem

variable {V : Type*}

/-- **The block system of a polynomial system on a set `U` of types**: the types of `U` with their
children in `U`; the other types have no children. -/
noncomputable def blockSystem (F : MonotonePolySystem V) (U : Set V) : MonotonePolySystem V where
  Monomial := F.Monomial
  monomialFintype := F.monomialFintype
  coeff := F.coeff
  coeff_nonneg := F.coeff_nonneg
  exponent := fun R k => blockRow U R (F.exponent R k)

/-- **The mean matrix of the block system on `U` is the block of the mean matrix on `U`.** -/
theorem meanMatrix_blockSystem (F : MonotonePolySystem V) (U : Set V) :
    (blockSystem F U).meanMatrix = F.meanMatrix.blockOn U := by
  funext R S
  change ∑ k : F.Monomial R, F.coeff R k * ((blockRow U R (F.exponent R k) S : ℕ) : ℝ) = _
  by_cases hR : R ∈ U
  · by_cases hS : S ∈ U
    · rw [Matrix.blockOn_of_mem hR hS]
      exact Finset.sum_congr rfl fun k _ => by rw [blockRow_of_mem hR hS]
    · rw [Matrix.blockOn_of_notMem_right hS]
      exact Finset.sum_eq_zero fun k _ => by
        rw [blockRow_of_notMem_right hS, Nat.cast_zero, mul_zero]
  · rw [Matrix.blockOn_of_notMem_left hR]
    exact Finset.sum_eq_zero fun k _ => by
      rw [blockRow_of_notMem_left hR, Nat.cast_zero, mul_zero]

end MonotonePolySystem

namespace MultitypeGaltonWatson

variable {V : Type*}

/-- The offspring law of a type in the block system: that of the type, read on `U`. -/
theorem offspringMeasure_blockSystem [Finite V] (F : MonotonePolySystem V) (U : Set V) (R : V) :
    (blockSystem F U).offspringMeasure R = (F.offspringMeasure R).map (blockRow U R) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_blockRow U R) hs,
    MonotonePolySystem.offspringMeasure_apply_eq_sum,
    MonotonePolySystem.offspringMeasure_apply_eq_sum]
  change ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) *
      Set.indicator s 1 (blockRow U R (F.exponent R k)) =
    ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) *
      Set.indicator (blockRow U R ⁻¹' s) 1 (F.exponent R k)
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : blockRow U R (F.exponent R k) ∈ s
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (show F.exponent R k ∈ blockRow U R ⁻¹' s from h)]
    rfl
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show F.exponent R k ∉ blockRow U R ⁻¹' s from h)]

/-- The offspring laws of the block system are probability measures. -/
instance isProbabilityMeasure_offspringMeasure_blockSystem [Finite V] (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (U : Set V) (R : V) :
    IsProbabilityMeasure ((blockSystem F U).offspringMeasure R) := by
  rw [offspringMeasure_blockSystem]
  exact Measure.isProbabilityMeasure_map (measurable_blockRow U R).aemeasurable

/-- **The offspring array read on `U` has the law of the offspring array of the block system.** Here
the system `F` is probabilistic. -/
theorem map_blockArray [Finite V] (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (U : Set V) :
    (offspringArrayLaw F.offspringMeasure).map (blockArray U) =
      offspringArrayLaw (blockSystem F U).offspringMeasure := by
  have h1 : (Measure.infinitePi fun j : V × ℕ => F.offspringMeasure j.1).map
      (fun (η : V × ℕ → V → ℕ) (j : V × ℕ) => blockRow U j.1 (η j)) =
      Measure.infinitePi fun j : V × ℕ => (blockSystem F U).offspringMeasure j.1 := by
    have h := Measure.infinitePi_map_pi (μ := fun j : V × ℕ => F.offspringMeasure j.1)
      (f := fun (j : V × ℕ) => blockRow U j.1) (fun j => measurable_blockRow U j.1)
    simp only [← offspringMeasure_blockSystem] at h
    exact h
  have h2 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun j : V × ℕ => F.offspringMeasure j.1)
    (f := fun (_ : ℕ) (η : V × ℕ → V → ℕ) (j : V × ℕ) => blockRow U j.1 (η j))
    (fun _ => measurable_pi_lambda _ fun j =>
      (measurable_blockRow U j.1).comp (measurable_pi_apply j))
  simp only [h1] at h2
  exact h2

end MultitypeGaltonWatson
