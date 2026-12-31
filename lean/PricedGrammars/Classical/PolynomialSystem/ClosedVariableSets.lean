/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes

/-!
# Closed sets of variables of a polynomial system

Facts on a polynomial system and its mean matrix: the coefficients of a probabilistic system, the
support of the matrix, the series of a generation paired with a vector, and the behaviour of the
system on a closed set of variables.

## Main results

* `hasSum_dotProduct_mul_measureReal_generationVector`: the series of `⟨Z m, v⟩` over the values of
  a generation is `(M ^ m v)_R`.
* `evalReal_congr_of_closed_meanMatrix`: on a closed set the system reads its argument on the set
  only.

## Modeling decisions

* A set is closed when every variable with a positive mean entry from it lies in it.

## Scope

* No limit theorem is proved here.

## Tags

polynomial system, mean matrix, closed set
-/

@[expose] public section

open MeasureTheory MultitypeGaltonWatson
open scoped Matrix ProbabilityTheory

namespace MonotonePolySystem

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

omit [DecidableEq V] in
/-- The coefficients of each coordinate of a probabilistic system sum to one. -/
theorem IsProbabilistic.sum_coeff_eq_one (hF : F.IsProbabilistic) (R : V) : ∑ k, F.coeff R k = 1 :=
    by
  have := congrFun hF R
  simpa [MonotonePolySystem.evalReal] using this

omit [Fintype V] [DecidableEq V] in
/-- If a monomial of positive coefficient at `R` contains `S`, the entry `(R, S)` of the mean matrix
is positive. -/
theorem meanMatrix_pos_of_exponent_ne_zero {R S : V} {i : F.Monomial R} (hc : 0 < F.coeff R i)
    (he : F.exponent R i S ≠ 0) : 0 < F.meanMatrix R S := by
  have hm : F.meanMatrix R S = ∑ k, F.coeff R k * (F.exponent R k S : ℝ) := rfl
  rw [hm]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (F.coeff_nonneg R j) (Nat.cast_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos hc (Nat.cast_pos.2 (Nat.pos_of_ne_zero he))⟩

/-- **The series of `⟨Z m, v⟩`** from one individual of type `R`, for every vector `v`: the sum over
`j` of `⟨j, v⟩` times the probability that generation `m` equals `j` is `(M ^ m v)_R`. Here `M` is
the mean matrix, `Z m` is generation `m`, and every offspring measure `F.offspringMeasure R` is a
probability measure. -/
theorem hasSum_dotProduct_mul_measureReal_generationVector
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (R : V) (v : V → ℝ) (m : ℕ) :
    HasSum (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
        (offspringArrayLaw F.offspringMeasure).real
          {ω | generationVector (Pi.single R 1) m ω = j})
      (((F.meanMatrix ^ m) *ᵥ v) R) := by
  have hM := F.hasMeanMatrix_offspringMeasure
  have hs : ∀ j : V → ℕ,
      MeasurableSet {ω | generationVector (Pi.single R 1 : V → ℕ) m ω = j} := fun j =>
    measurable_generationVector _ m (measurableSet_singleton j)
  have hd : Pairwise (Function.onFun Disjoint fun j : V → ℕ =>
      {ω | generationVector (Pi.single R 1 : V → ℕ) m ω = j}) :=
    fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  have hU : (⋃ j : V → ℕ, {ω | generationVector (Pi.single R 1 : V → ℕ) m ω = j}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector _ m ω, rfl⟩
  have h := hasSum_integral_iUnion (μ := offspringArrayLaw F.offspringMeasure) hs hd
    (f := fun ω => (fun S => (generationVector (Pi.single R 1 : V → ℕ) m ω S : ℝ)) ⬝ᵥ v)
    (by rw [hU]; exact (integrable_dotProduct_generationVector hM _ m v).integrableOn)
  rw [hU, Measure.restrict_univ] at h
  have hval : ∫ ω, (fun S => (generationVector (Pi.single R 1 : V → ℕ) m ω S : ℝ)) ⬝ᵥ v
      ∂(offspringArrayLaw F.offspringMeasure) = ((F.meanMatrix ^ m) *ᵥ v) R := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun S _ => (integrable_generationVector hM _ m S).mul_const _]
    simp_rw [integral_mul_const, integral_generationVector_single hM R m]
    rfl
  rw [hval] at h
  have he : (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
      (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1 : V → ℕ) m ω = j}) = fun j =>
        ∫ ω in {ω | generationVector (Pi.single R 1 : V → ℕ) m ω = j},
          (fun S => (generationVector (Pi.single R 1 : V → ℕ) m ω S : ℝ)) ⬝ᵥ v
            ∂(offspringArrayLaw F.offspringMeasure) := by
    funext j
    rw [setIntegral_congr_fun (hs j) (g := fun _ => (fun S => (j S : ℝ)) ⬝ᵥ v)
      fun ω (hω : generationVector (Pi.single R 1 : V → ℕ) m ω = j) => by rw [hω],
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [he]
  exact h

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]
variable (F)

/-- From a variable of a closed set, the positive entries of the powers of the mean matrix stay in
the set. -/
theorem mem_of_meanMatrix_pow_pos_of_closed {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) (k : ℕ) :
    ∀ R ∈ L, ∀ S, 0 < (F.meanMatrix ^ k) R S → S ∈ L :=
  fun _ hR _ h => Matrix.ForwardClosed.mem_of_pow_pos F.meanMatrix_nonneg
    (fun R hR S hS => hL R hR S hS.ne') k hR h

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]
variable (F)

omit [DecidableEq V] in
/-- On a closed set of variables the system reads its argument on the set only. -/
theorem evalReal_congr_of_closed_meanMatrix {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    {y y' : V → ℝ} (h : ∀ S ∈ L, y S = y' S) {R : V} (hR : R ∈ L) :
    F.evalReal y R = F.evalReal y' R :=
  F.evalReal_congr_of_meanMatrix_pos fun S hS => h S (hL R hR S hS.ne')

end

end MonotonePolySystem
