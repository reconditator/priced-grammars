/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RowsOn
public import PricedGrammars.Classical.PolynomialSystem.StopOutside
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.IncrementVector

/-!
# The branching process of the stopped system

This module shows that the process of the system stopped outside a set `U` has the law obtained by
emptying, in the offspring array, the entries of the types outside `U`, and carries the limit
statement over cyclic classes from the stopped system back to the system. The mechanism is that
from a type of a closed set, one that no nonzero entry of the mean matrix leaves, the generations
almost surely never read an entry outside it.

## Main definitions

* `MultitypeGaltonWatson.stopRow`, `MultitypeGaltonWatson.stopArray` — emptying the offspring
  vectors of the types outside `U`.
* `MultitypeGaltonWatson.HasCyclicClassLimitsAt` — the limit statement at one type over a finite
  family of sets of types and their vectors.

## Main results

* `map_stopArray` — the emptied array has the law of the array of the stopped system.
* `HasCyclicClassLimitsAt.of_stopOutside` — at a type of a closed set, the statement for the stopped
  system gives it for the system.

## Modeling decisions

* The sets `C` of `tops` and the vectors `w C` are data of the statement; it asks of them nothing
  beyond its clauses.

## Scope

* The transfer asks the set to be closed and the start to lie in it.

## Tags

multitype branching process, stopping, cyclic class
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory MultitypeGaltonWatson
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The offspring vector `x` of the type `R`, replaced by zero if `R` is outside `U`. -/
def stopRow (U : Finset V) (R : V) (x : V → ℕ) : V → ℕ := if R ∈ U then x else 0

omit [Fintype V] in
/-- A type of `U` keeps its offspring vector. -/
theorem stopRow_of_mem {U : Finset V} {R : V} (h : R ∈ U) (x : V → ℕ) : stopRow U R x = x :=
  if_pos h

omit [Fintype V] in
/-- A type outside `U` gets the zero offspring vector. -/
theorem stopRow_of_notMem {U : Finset V} {R : V} (h : R ∉ U) (x : V → ℕ) : stopRow U R x = 0 :=
  if_neg h

omit [Fintype V] in
/-- `stopRow U R` is measurable. -/
theorem measurable_stopRow (U : Finset V) (R : V) : Measurable (stopRow U R) := by
  by_cases h : R ∈ U
  · have e : stopRow U R = id := funext fun x => stopRow_of_mem h x
    rw [e]
    exact measurable_id
  · have e : stopRow U R = fun _ => 0 := funext fun x => stopRow_of_notMem h x
    rw [e]
    exact measurable_const

/-- The offspring array with the entries of the types outside `U` replaced by zero. -/
def stopArray (U : Finset V) (ω : ℕ → V × ℕ → V → ℕ) : ℕ → V × ℕ → V → ℕ :=
  fun n j => stopRow U j.1 (ω n j)

omit [Fintype V] in
/-- `stopArray U` is measurable. -/
theorem measurable_stopArray (U : Finset V) : Measurable (stopArray U) :=
  measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun j =>
    (measurable_stopRow U j.1).comp ((measurable_pi_apply j).comp (measurable_pi_apply n))

/-- For the offspring laws of a monotone polynomial system, from a start on a closed set of types,
almost surely the generations read off the emptied array are those of the array. -/
theorem ae_generationVector_stopArray (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {U : Finset V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0) (z₀ : V → ℕ)
    (hz : ∀ R, R ∉ U → z₀ R = 0) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n,
      generationVector z₀ n (stopArray U ω) = generationVector z₀ n ω := by
  filter_upwards
    [ae_generationVector_eq_zero_of_closed F.hasMeanMatrix_offspringMeasure (U := (U : Set V))
    (fun R hR S hS => hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h)) z₀
    (fun R hR => hz R fun h => hR (Finset.mem_coe.2 h))] with ω hω n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext S
    rw [generationVector_succ, generationVector_succ, ih]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : R ∈ U
    · refine Finset.sum_congr rfl fun i _ => ?_
      change stopRow U R (ω n (R, i)) S = ω n (R, i) S
      rw [stopRow_of_mem hR]
    · rw [hω n R fun h => hR (Finset.mem_coe.1 h), Finset.range_zero, Finset.sum_empty,
        Finset.sum_empty]

/-- **The limit statement over the sets of `tops` at one type `R`**, for offspring laws `μ`, a
matrix `M`, a rate `ρ`, a period `H`, the order `n ^ j ρ ^ n` and vectors `w`: there are random
variables `W r C`, by residue `r` and set `C ∈ tops`, with the following properties.

* Along `n = H m + r`, almost surely `W r C ≥ 0`, `W r C = 0` if no `k ≡ r` modulo `H` has
  `((ρ⁻¹ • M) ^ k) R c > 0` with `c ∈ C`, and the counts of generation `n` divided by `n ^ j ρ ^ n`
  converge to `∑ C, W r C • w C`; the same in mean square, the squared differences being integrable.
* Almost surely `W r C ≠ 0` exactly when every generation `n` holds a type from which `C` is reached
  in `k` steps with `n + k ≡ r` modulo `H`; and `W r C` vanishes with probability below one when `R`
  reaches `C` in `k ≡ r` steps.
* Almost surely the `W r C`, `r < H`, are not all zero exactly when every generation holds a type of
  `C` or one that reaches `C`; and they are all zero with probability below one when `R` lies in `C`
  or reaches it.
* Each `W r C` is integrable, of positive mean when `R` reaches `C` in `k ≡ r` steps, and along
  `n = H m + r` the entries `(M ^ n) R S` divided by `n ^ j ρ ^ n` converge to
  `∑ C, E[W r C] • w C`. -/
def HasCyclicClassLimitsAt (μ : V → Measure (V → ℕ)) (M : Matrix V V ℝ)
    (ρ : ℝ) (H j : ℕ) (tops : Finset (Set V)) (w : Set V → V → ℝ) (R : V) : Prop :=
  ∃ W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ,
    (∀ r : ℕ,
      (∀ᵐ ω ∂offspringArrayLaw μ,
        (∀ C ∈ tops, 0 ≤ W r C ω) ∧
        (∀ C ∈ tops, (¬ ∃ c ∈ C, ∃ k, k % H = r % H ∧
            0 < ((ρ⁻¹ • M) ^ k) R c) → W r C ω = 0) ∧
        ∀ S, Tendsto (fun m : ℕ =>
          (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
            (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
          (𝓝 (∑ C ∈ tops, W r C ω * w C S))) ∧
      ∀ S, (∀ m : ℕ, Integrable (fun ω =>
          ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
            (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
            ∑ C ∈ tops, W r C ω * w C S) ^ 2) (offspringArrayLaw μ)) ∧
        Tendsto (fun m : ℕ => ∫ ω,
          ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
            (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
            ∑ C ∈ tops, W r C ω * w C S) ^ 2
          ∂offspringArrayLaw μ) atTop (𝓝 0)) ∧
    (∀ C ∈ tops, ∀ r : ℕ,
      {ω | W r C ω ≠ 0} =ᵐ[offspringArrayLaw μ]
        {ω | ∀ n, ∃ S, (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧
            0 < ((ρ⁻¹ • M) ^ k) S c) ∧
          generationVector (Pi.single R 1) n ω S ≠ 0} ∧
      ((∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) R c) →
        (offspringArrayLaw μ).real {ω | W r C ω = 0} < 1)) ∧
    (∀ C ∈ tops,
      {ω | ∃ r < H, W r C ω ≠ 0} =ᵐ[offspringArrayLaw μ]
        {ω | ∀ n, ∃ S, (S ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • M).Reachable S c) ∧
          generationVector (Pi.single R 1) n ω S ≠ 0} ∧
      ((R ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • M).Reachable R c) →
        (offspringArrayLaw μ).real {ω | ∀ r < H, W r C ω = 0} < 1)) ∧
    ∀ r : ℕ,
      (∀ C ∈ tops, Integrable (W r C) (offspringArrayLaw μ) ∧
        ((∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) R c) →
          0 < ∫ ω, W r C ω ∂offspringArrayLaw μ)) ∧
      ∀ S, Tendsto (fun m : ℕ => (M ^ (H * m + r)) R S /
          (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
        (𝓝 (∑ C ∈ tops, (∫ ω, W r C ω ∂offspringArrayLaw μ) * w C S))

end MultitypeGaltonWatson

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The exponents of a monomial in the system stopped outside `U` are those of the system at a type
of `U`, and zero at a type outside `U`. -/
theorem exponent_stopOutside_eq_stopRow (F : MonotonePolySystem V) (U : Finset V) (R : V)
    (k : F.Monomial R) :
    (stopOutside F U).exponent R k = MultitypeGaltonWatson.stopRow U R (F.exponent R k) := by
  funext S
  change (@ite _ (R ∈ (U : Set V)) (Classical.propDecidable _) (F.exponent R k S) 0) = _
  by_cases h : R ∈ U
  · rw [if_pos (Finset.mem_coe.2 h), MultitypeGaltonWatson.stopRow_of_mem h]
  · rw [if_neg (fun h' => h (Finset.mem_coe.1 h')), MultitypeGaltonWatson.stopRow_of_notMem h]
    rfl

omit [Fintype V] in
/-- The mean matrix of the stopped system is the mean matrix with the rows outside `U` zero. -/
theorem meanMatrix_stopOutside_eq_rowsOn (F : MonotonePolySystem V) (U : Finset V) :
    (stopOutside F U).meanMatrix = rowsOn F.meanMatrix U := by
  funext R S
  by_cases h : R ∈ U
  · rw [rowsOn_apply_of_mem h]
    change ∑ k : F.Monomial R, F.coeff R k * (((stopOutside F U).exponent R k S : ℕ) : ℝ) =
      ∑ k : F.Monomial R, F.coeff R k * ((F.exponent R k S : ℕ) : ℝ)
    exact Finset.sum_congr rfl fun k _ => by
      rw [exponent_stopOutside_eq_stopRow, stopRow_of_mem h]
  · rw [rowsOn_apply_of_notMem h]
    change ∑ k : F.Monomial R, F.coeff R k * (((stopOutside F U).exponent R k S : ℕ) : ℝ) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [exponent_stopOutside_eq_stopRow, stopRow_of_notMem h, Pi.zero_apply, Nat.cast_zero,
      mul_zero]

end MonotonePolySystem

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The offspring law of a type in the stopped system is that of the type, emptied outside `U`. -/
theorem offspringMeasure_stopOutside [Finite V] (F : MonotonePolySystem V) (U : Finset V)
    (R : V) :
    (stopOutside F U).offspringMeasure R = (F.offspringMeasure R).map (stopRow U R) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_stopRow U R) hs,
    MonotonePolySystem.offspringMeasure_apply_eq_sum,
    MonotonePolySystem.offspringMeasure_apply_eq_sum]
  change ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) *
      Set.indicator s 1 ((stopOutside F U).exponent R k) =
    ∑ k : F.Monomial R, ENNReal.ofReal (F.coeff R k) *
      Set.indicator (stopRow U R ⁻¹' s) 1 (F.exponent R k)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [exponent_stopOutside_eq_stopRow]
  by_cases h : stopRow U R (F.exponent R k) ∈ s
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (show F.exponent R k ∈ stopRow U R ⁻¹' s from h)]
    rfl
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show F.exponent R k ∉ stopRow U R ⁻¹' s from h)]

/-- The offspring laws of the stopped system are probability measures when those of the system
are. -/
instance isProbabilityMeasure_offspringMeasure_stopOutside {W : Type*} [Finite W]
    (F : MonotonePolySystem W) [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (U : Finset W)
    (R : W) : IsProbabilityMeasure ((stopOutside F U).offspringMeasure R) := by
  have := Fintype.ofFinite W
  exact MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
    (isProbabilistic_stopOutside F _
      (F.isProbabilityMeasure_offspringMeasure_iff.1 inferInstance)) R

omit [Fintype V] in
/-- **The offspring array with the entries of the types outside `U` emptied has the law of the
offspring array of the stopped system.** -/
theorem map_stopArray [Finite V] (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (U : Finset V) :
    (offspringArrayLaw F.offspringMeasure).map (stopArray U) =
      offspringArrayLaw (stopOutside F U).offspringMeasure := by
  have h1 : (Measure.infinitePi fun j : V × ℕ => F.offspringMeasure j.1).map
      (fun (η : V × ℕ → V → ℕ) (j : V × ℕ) => stopRow U j.1 (η j)) =
      Measure.infinitePi fun j : V × ℕ => (stopOutside F U).offspringMeasure j.1 := by
    have h := Measure.infinitePi_map_pi (μ := fun j : V × ℕ => F.offspringMeasure j.1)
      (f := fun (j : V × ℕ) => stopRow U j.1) (fun j => measurable_stopRow U j.1)
    simp only [← offspringMeasure_stopOutside] at h
    exact h
  have h2 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun j : V × ℕ => F.offspringMeasure j.1)
    (f := fun (_ : ℕ) (η : V × ℕ → V → ℕ) (j : V × ℕ) => stopRow U j.1 (η j))
    (fun _ => measurable_pi_lambda _ fun j =>
      (measurable_stopRow U j.1).comp (measurable_pi_apply j))
  simp only [h1] at h2
  exact h2

/-- **From the stopped system to the system.** At a type of a closed set `U`, the limit statement
for the system stopped outside `U` holds for the system itself. -/
theorem HasCyclicClassLimitsAt.of_stopOutside {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {U : Finset V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0) {M : Matrix V V ℝ} {ρ : ℝ} {H j : ℕ}
    {tops : Finset (Set V)} {w : Set V → V → ℝ} {R : V} (hR : R ∈ U)
    (h : HasCyclicClassLimitsAt (stopOutside F U).offspringMeasure M ρ H j tops w R) :
    HasCyclicClassLimitsAt F.offspringMeasure M ρ H j tops w R := by
  obtain ⟨W', h1, h2, h3, h4⟩ := h
  have hΦ := measurable_stopArray (V := V) U
  have hmap := map_stopArray F U
  have hgen := ae_generationVector_stopArray F hcl (Pi.single R 1) fun R' hR' =>
    Pi.single_eq_of_ne (fun e => hR' (by rw [e]; exact hR)) 1
  refine ⟨fun r C ω => W' r C (stopArray U ω),
    fun r => ⟨?_, fun S => ⟨fun m => ?_, ?_⟩⟩,
    fun C hC r => ⟨?_, fun hph => ?_⟩,
    fun C hC => ⟨?_, fun hRC => ?_⟩,
    fun r => ⟨fun C hC => ⟨?_, fun hph => ?_⟩, fun S => ?_⟩⟩
  · filter_upwards [ae_comp_of_map_eq hΦ hmap (h1 r).1, hgen] with ω hω hg
    refine ⟨hω.1, hω.2.1, fun S => ?_⟩
    have h := hω.2.2 S
    simp only [hg] at h
    exact h
  · refine (integrable_comp_of_map_eq hΦ hmap (((h1 r).2 S).1 m)).congr ?_
    filter_upwards [hgen] with ω hg
    simp only [hg]
  · refine (((h1 r).2 S).2).congr fun m => ?_
    rw [← integral_comp_of_map_eq hΦ hmap (((h1 r).2 S).1 m)]
    refine integral_congr_ae ?_
    filter_upwards [hgen] with ω hg
    simp only [hg]
  · refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_comp_of_map_eq hΦ hmap (Filter.eventuallyEq_set.1 (h2 C hC r).1), hgen]
      with ω hω hg
    simp only [hg] at hω
    exact hω
  · exact lt_of_le_of_lt (measureReal_preimage_le_of_map_eq hΦ hmap {ω' | W' r C ω' = 0})
      ((h2 C hC r).2 hph)
  · refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_comp_of_map_eq hΦ hmap (Filter.eventuallyEq_set.1 (h3 C hC).1), hgen]
      with ω hω hg
    simp only [hg] at hω
    exact hω
  · exact lt_of_le_of_lt
      (measureReal_preimage_le_of_map_eq hΦ hmap {ω' | ∀ r < H, W' r C ω' = 0})
      ((h3 C hC).2 hRC)
  · exact integrable_comp_of_map_eq hΦ hmap ((h4 r).1 C hC).1
  · rw [integral_comp_of_map_eq hΦ hmap ((h4 r).1 C hC).1]
    exact ((h4 r).1 C hC).2 hph
  · have e : ∑ C ∈ tops,
          (∫ ω, W' r C (stopArray U ω) ∂offspringArrayLaw F.offspringMeasure) * w C S =
        ∑ C ∈ tops,
          (∫ ω, W' r C ω ∂offspringArrayLaw (stopOutside F U).offspringMeasure) * w C S :=
      Finset.sum_congr rfl fun C hC => by
        rw [integral_comp_of_map_eq hΦ hmap ((h4 r).1 C hC).1]
    rw [e]
    exact (h4 r).2 S

end MultitypeGaltonWatson
