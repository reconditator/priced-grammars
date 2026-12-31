/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The extinction criterion of a probabilistic polynomial system

For a probabilistic polynomial system `𝔉` on a finite set `V` (`𝔉(𝟙) = 𝟙`; the offspring
generating function of a multitype Galton–Watson process with finitely supported offspring) the
least solution `q` is the vector of extinction probabilities. This file proves the generation
bound `𝟙 − 𝔉^n(0) ≤ 𝔉′(𝟙)^n 𝟙` and the extinction criterion: with no final component, `q = 𝟙`
exactly when the mean matrix `𝔉′(𝟙)` has spectral radius at most one.

## Main results

* `MonotonePolySystem.one_sub_evalReal_le` — for a probabilistic system and `y ∈ [0, 1]^V`,
  `𝟙 − 𝔉(y) ≤ 𝔉′(𝟙)(𝟙 − y)`.
* `MonotonePolySystem.one_sub_iterate_le_pow_mulVec` — for a probabilistic system, `s ∈ [0, 1]^V`
  and every `n`, `𝟙 − 𝔉^n(s) ≤ 𝔉′(𝟙)^n (𝟙 − s)`.
* `MonotonePolySystem.one_sub_iterate_evalReal_le` — **the generation bound**: for a
  probabilistic system and every `n`, `𝟙 − 𝔉^n(0) ≤ 𝔉′(𝟙)^n 𝟙` (real iteration).
* `MonotonePolySystem.isFinalComponent_iff_isFinalSet` — a component is final exactly when it is
  a final set (`MultitypeGaltonWatson.IsFinalSet`) of the offspring laws of the system.
* `MonotonePolySystem.leastSolution_eq_zero_of_isFinalComponent` — the least solution vanishes on
  every final component (no probabilistic hypothesis).
* `MonotonePolySystem.not_isFinalComponent_of_pos` — a least solution positive at every variable
  leaves no final component.
* `MonotonePolySystem.spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one` — `q = 𝟙` forces
  `ρ(𝔉′(𝟙)) ≤ 1`, for every system (no probabilistic or final-component hypothesis).
* `MonotonePolySystem.leastSolution_eq_one_of_spectralRadius_le_one` — for a probabilistic system
  with no final component, `ρ(𝔉′(𝟙)) ≤ 1` gives `q = 𝟙`.
* `MonotonePolySystem.leastSolution_eq_one_iff` — **the extinction criterion**: for a
  probabilistic system with no final component, `q = 𝟙 ↔ ρ(𝔉′(𝟙)) ≤ 1`.
* `MonotonePolySystem.leastSolution_eq_one_iff_of_pos` — the same for a probabilistic system
  whose least solution is positive at every variable.
* `MonotonePolySystem.evalReal_le_one` — a probabilistic system maps `[0, 1]^V` into `[0, 1]^V`.
* `MonotonePolySystem.ae_offspringMeasure_iff` — "almost surely" under the offspring law of `R` is
  "at every monomial of `𝔉_R` with positive coefficient".

## Modeling decisions

* Final components are those of `MonotonePolySystem.IsFinalComponent`: a strongly connected class
  `C` of the dependency graph on which every monomial with positive coefficient has exponents
  summing to exactly one over `C` (one child with a type in `C`, others outside allowed). The
  hypothesis "no final component" is `∀ C, ¬ F.IsFinalComponent C`.
* The least solution is in `[0, ∞]^V`; for a probabilistic system it lies in `[0, 1]^V`
  (`MonotonePolySystem.leastSolution_le_one`) and the proofs work with its real values.
* The spectral radius is `spectralRadius ℂ (A.map Complex.ofReal)`, valued in `ℝ≥0∞`.
* The generation bound is stated for the real iteration `(𝔉_ℝ)^n(0)`, which is the iteration in
  `[0, ∞]^V` read through `ENNReal.ofReal` (`MonotonePolySystem.iterate_eq_ofReal`).
* The system is read as a family of finitely supported offspring laws
  (`MonotonePolySystem.offspringMeasure`): its generating function is `𝔉`, its mean matrix is
  `𝔉′(𝟙)` and its extinction vector is `q`. The tangent bound, the vanishing of `q` on a final
  component and the sufficiency are the statements for general offspring laws at these laws
  (`MultitypeGaltonWatson.one_sub_genFun_le`,
  `MultitypeGaltonWatson.iterate_genFun_zero_eq_zero_of_isFinalSet`,
  `MultitypeGaltonWatson.exists_isFinalSet_sccClass_of_extinctionVector_ne_one`).
* A final set of offspring laws need not be strongly connected, a final component is: the
  sufficiency uses that, at radius at most one, `q ≠ 𝟙` gives a final set that is a component.
* The necessity is the divergence bridge at `y = 𝟙`.

## Scope

* The no-final-component hypothesis cannot be dropped from the sufficiency: on a final component
  the least solution is `0` (`MonotonePolySystem.leastSolution_eq_zero_of_isFinalComponent`),
  whatever the radius. It is not used for the necessity.
* The criterion characterises `q = 𝟙` at every variable at once; which variables have `q < 1`
  when the radius exceeds one is not described here.
* The generation bound is one-sided and uses only that each coordinate is convex on `[0, 1]^V`;
  no lower bound and no asymptotic rate is claimed.
* Expected sizes, criticality (`ρ = 1`) and the finiteness of moments are not treated here.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, ch. II.
* B. A. Sevastyanov, *Branching Processes*, Nauka, 1971, ch. IV.
* K. Etessami and M. Yannakakis, *Recursive Markov chains, stochastic grammars, and monotone
  systems of nonlinear equations*, J. ACM 56 (2009), §8.

## Tags

probabilistic polynomial system, extinction probability, multitype branching process,
Galton–Watson, mean matrix, spectral radius, final class
-/

@[expose] public section

open scoped ENNReal Matrix

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-! ### The generation bound -/

/-- On `[0, 1]^V` a probabilistic system stays in `[0, 1]`. -/
theorem evalReal_le_one (hF : F.IsProbabilistic) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (R : V) : F.evalReal y R ≤ 1 := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← F.genFun_offspringMeasure]
  exact (MultitypeGaltonWatson.genFun_mem_Icc ⟨hy0, hy1⟩).2 R

/-- **The tangent bound at `𝟙`**: for a probabilistic system and `y ∈ [0, 1]^V`,
`𝟙 − 𝔉(y) ≤ 𝔉′(𝟙)(𝟙 − y)`, each coordinate being convex. -/
theorem one_sub_evalReal_le (hF : F.IsProbabilistic) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (R : V) : 1 - F.evalReal y R ≤ (F.meanMatrix *ᵥ (1 - y)) R := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.one_sub_genFun_le F.hasMeanMatrix_offspringMeasure ⟨hy0, hy1⟩ R

variable [DecidableEq V]

variable {F} in
/-- The complement of the `n`-th iterate of a probabilistic system from a start `s` in the unit cube
is at most the `n`-th power of the mean matrix applied to `1 - s`. -/
theorem one_sub_iterate_le_pow_mulVec (hF : F.IsProbabilistic) {s : V → ℝ}
    (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) (n : ℕ) (R : V) :
    1 - F.evalReal^[n] s R ≤ ((F.meanMatrix ^ n) *ᵥ fun S => 1 - s S) R := by
  have hcube : ∀ m, (∀ S, 0 ≤ F.evalReal^[m] s S) ∧ ∀ S, F.evalReal^[m] s S ≤ 1 := by
    intro m
    induction m with
    | zero => exact ⟨hs0, hs1⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨F.evalReal_nonneg ih.1, F.evalReal_le_one hF ih.1 ih.2⟩
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    refine (F.one_sub_evalReal_le hF (hcube n).1 (hcube n).2 R).trans ?_
    change ∑ S, F.meanMatrix R S * (1 - F.evalReal^[n] s S) ≤
      ∑ S, F.meanMatrix R S * ((F.meanMatrix ^ n) *ᵥ fun S => 1 - s S) S
    exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (ih S) (F.meanMatrix_nonneg R S)

/-- **The generation bound**: for a probabilistic system and every `n`,
`𝟙 − 𝔉^n(0) ≤ 𝔉′(𝟙)^n 𝟙` (the iteration read in real arithmetic, `iterate_eq_ofReal`). -/
theorem one_sub_iterate_evalReal_le (hF : F.IsProbabilistic) (n : ℕ) (R : V) :
    1 - (F.evalReal)^[n] 0 R ≤ (F.meanMatrix ^ n *ᵥ 1) R := by
  simpa [Pi.one_def] using
    one_sub_iterate_le_pow_mulVec hF (s := 0) (fun _ => le_rfl) (fun _ => zero_le_one) n R

/-! ### Final components -/

omit [Fintype V] [DecidableEq V] in
/-- A property holds almost surely under the offspring law of `R` exactly when it holds at the
exponent vector of every monomial of `𝔉_R` with positive coefficient. -/
theorem ae_offspringMeasure_iff [Finite V] {R : V} {p : (V → ℕ) → Prop} :
    (∀ᵐ x ∂F.offspringMeasure R, p x) ↔ ∀ k, 0 < F.coeff R k → p (F.exponent R k) := by
  rw [MeasureTheory.ae_iff, offspringMeasure_apply_eq_sum, Finset.sum_eq_zero_iff]
  refine forall_congr' fun k => ?_
  by_cases hp : p (F.exponent R k) <;> simp [hp]

/-- **Final components are the final sets that are components**: a component `C` is final exactly
when, under the offspring laws of the system, every type in `C` has almost surely exactly one
child with a type in `C`. -/
theorem isFinalComponent_iff_isFinalSet (C : Finset V) :
    F.IsFinalComponent C ↔
      F.IsComponent C ∧ MultitypeGaltonWatson.IsFinalSet F.offspringMeasure C := by
  simp only [IsFinalComponent, MultitypeGaltonWatson.IsFinalSet, ae_offspringMeasure_iff]
  refine and_congr_right fun ⟨R, hR⟩ => (and_iff_right ⟨R, ?_⟩).symm
  rw [← Finset.mem_coe, hR]
  exact Matrix.self_mem_sccClass _ R

/-- **A final component never empties**: the least solution vanishes on every final component. The
system need not be probabilistic. -/
theorem leastSolution_eq_zero_of_isFinalComponent {C : Finset V} (hC : F.IsFinalComponent C)
    {R : V} (hR : R ∈ C) : F.leastSolution R = 0 := by
  rw [← F.iSup_iterate, iSup_apply]
  refine ENNReal.iSup_eq_zero.2 fun n => ?_
  have h := MultitypeGaltonWatson.iterate_genFun_zero_eq_zero_of_isFinalSet
    ((F.isFinalComponent_iff_isFinalSet C).1 hC).2 n R hR
  rw [funext F.genFun_offspringMeasure] at h
  simp only [F.iterate_eq_ofReal, h, ENNReal.ofReal_zero]

/-- A positive least solution leaves no final component. -/
theorem not_isFinalComponent_of_pos (hpos : ∀ R, 0 < F.leastSolution R) (C : Finset V) :
    ¬ F.IsFinalComponent C := fun hC => by
  obtain ⟨R, hR⟩ := ((F.isFinalComponent_iff_isFinalSet C).1 hC).2.1
  exact (hpos R).ne' (F.leastSolution_eq_zero_of_isFinalComponent hC hR)

/-! ### The criterion -/

/-- **Radius at most one is necessary for the least solution to be `𝟙`**: if the least solution `Z`
is `𝟙`, the mean matrix has spectral radius at most one. No hypothesis on the system is needed (this
is the divergence bridge at `y = 𝟙`). -/
theorem spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one (h : F.leastSolution = 1) :
    spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1 := by
  have hb := F.spectralRadius_jacobian_blockOn_le_one (y := 1) (C := Set.univ)
    (fun _ => zero_le_one) (fun S => by simp [h]) (fun _ _ => one_pos)
    (fun R _ => by simp [h])
  rwa [Matrix.blockOn_univ, F.jacobian_one] at hb

/-- **Radius at most one suffices, without a final component**: for a probabilistic system with
no final component whose mean matrix has spectral radius at most one, the least solution is `𝟙`.

This is the criterion for offspring laws
(`MultitypeGaltonWatson.exists_isFinalSet_sccClass_of_extinctionVector_ne_one`) at the finitely
supported offspring laws of the system. -/
theorem leastSolution_eq_one_of_spectralRadius_le_one (hF : F.IsProbabilistic)
    (hfinal : ∀ C, ¬ F.IsFinalComponent C)
    (hρ : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) : F.leastSolution = 1 := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  have hM := F.hasMeanMatrix_offspringMeasure
  have hq : F.extinctionProb = 1 := by
    rw [← F.extinctionVector_offspringMeasure]
    by_contra hne
    obtain ⟨C, R, hC, hfin⟩ :=
      MultitypeGaltonWatson.exists_isFinalSet_sccClass_of_extinctionVector_ne_one
        hM.hasMeanMatrixWhereFinite (fun a b h => absurd h (hM.lmeanMatrix_ne_top a b)) hρ hne
    exact hfinal C ((F.isFinalComponent_iff_isFinalSet C).2 ⟨⟨R, hC⟩, hfin⟩)
  funext R
  rw [Pi.one_apply, ← ENNReal.toReal_eq_one_iff]
  exact congrFun hq R

/-- **The extinction criterion.** A probabilistic polynomial system with no final component has
least solution `𝟙` exactly when its mean matrix has spectral radius at most one. -/
theorem leastSolution_eq_one_iff (hF : F.IsProbabilistic) (hfinal : ∀ C, ¬ F.IsFinalComponent C) :
    F.leastSolution = 1 ↔ spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1 :=
  ⟨F.spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one,
    F.leastSolution_eq_one_of_spectralRadius_le_one hF hfinal⟩

/-- **The extinction criterion, at a positive least solution.** A probabilistic polynomial system
whose least solution is positive at every variable has least solution `𝟙` exactly when its mean
matrix has spectral radius at most one (a positive least solution leaves no final component). -/
theorem leastSolution_eq_one_iff_of_pos (hF : F.IsProbabilistic)
    (hpos : ∀ R, 0 < F.leastSolution R) :
    F.leastSolution = 1 ↔ spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1 :=
  F.leastSolution_eq_one_iff hF (F.not_isFinalComponent_of_pos hpos)

end MonotonePolySystem
