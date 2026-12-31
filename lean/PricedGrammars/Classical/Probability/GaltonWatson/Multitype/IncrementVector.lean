/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.TypeDirection

/-!
# The increments of the generation vectors

The increment of generation `k + 1` of a multitype Galton–Watson process against a matrix `M` is
the generation minus the previous one times `M`. This module writes a generation as the start times
`M ^ n` plus the propagated increments, shows that a process started on a closed set stays in it,
and bounds the second moment of an increment. The mechanism for the bound is that the increment is
a sum of independent centred offspring fluctuations over the previous generation.

## Main definitions

* `MultitypeGaltonWatson.incrementVector` — the increment of generation `k + 1` against `M`.

## Main results

* `generationVector_eq_sum_incrementVector` — the decomposition of generation `n`.
* `ae_generationVector_eq_zero_of_closed` — almost surely a process started on a closed set stays on
  it.
* `ae_generationVector_eq_zero_of_le_of_closed` — almost surely, once a generation holds no type
  of a set of types that dies out inside a closed set, no later generation does.
* `incrementVector_eq_zero_of_closed` — the increments of such a path vanish off the set.
* `integral_sq_incrementVector_le` — a second moment bound of the order of the mean generation size.

## Modeling decisions

* The matrix in the increment is an argument; where `M` is the mean matrix, the subtracted term is
  the conditional mean of the generation.

## Scope

* The second moment bound asks finite second moments of the offspring laws and a geometric bound on
  the powers of the mean matrix.

## Tags

multitype branching process, martingale increment, second moment
-/

@[expose] public section

open Matrix MeasureTheory

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure (V → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- The increment of generation `k + 1` against `M`: the generation vector `k + 1` minus the
generation vector `k` times `M`. With `M` the mean matrix this is the generation minus its
conditional mean. -/
noncomputable def incrementVector (M : Matrix V V ℝ) (z₀ : V → ℕ) (k : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    V → ℝ :=
  (fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
    (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M

/-- Generation `n` is the start times `M ^ n` plus the increments of the generations `k < n`,
each times `M ^ (n - 1 - k)`. -/
theorem generationVector_eq_sum_incrementVector (M : Matrix V V ℝ) (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) :
    (fun S => (generationVector z₀ n ω S : ℝ)) = (fun R => (z₀ R : ℝ)) ᵥ* M ^ n +
      ∑ k ∈ Finset.range n, incrementVector M z₀ k ω ᵥ* M ^ (n - 1 - k) :=
  generationVector_eq_vecMul_pow_add_sum z₀ n ω

omit [DecidableEq V] in
/-- Each coordinate of a generation vector, as a real number, is measurable. -/
theorem measurable_generationVector_real (z₀ : V → ℕ) (n : ℕ) (S : V) :
    Measurable fun ω : ℕ → V × ℕ → V → ℕ => (generationVector z₀ n ω S : ℝ) :=
  measurable_from_nat.comp ((measurable_pi_apply S).comp (measurable_generationVector z₀ n))

omit [DecidableEq V] in
/-- Each coordinate of an increment vector is measurable. -/
theorem measurable_incrementVector (M : Matrix V V ℝ) (z₀ : V → ℕ) (k : ℕ) (S : V) :
    Measurable fun ω : ℕ → V × ℕ → V → ℕ => incrementVector M z₀ k ω S := by
  have : (fun ω : ℕ → V × ℕ → V → ℕ => incrementVector M z₀ k ω S) = fun ω =>
      (generationVector z₀ (k + 1) ω S : ℝ) - ∑ R, (generationVector z₀ k ω R : ℝ) * M R S := rfl
  rw [this]
  exact (measurable_generationVector_real z₀ (k + 1) S).sub
    (Finset.measurable_sum _ fun R _ => (measurable_generationVector_real z₀ k R).mul_const _)

omit [DecidableEq V] in
/-- Under a real mean matrix `M`, almost surely the process started in a set of types closed for `M`
stays in it. -/
theorem ae_generationVector_eq_zero_of_closed (hM : HasMeanMatrix μ M) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ n S, S ∉ U → generationVector z₀ n ω S = 0 := by
  classical
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro S
  by_cases hS : S ∈ U
  · exact ae_of_all _ fun ω h => absurd hS h
  · have hi := integral_generationVector hM z₀ n S
    rw [vecMul_pow_eq_zero_of_closed hcl (z := fun R => (z₀ R : ℝ))
      (fun R hR => by simp [hz R hR]) n S hS,
      integral_eq_zero_iff_of_nonneg (fun ω => Nat.cast_nonneg _)
        (integrable_generationVector hM z₀ n S)] at hi
    filter_upwards [hi] with ω hω _
    have : (generationVector z₀ n ω S : ℝ) = 0 := hω
    exact_mod_cast this

omit [DecidableEq V] in
/-- On a path whose generations vanish off a set closed for the matrix `M`, the increments against
`M` vanish off the set. -/
theorem incrementVector_eq_zero_of_closed {U : Set V} (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0)
    {z₀ : V → ℕ}
    {ω : ℕ → V × ℕ → V → ℕ} (h : ∀ n S, S ∉ U → generationVector z₀ n ω S = 0) (k : ℕ) (S : V)
    (hS : S ∉ U) : incrementVector M z₀ k ω S = 0 := by
  change (generationVector z₀ (k + 1) ω S : ℝ) - ∑ R, (generationVector z₀ k ω R : ℝ) * M R S = 0
  rw [h (k + 1) S hS, Nat.cast_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases hR : R ∈ U
  · rw [hcl R hR S hS, mul_zero]
  · rw [h k R hR, Nat.cast_zero, zero_mul]

omit [DecidableEq V] in
/-- **A set of types that dies out stays empty.** `U` is closed under the mean matrix `M`, the
types of `U` outside `L` have no mean offspring in `L`, and the start lies in `U`. Then almost
surely, once a generation holds no type of `L`, no later generation does. -/
theorem ae_generationVector_eq_zero_of_le_of_closed {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) {U L : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (h0 : ∀ R ∈ U, R ∉ L → ∀ S ∈ L, M R S = 0)
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ n, (∀ S ∈ L, generationVector z₀ n ω S = 0) →
      ∀ k, n ≤ k → ∀ S ∈ L, generationVector z₀ k ω S = 0 := by
  have hgen := ae_generationVector_eq_zero_of_closed hM hcl z₀ hz
  have hclω : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ (n : ℕ) (R S : V) (i : ℕ), R ∈ U → R ∉ L → S ∈ L →
      ω n (R, i) S = 0 := by
    simp only [ae_all_iff]
    intro n R S i hR hRL hS
    refine ae_of_ae_map (f := fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i))
      (p := fun x : V → ℕ => x S = 0) (Measurable.aemeasurable (by fun_prop)) ?_
    rw [map_offspring]
    have h := hM.lintegral_eq R S
    rw [h0 R hR hRL S hS, ENNReal.ofReal_zero,
      lintegral_eq_zero_iff Measurable.of_discrete] at h
    filter_upwards [h] with x hx
    have hx' : ((x S : ℕ) : ENNReal) = 0 := hx
    exact_mod_cast hx'
  filter_upwards [hclω, hgen] with ω hc hg n hn k hk
  induction k, hk using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    intro S hS
    rw [generationVector_succ]
    refine Finset.sum_eq_zero fun R _ => ?_
    by_cases hR : R ∈ L
    · rw [ih R hR]; simp
    · by_cases hRU : R ∈ U
      · exact Finset.sum_eq_zero fun i _ => hc k R S i hRU hR hS
      · rw [hg k R hRU]; simp

/-- The second moment of the increment of generation `k + 1` at `S` is at most `K` times the size of
the start times the summed offspring variances of `S` times `s k · ρ ^ k`, under
`|(M ^ i) R S| ≤ K s n ρ ^ i` for `i ≤ n` on the rows of a set that holds the start. Here `M` is the
real mean matrix of the offspring laws, which have finite second moments. -/
theorem integral_sq_incrementVector_le (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) {ρ : ℝ} {U : Set V}
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {s : ℕ → ℝ} {K : ℝ}
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i)
    (k : ℕ) (S : V) :
    ∫ ω, incrementVector M z₀ k ω S ^ 2 ∂offspringArrayLaw μ ≤
      K * (∑ R, (z₀ R : ℝ)) *
        (∑ R, ProbabilityTheory.variance (fun x : V → ℕ => (x S : ℝ)) (μ R)) * (s k * ρ ^ k) := by
  have e := integral_sq_generationVector_succ_sub_vecMul_apply hM h2 z₀ k S
  have e' : ∫ ω, incrementVector M z₀ k ω S ^ 2 ∂offspringArrayLaw μ =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ k) ⬝ᵥ
        fun R => ProbabilityTheory.variance (fun x : V → ℕ => (x S : ℝ)) (μ R) := e
  rw [e', dotProduct]
  have hmean : ∀ R', ((fun R => (z₀ R : ℝ)) ᵥ* M ^ k) R' ≤
      K * (∑ R, (z₀ R : ℝ)) * (s k * ρ ^ k) := fun R' => by
    change ∑ R, (z₀ R : ℝ) * (M ^ k) R R' ≤ _
    rw [mul_comm K, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases hR : R ∈ U
    · have := (le_abs_self _).trans (hbound R hR R' k k le_rfl)
      have h0 : (0 : ℝ) ≤ z₀ R := Nat.cast_nonneg _
      calc (z₀ R : ℝ) * (M ^ k) R R' ≤ (z₀ R : ℝ) * (K * s k * ρ ^ k) :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    · simp [hz R hR]
  calc ∑ R', ((fun R => (z₀ R : ℝ)) ᵥ* M ^ k) R' *
        ProbabilityTheory.variance (fun x : V → ℕ => (x S : ℝ)) (μ R')
      ≤ ∑ R', K * (∑ R, (z₀ R : ℝ)) * (s k * ρ ^ k) *
        ProbabilityTheory.variance (fun x : V → ℕ => (x S : ℝ)) (μ R') :=
        Finset.sum_le_sum fun R' _ =>
          mul_le_mul_of_nonneg_right (hmean R') (ProbabilityTheory.variance_nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum]; ring

end MultitypeGaltonWatson
