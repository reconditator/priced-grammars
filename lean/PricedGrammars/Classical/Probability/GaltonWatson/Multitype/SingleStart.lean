/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.IncrementVector

/-!
# The mean of a weighted limit from a given start

The generation sizes of a multitype Galton–Watson process are read against weights that turn with
the generation on a closed set of types, one that no nonzero entry of the mean matrix leaves. This
module bounds the mean of an almost sure limit of the weighted generation sizes by the weight of the
start. The mechanism is that the mean of the weighted generation size over `ρ ^ n` is the same at
every generation, followed by a Fatou-type bound. Two evaluations at a start of one individual are
recorded as well.

## Main results

* `MultitypeGaltonWatson.integral_limit_le` — the limit is integrable and its mean is at most the
  weight of the start.
* `Finset.sum_natCast_single_mul` — the weighted sum over the start with one `R` is the value at
  `R`.
* `MultitypeGaltonWatson.generationVector_single_one` — from one `R`, generation one is the
  offspring vector of the root.

## Modeling decisions

* The vectors `g n` are asked to be nonnegative and to satisfy `M (g (n + 1)) = ρ g n` on the set
  `U` only; the start lies in `U` and `U` is closed.

## Scope

* The bound is one-sided: the equality of the mean with the weight of the start is not proved here.
* The existence of the limit is a hypothesis.

## Tags

multitype Galton–Watson process, weighted generation size, Fatou
-/

@[expose] public section

open Matrix Filter MeasureTheory
open scoped Topology

namespace Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The sum of `f` against the start with one `R` is `f R`. -/
theorem sum_natCast_single_mul [DecidableEq V] (R : V) (f : V → ℝ) :
    ∑ R', ((Pi.single R 1 : V → ℕ) R' : ℝ) * f R' = f R := by
  rw [Finset.sum_eq_single R
    (fun R' _ hne => by rw [Pi.single_eq_of_ne hne, Nat.cast_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ R) h), Pi.single_eq_same, Nat.cast_one, one_mul]

end Finset

namespace MultitypeGaltonWatson

section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **The mean of a weighted limit is at most the weight of the start.** `U` is a closed set of
types, the start lies in `U`, the vectors `g n ≥ 0` on `U` turn with the generation,
`M (g (n + 1)) = ρ g n` on the rows of `U`, and `W` is an almost sure limit of `⟨Z n, g n⟩ / ρ ^ n`.
Then `W` is integrable and its mean is at most `⟨z₀, g 0⟩`. Here `M` is the real mean matrix of the
offspring laws and `ρ > 0`. -/
theorem integral_limit_le {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
    {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) {ρ : ℝ} (hρ : 0 < ρ) {U : Set V}
    {g : ℕ → V → ℝ} (hg : ∀ t, ∀ T ∈ U, 0 ≤ g t T)
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0)
    (hstep : ∀ t, ∀ T ∈ U, ∑ S, M T S * g (t + 1) S = ρ * g t T)
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {W : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ᵐ ω ∂offspringArrayLaw μ, Tendsto
      (fun n => ∑ S, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n) atTop (𝓝 (W ω))) :
    Integrable W (offspringArrayLaw μ) ∧
      ∫ ω, W ω ∂offspringArrayLaw μ ≤ ∑ R, (z₀ R : ℝ) * g 0 R := by
  classical
  obtain ⟨z, hzd⟩ : ∃ z : V → ℝ, z = fun R => (z₀ R : ℝ) := ⟨_, rfl⟩
  have hzr : ∀ R, R ∉ U → z R = 0 := fun R hR => by
    rw [hzd]
    simp only [hz R hR, Nat.cast_zero]
  have hsupp := fun n => vecMul_pow_eq_zero_of_closed hcl hzr n
  -- the mean of the weighted generation
  have hmean : ∀ n, ∑ S, (z ᵥ* M ^ n) S * g n S = ρ ^ n * ∑ R, z R * g 0 R := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∀ S, (z ᵥ* M ^ (n + 1)) S = ∑ T, (z ᵥ* M ^ n) T * M T S := fun S => by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        rfl
      calc ∑ S, (z ᵥ* M ^ (n + 1)) S * g (n + 1) S
          = ∑ T, (z ᵥ* M ^ n) T * ∑ S, M T S * g (n + 1) S := by
            simp only [e, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ T, (z ᵥ* M ^ n) T * (ρ * g n T) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hT : T ∈ U
            · rw [hstep n T hT]
            · rw [hsupp n T hT, zero_mul, zero_mul]
        _ = ρ * ∑ T, (z ᵥ* M ^ n) T * g n T := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ => by ring
        _ = ρ ^ (n + 1) * ∑ R, z R * g 0 R := by
            rw [ih, pow_succ]
            ring
  have hae := ae_generationVector_eq_zero_of_closed hM hcl z₀ hz
  have hint : ∀ n S, Integrable
      (fun ω => (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n) (offspringArrayLaw μ) :=
    fun n S => ((integrable_generationVector hM z₀ n S).mul_const _).div_const _
  have hres := integrable_of_tendsto_of_integral_le
    (X := fun n ω => ∑ S, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n)
    (a := ∑ R, z R * g 0 R)
    (fun n => integrable_finsetSum _ fun S _ => hint n S)
    (fun n => by
      filter_upwards [hae] with ω h
      refine Finset.sum_nonneg fun S _ => ?_
      by_cases hS : S ∈ U
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg n S hS)) (pow_pos hρ n).le
      · rw [h n S hS, Nat.cast_zero, zero_mul, zero_div])
    (fun n => by
      rw [integral_finsetSum _ fun S _ => hint n S]
      have e : ∀ S, ∫ ω, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n ∂offspringArrayLaw μ =
          (z ᵥ* M ^ n) S * g n S / ρ ^ n := fun S => by
        rw [integral_div, integral_mul_const, integral_generationVector hM z₀ n S, hzd]
      simp only [e]
      rw [← Finset.sum_div, hmean n, mul_div_cancel_left₀ _ (pow_pos hρ n).ne'])
    hW
  rw [hzd] at hres
  exact hres

end

/-- From one `R`, the first generation is the offspring vector drawn at the root. -/
theorem generationVector_single_one {V : Type*} [Fintype V] [DecidableEq V] (R : V)
    (ω : ℕ → V × ℕ → V → ℕ) (S : V) :
    generationVector (Pi.single R 1) 1 ω S = ω 0 (R, 0) S := by
  change generationVector (Pi.single R 1) (0 + 1) ω S = _
  rw [generationVector_succ]
  simp only [generationVector_zero]
  rw [Finset.sum_eq_single R (fun R' _ hne => by rw [Pi.single_eq_of_ne hne]; simp)
    (fun h => absurd (Finset.mem_univ R) h)]
  simp

end MultitypeGaltonWatson
