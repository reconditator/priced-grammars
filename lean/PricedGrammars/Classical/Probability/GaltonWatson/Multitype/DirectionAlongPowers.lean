/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.NonnegMatrix.PowerAsymptotics
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CyclicClassYaglom
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.TypeDirection

/-!
# The direction of supercritical growth

The limit of `Z_n / ρ ^ n`, almost surely and in mean square, for a multitype branching process
whose mean matrix has a positive right eigenvector `v` at `ρ > 1`, with finite second moments.
The mechanism: a generation `n + k` read against a vector is generation `n` against `M ^ k` of the
vector plus `k` increments of small mean square, so a vector whose powers are small compared with
`ρ ^ k v` contributes nothing in the limit. This gives the direction when the powers converge, and
the periodic direction when the mean matrix is irreducible.

## Main results

* `ae_tendsto_dotProduct_div_zero`, `tendsto_integral_sq_dotProduct_div_zero`: a vector with small
  powers, almost surely and in mean square.
* `ae_tendsto_direction_of_pow`, `tendsto_integral_sq_direction_of_pow`: when
  `M ^ k / ρ ^ k → v uᵀ`, `Z_n / ρ ^ n` tends to `W u`.
* `ae_tendsto_direction_residue`, `tendsto_integral_sq_direction_residue`: at an irreducible mean
  matrix of period `h`, the direction is `h u` restricted to the cyclic class of the generation.

## Modeling decisions

* `W` is the limit process of the martingale `⟨Z_n, v⟩ / ρ ^ n`.
* The offspring laws `μ R` are probability measures with mean matrix `M` (`HasMeanMatrix`); the
  periodic statements are for a probabilistic polynomial system from one individual.

## Scope

* The statements need a positive right eigenvector at `ρ`; no other rate is treated here.

## Tags

multitype branching process, Kesten–Stigum direction, period, mean square convergence
-/

@[expose] public section

open Matrix Filter ProbabilityTheory MeasureTheory
open scoped Topology

namespace MultitypeGaltonWatson

section

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Type*} [Fintype W] [DecidableEq W]
variable {μ : W → Measure (W → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix W W ℝ}
  {v : W → ℝ} {ρ : ℝ}

/-- **A vector with small powers, almost surely.** Let `M` be the mean matrix of the offspring laws,
`ρ > 1`, `M v = ρ v` with `v > 0`, finite second moments, and suppose that for every `ε > 0` some
`|M ^ k x|` is at most `ε ρ ^ k v`. Then almost surely `⟨Z_n, x⟩ / ρ ^ n → 0`. Irreducibility is not
assumed. -/
theorem ae_tendsto_dotProduct_div_zero (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : W → ℕ) {x : W → ℝ}
    (hx : ∀ ε > 0, ∃ k, ∀ R, |(M ^ k *ᵥ x) R| ≤ ε * ρ ^ k * v R) :
    ∀ᵐ ω ∂offspringArrayLaw μ, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ x / ρ ^ n) atTop (𝓝 0) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set K : ℝ := (fun R => (z₀ R : ℝ)) ⬝ᵥ v *
    ∑ S, ∑ R, ProbabilityTheory.variance (fun x : W → ℕ => (x S : ℝ)) (μ R) / v R
  set e : ℕ → (ℕ → W × ℕ → W → ℕ) → ℝ := fun n ω =>
    ‖(fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M‖ ^ 2 with he
  have hinc := ae_tendsto_zero_of_summable_integral (P := offspringArrayLaw μ)
    (g := fun n ω => e n ω * ((ρ ^ (n + 1)) ^ 2)⁻¹) (b := fun n => K * (ρ ^ 2)⁻¹ * ρ⁻¹ ^ n)
    (fun n => (integrable_norm_sq_generationVector_succ_sub_vecMul hM h2 z₀ n).mul_const _)
    (fun n ω => by positivity) (fun n => by
      rw [integral_mul_const]
      have := integral_norm_sq_generationVector_succ_sub_vecMul_le hM h2 hvm hv z₀ n
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
      simp only [K]
      rw [inv_pow]
      field_simp
      ring)
    ((summable_geometric_of_lt_one (inv_nonneg.2 hρ0.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left _)
  filter_upwards [hinc, ae_tendsto_dotProduct_div hM z₀ hvm (fun R => (hv R).le) hρ0] with ω h1 h3
  refine tendsto_pow_mulVec_dotProduct_div_zero hρ0 (fun n S => Nat.cast_nonneg _) (fun S => ?_) h3
    hx
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h4
  refine squeeze_zero_norm (fun n => ?_) h4
  have hp := pow_pos hρ0 (n + 1)
  have : Real.sqrt (e n ω * ((ρ ^ (n + 1)) ^ 2)⁻¹) =
      ‖(fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M‖ / ρ ^ (n + 1) := by
    rw [← div_eq_mul_inv, ← div_pow, Real.sqrt_sq (by positivity)]
  rw [Function.comp_apply, this, norm_div, Real.norm_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (norm_le_pi_norm
      ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
    (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S) hp.le

/-- **The direction when the powers converge**: if `M ^ k / ρ ^ k → v uᵀ`, then almost surely
`Z_n / ρ ^ n → W u`, under the hypotheses `ρ > 1`, `M v = ρ v`, `v > 0` and finite second moments.
Here `M` is the mean matrix of the offspring laws and `W` is the limit of `⟨Z_n, v⟩ / ρ ^ n`. -/
theorem ae_tendsto_direction_of_pow (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : W → ℕ) {u : W → ℝ}
    (hpow : ∀ R S, Tendsto (fun k => (M ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S))) :
    ∀ᵐ ω ∂offspringArrayLaw μ, Tendsto
      (fun n => (ρ ^ n)⁻¹ • fun S => (generationVector z₀ n ω S : ℝ)) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω • u)) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hvk : ∀ k : ℕ, M ^ k *ᵥ v = ρ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hvm, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have key : ∀ S, ∀ᵐ ω ∂offspringArrayLaw μ, Tendsto (fun n =>
      (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n)
      atTop (𝓝 0) := fun S => by
    refine ae_tendsto_dotProduct_div_zero hM h2 hvm hv hρ z₀ fun ε hε => ?_
    have h : ∀ R, ∀ᶠ k in atTop, |(M ^ k *ᵥ (Pi.single S 1 - u S • v)) R| ≤ ε * ρ ^ k * v R := by
      intro R
      have := (hpow R S).sub_const (v R * u S)
      rw [sub_self] at this
      filter_upwards [this.eventually (Metric.ball_mem_nhds 0 (mul_pos hε (hv R)))] with k hk
      rw [Real.dist_0_eq_abs] at hk
      have hp := pow_pos hρ0 k
      have e : (M ^ k *ᵥ (Pi.single S 1 - u S • v)) R =
          ((M ^ k) R S / ρ ^ k - v R * u S) * ρ ^ k := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hvk]
        simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp
      rw [e, abs_mul, abs_of_pos hp]
      nlinarith
    obtain ⟨k, hk⟩ := (eventually_all.2 h).exists
    exact ⟨k, hk⟩
  filter_upwards [ae_all_iff.2 key, ae_tendsto_dotProduct_div hM z₀ hvm (fun R => (hv R).le) hρ0]
    with ω h1 h3
  refine tendsto_pi_nhds.2 fun S => ?_
  have := (h1 S).add (h3.const_mul (u S))
  rw [zero_add, mul_comm] at this
  refine this.congr fun n => ?_
  rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

/-- **The periodic direction of supercritical growth.** At an irreducible mean matrix of period `h`
with cyclic classes `c` and positive left and right eigenvectors `u`, `v` at `ρ > 1` with
`⟨u, v⟩ = 1`: from one `R₀`, almost surely at every `S`, `Z_n S / ρ ^ n` minus `W` times `h u S` (on
the class `c R₀ + n`, zero elsewhere) tends to zero along the whole sequence. Here the system `F` is
probabilistic and `W` is the limit of `⟨Z_n, v⟩ / ρ ^ n`. -/
theorem ae_tendsto_direction_residue (hM : F.meanMatrix.IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u)
    (hvm : F.meanMatrix *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (R₀ : V) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ S, Tendsto (fun n : ℕ =>
      (generationVector (Pi.single R₀ 1) n ω S : ℝ) / ρ ^ n -
        (if c S = c R₀ + n then h * u S else 0) * (filtration (V := V)).limitProcess
          (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw F.offspringMeasure) ω) atTop (𝓝 0) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMM := F.hasMeanMatrix_offspringMeasure
  -- the test vector of `S`: `e_S - h u_S v` on the class of `S`
  set x : V → V → ℝ := fun S T => (if T = S then 1 else 0) -
    (if c T = c S then h * u S * v T else 0) with hx
  have key : ∀ S, ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto (fun n =>
      (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ x S / ρ ^ n)
      atTop (𝓝 0) := fun S => by
    refine ae_tendsto_dotProduct_div_zero hMM F.lintegral_sq_offspringMeasure_ne_top hvm hv hρ _
      fun ε hε => ?_
    have hθ : ∀ i, (h : ℝ) * ∑ T, (if c T = i then u T * x S T else 0) = 0 := fun i => by
      by_cases hi : c S = i
      · have e : ∑ T, (if c T = i then u T * x S T else 0) =
            u S - h * u S * ∑ T, (if c T = i then u T * v T else 0) := by
          have hS1 : u S = ∑ T, (if T = S then u T else 0) := by simp
          conv_rhs => rw [Finset.mul_sum]; arg 1; rw [hS1]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hT : T = S
          · subst hT; simp [hx, hi]; ring
          · by_cases hTi : c T = i
            · simp [hx, hi, hT, hTi]; ring
            · simp [hT, hTi]
        have hw := IsIrreducible.period_mul_sum_cyclicClass_eq_one hM hc hρ0 hum hvm huv i
        rw [e, show (h : ℝ) * u S * ∑ T, (if c T = i then u T * v T else 0) =
          u S * (h * ∑ T, (if c T = i then u T * v T else 0)) by ring, hw]
        ring
      · rw [Finset.sum_eq_zero fun T _ => ?_, mul_zero]
        by_cases hTi : c T = i
        · have hTS : T ≠ S := fun e => hi (e ▸ hTi)
          have : c T ≠ c S := fun e => hi (e ▸ hTi)
          simp [hx, hTS, this]
        · simp [hTi]
    have hR : ∀ R, ∀ᶠ m : ℕ in atTop,
        |(F.meanMatrix ^ (h * m) *ᵥ x S) R| ≤ ε * ρ ^ (h * m) * v R := fun R => by
      have ht := IsIrreducible.tendsto_pow_period_mul_apply hM hper hc hu hv hρ0 hum hvm huv hθ R
      rw [zero_mul] at ht
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (mul_pos hε (hv R)))] with m hm
      rw [Real.dist_0_eq_abs, abs_mul, abs_inv, abs_of_pos (pow_pos hρ0 _),
        inv_mul_lt_iff₀ (pow_pos hρ0 _)] at hm
      linarith
    obtain ⟨m, hm⟩ := (eventually_all.2 hR).exists
    exact ⟨h * m, hm⟩
  have hsupp : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ (n : ℕ) (T : V), c T ≠ c R₀ + n →
      generationVector (Pi.single R₀ 1) n ω T = 0 := by
    simp only [ae_all_iff]
    exact fun n T hT => ae_generationVector_eq_zero_of_cyclicClass hM hc R₀ n hT
  filter_upwards [ae_all_iff.2 key, hsupp,
    ae_tendsto_dotProduct_div hMM (Pi.single R₀ 1) hvm (fun R => (hv R).le) hρ0] with ω h1 h2 h3 S
  set W := (filtration (V := V)).limitProcess
    (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
    (offspringArrayLaw F.offspringMeasure) ω
  have h4 : Tendsto (fun n : ℕ => (if c S = c R₀ + n then h * u S else 0) *
      ((fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n - W)) atTop (𝓝 0) := by
    have h5 := h3.sub_const W
    rw [sub_self] at h5
    refine squeeze_zero_norm (fun n => ?_) (a := fun n : ℕ => ((h : ℝ) * u S) *
      ‖(fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n - W‖)
      (by simpa using h5.norm.const_mul ((h : ℝ) * u S))
    have hhu : 0 ≤ (h : ℝ) * u S := mul_nonneg (Nat.cast_nonneg _) (hu S).le
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    split
    · rw [Real.norm_of_nonneg hhu]
    · rw [norm_zero]; exact hhu
  have h6 := (h1 S).add h4
  rw [add_zero] at h6
  refine h6.congr fun n => ?_
  have e : (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ x S =
      generationVector (Pi.single R₀ 1) n ω S - (if c S = c R₀ + n then h * u S else 0) *
        (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v := by
    simp only [dotProduct, hx, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : c T = c R₀ + n
      · by_cases hS : c S = c R₀ + n
        · simp only [hT, hS, if_true]; ring
        · simp [hT, hS, Ne.symm hS]
      · simp [h2 n T hT]
  rw [e]
  ring

end

section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The increment of generation `m` against `w`: generation `m + 1` minus generation `m` times
`M`, paired with `w`. -/
noncomputable def increment (M : Matrix W W ℝ) (z₀ : W → ℕ) (m : ℕ) (w : W → ℝ)
    (ω : ℕ → W × ℕ → W → ℕ) : ℝ :=
  ((fun S => (generationVector z₀ (m + 1) ω S : ℝ)) -
    (fun R => (generationVector z₀ m ω R : ℝ)) ᵥ* M) ⬝ᵥ w

/-- **Moving `k` generations back**: generation `n + k` against `x` is generation `n` against `M
^ k x` plus the sum of the `k` increments in between, each against the remaining power of `M`. -/
theorem dotProduct_generationVector_add (M : Matrix W W ℝ) (z₀ : W → ℕ)
    (ω : ℕ → W × ℕ → W → ℕ) (n k : ℕ) : ∀ x : W → ℝ,
    (fun S => (generationVector z₀ (n + k) ω S : ℝ)) ⬝ᵥ x =
      (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ (M ^ k *ᵥ x) +
      ∑ j ∈ Finset.range k, increment M z₀ (n + j) (M ^ (k - 1 - j) *ᵥ x) ω := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have h1 : (fun S => (generationVector z₀ (n + k + 1) ω S : ℝ)) ⬝ᵥ x =
        increment M z₀ (n + k) x ω +
        (fun S => (generationVector z₀ (n + k) ω S : ℝ)) ⬝ᵥ (M *ᵥ x) := by
      rw [increment, sub_dotProduct, Matrix.dotProduct_mulVec]
      ring
    have e0 : M ^ k *ᵥ M *ᵥ x = M ^ (k + 1) *ᵥ x := by rw [Matrix.mulVec_mulVec, ← pow_succ]
    have e1 : ∑ j ∈ Finset.range k, increment M z₀ (n + j) (M ^ (k - 1 - j) *ᵥ M *ᵥ x) ω =
        ∑ j ∈ Finset.range k, increment M z₀ (n + j) (M ^ (k + 1 - 1 - j) *ᵥ x) ω := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have he : k - 1 - j + 1 = k + 1 - 1 - j := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ, he]
    have e2 : M ^ (k + 1 - 1 - k) *ᵥ x = x := by
      have h3 : k + 1 - 1 - k = 0 := by omega
      rw [h3, pow_zero, Matrix.one_mulVec]
    have hnk : n + (k + 1) = n + k + 1 := rfl
    rw [hnk, h1, ih (M *ᵥ x), e0, e1, Finset.sum_range_succ, e2]
    ring

end

section

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {μ : W → Measure (W → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix W W ℝ}
  {v : W → ℝ} {ρ : ℝ}

omit [DecidableEq W] in
/-- A generation read against a fixed vector is a measurable function of the offspring array. -/
theorem measurable_dotProduct_generationVector (z₀ : W → ℕ) (n : ℕ) (x : W → ℝ) :
    Measurable fun ω : ℕ → W × ℕ → W → ℕ =>
      (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ x := by
  have hc : ∀ R, Measurable fun ω : ℕ → W × ℕ → W → ℕ => (generationVector z₀ n ω R : ℝ) :=
    fun R => measurable_from_nat.comp ((measurable_pi_apply R).comp
      (measurable_generationVector z₀ n))
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun S _ => (hc S).mul_const _

omit [DecidableEq W] in
/-- `⟨Z_n, x⟩` is square integrable for every vector `x`, given `M v = ρ v` for the mean matrix `M`
of the offspring laws, with `v > 0`, and finite second moments of the offspring. -/
theorem memLp_dotProduct_generationVector_of_pos (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (z₀ : W → ℕ) (n : ℕ) (x : W → ℝ) :
    MemLp (fun ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ x) 2 (offspringArrayLaw μ) := by
  have hC0 : 0 ≤ ∑ R, |x R| / v R :=
    Finset.sum_nonneg fun R _ => div_nonneg (abs_nonneg _) (hv R).le
  refine MemLp.of_le_mul (c := ∑ R, |x R| / v R)
    (memLp_dotProduct_generationVector hM h2 hvm z₀ n)
    (measurable_dotProduct_generationVector z₀ n x).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hC : ∀ S, |x S| ≤ (∑ R, |x R| / v R) * v S := fun S => by
    have := Finset.single_le_sum (f := fun R => |x R| / v R)
      (fun R _ => div_nonneg (abs_nonneg _) (hv R).le) (Finset.mem_univ S)
    calc |x S| = |x S| / v S * v S := (div_mul_cancel₀ _ (hv S).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right this (hv S).le
  calc |(fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ x|
      ≤ ∑ S, |(generationVector z₀ n ω S : ℝ) * x S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S, (generationVector z₀ n ω S : ℝ) * ((∑ R, |x R| / v R) * v S) :=
        Finset.sum_le_sum fun S _ => by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hC S) (Nat.cast_nonneg _)
    _ = (∑ R, |x R| / v R) * ((fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ (∑ R, |x R| / v R) * |(fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hC0

omit [DecidableEq W] in
/-- The increments are square integrable when the offspring have finite second moments. Here `M` is
the mean matrix of the offspring laws. -/
theorem memLp_increment (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤)
    (z₀ : W → ℕ) (m : ℕ) (w : W → ℝ) : MemLp (increment M z₀ m w) 2 (offspringArrayLaw μ) :=
  memLp_generationVector_succ_sub_vecMul_dotProduct hM h2 z₀ m w

omit [DecidableEq W] in
/-- The second moment of the increment of generation `m` is at most `ρ ^ m ⟨z₀, v⟩` times a sum over
types of the offspring variances of `w` divided by `v`. Here `M` is the mean matrix of the offspring
laws, `M v = ρ v` with `v > 0`, and the offspring have finite second moments. -/
theorem integral_sq_increment_le (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (z₀ : W → ℕ) (m : ℕ) (w : W → ℝ) :
    ∫ ω, increment M z₀ m w ω ^ 2 ∂(offspringArrayLaw μ) ≤
      ρ ^ m * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) *
        ∑ R, Var[fun x : W → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R] / v R := by
  classical
  have e' : ∫ ω, increment M z₀ m w ω ^ 2 ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ m) ⬝ᵥ
        fun R => Var[fun x : W → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R] :=
    integral_sq_generationVector_succ_sub_vecMul_dotProduct hM h2 z₀ m w
  rw [e', dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  have haR : ((fun R => (z₀ R : ℝ)) ᵥ* M ^ m) R ≤
      ρ ^ m * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / v R := by
    rw [← integral_generationVector hM z₀ m R]
    exact integral_generationVector_le hM hvm hv z₀ m R
  calc ((fun R => (z₀ R : ℝ)) ᵥ* M ^ m) R *
        Var[fun x : W → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R]
      ≤ ρ ^ m * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / v R *
        Var[fun x : W → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R] :=
        mul_le_mul_of_nonneg_right haR (variance_nonneg _ _)
    _ = _ := by ring

/-- **A vector with small powers, in mean square.** Let `M` be the mean matrix of the offspring
laws, `ρ > 1`, `M v = ρ v` with `v > 0`, the second moments finite, and for every `ε > 0` let some
`|M ^ k x|` be at most `ε ρ ^ k v` (the hypotheses of `ae_tendsto_dotProduct_div_zero`). Then the
mean of `(⟨Z_n, x⟩ / ρ ^ n) ^ 2` tends to zero. Neither irreducibility nor a rate for the matrix
powers is assumed. -/
theorem tendsto_integral_sq_dotProduct_div_zero (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : W → ℕ) {x : W → ℝ}
    (hx : ∀ ε > 0, ∃ k, ∀ R, |(M ^ k *ᵥ x) R| ≤ ε * ρ ^ k * v R) :
    Tendsto (fun n => ∫ ω, ((fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ x / ρ ^ n) ^ 2
      ∂offspringArrayLaw μ) atTop (𝓝 0) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) ^ 2 +
      ((fun R => (z₀ R : ℝ)) ⬝ᵥ v *
        ∑ R, Var[fun x : W → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R] / v R) / (ρ * (ρ - 1)) :=
    ⟨_, rfl⟩
  have hWB : ∀ n, ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2
      ∂offspringArrayLaw μ ≤ B := fun n => by
    rw [hBdef]
    exact integral_sq_dotProduct_div_le hM h2 hvm hv hρ z₀ n
  have hB0 : 0 ≤ B := (integral_nonneg fun ω => sq_nonneg _).trans (hWB 0)
  have hWI : ∀ n, Integrable
      (fun ω => ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2)
      (offspringArrayLaw μ) := fun n => (memLp_dotProduct_div hM h2 hvm z₀ n).integrable_sq
  have hz0 : 0 ≤ (fun R => (z₀ R : ℝ)) ⬝ᵥ v :=
    dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _) fun R => (hv R).le
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε, hεB⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ^ 2 * B < δ / 2 := by
    have hB1 : 0 < 4 * (B + 1) := by linarith
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * (4 * (B + 1)) = δ :=
      ⟨δ / (4 * (B + 1)), div_pos hδ hB1, div_mul_cancel₀ δ hB1.ne'⟩
    refine ⟨Real.sqrt t, Real.sqrt_pos.2 ht0, ?_⟩
    rw [Real.sq_sqrt ht0.le]
    nlinarith
  obtain ⟨k, hk⟩ := hx ε hε
  obtain ⟨w, hw⟩ : ∃ w : ℕ → W → ℝ, ∀ j, w j = M ^ (k - 1 - j) *ᵥ x := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, ∀ j, K j = (fun R => (z₀ R : ℝ)) ⬝ᵥ v *
      ∑ R, Var[fun y : W → ℕ => (fun S => (y S : ℝ)) ⬝ᵥ w j; μ R] / v R := ⟨_, fun _ => rfl⟩
  have hK0 : ∀ j, 0 ≤ K j := fun j => by
    rw [hK]
    exact mul_nonneg hz0 (Finset.sum_nonneg fun R _ =>
      div_nonneg (variance_nonneg _ _) (hv R).le)
  have hinc : ∀ m j, ∫ ω, increment M z₀ m (w j) ω ^ 2 ∂offspringArrayLaw μ ≤ ρ ^ m * K j :=
    fun m j => by
    rw [hK, ← mul_assoc]
    exact integral_sq_increment_le hM h2 hvm hv z₀ m (w j)
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = 2 * k * ∑ j ∈ Finset.range k, K j := ⟨_, rfl⟩
  have htail : Tendsto (fun n : ℕ => Ks * ρ⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hρ0.le)
      (inv_lt_one_of_one_lt₀ hρ)).const_mul Ks
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨N + k, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
  have hn : N ≤ n := by omega
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  -- the pathwise bound
  have hpt : ∀ ω, ((fun S => (generationVector z₀ (n + k) ω S : ℝ)) ⬝ᵥ x / ρ ^ (n + k)) ^ 2 ≤
      2 * ε ^ 2 * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 +
      2 * k * ∑ j ∈ Finset.range k, increment M z₀ (n + j) (w j) ω ^ 2 * ((ρ ^ (n + k)) ^ 2)⁻¹ :=
    fun ω => by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ (M ^ k *ᵥ x) /
        ρ ^ (n + k) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ j, b j = increment M z₀ (n + j) (w j) ω / ρ ^ (n + k) :=
      ⟨_, fun _ => rfl⟩
    have hid : (fun S => (generationVector z₀ (n + k) ω S : ℝ)) ⬝ᵥ x / ρ ^ (n + k) =
        a + ∑ j ∈ Finset.range k, b j := by
      rw [dotProduct_generationVector_add M z₀ ω n k x, add_div, Finset.sum_div, ha]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hb, hw]
    have h1 : (a + ∑ j ∈ Finset.range k, b j) ^ 2 ≤
        2 * a ^ 2 + 2 * (∑ j ∈ Finset.range k, b j) ^ 2 := by
      nlinarith [sq_nonneg (a - ∑ j ∈ Finset.range k, b j)]
    have h2' : (∑ j ∈ Finset.range k, b j) ^ 2 ≤ k * ∑ j ∈ Finset.range k, b j ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := b)
    have habs : |a| ≤ ε * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) := by
      rw [ha, abs_div, abs_of_pos (pow_pos hρ0 _), div_le_iff₀ (pow_pos hρ0 _)]
      calc |(fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ (M ^ k *ᵥ x)|
          ≤ ∑ S, |(generationVector z₀ n ω S : ℝ) * (M ^ k *ᵥ x) S| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S, (generationVector z₀ n ω S : ℝ) * (ε * ρ ^ k * v S) :=
            Finset.sum_le_sum fun S _ => by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hk S) (Nat.cast_nonneg _)
        _ = ε * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) * ρ ^ (n + k) := by
            have e1 : ∑ S, (generationVector z₀ n ω S : ℝ) * (ε * ρ ^ k * v S) =
                ε * ρ ^ k * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) := by
              simp only [dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun S _ => by ring
            have hρn : ρ ^ n ≠ 0 := (pow_pos hρ0 n).ne'
            rw [e1, pow_add]
            field_simp
    have h3 : a ^ 2 ≤ ε ^ 2 * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg a) habs 2
      rwa [sq_abs, mul_pow] at this
    have h5 : ∑ j ∈ Finset.range k, b j ^ 2 = ∑ j ∈ Finset.range k,
        increment M z₀ (n + j) (w j) ω ^ 2 * ((ρ ^ (n + k)) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun j _ => by rw [hb, div_pow, div_eq_mul_inv]
    rw [hid, ← h5]
    linarith [mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)]
  have hincI : ∀ j, Integrable
      (fun ω => increment M z₀ (n + j) (w j) ω ^ 2 * ((ρ ^ (n + k)) ^ 2)⁻¹) (offspringArrayLaw μ) :=
    fun j => (memLp_increment hM h2 z₀ (n + j) (w j)).integrable_sq.mul_const _
  have hsumI : Integrable (fun ω => ∑ j ∈ Finset.range k,
      increment M z₀ (n + j) (w j) ω ^ 2 * ((ρ ^ (n + k)) ^ 2)⁻¹) (offspringArrayLaw μ) :=
    integrable_finsetSum _ fun j _ => hincI j
  have hc : ∀ j ∈ Finset.range k, ρ ^ (n + j) * ((ρ ^ (n + k)) ^ 2)⁻¹ ≤ ρ⁻¹ ^ n := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have e : (ρ ^ (n + k)) ^ 2 = ρ ^ n * ρ ^ (n + 2 * k) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hpos : 0 < (ρ ^ (n + k)) ^ 2 := by positivity
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos, e, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hρ0 n).ne', one_mul]
    exact pow_le_pow_right₀ hρ.le (by omega)
  calc ∫ ω, ((fun S => (generationVector z₀ (n + k) ω S : ℝ)) ⬝ᵥ x / ρ ^ (n + k)) ^ 2
        ∂offspringArrayLaw μ
      ≤ ∫ ω, (2 * ε ^ 2 * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 +
          2 * k * ∑ j ∈ Finset.range k, increment M z₀ (n + j) (w j) ω ^ 2 * ((ρ ^ (n + k)) ^ 2)⁻¹)
          ∂offspringArrayLaw μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
          (((hWI n).const_mul (2 * ε ^ 2)).add (hsumI.const_mul (2 * (k : ℝ))))
          (ae_of_all _ hpt)
    _ = 2 * ε ^ 2 * ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2
          ∂offspringArrayLaw μ + 2 * k * ∑ j ∈ Finset.range k,
          (∫ ω, increment M z₀ (n + j) (w j) ω ^ 2 ∂offspringArrayLaw μ) *
            ((ρ ^ (n + k)) ^ 2)⁻¹ := by
        rw [integral_add ((hWI n).const_mul (2 * ε ^ 2)) (hsumI.const_mul (2 * (k : ℝ))),
          integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hincI j]
        congr 2
        exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
    _ ≤ 2 * ε ^ 2 * B + 2 * k * ∑ j ∈ Finset.range k, K j * ρ⁻¹ ^ n := by
        have hA := mul_le_mul_of_nonneg_left (hWB n) (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2)
        have hS : ∑ j ∈ Finset.range k, (∫ ω, increment M z₀ (n + j) (w j) ω ^ 2
            ∂offspringArrayLaw μ) * ((ρ ^ (n + k)) ^ 2)⁻¹ ≤
            ∑ j ∈ Finset.range k, K j * ρ⁻¹ ^ n := Finset.sum_le_sum fun j hj => by
          calc (∫ ω, increment M z₀ (n + j) (w j) ω ^ 2 ∂offspringArrayLaw μ) *
                ((ρ ^ (n + k)) ^ 2)⁻¹
              ≤ ρ ^ (n + j) * K j * ((ρ ^ (n + k)) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (hinc (n + j) j) (by positivity)
            _ = K j * (ρ ^ (n + j) * ((ρ ^ (n + k)) ^ 2)⁻¹) := by ring
            _ ≤ K j * ρ⁻¹ ^ n := mul_le_mul_of_nonneg_left (hc j hj) (hK0 j)
        have hk0 : (0 : ℝ) ≤ 2 * k := by positivity
        linarith [mul_le_mul_of_nonneg_left hS hk0]
    _ = 2 * ε ^ 2 * B + Ks * ρ⁻¹ ^ n := by rw [hKs, ← Finset.sum_mul]; ring
    _ < δ := by linarith [hN n hn]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

omit [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] in
/-- The vector that tests the count of `S` against the cyclic class of `S`, namely `e_S` minus
`h u S v` on that class, has small powers compared with `ρ ^ k v`. Here the mean
matrix is irreducible of period `h` with cyclic classes `c`, and `u`, `v` are positive left and
right eigenvectors of it at `ρ > 0` with `⟨u, v⟩ = 1`. -/
theorem exists_abs_pow_mulVec_residue_le (hM : F.meanMatrix.IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u)
    (hvm : F.meanMatrix *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (S : V) :
    ∀ ε > 0, ∃ k, ∀ R, |(F.meanMatrix ^ k *ᵥ fun T => (if T = S then 1 else 0) -
      (if c T = c S then (h : ℝ) * u S * v T else 0)) R| ≤ ε * ρ ^ k * v R := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  intro ε hε
  set x : V → V → ℝ := fun S T => (if T = S then 1 else 0) -
    (if c T = c S then h * u S * v T else 0) with hx
  change ∃ k, ∀ R, |(F.meanMatrix ^ k *ᵥ x S) R| ≤ ε * ρ ^ k * v R
  have hθ : ∀ i, (h : ℝ) * ∑ T, (if c T = i then u T * x S T else 0) = 0 := fun i => by
    by_cases hi : c S = i
    · have e : ∑ T, (if c T = i then u T * x S T else 0) =
          u S - h * u S * ∑ T, (if c T = i then u T * v T else 0) := by
        have hS1 : u S = ∑ T, (if T = S then u T else 0) := by simp
        conv_rhs => rw [Finset.mul_sum]; arg 1; rw [hS1]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : T = S
        · subst hT; simp [hx, hi]; ring
        · by_cases hTi : c T = i
          · simp [hx, hi, hT, hTi]; ring
          · simp [hT, hTi]
      have hw := IsIrreducible.period_mul_sum_cyclicClass_eq_one hM hc hρ0 hum hvm huv i
      rw [e, show (h : ℝ) * u S * ∑ T, (if c T = i then u T * v T else 0) =
        u S * (h * ∑ T, (if c T = i then u T * v T else 0)) by ring, hw]
      ring
    · rw [Finset.sum_eq_zero fun T _ => ?_, mul_zero]
      by_cases hTi : c T = i
      · have hTS : T ≠ S := fun e => hi (e ▸ hTi)
        have : c T ≠ c S := fun e => hi (e ▸ hTi)
        simp [hx, hTS, this]
      · simp [hTi]
  have hR : ∀ R, ∀ᶠ m : ℕ in atTop,
      |(F.meanMatrix ^ (h * m) *ᵥ x S) R| ≤ ε * ρ ^ (h * m) * v R := fun R => by
    have ht := IsIrreducible.tendsto_pow_period_mul_apply hM hper hc hu hv hρ0 hum hvm huv hθ R
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (mul_pos hε (hv R)))] with m hm
    rw [Real.dist_0_eq_abs, abs_mul, abs_inv, abs_of_pos (pow_pos hρ0 _),
      inv_mul_lt_iff₀ (pow_pos hρ0 _)] at hm
    linarith
  obtain ⟨m, hm⟩ := (eventually_all.2 hR).exists
  exact ⟨h * m, hm⟩

/-- **The periodic direction, in mean square.** For a probabilistic system whose mean matrix is
irreducible of period `h` with cyclic classes `c` and positive left and right eigenvectors `u`, `v`
at `ρ > 1` with `⟨u, v⟩ = 1`, from one individual of type `R₀` (the setting of
`ae_tendsto_direction_residue`), the squared distance of `Z_n / ρ ^ n` to `W` times `h u` on the
class `c R₀ + n` is integrable at every `n` and its mean tends to zero. Here `W` is the limit of
`⟨Z_n, v⟩ / ρ ^ n`. -/
theorem tendsto_integral_sq_direction_residue (hM : F.meanMatrix.IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u)
    (hvm : F.meanMatrix *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (R₀ : V) :
    (∀ n : ℕ, Integrable (fun ω =>
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        (filtration (V := V)).limitProcess
          (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw F.offspringMeasure) ω •
          (fun S => if c S = c R₀ + n then (h : ℝ) * u S else 0)‖ ^ 2)
      (offspringArrayLaw F.offspringMeasure)) ∧
    Tendsto (fun n : ℕ => ∫ ω,
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        (filtration (V := V)).limitProcess
          (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw F.offspringMeasure) ω •
          (fun S => if c S = c R₀ + n then (h : ℝ) * u S else 0)‖ ^ 2
      ∂offspringArrayLaw F.offspringMeasure) atTop (𝓝 0) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMM := F.hasMeanMatrix_offspringMeasure
  have h2F := F.lintegral_sq_offspringMeasure_ne_top
  set P := offspringArrayLaw F.offspringMeasure
  set f : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n with hf
  set Wl := (filtration (V := V)).limitProcess f P with hWl
  set d : ℕ → V → ℝ := fun n S => if c S = c R₀ + n then (h : ℝ) * u S else 0 with hd
  set x : V → V → ℝ := fun S T => (if T = S then 1 else 0) -
    (if c T = c S then (h : ℝ) * u S * v T else 0) with hx
  have hcore : ∀ S, Tendsto (fun n => ∫ ω,
      ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2 ∂P)
      atTop (𝓝 0) := fun S =>
    tendsto_integral_sq_dotProduct_div_zero hMM h2F hvm hv hρ (Pi.single R₀ 1)
      (exists_abs_pow_mulVec_residue_le hM hper hc hρ0 hu hv hum hvm huv S)
  have hL2 := memLp_dotProduct_div hMM h2F hvm (Pi.single R₀ 1)
  have hWL2 := memLp_limitProcess_dotProduct_div hMM h2F hvm hv hρ (Pi.single R₀ 1)
  have hW2 : ∀ n, Integrable (fun ω => (f n ω - Wl ω) ^ 2) P := fun n =>
    ((hL2 n).sub hWL2).integrable_sq
  have hxI : ∀ S n, Integrable (fun ω =>
      ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2) P :=
    fun S n => by
    have h0 := ((memLp_dotProduct_generationVector_of_pos hMM h2F hvm hv (Pi.single R₀ 1) n
      (x S)).integrable_sq).mul_const ((ρ ^ n) ^ 2)⁻¹
    refine h0.congr (ae_of_all _ fun ω => ?_)
    change _ ^ 2 * ((ρ ^ n) ^ 2)⁻¹ = (_ / ρ ^ n) ^ 2
    rw [div_pow, div_eq_mul_inv]
  have hXm : ∀ n, Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      (ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) := fun n => by
    refine measurable_pi_lambda _ fun S => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector (Pi.single R₀ 1) n))).const_mul _
  have hWm : Measurable Wl := Filtration.stronglyMeasurable_limit_process'.measurable
  have hsupp : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ T : V, c T ≠ c R₀ + n →
      generationVector (Pi.single R₀ 1) n ω T = 0 := fun n => by
    simp only [ae_all_iff]
    exact fun T hT => ae_generationVector_eq_zero_of_cyclicClass hM hc R₀ n hT
  set G : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω => ∑ S,
    (2 * ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2 +
      2 * ((h : ℝ) * u S) ^ 2 * (f n ω - Wl ω) ^ 2) with hG
  have hGI : ∀ n, Integrable (G n) P := fun n =>
    integrable_finsetSum _ fun S _ =>
      ((hxI S n).const_mul 2).add ((hW2 n).const_mul (2 * ((h : ℝ) * u S) ^ 2))
  have hdom : ∀ n, ∀ᵐ ω ∂P,
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        Wl ω • d n‖ ^ 2 ≤ G n ω := fun n => by
    filter_upwards [hsupp n] with ω hω
    refine (Pi.norm_sq_le_sum_sq _).trans (Finset.sum_le_sum fun S _ => ?_)
    have e : (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ x S =
        generationVector (Pi.single R₀ 1) n ω S - d n S *
          (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v := by
      simp only [dotProduct, hx, hd, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : c T = c R₀ + n
        · by_cases hS : c S = c R₀ + n
          · simp only [hT, hS, if_true]; ring
          · simp [hT, hS, Ne.symm hS]
        · simp [hω T hT]
    have hρn : ρ ^ n ≠ 0 := (pow_pos hρ0 n).ne'
    have hcoord : ((ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        Wl ω • d n) S =
        (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ x S / ρ ^ n +
          d n S * (f n ω - Wl ω) := by
      rw [e]
      change (ρ ^ n)⁻¹ * (generationVector (Pi.single R₀ 1) n ω S : ℝ) - Wl ω * d n S = _
      simp only [hf]
      field_simp
      ring
    rw [hcoord]
    have hd2 : d n S ^ 2 ≤ ((h : ℝ) * u S) ^ 2 := by
      simp only [hd]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A =
        (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ x S / ρ ^ n := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = f n ω - Wl ω := ⟨_, rfl⟩
    rw [← hA, ← ht]
    nlinarith [sq_nonneg (A - d n S * t), mul_le_mul_of_nonneg_right hd2 (sq_nonneg t)]
  have hFI : ∀ n, Integrable (fun ω =>
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        Wl ω • d n‖ ^ 2) P := fun n =>
    (hGI n).mono' (((hXm n).sub (hWm.smul_const (d n))).norm.pow_const 2).aestronglyMeasurable
      ((hdom n).mono fun ω hω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  have hint : ∀ n, ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) -
        Wl ω • d n‖ ^ 2 ∂P ≤ ∑ S,
      (2 * ∫ ω, ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2 ∂P +
        2 * ((h : ℝ) * u S) ^ 2 * ∫ ω, (f n ω - Wl ω) ^ 2 ∂P) := fun n => by
    refine (integral_mono_ae (hFI n) (hGI n) (hdom n)).trans (le_of_eq ?_)
    simp only [hG]
    have hSI : ∀ S ∈ (Finset.univ : Finset V), Integrable (fun ω =>
        2 * ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2 +
          2 * ((h : ℝ) * u S) ^ 2 * (f n ω - Wl ω) ^ 2) P := fun S _ =>
      ((hxI S n).const_mul 2).add ((hW2 n).const_mul (2 * ((h : ℝ) * u S) ^ 2))
    rw [integral_finsetSum _ hSI]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_add ((hxI S n).const_mul 2) ((hW2 n).const_mul (2 * ((h : ℝ) * u S) ^ 2)),
      integral_const_mul, integral_const_mul]
  have hWlim : Tendsto (fun n => ∫ ω, (f n ω - Wl ω) ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, ∀ n, ∫ ω, (f n ω - Wl ω) ^ 2 ∂P ≤ Kw / ρ ^ n :=
      ⟨_, fun n => integral_sq_dotProduct_div_sub_limitProcess_le hMM h2F hvm hv hρ
        (Pi.single R₀ 1) n⟩
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hKw
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hρ))
  have hlim : Tendsto (fun n => ∑ S,
      (2 * ∫ ω, ((fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ x S / ρ ^ n) ^ 2 ∂P +
        2 * ((h : ℝ) * u S) ^ 2 * ∫ ω, (f n ω - Wl ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset V) fun S _ =>
      ((hcore S).const_mul 2).add (hWlim.const_mul (2 * ((h : ℝ) * u S) ^ 2))
    simpa using this
  exact ⟨hFI, squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hint hlim⟩

end

section

variable {W : Type*} [Fintype W] [DecidableEq W] {μ : W → Measure (W → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix W W ℝ} {v : W → ℝ} {ρ : ℝ}

/-- **The direction when the powers converge, in mean square**: if `M ^ k / ρ ^ k → v uᵀ`, the
squared distance of `Z_n / ρ ^ n` to `W u` is integrable at every `n` and its mean tends to zero.
Here `M` is the mean matrix of the offspring laws, `ρ > 1`, `M v = ρ v` with `v > 0`, the offspring
have finite second moments, and `W` is the limit of `⟨Z_n, v⟩ / ρ ^ n`. -/
theorem tendsto_integral_sq_direction_of_pow (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hvm : M *ᵥ v = ρ • v)
    (hv : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : W → ℕ) {u : W → ℝ}
    (hpow : ∀ R S, Tendsto (fun k => (M ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S))) :
    (∀ n : ℕ, Integrable (fun ω =>
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω • u‖ ^ 2) (offspringArrayLaw μ)) ∧
    Tendsto (fun n : ℕ => ∫ ω,
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω • u‖ ^ 2 ∂offspringArrayLaw μ) atTop (𝓝 0) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set P := offspringArrayLaw μ
  set f : ℕ → (ℕ → W × ℕ → W → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n with hf
  set Wl := filtration.limitProcess f P with hWl
  have hcore : ∀ S, Tendsto (fun n => ∫ ω,
      ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n) ^ 2 ∂P)
      atTop (𝓝 0) := fun S =>
    tendsto_integral_sq_dotProduct_div_zero hM h2 hvm hv hρ z₀
      (exists_abs_pow_mulVec_le_of_tendsto_pow hvm hv hρ0 hpow S)
  have hL2 := memLp_dotProduct_div hM h2 hvm z₀
  have hWL2 := memLp_limitProcess_dotProduct_div hM h2 hvm hv hρ z₀
  have hW2 : ∀ n, Integrable (fun ω => (f n ω - Wl ω) ^ 2) P := fun n =>
    ((hL2 n).sub hWL2).integrable_sq
  have hxI : ∀ S n, Integrable (fun ω =>
      ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n) ^ 2) P :=
    fun S n => by
    have h0 := ((memLp_dotProduct_generationVector_of_pos hM h2 hvm hv z₀ n
      (Pi.single S 1 - u S • v)).integrable_sq).mul_const ((ρ ^ n) ^ 2)⁻¹
    refine h0.congr (ae_of_all _ fun ω => ?_)
    change _ ^ 2 * ((ρ ^ n) ^ 2)⁻¹ = (_ / ρ ^ n) ^ 2
    rw [div_pow, div_eq_mul_inv]
  have hXm : ∀ n, Measurable fun ω : ℕ → W × ℕ → W → ℕ =>
      (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) := fun n => by
    refine measurable_pi_lambda _ fun S => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector z₀ n))).const_mul _
  have hWm : Measurable Wl := Filtration.stronglyMeasurable_limit_process'.measurable
  set G : ℕ → (ℕ → W × ℕ → W → ℕ) → ℝ := fun n ω => ∑ S,
    (2 * ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n) ^ 2 +
      2 * u S ^ 2 * (f n ω - Wl ω) ^ 2) with hG
  have hSI : ∀ n, ∀ S ∈ (Finset.univ : Finset W), Integrable (fun ω =>
      2 * ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n) ^ 2 +
        2 * u S ^ 2 * (f n ω - Wl ω) ^ 2) P := fun n S _ =>
    ((hxI S n).const_mul 2).add ((hW2 n).const_mul (2 * u S ^ 2))
  have hGI : ∀ n, Integrable (G n) P := fun n => integrable_finsetSum _ (hSI n)
  have hdom : ∀ n ω,
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - Wl ω • u‖ ^ 2 ≤ G n ω :=
    fun n ω => by
    refine (Pi.norm_sq_le_sum_sq _).trans (Finset.sum_le_sum fun S _ => ?_)
    have e : (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) =
        generationVector z₀ n ω S - u S * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v := by
      rw [dotProduct_sub, dotProduct_single_one, dotProduct_smul, smul_eq_mul]
    have hρn : ρ ^ n ≠ 0 := (pow_pos hρ0 n).ne'
    have hcoord : ((ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - Wl ω • u) S =
        (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n +
          u S * (f n ω - Wl ω) := by
      rw [e]
      change (ρ ^ n)⁻¹ * (generationVector z₀ n ω S : ℝ) - Wl ω * u S = _
      simp only [hf]
      field_simp
      ring
    rw [hcoord]
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A =
        (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) / ρ ^ n :=
      ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = f n ω - Wl ω := ⟨_, rfl⟩
    rw [← hA, ← ht]
    nlinarith [sq_nonneg (A - u S * t)]
  have hFI : ∀ n, Integrable (fun ω =>
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - Wl ω • u‖ ^ 2) P := fun n =>
    (hGI n).mono' (((hXm n).sub (hWm.smul_const u)).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom n ω)
  have hint : ∀ n, ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        Wl ω • u‖ ^ 2 ∂P ≤ ∑ S,
      (2 * ∫ ω, ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) /
          ρ ^ n) ^ 2 ∂P + 2 * u S ^ 2 * ∫ ω, (f n ω - Wl ω) ^ 2 ∂P) := fun n => by
    refine (integral_mono (hFI n) (hGI n) (hdom n)).trans (le_of_eq ?_)
    simp only [hG]
    rw [integral_finsetSum _ (hSI n)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_add ((hxI S n).const_mul 2) ((hW2 n).const_mul (2 * u S ^ 2)),
      integral_const_mul, integral_const_mul]
  have hWlim : Tendsto (fun n => ∫ ω, (f n ω - Wl ω) ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, ∀ n, ∫ ω, (f n ω - Wl ω) ^ 2 ∂P ≤ Kw / ρ ^ n :=
      ⟨_, fun n => integral_sq_dotProduct_div_sub_limitProcess_le hM h2 hvm hv hρ z₀ n⟩
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hKw
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hρ))
  have hlim : Tendsto (fun n => ∑ S,
      (2 * ∫ ω, ((fun T => (generationVector z₀ n ω T : ℝ)) ⬝ᵥ (Pi.single S 1 - u S • v) /
          ρ ^ n) ^ 2 ∂P + 2 * u S ^ 2 * ∫ ω, (f n ω - Wl ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset W) fun S _ =>
      ((hcore S).const_mul 2).add (hWlim.const_mul (2 * u S ^ 2))
    simpa using this
  exact ⟨hFI, squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hint hlim⟩

end

end MultitypeGaltonWatson
