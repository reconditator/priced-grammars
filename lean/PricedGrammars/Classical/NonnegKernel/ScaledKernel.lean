/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
import Mathlib.Algebra.Order.Ring.Star

/-!
# Scaled kernels and the rates at a bounded Perron vector

For a nonnegative kernel `K` on an arbitrary index type and a scalar `c ∈ [0, ∞]`: the Green kernel
of `c K` on the diagonal is the transition series of `K` evaluated at `c`; the `ℓ∞` norm of `c K` is
`c` times that of `K`; `c K` is irreducible with `K` when `c ≠ 0`; a bounded Perron vector of `K` is
one of `c K` at `c ρ`; for `c ≠ 0` the Doeblin condition of `K` passes to `c K` with the constant
scaled by `c^n`. At a bounded Perron vector `v` with eigenvalue `ρ`, the row sums of the powers
satisfy `ρ^n v / sup v ≤ K^n 𝟙 ≤ ρ^n v / inf v`, so the row growth rate at every index and the
bounded spectral radius are `ρ`.

## Main results

* `ENNReal.inv_tsum_div_const_mul` — `(Σ_i a_i/(c g_i))⁻¹ = c (Σ_i a_i/g_i)⁻¹` for `c ∈ (0, ∞)`.
* `NonnegKernel.green_smul_apply_self_eq_evalENNReal` — `(c K)`'s Green kernel at `(o, o)`.
* `NonnegKernel.linftyNorm_smul_kernel`, `NonnegKernel.linftyNorm_pow_eq_iSup` — the `ℓ∞` norm of
  a scaled kernel; the norm of a power as the largest row sum.
* `NonnegKernel.IsIrreducible.smul` — `c K` irreducible for `c ≠ 0`.
* `NonnegKernel.BoundedPerronVector.smul`, `NonnegKernel.IsDoeblin.smul` — the Perron vector and the
  Doeblin condition of `c K` (the latter for `c ≠ 0`).
* `NonnegKernel.BoundedPerronVector.pow_smul_one_le`,
  `NonnegKernel.BoundedPerronVector.le_pow_smul_one` — the two-sided bound on the row sums.
* `NonnegKernel.tendsto_rpow_of_le_of_le` — a squeeze for `n`-th roots between `c r^n` bounds.
* `NonnegKernel.BoundedPerronVector.rowGrowthRate_eq`,
  `NonnegKernel.BoundedPerronVector.boundedSpectralRadius_eq` — both rates are the eigenvalue
  (the second on a nonempty index).

## Modeling decisions

* Values in `[0, ∞]`; the eigenvalue of a bounded Perron vector may be `0` or `∞`, and the rate
  identities hold there too.

## Scope

Nothing about the uniqueness of the Perron vector or the convergence of `K^n / ρ^n`.

## Tags

nonnegative kernel, scaling, Green kernel, Perron vector, growth rate, spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter PowerSeries

namespace ENNReal

/-- Dividing every term by a positive finite `c` multiplies the inverse sum by `c`. -/
theorem inv_tsum_div_const_mul {ι : Type*} (a g : ι → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) : (∑' i, a i / (c * g i))⁻¹ = c * (∑' i, a i / g i)⁻¹ := by
  have h : ∀ i, a i / (c * g i) = c⁻¹ * (a i / g i) := fun i => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hct))
    (Or.inl (ENNReal.inv_ne_top.mpr hc0)), inv_inv]

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- The Green kernel of `c K` at `(o, o)` is the transition series of `K` at `o` evaluated at
`c`. -/
theorem green_smul_apply_self_eq_evalENNReal (K : NonnegKernel ι) (c : ℝ≥0∞) (o : ι) :
    (c • K).green o o = evalENNReal (transitionSeries K o o) c := by
  rw [green_apply, evalENNReal_apply]
  refine tsum_congr fun n => ?_
  rw [smul_pow, smul_kernel_apply, coeff_transitionSeries, mul_comm]

/-- The `ℓ∞` norm of a scaled kernel. -/
theorem linftyNorm_smul_kernel (c : ℝ≥0∞) (K : NonnegKernel ι) :
    linftyNorm (c • K) = c * linftyNorm K := by
  simp only [linftyNorm, smul_kernel_apply, ENNReal.tsum_mul_left, ENNReal.mul_iSup]

/-- The `ℓ∞` norm of a power is the largest row sum of the power. -/
theorem linftyNorm_pow_eq_iSup (K : NonnegKernel ι) (n : ℕ) :
    linftyNorm (K ^ n) = ⨆ i, (K ^ n • fun _ : ι => (1 : ℝ≥0∞)) i := by
  simp only [linftyNorm, smul_apply, mul_one]

/-- **A nonzero multiple of an irreducible kernel is irreducible.** -/
theorem IsIrreducible.smul {K : NonnegKernel ι} (hK : K.IsIrreducible) {c : ℝ≥0∞} (hc : c ≠ 0) :
    (c • K).IsIrreducible := by
  have hrel : (fun a b => (c • K) a b ≠ 0) = fun a b => K a b ≠ 0 := by
    funext a b
    simp [smul_kernel_apply, hc]
  intro i j
  rw [hrel]
  exact hK i j

/-- **A bounded Perron vector of `K` is one of `c K`**, at the eigenvalue `c ρ`. -/
def BoundedPerronVector.smul {K : NonnegKernel ι} (P : K.BoundedPerronVector) (c : ℝ≥0∞) :
    (c • K).BoundedPerronVector where
  radius := c * P.radius
  vec := P.vec
  eq := by rw [smul_assoc, P.eq, smul_smul]
  lower := P.lower
  upper := P.upper

/-- **The Doeblin condition passes to `c K`**, for `c ≠ 0`, with the constant scaled by `c^n`. -/
theorem IsDoeblin.smul {K : NonnegKernel ι} {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι}
    (h : K.IsDoeblin n c 𝔡) {a : ℝ≥0∞} (ha : a ≠ 0) :
    (a • K).IsDoeblin n (a ^ n * c) 𝔡 := by
  refine ⟨h.1, ENNReal.mul_pos (pow_ne_zero _ ha) h.2.1.ne', fun i j => ?_⟩
  rw [smul_pow, smul_kernel_apply, mul_assoc]
  exact mul_le_mul' le_rfl (h.2.2 i j)

/-- **A squeeze for `n`-th roots**: a sequence between `c₁ r^n` and `c₂ r^n` (`c₁`, `c₂` positive
and finite) has `n`-th roots tending to `r`. -/
theorem tendsto_rpow_of_le_of_le {x : ℕ → ℝ≥0∞} {c₁ c₂ r : ℝ≥0∞} (h₁0 : c₁ ≠ 0) (h₁ : c₁ ≠ ⊤)
    (h₂0 : c₂ ≠ 0) (h₂ : c₂ ≠ ⊤) (hlo : ∀ n, c₁ * r ^ n ≤ x n) (hup : ∀ n, x n ≤ c₂ * r ^ n) :
    Tendsto (fun n : ℕ => x n ^ (1 / (n : ℝ))) atTop (𝓝 r) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (ENNReal.tendsto_mul_pow_rpow_one_div h₁0 h₁ r)
    (ENNReal.tendsto_mul_pow_rpow_one_div h₂0 h₂ r)
    (fun n => ENNReal.rpow_le_rpow (hlo n) (by positivity))
    (fun n => ENNReal.rpow_le_rpow (hup n) (by positivity))

namespace BoundedPerronVector

variable {K : NonnegKernel ι} (P : K.BoundedPerronVector)

/-- The powers of `K` act on a bounded Perron vector by the powers of the eigenvalue. -/
theorem pow_smul_vec (n : ℕ) : K ^ n • P.vec = P.radius ^ n • P.vec := by
  induction n with
  | zero => simp
  | succ n ih => rw [(pow_succ_smul K n _).2, ih, smul_comm, P.eq, smul_smul, pow_succ]

theorem iInf_vec_ne_zero : ⨅ i, P.vec i ≠ 0 := by
  obtain ⟨a, ha, hle⟩ := P.lower
  exact (lt_of_lt_of_le (ENNReal.coe_pos.mpr ha) (le_iInf hle)).ne'

theorem iSup_vec_ne_top : ⨆ i, P.vec i ≠ ⊤ := by
  obtain ⟨b, hle⟩ := P.upper
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hle)

theorem iInf_vec_ne_top [Nonempty ι] : ⨅ i, P.vec i ≠ ⊤ :=
  ne_top_of_le_ne_top (P.vec_ne_top (Classical.arbitrary ι)) (iInf_le _ _)

theorem iSup_vec_ne_zero [Nonempty ι] : ⨆ i, P.vec i ≠ 0 :=
  ((P.vec_pos (Classical.arbitrary ι)).trans_le (le_iSup _ _)).ne'

/-- **Upper bound on the row sums**: `(K^n 𝟙)(i) ≤ ρ^n v(i) / inf v`. Here `v` is a bounded Perron
vector of `K` of value `ρ`. -/
theorem pow_smul_one_le (n : ℕ) (i : ι) :
    (K ^ n • fun _ : ι => (1 : ℝ≥0∞)) i ≤ (⨅ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i) := by
  have : Nonempty ι := ⟨i⟩
  have h1 : (fun _ : ι => (1 : ℝ≥0∞)) ≤ (⨅ j, P.vec j)⁻¹ • P.vec := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.inv_mul_cancel P.iInf_vec_ne_zero P.iInf_vec_ne_top]
    exact mul_le_mul' le_rfl (iInf_le _ j)
  have h2 := smul_mono_right (K ^ n) h1 i
  rwa [smul_comm, P.pow_smul_vec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h2

/-- **Lower bound on the row sums**: `ρ^n v(i) / sup v ≤ (K^n 𝟙)(i)`. Here `v` is a bounded Perron
vector of `K` of value `ρ`. -/
theorem le_pow_smul_one (n : ℕ) (i : ι) :
    (⨆ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i) ≤ (K ^ n • fun _ : ι => (1 : ℝ≥0∞)) i := by
  have : Nonempty ι := ⟨i⟩
  have h1 : (⨆ j, P.vec j)⁻¹ • P.vec ≤ (fun _ : ι => (1 : ℝ≥0∞)) := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.inv_mul_cancel P.iSup_vec_ne_zero P.iSup_vec_ne_top]
    exact mul_le_mul' le_rfl (le_iSup _ j)
  have h2 := smul_mono_right (K ^ n) h1 i
  rwa [smul_comm, P.pow_smul_vec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h2

/-- **At a bounded Perron vector the row growth rate is the eigenvalue**, at every index. -/
theorem rowGrowthRate_eq (i : ι) : rowGrowthRate K i = P.radius := by
  have : Nonempty ι := ⟨i⟩
  refine (NonnegKernel.tendsto_rpow_of_le_of_le (c₁ := (⨆ j, P.vec j)⁻¹ * P.vec i)
    (c₂ := (⨅ j, P.vec j)⁻¹ * P.vec i) ?_ ?_ ?_ ?_ (fun n => ?_) (fun n => ?_)).limsup_eq
  · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr P.iSup_vec_ne_top) (P.vec_pos i).ne'
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr P.iSup_vec_ne_zero) (P.vec_ne_top i)
  · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr P.iInf_vec_ne_top) (P.vec_pos i).ne'
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr P.iInf_vec_ne_zero) (P.vec_ne_top i)
  · calc _ = (⨆ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i) := by ring
      _ ≤ _ := P.le_pow_smul_one n i
  · calc _ ≤ (⨅ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i) := P.pow_smul_one_le n i
      _ = _ := by ring

/-- **At a bounded Perron vector the bounded spectral radius is the eigenvalue** (a nonempty
index). -/
theorem boundedSpectralRadius_eq [Nonempty ι] : boundedSpectralRadius K = P.radius := by
  set i₀ := Classical.arbitrary ι
  set c₁ := (⨆ j, P.vec j)⁻¹ * P.vec i₀
  set c₂ := (⨅ j, P.vec j)⁻¹ * ⨆ j, P.vec j
  have hc₁0 : c₁ ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr P.iSup_vec_ne_top) (P.vec_pos i₀).ne'
  have hlo : ∀ n, c₁ * P.radius ^ n ≤ linftyNorm (K ^ n) := fun n => by
    rw [linftyNorm_pow_eq_iSup]
    calc c₁ * P.radius ^ n = (⨆ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i₀) := by ring
      _ ≤ _ := (P.le_pow_smul_one n i₀).trans (le_iSup (fun i => (K ^ n • fun _ : ι =>
          (1 : ℝ≥0∞)) i) i₀)
  rcases eq_or_ne P.radius ⊤ with hρ | hρ
  · have hK : linftyNorm K = ⊤ := by
      have := hlo 1
      rw [pow_one, pow_one, hρ, ENNReal.mul_top hc₁0] at this
      exact top_le_iff.mp this
    rw [boundedSpectralRadius_eq_top hK, hρ]
  have hup : ∀ n, linftyNorm (K ^ n) ≤ c₂ * P.radius ^ n := fun n => by
    rw [linftyNorm_pow_eq_iSup]
    refine iSup_le fun i => (P.pow_smul_one_le n i).trans ?_
    calc (⨅ j, P.vec j)⁻¹ * (P.radius ^ n * P.vec i)
        ≤ (⨅ j, P.vec j)⁻¹ * (P.radius ^ n * ⨆ j, P.vec j) := by gcongr; exact le_iSup _ i
      _ = c₂ * P.radius ^ n := by ring
  have hc₂ : c₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr P.iInf_vec_ne_zero)
    P.iSup_vec_ne_top
  have hK : linftyNorm K ≠ ⊤ := by
    have := hup 1
    rw [pow_one, pow_one] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc₂ hρ) this
  rw [boundedSpectralRadius_eq_linftySpectralRadius hK]
  exact linftySpectralRadius_eq_of_tendsto (NonnegKernel.tendsto_rpow_of_le_of_le hc₁0
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr P.iSup_vec_ne_zero) (P.vec_ne_top i₀))
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr P.iInf_vec_ne_top) P.iSup_vec_ne_zero) hc₂ hlo hup)

end BoundedPerronVector

end NonnegKernel

end
