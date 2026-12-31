/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# A bounded Perron vector under a Doeblin condition is unique up to scale

Let `K` be a nonnegative kernel on a nonempty index type `ι` with a bounded Perron vector
`K v = ρ v`, `0 < a ≤ v ≤ b < ∞` (`NonnegKernel.BoundedPerronVector`), `ρ < ∞`, and a Doeblin
condition `(Dn)` (`NonnegKernel.IsDoeblin`). Every other bounded Perron vector `v'` of `K` has the
same eigenvalue and is a multiple of `v`: `v' = ⟨u, v'⟩ v`, `u` the left eigenvector of `K` at `ρ`
normalised by `⟨u, v⟩ = 1`. With the uniqueness of `u` under that normalisation
(`NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`), the triple `(ρ, v, u)` is determined
by `K` up to one positive factor on `v` and its inverse on `u`.

## Main results

* `NonnegKernel.BoundedPerronVector.radius_eq_and_vec_eq_smul_of_isDoeblin` — under `(Dn)` and
  `ρ < ∞`, every bounded Perron vector `v'` has eigenvalue `ρ` and `v' = ⟨u, v'⟩ v`.

## Modeling decisions

* Vectors and the kernel take values in `[0, ∞]`; the scale `⟨u, v'⟩` is a series in `[0, ∞]`, and
  it is finite and nonzero because `v'` is bounded and positive.
* The eigenvalues are compared through the bounded spectral radius
  (`NonnegKernel.BoundedPerronVector.boundedSpectralRadius_eq`), which asks for one index.

## Scope

* The uniqueness is proved under a Doeblin condition only; no statement is made here about a kernel
  without one.
* Nothing is said about unbounded eigenvectors.

## Tags

Perron vector, Doeblin condition, uniqueness, nonnegative kernel
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

namespace BoundedPerronVector

variable {ι : Type*} [Nonempty ι] {K : NonnegKernel ι}

/-- **A bounded Perron vector under a Doeblin condition is unique up to scale**: for bounded Perron
vectors `v`, `v'` of `K`, `v` of value `ρ < ∞`, `(Dn)`, and the left eigenvector `u` of `K` at `ρ`
normalised by `⟨u, v⟩ = 1`, the eigenvalue of `v'` is `ρ` and `v' = ⟨u, v'⟩ v`. -/
theorem radius_eq_and_vec_eq_smul_of_isDoeblin (P P' : K.BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι} (hD : K.IsDoeblin n c 𝔡) {u : ι → ℝ≥0∞}
    (hu : K.transpose • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1) :
    P'.radius = P.radius ∧ P'.vec = (∑' j, u j * P'.vec j) • P.vec := by
  have hrad : P'.radius = P.radius :=
    P'.boundedSpectralRadius_eq.symm.trans P.boundedSpectralRadius_eq
  refine ⟨hrad, ?_⟩
  obtain ⟨C, g, hC, hg, h⟩ := P.exists_pow_smul_le_add hρ hD
  obtain ⟨b, hb⟩ := P'.upper
  have h0 : P.radius ≠ 0 := P.radius_ne_zero hD
  set s := ∑' j, u j * P'.vec j
  -- the error term tends to zero
  have herr : Tendsto (fun m : ℕ => C * g ^ m * (b : ℝ≥0∞)) atTop (𝓝 0) := by
    have hg0 : Tendsto (fun m : ℕ => g ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hg0 (Or.inr hC))
      (Or.inr ENNReal.coe_ne_top)
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  have hbounds : ∀ m : ℕ, P'.vec i ≤ P.vec i * s + C * g ^ m * b ∧
      P.vec i * s ≤ P'.vec i + C * g ^ m * b := by
    intro m
    obtain ⟨h1, h2⟩ := h u hu hu1 P'.vec b hb m i
    have hpow : (K ^ m • P'.vec) i = P.radius ^ m * P'.vec i := by
      rw [P'.pow_smul_vec, hrad, Pi.smul_apply, smul_eq_mul]
    rw [hpow] at h1 h2
    have hm0 : P.radius ^ m ≠ 0 := pow_ne_zero m h0
    have hmt : P.radius ^ m ≠ ⊤ := ENNReal.pow_ne_top hρ
    rw [← mul_add] at h2
    exact ⟨(ENNReal.mul_le_mul_iff_right hm0 hmt).1 h1, (ENNReal.mul_le_mul_iff_right hm0 hmt).1 h2⟩
  rw [mul_comm]
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (by simpa using (tendsto_const_nhds (x := P.vec i * s)).add herr) ?_
    exact Eventually.of_forall fun m => (hbounds m).1
  · refine ge_of_tendsto (by simpa using (tendsto_const_nhds (x := P'.vec i)).add herr) ?_
    exact Eventually.of_forall fun m => (hbounds m).2

end BoundedPerronVector

end NonnegKernel
