/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic

/-!
# The Doeblin condition passes from Kesten's kernel to the kernel

For a nonnegative kernel `K` with a bounded Perron vector `K v = ρ v`, `0 < a ≤ v ≤ b < ∞`, and
`0 < ρ < ∞`, the Doeblin condition `P^n ≥ c 𝟙 ⊗ 𝔡` for some `c > 0` on Kesten's kernel
`P = diag(v)⁻¹ K diag(v) / ρ` gives it for `K`, with the same `n` and `𝔡`: the conjugation by
`diag(v)` changes the constant by at most the factor `b / a` and the scaling by `ρ^n`. The converse
is `NonnegKernel.BoundedPerronVector.isDoeblin_kestenKernel`, and the equivalence, at every finite
eigenvalue, is `exists_isDoeblin_iff_exists_isDoeblin_kestenKernel_of_ne_top` of
`PricedGrammars.Classical.NonnegKernel.KestenErgodic`.

## Main results

* `NonnegKernel.BoundedPerronVector.isDoeblin_of_isDoeblin_kestenKernel` — `(Dn)` for Kesten's
  kernel gives `(Dn)` for `K`; needs `0 < ρ < ∞`.

## Modeling decisions

* The constant is explicit in the hypothesis and existential in the conclusion.

## Scope

Only the whole-space form with a common `𝔡` is treated.

## Tags

Doeblin condition, Kesten's kernel, Perron vector, uniform ergodicity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace NonnegKernel

namespace BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι} (P : K.BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞}
  {𝔡 : PMF ι}

/-- **The Doeblin condition `(Dn)` for Kesten's kernel gives `(Dn)` for the kernel**, with the same
`n` and `𝔡`, for a bounded Perron vector at `0 < ρ < ∞`. -/
theorem isDoeblin_of_isDoeblin_kestenKernel (h0 : P.radius ≠ 0) (hρ : P.radius ≠ ⊤)
    (hD : (kestenKernel K P.radius P.vec).IsDoeblin n c 𝔡) :
    ∃ c' : ℝ≥0∞, K.IsDoeblin n c' 𝔡 := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  have ha0' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  refine ⟨P.radius ^ n * a * c / b, hD.1, ENNReal.div_pos_iff.2 ⟨mul_ne_zero (mul_ne_zero
    (pow_ne_zero n h0) ha0') hD.2.1.ne', ENNReal.coe_ne_top⟩, fun i j => ?_⟩
  have hK : (K ^ n) i j = P.radius ^ n * P.vec i *
      (kestenKernel K P.radius P.vec ^ n) i j * (P.vec j)⁻¹ := by
    rw [P.pow_kestenKernel_apply]
    have hvi0 := (P.vec_pos i).ne'
    have hvit := P.vec_ne_top i
    have hvj0 := (P.vec_pos j).ne'
    have hvjt := P.vec_ne_top j
    calc (K ^ n) i j
        = (P.radius ^ n * (P.radius ^ n)⁻¹) * (P.vec i * (P.vec i)⁻¹) * (P.vec j * (P.vec j)⁻¹) *
            (K ^ n) i j := by
          rw [ENNReal.mul_inv_cancel (pow_ne_zero n h0) (ENNReal.pow_ne_top hρ),
            ENNReal.mul_inv_cancel hvi0 hvit, ENNReal.mul_inv_cancel hvj0 hvjt, one_mul, one_mul,
            one_mul]
      _ = P.radius ^ n * P.vec i *
            ((P.radius ^ n)⁻¹ * ((K ^ n) i j * P.vec j / P.vec i)) * (P.vec j)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  rw [hK]
  calc P.radius ^ n * a * c / b * 𝔡 j
      = P.radius ^ n * a * (c * 𝔡 j) * (b : ℝ≥0∞)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ P.radius ^ n * P.vec i * (kestenKernel K P.radius P.vec ^ n) i j * (P.vec j)⁻¹ := by
        gcongr
        · exact ha i
        · exact hD.2.2 i j
        · exact hb j

end BoundedPerronVector

end NonnegKernel

end
