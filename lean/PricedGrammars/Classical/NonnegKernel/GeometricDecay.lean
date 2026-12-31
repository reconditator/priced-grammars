/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates

/-!
# Geometric decay of a nonnegative kernel under a contracted function

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) and a function
`x : ι → [0, ∞]` with `K • x ≤ r • x`, the powers contract `x` geometrically:
`K ^ n • x ≤ r ^ n • x`. When `x` is bounded below by `c > 0` and above by `X`, this bounds the row
sums of the powers: `c * ∑' j, (K ^ n) i j ≤ r ^ n * X`, the bound behind Gelfand's formula for
the `ℓ∞` spectral radius.

## Main results

* `NonnegKernel.pow_smul_le_pow_smul_of_smul_le` — `K • x ≤ r • x` gives `K ^ n • x ≤ r ^ n • x`
  for every `n`, with no hypothesis on `x` or `r`.
* `NonnegKernel.mul_tsum_pow_le_of_smul_le` — `K • x ≤ r • x` with `c ≤ x i ≤ X` at every index
  gives `c * ∑' j, (K ^ n) i j ≤ r ^ n * X` for every `n` and `i`.
* `NonnegKernel.linftySpectralRadius_le_of_smul_le` — `K • x ≤ r • x` with `0 < c ≤ x i ≤ X < ∞`
  at every index gives `linftySpectralRadius K ≤ r`.

## Modeling decisions

* Functions, kernels and scalars live in `[0, ∞]`; no finiteness or summability is assumed, and
  the bounds hold with the conventions of `[0, ∞]`.

## Scope

* The bound on the `ℓ∞` spectral radius needs `x` bounded away from `0` and from `∞`; without a
  positive lower bound the row sums are not controlled by `x`.
* Only upper bounds are given: nothing is claimed about a lower bound on the row sums or the
  radius.

## Tags

nonnegative kernel, geometric decay, row sum, subinvariant function
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **Geometric contraction of the powers**: if `K • x ≤ r • x` then `K ^ n • x ≤ r ^ n • x`. -/
theorem pow_smul_le_pow_smul_of_smul_le {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {r : ℝ≥0∞}
    (hx : K • x ≤ r • x) (n : ℕ) : K ^ n • x ≤ r ^ n • x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih =>
    rw [(pow_succ_smul K n x).2, pow_succ', mul_smul]
    calc K • (K ^ n • x) ≤ K • (r ^ n • x) := smul_mono_right K ih
      _ = r ^ n • (K • x) := smul_comm K (r ^ n) x
      _ ≤ r ^ n • (r • x) := fun i => by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_right (hx i) _
      _ = r • (r ^ n • x) := smul_comm (r ^ n) r x

/-- **Row sums of the powers under a contracted function**: if `K • x ≤ r • x` and
`c ≤ x j ≤ X` at every index, then `c * ∑' j, (K ^ n) i j ≤ r ^ n * X`. -/
theorem mul_tsum_pow_le_of_smul_le {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {r c X : ℝ≥0∞}
    (hx : K • x ≤ r • x) (hc : ∀ j, c ≤ x j) (hX : ∀ j, x j ≤ X) (n : ℕ) (i : ι) :
    c * ∑' j, (K ^ n) i j ≤ r ^ n * X :=
  calc c * ∑' j, (K ^ n) i j = ∑' j, (K ^ n) i j * c := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => mul_comm _ _
    _ ≤ ∑' j, (K ^ n) i j * x j := ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hc j) _
    _ = (K ^ n • x) i := (smul_apply _ _ _).symm
    _ ≤ (r ^ n • x) i := pow_smul_le_pow_smul_of_smul_le hx n i
    _ ≤ r ^ n * X := mul_le_mul_right (hX i) _

/-- **A contracted function bounded away from `0` and `∞` bounds the `ℓ∞` spectral radius**: if
`K • x ≤ r • x` and `c ≤ x j ≤ X` at every index with `c ≠ 0` and `X ≠ ∞`, then
`linftySpectralRadius K ≤ r`. -/
theorem linftySpectralRadius_le_of_smul_le {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {r c X : ℝ≥0∞}
    (hx : K • x ≤ r • x) (hc : ∀ j, c ≤ x j) (hX : ∀ j, x j ≤ X) (hc0 : c ≠ 0) (hXt : X ≠ ⊤) :
    linftySpectralRadius K ≤ r := by
  refine linftySpectralRadius_le_of_linftyNorm_pow_le (C := X / c)
    (ENNReal.div_ne_top hXt hc0) fun n => iSup_le fun i => ?_
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top hXt ((hc i).trans (hX i))
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct), mul_comm]
  exact mul_tsum_pow_le_of_smul_le hx hc hX n i

end NonnegKernel

end
