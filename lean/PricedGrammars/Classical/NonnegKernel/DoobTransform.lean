/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Doob transform of a nonnegative kernel by an excessive function

For a nonnegative kernel `K` on an arbitrary type `ι` and a function `x : ι → [0, ∞]`, the *Doob
transform* is the kernel `K^x i j = K i j * x j / x i`, the matrix `diag(x)⁻¹ K diag(x)`. When `x`
is excessive, `K^x` is substochastic; when `x` is moreover positive and finite at every index, the
transform commutes with powers and with the Green kernel. For a positive finite solution of
`x = d + K • x` one minus the row sum of `K^x` at `i` is `d i / x i`; the transformed Green kernel
integrated against it is `G d i / x i` (the mass eventually absorbed), and the mass surviving `n`
steps decreases to `harmonicPart K x i / x i` (the mass never absorbed); the two add up to `1`.

## Main definitions

* `NonnegKernel.doobTransform K x` — the kernel `fun i j => K i j * x j / x i`.

## Main results

* `NonnegKernel.tsum_doobTransform` — the row sum of `K^x` at `i` is `(K • x) i / x i`, with no
  hypothesis; `NonnegKernel.tsum_doobTransform_le_one` — `K^x` is substochastic when `x` is
  excessive.
* `NonnegKernel.tsum_doobTransform_add_div` — for `x = d + K • x` with `x i` positive and finite,
  the row sum of `K^x` at `i` plus `d i / x i` is `1`.
* `NonnegKernel.doobTransform_pow` — `(K^x) ^ n = (K ^ n)^x` for `x` positive and finite at every
  index; `NonnegKernel.green_doobTransform` — the Green kernel of `K^x` is `G i j * x j / x i`
  under the same hypotheses.
* `NonnegKernel.tsum_green_doobTransform_mul_div` — the absorbed mass:
  `∑' j, G^x i j * (d j / x j) = G d i / x i` for `x` positive and finite at every index.
* `NonnegKernel.tsum_doobTransform_pow`, `NonnegKernel.iInf_tsum_doobTransform_pow` — for `x`
  positive and finite at every index, the mass surviving `n` steps from `i` is
  `(K ^ n • x) i / x i`, and its infimum over `n` is `harmonicPart K x i / x i`.
* `NonnegKernel.potential_div_add_harmonicPart_div` — for `x = d + K • x` with `x i` positive
  and finite, `G d i / x i + harmonicPart K x i / x i = 1`.

## Modeling decisions

* The transform is defined for every `x`, with `[0, ∞]` division (`a / 0 = ∞` for `a ≠ 0`,
  `a / ∞ = 0`); every identity that needs `x` positive or finite carries that hypothesis.
* The row sums are read as masses of the transformed kernel, a substochastic kernel when `x` is
  excessive; "absorbed" and "surviving" name the two parts of that mass and no probability space
  is built.

## Scope

* `NonnegKernel.doobTransform_pow`, `NonnegKernel.green_doobTransform` and the absorbed-mass
  identity assume `x` positive and finite at every index (they cancel `x j / x j` at every
  intermediate index `j`).
* No process, path space or convergence of the transformed chain is constructed; the
  "never absorbed" mass is the infimum of the row sums of the powers, not an event.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 6–7.

## Tags

nonnegative kernel, Doob transform, h-transform, substochastic kernel, excessive function

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- Cancelling a positive finite factor `xj` from `a * xj / xi * (b * xk / xj)` in `[0, ∞]`. -/
theorem mul_div_mul_mul_div {a b xi xj xk : ℝ≥0∞} (h0 : xj ≠ 0) (htop : xj ≠ ⊤) :
    a * xj / xi * (b * xk / xj) = a * b * xk / xi := by
  have h : xj * xj⁻¹ = 1 := ENNReal.mul_inv_cancel h0 htop
  simp only [div_eq_mul_inv]
  calc a * xj * xi⁻¹ * (b * xk * xj⁻¹) = a * b * xk * xi⁻¹ * (xj * xj⁻¹) := by ring
    _ = a * b * xk * xi⁻¹ := by rw [h, mul_one]

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- The **Doob transform** of `K` by `x`: the kernel `K i j * x j / x i`, i.e.
`diag(x)⁻¹ K diag(x)`. Division is in `[0, ∞]`: `a / 0 = ∞` for `a ≠ 0`, `0 / 0 = 0` and
`a / ∞ = 0`. -/
def doobTransform (K : NonnegKernel ι) (x : ι → ℝ≥0∞) : NonnegKernel ι :=
  fun i j => K i j * x j / x i

theorem doobTransform_apply (K : NonnegKernel ι) (x : ι → ℝ≥0∞) (i j : ι) :
    doobTransform K x i j = K i j * x j / x i := rfl

/-- The row sum of the Doob transform at `i` is `(K • x) i / x i`. -/
theorem tsum_doobTransform (K : NonnegKernel ι) (x : ι → ℝ≥0∞) (i : ι) :
    ∑' j, doobTransform K x i j = (K • x) i / x i := by
  simp only [doobTransform_apply, div_eq_mul_inv, ENNReal.tsum_mul_right, smul_apply]

/-- **The Doob transform by an excessive function is substochastic.** -/
theorem tsum_doobTransform_le_one {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hx : IsExcessive K x)
    (i : ι) : ∑' j, doobTransform K x i j ≤ 1 := by
  rw [tsum_doobTransform]
  exact le_trans (ENNReal.div_le_div_right (hx i) _) ENNReal.div_self_le_one

/-- **One minus the row sum.** For a solution of `x = d + K • x` with `x i` positive and finite,
the row sum of the Doob transform at `i` and `d i / x i` add up to `1`. -/
theorem tsum_doobTransform_add_div {K : NonnegKernel ι} {d x : ι → ℝ≥0∞}
    (hx : x = d + K • x) {i : ι} (h0 : x i ≠ 0) (htop : x i ≠ ⊤) :
    ∑' j, doobTransform K x i j + d i / x i = 1 := by
  rw [tsum_doobTransform, ENNReal.div_add_div_same, add_comm]
  have hi := congrFun hx i
  rw [Pi.add_apply] at hi
  rw [← hi, ENNReal.div_self h0 htop]

/-- **The Doob transform commutes with powers** for `x` positive and finite at every index. -/
theorem doobTransform_pow {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hpos : ∀ i, x i ≠ 0)
    (hfin : ∀ i, x i ≠ ⊤) (n : ℕ) : doobTransform K x ^ n = doobTransform (K ^ n) x := by
  induction n with
  | zero =>
    ext i j
    rw [pow_zero, pow_zero, doobTransform_apply]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_self, one_mul, ENNReal.div_self (hpos i) (hfin i)]
    · rw [one_apply_of_ne hij, zero_mul, ENNReal.zero_div]
  | succ n ih =>
    ext i k
    rw [pow_succ', ih, mul_apply, pow_succ', doobTransform_apply, mul_apply, div_eq_mul_inv,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [doobTransform_apply, doobTransform_apply,
      ENNReal.mul_div_mul_mul_div (hpos j) (hfin j), div_eq_mul_inv]

/-- **The Green kernel of the Doob transform** is `G i j * x j / x i`, for `x` positive and finite
at every index. -/
theorem green_doobTransform {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hpos : ∀ i, x i ≠ 0)
    (hfin : ∀ i, x i ≠ ⊤) : green (doobTransform K x) = doobTransform (green K) x := by
  ext i j
  simp only [green_apply, doobTransform_pow hpos hfin, doobTransform_apply, div_eq_mul_inv,
    ENNReal.tsum_mul_right]

/-- **The absorbed mass.** For `x` positive and finite at every index, the Green kernel of the
Doob transform integrated against `d / x` is `G d i / x i`. -/
theorem tsum_green_doobTransform_mul_div {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) (d : ι → ℝ≥0∞) (i : ι) :
    ∑' j, green (doobTransform K x) i j * (d j / x j) = potential K d i / x i := by
  rw [green_doobTransform hpos hfin, ← green_smul, smul_apply, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [doobTransform_apply]
  have h := ENNReal.mul_div_mul_mul_div (a := green K i j) (b := d j) (xi := x i) (xk := 1)
    (hpos j) (hfin j)
  simpa [div_eq_mul_inv] using h

/-- **The surviving mass.** The row sum of the `n`-th power of the Doob transform at `i` is
`(K ^ n • x) i / x i`, for `x` positive and finite at every index. -/
theorem tsum_doobTransform_pow {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hpos : ∀ i, x i ≠ 0)
    (hfin : ∀ i, x i ≠ ⊤) (n : ℕ) (i : ι) :
    ∑' j, (doobTransform K x ^ n) i j = (K ^ n • x) i / x i := by
  rw [doobTransform_pow hpos hfin, tsum_doobTransform]

/-- **The mass never absorbed.** The infimum over `n` of the mass surviving `n` steps from `i` is
`harmonicPart K x i / x i`, for `x` positive and finite at every index. -/
theorem iInf_tsum_doobTransform_pow {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hpos : ∀ i, x i ≠ 0)
    (hfin : ∀ i, x i ≠ ⊤) (i : ι) :
    ⨅ n, ∑' j, (doobTransform K x ^ n) i j = harmonicPart K x i / x i := by
  simp only [tsum_doobTransform_pow hpos hfin, harmonicPart_apply, div_eq_mul_inv]
  exact (ENNReal.iInf_mul_of_ne (ENNReal.inv_ne_zero.2 (hfin i))
    (ENNReal.inv_ne_top.2 (hpos i))).symm

/-- **Absorbed and never-absorbed mass add up to one.** For a solution of `x = d + K • x` with
`x i` positive and finite, `G d i / x i + harmonicPart K x i / x i = 1`. -/
theorem potential_div_add_harmonicPart_div {K : NonnegKernel ι} {d x : ι → ℝ≥0∞}
    (hx : x = d + K • x) {i : ι} (h0 : x i ≠ 0) (htop : x i ≠ ⊤) :
    potential K d i / x i + harmonicPart K x i / x i = 1 := by
  rw [ENNReal.div_add_div_same]
  have h := congrFun (potential_add_harmonicPart hx) i
  rw [Pi.add_apply] at h
  rw [h, ENNReal.div_self h0 htop]

end NonnegKernel
