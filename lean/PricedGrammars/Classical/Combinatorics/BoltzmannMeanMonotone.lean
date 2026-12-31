/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The mean size of a Boltzmann model is monotone up to and including the singular point

Let every object `i` of a class carry a size `a i ∈ ℕ` and a weight `w i ∈ [0, ∞]`, with weighted
generating function `C(x) = Σ_i w_i·x^{a_i}` and size-weighted series `M(x) = Σ_i w_i·a_i·x^{a_i}`,
read in `[0, ∞]`. The mean size `M(x)/C(x)` of the Boltzmann model is nondecreasing in `x` on
every interval on which `C` is finite, endpoints included: the cross inequality
`M(x)·C(y) ≤ M(y)·C(x)` holds for all `x ≤ y` with no finiteness hypothesis at all.

## Main results

* `Boltzmann.size_mul_pow_add_le` — the two-object inequality
  `A·x^A·y^B + B·x^B·y^A ≤ A·y^A·x^B + B·y^B·x^A` for `x ≤ y` in `[0, ∞]`.
* `Boltzmann.tsum_size_mul_pow_mul_le` — the cross inequality `M(x)·C(y) ≤ M(y)·C(x)` for every
  `x ≤ y`; no hypothesis.
* `Boltzmann.tsum_size_mul_pow_div_le` — the mean size `M/C` at `x` is at most the mean size at
  `y ≥ x`, when `C(x) ≠ 0` and `C(y) ≠ ∞`.

## Modeling decisions

* **Values in `[0, ∞]`.** The series are `tsum`s in `ℝ≥0∞`, so they exist with no summability
  hypothesis and the singular point itself (where `C` may be finite and the model still defined)
  is covered; the real-valued calculus of the model is
  `PricedGrammars.Classical.Combinatorics.BoltzmannMean`, which treats the open domain only.
* **Sizes in `ℕ`, any index type.** The objects form any type `ι`; no countability is needed for
  the inequality.

## Scope

* Monotonicity only (not strict); the strict form on the open domain is
  `Boltzmann.strictMonoOn_meanSize`.
* Nothing is said about continuity at the singular point.

## References

* P. Duchon, P. Flajolet, G. Louchard and G. Schaeffer, *Boltzmann samplers for the random
  generation of combinatorial structures*, Combin. Probab. Comput. 13 (2004), 577–625.

## Tags

Boltzmann model, mean size, Chebyshev sum inequality, power series distribution
-/

@[expose] public section

open scoped ENNReal

namespace Boltzmann

/-- **The two-object inequality**: for `x ≤ y` in `[0, ∞]` and sizes `A`, `B`,
`A·x^A·y^B + B·x^B·y^A ≤ A·y^A·x^B + B·y^B·x^A`. -/
theorem size_mul_pow_add_le {x y : ℝ≥0∞} (hxy : x ≤ y) (A B : ℕ) :
    (A : ℝ≥0∞) * x ^ A * y ^ B + B * x ^ B * y ^ A ≤ A * y ^ A * x ^ B + B * y ^ B * x ^ A := by
  wlog h : A ≤ B generalizing A B
  · have := this B A (by omega)
    calc (A : ℝ≥0∞) * x ^ A * y ^ B + B * x ^ B * y ^ A
        = B * x ^ B * y ^ A + A * x ^ A * y ^ B := add_comm _ _
      _ ≤ B * y ^ B * x ^ A + A * y ^ A * x ^ B := this
      _ = _ := add_comm _ _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : x ^ d ≤ y ^ d := pow_le_pow_left' hxy d
  have e1 : (A : ℝ≥0∞) * x ^ A * y ^ (A + d) + ((A + d : ℕ) : ℝ≥0∞) * x ^ (A + d) * y ^ A
      = (A * (x * y) ^ A * y ^ d + A * (x * y) ^ A * x ^ d) + d * (x * y) ^ A * x ^ d := by
    push_cast; rw [mul_pow, pow_add, pow_add]; ring
  have e2 : (A : ℝ≥0∞) * y ^ A * x ^ (A + d) + ((A + d : ℕ) : ℝ≥0∞) * y ^ (A + d) * x ^ A
      = (A * (x * y) ^ A * y ^ d + A * (x * y) ^ A * x ^ d) + d * (x * y) ^ A * y ^ d := by
    push_cast; rw [mul_pow, pow_add, pow_add]; ring
  rw [e1, e2]
  gcongr

/-- **The cross inequality of the Boltzmann mean size**: for `x ≤ y` in `[0, ∞]`,
`M(x)·C(y) ≤ M(y)·C(x)`, with `C(x) = Σ_i w_i·x^{a_i}` and `M(x) = Σ_i w_i·a_i·x^{a_i}`. -/
theorem tsum_size_mul_pow_mul_le {ι : Type*} (w : ι → ℝ≥0∞) (a : ι → ℕ) {x y : ℝ≥0∞}
    (hxy : x ≤ y) :
    (∑' i, w i * a i * x ^ a i) * ∑' i, w i * y ^ a i ≤
      (∑' i, w i * a i * y ^ a i) * ∑' i, w i * x ^ a i := by
  have key : ∀ u v : ℝ≥0∞,
      (∑' i, w i * a i * u ^ a i) * ∑' i, w i * v ^ a i =
        ∑' i, ∑' j, w i * w j * (a i * u ^ a i * v ^ a j) := by
    intro u v
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    ring
  have h2 : (∑' i, w i * a i * x ^ a i) * (∑' i, w i * y ^ a i) +
        (∑' i, w i * a i * x ^ a i) * (∑' i, w i * y ^ a i) ≤
      (∑' i, w i * a i * y ^ a i) * (∑' i, w i * x ^ a i) +
        (∑' i, w i * a i * y ^ a i) * (∑' i, w i * x ^ a i) := by
    calc _ = (∑' i, ∑' j, w i * w j * (a i * x ^ a i * y ^ a j)) +
          ∑' i, ∑' j, w j * w i * (a j * x ^ a j * y ^ a i) := by
          rw [key, ENNReal.tsum_comm (f := fun i j => w j * w i * _)]
      _ ≤ (∑' i, ∑' j, w i * w j * (a i * y ^ a i * x ^ a j)) +
          ∑' i, ∑' j, w j * w i * (a j * y ^ a j * x ^ a i) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun j => ?_
          have := size_mul_pow_add_le hxy (a i) (a j)
          calc w i * w j * ((a i : ℝ≥0∞) * x ^ a i * y ^ a j) +
                w j * w i * ((a j : ℝ≥0∞) * x ^ a j * y ^ a i)
              = w i * w j * ((a i : ℝ≥0∞) * x ^ a i * y ^ a j + a j * x ^ a j * y ^ a i) := by
                ring
            _ ≤ w i * w j * ((a i : ℝ≥0∞) * y ^ a i * x ^ a j + a j * y ^ a j * x ^ a i) := by
                gcongr
            _ = _ := by ring
      _ = _ := by
          rw [key, ENNReal.tsum_comm (f := fun i j => w j * w i * _)]
  rw [← two_mul, ← two_mul] at h2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- **The Boltzmann mean size is monotone up to the singular point**: for `x ≤ y` in `[0, ∞]` with
`C(x) ≠ 0` and `C(y) ≠ ∞`, `M(x)/C(x) ≤ M(y)/C(y)`. -/
theorem tsum_size_mul_pow_div_le {ι : Type*} (w : ι → ℝ≥0∞) (a : ι → ℕ) {x y : ℝ≥0∞}
    (hxy : x ≤ y) (h0 : ∑' i, w i * x ^ a i ≠ 0) (htop : ∑' i, w i * y ^ a i ≠ ⊤) :
    (∑' i, w i * a i * x ^ a i) / ∑' i, w i * x ^ a i ≤
      (∑' i, w i * a i * y ^ a i) / ∑' i, w i * y ^ a i := by
  have hle : ∑' i, w i * x ^ a i ≤ ∑' i, w i * y ^ a i :=
    ENNReal.tsum_le_tsum fun i => by gcongr
  have hx' : ∑' i, w i * x ^ a i ≠ ⊤ := ne_top_of_le_ne_top htop hle
  have hy0 : ∑' i, w i * y ^ a i ≠ 0 := (pos_iff_ne_zero.2 h0 |>.trans_le hle).ne'
  rw [ENNReal.div_le_iff h0 hx', div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hy0) (Or.inl htop)]
  exact tsum_size_mul_pow_mul_le w a hxy

end Boltzmann
