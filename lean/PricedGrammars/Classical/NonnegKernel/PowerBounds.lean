/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lower and upper bounds on the powers of a nonnegative kernel

Two comparisons for the powers `K ^ n` of a nonnegative kernel on an arbitrary index set: a path
of length `n` bounds the entry of the `n`-th power between its ends from below, and a kernel at
most another, entry by entry, has every power at most the other's on any function.

## Main results

* `NonnegKernel.prod_range_le_pow_apply` — the product of a kernel's entries along a path of
  length `n` lies below the `n`-th power's entry between the path's ends.
* `NonnegKernel.pow_smul_le_pow_smul_of_le` — a kernel at most another has every power at most
  the other's power, acting on any function.

## Modeling decisions

* Kernels, their composition, powers and action are those of
  `PricedGrammars.Classical.NonnegKernel.Basic`: entries and sums in `[0, ∞]`, so neither result
  asks a summability, countability or finiteness hypothesis.
* A path is any map `q : ℕ → ι`; only its first `n + 1` points enter the bound.

## Scope

* Both bounds are one-sided: equality of the path product with the power's entry, or of the two
  powers, is not treated here.

## Tags

nonnegative kernel, kernel power, path, comparison
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Finset

namespace NonnegKernel

variable {ι : Type*}

/-- **A path bounds the powers**: the product of the kernel's entries along a path of length `n`
lies below the `n`-th power's entry between the path's ends. -/
theorem prod_range_le_pow_apply (K : NonnegKernel ι) (q : ℕ → ι) (n : ℕ) :
    ∏ i ∈ range n, K (q i) (q (i + 1)) ≤ (K ^ n) (q 0) (q n) := by
  induction n with
  | zero => simp [NonnegKernel.one_apply_self]
  | succ n ih =>
    rw [prod_range_succ, pow_succ, NonnegKernel.mul_apply]
    exact (mul_le_mul_left ih _).trans
      (ENNReal.le_tsum (f := fun j => (K ^ n) (q 0) j * K j (q (n + 1))) (q n))

/-- A kernel at most another, entry by entry, has every power at most the other's power, acting
on any vector. -/
theorem pow_smul_le_pow_smul_of_le {K L : NonnegKernel ι} (hKL : K ≤ L) (n : ℕ)
    (y : ι → ℝ≥0∞) : K ^ n • y ≤ L ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul K n y).2, (pow_succ_smul L n y).2]
    exact (smul_mono_left hKL _).trans (smul_mono_right L ih)

end NonnegKernel
