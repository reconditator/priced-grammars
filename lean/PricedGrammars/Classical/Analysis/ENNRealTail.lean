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
# Tails of a sequence in `[0, ∞]`

For `q : ℕ → [0, ∞]` the tail at `n` is `Σ_j q (n + j)`. It splits off its first term, it is
positive when every term is, and it is finite when the whole sum is.

## Main results

* `ENNReal.tsum_nat_add_eq_add_tsum` — `Σ_j q (n + j) = q n + Σ_j q (n + 1 + j)`.
* `ENNReal.tsum_nat_add_ne_zero_of_pos`, `ENNReal.tsum_ne_zero_of_pos` — positive terms give
  nonzero tails.
* `ENNReal.tsum_nat_add_ne_top` — a finite sum has finite tails.

## Modeling decisions

* Tails are written `∑' j, q (n + j)`, with the index added on the right of `n`.

## Scope

* Only these elementary identities; the limit of the tails is Mathlib's
  `ENNReal.tendsto_sum_nat_add`.

## Tags

tail, series, extended nonnegative reals
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

variable {q : ℕ → ℝ≥0∞}

/-- **A tail splits off its first term**: `Σ_j q (n + j) = q n + Σ_j q (n + 1 + j)`. -/
theorem tsum_nat_add_eq_add_tsum (q : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' j, q (n + j) = q n + ∑' j, q (n + 1 + j) := by
  rw [tsum_eq_zero_add' ENNReal.summable, add_zero]
  congr 1
  exact tsum_congr fun j => by rw [show n + (j + 1) = n + 1 + j by omega]

/-- **Positive terms give nonzero tails.** -/
theorem tsum_nat_add_ne_zero_of_pos (hq : ∀ n, 0 < q n) (n : ℕ) : ∑' j, q (n + j) ≠ 0 := by
  rw [tsum_nat_add_eq_add_tsum]
  exact (add_pos_of_pos_of_nonneg (hq n) zero_le).ne'

/-- **Positive terms give a nonzero sum.** -/
theorem tsum_ne_zero_of_pos (hq : ∀ n, 0 < q n) : ∑' j, q j ≠ 0 :=
  (lt_of_lt_of_le (hq 0) (ENNReal.le_tsum 0)).ne'

/-- **A finite sum has finite tails.** -/
theorem tsum_nat_add_ne_top (htop : ∑' j, q j ≠ ⊤) (n : ℕ) : ∑' j, q (n + j) ≠ ⊤ := by
  refine ne_top_of_le_ne_top htop ?_
  calc ∑' j, q (n + j) = ∑' j, q (j + n) := tsum_congr fun j => by rw [add_comm]
    _ ≤ ∑' j, q j := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) q

end ENNReal
