/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A kernel acting on the indicator of one index

A nonnegative kernel `K` applied to the indicator of an index `k` (the function `1` at `k` and `0`
elsewhere) reads off the column of `K` at `k`: `(K • 𝟙_{k}) i = K i k`. Applied to a power
`K ^ n`, this reads the entries of the powers through vectors.

## Main results

* `NonnegKernel.smul_ite_eq_apply` — `(K • 𝟙_{k}) i = K i k`; no hypothesis.

## Modeling decisions

* The indicator is written `fun j => if j = k then 1 else 0` under a `DecidableEq` instance, the
  form in which a vector concentrated at one index arises in computations.

## Scope

Only this identity.

## Tags

nonnegative kernel, indicator, column, matrix entry
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} [DecidableEq ι]

/-- **A kernel on the indicator of an index reads its column**: `(K • 𝟙_{k}) i = K i k`. -/
theorem smul_ite_eq_apply (K : NonnegKernel ι) (i k : ι) :
    (K • fun j => if j = k then (1 : ℝ≥0∞) else 0) i = K i k := by
  rw [smul_apply, tsum_eq_single k fun j hj => by rw [if_neg hj, mul_zero], if_pos rfl, mul_one]

end NonnegKernel
