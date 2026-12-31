/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend

/-!
# The one-bit envelope as a named function

The ξ^rel-graded cap that passes through the affine tangent map
(`Skeleton.errorSource_add_tangentMap_mulVec_le`, in `ChargedOneBitEnvelope`) is stated in a scaled,
division-free shape, `(2μ+1)·(v·Γ̄) ≤ e·(2μΓ̄ − e)`. This file names the envelope function
`B(ξ^rel) = ξ^rel(2μ − ξ^rel)/(2μ + 1)` hidden in that shape and proves the algebraic bridge between
that shape and `v ≤ B(e/Γ̄)·Γ̄`; the cap itself is not restated here.

## Main definitions

* `onebitEnvelope` — the envelope `ξ^rel ↦ ξ^rel(2μ − ξ^rel)/(2μ + 1)`.

## Main results

* `mul_le_mul_sub_iff_le_onebitEnvelope` — the division-free bridge: for
  `0 < 2μ + 1` and `0 < Γ̄`, `(2μ+1)·(v·Γ̄) ≤ e·(2μΓ̄ − e) ↔ v ≤ B(e/Γ̄)·Γ̄`.

## Modeling decisions

The envelope is a plain real function of two real arguments; the relative
excess `ξ^rel = e/Γ̄` (`η` in the statements) is formed by real division, so the named form is only
meaningful (and is only asserted) at rules where `0 < Γ̄`. The bridge needs
`0 < 2μ + 1` rather than `0 ≤ μ`.

## Scope

Nothing is proved about skeletons here: only the algebraic bridge and `onebitEnvelope_div_mul`; no
cap is restated in envelope form in this module. At rules with `Γ̄ = 0` no envelope form is given.

## Tags

skeleton, one-bit theorem, envelope
-/

@[expose] public section

namespace PricedGrammars

/-- The one-bit envelope `B_μ(η) = η(2μ − η)/(2μ + 1)`: the bound on the successor relative error in
terms of the relative excess `η` at the current iterate, `μ` the error norm there. JUNK VALUE: `0`
where `2μ + 1 = 0`. -/
noncomputable def onebitEnvelope (μ η : ℝ) : ℝ := η * (2 * μ - η) / (2 * μ + 1)

/-- The envelope evaluated at `e / v` and rescaled by `v` is the quotient
`e(2μv − e)/((2μ+1)v)`, for `v ≠ 0`. -/
theorem onebitEnvelope_div_mul {μ e v : ℝ} (hv : v ≠ 0) :
    onebitEnvelope μ (e / v) * v = e * (2 * μ * v - e) / ((2 * μ + 1) * v) := by
  unfold onebitEnvelope
  by_cases hμ : 2 * μ + 1 = 0
  · simp [hμ]
  · field_simp

/-- **Division-free bridge for the one-bit envelope.** For `0 < 2μ + 1` and
`0 < y`, the scaled cap `(2μ+1)·(v·y) ≤ e·(2μy − e)` is equivalent to the named
form `v ≤ B_μ(e/y)·y`. -/
theorem mul_le_mul_sub_iff_le_onebitEnvelope {μ v e y : ℝ} (hμ : 0 < 2 * μ + 1)
    (hy : 0 < y) :
    (2 * μ + 1) * (v * y) ≤ e * (2 * μ * y - e) ↔ v ≤ onebitEnvelope μ (e / y) * y := by
  rw [onebitEnvelope_div_mul hy.ne', le_div_iff₀ (mul_pos hμ hy)]
  constructor <;> intro h <;> linarith

end PricedGrammars
