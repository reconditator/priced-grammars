/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DecayScale
public import PricedGrammars.Classical.PolynomialSystem.Basic

/-!
# Near-orbits of the complement map

A sequence in the unit cube that tends to zero, lies below its step of the complement map
`Φ(y) = 1 - 𝔉(1 - y)` and lies above it up to a small factor is what the critical-height
recursion is applied to. This module defines that notion and the shifted depth tail.

## Main results

* `MonotonePolySystem.IsNearOrbit` — a sub-orbit that is a super-orbit up to a small defect and
  tends to zero.
* `MonotonePolySystem.shiftedTail` — the shifted depth tail `1 - 𝔉^(n+1)(0)`.

## Modeling decisions

* The defect `r n` is asked to be of smaller order than `(n + 1) ^ (-α)` for every `α` in
  `(0, 1)`.

## Scope

* Definitions only; no statement about a particular sequence is proved here.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- A **near-orbit** of the complement map `Φ(y) = 1 - 𝔉(1 - y)`: a sequence in the unit cube that
tends to zero, lies below its step of `Φ`, and lies above it up to a factor `1 - r n` with a defect
`r n` in `[0, 1]` of smaller order than `(n + 1) ^ (-α)` for every `α` in `(0, 1)`. -/
structure IsNearOrbit (F : MonotonePolySystem V) (x : ℕ → V → ℝ) (r : ℕ → ℝ) : Prop where
  /-- The sequence is nonnegative. -/
  nonneg : ∀ n S, 0 ≤ x n S
  /-- The sequence is at most one. -/
  le_one : ∀ n S, x n S ≤ 1
  /-- The defect is nonnegative. -/
  defect_nonneg : ∀ n, 0 ≤ r n
  /-- The defect is at most one. -/
  defect_le_one : ∀ n, r n ≤ 1
  /-- The defect is negligible at every scale `(n + 1) ^ (-α)`, `0 < α < 1`. -/
  defect : ∀ α : ℝ, 0 < α → α < 1 → Tendsto (fun n => r n / Real.decayScale α n) atTop (𝓝 0)
  /-- A sub-orbit of the complement map. -/
  le : ∀ n R, x (n + 1) R ≤ 1 - F.evalReal (fun S => 1 - x n S) R
  /-- A super-orbit of the complement map, up to the factor `1 - r n`. -/
  ge : ∀ n R, (1 - r n) * (1 - F.evalReal (fun S => 1 - x n S) R) ≤ x (n + 1) R
  /-- The sequence tends to zero. -/
  tendsto : ∀ R, Tendsto (fun n => x n R) atTop (𝓝 0)

/-- The shifted depth tail `1 - 𝔉^(n+1)(0)`. -/
noncomputable def shiftedTail (F : MonotonePolySystem V) (n : ℕ) (S : V) : ℝ :=
  1 - F.evalReal^[n + 1] 0 S

end MonotonePolySystem
