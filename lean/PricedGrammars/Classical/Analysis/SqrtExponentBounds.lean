/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Powers with a square-root exponent are subexponential

For a constant `A ≥ 0` and a base `a > 1`, the power `A^{⌊√K⌋}` is eventually below `a^K`; so a
geometric sequence `r^K` with `0 ≤ r < 1` stays summable after multiplication by `A^{⌊√K⌋}`. Both
facts say that a loss `A` paid once per unit of `√K` is invisible on the exponential scale.

## Main results

* `Real.eventually_pow_sqrt_le_pow` — `0 ≤ A`, `1 < a`: eventually `A^{⌊√K⌋} ≤ a^K`.
* `Real.summable_pow_mul_pow_sqrt` — `0 ≤ r < 1`, `0 ≤ A`: `Σ_K r^K·A^{⌊√K⌋}` converges.

## Modeling decisions

* The square root is the integer square root `Nat.sqrt K`, so the exponent is a natural number and
  the powers are the monoid powers of `ℝ`.

## Scope

Only these two qualitative statements; no rate and no explicit threshold is given.

## Tags

integer square root, subexponential factor, geometric series, summability
-/

@[expose] public section

noncomputable section

open Filter

namespace Real

/-- **A square-root exponent loses to any base above one**: for `0 ≤ A` and `1 < a`, eventually
`A^{⌊√K⌋} ≤ a^K`. -/
theorem eventually_pow_sqrt_le_pow {A a : ℝ} (hA : 0 ≤ A) (ha : 1 < a) :
    ∀ᶠ K : ℕ in atTop, A ^ Nat.sqrt K ≤ a ^ K := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A ha
  refine eventually_atTop.2 ⟨N * N, fun K hK => ?_⟩
  have hs : N ≤ Nat.sqrt K := Nat.le_sqrt.2 hK
  have hss : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
  calc A ^ Nat.sqrt K ≤ (a ^ N) ^ Nat.sqrt K := pow_le_pow_left₀ hA hN.le _
    _ = a ^ (N * Nat.sqrt K) := (pow_mul a N _).symm
    _ ≤ a ^ K := pow_le_pow_right₀ ha.le ((Nat.mul_le_mul_right _ hs).trans hss)

/-- **A geometric series survives a square-root exponent**: for `0 ≤ r < 1` and `0 ≤ A`, the series
`Σ_K r^K·A^{⌊√K⌋}` converges. -/
theorem summable_pow_mul_pow_sqrt {r A : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : 0 ≤ A) :
    Summable fun K : ℕ => r ^ K * A ^ Nat.sqrt K := by
  set a : ℝ := 2 / (1 + r) with ha_def
  have ha : 1 < a := by rw [ha_def, lt_div_iff₀ (by linarith)]; linarith
  have hra0 : 0 ≤ r * a := mul_nonneg hr0 (by positivity)
  have hra : r * a < 1 := by
    rw [ha_def, mul_div_assoc', div_lt_one (by linarith)]; linarith
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hra0 hra) ?_
  filter_upwards [eventually_pow_sqrt_le_pow hA ha] with K hK
  rw [Real.norm_of_nonneg (by positivity), mul_pow]
  exact mul_le_mul_of_nonneg_left hK (pow_nonneg hr0 _)

end Real
