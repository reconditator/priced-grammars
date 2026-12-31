/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic -- shake: keep (tactic)

/-!
# The production charges and the denominator of the charged operator

At the step charge `1 + cost`, the value `γ_x(p)` through a production at a nonnegative trial state
is at least `1`, so the denominator `Σ_p γ_x(p)⁻¹` of the charged operator `Φ` lies in `(0, n_R]` at
every rule. These are the elementary bounds that make `Φ` well defined and give its pricing output
`P(p|R) = x(R)/(n_R·γ_x(p))` a positive denominator.

## Main results

* `Skeleton.one_le_stepProdCharge`, `Skeleton.stepProdCharge_pos` —
  for `x ≥ 0`, every production charge is `≥ 1`, hence positive.
* `Skeleton.sum_inv_stepProdCharge_pos`,
  `Skeleton.sum_inv_stepProdCharge_le` — for `x ≥ 0`, the denominator
  `Σ_p γ_x(p)⁻¹` is positive and at most `n_R` at every rule.

## Modeling decisions

* `γ_x(p) = Skeleton.stepProdCharge x p = 1 + cost(p) + Σ_S c_p(S)·x(S)`, the
  value through production `p` at the step charge `1 + cost`, with `cost ≥ 0` a field of the
  skeleton; `n_R` is the number of productions of `R`.

## Scope

* Everything is at the step charge `1 + cost`; share-weighted and general-charge versions are not
  stated here.
* Nothing here concerns fixed points of `Φ`: normalisation of the pricing output at a fixed point,
  and existence or uniqueness of a fixed point, are not proved here.
* The lower bound `≥ 1` relies on `cost ≥ 0` and `x ≥ 0`; nothing is claimed for negative
  vectors.

## Tags

skeleton, harmonic mean, production charge, denominator
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The production charges are `≥ 1` when the trial state is nonnegative. -/
lemma one_le_stepProdCharge {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    (1 : ℝ) ≤ G.stepProdCharge x p := by
  have h : 0 ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (hx S)
  have hc := G.cost_nonneg R p
  simp only [stepProdCharge]; linarith

/-- The production charges are strictly positive when the trial state is nonnegative. -/
lemma stepProdCharge_pos {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    (0 : ℝ) < G.stepProdCharge x p :=
  lt_of_lt_of_le one_pos (G.one_le_stepProdCharge hx p)

/-- The denominator `Σ_p γ_x(p)⁻¹` of `Φ` is strictly positive. -/
lemma sum_inv_stepProdCharge_pos {x : V → ℝ} (hx : ∀ S,
    0 ≤ x S) {R : V} :
    0 < ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹ := by
  have := G.nonempty R
  refine Finset.sum_pos (fun p _ => ?_) Finset.univ_nonempty
  exact inv_pos.mpr (G.stepProdCharge_pos hx p)

/-- The denominator is bounded above by `n_R` (each term `γ_x(p)⁻¹ ≤ 1`). Here the trial state is
nonnegative. -/
lemma sum_inv_stepProdCharge_le {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} :
    ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹ ≤ (G.n R : ℝ) := by
  have h : ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹ ≤ ∑ _p : G.Production R, (1 : ℝ)
      := by
    refine Finset.sum_le_sum (fun p _ => ?_)
    exact inv_le_one_of_one_le₀ (G.one_le_stepProdCharge hx p)
  simpa [Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul] using h

end Skeleton

end PricedGrammars
