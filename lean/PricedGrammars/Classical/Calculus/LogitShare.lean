/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# The softmax of a logit vector

The softmax `σ_p = exp(x_p)/Σ_q exp(x_q)` of a real vector on a finite index type, with its
elementary bounds: every coordinate is strictly positive and at most one, and a coordinate is at
most the exponential of its gap to any other coordinate.

## Main definitions

* `Real.logitShare` — the softmax of a logit vector.

## Main results

* `Real.logitShare_pos`, `Real.logitShare_nonneg`,
  `Real.logitShare_le_one` — `0 < σ_p ≤ 1`.
* `Real.logitShare_le_exp_sub` — `σ_p ≤ exp(x_p − x_q)` for every `q`.
* `Real.sum_exp_pos` — the denominator is positive on an inhabited index type.

## Modeling decisions

* The index type is finite; the softmax is defined for every real vector, and on an empty index
  type there is no coordinate to speak of.

## Scope

* Only these pointwise bounds are proved here; the sum-to-one identity and any limit statement
  about the softmax are not stated in this module.

## Tags

softmax, logits, log-sum-exp
-/

@[expose] public section

namespace Real

open Filter in
open scoped BigOperators Topology in
/-- **The softmax of a logit vector**: `σ_p = exp(x_p)/Σ_q exp(x_q)`. -/
noncomputable def logitShare {ι : Type*} [Fintype ι] (x : ι → ℝ) : ι → ℝ :=
  fun p => Real.exp (x p) / ∑ q, Real.exp (x q)

open Filter in
open scoped BigOperators Topology in
/-- Unfolding lemma for `logitShare`. -/
theorem logitShare_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) :
    Real.logitShare x p = Real.exp (x p) / ∑ q, Real.exp (x q)
        :=
    rfl

open Filter in
open scoped BigOperators Topology in
/-- **Upper envelope**: a softmax coordinate is at most the exponential of its
gap to *any* other coordinate. Reading `q` as a maximising coordinate, this says that a softmax
coordinate is at most the exponential of its recentred logit. -/
theorem logitShare_le_exp_sub {ι : Type*} [Fintype ι] (x : ι → ℝ) (p q : ι) :
    Real.logitShare x p ≤ Real.exp (x p - x q) := by
  have hle : Real.exp (x q) ≤ ∑ r, Real.exp (x r) :=
    Finset.single_le_sum (f := fun r => Real.exp (x r))
      (fun r _ => (Real.exp_pos (x r)).le) (Finset.mem_univ q)
  rw [logitShare_apply, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos (x p)).le (Real.exp_pos (x q)) hle

open Filter in
open scoped BigOperators Topology in
/-- The log-sum-exp denominator is strictly positive once the index type is inhabited. -/
theorem sum_exp_pos {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) : (0 : ℝ) < ∑ q, Real.exp (x q) :=
    by
  have : Nonempty ι := ⟨p⟩
  exact Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty

open Filter in
open scoped BigOperators Topology in
/-- A single softmax coordinate never exceeds one: its numerator is one of the
denominator's summands. -/
theorem logitShare_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) :
    Real.logitShare x p ≤ (1 : ℝ) := by
  have hle : Real.exp (x p) ≤ ∑ q, Real.exp (x q) :=
    Finset.single_le_sum (f := fun q => Real.exp (x q))
      (fun q _ => (Real.exp_pos (x q)).le) (Finset.mem_univ p)
  rw [logitShare_apply, div_le_one (sum_exp_pos x p)]
  exact hle

open Filter in
open scoped BigOperators Topology in
/-- Every softmax coordinate is strictly positive. -/
theorem logitShare_pos {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) : (0 : ℝ) <
    Real.logitShare x p :=
  div_pos (Real.exp_pos _) (sum_exp_pos x p)

open Filter in
open scoped BigOperators Topology in
/-- Every softmax coordinate is nonnegative. -/
theorem logitShare_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) : (0 : ℝ) ≤
    Real.logitShare x p :=
  (logitShare_pos x p).le

end Real
