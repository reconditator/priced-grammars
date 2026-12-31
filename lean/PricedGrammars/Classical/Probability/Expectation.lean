/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import Mathlib.Probability.ProbabilityMassFunction.Monad


/-!
# Expectation for probability mass functions

`ℝ≥0∞`-valued expectation against a `PMF`, with its value at a point mass, at a constant
observable, and its additivity in the observable. No probability mass function on an infinite type
is constant.

## Main definitions

* `PMF.expect p f` — the expectation `∑' a, p a * f a`.

## Main results

* `PMF.expect_pure` — the expectation against a point mass is the observable's value there.
* `PMF.expect_const` — the expectation of a constant is that constant.
* `PMF.expect_add` — expectation is additive in the observable.
* `PMF.not_exists_pmf_forall_eq_of_infinite` — no probability mass function on an infinite type is
  constant.

## Modeling decisions

* Expectation is taken in `ℝ≥0∞`: every sum converges (possibly to `⊤`), so no
  integrability or summability side condition appears. The observables of interest are
  counts, which are nonnegative, so nothing is lost; a result read in `ℝ` needs finiteness
  separately.

## Scope

* Additivity is proved only for `ℝ≥0∞`-valued observables; real-valued or signed
  observables are not covered here.
* No bind or map rule, no convolution, and no variance, moment generating function or
  law-of-large-numbers statement appears in this file.

## Implementation notes

The declarations live in mathlib's `PMF` namespace, so generalized field notation reaches them:
`p.expect f`
and `PMF.expect p f` are the same term.

## Tags

probability mass function, expectation, linearity of expectation
-/

@[expose] public section

open scoped ENNReal

namespace PMF

variable {α β ι M : Type*}

/-! ### Expectation -/

/-- Expectation of an `ℝ≥0∞`-valued observable against a `PMF`. -/
noncomputable def expect (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

/-- Unfolding lemma for `expect`. -/
lemma expect_def (p : PMF α) (f : α → ℝ≥0∞) : expect p f = ∑' a, p a * f a := rfl

/-- The expectation against a point mass is the observable's value there. -/
@[simp] lemma expect_pure (a : α) (f : α → ℝ≥0∞) :
    expect (PMF.pure a) f = f a := by
  rw [expect_def, tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp

/-- The expectation of a constant is that constant: `PMF`s have total mass one. -/
@[simp] lemma expect_const (p : PMF α) (c : ℝ≥0∞) : (expect p fun _ => c) = c := by
  rw [expect_def, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Expectation is additive in the observable. -/
lemma expect_add (p : PMF α) (f g : α → ℝ≥0∞) :
    (expect p fun a => f a + g a) = expect p f + expect p g := by
  simp only [expect_def, mul_add]
  exact ENNReal.tsum_add

/-! ### No uniform law on an infinite type -/

section

open scoped BigOperators

/-- **No constant probability mass function on an infinite type**: the constant would have to
sum to one over infinitely many points. -/
theorem not_exists_pmf_forall_eq_of_infinite {α : Type*} [Infinite α] :
    ¬ ∃ q : PMF α, ∀ a b, q a = q b := by
  rintro ⟨q, hq⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have h := q.tsum_coe
  rw [show (q : α → ENNReal) = fun _ => q a from funext fun b => hq b a] at h
  by_cases h0 : q a = 0
  · rw [h0, tsum_zero] at h
    exact zero_ne_one h
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at h
    exact ENNReal.top_ne_one h

end

end PMF
