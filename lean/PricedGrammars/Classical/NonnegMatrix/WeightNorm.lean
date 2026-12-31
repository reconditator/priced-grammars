/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.NNReal.Defs

/-!
# The weighted sup-norm of a vector on a finite type

Relative-error bounds for a vector `x` against a positive reference vector `W`
are most naturally stated with the weighted sup-norm
`‖v‖_W = max_R |v R| / W R`, but they are most conveniently *proved* in the
division-free, cross-multiplied form `∀ R, |v R| ≤ μ * W R`. This file names
the norm and proves the two forms are equivalent, so that a bound proved in
one form can be read in the other.

## Main definitions

* `weightedSupNorm W v` — the weighted sup-norm `‖v‖_W`, the maximum over the finite type
  `V` of `|v R| / W R`; `weightedSupNorm` is the library's identifier for it.

The largest entry `Real.vectorMax W` of a vector is in
`PricedGrammars.Classical.Order.TsumMax`.

## Main results

* `Matrix.weightedSupNorm_le_iff_div` — for `0 ≤ μ`, `weightedSupNorm W v ≤ μ` iff every
  quotient `|v R| / W R` is at most `μ` (no hypothesis on `W`).
* `Matrix.weightedSupNorm_le_iff` — for `0 < W` pointwise and `0 ≤ μ`,
  `weightedSupNorm W v ≤ μ ↔ ∀ R, |v R| ≤ μ * W R`.
* `Matrix.weightedSupNorm_sub_le_iff` — the one-sided form for nonnegative errors: for
  `0 < W` pointwise, `0 ≤ μ` and `W ≤ x`,
  `weightedSupNorm W (x - W) ≤ μ ↔ ∀ S, x S - W S ≤ μ * W S`.
* `Matrix.weightedSupNorm_nonneg`, `Matrix.div_le_weightedSupNorm`,
  `Matrix.abs_le_weightedSupNorm_mul` —
  nonnegativity, and the
  pointwise bounds `|v R| / W R ≤ ‖v‖_W` and, at a point of positive weight,
  `|v R| ≤ ‖v‖_W · W R`.
* `Matrix.weightedSupNorm_add_le` — the triangle inequality, with no hypothesis on `W`.

## Modeling decisions

The norm is the `Finset.sup` over `Finset.univ` of the quotients truncated
into `ℝ≥0` by `Real.toNNReal`, then coerced back to `ℝ`. This form

* needs no `Nonempty V` instance, and on an empty type it takes the value
  `0`, which is the correct sup-norm of the (unique) vector on an empty type,
  not a junk value: every bridge lemma below holds there too;
* is nonnegative for every `W` and `v`, with no hypothesis;
* makes the bridge a direct consequence of `Finset.sup_le_iff`.

The truncation changes nothing when `W` is positive (every quotient is then
nonnegative); it only matters for weights with nonpositive entries, where
the division-free form is not equivalent anyway.

## Scope

This file names the norm, relates it to cross-multiplied bounds and proves the
triangle inequality. It proves no further norm structure (homogeneity,
definiteness), and it states no bound on any particular vector: those live with the results
that produce the cross-multiplied hypotheses.

## Tags

weighted sup-norm, relative error, max norm
-/

@[expose] public section

open scoped NNReal

namespace Matrix

variable {V : Type*} [Fintype V]

/-- **The weighted sup-norm** `‖v‖_W = max_R |v R| / W R` of a vector `v` against
a weight vector `W` on a finite type. It is the `Finset.sup` over all `R` of the
quotient `|v R| / W R` truncated at `0`, so it is nonnegative and equals `0` on
an empty type. JUNK VALUE: a coordinate with `W R = 0` enters as `0`. -/
noncomputable def weightedSupNorm (W v : V → ℝ) : ℝ :=
  ((Finset.univ.sup fun R => (|v R| / W R).toNNReal : ℝ≥0) : ℝ)

/-- The weighted sup-norm is nonnegative. -/
theorem weightedSupNorm_nonneg (W v : V → ℝ) : 0 ≤ weightedSupNorm W v :=
  NNReal.coe_nonneg _

/-- Every quotient `|v R| / W R` is at most the weighted sup-norm. -/
theorem div_le_weightedSupNorm (W v : V → ℝ) (R : V) : |v R| / W R ≤ weightedSupNorm W v := by
  have h : (|v R| / W R).toNNReal ≤ Finset.univ.sup fun R => (|v R| / W R).toNNReal :=
    Finset.le_sup (f := fun R => (|v R| / W R).toNNReal) (Finset.mem_univ R)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr h)

/-- For `0 ≤ μ`, the weighted sup-norm is at most `μ` exactly when every
quotient `|v R| / W R` is. No hypothesis on the weight is needed. -/
theorem weightedSupNorm_le_iff_div {W v : V → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) :
    weightedSupNorm W v ≤ μ ↔ ∀ R, |v R| / W R ≤ μ := by
  constructor
  · exact fun h R => (div_le_weightedSupNorm W v R).trans h
  · intro h
    have hs : (Finset.univ.sup fun R => (|v R| / W R).toNNReal) ≤ μ.toNNReal :=
      Finset.sup_le fun R _ => Real.toNNReal_le_toNNReal (h R)
    have := NNReal.coe_le_coe.mpr hs
    rwa [Real.coe_toNNReal _ hμ] at this

/-- **The bridge to the cross-multiplied form.** For a positive weight and
`0 ≤ μ`, `weightedSupNorm W v ≤ μ` exactly when `|v R| ≤ μ * W R` for every `R`. -/
theorem weightedSupNorm_le_iff {W v : V → ℝ} {μ : ℝ} (hW : ∀ R, 0 < W R) (hμ : 0 ≤ μ) :
    weightedSupNorm W v ≤ μ ↔ ∀ R, |v R| ≤ μ * W R := by
  rw [weightedSupNorm_le_iff_div hμ]
  exact forall_congr' fun R => div_le_iff₀ (hW R)

/-- **The one-sided bridge for nonnegative errors.** For a positive weight,
`0 ≤ μ`, and `W ≤ x` pointwise, `weightedSupNorm W (x - W) ≤ μ` exactly when
`x S - W S ≤ μ * W S` for every `S`. -/
theorem weightedSupNorm_sub_le_iff {W x : V → ℝ} {μ : ℝ} (hW : ∀ S, 0 < W S) (hμ : 0 ≤ μ)
    (hWx : ∀ S, W S ≤ x S) :
    weightedSupNorm W (x - W) ≤ μ ↔ ∀ S, x S - W S ≤ μ * W S := by
  rw [weightedSupNorm_le_iff hW hμ]
  refine forall_congr' fun S => ?_
  rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hWx S))]

/-- At a point of positive weight, `|v R|` is at most the weighted sup-norm
times the weight. -/
theorem abs_le_weightedSupNorm_mul (W v : V → ℝ) {R : V} (hR : 0 < W R) :
    |v R| ≤ weightedSupNorm W v * W R :=
  (div_le_iff₀ hR).mp (div_le_weightedSupNorm W v R)

/-- **The triangle inequality for the weighted sup-norm**: `‖u + v‖_W ≤ ‖u‖_W + ‖v‖_W`, with no
hypothesis on the weight vector. -/
theorem weightedSupNorm_add_le {V : Type*} [Fintype V] (W u v : V → ℝ) :
    Matrix.weightedSupNorm W (u + v)
        ≤ Matrix.weightedSupNorm W u +
    Matrix.weightedSupNorm W v := by
  have hnn : 0 ≤ weightedSupNorm W u + weightedSupNorm W v :=
    add_nonneg (weightedSupNorm_nonneg W u) (weightedSupNorm_nonneg W v)
  refine (weightedSupNorm_le_iff_div hnn).2 fun R => ?_
  rcases lt_trichotomy (W R) 0 with hR | hR | hR
  · exact (div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hR.le).trans hnn
  · rw [hR, div_zero]
    exact hnn
  · rw [div_le_iff₀ hR]
    have h1 := abs_le_weightedSupNorm_mul W u hR
    have h2 := abs_le_weightedSupNorm_mul W v hR
    have h3 : |(u + v) R| ≤ |u R| + |v R| := by
      simpa only [Pi.add_apply] using abs_add_le (u R) (v R)
    have h4 : (weightedSupNorm W u + weightedSupNorm W v) * W R
        = weightedSupNorm W u * W R + weightedSupNorm W v * W R := add_mul _ _ _
    linarith

end Matrix
