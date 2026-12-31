/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments

/-!
# The variance source

The second-moment source of a statistic: at a rule `R`, the variance source
`d_V(R) = 𝔼_p[Y²] − (𝔼_p[Y])²` of the production-level reward `Y`.

## Main definitions

* `Skeleton.varSource` — the variance source.

## Main results

* `Skeleton.varSource_nonneg` — `d_V(R) ≥ 0` at a nonnegative row summing to one.

## Modeling decisions

* The rows `P` are any real production function `G.ProdFun`; the nonnegativity statement assumes
  the row at `R` is nonnegative and sums to one.

## Scope

* The definition makes no assumption; only nonnegativity is proved here. Its identifications with
  covariance sources and priced variances are elsewhere.

## Tags

variance, second moment, source term
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open Matrix in
/-- The variance source `d_V(R) = 𝔼_p[Y²] − (𝔼_p[Y])²`, over the productions `p` of `R` weighted by
the row `P`, where `Y` at `p` is `r(p) + Σ_S c_p(S)·φ(S)`, the reward `r` of `p` plus the values `φ`
at its references. -/
noncomputable def varSource {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (P r : (R : V) → G.Production R → ℝ) (φ : V → ℝ) : V → ℝ :=
  fun R => (∑ p : G.Production R, P R p * (G.prodCharge r φ p) ^ 2)
    - (∑ p : G.Production R, P R p * G.prodCharge r φ p) ^ 2

open Matrix in
/-- **`d_V ≥ 0` per normalized rule** — `(𝔼[Y])² ≤ 𝔼[Y²]` for a nonnegative
row summing to one (by Cauchy–Schwarz). -/
lemma varSource_nonneg {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    {P r : (R : V) → G.Production R → ℝ} {φ : V → ℝ} {R : V}
    (hP : ∀ (p : G.Production R), (0 : ℝ) ≤ P R p) (hnorm : ∑ p, P R p = (1 : ℝ)) : (0 : ℝ) ≤
    G.varSource P r φ R := by
  have hCS : (∑ p : G.Production R, P R p * G.prodCharge r φ p) ^ 2
      ≤ (∑ p : G.Production R, P R p)
        * ∑ p : G.Production R, P R p * (G.prodCharge r φ p) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun p _ => hP p) (fun p _ => ?_) (fun p _ => ?_)
    · exact mul_nonneg (hP p) (sq_nonneg _)
    · have : P R p * (P R p * (G.prodCharge r φ p) ^ 2)
          = (P R p * G.prodCharge r φ p) ^ 2 := by ring
      rw [this]
  rw [hnorm, one_mul] at hCS
  rw [varSource]
  linarith

end PricedGrammars.Skeleton
