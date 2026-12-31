/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Classical.NonnegKernel.WeightedTabooSeries
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates

/-!
# The block series counted at the charge per node, and the mean age

At a rule `o`, the piece of a derivation below an `o`-node cut at `o` has, at depth `m`, a mean
number of non-`o` nodes given by the taboo row sums of the mean matrix (the block series `bg_o`,
`NonnegKernel.tabooRowSumSeries`). Counted at the charge per node `d^γ_Q` instead — each node at the
expected charge of its rule — the same sums give the *block charge series*
`dg_o(z) = Σ_m (taboo(M_Q, {o})^m d^γ_Q)(o) z^m`. The *mean age at rate `ρ`* is the derivative of
the first-return series at `1/ρ`, `frm_o′(1/ρ) = Σ_n n·frm_{o,n}·ρ^{−(n−1)}`; at the local rate, its
product with the inverse local rate is the mean return time at the convergence parameter
(`NonnegKernel.meanReturnTime`).

## Main definitions

* `CountableSkeleton.blockChargeSeries` — `dg_o`.
* `CountableSkeleton.meanAge` — `frm_o′(1/ρ)`.

## Main results

* `CountableSkeleton.coeff_blockChargeSeries` — its coefficients; no hypothesis.
* `CountableSkeleton.blockChargeSeries_unitCharge` — for a law at the unit charge the block charge
  series is the block series `bg_o`.
* `CountableSkeleton.meanAge_eq_tsum` — `frm_o′(1/ρ) = Σ_n (n + 1)·frm_{o,n+1}·ρ^{−n}`.
* `CountableSkeleton.meanReturnTime_eq_inv_mul_meanAge` — the mean return time at the convergence
  parameter is `ρ_loc(o)^{−1}` times the mean age at the local rate; no hypothesis.

## Modeling decisions

* **Series in `[0, ∞]`.** Both objects are power series with coefficients in `[0, ∞]`, evaluated
  by `PowerSeries.evalENNReal` (every value in `[0, ∞]`); the derivative is Mathlib's formal
  derivative `PowerSeries.derivative`. The charge per node and the mean matrix are those of a row
  function, so the definitions read any rows; properness enters only where a statement uses it.
* **The rate is a parameter.** The mean age is defined at every `ρ ∈ [0, ∞]` (at `ρ = 0` the point
  `1/ρ = ∞`); it is used at the local rate.

## Scope

* No renewal identity, Abelian limit or wall constant is stated here; those are statements about
  these objects.

## Tags

countable skeleton, block, taboo kernel, first return, mean age, renewal, generating function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The block charge series** `dg_o(z) = Σ_m (taboo(M_Q, {o})^m d^γ_Q)(o) z^m`: the block series
at `o` counted at the charge per node, each non-`o` node at depth `m` of the piece below an `o`-node
at the expected charge of its rule. -/
def blockChargeSeries (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    PowerSeries ℝ≥0∞ :=
  (G.meanMatrix Q).weightedTabooSeries o (G.chargePerNode γ Q)

/-- **The mean age at rate `ρ`** at a rule `o`: the derivative of the first-return series at `1/ρ`,
`frm_o′(1/ρ)`. -/
def meanAge (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (ρ : ℝ≥0∞) : ℝ≥0∞ :=
  evalENNReal (derivative ℝ≥0∞ ((G.meanMatrix Q).firstReturnSeries o)) ρ⁻¹

variable {G}

/-- **The coefficients of the block charge series**: the coefficient of `z^m` in the block charge
series `dg_o` at a rule `o` is `(taboo(M_Q, {o})^m d^γ_Q)(o)`, the `m`-th power of the taboo kernel
of the mean matrix at `{o}` applied to the charge per node, read at `o`; any charge and any row
function. -/
theorem coeff_blockChargeSeries (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (o : V) (m : ℕ) :
    coeff m (G.blockChargeSeries γ Q o) =
      (NonnegKernel.taboo (G.meanMatrix Q) {o} ^ m • G.chargePerNode γ Q) o :=
  NonnegKernel.coeff_weightedTabooSeries _ _ _ _

/-- **At the unit charge the block charge series of a law is the block series** `bg_o`. -/
theorem blockChargeSeries_unitCharge (Q : G.ProperLaw) (o : V) :
    G.blockChargeSeries G.unitCharge Q.rows o = (G.meanMatrix Q.rows).tabooRowSumSeries o := by
  rw [blockChargeSeries, chargePerNode_unitCharge]
  rfl

theorem meanAge_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (ρ : ℝ≥0∞) :
    G.meanAge Q o ρ =
      evalENNReal (derivative ℝ≥0∞ ((G.meanMatrix Q).firstReturnSeries o)) ρ⁻¹ := rfl

/-- The mean age as a series: `frm_o′(1/ρ) = Σ_n (n + 1)·frm_{o,n+1}·ρ^{−n}`. -/
theorem meanAge_eq_tsum (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (ρ : ℝ≥0∞) :
    G.meanAge Q o ρ =
      ∑' n : ℕ, coeff (n + 1) ((G.meanMatrix Q).firstReturnSeries o) * (n + 1) * ρ⁻¹ ^ n := by
  rw [meanAge_eq, evalENNReal_apply]
  simp only [coeff_derivative]

/-- **The mean return time at the convergence parameter is the inverse local rate times the mean
age at the local rate**; no hypothesis. -/
theorem meanReturnTime_eq_inv_mul_meanAge (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    (G.meanMatrix Q).meanReturnTime o = (G.localRate Q o)⁻¹ * G.meanAge Q o (G.localRate Q o) := by
  rw [meanAge_eq_tsum, ← ENNReal.tsum_mul_left, NonnegKernel.meanReturnTime,
    tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add, localRate_eq]
  refine tsum_congr fun n => ?_
  push_cast
  ring

end CountableSkeleton

end PricedGrammars

end
