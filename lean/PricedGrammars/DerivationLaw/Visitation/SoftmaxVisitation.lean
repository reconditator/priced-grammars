/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import PricedGrammars.Skeleton.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The probability-softmax chart and its derivative along a logit ray

The probability-softmax chart of a skeleton is differentiable along every logit ray at its base
point, with the classical directional derivative.

## Main definitions

* `softmaxProb`, `softmaxDeriv` — the probability-softmax chart of a skeleton
  and its directional derivative.

## Main results

* `hasDerivAt_softmaxProb` — the probability-softmax chart is differentiable at `t = 0`
  along every logit ray, with derivative `softmaxDeriv`.

## Modeling decisions

* **Content flag: the chart is a probability parametrisation.** `softmaxProb`
  computes a probability row at each rule directly from a logit vector `θ`,
  `P(p ∣ R) = exp θ_p / Σ_q exp θ_q`; it is not the pricing output of a charge
  and a share vector, and nothing here shows that a softmax row equals a pricing output.

## Scope

* The derivative of the chart is at the single base point `t = 0` of a one-parameter logit ray;
  no global differentiability and no second derivative is proved.
* No derivative of an affine solve, of an expected charge or of an expected size is stated
  here, and no gradient in pricing coordinates (charges, shares).

## Tags

gradient, softmax, skeleton
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace SoftmaxVisitation

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The probability-softmax chart -/

/-- **The probability-softmax chart**: `P(p ∣ R) = exp θ_p / Σ_q exp θ_q`, a probability row
computed directly from a logit vector `θ`; it is not the pricing output of a charge and a share
vector. -/
noncomputable def softmaxProb (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ) :
    ∀ R, G.Production R → ℝ :=
  fun R p => Real.exp (θ R p) / ∑ q : G.Production R, Real.exp (θ R q)

/-- **The softmax directional derivative** at the logits `θ` in the direction `e`, as an assignment,
with `P` the softmax rows at `θ`: `Ṗ(p ∣ R) = P(p ∣ R)·(e_p − Σ_q e_q·P(q ∣ R))`. -/
noncomputable def softmaxDeriv (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) :
    ∀ R, G.Production R → ℝ :=
  fun R p => softmaxProb G θ R p
    * (e R p - ∑ r : G.Production R, e R r * softmaxProb G θ R r)

omit [DecidableEq V] in
/-- **The softmax chart is differentiable**, with the classical directional
derivative. -/
theorem hasDerivAt_softmaxProb (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ)
    {T : V} (q : G.Production T) :
    HasDerivAt (fun t : ℝ => softmaxProb G (fun U r => θ U r + t * e U r) T q)
      (softmaxDeriv G θ e T q) 0 := by
  have : Nonempty (G.Production T) := ⟨q⟩
  have hZ : (0 : ℝ) < ∑ r : G.Production T, Real.exp (θ T r) :=
    Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty
  have hnum : ∀ r : G.Production T,
      HasDerivAt (fun t : ℝ => Real.exp (θ T r + t * e T r))
        (e T r * Real.exp (θ T r)) 0 := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => θ T r + t * e T r) (e T r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e T r)).const_add (θ T r)
    have h2 := h1.exp
    simp only [zero_mul, add_zero] at h2
    exact h2.congr_deriv (mul_comm _ _)
  have hden : HasDerivAt
      (fun t : ℝ => ∑ r : G.Production T, Real.exp (θ T r + t * e T r))
      (∑ r : G.Production T, e T r * Real.exp (θ T r)) 0 := by
    have hfun : (fun t : ℝ => ∑ r : G.Production T, Real.exp (θ T r + t * e T r))
        = ∑ r : G.Production T, fun t : ℝ => Real.exp (θ T r + t * e T r) := by
      funext t
      rw [Finset.sum_apply]
    rw [hfun]
    exact HasDerivAt.sum fun r _ => hnum r
  have hne : (fun t : ℝ => ∑ r : G.Production T, Real.exp (θ T r + t * e T r)) 0 ≠ 0 := by
    simpa using hZ.ne'
  refine ((hnum q).div hden hne).congr_deriv ?_
  have hZ' : (∑ r : G.Production T, Real.exp (θ T r)) ≠ 0 := hZ.ne'
  simp only [zero_mul, add_zero, softmaxProb, softmaxDeriv, ← mul_div_assoc,
    ← Finset.sum_div]
  field_simp

end SoftmaxVisitation

end PricedGrammars
