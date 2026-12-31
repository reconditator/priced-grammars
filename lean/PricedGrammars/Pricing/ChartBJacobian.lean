/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.SoftmaxVisitation
public import PricedGrammars.Pricing.ShareSoftmax
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The softmax share parametrisation: its Jacobian block along a logit ray

The share vector of a grammar written as the softmax `Skeleton.softmaxShare` of a logit
vector `θ` is differentiable along every logit ray `θ + t·e`, and its derivative is the softmax
Jacobian block `(S_R)_{p,q} = m_p(δ_pq − σ_q)` contracted against the direction `e`. These are
the share-side ingredients of an implicit derivative of the fixed point; no implicit derivative
is stated here.

## Main definitions

* `shareBlock`, `shareDeriv` — the **softmax Jacobian block**
  `(S_R)_{p,q} = m_p(δ_pq − σ_q)`, and its contraction against a logit
  direction.
* `ray` — the logit ray `θ + t·e` along which the derivatives are taken.

## Main results

* `ChartBJacobian.sum_shareBlock_eq_shareDeriv` — the contraction identity
  `Σ_q (S_R)_{p,q} e_q = Ṁ_p`.
* `ChartBJacobian.hasDerivAt_softmaxShare` — along a logit ray the share chart has derivative
  `shareDeriv` at `t = 0`.
* `ChartBJacobian.softmaxShare_eq` — the share chart is `n_R` times the probability softmax
  `SoftmaxVisitation.softmaxProb`.
* `ChartBJacobian.sum_binary` — a sum over a rule with exactly two distinct productions.

## Modeling decisions

* **Shares, not probabilities, are the coordinates.** The share vector is
  `Skeleton.softmaxShare` of a logit vector `θ`, a share vector summing to the rule's
  production count `n_R`; `σ_q = m_q / n_R` is the softmax probability. Derivatives are taken
  along a logit ray.
* **No charge enters.** The block and its derivative are statements about the share chart alone;
  no solved charge, fixed point or law is involved.

## Scope

Only the share side of the chart is treated: the derivative is stated at
`t = 0` along a ray, and nothing is said about the fixed point of the charged operator, its
derivative, the source term or the rank of a Jacobian. `sum_binary` is a counting helper for a
two-production rule; no closed form for binary rules is stated here.

## Tags

skeleton, softmax, Jacobian, logit ray
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace ChartBJacobian

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The softmax Jacobian block -/

open scoped Classical in
/-- **The softmax Jacobian block** `(S_R)_{p,q} = m_p(δ_pq − σ_q)`, with
`σ_q = m_q/n_R` the softmax probability. This is the differential of the softmax
map, in entry form. -/
noncomputable def shareBlock (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ)
    (R : V) (p q : G.Production R) : ℝ :=
  G.softmaxShare θ R p
    * ((if p = q then 1 else 0) - SoftmaxVisitation.softmaxProb G θ R q)

/-- **The block contracted against a logit direction**: `Ṁ_p = Σ_q (S_R)_{p,q} e_q`.
Definitionally `n_R` times the probability-softmax derivative of
`SoftmaxVisitation`, since `m = n_R·σ`. -/
noncomputable def shareDeriv (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) :
    ∀ R, G.Production R → ℝ :=
  fun R p => (G.n R : ℝ) * SoftmaxVisitation.softmaxDeriv G θ e R p

omit [DecidableEq V] in
/-- The share chart is `n_R` times the probability chart. -/
theorem softmaxShare_eq (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ) (R : V)
    (p : G.Production R) :
    G.softmaxShare θ R p = (G.n R : ℝ) * SoftmaxVisitation.softmaxProb G θ R p := rfl

omit [DecidableEq V] in
/-- **The contraction identity**: `Σ_q (S_R)_{p,q} e_q = Ṁ_p`, i.e. the block of
the definition really is the Jacobian of the chart. -/
theorem sum_shareBlock_eq_shareDeriv (G : Skeleton V)
    (θ e : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    ∑ q : G.Production R, shareBlock G θ R p q * e R q = shareDeriv G θ e R p := by
  classical
  have key : ∀ q : G.Production R, shareBlock G θ R p q * e R q
      = (if p = q then G.softmaxShare θ R p * e R q else 0)
        - G.softmaxShare θ R p * (e R q * SoftmaxVisitation.softmaxProb G θ R q) := by
    intro q
    rw [shareBlock]
    by_cases h : p = q
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl fun q _ => key q, Finset.sum_sub_distrib,
    Finset.sum_ite_eq Finset.univ p (fun q => G.softmaxShare θ R p * e R q),
    if_pos (Finset.mem_univ p), ← Finset.mul_sum, shareDeriv,
    SoftmaxVisitation.softmaxDeriv, softmaxShare_eq]
  ring

/-! ### The logit ray, and the derivatives along it -/

/-- The logit ray `θ + t·e`. -/
noncomputable def ray (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) (t : ℝ) :
    ∀ R, G.Production R → ℝ := fun U r => θ U r + t * e U r

omit [DecidableEq V] in
/-- The logit ray at `t = 0` is the base point `θ`. -/
theorem ray_zero (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) :
    ray G θ e 0 = θ := by
  funext U r
  rw [ray]
  ring

section Derivative

variable {G : Skeleton V} {θ e : ∀ R, G.Production R → ℝ} {x : ℝ → V → ℝ}
  {x' : V → ℝ}

omit [DecidableEq V] in
/-- **The chart is differentiable along a logit ray**, with the softmax block as
derivative. -/
theorem hasDerivAt_softmaxShare (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ)
    {R : V} (p : G.Production R) :
    HasDerivAt (fun t => G.softmaxShare (ray G θ e t) R p)
      (shareDeriv G θ e R p) 0 :=
  (SoftmaxVisitation.hasDerivAt_softmaxProb G θ e p).const_mul (G.n R : ℝ)

end Derivative

/-! ### The binary rule -/

omit [DecidableEq V] in
/-- Sums over a two-production rule. -/
theorem sum_binary (G : Skeleton V) {R : V} {t r : G.Production R} (htr : t ≠ r)
    (hbin : ∀ q : G.Production R, q = t ∨ q = r) (f : G.Production R → ℝ) :
    ∑ q : G.Production R, f q = f t + f r :=
  Fintype.sum_eq_add t r htr fun x hx => absurd (hbin x) (by tauto)

end ChartBJacobian

end PricedGrammars
