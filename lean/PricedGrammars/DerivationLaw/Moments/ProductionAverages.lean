/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.Moments.SecondMomentSources
public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# Per-rule averages and covariances under a production assignment

Fix a rule `R` with production family `G.Production R` and a production assignment `P`. This file
names the average `𝔼_p[g] = Σ_p P(p|R)·g p` of a function of the production, the covariance of two
such functions and the third central moment of one, and records their elementary algebra and their
relation to the variance and covariance sources of
`PricedGrammars.ChargedOperator.Moments`.

## Main definitions

* `pricedAvg`, `pricedCov`, `productionCentralThird` — the per-rule average,
  covariance and third central moment under an arbitrary production assignment.

## Main results

* `varSource_eq_pricedCov`, `covSource_eq_pricedCov` — the variance source is the production
  covariance of the conditional mean with itself, and the covariance source the production
  covariance of the two conditional means, at any assignment and any reward.
* `productionCentralThird_eq_pricedCov` — whenever the average of `f` is `c`, the third central
  moment
  of `f` is `Cov_p(f, (f − c)²)`; no normalisation of the assignment is needed.
* `pricedCov_eq_zero_of_forall_eq` — at a row summing to one, the covariance with a function
  constant on the row vanishes.
* `pricedAvg_const` — at a row summing to one, the average of a constant is that constant;
  `pricedAvg_add`, `pricedAvg_const_mul`, `pricedCov_add_right`, `pricedCov_const_mul_right` —
  linearity.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type; a production assignment is any real
  family `P : ∀ R, G.Production R → ℝ`. The averages read the assignment; nothing here forms or
  modifies one.

## Scope

The vocabulary is stated for an arbitrary assignment and makes no claim about any particular
law; normalisation (a row summing to one) is a hypothesis where it is used. No statement here
compares the harmonic-law average with another average, and no statement is specific to a
charge family or a share vector.

## Tags

production expectation, production covariance, third central moment, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Per-rule averages -/

section Averages

variable (P : ∀ R, G.Production R → ℝ) (R : V)

/-- The average of `g` over the productions of `R` under the assignment `P`,
`𝔼_p[g] = Σ_p P(p|R)·g p`. -/
noncomputable def pricedAvg (g : G.Production R → ℝ) : ℝ :=
  ∑ p : G.Production R, P R p * g p

/-- **The row mean of a statistic is its priced average** at every rule, by definition. -/
lemma statRowMean_eq_pricedAvg (r : ∀ R, G.Production R → ℝ) :
    G.statRowMean P r = fun R => G.pricedAvg P R (r R) := rfl

/-- The covariance of two functions of the production under the assignment `P`,
`Cov_p(f, g) = 𝔼_p[f·g] − 𝔼_p[f]·𝔼_p[g]`. -/
noncomputable def pricedCov (f g : G.Production R → ℝ) : ℝ :=
  G.pricedAvg P R (fun p => f p * g p)
    - G.pricedAvg P R f * G.pricedAvg P R g

/-- The third central moment of a function of the production under the
assignment `P`, `𝔼_p[(f − 𝔼_p[f])³]`. -/
noncomputable def productionCentralThird (f : G.Production R → ℝ) : ℝ :=
  G.pricedAvg P R (fun p => (f p - G.pricedAvg P R f) ^ 3)

end Averages

section Basic

variable (P : ∀ R, G.Production R → ℝ) (R : V)

/-- The production expectation, unfolded as the assignment-weighted sum. -/
lemma pricedAvg_apply (g : G.Production R → ℝ) :
    G.pricedAvg P R g = ∑ p : G.Production R, P R p * g p := rfl

/-- The average of a constant under a normalized assignment is that
constant. -/
lemma pricedAvg_const (hnorm : ∑ p : G.Production R, P R p = 1) (c : ℝ) :
    G.pricedAvg P R (fun _ => c) = c := by
  rw [pricedAvg, ← Finset.sum_mul, hnorm, one_mul]

/-! ### The moment objects in this vocabulary

The per-rule averages restate the existing moment objects: the reward mean is
an assignment average, and the variance and covariance sources are assignment
covariances of the conditional means. -/

/-- The variance source is the production covariance of the conditional mean with
itself. -/
lemma varSource_eq_pricedCov (r : ∀ R, G.Production R → ℝ) (φ : V → ℝ) :
    G.varSource P r φ R
      = G.pricedCov P R (G.prodCharge r φ (R := R)) (G.prodCharge r φ (R := R)) := by
  simp only [varSource, pricedCov, pricedAvg, sq]

/-- The covariance source is the production covariance of the two conditional means. -/
lemma covSource_eq_pricedCov (r r' : ∀ R, G.Production R → ℝ) (φ φ' : V → ℝ) :
    G.covSource P r r' φ φ' R
      = G.pricedCov P R (G.prodCharge r φ (R := R)) (G.prodCharge r' φ' (R := R)) := rfl

/-! ### Linearity in the second argument -/

/-- The production expectation is additive. -/
lemma pricedAvg_add (g₁ g₂ : G.Production R → ℝ) :
    G.pricedAvg P R (fun p => g₁ p + g₂ p)
      = G.pricedAvg P R g₁ + G.pricedAvg P R g₂ := by
  simp only [pricedAvg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The production expectation is homogeneous. -/
lemma pricedAvg_const_mul (c : ℝ) (g : G.Production R → ℝ) :
    G.pricedAvg P R (fun p => c * g p) = c * G.pricedAvg P R g := by
  simp only [pricedAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The covariance is additive in its second argument. -/
lemma pricedCov_add_right (f g₁ g₂ : G.Production R → ℝ) :
    G.pricedCov P R f (fun p => g₁ p + g₂ p)
      = G.pricedCov P R f g₁ + G.pricedCov P R f g₂ := by
  have h : (fun p => f p * (g₁ p + g₂ p))
      = fun p => f p * g₁ p + f p * g₂ p := funext fun p => by ring
  rw [pricedCov, pricedCov, pricedCov, h, G.pricedAvg_add _ R, G.pricedAvg_add _ R]
  ring

/-- **A third central moment is a covariance against the deviation squared.**
Whenever the assignment-average of `f` is known to be `c`, the third central
moment of `f` is `Cov_p(f, (f − c)²)`. No normalization of the assignment is
needed. -/
lemma productionCentralThird_eq_pricedCov (f : G.Production R → ℝ) (c : ℝ)
    (hc : G.pricedAvg P R f = c) :
    G.productionCentralThird P R f = G.pricedCov P R f (fun p => (f p - c) ^ 2) := by
  rw [productionCentralThird, hc, pricedCov, hc]
  simp only [pricedAvg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The covariance is homogeneous in its second argument. -/
lemma pricedCov_const_mul_right (c : ℝ) (f g : G.Production R → ℝ) :
    G.pricedCov P R f (fun p => c * g p) = c * G.pricedCov P R f g := by
  have h : (fun p => f p * (c * g p)) = fun p => c * (f p * g p) :=
    funext fun p => by ring
  rw [pricedCov, pricedCov, h, G.pricedAvg_const_mul _ R,
    G.pricedAvg_const_mul _ R]
  ring

end Basic

/-! ### Covariance against a function constant on the rule's productions -/

section EqualWeights

variable (R : V)

section

open scoped Matrix
variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A row covariance with a function constant on the row vanishes, at a probability row. -/
lemma pricedCov_eq_zero_of_forall_eq (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    {f : G.Production R → ℝ} (hf : ∀ p q, f p = f q) (g : G.Production R → ℝ) :
    G.pricedCov Q R f g = 0 := by
  obtain ⟨p₀⟩ : Nonempty (G.Production R) := inferInstance
  have hfc : f = fun _ => f p₀ := funext fun p => hf p p₀
  rw [hfc, pricedCov, pricedAvg_const_mul, pricedAvg_const G Q R hQ]
  ring

end

end EqualWeights

end Skeleton

end PricedGrammars
