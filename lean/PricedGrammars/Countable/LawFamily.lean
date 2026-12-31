/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem

/-!
# Laws on a countable skeleton and the family of a law

A law on a countable skeleton is a proper row at every rule: a probability vector on the rule's
productions, zero entries allowed; strict positivity is a separate predicate. For a strictly
positive law `Q` and a vector `y ∈ (0, ∞)^V`, the *family of `Q`* at `y` is the shares
`sp^y_p = Q(p|R)·γ_y(p)/y(R)`, with `γ_y(p)` the production charge of `p` at `y`. This module
defines the law, its strict positivity, the law priced at a solved charge (the pricing output
read as a law), the family, and shows that the family at a positive charge is unnormalised
shares.

## Main definitions

* `CountableSkeleton.ProperLaw` — a law: a `PMF` on the productions of every rule.
* `CountableSkeleton.IsPositiveLaw` — strict positivity of a law on every production.
* `CountableSkeleton.IsSolvedCharge.pricedLaw` — the law priced at a solved charge: its rows are
  the pricing output.
* `CountableSkeleton.lawFamily` — the family `sp^y_p = Q(p|R)·γ_y(p)/y(R)` of a law at `y`.

## Main results

* `CountableSkeleton.isUnnormalizedShares_lawFamily` — at a positive charge, a strictly positive
  law and `y` finite and positive at every rule, the family is unnormalised shares.
* `CountableSkeleton.IsSolvedCharge.pricedLaw_productionLaw`,
  `CountableSkeleton.IsSolvedCharge.isPositiveLaw_pricedLaw` — the rows of the priced law are the
  pricing output; at unnormalised shares the priced law is strictly positive.
* `CountableSkeleton.ProperLaw.ext` — two laws with the same rows are equal.

## Modeling decisions

* **A law is read, never edited.** `ProperLaw` holds one probability vector per rule, given from
  outside or read off a pricing output; the only law built here is `IsSolvedCharge.pricedLaw`,
  whose rows are the pricing output at a solved charge (an output of the pricing), and no row is
  edited.
* **Proper rows with zero entries.** A law allows zero entries (a law on a face of the simplex);
  `IsPositiveLaw` is the strict positivity that the family of a law and the solved pairs assume,
  carried as a hypothesis where it is used.
* **The family with the profile normalisation.** The family divides by `y(R)` only, not by the
  production count, so that at a rule with finitely many productions the production count times it
  is the family point of a finite skeleton.
* **Total definition.** `lawFamily` is defined at every `y`; it is unnormalised shares under the
  hypotheses of `isUnnormalizedShares_lawFamily`.

## Scope

The expected charge of a law (its mean matrix and charge per node are `CountableSkeleton.meanMatrix`
and `CountableSkeleton.chargePerNode` at its rows), its finishing probabilities, the excess, the
read-offs and the read-off of the priced law are not defined here. Nothing is claimed about the
charged operator at the family (that `y` is a solved charge there, or that the pricing output there
is the law), nor about its share scale.

## Tags

countable skeleton, law, proper law, strictly positive law, family of a law, unnormalised shares
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A **law** on a countable skeleton: a proper row at every rule, i.e. a probability vector
`Q(·|R)` on the productions of `R` (zero entries allowed). -/
@[ext]
structure ProperLaw where
  /-- The row of the law at a rule: `productionLaw R p = Q(p|R)`. -/
  productionLaw : ∀ R, PMF (G.Production R)

variable {G}

/-- A law is **strictly positive** when every production has positive probability. -/
def IsPositiveLaw (Q : G.ProperLaw) : Prop := ∀ R (p : G.Production R), 0 < Q.productionLaw R p

/-- **The law priced at a solved charge** `x` at shares `m`: its row at `R` is the pricing output
`P_x(·|R)`, a probability row because `x` is finite, positive and fixed at every rule. -/
def IsSolvedCharge.pricedLaw {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) : G.ProperLaw where
  productionLaw R := G.pricingOutputPMF γ m x R (h.pos R) (h.ne_top R) (congrFun h.fixed R)

/-- The rows of the law priced at a solved charge are the pricing output. -/
@[simp]
theorem IsSolvedCharge.pricedLaw_productionLaw {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) (R : V)
    (p : G.Production R) : h.pricedLaw.productionLaw R p = G.pricingOutput γ m x R p := rfl

/-- **The law priced at a solved charge is strictly positive** at unnormalised shares. -/
theorem IsSolvedCharge.isPositiveLaw_pricedLaw {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x)
    (hm : G.IsUnnormalizedShares m) : IsPositiveLaw h.pricedLaw := fun R p => by
  rw [h.pricedLaw_productionLaw]
  exact pricingOutput_pos (hm R p).1 (h.pos R) h.ne_top

variable (G)

/-- **The family of a law** at `y`: the shares `sp^y_p = Q(p|R)·γ_y(p)/y(R)`, with
`γ_y(p) = γ(p) + Σ_S c_p(S)·y(S)` the production charge of `p` at `y`. The quotient is in `[0, ∞]`:
`0/0` and `a/∞` read `0`, and `a/0 = ∞` for `a > 0`. -/
def lawFamily (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (y : V → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q.productionLaw R p * G.prodCharge γ y p / y R

variable {G}

/-- Unfolding the family of a law. -/
theorem lawFamily_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (y : V → ℝ≥0∞)
    (R : V) (p : G.Production R) :
    G.lawFamily γ Q y R p = Q.productionLaw R p * G.prodCharge γ y p / y R := rfl

/-- **The family of a strictly positive law is unnormalised shares** at a positive charge and a
vector finite and positive at every rule. -/
theorem isUnnormalizedShares_lawFamily {γ : ∀ R, G.Production R → ℝ≥0} {Q : G.ProperLaw}
    {y : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ) (hQ : IsPositiveLaw Q) (hpos : ∀ R, 0 < y R)
    (hfin : ∀ R, y R ≠ ⊤) : G.IsUnnormalizedShares (G.lawFamily γ Q y) := by
  intro R p
  refine ⟨ENNReal.div_pos_iff.mpr ⟨mul_ne_zero (hQ R p).ne' (prodCharge_pos y (hγ R p)).ne',
    hfin R⟩, ?_⟩
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (prodCharge_ne_top γ hfin p)) (hpos R).ne'

end CountableSkeleton

end PricedGrammars

end
