/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedCoherence

/-!
# Mean-shape operators on states at a general charge and general shares

At a share vector the charged operator `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` (the
`Skeleton.chargedPhiAtShares`) is one member of a family of weighted means of the production charges
`γ_x(p) = γ_p + Σ_S c_p(S)·x(S)` (the `Skeleton.prodCharge`). A *shape* `φ` reweights each
production charge by `φ(γ_x)`, and the *mean-shape operator* returns the resulting mean of the
production charges. The power shapes `φ(u) = u^r` form the *rung* axis; at a positive charge, a
share vector and a nonnegative state `r = −1` is the charged operator
(`Skeleton.rungOp_neg_one_eq_chargedPhiAtShares`). This file names these operators as operations on
states, the share vector a rung operator induces at a state, and the coherence predicate for a pair
of a state and a proper assignment. They are comparison objects for the charged operator: no
probability family is built from them.

## Main definitions

* `Skeleton.meanShapeOp` — `Φ^φ_{γ,m}(x)(R) = Σ_p m_p·γ_x(p)·φ(γ_x(p)) / Σ_p m_p·φ(γ_x(p))`.
* `Skeleton.rungOp` — the rung-`r` operator, the mean-shape operator at `φ(u) = u^r`.
* `Skeleton.rungShares` — the share vector
  `m^r_p = n_R·m_p·γ_x(p)^{r+1} / Σ_q m_q·γ_x(q)^{r+1}` read at a state.
* `Skeleton.IsCoherentPair` — `Q` is proper at every rule and
  `Σ_p Q(p|R)·γ_x(p) = x(R)` there.

## Main results

Only definitional lemmas: unfolding equations (`meanShapeOp_apply`, `rungOp_apply`,
`rungShares_apply`), and the
implication `IsChargedCoherent.isCoherentPair` from `Skeleton.IsChargedCoherent` to
`IsCoherentPair`.

## Modeling decisions

* **The charge and the shares are separate arguments.** Every object takes a charge `γ` and a
  multiplier family `m` on productions; the skeleton's `cost` field is never read. The unweighted
  mean-shape operator `Σ_p γ_x(p)·φ(γ_x(p)) / Σ_p φ(γ_x(p))` is the instance `m ≡ 1`; general `m`
  is kept so that the family contains the charged operator at every share vector (at `φ(u) =
  u⁻¹` and share-normalized `m` with nonvanishing production charges the numerator is `n_R`; that
  identification is a theorem, not proved here).
* **Shapes on the real line.** A shape is `φ : ℝ → ℝ`; the intended shapes map `(0, ∞)` to
  `(0, ∞)`, and no positivity is imposed by the type. Values of `φ` off the positive reals are
  whatever the function says.
* **Real powers.** The rung shape is `u ↦ u ^ r` with Lean's real power `Real.rpow`, so `r` is any
  real number. JUNK VALUES of the power at nonpositive bases: `0 ^ r = 0` for `r ≠ 0`,
  `0 ^ 0 = 1`, and at a negative base `Real.rpow` returns a value built from `cos (r·π)`; the
  intended reading has positive production charges, where none of this arises.
* **Division.** JUNK VALUE `0` of `meanShapeOp` wherever `Σ_p m_p·φ(γ_x(p)) = 0`, by Lean's
  `a / 0 = 0`; likewise `rungShares` is `0` at every production of
  a rule where `Σ_q m_q·γ_x(q)^{r+1} = 0`.
* **Coherence without sign conditions on the state.** `IsCoherentPair γ x Q` asks only that
  `Q` be nonnegative, sum to one at every rule, and reproduce `x` as its expectation of the
  production charge there; it says nothing about the sign of `x`. The
  `IsChargedCoherent γ Q x` is this predicate plus `x ≥ 0`.
* **Pricing coordinates.** The assignment `Q` in a coherent pair is an argument, never constructed
  here; the only object produced from a state is a share vector.

## Scope

Objects only. Nothing here proves that a fixed point of a mean-shape operator exists, is
coherent or prices a subcritical assignment, that the rung operators are monotone or bounded in
the state, that a rung operator agrees with the charged operator at its rung shares, or that
the rung shares are positive. No probability row, escort law or tilt is formed.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Mean-shape operators -/

/-- **The mean-shape operator** at charge `γ`, shares `m` and shape `φ`:
`Φ^φ_{γ,m}(x)(R) = Σ_p m_p·γ_x(p)·φ(γ_x(p)) / Σ_p m_p·φ(γ_x(p))`, the
`m·φ(γ_x)`-weighted mean of the production charges of `R`. JUNK VALUE `0` wherever the
denominator vanishes. -/
noncomputable def meanShapeOp (γ m : ∀ R, G.Production R → ℝ) (φ : ℝ → ℝ) (x : V → ℝ) (R : V) : ℝ :=
  (∑ p : G.Production R, m R p * G.prodCharge γ x p * φ (G.prodCharge γ x p)) /
    ∑ p : G.Production R, m R p * φ (G.prodCharge γ x p)

/-- Unfolding equation of the mean-shape operator. -/
lemma meanShapeOp_apply (γ m : ∀ R, G.Production R → ℝ) (φ : ℝ → ℝ) (x : V → ℝ) (R : V) :
    G.meanShapeOp γ m φ x R =
      (∑ p : G.Production R, m R p * G.prodCharge γ x p * φ (G.prodCharge γ x p)) /
        ∑ p : G.Production R, m R p * φ (G.prodCharge γ x p) :=
  rfl

/-- **The rung-`r` operator**: the mean-shape operator at the power shape `φ(u) = u ^ r`,
`Σ_p m_p·γ_x(p)^{r+1} / Σ_p m_p·γ_x(p)^r` at positive production charges. At a positive charge, a
share vector and a nonnegative state the charged operator is `r = −1`
(`Skeleton.rungOp_neg_one_eq_chargedPhiAtShares`). Inherits the junk values of `meanShapeOp` and of
the real power at nonpositive bases. -/
noncomputable def rungOp (γ m : ∀ R, G.Production R → ℝ) (r : ℝ) (x : V → ℝ) : V → ℝ :=
  G.meanShapeOp γ m (fun u => u ^ r) x

/-- Unfolding equation of the rung operator. -/
lemma rungOp_apply (γ m : ∀ R, G.Production R → ℝ) (r : ℝ) (x : V → ℝ) (R : V) :
    G.rungOp γ m r x R =
      (∑ p : G.Production R, m R p * G.prodCharge γ x p * G.prodCharge γ x p ^ r) /
        ∑ p : G.Production R, m R p * G.prodCharge γ x p ^ r :=
  rfl

/-! ### The share vector of a rung -/

/-- **The rung shares** at a state `x`:
`m^r_p = n_R·m_p·γ_x(p)^{r+1} / Σ_q m_q·γ_x(q)^{r+1}`, the share vector at which
the charged operator is compared with the rung-`r` operator. At `r = −1` and positive production
charges it is `n_R·m_p / Σ_q m_q`. JUNK VALUE: `0` at every production of a rule whose denominator
vanishes. -/
noncomputable def rungShares (γ m : ∀ R, G.Production R → ℝ) (r : ℝ) (x : V → ℝ) :
    ∀ R, G.Production R → ℝ :=
  fun R p => (G.n R : ℝ) * (m R p * G.prodCharge γ x p ^ (r + 1)) /
    ∑ q : G.Production R, m R q * G.prodCharge γ x q ^ (r + 1)

/-- Unfolding equation of the rung shares. -/
lemma rungShares_apply (γ m : ∀ R, G.Production R → ℝ) (r : ℝ) (x : V → ℝ) (R : V) (p : G.Production
    R) :
    G.rungShares γ m r x R p = (G.n R : ℝ) * (m R p * G.prodCharge γ x p ^ (r + 1)) /
      ∑ q : G.Production R, m R q * G.prodCharge γ x q ^ (r + 1) :=
  rfl

/-! ### Coherent pairs -/

/-- **Coherent pair**: the assignment `Q` is proper (nonnegative, summing to one at every rule) and
its expectation of the production charge `γ_x`, at the charge `γ` and the state `x`, is `x(R)` at
every rule `R`. No condition is placed on the sign of `x`. -/
structure IsCoherentPair (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) (Q : ∀ R, G.Production R → ℝ) :
    Prop where
  /-- The assignment is nonnegative. -/
  nonneg : ∀ R (p : G.Production R), 0 ≤ Q R p
  /-- The assignment sums to one at every rule. -/
  normalized : ∀ R, ∑ p : G.Production R, Q R p = 1
  /-- The assignment's expectation of the production charge is the state at every rule. -/
  expect : ∀ R, G.pricedAvg Q R (fun p => G.prodCharge γ x p) = x R

variable {G}

/-- A charged-coherent pair is a coherent pair. -/
lemma IsChargedCoherent.isCoherentPair {γ Q : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    (h : G.IsChargedCoherent γ Q x) : G.IsCoherentPair γ x Q :=
  ⟨h.prob_nonneg, h.normalized, h.expect_prodCharge⟩

end Skeleton

end PricedGrammars
