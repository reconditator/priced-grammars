/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence

/-!
# The geometric mixture of two row assignments

Two row assignments `P` and `Q` on one skeleton (in the intended reading, two pricing outputs)
and an order `α` name three objects: the *mixture weights* `ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}`, a
weighted grammar on the same skeleton; the *geometric mixture* from a start `s`, the mass
`μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(s)` of a derivation `τ`, with `Z^{(α)}` the two-law powered
sums `twoLawPoweredSum`; and its *rows* `Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R)`,
the named law of the mixture weights through the same powered sums. This file
defines the three objects and proves their definitional lemmas only.

## Main definitions

* `Skeleton.geometricMixtureWeights` — `ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}`, and `0` where
  `P(p|R) ≤ 0`.
* `Skeleton.geometricMixtureLaw` — `μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(s)` on the
  derivations from `s`, and numerator `0` where `P(τ) ≤ 0`.
* `Skeleton.geometricMixtureRows` — `Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R)`.

## Main results

Definitional lemmas only:

* `Skeleton.geometricMixtureWeights_apply`, `Skeleton.geometricMixtureLaw_apply`,
  `Skeleton.geometricMixtureRows_apply` — unfolding.
* `Skeleton.geometricMixtureWeights_of_not_pos` — the weight vanishes off the productions
  of positive `P`-row, at every order.
* `Skeleton.toReal_twoLawFactor_eq_geometricMixtureWeights` — at a nonnegative `Q`-row the
  weight is the real value of the two-law production factor `Skeleton.twoLawFactor` of
  `TwoLawDivergence`.
* `Skeleton.geometricMixtureWeights_nonneg`, `Skeleton.geometricMixtureLaw_nonneg` —
  nonnegativity, at a nonnegative `Q` (for the law: `Q` nonnegative on every production).
* `Skeleton.geometricMixtureWeights_one` — at `α = 1` and a nonnegative `P` the weights
  are `P`.
* `Skeleton.geometricMixtureWeights_zero` — at `α = 0` the weights are `Q` on the
  productions of positive `P`-row (`0` elsewhere).

## Modeling decisions

* **Row assignments, not priced grammars.** As in
  `PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence`,
  every object takes production functions `P`, `Q`, so one object serves the outputs of priced
  grammars at any charges and share vectors, the drawn rows of cut pricings and the outputs of
  pricings on a mask. The three objects are formulas on two given rows and on whole derivations:
  no row of either input is edited, and nothing here is installed. What a pricing may install
  is a share vector whose pricing output is a given proper row assignment; this file does not
  form one.
* **The convention `0^α = 0`.** The weight of a production with `P(p|R) ≤ 0` and the numerator of a
  derivation with `P(τ) ≤ 0` are `0` by an explicit indicator, at every order, so they vanish on
  everything `P` does not use (`0^0` is never read as `1`). This is the indicator of the
  `twoLawFactor` and `twoLawPoweredSum`.
* **Real powers.** The weights and the law's numerator are real `Real.rpow` powers of the real
  rows and derivation probabilities; at a nonnegative `Q`-row the weight agrees with the
  `[0, ∞]`-valued factor `twoLawFactor` read in `ℝ`.
* **Normaliser read in `ℝ`.** `Z^{(α)} = twoLawPoweredSum P Q α` is `[0, ∞]`-valued and enters the
  law and the rows through `ENNReal.toReal`. JUNK VALUE: where `Z^{(α)}(s) = ∞` (or
  `Z^{(α)}(R) = ∞`) the real value is `0`, and the law (respectively the row) is `0` by Lean's
  division by zero; the same happens where the powered sum is `0`. The rows also read `0` for any
  factor `Z^{(α)}(S) = ∞` with `c_p(S) > 0`.
* **Any order.** The order `α` is any real: the objects are defined at every `α`, and the
  statements about them that hold only on `[0, 1]` are not made here.

## Scope

Definitions and definitional lemmas only. Nothing here proves that `0 < Z^{(α)}(R) ≤ 1`, that the
rows are nonnegative, proper or positive, that they equal `namedRows` of the mixture weights,
that they generate the geometric mixture (the product of the rows along a derivation is
`μ_α(τ)`), that the mixture sums to one or is subcritical, what the law reduces to at `α = 0` or
`α = 1`, that a share vector prices to the rows, or that the rows differ from the row-wise
normalised geometric mean. Under hypotheses on `P`, `Q` and the order, several of these are
proved in `PricedGrammars.Pricing.GeometricMixtureRows` (properness, the generation of the
mixture, its total mass, subcriticality, the ends of the order range, the share vector) and
`PricedGrammars.Pricing.GeometricMixtureBeyondUnit` (orders outside `[0, 1]`).

## Tags

geometric mixture, two-law powered sum, named rows, weighted grammar
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The mixture weights of order `α`** of two row assignments: the weighted grammar
`ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}` on the skeleton of `G`, with `0` where `P(p|R) ≤ 0` (the convention
`0^α = 0`, so the weights vanish on every production `P` does not use). A formula on two given rows;
neither is edited. At `Q(p|R) = 0` and `α > 1` the power `Q(p|R)^{1−α}` is the junk value `0`. -/
noncomputable def geometricMixtureWeights (P Q : G.ProdFun) (α : ℝ) : G.ProdFun :=
  fun R p => if 0 < P R p then P R p ^ α * Q R p ^ (1 - α) else 0

/-- **The geometric mixture from `s`**: the mass `μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(s)` of a
derivation `τ` from `s`, with `Z^{(α)} = twoLawPoweredSum P Q α` read in `ℝ`, and numerator `0`
where `P(τ) ≤ 0`. A law named by a formula on whole derivations. JUNK VALUE: `0` wherever
`Z^{(α)}(s)` is `0` or `∞`, and at `Q(τ) = 0` with `α > 1`, where the power `Q(τ)^{1−α}` is `0`. -/
noncomputable def geometricMixtureLaw (P Q : G.ProdFun) (α : ℝ) (s : V) :
    G.Derivation s → ℝ :=
  fun τ => (if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0) /
    (G.twoLawPoweredSum P Q α s).toReal

/-- **The rows of the geometric mixture**: `Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R)`,
the mixture weights `geometricMixtureWeights` normalised by the two-law powered sums
`Z^{(α)} = twoLawPoweredSum P Q α` read in `ℝ`. These rows are a reading of the two inputs: what a
pricing may install is a share vector that prices to them. JUNK VALUE: `0` at a rule `R` with
`Z^{(α)}(R)` equal to `0` or `∞`, and `0` where some `Z^{(α)}(S) = ∞` with `c_p(S) > 0`. -/
noncomputable def geometricMixtureRows (P Q : G.ProdFun) (α : ℝ) : G.ProdFun :=
  fun R p => G.geometricMixtureWeights P Q α R p *
    (∏ S, (G.twoLawPoweredSum P Q α S).toReal ^ G.mult R p S) /
      (G.twoLawPoweredSum P Q α R).toReal

/-- Unfolding the mixture weights. -/
theorem geometricMixtureWeights_apply (P Q : G.ProdFun) (α : ℝ) (R : V) (p : G.Production R) :
    G.geometricMixtureWeights P Q α R p
      = if 0 < P R p then P R p ^ α * Q R p ^ (1 - α) else 0 := rfl

/-- Unfolding the geometric mixture. -/
theorem geometricMixtureLaw_apply (P Q : G.ProdFun) (α : ℝ) (s : V) (τ : G.Derivation s) :
    G.geometricMixtureLaw P Q α s τ
      = (if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0) /
          (G.twoLawPoweredSum P Q α s).toReal := rfl

/-- Unfolding the rows of the geometric mixture. -/
theorem geometricMixtureRows_apply (P Q : G.ProdFun) (α : ℝ) (R : V) (p : G.Production R) :
    G.geometricMixtureRows P Q α R p
      = G.geometricMixtureWeights P Q α R p *
          (∏ S, (G.twoLawPoweredSum P Q α S).toReal ^ G.mult R p S) /
            (G.twoLawPoweredSum P Q α R).toReal := rfl

variable {G}

/-- The mixture weight vanishes off the productions of positive `P`-row, at every order. -/
theorem geometricMixtureWeights_of_not_pos {P : G.ProdFun} (Q : G.ProdFun) (α : ℝ) {R : V}
    {p : G.Production R} (hP : ¬0 < P R p) : G.geometricMixtureWeights P Q α R p = 0 := by
  rw [geometricMixtureWeights_apply, if_neg hP]

/-- **The mixture weight is the two-law production factor read in `ℝ`** at a nonnegative
`Q`-row. -/
theorem toReal_twoLawFactor_eq_geometricMixtureWeights (P : G.ProdFun) {Q : G.ProdFun}
    (α : ℝ) {R : V} {p : G.Production R} (hQ : 0 ≤ Q R p) :
    (G.twoLawFactor P Q α R p).toReal = G.geometricMixtureWeights P Q α R p := by
  rw [twoLawFactor_eq, geometricMixtureWeights_apply]
  split_ifs with hP
  · rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hP.le, ENNReal.toReal_ofReal hQ]
  · rfl

/-- The mixture weight is nonnegative at a nonnegative `Q`-row. -/
theorem geometricMixtureWeights_nonneg (P : G.ProdFun) {Q : G.ProdFun} (α : ℝ) {R : V}
    {p : G.Production R} (hQ : 0 ≤ Q R p) : 0 ≤ G.geometricMixtureWeights P Q α R p := by
  rw [← toReal_twoLawFactor_eq_geometricMixtureWeights P α hQ]
  exact ENNReal.toReal_nonneg

/-- **At order one the mixture weights are `P`**, for a nonnegative `P`. -/
theorem geometricMixtureWeights_one {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (Q : G.ProdFun) :
    G.geometricMixtureWeights P Q 1 = P := by
  funext R p
  rw [geometricMixtureWeights_apply]
  split_ifs with h
  · simp
  · exact (hP R p).antisymm (not_lt.mp h)

/-- **At order zero the mixture weights are `Q`** on the productions of positive `P`-row, and
`0` elsewhere. -/
theorem geometricMixtureWeights_zero (P Q : G.ProdFun) :
    G.geometricMixtureWeights P Q 0 = fun R p => if 0 < P R p then Q R p else 0 := by
  funext R p
  simp [geometricMixtureWeights_apply]

/-- The geometric mixture is nonnegative when `Q` is nonnegative on every production. -/
theorem geometricMixtureLaw_nonneg (P : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (α : ℝ) (s : V) (τ : G.Derivation s) :
    0 ≤ G.geometricMixtureLaw P Q α s τ := by
  rw [geometricMixtureLaw_apply]
  refine div_nonneg ?_ ENNReal.toReal_nonneg
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.le _)
      (Real.rpow_nonneg (Derivation.prob_nonneg hQ τ) _)
  · exact le_rfl

end Skeleton

end PricedGrammars
