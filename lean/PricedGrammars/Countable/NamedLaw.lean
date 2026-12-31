/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Countable.Finishing

/-!
# The named law of a weight table on a countable skeleton

A *weight table* `ω` gives every production of every rule a value in `[0, ∞]`; its *tree total*
`Z_ω(R) = Σ_τ Π_{u∈τ} ω(p_u)`, the sum over the finite derivations from `R` of the product of the
weights of their nodes, is the least solution `CountableSkeleton.extinctionVector ω` of the
table's tree system (`CountableSkeleton.tsum_derivMass`). Where `Z_ω` is finite and positive at
every rule, the *named law* of `ω` has the rows `Q_ω(p|R) = ω(p)·Π_S Z_ω(S)^{c_p(S)} / Z_ω(R)`: the
formula of the conditioned rows `CountableSkeleton.extinctionDualRows ω`. This module shows that the
masses of the named law telescope along a derivation to `Π_{u∈τ} ω(p_u) / Z_ω(R)`, so that the named
law finishes and its expected charge is the `ω`-weighted accumulated charge over the finite
derivations divided by the tree total. The geometric mixture of two laws and the escort of a law
are the named laws of their weight tables.

## Main definitions

* `CountableSkeleton.namedLaw` — the named law of a weight table whose tree total is finite and
  positive at every rule, a law with the rows `extinctionDualRows ω`.

## Main results

* `CountableSkeleton.derivMass_extinctionDualRows` — the mass of a derivation from `R` under the
  rows `Q_ω` is `Π_{u∈τ} ω(p_u) / Z_ω(R)`, when `Z_ω` is finite and positive at every rule.
* `CountableSkeleton.isFinishing_extinctionDualRows` — under the same hypothesis the rows `Q_ω`
  finish from every rule.
* `CountableSkeleton.expectedCharge_extinctionDualRows` — under the same hypothesis the
  expected charge of `Q_ω` at `R` is `Σ_τ Π_{u∈τ} ω(p_u)·Γ(τ) / Z_ω(R)`, `Γ(τ)` the accumulated
  charge; any charge.
* `CountableSkeleton.isPositiveLaw_namedLaw` — when `Z_ω` is finite and positive at every rule
  (the hypotheses that form the named law) and every weight is nonzero, the named law is strictly
  positive.

## Modeling decisions

* **One formula, no second definition.** The rows of the named law are
  `CountableSkeleton.extinctionDualRows ω`, read at a weight table rather than at a law: the tree
  total of `ω` is its least solution of the tree system, which is what that formula divides by.
  `CountableSkeleton.namedLaw` only packages the rows as a law under the hypothesis that makes them
  probability rows.
* **A named law is read, never installed.** It is a law named by a formula on the weights; no
  row of any pricing is changed by forming it.

## Scope

The hypothesis that the tree total is finite and positive at EVERY rule is used by every statement
on the named law; a named law on the rules where it is (and junk elsewhere) is not built. Nothing
here says when the tree total is finite; the geometric mixture
(`CountableSkeleton.extinctionVector_geometricMixtureWeights_ne_zero`,
`CountableSkeleton.extinctionVector_geometricMixtureWeights_ne_top`) and the escort
(`CountableSkeleton.extinctionVector_rpow_ne_zero`,
`CountableSkeleton.extinctionVector_rpow_ne_top`) supply it under their own hypotheses.

## Tags

countable skeleton, named law, weight table, tree total, derivation, finishing, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Masses of products and powers of row functions -/

/-- The mass of a derivation under the product of two row functions is the product of its
masses. -/
theorem derivMass_mul (P Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    G.derivMass (fun R p => P R p * Q R p) τ = G.derivMass P τ * G.derivMass Q τ := by
  induction τ with
  | node p ch ih =>
    simp only [derivMass_node, ih, Finset.prod_mul_distrib]
    ring

/-- The mass of a derivation under a nonnegative real power of a row function is the power of its
mass. -/
theorem derivMass_rpow (P : ∀ R, G.Production R → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) {R : V}
    (τ : G.Derivation R) : G.derivMass (fun R p => P R p ^ r) τ = G.derivMass P τ ^ r := by
  induction τ with
  | node p ch ih =>
    simp only [derivMass_node, ih, ENNReal.prod_rpow_of_nonneg hr,
      ENNReal.mul_rpow_of_nonneg _ _ hr]

/-- Under a row function with no zero entry every derivation has a nonzero mass. -/
theorem derivMass_ne_zero {P : ∀ R, G.Production R → ℝ≥0∞} (hP : ∀ R p, P R p ≠ 0) {R : V}
    (τ : G.Derivation R) : G.derivMass P τ ≠ 0 := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node]
    exact mul_ne_zero (hP _ p) (Finset.prod_ne_zero_iff.mpr fun S _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => ih S i)

/-- For a law every derivation has mass at most one. -/
theorem derivMass_le_one (Q : G.ProperLaw) {R : V} (τ : G.Derivation R) :
    G.derivMass Q.rows τ ≤ 1 :=
  (ENNReal.le_tsum τ).trans (tsum_derivMass_le_one Q R)

/-! ### The named law -/

/-- **The masses of the named law telescope**: when the tree total `Z_ω` is finite and positive at
every rule, the mass of a derivation `τ` from `R` under the rows `Q_ω` is
`Π_{u∈τ} ω(p_u) / Z_ω(R)`. -/
theorem derivMass_extinctionDualRows (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) {R : V}
    (τ : G.Derivation R) :
    G.derivMass (G.extinctionDualRows ω) τ = G.derivMass ω τ / G.extinctionVector ω R := by
  induction τ with
  | @node R p ch ih =>
    set q := G.extinctionVector ω with hq
    have hone : (∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) *
        ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun S _ => ?_
      rw [← mul_pow, ENNReal.mul_inv_cancel (h0 S) (htop S), one_pow]
    have hch : ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass (G.extinctionDualRows ω) (ch S i) =
        (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) *
          ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun S _ => ?_
      simp_rw [ih, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [derivMass_node, derivMass_node, hch, extinctionDualRows_apply, Finsupp.prod,
      div_eq_mul_inv, div_eq_mul_inv]
    calc ω R p * (∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) * (q R)⁻¹ *
          ((∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) *
            ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S) =
        ω R p * (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) * (q R)⁻¹ *
          ((∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) *
            ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S) := by ring
      _ = _ := by rw [hone, mul_one]

/-- The masses of the derivations from `R` under the rows of the named law, as a series, sum to one
(the tree total of the weights divided by itself) when that tree total is finite and positive at
every rule. -/
theorem tsum_derivMass_extinctionDualRows (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass (G.extinctionDualRows ω) τ = 1 := by
  simp_rw [derivMass_extinctionDualRows ω h0 htop, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_derivMass, ENNReal.mul_inv_cancel (h0 R) (htop R)]

/-- **The named law finishes**: when the tree total of the weights is finite and positive at every
rule, the finishing probabilities of the rows `Q_ω` are `1` at every rule. -/
theorem isFinishing_extinctionDualRows (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) :
    G.IsFinishing (G.extinctionDualRows ω) := by
  funext R
  rw [← tsum_derivMass, tsum_derivMass_extinctionDualRows ω h0 htop, Pi.one_apply]

variable (G) in
/-- **The named law of a weight table** `ω` whose tree total `Z_ω` is finite and positive at every
rule: the law with the rows `Q_ω(p|R) = ω(p)·Π_S Z_ω(S)^{c_p(S)} / Z_ω(R)`. -/
def namedLaw (ω : ∀ R, G.Production R → ℝ≥0∞) (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) : G.ProperLaw where
  productionLaw R := ⟨G.extinctionDualRows ω R, ENNReal.summable.hasSum_iff.mpr
    (tsum_extinctionDualRows (h0 R) (htop R))⟩

/-- The rows of the named law are the conditioned rows of the weights. Here the tree total of the
weights `ω` is finite and positive at every rule. -/
@[simp]
theorem namedLaw_rows (ω : ∀ R, G.Production R → ℝ≥0∞) (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) :
    (G.namedLaw ω h0 htop).rows = G.extinctionDualRows ω := rfl

/-- **The named law of nonzero weights is strictly positive**, the tree total being finite and
positive at every rule. -/
theorem isPositiveLaw_namedLaw (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤)
    (hω : ∀ R p, ω R p ≠ 0) : IsPositiveLaw (G.namedLaw ω h0 htop) := by
  intro R p
  change 0 < G.extinctionDualRows ω R p
  rw [extinctionDualRows_apply, Finsupp.prod]
  refine ENNReal.div_pos_iff.mpr ⟨mul_ne_zero (hω R p) ?_, htop R⟩
  exact Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (h0 S)

/-- **The expected charge of the named law**: when the tree total of the weights is finite and
positive at every rule, the expected charge of the rows `Q_ω` at `R` is the `ω`-weighted
accumulated charge over the finite derivations from `R` divided by the tree total; any charge. -/
theorem expectedCharge_extinctionDualRows (γ : ∀ R, G.Production R → ℝ≥0)
    (ω : ∀ R, G.Production R → ℝ≥0∞) (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) (R : V) :
    G.expectedCharge γ (G.extinctionDualRows ω) R =
      (∑' τ : G.Derivation R, G.derivMass ω τ * τ.accumulatedCharge γ) /
        G.extinctionVector ω R := by
  have hfin := congrFun (isFinishing_extinctionDualRows ω h0 htop) R
  rw [← namedLaw_rows ω h0 htop] at hfin ⊢
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ _ hfin, namedLaw_rows]
  simp_rw [derivMass_extinctionDualRows ω h0 htop, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun τ => by ring

end CountableSkeleton

end PricedGrammars

end
