/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Countable.Finishing

/-!
# Comparing the masses of finite derivations under two row functions

On a countable skeleton, let `h` be a vector of values in `[0, ∞]` and let two row functions `Q`
and `Q'` satisfy, production by production, `Q(p|R)·Π_S h(S)^{c_p(S)} ≤ h(R)·Q'(p|R)`. Then every
finite derivation `τ` from `R` has `Q`-mass at most `h(R)` times its `Q'`-mass: the factors `h`
telescope along the derivation, and a terminal production carries the empty product. Summed against
the accumulated charge, the `Q`-expected charge carried by the finite derivations alone is at most
`h(R)` times the expected charge of `Q'` whenever the tree total of `Q'` is at most one. This
bounds the part of an expected charge carried by finite derivations even where infinite derivations
carry an infinite expected charge.

## Main results

* `CountableSkeleton.derivMass_le_mul_derivMass` — `derivMass Q τ ≤ h(R)·derivMass Q' τ` under the
  production-wise comparison; any row functions, any `h`.
* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_le_mul` — then
  `Σ_τ derivMass Q τ · Γ(τ) ≤ h(R)·Γ̄^γ_{Q'}(R)` over the finite derivations from `R`, for every
  charge `γ`, when the tree total of `Q'` is at most one.

## Modeling decisions

* The comparison is an inequality between row functions, not a construction of new rows: `Q'` is
  any row function satisfying it (for instance the rows `Q(p|R)·Π_S h(S)^{c_p(S)}/h(R)` of a
  positive finite `h`, which give equality).
* The sum over derivations is the sum over finite derivations
  (`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_le`); an infinite derivation is not an
  object here.

## Scope

* Only an upper bound is given; no equality and no lower bound is stated.

## Tags

countable skeleton, derivation, mass, comparison, expected charge, finite derivations
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Mass comparison along a derivation**: if `Q(p|R)·Π_S h(S)^{c_p(S)} ≤ h(R)·Q'(p|R)` at every
production, every finite derivation from `R` has `Q`-mass at most `h(R)` times its `Q'`-mass. -/
theorem derivMass_le_mul_derivMass {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {h : V → ℝ≥0∞}
    (hQ : ∀ R (p : G.Production R),
      Q R p * (G.mult R p).prod (fun S k => h S ^ k) ≤ h R * Q' R p)
    {R : V} (τ : G.Derivation R) : G.derivMass Q τ ≤ h R * G.derivMass Q' τ := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node, derivMass_node]
    calc Q R p * ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q (ch S i)
        ≤ Q R p * ∏ S ∈ (G.mult R p).support, ∏ i, h S * G.derivMass Q' (ch S i) := by
          gcongr with S _ i
          exact ih S i
      _ = (Q R p * (G.mult R p).prod (fun S k => h S ^ k)) *
            ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q' (ch S i) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finsupp.prod]
          ring
      _ ≤ (h R * Q' R p) * ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q' (ch S i) := by
          exact mul_le_mul' (hQ R p) le_rfl
      _ = h R * (Q' R p * ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q' (ch S i)) := by
          ring

/-- **The expected charge carried by finite derivations, bounded by a comparison**: under the
production-wise comparison with factors `h`, and when the tree total of `Q'` is at most one,
`Σ_τ derivMass Q τ · Γ(τ) ≤ h(R)·Γ̄^γ_{Q'}(R)`, the sum over the finite derivations from `R`. -/
theorem tsum_derivMass_mul_accumulatedCharge_le_mul (γ : ∀ R, G.Production R → ℝ≥0)
    {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {h : V → ℝ≥0∞}
    (hQ : ∀ R (p : G.Production R),
      Q R p * (G.mult R p).prod (fun S k => h S ^ k) ≤ h R * Q' R p)
    (hq : G.extinctionVector Q' ≤ 1) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ ≤
      h R * G.expectedCharge γ Q' R := by
  calc ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ
      ≤ ∑' τ : G.Derivation R, h R * (G.derivMass Q' τ * τ.accumulatedCharge γ) :=
        ENNReal.tsum_le_tsum fun τ => by
          rw [← mul_assoc]
          exact mul_le_mul' (derivMass_le_mul_derivMass hQ τ) le_rfl
    _ = h R * ∑' τ : G.Derivation R, G.derivMass Q' τ * τ.accumulatedCharge γ :=
        ENNReal.tsum_mul_left
    _ ≤ h R * G.expectedCharge γ Q' R :=
        mul_le_mul' le_rfl (tsum_derivMass_mul_accumulatedCharge_le γ hq R)

end CountableSkeleton

end PricedGrammars
