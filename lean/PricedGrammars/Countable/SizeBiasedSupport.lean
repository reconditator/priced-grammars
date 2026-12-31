/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw

/-!
# The size-biased row of a harmonic function has no productive support

For a harmonic function `𝔥` of the mean matrix of a law `Q`, the size-biased row at a rule `R` is
`Q^sb_𝔥(p|R) = Q(p|R)·Σ_S c_p(S)𝔥(S)/𝔥(R)`. A production of positive size-biased mass references a
rule with `𝔥 > 0`. So no finite derivation from a rule with `𝔥 > 0` uses only productions of
positive size-biased mass, and the size-biased rows finish with probability `0` from every such
rule.

## Main results

* `CountableSkeleton.exists_ne_zero_of_sizeBiased_ne_zero` — a production of positive mass
  references a rule where `𝔥` is not zero; any row function, any `𝔥`.
* `CountableSkeleton.derivMass_sizeBiased_eq_zero` — every finite derivation from a rule where `𝔥`
  is not zero has mass `0`.
* `CountableSkeleton.extinctionVector_sizeBiased_eq_zero` — the finishing probability there is `0`.

## Modeling decisions

* The rows are written out, `Q R p * (Σ_S c_p(S)·𝔥(S)) / 𝔥(R)`, in `[0, ∞]`; at a rule with
  `𝔥(R) = 0` where the numerator vanishes too, as it does for a harmonic `𝔥`, the formula reads
  `0/0 = 0`.

## Scope

* Nothing is asked of `𝔥` or of the rows; that the row sums to one where `𝔥(R)` is finite and
  positive asks a harmonic `𝔥` (`CountableSkeleton.tsum_sizeBiased_eq_one`).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- A production of positive size-biased mass references a rule where `𝔥` is not zero. -/
theorem exists_ne_zero_of_sizeBiased_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞} {𝔥 : V → ℝ≥0∞}
    {R : V} {p : G.Production R}
    (h : Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R ≠ 0) :
    ∃ S, G.mult R p S ≠ 0 ∧ 𝔥 S ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ?_
  rw [Finset.sum_eq_zero fun S hS => by rw [hn S (Finsupp.mem_support_iff.1 hS), mul_zero],
    mul_zero, ENNReal.zero_div]

/-- **No finite derivation uses only productions of positive size-biased mass**: from a rule where
`𝔥` is not zero every finite derivation has mass `0` under the size-biased rows. -/
theorem derivMass_sizeBiased_eq_zero (Q : ∀ R, G.Production R → ℝ≥0∞) (𝔥 : V → ℝ≥0∞) {R : V}
    (hR : 𝔥 R ≠ 0) (τ : G.Derivation R) :
    G.derivMass (fun R p => Q R p * (∑ S ∈ (G.mult R p).support,
      (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R) τ = 0 := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node]
    by_cases hp : Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R = 0
    · exact mul_eq_zero_of_left hp _
    · obtain ⟨S, hS, hS0⟩ := exists_ne_zero_of_sizeBiased_ne_zero hp
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hS) ?_)
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hS⟩) (ih S _ hS0)

/-- **The size-biased rows never finish** from a rule where `𝔥` is not zero. -/
theorem extinctionVector_sizeBiased_eq_zero (Q : ∀ R, G.Production R → ℝ≥0∞) (𝔥 : V → ℝ≥0∞)
    {R : V} (hR : 𝔥 R ≠ 0) :
    G.extinctionVector (fun R p => Q R p * (∑ S ∈ (G.mult R p).support,
      (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R) R = 0 := by
  rw [← tsum_derivMass]
  exact ENNReal.tsum_eq_zero.2 fun τ => derivMass_sizeBiased_eq_zero Q 𝔥 hR τ

end CountableSkeleton

end PricedGrammars
