/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The solved charge minus the expected charge, on skeletons that need not be productive

On a productive skeleton, at a share profile and a solved charge `x` finite at every rule, the
harmonic part at `x` is `x` minus the expected charge of the pricing output at `x`
(`CountableSkeleton.IsSolvedCharge.expectedCharge_add_harmonicPart`). This module treats the
difference itself on skeletons that need not be productive: it records what the pricing output, its
expected charge and the harmonic part return at a rule that is not productive, and shows that the
difference is upper semicomputable, as a family in the parameter and the rule, on a computable
presentation under a charge floor at unnormalised shares of share scale at most one.

## Main results

* `CountableSkeleton.prodCharge_eq_top_of_not_isProductive`,
  `CountableSkeleton.pricingOutput_eq_zero_of_not_isProductive`,
  `CountableSkeleton.expectedCharge_pricingOutput_eq_zero_of_not_isProductive`,
  `CountableSkeleton.harmonicPart_eq_zero_of_not_isProductive`: at any vector that is `∞` at every
  rule that is not productive, and at any charge and shares, at a rule that is not productive every
  production has production charge `∞`, the pricing output is the zero row, and its expected charge
  and the harmonic part are `0`.
* `ComputablePresentation.isUpperSemicomputable_chargedLfp_sub_expectedCharge`: at a charge and
  shares that are computable rows, under a charge floor in every skeleton of the family, at
  unnormalised shares of share scale at most one, the solved charge minus the expected charge of the
  pricing output at the solved charge is upper semicomputable; the skeletons need not be productive.

## Modeling decisions

* The difference is taken in `[0, ∞]` with truncated subtraction. At a rule that is not
  productive it is `∞ - 0 = ∞`, while the harmonic part, an infimum that includes the first
  application of the mean matrix, is `0` there.
* The hypothesis "the vector is `∞` at every rule that is not productive" holds for the least fixed
  point under a charge floor at unnormalised shares of share scale at most one
  (`CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`).

## Scope

* The statement is about the difference, not about the harmonic part: the two are identified
  only where `CountableSkeleton.expectedCharge_add_harmonicPart` applies, on productive
  skeletons at a share profile. The harmonic part itself, at share scale at most one on productive
  skeletons, is `PricedGrammars.Countable.HarmonicPartBelowShareScaleOne`. On a skeleton with a rule
  that is not productive the harmonic part is read here at the rules that are not productive only,
  where it is `0`.
* Neither the charge floor nor the share scale at most one can be dropped
  (`PricedGrammars.Witness.CountableGapHaltingWitness`).

## Tags

countable skeleton, computable presentation, solved charge, expected charge, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### What the pricing output returns at a rule that is not productive -/

/-- At a vector that is `∞` at every rule that is not productive, the production charge of
every production of a rule that is not productive is `∞`. -/
theorem prodCharge_eq_top_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤) {R : V} (hR : ¬ G.IsProductive R)
    (p : G.Production R) : G.prodCharge γ x p = ⊤ := by
  have hex : ∃ S, G.mult R p S ≠ 0 ∧ ¬ G.IsProductive S := by
    by_contra hno
    exact hR (IsProductive.step p fun S hS ↦ by_contra fun hSn ↦ hno ⟨S, hS, hSn⟩)
  obtain ⟨S, hS, hSn⟩ := hex
  refine top_le_iff.1 (le_trans ?_ (le_add_self.trans_eq (prodCharge_eq_tsum γ x p).symm))
  refine le_trans ?_ (ENNReal.le_tsum S)
  rw [hx S hSn, ENNReal.mul_top (by exact_mod_cast hS)]

/-- At a vector that is `∞` at every rule that is not productive, the pricing output is the zero
row at every rule that is not productive. -/
theorem pricingOutput_eq_zero_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤) {R : V}
    (hR : ¬ G.IsProductive R) (p : G.Production R) : G.pricingOutput γ m x R p = 0 := by
  rw [pricingOutput_apply, prodCharge_eq_top_of_not_isProductive γ hx hR, ENNReal.div_top]

/-- At a vector that is `∞` at every rule that is not productive, the expected charge of the
pricing output is `0` at every rule that is not productive. -/
theorem expectedCharge_pricingOutput_eq_zero_of_not_isProductive
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤) {R : V} (hR : ¬ G.IsProductive R) :
    G.expectedCharge γ (G.pricingOutput γ m x) R = 0 := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  simp [pricingOutput_eq_zero_of_not_isProductive γ m hx hR]

/-- At a vector that is `∞` at every rule that is not productive, the harmonic part is `0` at
every rule that is not productive. -/
theorem harmonicPart_eq_zero_of_not_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤) {R : V}
    (hR : ¬ G.IsProductive R) : G.harmonicPart γ m x R = 0 := by
  rw [harmonicPart_apply]
  refine le_antisymm (iInf_le_of_le 1 ?_) bot_le
  rw [pow_one, NonnegKernel.smul_apply]
  simp [meanMatrix_apply, pricingOutput_eq_zero_of_not_isProductive γ m hx hR]

/-! ### The solved charge minus the expected charge is upper semicomputable -/

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **The solved charge minus the expected charge of the pricing output is upper semicomputable**,
uniformly in the parameter and the rule, on a computable presentation, at a charge and shares
that are computable rows, with a charge floor and unnormalised shares of share scale at most one
at every rule in every skeleton of the family. The skeletons need not be productive: at a rule
that is not productive the solved charge is `∞` and the expected charge is `0`, so the value
is `∞`. -/
theorem isUpperSemicomputable_chargedLfp_sub_expectedCharge
    (P : ComputablePresentation G) (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hm : P.IsComputableRow m) (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hfl : ∀ a, (G a).HasChargeFloor (γ a)) (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (G q.1).chargedLfp (γ q.1) (m q.1) q.2 -
        (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1)
          ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2 :=
  (P.isComputable_chargedLfp hγ hm hm' hfl hms).2.sub
    (P.isLowerSemicomputable_expectedCharge_pricingOutput hγ hm hm' hfl hms) fun q ↦ by
      have htop := fun S ↦
        (chargedLfp_eq_top_iff_not_isProductive (R := S) (hm' q.1) (hfl q.1) (hms q.1)).2
      by_cases hR : (G q.1).IsProductive q.2
      · exact Or.inl fun h ↦
          (chargedLfp_eq_top_iff_not_isProductive (hm' q.1) (hfl q.1) (hms q.1)).1 h hR
      · refine Or.inr ?_
        rw [expectedCharge_pricingOutput_eq_zero_of_not_isProductive _ _ htop hR]
        exact ENNReal.zero_ne_top

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
