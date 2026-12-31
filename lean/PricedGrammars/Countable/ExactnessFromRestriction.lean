/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoarsestMerge
public import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart

/-!
# Exactness along merges onto finitely many rules, the skeleton not assumed productive

Along a merge onto finitely many rules a share-consistent profile is exact under a charge floor,
with no assumption that the skeleton is productive
(`CountableSkeleton.IsBisimulationMerge.isExactProfile_of_hasChargeFloor`): the least fixed point is
bounded on the productive rules. The criterion of
`PricedGrammars.Countable.ProductiveRestrictionHarmonicPart` gives also `M^n x → 0`. Both are read
here along a coarsest merge with finitely many classes.

## Main results

* `CountableSkeleton.IsBisimulationMerge.tendsto_meanMatrix_pow_smul_of_hasChargeFloor` — along a
  merge onto finitely many rules under a floor of the merged charge, at a share-consistent profile,
  `M^n x → 0`; no productive skeleton.
* `CountableSkeleton.isExactProfile_of_shareConsistent_finite_coarsestMerge`,
  `CountableSkeleton.not_shareConsistent_of_not_isExactProfile`,
  `CountableSkeleton.not_finite_or_not_shareConsistent_of_not_isExactProfile` — with finitely many
  productions at every rule at a positive charge, a profile share-consistent along a finite
  coarsest merge is exact; so an inexact profile is share-consistent along no finite coarsest merge;
  no productive skeleton.

## Modeling decisions

* No form here asks a productive skeleton. The values of the least fixed point at the rules that are
  not productive may be `∞`; the harmonic part vanishes there with the powers of the mean matrix.

## Scope

* Boundedness along a merge still needs a productive skeleton: the least fixed point is `∞` at a
  rule that is not productive under a floor (the loop of
  `PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness`).
* Whether the other hypotheses are all needed is not decided here.

## Tags

countable skeleton, merge, coarsest merge, depth unrolling, exact profile, productive restriction
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*}

namespace IsBisimulationMerge

variable {G : CountableSkeleton V} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

/-- **`M^n x → 0` along a merge onto finitely many rules, with no productive skeleton**: under a
floor of the charge of `G'`, at a pulled-back charge and a share-consistent share profile, the
powers of the mean matrix of the pricing output applied to the least fixed point tend to `0` at
every rule. -/
theorem tendsto_meanMatrix_pow_smul_of_hasChargeFloor [Finite W]
    (h : G.IsBisimulationMerge G' s π f)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {sp' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hsp' : ∀ R p, sp R p = sp' (π R) (f R p))
    (hsp : G.IsShareProfile sp) (hγ' : G'.HasChargeFloor γ') (R : V) :
    Tendsto (fun n => ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ n) •
      G.chargedLfp γ sp) R) atTop (𝓝 0) :=
  tendsto_meanMatrix_pow_smul_of_iSup_ne_top hsp.1 ((h.hasChargeFloor_iff hγ).2 hγ')
    (fun R => (hsp.2 R).le) ((h.isPricingLumpingOf hγ hsp').isPricingLumpable.iSup_chargedLfp_ne_top
      hsp.1) R

end IsBisimulationMerge

variable {G : CountableSkeleton V}

/-- **A profile share-consistent along a finite coarsest merge is exact, with no productive
skeleton**: with finitely many productions at every rule at a positive charge, a share profile
share-consistent along the merge onto the merged grammar of a coarsest merge with finitely many
classes is exact. -/
theorem isExactProfile_of_shareConsistent_finite_coarsestMerge {γ : ∀ R, G.Production R → ℝ≥0}
    {s : V} [Finite (Quotient (G.coarsestMerge γ s))] (hG : G.HasFiniteProductions)
    (hγ : G.IsPositiveCharge γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (hcons : ∃ sp' : ∀ c, (G.twinQuotient (G.coarsestMerge γ s)).Production c → ℝ≥0∞,
      ∀ R p, sp R p = sp' (Quotient.mk _ R)
        (G.twinQuotientEquiv γ s (coarsestMerge_le_twinSplitHom s) R p)) :
    G.IsExactProfile γ sp := by
  obtain ⟨sp', hsp'⟩ := hcons
  have hγ' : (G.twinQuotient (G.coarsestMerge γ s)).IsPositiveCharge
      (G.twinQuotientData γ (G.coarsestMerge γ s)) := fun c p => hγ c.out p
  exact (isBisimulationMerge_coarsestMerge s).isExactProfile_of_hasChargeFloor
    (twinQuotientData_twinQuotientEquiv _) hsp' hsp
    (hγ'.hasChargeFloor_of_finite (hasFiniteProductions_twinQuotient hG _))

/-- **An inexact profile on a finite coarsest merge is not share-consistent, with no productive
skeleton**: with finitely many productions at every rule at a positive charge, a share profile that
is not exact, on a skeleton whose coarsest merge has finitely many classes, is share-consistent
with no shares on the merged grammar. -/
theorem not_shareConsistent_of_not_isExactProfile {γ : ∀ R, G.Production R → ℝ≥0} {s : V}
    [Finite (Quotient (G.coarsestMerge γ s))] (hG : G.HasFiniteProductions)
    (hγ : G.IsPositiveCharge γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (hinx : ¬ G.IsExactProfile γ sp) :
    ¬ ∃ sp' : ∀ c, (G.twinQuotient (G.coarsestMerge γ s)).Production c → ℝ≥0∞,
      ∀ R p, sp R p = sp' (Quotient.mk _ R)
        (G.twinQuotientEquiv γ s (coarsestMerge_le_twinSplitHom s) R p) :=
  fun hcons => hinx (isExactProfile_of_shareConsistent_finite_coarsestMerge hG hγ hsp hcons)

/-- **An inexact profile has an infinite coarsest merge or is not share-consistent, with no
productive skeleton**: with finitely many productions at every rule at a positive charge, a share
profile that is not exact has a coarsest merge with infinitely many classes, or is share-consistent
with no shares on the merged grammar. -/
theorem not_finite_or_not_shareConsistent_of_not_isExactProfile
    {γ : ∀ R, G.Production R → ℝ≥0} {s : V} (hG : G.HasFiniteProductions)
    (hγ : G.IsPositiveCharge γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (hinx : ¬ G.IsExactProfile γ sp) :
    ¬ Finite (Quotient (G.coarsestMerge γ s)) ∨
      ¬ ∃ sp' : ∀ c, (G.twinQuotient (G.coarsestMerge γ s)).Production c → ℝ≥0∞,
        ∀ R p, sp R p = sp' (Quotient.mk _ R)
          (G.twinQuotientEquiv γ s (coarsestMerge_le_twinSplitHom s) R p) := by
  by_cases hfin : Finite (Quotient (G.coarsestMerge γ s))
  · exact Or.inr (not_shareConsistent_of_not_isExactProfile hG hγ hsp hinx)
  · exact Or.inl hfin

end CountableSkeleton

end PricedGrammars

end
