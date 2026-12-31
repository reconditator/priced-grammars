/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableLightBlockInfiniteMeanWitness
import PricedGrammars.Witness.CountableLightBlockLoopWitness
import PricedGrammars.Witness.CountableLoopPricingReadingsWitness

/-!
# The one-rule loop against the component systems, the family points, the read-off, the cells and
the finishing of a pricing output

The loop `o → ⟨o⟩` (`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) at the unit charge
and the share `1` (`CountableSkeleton.ProductiveSkeletonNeededWitness.loopShares`) has finitely many
rules (so the well-founded class), a charge floor, the positive rule floor (RF) and a share profile,
and is not productive. Its least fixed point is `∞`, so no solved charge exists, the read-off of the
priced law is the zero row and the profile is exact (the harmonic part vanishes off the productive
rules). Each theorem of the Main results states every hypothesis of a statement proved on productive
skeletons as it holds on the loop, and refutes that statement's conclusion.

## Main results

* `loop_componentSkeleton_not_isSolvedCharge` — the statement that on a skeleton of the
  well-founded class at a positive charge, a share profile and (RF), every component system at the
  effective charges is priced by the restriction of the least fixed point (a solved charge there)
  fails: the loop's one component is the loop, where the restriction is `∞`, no solved charge.
* `loop_not_lawFamily_iff_tsum_ne_top` — the statement that at a positive charge on finitely many
  rules unnormalised shares are a family point exactly when `Σ_p m_p/γ_y(p) < ∞` for some finite
  `y` fails: at `y = 0` the series is `1`, and the share `1` has no solved charge.
* `loop_readOffPricedLaw_ne_self` — the statements that under a charge floor the read-off of the
  priced law maps the share profiles onto the exact ones and fixes exactly the exact ones fail: the
  loop's one profile is exact and its read-off is the zero row, no profile.
* `loop_isCell4_not_hasOpenBlock` — the statement that a strictly positive irreducible law of local
  rate at most one at global rate one is in cell 4 exactly when it has an open block at a core rule
  set fails: the loop's law is in cell 4 with no open block at `{o}`.
* `loop_zeroCharge_not_isFinishing` — the statement that on a skeleton of the well-founded class
  the pricing output of every solved pair of share scale at most one finishes, at any function
  `γ ≥ 0` in place of the charge, fails at `γ = 0`: the vector `1` is a solved charge, its output
  is the loop's law, which never finishes.

## Modeling decisions

* The loop, its law and its share are those of the two witness namespaces named above; the
  least fixed point `∞` is read through
  `CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive` (a charge floor, share scale one).

## Scope

This module is a witness: one hand-built skeleton, not productive; nothing here is a result about
every admissible grammar. With a productive skeleton among the hypotheses the refuted statements are
`CountableSkeleton.isSolvedCharge_chargedLfp` with
`CountableSkeleton.IsSolvedCharge.componentSkeleton` (the component systems),
`CountableSkeleton.exists_lawFamily_eq_iff_of_finite` (the family points),
`CountableSkeleton.image_readOffPricedLaw` and `CountableSkeleton.readOffPricedLaw_eq_self_iff` (the
read-off), `CountableSkeleton.isCell4_iff_hasOpenBlock` (the cells) and
`CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF` (the finishing).

## Tags

witness, countable skeleton, loop, productive skeleton, component, law family, read-off, cell,
finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopComponentReadOffWitness

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness LoopPricingReadingsWitness

/-- At the unit charge and the share `1` the read-off of the loop's priced law is the zero row. -/
theorem readOffPricedLaw_loopShares :
    loop.readOffPricedLaw loop.unitCharge loopShares = 0 := by
  funext R p
  have hpc : loop.prodCharge loop.unitCharge (loop.chargedLfp loop.unitCharge loopShares) p =
      ⊤ := by
    rw [prodCharge]
    simp [chargedLfp_loop]
  rw [readOffPricedLaw, pricingOutput_apply, hpc, ENNReal.div_top, zero_mul, ENNReal.zero_div]
  rfl

/-- Every share profile of the loop is the share `1`. -/
theorem eq_loopShares_of_isShareProfile {sp : ∀ R, loop.Production R → ℝ≥0∞}
    (hsp : loop.IsShareProfile sp) : sp = loopShares := by
  funext R p
  have h := hsp.2 R
  rw [shareScale_apply, tsum_fintype] at h
  simpa [loopShares] using h

/-- **The component systems need a productive skeleton**: the loop is in the well-founded class, at
the unit charge (a positive charge), the share `1` (a share profile) and the positive rule floor
(RF); at every component (it has one) the restriction of the least fixed point is no solved charge
of the component system at the effective charges. -/
theorem loop_componentSkeleton_not_isSolvedCharge :
    ¬ loop.Productive ∧ loop.IsClassWF ∧ loop.IsPositiveCharge loop.unitCharge ∧
      loop.IsShareProfile loopShares ∧ loop.HasPositiveRuleFloor loop.unitCharge loopShares ∧
      ∀ C : loop.Component, ¬ (loop.componentSkeleton C.rules).IsSolvedCharge
          (loop.effectiveCharge loop.unitCharge (loop.chargedLfp loop.unitCharge loopShares)
            C.rules)
          (fun R => loopShares R)
          (fun S : C.rules => loop.chargedLfp loop.unitCharge loopShares S) := by
  refine ⟨not_productive_loop, isClassWF_of_finite loop, loop.isPositiveCharge_unitCharge,
    isShareProfile_loopShares, hasPositiveRuleFloor_loop, fun C h => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, loop.toComponent R = C := Quotient.exists_rep C
  have hmem : R ∈ (loop.toComponent R).rules := by
    rw [Component.rules_toComponent]
    exact self_mem_component R
  exact h.ne_top ⟨R, hmem⟩ (congrFun chargedLfp_loop R)

/-- **Which shares are a family point needs a productive skeleton**: at the unit charge (positive)
on the loop's one rule, the share `1` has `Σ_p m_p/γ_y(p) = 1 < ∞` at `y = 0`, and it is the family
point of no strictly positive law and `y ∈ (0, ∞)` (a family point has a solved charge). -/
theorem loop_not_lawFamily_iff_tsum_ne_top :
    ¬ loop.Productive ∧ loop.IsPositiveCharge loop.unitCharge ∧
      ¬ ∀ m : ∀ R, loop.Production R → ℝ≥0∞, loop.IsUnnormalizedShares m →
        ((∃ (Q : loop.ProperLaw) (y : Unit → ℝ≥0∞), IsPositiveLaw Q ∧ (∀ R, 0 < y R) ∧
          (∀ R, y R ≠ ⊤) ∧ loop.lawFamily loop.unitCharge Q y = m) ↔
        ∃ y : Unit → ℝ≥0∞, (∀ R, y R ≠ ⊤) ∧
          ∀ R, ∑' p, m R p / loop.prodCharge loop.unitCharge y p ≠ ⊤) := by
  refine ⟨not_productive_loop, loop.isPositiveCharge_unitCharge, fun h => ?_⟩
  have hsum : ∀ R, ∑' p, loopShares R p / loop.prodCharge loop.unitCharge 0 p ≠ ⊤ := fun R => by
    rw [tsum_fintype]
    simp [loopShares, prodCharge, unitCharge]
  obtain ⟨Q, y, hQ, hpos, hfin, heq⟩ := (h loopShares isShareProfile_loopShares.1).2
    ⟨0, fun _ => ENNReal.zero_ne_top, hsum⟩
  have hs := (lawFamily_prices loop.isPositiveCharge_unitCharge hQ hpos hfin).1
  rw [heq] at hs
  exact (isSolvedCharge_chargedLfp_of_isSolvedCharge hasPositiveRuleFloor_loop
    hs.solved).ne_top () (congrFun chargedLfp_loop ())

/-- **The readings of the read-off need a productive skeleton**: under the unit charge (a charge
floor) the loop's one share profile is exact, yet its read-off is the zero row: no share profile is
mapped to the exact profile `1`, and the read-off does not fix it. -/
theorem loop_readOffPricedLaw_ne_self :
    ¬ loop.Productive ∧ loop.HasChargeFloor loop.unitCharge ∧
      loop.IsShareProfile loopShares ∧ loop.IsExactProfile loop.unitCharge loopShares ∧
      loop.readOffPricedLaw loop.unitCharge '' {sp | loop.IsShareProfile sp} ≠
        {sp | loop.IsShareProfile sp ∧ loop.IsExactProfile loop.unitCharge sp} ∧
      ¬ ∀ sp, loop.IsShareProfile sp →
        (loop.readOffPricedLaw loop.unitCharge sp = sp ↔
          loop.IsExactProfile loop.unitCharge sp) := by
  have hne : loop.readOffPricedLaw loop.unitCharge loopShares ≠ loopShares := fun h => by
    have := congrFun (congrFun h ()) ()
    rw [readOffPricedLaw_loopShares] at this
    simp [loopShares] at this
  refine ⟨not_productive_loop, hasChargeFloor_unitCharge, isShareProfile_loopShares,
    isExactProfile_loop, fun h => ?_, fun h => hne ((h loopShares
      isShareProfile_loopShares).2 isExactProfile_loop)⟩
  have hmem : loopShares ∈ loop.readOffPricedLaw loop.unitCharge '' {sp | loop.IsShareProfile sp} :=
    h ▸ ⟨isShareProfile_loopShares, isExactProfile_loop⟩
  obtain ⟨sp, hsp, hsp'⟩ := hmem
  rw [eq_loopShares_of_isShareProfile hsp] at hsp'
  exact hne hsp'

/-- **The cells need a productive skeleton**: the loop's law is strictly positive with an
irreducible mean matrix of local rate at most one, `{o}` is a core rule set and the global rate is
one at every rule; the law is in cell 4 and has no open block at `{o}`. -/
theorem loop_isCell4_not_hasOpenBlock :
    ¬ loop.Productive ∧ IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.localRate loopLaw.rows () ≤ 1 ∧ IsCoreRuleSet ({()} : Set Unit) ∧
      (∀ R, loop.globalRate loopLaw.rows R = 1) ∧
      ¬ (loop.IsCell4 loopLaw.rows ↔ loop.HasOpenBlock loopLaw.rows {()}) :=
  ⟨not_productive_loop, loop_isLightBlock_not_isFinishing.2.1,
    loop_isLightBlock_not_isFinishing.2.2.1, loop_isLightBlock_not_isFinishing.2.2.2.2.1.le,
    ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩, globalRate_loop,
    fun h => not_hasOpenBlock_loop (h.1 isCell4_loop)⟩

/-- **Finishing of a pricing output needs a productive skeleton at the zero charge**: the loop is
in the well-founded class; at `γ = 0` and the share `1` every vector is fixed, so the vector `1` is
a solved charge of share scale one, and its pricing output, the loop's law, does not finish. -/
theorem loop_zeroCharge_not_isFinishing :
    ¬ loop.Productive ∧ loop.IsClassWF ∧
      loop.IsSolvedPair (fun _ _ => 0) loopShares 1 ∧ (∀ R, loop.shareScale loopShares R ≤ 1) ∧
      ¬ loop.IsFinishing (loop.pricingOutput (fun _ _ => 0) loopShares 1) := by
  have hout : loop.pricingOutput (fun _ _ => 0) loopShares 1 = loopLaw.rows := by
    funext R p
    rw [pricingOutput_apply, loopLaw_rows, prodCharge]
    simp [loopShares]
  refine ⟨not_productive_loop, isClassWF_of_finite loop,
    ⟨isShareProfile_loopShares.1, ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top, ?_⟩⟩,
    fun R => (isShareProfile_loopShares.2 R).le, ?_⟩
  · funext R
    simp [chargedPhiAtShares, prodCharge, loopShares]
  · rw [hout]
    exact loop_certified_not_isFinishing.2.2.2.2.2

end LoopComponentReadOffWitness

end CountableSkeleton

end PricedGrammars

end
