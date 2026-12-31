/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteFinishingCertificate
public import PricedGrammars.Countable.Merge
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
public import PricedGrammars.Witness.CountablePhantomShareWitness
import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Witness.CountableLightBlockLoopWitness

/-!
# Three readings that need a productive skeleton

Two hand-built skeletons, neither productive, each meeting every other hypothesis of a statement
proved on productive skeletons while its conclusion fails.

* **The loop `o → ⟨o⟩` merged onto itself.** At the unit charge (a charge floor) and the share `1`
  (a share profile), the identity is a merge onto a finite skeleton, yet the least fixed point is
  `∞`: the profile is not among the bounded charge profiles.
* **The loop at its only law.** One rule, one production, the law strictly positive: the vector
  `y = 1` meets the normalised superharmonic conditions of the finishing certificate on the loop's
  component, yet the law does not finish.
* **The phantom skeleton `R → a | ⟨D⟩`, `D → ⟨D⟩`.** At the unit charge (a charge floor) and the
  share profile `(1/2, 1/2)` at `R`, the profile is exact (the harmonic part is zero at both rules),
  yet the law's expected charge at `R` is `1` while the least fixed point there is `2`: exactness
  does not identify the law's expected charge with the solved charge.

## Main definitions

* `CountableSkeleton.ProductiveSkeletonNeededWitness.loopShares` — the share `1` on the loop.

## Main results

* `CountableSkeleton.ProductiveSkeletonNeededWitness.loop_not_mem_boundedChargeProfiles` — the
  loop merged onto itself: a merge onto a finite skeleton, the charge and shares pulled back, a
  charge floor, a share profile, not productive, and the profile not bounded.
* `CountableSkeleton.ProductiveSkeletonNeededWitness.loop_certified_not_isFinishing` — the loop at
  its only law: finitely many rules and productions, not productive, the law strictly positive and
  certified, and not finishing.
* `CountableSkeleton.ProductiveSkeletonNeededWitness.phantomSkeleton_isExactProfile_ne` — the
  phantom skeleton: not productive, a charge floor, a share profile, the profile exact, the law's
  expected charge `1` and the least fixed point `2` at `R`, so exactness and the equality of the
  two fail to be equivalent.

## Modeling decisions

* **The skeletons of two other witnesses.** The loop and its law are
  `CountableSkeleton.LocalExtinctionCertificateWitness.loop` and
  `CountableSkeleton.LocalExtinctionCertificateWitness.loopLaw`; the phantom skeleton, its shares
  and its least fixed point are those of
  `PricedGrammars.Witness.CountablePhantomShareWitness`.
* **The merge.** The loop is merged onto itself by the identity on rules and productions, with the
  start its only rule.

## Scope

This module is a witness: two hand-built skeletons, neither productive, at one charge and one
profile or law each; nothing here is a result about every admissible grammar. Their reading as
necessity of the productive skeleton for the statements they answer is a remark on the grammars,
not a declaration.

## Tags

witness, countable skeleton, productive, merge, bounded charge profile, finishing certificate,
exact profile, phantom production
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ProductiveSkeletonNeededWitness

open LocalExtinctionCertificateWitness

/-! ### The loop merged onto itself -/

/-- **The share `1`** at the loop's only production. -/
def loopShares : ∀ R, loop.Production R → ℝ≥0∞ := fun _ _ => 1

theorem isShareProfile_loopShares : loop.IsShareProfile loopShares :=
  ⟨fun _ _ => ⟨by simp [loopShares], by simp [loopShares]⟩, fun R => by
    rw [shareScale_apply]; simp [loopShares]⟩

theorem isBisimulationMerge_loop_id : loop.IsBisimulationMerge loop () id (fun _ p => p) :=
  ⟨Function.surjective_id, fun _ _ => rfl, fun _ => Function.bijective_id, fun _ _ => by simp⟩

/-- **On the loop merged onto itself, which is not productive, the share profile is not bounded**:
the identity is a merge onto a finite skeleton, the unit charge (a charge floor) and the share `1`
(a share profile) are pulled back along it, the loop is not productive, and the profile is not among
the bounded charge profiles, its least fixed point being `∞`. -/
theorem loop_not_mem_boundedChargeProfiles :
    loop.IsBisimulationMerge loop () id (fun _ p => p) ∧
      (∀ R p, loop.unitCharge R p = loop.unitCharge (id R) p) ∧
      (∀ R p, loopShares R p = loopShares (id R) p) ∧
      loop.HasChargeFloor loop.unitCharge ∧ loop.IsShareProfile loopShares ∧
      ¬ loop.Productive ∧ loop.chargedLfp loop.unitCharge loopShares () = ⊤ ∧
      loopShares ∉ loop.boundedChargeProfiles loop.unitCharge := by
  have htop : loop.chargedLfp loop.unitCharge loopShares () = ⊤ :=
    (chargedLfp_eq_top_iff_not_isProductive isShareProfile_loopShares.1
      hasChargeFloor_unitCharge (fun R => (isShareProfile_loopShares.2 R).le)).2
      fun h => not_productive_loop fun _ => h
  refine ⟨isBisimulationMerge_loop_id, fun _ _ => rfl, fun _ _ => rfl,
    hasChargeFloor_unitCharge, isShareProfile_loopShares, not_productive_loop, htop,
    fun hb => ?_⟩
  have h := hb.2
  rw [show (⨆ R, loop.chargedLfp loop.unitCharge loopShares R) = ⊤ from
    top_le_iff.1 (htop ▸ le_iSup (fun R => loop.chargedLfp loop.unitCharge loopShares R) ())] at h
  exact lt_irrefl _ h

/-! ### The loop at its only law -/

theorem loopLaw_certified :
    loopLaw.rows ∈
      loop.singleVectorCertified loop.component loop.finishingCertificateCondition := by
  refine ⟨fun _ => 1, fun R => ⟨fun _ => le_rfl, ⟨⟨R, self_mem_component R⟩, rfl⟩, ?_⟩⟩
  simp only [loopLaw_rows, min_self, one_mul, mul_one]
  rw [tsum_eq_single ⟨(), self_mem_component ()⟩ fun b hb => absurd (Subsingleton.elim _ _) hb]
  simp

/-- **The loop at its only law: certified and not finishing.** The loop has finitely many rules and
finitely many productions at every rule and is not productive; its only law is strictly positive,
the vector `y = 1` meets the normalised superharmonic conditions of the finishing certificate at
every rule, and the law does not finish. -/
theorem loop_certified_not_isFinishing :
    Finite Unit ∧ loop.HasFiniteProductions ∧ ¬ loop.Productive ∧ IsPositiveLaw loopLaw ∧
      loopLaw.rows ∈ loop.singleVectorCertified loop.component
        loop.finishingCertificateCondition ∧
      ¬ loop.IsFinishing loopLaw.rows := by
  refine ⟨inferInstance, fun _ => inferInstance, not_productive_loop, isPositiveLaw_loopLaw,
    loopLaw_certified, fun h => ?_⟩
  have h0 := congrFun (h.symm.trans extinctionVector_loop) ()
  simp at h0

/-! ### The phantom skeleton -/

open PhantomShareWitness in
/-- **An exact profile whose law's expected charge is not the solved charge** on the phantom
skeleton: it is not productive, the unit charge has a floor, `(1/2, 1/2)` at `R` is a share
profile, the profile is exact, the law's expected charge at `R` is `1` and the least fixed point at
`R` is `2`; so exactness is not equivalent to the equality of the law's expected charge with the
least fixed point. -/
theorem phantomSkeleton_isExactProfile_ne :
    ¬ phantomSkeleton.Productive ∧ phantomSkeleton.HasChargeFloor phantomSkeleton.unitCharge ∧
      phantomSkeleton.IsShareProfile halfShares ∧
      phantomSkeleton.IsExactProfile phantomSkeleton.unitCharge halfShares ∧
      phantomSkeleton.expectedCharge phantomSkeleton.unitCharge
        (phantomSkeleton.chart phantomSkeleton.unitCharge halfShares) false = 1 ∧
      phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false = 2 ∧
      ¬ (phantomSkeleton.IsExactProfile phantomSkeleton.unitCharge halfShares ↔
        phantomSkeleton.expectedCharge phantomSkeleton.unitCharge
            (phantomSkeleton.chart phantomSkeleton.unitCharge halfShares) =
          phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares) := by
  have hx := chargedLfp_eq
  have hexact : phantomSkeleton.IsExactProfile phantomSkeleton.unitCharge halfShares := by
    unfold IsExactProfile IsExactAt
    rw [hx]
    funext v
    cases v
    · exact harmonicPart_false
    · rw [harmonicPart_apply]
      refine le_antisymm ((iInf_le _ 1).trans_eq ?_) zero_le
      rw [NonnegKernel.smul_apply]
      have hp : ∀ p : phantomSkeleton.Production true,
          phantomSkeleton.pricingOutput phantomSkeleton.unitCharge halfShares
            phantomFixedPoint true p = 0 := fun p => by
        rw [pricingOutput, prodCharge_true]
        simp [phantomFixedPoint]
      simp [meanMatrix_apply, hp]
  have hy : phantomSkeleton.expectedCharge phantomSkeleton.unitCharge
      (phantomSkeleton.chart phantomSkeleton.unitCharge halfShares) false = 1 := by
    rw [chart, hx]; exact expectedCharge_false
  have h2 : phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false = 2 := by
    rw [hx]; rfl
  refine ⟨fun h => not_isProductive_true (h true), hasChargeFloor_unitCharge,
    isShareProfile_halfShares, hexact, hy, h2, fun hiff => ?_⟩
  have h12 := congrFun (hiff.1 hexact) false
  rw [hy, h2] at h12
  norm_num at h12

end ProductiveSkeletonNeededWitness

end CountableSkeleton

end PricedGrammars

end
