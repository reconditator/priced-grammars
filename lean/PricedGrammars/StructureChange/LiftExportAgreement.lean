/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LiftLaw -- shake: keep (name)
import PricedGrammars.Diversity.DiversityLocality

/-!
# Where a lift leaves the Diversity exports, and the value of a lifted production

Lifting a set of blocks changes the Diversity export of a rule only through the blocks the rule
reaches: from a rule that reaches no rule carrying a block, `G` and the lifted skeleton `G[ℬ]` have
the same sub-skeleton, so the export there is unchanged. The Diversity charge of a lifted production
reads the exports of the rules on its block's frontier that lie outside the component of the block's
root. So it is the value of the Diversity formula at the exports of `G` as soon as those few exports
are unchanged, and in particular when no rule reachable from one of them carries a block.

## Main definitions

* `BlockLift.liftReachAgreement` — from a rule that reaches no rule carrying a block, the
  sub-skeletons of `G` and of `G[ℬ]` agree.

## Main results

* `BlockLift.liftGraph_diversityExportVector_eq_of_reach_isEmpty` — `G` productive: the export of a
  rule that reaches no rule carrying a block is the same in `G[ℬ]` as in `G`.
* `BlockLift.liftFamilyCharge_diversity_inr_of_frontier` — the Diversity family's charge of a lifted
  production is `liftBaseCharge` when the two exports agree at every rule the block's frontier
  references outside the root's component.
* `BlockLift.liftFamilyCharge_diversity_inr_of_reach_isEmpty` — `G` productive: so it is when no
  rule reachable from such a frontier rule carries a block.

## Modeling decisions

* **Reach is reflexive** (`Skeleton.Reach`): a rule that reaches no rule carrying a block carries
  none itself.
* **Frontier rules inside the component are not asked for.** They reach the block's root, which
  carries the block; the Diversity formula does not read their exports.

## Scope

The conditions are sufficient ones; nothing is stated here about when the two values differ. The
charge of an inherited production is not treated here.

## Tags

block lift, Diversity charge, export vector, locality
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-- **The agreement of `G` and `G[ℬ]` below a rule that reaches no block**: the same reachable
rules, and at each the same productions. -/
noncomputable def liftReachAgreement (S : V) (h : ∀ T, G.Reach S T → IsEmpty (blocksAt G ℬ T)) :
    G.ReachAgreement (liftGraph G ℬ) S S where
  ruleEquiv := Equiv.subtypeEquivRight fun _ => (liftGraph_reach_iff G ℬ).symm
  ruleEquiv_root := rfl
  productionEquiv T := haveI := h T.1 T.2
    (Equiv.sumEmpty (G.Production T.1) (blocksAt G ℬ T.1)).symm
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **A lift leaves the export of a rule that reaches no block**: on a productive skeleton, a rule
from which no rule carrying a block is reachable has the same Diversity export in `G[ℬ]` as in
`G`. -/
theorem liftGraph_diversityExportVector_eq_of_reach_isEmpty (hG : G.Productive) (S : V)
    (h : ∀ T, G.Reach S T → IsEmpty (blocksAt G ℬ T)) :
    (liftGraph G ℬ).diversityExportVector S = G.diversityExportVector S :=
  (liftReachAgreement G ℬ S h).diversityExportVectorAt_transport hG (liftGraph_productive G ℬ hG)
    G.isShareVector_equalShares (liftGraph G ℬ).isShareVector_equalShares (fun _ _ => rfl)
    (G.reachRoot S)

/-- **The value of a lifted production at the exports of `G`**: where the exports of `G[ℬ]` and of
`G` agree at every rule the block's frontier references outside the component of its root, the
Diversity family's charge of the lifted production is the Diversity formula at the exports of
`G`. -/
theorem liftFamilyCharge_diversity_inr_of_frontier {R : V} (β : blocksAt G ℬ R)
    (h : ∀ S ∉ Condensation.component G R, β.1.frontierMult S ≠ 0 →
      (liftGraph G ℬ).diversityExportVector S = G.diversityExportVector S) :
    liftFamilyCharge G ℬ (diversityFamily V) R (.inr β) = liftBaseCharge G ℬ R (.inr β) := by
  have hb : liftBaseCharge G ℬ R (.inr β) =
      (∏ S ∈ Finset.univ.filter (fun S => S ∉ Condensation.component G R),
        G.diversityExportVector S ^ (β.1).frontierMult S)⁻¹ :=
    congrArg Inv.inv (below_liftGraph_inr G ℬ _ β)
  rw [liftFamilyCharge_diversity_inr_eq G ℬ β, hb]
  congr 1
  refine Finset.prod_congr rfl fun S hS => ?_
  by_cases h0 : β.1.frontierMult S = 0
  · rw [h0, pow_zero, pow_zero]
  · rw [h S (Finset.mem_filter.1 hS).2 h0]

/-- **The value of a lifted production whose frontier reaches no block**: on a productive skeleton,
when no rule reachable from a frontier rule outside the component of the block's root carries a
block, the Diversity family's charge of the lifted production is the Diversity formula at the
exports of `G`. -/
theorem liftFamilyCharge_diversity_inr_of_reach_isEmpty (hG : G.Productive) {R : V}
    (β : blocksAt G ℬ R)
    (h : ∀ S ∉ Condensation.component G R, β.1.frontierMult S ≠ 0 →
      ∀ T, G.Reach S T → IsEmpty (blocksAt G ℬ T)) :
    liftFamilyCharge G ℬ (diversityFamily V) R (.inr β) = liftBaseCharge G ℬ R (.inr β) :=
  liftFamilyCharge_diversity_inr_of_frontier G ℬ β fun S hS h0 =>
    liftGraph_diversityExportVector_eq_of_reach_isEmpty G ℬ hG S (h S hS h0)

end BlockLift

end PricedGrammars
