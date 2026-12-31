/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Countable.InliningDerivations

/-!
# Inlining onto a core rule set: what least fixed points carry

Restricted to a set `V₀` of rules, the expected charge and the tree-law visitation of a row
function, and the expected size of a law, are given by the core-rule data: the first-entrance mean
matrix `M^{V₀}` and the expected charge of the piece `d^{V₀}`
(`Γ̄^γ_Q|_{V₀} = Σ_n (M^{V₀})^n d^{V₀}`, `Gr_Q|_{V₀×V₀} = Σ_n (M^{V₀})^n`, and the visits to any
rule as block statistics), each a least solution reduced by eliminating the rules outside `V₀`. For
a law whose block law has row mass one at every core rule, the same quantities are the inlined
grammar's at the block law.

## Main results

* `CountableSkeleton.expectedCharge_eq_potential_firstEntranceKernel` — the expected charge
  restricted to `V₀` is the potential of the expected charge of the piece under `M^{V₀}`; any row
  function, any charge.
* `CountableSkeleton.expectedSize_eq_potential_firstEntranceKernel` — the same for the expected
  size (the size as the unit charge), for a law.
* `CountableSkeleton.chargeTransform_inlineOnto` — the charge-tilted solution at a core rule is the
  inlined grammar's at the block law and the accumulated charges; any row function, with a block at
  each core rule.
* `CountableSkeleton.treeLawVisitation_eq_green_firstEntranceKernel`,
  `CountableSkeleton.treeLawVisitation_eq_tsum` — the tree-law visitation between core rules is the
  Green kernel of `M^{V₀}`, and the visits to any rule are block statistics; any row function.
* `CountableSkeleton.meanMatrix_inlineOnto_blockLaw`,
  `CountableSkeleton.chargePerNode_inlineOnto_blockLaw`,
  `CountableSkeleton.expectedCharge_inlineOnto`,
  `CountableSkeleton.expectedSize_eq_expectedCharge_inlineOnto`,
  `CountableSkeleton.treeLawVisitation_inlineOnto` — for a law whose block law has row mass one at
  every core rule: the inlined grammar's mean matrix and charge per node at the block law are
  `M^{V₀}` and `d^{V₀}`, and its expected charge (at the accumulated charge; at the summed unit
  charge for the size) and tree-law visitation are those of the skeleton restricted to `V₀`.

## Modeling decisions

* **Kernel identities, then the bridge.** The reduction is the general first-entrance
  decomposition `NonnegKernel.potential_apply_eq_potential_firstEntranceKernel`, applied to the
  mean matrix of the row function.
* **Values in `[0, ∞]`.** Nothing is assumed finite; the identities hold as series in `ℝ≥0∞`.

## Scope

Without row mass one the inlined grammar's mean matrix
and charge per node are below `M^{V₀}` and `d^{V₀}`
(`CountableSkeleton.tsum_blockLaw_mul_blockMult_le`), and no identity for its expected charge is
claimed.

## Tags

countable skeleton, core rule set, inlining, expected charge, tree-law visitation, first entrance
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (V₀ : Set V)

/-- **The expected charge restricted to a core rule set**: `Γ̄^γ_Q|_{V₀} = Σ_n (M^{V₀})^n d^{V₀}`,
for every row function and every charge. -/
theorem expectedCharge_eq_potential_firstEntranceKernel (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V₀) :
    G.expectedCharge γ Q R =
      ((G.meanMatrix Q).firstEntranceKernel V₀).potential (G.pieceExpectedCharge γ Q V₀) R :=
  NonnegKernel.potential_apply_eq_potential_firstEntranceKernel _ _ _ R

/-- **The expected size restricted to a core rule set** is the potential under `M^{V₀}` of the
expected charge of the piece at the unit charge, for a law. -/
theorem expectedSize_eq_potential_firstEntranceKernel (Q : G.ProperLaw) (R : V₀) :
    G.expectedSize Q.rows R =
      ((G.meanMatrix Q.rows).firstEntranceKernel V₀).potential
        (G.pieceExpectedCharge G.unitCharge Q.rows V₀) R := by
  rw [← expectedCharge_unitCharge]
  exact expectedCharge_eq_potential_firstEntranceKernel V₀ _ _ R

/-- **The tree-law visitation between core rules** is the Green kernel of `M^{V₀}`, for every row
function. -/
theorem treeLawVisitation_eq_green_firstEntranceKernel (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R S : V₀) :
    (G.meanMatrix Q).green R S = ((G.meanMatrix Q).firstEntranceKernel V₀).green R S :=
  NonnegKernel.green_apply_eq_green_firstEntranceKernel _ _ R S

/-- **Visits are block statistics**: from a core rule `s`, the visits to a rule `T` are
`Σ_{S ∈ V₀} Gr^{V₀}(s, S)·Gr_{taboo}(S, T)`, the second factor counting the `T`-nodes below an
`S`-node before the next core-rule nodes. -/
theorem treeLawVisitation_eq_tsum (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V₀) (T : V) :
    (G.meanMatrix Q).green s T = ∑' S : V₀, ((G.meanMatrix Q).firstEntranceKernel V₀).green s S *
      ((G.meanMatrix Q).taboo V₀).green S T :=
  NonnegKernel.green_apply_eq_tsum_green_firstEntranceKernel _ _ s T

variable (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))

/-- **At row mass one the inlined grammar's mean matrix is `M^{V₀}`.** Here the inlined grammar is
read at the block law of a law whose row mass is one at every core rule. -/
theorem meanMatrix_inlineOnto_blockLaw (Q : G.ProperLaw)
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1) :
    (G.inlineOnto V₀ hne).meanMatrix (fun R blk => G.blockLaw Q.rows V₀ R blk) =
      (G.meanMatrix Q.rows).firstEntranceKernel V₀ := by
  ext R S
  rw [meanMatrix_apply]
  exact tsum_blockLaw_mul_blockMult_eq Q V₀ R S (hrm R)

/-- **At row mass one the inlined grammar's charge per node is the expected charge of the piece.**
Here the inlined grammar is read at the accumulated charges of the blocks and at the block law of a
law whose row mass is one at every core rule. -/
theorem chargePerNode_inlineOnto_blockLaw (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1) :
    (G.inlineOnto V₀ hne).chargePerNode (G.inlineOntoCharge γ V₀)
        (fun R blk => G.blockLaw Q.rows V₀ R blk) = G.pieceExpectedCharge γ Q.rows V₀ := by
  funext R
  rw [chargePerNode_apply]
  exact tsum_blockLaw_mul_inlineOntoCharge_eq γ Q V₀ R (hrm R)

/-- **At row mass one the expected charge is the inlined grammar's**, at the accumulated charge.
Here the inlined grammar is read at the block law of a law whose row mass is one at every core rule.
-/
theorem expectedCharge_inlineOnto (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1) (R : V₀) :
    (G.inlineOnto V₀ hne).expectedCharge (G.inlineOntoCharge γ V₀)
        (fun R blk => G.blockLaw Q.rows V₀ R blk) R = G.expectedCharge γ Q.rows R := by
  rw [expectedCharge_eq_potential_firstEntranceKernel V₀, expectedCharge,
    meanMatrix_inlineOnto_blockLaw V₀ hne Q hrm, chargePerNode_inlineOnto_blockLaw V₀ hne γ Q hrm]

/-- **At row mass one the expected size is the inlined grammar's expected charge at the summed unit
charge** (the size of a block). Here the inlined grammar is read at the block law of a law whose row
mass is one at every core rule. -/
theorem expectedSize_eq_expectedCharge_inlineOnto (Q : G.ProperLaw)
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1) (R : V₀) :
    G.expectedSize Q.rows R = (G.inlineOnto V₀ hne).expectedCharge
      (G.inlineOntoCharge G.unitCharge V₀) (fun R blk => G.blockLaw Q.rows V₀ R blk) R := by
  rw [expectedCharge_inlineOnto V₀ hne _ Q hrm, expectedCharge_unitCharge]

/-- **At row mass one the tree-law visitation between core rules is the inlined grammar's.** Here
the inlined grammar is read at the block law of a law whose row mass is one at every core rule. -/
theorem treeLawVisitation_inlineOnto (Q : G.ProperLaw) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (R S : V₀) :
    ((G.inlineOnto V₀ hne).meanMatrix (fun R blk => G.blockLaw Q.rows V₀ R blk)).green R S =
      (G.meanMatrix Q.rows).green R S := by
  rw [meanMatrix_inlineOnto_blockLaw V₀ hne Q hrm, treeLawVisitation_eq_green_firstEntranceKernel]

/-- **The charge-tilted solution is carried**: at a core rule, the charge transform of the inlined
grammar at the block law and the accumulated charges is the charge transform of `G`; for every row
function, every charge and every `x`. Here every rule of `V₀` has a block. -/
theorem chargeTransform_inlineOnto (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (x : ℝ≥0∞) (R : V₀) :
    (G.inlineOnto V₀ hne).chargeTransform (G.inlineOntoCharge γ V₀)
        (fun R blk => G.blockLaw Q V₀ R blk) x R = G.chargeTransform γ Q x R := by
  rw [chargeTransform_eq_extinctionVector, chargeTransform_eq_extinctionVector,
    ← extinctionVector_inlineOnto V₀ hne]
  congr 1
  funext T blk
  exact (derivMass_chargeTable (G := G.killedRegion V₀) γ Q x blk).symm

end CountableSkeleton

end PricedGrammars

end
