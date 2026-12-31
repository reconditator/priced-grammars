/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FiniteRuleUniqueness

/-!
# Shares off the core rule set are not carried by the reduced profile

Two rules: `R → ⟨S⟩` (charge `1`) and `S → a | b` (charges `1` and `3`), with the share profile
`(1)` at `R` and `(1/2, 1/2)` at `S`; the core rule set is `{R}`. The solved charge is
`x(S) = 3/2`, `x(R) = 5/2`, and the pricing output at `S` is `(3/4, 1/4)`. The two blocks at `R`
are `R → S → a` and `R → S → b`, of accumulated charges `2` and `4`; the reduced profile gives them
`(3/4)·2/(5/2) = 3/5` and `(1/4)·4/(5/2) = 2/5`, while the product of the shares at their nodes
(the block law of the profile itself) gives each `1/2`. The reduced profile reads the solved
charge at the nodes off the core rule set, so it is not the product of the shares.

## Main definitions

* `CountableSkeleton.OffCoreSharesWitness.twoRule` — the skeleton on `Bool` (`false` is `R`,
  `true` is `S`).
* `CountableSkeleton.OffCoreSharesWitness.twoCharge`,
  `CountableSkeleton.OffCoreSharesWitness.twoShares`,
  `CountableSkeleton.OffCoreSharesWitness.twoSolved` — the charge, the share profile and the
  solved charge `(5/2, 3/2)`.
* `CountableSkeleton.OffCoreSharesWitness.leafBlock`,
  `CountableSkeleton.OffCoreSharesWitness.rootBlock` — the blocks; `rootBlock p` is `R → S → p`.

## Main results

* `CountableSkeleton.OffCoreSharesWitness.isSolvedCharge_twoSolved` — `(5/2, 3/2)` is a solved
  charge; `CountableSkeleton.OffCoreSharesWitness.eq_twoSolved` — the only one.
* `CountableSkeleton.OffCoreSharesWitness.pricingOutput_twoSolved` — the pricing output at `S` is
  `(3/4, 1/4)`.
* `CountableSkeleton.OffCoreSharesWitness.reducedProfile_rootBlock` — the reduced profile on the
  two blocks is `(3/5, 2/5)`.
* `CountableSkeleton.OffCoreSharesWitness.blockLaw_twoShares_rootBlock` — the product of the shares
  on each block is `1/2`; `CountableSkeleton.OffCoreSharesWitness.reducedProfile_ne_blockLaw` — the
  two differ on `R → S → a`.

## Modeling decisions

* The skeleton is a countable skeleton with finitely many rules, so the core-rule objects
  (`CountableSkeleton.Block`, `CountableSkeleton.reducedProfile`, `CountableSkeleton.blockLaw`)
  apply verbatim; a block is a finite derivation of the killed region.
* Values are written as `ENNReal.ofReal` of rationals.

## Scope

A witness: one grammar with two rules at one share profile and the charge `(1; 1, 3)`.
It does not enumerate the blocks (that `rootBlock a` and `rootBlock b` are all the blocks at `R`
is not stated), and it says nothing about grammars with infinitely many rules.

## Tags

witness, core rule set, block, reduced profile, share profile, KEEP
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OffCoreSharesWitness

/-- **The two-rule skeleton**: `R = false` with the one production `⟨S⟩`, `S = true` with the two
terminal productions `a`, `b`. -/
abbrev twoRule : CountableSkeleton Bool where
  Production b := match b with
    | false => Fin 1
    | true => Fin 2
  countable b := by cases b <;> infer_instance
  nonempty b := by cases b <;> infer_instance
  mult b := match b with
    | false => fun _ => Finsupp.single true 1
    | true => fun _ => 0

/-- The charge: `1` at `⟨S⟩`, `1` at `a`, `3` at `b`. -/
def twoCharge : ∀ b, twoRule.Production b → ℝ≥0
  | false => fun _ => 1
  | true => ![1, 3]

/-- The share profile: `1` at `R`, `(1/2, 1/2)` at `S`. -/
def twoShares : ∀ b, twoRule.Production b → ℝ≥0∞
  | false => fun _ => 1
  | true => fun _ => ENNReal.ofReal (1 / 2)

/-- The solved charge `x(R) = 5/2`, `x(S) = 3/2`. -/
def twoSolved : Bool → ℝ≥0∞
  | false => ENNReal.ofReal (5 / 2)
  | true => ENNReal.ofReal (3 / 2)

theorem prodCharge_true (x : Bool → ℝ≥0∞) (p : Fin 2) :
    twoRule.prodCharge twoCharge x (R := true) p = twoCharge true p := by
  simp [prodCharge]

theorem prodCharge_false (x : Bool → ℝ≥0∞) (p : Fin 1) :
    twoRule.prodCharge twoCharge x (R := false) p = 1 + x true := by
  simp [prodCharge, twoCharge]

/-- **The solved charge** `(5/2, 3/2)`. Here, on the two-rule skeleton, the charge is `(1; 1, 3)`
and the share profile `(1; 1/2, 1/2)`. -/
theorem isSolvedCharge_twoSolved : twoRule.IsSolvedCharge twoCharge twoShares twoSolved where
  pos b := by cases b <;> simp [twoSolved]
  ne_top b := by cases b <;> simp [twoSolved]
  fixed := by
    funext b
    rw [chargedPhiAtShares_apply]
    cases b with
    | false =>
      rw [tsum_fintype, Fin.sum_univ_one, prodCharge_false]
      simp only [twoShares, twoSolved]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    | true =>
      rw [tsum_fintype, Fin.sum_univ_two, prodCharge_true, prodCharge_true]
      simp only [twoShares, twoSolved, twoCharge, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ENNReal.coe_one, div_one]
      rw [show ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
        ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

/-- **The solved charge is unique**: it is `(5/2, 3/2)`. Here, on the two-rule skeleton, the charge
is `(1; 1, 3)` and the share profile `(1; 1/2, 1/2)`. -/
theorem eq_twoSolved {y : Bool → ℝ≥0∞} (hy : twoRule.IsSolvedCharge twoCharge twoShares y) :
    y = twoSolved :=
  hy.eq_of_finite isSolvedCharge_twoSolved (fun b p => by cases b <;> fin_cases p <;>
    simp [twoCharge]) (fun b => by
      cases b
      · simp [shareScale, tsum_fintype, twoShares]
      · rw [shareScale, tsum_fintype, Fin.sum_univ_two]
        simp only [twoShares]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)

/-- **The pricing output at `S`** is `(3/4, 1/4)`. Here, on the two-rule skeleton, the charge is
`(1; 1, 3)` and the share profile `(1; 1/2, 1/2)`. -/
theorem pricingOutput_twoSolved :
    twoRule.pricingOutput twoCharge twoShares twoSolved true 0 = ENNReal.ofReal (3 / 4) ∧
      twoRule.pricingOutput twoCharge twoShares twoSolved true 1 = ENNReal.ofReal (1 / 4) := by
  simp only [pricingOutput, prodCharge_true, twoShares, twoSolved, twoCharge,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ENNReal.coe_one, div_one]
  rw [show ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem pricingOutput_false :
    twoRule.pricingOutput twoCharge twoShares twoSolved false 0 = 1 := by
  simp only [pricingOutput, prodCharge_false, twoShares, twoSolved, one_mul]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-! ### The blocks at `R` -/

/-- The one-node block `S → p` of the killed region at `{R}`. -/
def leafBlock (p : Fin 2) : twoRule.Block {false} true :=
  .node (G := twoRule.killedRegion {false}) p fun _ i => absurd i.2 (by simp)

/-- The block `R → S → p` at `R`. -/
def rootBlock (p : Fin 2) : twoRule.Block {false} false :=
  .node (G := twoRule.killedRegion {false}) (0 : Fin 1) fun S i =>
    match S, i with
    | true, _ => leafBlock p
    | false, i => absurd i.2 (by simp)

theorem killedRegion_mult_false (p : Fin 1) :
    (twoRule.killedRegion {false}).mult false p = Finsupp.single true 1 := by
  ext S
  rw [killedRegion_mult_apply]
  cases S <;> simp

/-- The block law of `R → S → p` is the product of the rows at its two nodes. Here, on the two-rule
skeleton `R → ⟨S⟩`, `S → a | b`, the core rule set is `{R}`. -/
theorem blockLaw_rootBlock (Q : ∀ b, twoRule.Production b → ℝ≥0∞) (p : Fin 2) :
    twoRule.blockLaw Q {false} false (rootBlock p) = Q false 0 * Q true p := by
  have hs : ((twoRule.killedRegion {false}).mult false 0).support = {true} := by
    rw [killedRegion_mult_false, Finsupp.support_single _ one_ne_zero]
  rw [blockLaw, rootBlock, derivMass_node, hs, Finset.prod_singleton]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [leafBlock, derivMass_node]
  simp

theorem accumulatedCharge_rootBlock (p : Fin 2) :
    Derivation.accumulatedCharge (G := twoRule.killedRegion {false}) twoCharge (rootBlock p) =
      1 + twoCharge true p := by
  have hs : ((twoRule.killedRegion {false}).mult false 0).support = {true} := by
    rw [killedRegion_mult_false, Finsupp.support_single _ one_ne_zero]
  rw [rootBlock, Derivation.accumulatedCharge_node, hs, Finset.sum_singleton]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [leafBlock, Derivation.accumulatedCharge_node]
  simp [twoCharge]

theorem blockMult_rootBlock (p : Fin 2) : twoRule.blockMult {false} (rootBlock p) = 0 := by
  rw [rootBlock, blockMult_node]
  simp [leafBlock, blockMult_node]

/-- The reduced profile on `R → S → p` reads the pricing output and the accumulated charge of the
block. Here, on the two-rule skeleton `R → ⟨S⟩`, `S → a | b` with the core rule set `{R}`, the
charge is `(1; 1, 3)` and the share profile `(1; 1/2, 1/2)`. -/
theorem reducedProfile_rootBlock_eq (p : Fin 2) :
    twoRule.reducedProfile twoCharge twoShares twoSolved {false} ⟨false, Set.mem_singleton false⟩
        (rootBlock p) =
      twoRule.pricingOutput twoCharge twoShares twoSolved true p * (1 + twoCharge true p) /
        ENNReal.ofReal (5 / 2) := by
  rw [reducedProfile, blockLaw_rootBlock, pricingOutput_false, one_mul, inlineOntoCharge,
    accumulatedCharge_rootBlock, ENNReal.coe_toNNReal (by simp), blockMult_rootBlock]
  simp [twoSolved]

/-- **The reduced profile on the two blocks at `R`** is `(3/5, 2/5)`. Here, on the two-rule
skeleton, the charge is `(1; 1, 3)`, the share profile `(1; 1/2, 1/2)` and the core rule set `{R}`.
-/
theorem reducedProfile_rootBlock :
    twoRule.reducedProfile twoCharge twoShares twoSolved {false} ⟨false, Set.mem_singleton false⟩
        (rootBlock 0) = ENNReal.ofReal (3 / 5) ∧
      twoRule.reducedProfile twoCharge twoShares twoSolved {false}
        ⟨false, Set.mem_singleton false⟩ (rootBlock 1) = ENNReal.ofReal (2 / 5) := by
  obtain ⟨ha, hb⟩ := pricingOutput_twoSolved
  rw [reducedProfile_rootBlock_eq, reducedProfile_rootBlock_eq, ha, hb]
  simp only [twoCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ENNReal.coe_one]
  rw [show ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num)
      (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
  constructor <;> norm_num

/-- **KEEP's block law**: the product of the shares at the nodes of each block at `R` is `1/2`.
Here, on the two-rule skeleton, the share profile is `(1; 1/2, 1/2)` and the core rule set `{R}`. -/
theorem blockLaw_twoShares_rootBlock (p : Fin 2) :
    twoRule.blockLaw twoShares {false} false (rootBlock p) = ENNReal.ofReal (1 / 2) := by
  rw [blockLaw_rootBlock]
  simp [twoShares]

/-- **The reduced profile is not the product of the shares**: on the block `R → S → a` it is `3/5`
(`reducedProfile_rootBlock`), and the product of the shares, the block law of the profile, is `1/2`
(`blockLaw_twoShares_rootBlock`). Here, on the two-rule skeleton, the charge is `(1; 1, 3)`, the
share profile `(1; 1/2, 1/2)` and the core rule set `{R}`. -/
theorem reducedProfile_ne_blockLaw :
    twoRule.reducedProfile twoCharge twoShares twoSolved {false} ⟨false, Set.mem_singleton false⟩
        (rootBlock 0) ≠ twoRule.blockLaw twoShares {false} false (rootBlock 0) := by
  rw [reducedProfile_rootBlock.1, blockLaw_twoShares_rootBlock]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h
  norm_num at this

end OffCoreSharesWitness

end CountableSkeleton

end PricedGrammars
