/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.CoreRuleSetMeans

/-!
# One unit per block: the inlined grammar's own unit charge is not carried

The grammar `R → ⟨T⟩ | ε`, `T → ε` at the law `(1/2, 1/2)` at `R`, read at the core rule set `{R}`.
No production references `R`, so the blocks at `R` are its two derivations: the one-node block
`R → ε` and the block `R → ⟨T⟩ → ε` of two nodes. The accumulated charge of the unit charge gives
the second block the charge `2` and is carried: the expected charge of the inlined law at the
accumulated charge is `3/2`, the grammar's own. The unit charge of the inlined grammar charges every
block `1` (one step per block): the block through `T` is charged `1` against `2`, the inlined law's
expected charge at `R` is `1` against `3/2`, and its read-off is `(1/2, 1/2)` against the grammar's
read-off `(2/3, 1/3)`.

## Main definitions

* `blockPair` — the skeleton on `Bool` (`true = R`, `false = T`): at `R` the productions `true`
  (`⟨T⟩`) and `false` (`ε`), at `T` the one production `ε`.
* `pairLaw` — the law `(1/2, 1/2)` at `R`, `1` at `T`.
* `terminalBlock`, `passBlock` — the two blocks at `R` for the core rule set `{R}`.

## Main results

* `inlineOntoCharge_passBlock`, `unitCharge_inlineOnto_passBlock` — the block through `T` has
  summed unit charge `2` and inlined unit charge `1`.
* `expectedCharge_pairLaw_true` — the grammar's expected unit charge at `R` is `3/2`.
* `expectedCharge_inlineOntoCharge` — the inlined law at the accumulated charge has expected charge
  `3/2` at `R` (carried).
* `expectedCharge_inlineOnto_unitCharge` — the inlined law at the inlined grammar's unit charge
  has expected charge `1` at `R` (not carried).
* `chartInv_pairLaw` — the grammar's read-off at `R` is `(2/3, 1/3)`.
* `chartInv_inlinedLaw` — the read-off of the inlined law at the inlined unit charge gives each
  block `1/2`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **Built directly**, as a countable skeleton on two rules; the blocks are read through
  `CountableSkeleton.derivationToBlock` (no production references `R`).

## Scope

This module is a witness: one hand-built finite grammar and one law; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, core rule set, inlining, step charge, read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BlockStepChargeWitness

/-- The productions: `Bool` at `R = true` (`true` is `⟨T⟩`, `false` is `ε`), `Unit` at `T`. -/
abbrev blockPairProds : Bool → Type
  | true => Bool
  | false => Unit

/-- **The skeleton `R → ⟨T⟩ | ε`, `T → ε`** on the rules `Bool` (`true = R`, `false = T`). -/
abbrev blockPair : CountableSkeleton Bool where
  Production := blockPairProds
  countable r := by cases r <;> infer_instance
  nonempty r := by cases r <;> infer_instance
  mult r := match r with
    | true => fun (p : Bool) => cond p (Finsupp.single false 1) 0
    | false => fun _ => 0

theorem mult_true_true : blockPair.mult true (true : Bool) = Finsupp.single false 1 := rfl
theorem mult_true_false : blockPair.mult true (false : Bool) = 0 := rfl
theorem mult_false (p : blockPair.Production false) : blockPair.mult false p = 0 := rfl

/-- **The law** `(1/2, 1/2)` at `R`, `1` at `T`. -/
def pairLaw : blockPair.ProperLaw where
  productionLaw r := match r with
    | true => ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.mpr (by
        change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
        rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩
    | false => ⟨fun _ => 1, ENNReal.summable.hasSum_iff.mpr (by
        change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul])⟩

theorem pairLaw_rows_true (p : blockPair.Production true) : pairLaw.rows true p = 2⁻¹ := rfl

theorem pairLaw_rows_false (p : blockPair.Production false) : pairLaw.rows false p = 1 := rfl

/-- No production of the skeleton `blockPair` references `R`. -/
theorem mult_eq_zero_of_mem : ∀ r (p : blockPair.Production r), ∀ S ∈ ({true} : Set Bool),
    blockPair.mult r p S = 0 := by
  intro r p S hS
  rw [Set.mem_singleton_iff.mp hS]
  cases r
  · rfl
  · cases p
    · simp
    · simp

/-- The one derivation from `T`. -/
def leafDerivation : blockPair.Derivation false :=
  .node () fun S i => absurd (i.2.trans_eq (by simp)) (Nat.not_lt_zero _)

/-- The derivation `R → ε`. -/
def stopDerivation : blockPair.Derivation true :=
  .node (false : Bool) fun S i => absurd i.2 (by simp [mult_true_false])

/-- The derivation `R → ⟨T⟩ → ε`. -/
def passDerivation : blockPair.Derivation true :=
  .node (true : Bool) fun S i =>
    if h : S = false then h ▸ leafDerivation else absurd i.2 (by simp [mult_true_true, h])

/-- **The derivation through `T` has accumulated unit charge `2`**: it has two nodes. Here the
skeleton is `blockPair`. -/
theorem accumulatedCharge_passDerivation :
    passDerivation.accumulatedCharge blockPair.unitCharge = 2 := by
  have hleaf : leafDerivation.accumulatedCharge blockPair.unitCharge = 1 := by
    rw [leafDerivation, Derivation.accumulatedCharge_node]
    simp [unitCharge]
  rw [passDerivation, Derivation.accumulatedCharge_node,
    show (blockPair.mult true true).support = {false} by simp, Finset.sum_singleton]
  simp [hleaf, unitCharge, one_add_one_eq_two]

/-- The derivation through `T` has mass `1/2`. Here, on the skeleton `blockPair`, the law is
`(1/2, 1/2)` at `R`. -/
theorem derivMass_passDerivation : blockPair.derivMass pairLaw.rows passDerivation = 2⁻¹ := by
  have hleaf : blockPair.derivMass pairLaw.rows leafDerivation = 1 := by
    rw [leafDerivation, derivMass_node]
    simp
    rfl
  rw [passDerivation, derivMass_node,
    show (blockPair.mult true true).support = {false} by simp, Finset.prod_singleton]
  simp [hleaf]
  rfl

/-- The derivation `R → ε` has mass `1/2`. Here, on the skeleton `blockPair`, the law is `(1/2,
1/2)` at `R`. -/
theorem derivMass_stopDerivation : blockPair.derivMass pairLaw.rows stopDerivation = 2⁻¹ := by
  rw [stopDerivation, derivMass_node]
  simp
  rfl

/-- **The block `R → ε`** at the core rule set `{R}`. -/
def terminalBlock : blockPair.Block {true} true :=
  derivationToBlock mult_eq_zero_of_mem stopDerivation

/-- **The block `R → ⟨T⟩ → ε`** at the core rule set `{R}`. -/
def passBlock : blockPair.Block {true} true := derivationToBlock mult_eq_zero_of_mem passDerivation

/-- The skeleton `blockPair` has a block at the core rule `R`. -/
theorem nonempty_pairBlock : ∀ R : ({true} : Set Bool), Nonempty (blockPair.Block {true} R) := by
  rintro ⟨r, hr⟩
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨terminalBlock⟩

/-- **The block through `T` has summed unit charge `2`.** Here the skeleton is `blockPair` and the
core rule set is `{R}`. -/
theorem inlineOntoCharge_passBlock :
    (blockPair.inlineOntoCharge blockPair.unitCharge {true} ⟨true, Set.mem_singleton true⟩
      passBlock :
      ℝ≥0∞) = 2 := by
  rw [coe_inlineOntoCharge, passBlock, accumulatedCharge_derivationToBlock,
    accumulatedCharge_passDerivation]

/-- **The inlined grammar's unit charge gives the block through `T` the charge `1`**: one unit per
block. Here the skeleton `blockPair` is inlined onto the core rule set `{R}`. -/
theorem unitCharge_inlineOnto_passBlock :
    (blockPair.inlineOnto {true} nonempty_pairBlock).unitCharge ⟨true, Set.mem_singleton true⟩
      passBlock = 1 :=
  rfl

/-- **The law finishes.** Here, on the skeleton `blockPair`, the law is `(1/2, 1/2)` at `R`. -/
theorem extinctionVector_pairLaw : blockPair.extinctionVector pairLaw.rows = 1 := by
  have h := generatingMap_extinctionVector (G := blockPair) pairLaw.rows
  have hT : blockPair.extinctionVector pairLaw.rows false = 1 := by
    have := congrFun h false
    rw [generatingMap_apply] at this
    rw [← this]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp
    rfl
  funext r
  cases r
  · exact hT
  · have := congrFun h true
    rw [generatingMap_apply] at this
    rw [← this, tsum_bool]
    simp only [ProperLaw.rows_apply, cond_false, Finsupp.prod_zero_index, mul_one, cond_true,
      pow_zero, Finsupp.prod_single_index, pow_one, Pi.one_apply, hT]
    exact ENNReal.inv_two_add_inv_two

/-- The inlined law's row mass is one at the core rule. Here, on the skeleton `blockPair`, the law
is `(1/2, 1/2)` at `R` and the core rule set is `{R}`. -/
theorem rowMass_pairLaw : ∀ R : ({true} : Set Bool), blockPair.rowMass pairLaw.rows {true} R = 1 :=
  fun R => by
    rw [rowMass_eq_extinctionVector_of_mult_eq_zero mult_eq_zero_of_mem, extinctionVector_pairLaw]
    rfl

/-- The grammar's expected unit charge at `T` is `1`. Here, on the skeleton `blockPair`, the law is
`(1/2, 1/2)` at `R`. -/
theorem expectedCharge_pairLaw_false :
    blockPair.expectedCharge blockPair.unitCharge pairLaw.rows false = 1 := by
  rw [expectedCharge, NonnegKernel.potential_eq, Pi.add_apply,
    chargePerNode_unitCharge (G := blockPair) pairLaw, NonnegKernel.smul_apply]
  simp [meanMatrix_apply]

/-- **The grammar's expected unit charge at `R` is `3/2`** (`1` at `T`,
`expectedCharge_pairLaw_false`). Here, on the skeleton `blockPair`, the law is `(1/2, 1/2)` at `R`.
-/
theorem expectedCharge_pairLaw_true :
    blockPair.expectedCharge blockPair.unitCharge pairLaw.rows true = 3 / 2 := by
  set D := blockPair.expectedCharge blockPair.unitCharge pairLaw.rows
  have h : ∀ r, D r = blockPair.chargePerNode blockPair.unitCharge pairLaw.rows r +
      (blockPair.meanMatrix pairLaw.rows • D) r := fun r =>
    congrFun (NonnegKernel.potential_eq _ _) r
  have hd : ∀ r, blockPair.chargePerNode blockPair.unitCharge pairLaw.rows r = 1 := fun r =>
    congrFun (chargePerNode_unitCharge (G := blockPair) pairLaw) r
  have hT : D false = 1 := expectedCharge_pairLaw_false
  have hMf : blockPair.meanMatrix pairLaw.rows true false = 2⁻¹ := by
    rw [CountableSkeleton.meanMatrix_apply, tsum_bool]
    simp
    rfl
  have hMt : blockPair.meanMatrix pairLaw.rows true true = 0 := by
    simp [CountableSkeleton.meanMatrix_apply]
  rw [h, hd, NonnegKernel.smul_apply, tsum_bool, hT, hMf, hMt, zero_mul, add_zero, mul_one]
  change (1 : ℝ≥0∞) + 2⁻¹ = 3 / 2
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.div_ne_top (by simp) (by simp)),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- **Carried: the inlined law at the accumulated unit charge has expected charge `3/2`** at `R`,
the grammar's own (`expectedCharge_pairLaw_true`). Here, on the skeleton `blockPair`, the law is
`(1/2, 1/2)` at `R` and the core rule set is `{R}`. -/
theorem expectedCharge_inlineOntoCharge :
    (blockPair.inlineOnto {true} nonempty_pairBlock).expectedCharge
        (blockPair.inlineOntoCharge blockPair.unitCharge {true})
        (blockPair.inlinedLaw pairLaw {true} nonempty_pairBlock rowMass_pairLaw).rows
        ⟨true, Set.mem_singleton true⟩ = 3 / 2 := by
  rw [expectedCharge_inlineOnto_of_mult_eq_zero mult_eq_zero_of_mem, chargePerNode_apply]
  simp_rw [inlinedLaw_rows]
  refine (tsum_blockLaw_mul_inlineOntoCharge_eq blockPair.unitCharge pairLaw {true}
    ⟨true, Set.mem_singleton true⟩ (rowMass_pairLaw _)).trans ?_
  rw [pieceExpectedCharge, taboo_meanMatrix_eq_of_mult_eq_zero mult_eq_zero_of_mem]
  exact expectedCharge_pairLaw_true

/-- **Not carried: at the inlined grammar's unit charge** (one unit per block) the inlined law has
expected charge `1` at `R`, against the grammar's `3/2` (`expectedCharge_pairLaw_true`). Here, on
the skeleton `blockPair`, the law is `(1/2, 1/2)` at `R` and the core rule set is `{R}`. -/
theorem expectedCharge_inlineOnto_unitCharge :
    (blockPair.inlineOnto {true} nonempty_pairBlock).expectedCharge
        (blockPair.inlineOnto {true} nonempty_pairBlock).unitCharge
        (blockPair.inlinedLaw pairLaw {true} nonempty_pairBlock rowMass_pairLaw).rows = 1 := by
  rw [expectedCharge_inlineOnto_of_mult_eq_zero mult_eq_zero_of_mem]
  exact chargePerNode_unitCharge _

/-- **The grammar's read-off at `R` is `(2/3, 1/3)`**: `2/3` on `⟨T⟩`, `1/3` on `ε`. Here, on the
skeleton `blockPair`, the charge is the unit charge and the law is `(1/2, 1/2)` at `R`. -/
theorem chartInv_pairLaw :
    blockPair.chartInv blockPair.unitCharge pairLaw true true = 2 / 3 ∧
      blockPair.chartInv blockPair.unitCharge pairLaw true false = 1 / 3 := by
  simp only [chartInv, lawFamily_apply, prodCharge_eq_tsum, tsum_bool,
    expectedCharge_pairLaw_true, expectedCharge_pairLaw_false]
  have h2 : ∀ b : Bool, pairLaw.productionLaw true b = 2⁻¹ := fun _ => rfl
  simp only [h2]
  have h32 : (3 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have h32' : (3 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  refine ⟨?_, ?_⟩
  · simp only [unitCharge, cond_true, Finsupp.single_eq_same, Nat.cast_one, mul_one, ne_eq,
      Bool.true_eq_false, not_false_eq_true, Finsupp.single_eq_of_ne, CharP.cast_eq_zero,
      zero_mul, add_zero]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by finiteness) h32)
      (ENNReal.div_ne_top (by simp) (by simp))).mp ?_
    simp [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_mul]
    norm_num
  · simp only [unitCharge, cond_false, Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero,
      mul_one, zero_mul, add_zero, one_div]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) h32) (by simp)).mp ?_
    simp [ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num

/-- **The read-off of the inlined law at the inlined unit charge** gives every block its block law:
`1/2` on each of the two blocks, against the grammar's `(2/3, 1/3)` (`chartInv_pairLaw`). Here, on
the skeleton `blockPair`, the law is `(1/2, 1/2)` at `R` and the core rule set is `{R}`. -/
theorem chartInv_inlinedLaw :
    (blockPair.inlineOnto {true} nonempty_pairBlock).chartInv
        (blockPair.inlineOnto {true} nonempty_pairBlock).unitCharge
        (blockPair.inlinedLaw pairLaw {true} nonempty_pairBlock rowMass_pairLaw)
        ⟨true, Set.mem_singleton true⟩ passBlock = 2⁻¹ ∧
      (blockPair.inlineOnto {true} nonempty_pairBlock).chartInv
        (blockPair.inlineOnto {true} nonempty_pairBlock).unitCharge
        (blockPair.inlinedLaw pairLaw {true} nonempty_pairBlock rowMass_pairLaw)
        ⟨true, Set.mem_singleton true⟩ terminalBlock = 2⁻¹ := by
  have hb : ∀ blk : blockPair.Block {true} true, blockPair.blockMult {true} blk = 0 := fun blk =>
    blockMult_eq_zero_of_mult_eq_zero mult_eq_zero_of_mem blk
  simp only [chartInv, lawFamily_apply, prodCharge_eq_tsum,
    expectedCharge_inlineOnto_unitCharge,
    hb, Finsupp.subtypeDomain_zero, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul,
    tsum_zero, add_zero, Pi.one_apply, div_one]
  change blockPair.blockLaw pairLaw.rows {true} true passBlock * (1 : ℝ≥0) = 2⁻¹ ∧
    blockPair.blockLaw pairLaw.rows {true} true terminalBlock * (1 : ℝ≥0) = 2⁻¹
  rw [ENNReal.coe_one, mul_one, mul_one, blockLaw, blockLaw, passBlock, terminalBlock,
    derivMass_derivationToBlock, derivMass_derivationToBlock, derivMass_passDerivation,
    derivMass_stopDerivation]
  exact ⟨rfl, rfl⟩

end BlockStepChargeWitness

end CountableSkeleton

end PricedGrammars

end
