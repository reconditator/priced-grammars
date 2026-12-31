/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.DataFamily
public import PricedGrammars.Diversity.DiversityTicket
public import PricedGrammars.Skeleton.Masks
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.StructureChange.LiftLaw

/-!
# Witnesses for the frozen Diversity charge

Two small skeletons, each a labelled witness on how the Diversity charge is read: it is not a
fixed function of a production's content (`UniformCostFamily.not_isDataFamily_diversity`).

* The **shortcut grammar** `R → c | ⟨S⟩`, `S → s₁ | s₂` (`shortcutGrammar`). Its Diversity charge
  is `1/2` on `R → ⟨S⟩` and `1` elsewhere. Lifting the block `{R → ⟨S⟩, S → s₁}` adds a production
  `R → s₁` which, like `R → c`, commits variety one (`below = 1` at the frozen field): the Diversity
  formula at the frozen field charges it `1` and the cut pricing at equal shares prices it like
  `R → c`. The accumulated charge of the block is `3/2`, and at that charge the two exits would be
  priced `3/2 : 1`. Masking `S` down to `s₁`, the masked skeleton's own Diversity charge of
  `R → ⟨S⟩` is `1`, not `1/2`: the charge is not a fixed function of the productions.
* The **self-tripling grammar** `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t₁ | … | t₄` (`tripleGrammar`). The
  Diversity base (solved on the cut skeleton) has root solved charge `(11 + √185)/16` and stay
  probability `≈ 0.2312`; the solve of the grammar itself at the Diversity charge, the reference to
  `T` priced in, has root solved charge `(7 + √369)/16` and stay probability `≈ 0.1810`.

## Main definitions

* `FrozenChargeWitness.shortcutGrammar`, `shortcutBlock`, `shortcutBlocks`, `shortcutLifted`,
  `shortcutProduction`, `shortcutMask` — the shortcut grammar, its block, its lift and its mask;
  `isKeptSet_shortcutMask` — the mask keeps a production at every rule.
* `FrozenChargeWitness.tripleGrammar`, `cutRoot`, `pricedRoot` — the self-tripling grammar and its
  two root solved charges.

## Main results

* `FrozenChargeWitness.shortcut_liftWitness` — the Diversity charge of the shortcut grammar, the
  frozen-field charge and the equal-share output at the lifted production, and the other
  candidate, the block charge, with its `3/2 : 1` ratio of exit outputs.
* `FrozenChargeWitness.shortcut_maskWitness` — the charge of `R → ⟨S⟩` moves from `1/2` to `1`
  under the mask.
* `FrozenChargeWitness.triple_cutWitness` — the base solved charge and stay probability against the
  priced-in solved charge and stay probability; the priced-in output is not the base law.
* `UniformCostFamily.not_isDataFamily_diversity` — the Diversity family on rules in `Type` is not
  a data family (`UniformCostFamily.IsDataFamily`): on the shortcut grammar and its mask the same
  content (surcharge `0`, one reference) is charged `1/2` and `1`.

## Modeling decisions

* Productions are indexed by `Fin`; tokens are not part of a skeleton, so a production is recorded
  by its multiplicities only.
* The mask is `Skeleton.maskSub` on the kept set `⟨shortcutMask, isKeptSet_shortcutMask⟩`, with its
  own Diversity field; the lift is
  `BlockLift.liftGraph`.

## Scope

These are witnesses on two fixed skeletons, not general statements; the failure of the data property
is proved only at universe `0` (rules in `Type`), the higher universes are not covered. Each
solved charge is identified by exhibiting a fixed point of the charged operator and invoking the
uniqueness of the from-zero solve; decimals are proved as intervals of half a unit in the last
decimal digit stated.

## Tags

Diversity, witness, lift, mask, cut skeleton, frozen charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace FrozenChargeWitness

open Skeleton

/-- The shortcut grammar `R → c | ⟨S⟩`, `S → s₁ | s₂`: rule `0` is `R` (production `0` is `c`,
production `1` references `S`), rule `1` is `S`, with two terminal productions. -/
abbrev shortcutGrammar : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p = 1 ∧ S = 1 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The shortcut grammar is productive: production `0` of each rule is terminal. -/
theorem shortcutGrammar_productive : shortcutGrammar.Productive := fun R =>
  .step (0 : Fin 2) fun S h => by simp at h

/-- The Diversity field of `S` is its production count `2`. -/
theorem shortcutGrammar_field_one : shortcutGrammar.diversityExportVector 1 = 2 := by
  rw [diversityExportVector_eq_n_of_forall_mult_eq_zero _ shortcutGrammar_productive
    (fun p S => by simp)]
  simp [Skeleton.n]

/-- `S` lies outside the component of `R` on the shortcut grammar. -/
theorem shortcutGrammar_one_notMem_component : (1 : Fin 2) ∉ Condensation.component shortcutGrammar
    0
    := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · obtain ⟨T, ⟨p, hp⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    simp at hp

/-- The count below a production of the shortcut grammar at any field. -/
theorem shortcutGrammar_below (pool : Fin 2 → ℝ) (R : Fin 2) (p : Fin 2) :
    Condensation.below shortcutGrammar pool R p = if R = 0 ∧ p = 1 then pool 1 else 1 := by
  unfold Condensation.below
  rw [Finset.prod_filter, Fin.prod_univ_two]
  fin_cases R <;> fin_cases p <;> simp [shortcutGrammar_one_notMem_component]

/-- The Diversity charge of the shortcut grammar: `1/2` on `R → ⟨S⟩`, `1` elsewhere. -/
theorem shortcutGrammar_diversityCharge (R p : Fin 2) :
    shortcutGrammar.diversityCharge R p = if R = 0 ∧ p = 1 then 1 / 2 else 1 := by
  rw [diversityCharge_eq, Condensation.charge, shortcutGrammar_below, shortcutGrammar_field_one]
  split_ifs <;> norm_num

/-- The block `{R → ⟨S⟩, S → s₁}` of the shortcut grammar, rooted at `R`: two production nodes,
no hole. -/
def shortcutBlock : BlockLift.Fragment shortcutGrammar 0 :=
  .node (1 : Fin 2) (fun S => match S with
    | 0 => fun i => (i : Fin 0).elim0
    | 1 => fun _ => .node (0 : Fin 2) (fun _ j => (j : Fin 0).elim0))

/-- The block set of the shortcut grammar: the one block `shortcutBlock`. -/
def shortcutBlocks : BlockLift.BlockSet shortcutGrammar :=
  {⟨0, shortcutBlock⟩}

/-- The shortcut block is a block of the block set, rooted at `R`. -/
theorem shortcutBlock_mem :
    shortcutBlock ∈ BlockLift.blocksAt shortcutGrammar shortcutBlocks 0 := by
  rw [BlockLift.mem_blocksAt]
  exact ⟨Finset.mem_singleton_self _, by decide⟩

/-- The shortcut block has no hole. -/
theorem shortcutBlock_frontierMult (S : Fin 2) : shortcutBlock.frontierMult S = 0 := by
  decide +revert

/-- The node sum of the Diversity charge over the shortcut block is `3/2`. -/
theorem shortcutBlock_nodeSum :
    shortcutBlock.nodeSum shortcutGrammar.diversityCharge = 3 / 2 := by
  simp [shortcutBlock, BlockLift.Fragment.nodeSum, shortcutGrammar_diversityCharge]
  norm_num

/-- The shortcut grammar lifted by its one block: `R` gains the production `R → s₁`. -/
noncomputable abbrev shortcutLifted : Skeleton (Fin 2) :=
  BlockLift.liftGraph shortcutGrammar shortcutBlocks

/-- The lifted production of the shortcut block. -/
abbrev shortcutProduction : shortcutLifted.Production 0 :=
  BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock shortcutBlock_mem

/-- On the lifted shortcut grammar, the count below `R → c` is `1` at any field. -/
theorem shortcutLifted_below_inl (pool : Fin 2 → ℝ) :
    Condensation.below shortcutLifted pool 0 (Sum.inl 0) = 1 := by
  rw [BlockLift.below_liftGraph_inl, shortcutGrammar_below]
  simp

/-- On the lifted shortcut grammar, the count below the lifted production is `1` at any field. -/
theorem shortcutLifted_below_production (pool : Fin 2 → ℝ) :
    Condensation.below shortcutLifted pool 0 shortcutProduction = 1 := by
  change Condensation.below shortcutLifted pool 0 (Sum.inr ⟨shortcutBlock, shortcutBlock_mem⟩) = 1
  rw [BlockLift.below_liftGraph_inr]
  simp [shortcutBlock_frontierMult]

/-- On the cut skeleton of the lifted shortcut grammar, `R → c` references nothing. -/
theorem shortcutLifted_cutMult_inl (S : Fin 2) :
    (Condensation.cutGraph shortcutLifted).mult 0 (Sum.inl 0) S = 0 := by
  have h : shortcutLifted.mult 0 (Sum.inl 0) S = 0 := by
    change (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 ∧ S = 1 then 1 else 0) = 0
    simp
  change ite _ _ _ = 0
  simp [h]

/-- On the cut skeleton of the lifted shortcut grammar, the lifted production references nothing. -/
theorem shortcutLifted_cutMult_production (S : Fin 2) :
    (Condensation.cutGraph shortcutLifted).mult 0 shortcutProduction S = 0 := by
  have h : shortcutLifted.mult 0 shortcutProduction S = 0 := shortcutBlock_frontierMult S
  change ite _ _ _ = 0
  simp [h]

/-- The value through `R → c` on the cut skeleton of the lifted shortcut grammar is its charge, at
any charge and any state. -/
theorem shortcutLifted_prodCharge_inl (γ : shortcutLifted.ProdFun) (x : Fin 2 → ℝ) :
    (Condensation.cutGraph shortcutLifted).prodCharge γ x (R := 0) (Sum.inl 0) = γ 0 (Sum.inl 0)
        := by
  unfold prodCharge
  rw [Finset.sum_eq_zero fun S _ => by erw [shortcutLifted_cutMult_inl S]; simp, add_zero]

/-- The value through the lifted production on the cut skeleton of the lifted shortcut grammar is
its charge, at any charge and any state. -/
theorem shortcutLifted_prodCharge_production (γ : shortcutLifted.ProdFun) (x : Fin 2 → ℝ) :
    (Condensation.cutGraph shortcutLifted).prodCharge γ x shortcutProduction = γ 0
        shortcutProduction
        := by
  unfold prodCharge
  rw [Finset.sum_eq_zero fun S _ => by erw [shortcutLifted_cutMult_production S]; simp, add_zero]

/-- On the cut skeleton of the lifted shortcut grammar, at the charge read from the Diversity field
of the shortcut grammar and at equal shares, the lifted production is priced like `R → c`. -/
theorem shortcutLifted_chart_eq :
    (Condensation.cutGraph shortcutLifted).chart
        (Condensation.charge shortcutLifted shortcutGrammar.diversityExportVector)
        shortcutLifted.equalShares 0 (Sum.inl 0) =
      (Condensation.cutGraph shortcutLifted).chart
        (Condensation.charge shortcutLifted shortcutGrammar.diversityExportVector)
        shortcutLifted.equalShares 0 shortcutProduction := by
  unfold chart pricingOutput chargedPAtShares
  rw [shortcutLifted_prodCharge_inl, shortcutLifted_prodCharge_production]
  unfold Condensation.charge
  rw [shortcutLifted_below_inl, shortcutLifted_below_production]
  rfl

/-- On the lifted shortcut grammar, the block charge of the lifted production is `3/2`: the
Diversity charge of the shortcut grammar summed over the block. -/
theorem shortcutLifted_liftCharge_production :
    BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge 0
      shortcutProduction = 3 / 2 :=
  shortcutBlock_nodeSum

/-- On the cut skeleton of the lifted shortcut grammar, at the block charge read from the Diversity
charge of the shortcut grammar and at equal shares, `R → c` and the lifted production are priced
`3/2 : 1`. -/
theorem shortcutLifted_liftChart_div :
    (Condensation.cutGraph shortcutLifted).chart
        (BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge)
        shortcutLifted.equalShares 0 (Sum.inl 0) /
      (Condensation.cutGraph shortcutLifted).chart
        (BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge)
        shortcutLifted.equalShares 0 shortcutProduction = 3 / 2 := by
  have hprod := BlockLift.liftGraph_productive shortcutGrammar shortcutBlocks
    shortcutGrammar_productive
  have hγ : (Condensation.cutGraph shortcutLifted).IsPositiveCharge
      (BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge) :=
    fun R p => BlockLift.liftCharge_diversityCharge_pos shortcutGrammar shortcutBlocks R p
  have hm : (Condensation.cutGraph shortcutLifted).IsUnnormalizedShares shortcutLifted.equalShares
      :=
    fun _ _ => one_pos
  have hW := UnnormalizedSharePricing.nonnegFixedPoint_pos
      hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
      (Condensation.cutGraph_productive _ hprod)) 0
  have hn : ((Condensation.cutGraph shortcutLifted).n 0 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 ((Condensation.cutGraph shortcutLifted).n_ne_zero 0)
  unfold chart pricingOutput chargedPAtShares
  rw [shortcutLifted_prodCharge_inl, shortcutLifted_prodCharge_production]
  erw [shortcutLifted_liftCharge_production, BlockLift.liftCharge_inl,
      shortcutGrammar_diversityCharge]
  simp only [equalShares, unitCharge]
  field_simp
  norm_num
  exact hW.ne'

/-- The mask of the shortcut grammar keeping both productions of `R` and only `s₁` at `S`. -/
abbrev shortcutMask : ∀ R : Fin 2, Finset (shortcutGrammar.Production R) := fun R =>
  match R with
  | 0 => Finset.univ
  | 1 => {0}

/-- The mask of the shortcut grammar keeps production `0` of every rule. -/
theorem zero_mem_shortcutMask (R : Fin 2) : (0 : Fin 2) ∈ shortcutMask R := by
  fin_cases R <;> simp

/-- The mask of the shortcut grammar keeps a production at every rule: it is a kept set. -/
theorem isKeptSet_shortcutMask : shortcutGrammar.IsKeptSet shortcutMask := fun R =>
  ⟨0, zero_mem_shortcutMask R⟩

/-- The masked shortcut grammar is productive. -/
theorem shortcutMasked_productive :
    (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).Productive := fun R =>
  .step ⟨0, zero_mem_shortcutMask R⟩ fun S h => by simp [maskSub] at h

/-- On the masked shortcut grammar, `S` keeps one production and its Diversity field is `1`. -/
theorem shortcutMasked_field_one :
    (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).diversityExportVector 1 =
      1 := by
  rw [diversityExportVector_eq_n_of_forall_mult_eq_zero _ shortcutMasked_productive
    (fun p S => by simp [maskSub])]
  simp only [Skeleton.n, maskSub]
  rw [Nat.cast_eq_one]
  rfl

/-- On the masked shortcut grammar, `S` lies outside the component of `R`. -/
theorem shortcutMasked_one_notMem_component :
    (1 : Fin 2) ∉
      Condensation.component
        (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩) 0 := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · obtain ⟨T, ⟨p, hp⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    simp [maskSub] at hp

/-- On the masked shortcut grammar, the Diversity charge of `R → ⟨S⟩` is `1`. -/
theorem shortcutMasked_diversityCharge :
    (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).diversityCharge 0
      ⟨1, Finset.mem_univ _⟩ = 1 := by
  rw [diversityCharge_eq]
  unfold Condensation.charge Condensation.below
  rw [Finset.prod_filter, Fin.prod_univ_two]
  have h0 :
      (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).mult 0
        ⟨1, Finset.mem_univ _⟩ 0 = 0 := by
    simp [maskSub]
  have h1 :
      (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).mult 0
        ⟨1, Finset.mem_univ _⟩ 1 = 1 := by
    simp [maskSub]
  rw [h0, h1]
  simp [shortcutMasked_one_notMem_component, shortcutMasked_field_one]

/-- **The block charge is not the Diversity charge of a lifted production.** On the shortcut
grammar the Diversity charge is `1/2` on `R → ⟨S⟩` and `1` elsewhere. Lifting the block
`{R → ⟨S⟩, S → s₁}` adds a production of `R` that, like `R → c`, has `below = 1` at the frozen
field, is charged `1` by the Diversity formula at that field and is priced like `R → c` at equal
shares on the cut skeleton; its block charge is `3/2`, at which the two exits are priced
`3/2 : 1`. -/
theorem shortcut_liftWitness :
    shortcutGrammar.diversityCharge 0 1 = 1 / 2 ∧ shortcutGrammar.diversityCharge 0 0 = 1 ∧
    (∀ q : shortcutGrammar.Production 1, shortcutGrammar.diversityCharge 1 q = 1) ∧
    ∃ hβ : shortcutBlock ∈ BlockLift.blocksAt shortcutGrammar shortcutBlocks 0,
      Condensation.below shortcutLifted shortcutGrammar.diversityExportVector 0 (Sum.inl 0) = 1 ∧
      Condensation.below shortcutLifted shortcutGrammar.diversityExportVector 0
          (BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock hβ) = 1 ∧
      Condensation.charge shortcutLifted shortcutGrammar.diversityExportVector 0
          (BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock hβ) = 1 ∧
      (Condensation.cutGraph shortcutLifted).chart
          (Condensation.charge shortcutLifted shortcutGrammar.diversityExportVector)
          shortcutLifted.equalShares 0 (Sum.inl 0) =
        (Condensation.cutGraph shortcutLifted).chart
          (Condensation.charge shortcutLifted shortcutGrammar.diversityExportVector)
          shortcutLifted.equalShares 0
          (BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock hβ) ∧
      BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge 0
          (BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock hβ) = 3 / 2 ∧
      (Condensation.cutGraph shortcutLifted).chart
          (BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge)
          shortcutLifted.equalShares 0 (Sum.inl 0) /
        (Condensation.cutGraph shortcutLifted).chart
          (BlockLift.liftCharge shortcutGrammar shortcutBlocks shortcutGrammar.diversityCharge)
          shortcutLifted.equalShares 0
          (BlockLift.blockProduction shortcutGrammar shortcutBlocks shortcutBlock hβ) = 3 / 2 := by
  refine ⟨by rw [shortcutGrammar_diversityCharge]; simp,
    by rw [shortcutGrammar_diversityCharge]; simp,
    fun q => by rw [shortcutGrammar_diversityCharge]; simp, shortcutBlock_mem,
    shortcutLifted_below_inl _, shortcutLifted_below_production _, ?_, shortcutLifted_chart_eq,
    shortcutLifted_liftCharge_production, shortcutLifted_liftChart_div⟩
  unfold Condensation.charge
  rw [shortcutLifted_below_production, inv_one]

/-- **The Diversity charge is not data.** On the shortcut grammar the charge of `R → ⟨S⟩` is
`1/2`; on the mask keeping only `s₁` at `S`, with its own Diversity field, it is `1`. -/
theorem shortcut_maskWitness :
    shortcutGrammar.diversityCharge 0 1 = 1 / 2 ∧
    ∃ p : (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).Production 0, p.1 = 1 ∧
      (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).diversityCharge 0 p = 1 :=
  ⟨by rw [shortcutGrammar_diversityCharge]; simp, ⟨1, Finset.mem_univ _⟩, rfl,
    shortcutMasked_diversityCharge⟩

/-- The self-tripling grammar `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t₁ | … | t₄`: rule `0` is `A`
(production `0` is `a`, production `1` references `T` once and `A` twice), rule `1` is `T`, with
four terminal productions. -/
abbrev tripleGrammar : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 2 else 4)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p.val = 1 then (if S = 0 then 2 else 1) else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- Production counts of the self-tripling grammar. -/
theorem tripleGrammar_n (R : Fin 2) : tripleGrammar.n R = if R = 0 then 2 else 4 := by
  simp [Skeleton.n]

/-- The self-tripling grammar is productive: production `0` of each rule is terminal. -/
theorem tripleGrammar_productive : tripleGrammar.Productive := fun R =>
  .step ⟨0, by split_ifs <;> norm_num⟩ fun S h => by simp at h

/-- On the self-tripling grammar, the Diversity field of `T` is its production count `4`. -/
theorem tripleGrammar_field_one : tripleGrammar.diversityExportVector 1 = 4 := by
  rw [diversityExportVector_eq_n_of_forall_mult_eq_zero _ tripleGrammar_productive
    (fun p S => by simp), tripleGrammar_n]
  norm_num

/-- `T` lies outside the component of `A` on the self-tripling grammar. -/
theorem tripleGrammar_one_notMem_component : (1 : Fin 2) ∉ Condensation.component tripleGrammar 0
    := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · obtain ⟨T, ⟨p, hp⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    simp at hp

/-- The count below a production of the self-tripling grammar at any field. -/
theorem tripleGrammar_below (pool : Fin 2 → ℝ) (R : Fin 2) (p : tripleGrammar.Production R) :
    Condensation.below tripleGrammar pool R p = if R = 0 ∧ p.val = 1 then pool 1 else 1 := by
  unfold Condensation.below
  rw [Finset.prod_filter, Fin.prod_univ_two]
  by_cases hR : R = 0
  · subst hR
    by_cases hp : p.val = 1 <;> simp [hp, tripleGrammar_one_notMem_component]
  · simp [hR]

/-- The Diversity charge of the self-tripling grammar: `1/4` on the stay of `A`, `1` elsewhere. -/
theorem tripleGrammar_diversityCharge (R : Fin 2) (p : tripleGrammar.Production R) :
    tripleGrammar.diversityCharge R p = if R = 0 ∧ p.val = 1 then 1 / 4 else 1 := by
  rw [diversityCharge_eq, Condensation.charge, tripleGrammar_below, tripleGrammar_field_one]
  by_cases h : R = 0 ∧ p.val = 1
  · rw [if_pos h, if_pos h]
    norm_num
  · rw [if_neg h, if_neg h, inv_one]

/-- The cut skeleton of the self-tripling grammar keeps only the two references to `A`. -/
theorem tripleGrammar_cutMult (R : Fin 2) (p : tripleGrammar.Production R) (S : Fin 2) :
    (Condensation.cutGraph tripleGrammar).mult R p S =
      if R = 0 ∧ p.val = 1 ∧ S = 0 then 2 else 0 := by
  change ite _ _ _ = _
  by_cases hR : R = 0
  · subst hR
    fin_cases S
    · simp
    · simp [tripleGrammar_one_notMem_component]
  · simp [hR]

/-- The cut operator of the self-tripling grammar at `A`, at the Diversity charge and equal shares.
-/
theorem tripleGrammar_cutPhi_zero (x : Fin 2 → ℝ) :
    (Condensation.cutGraph tripleGrammar).chargedPhiAtShares tripleGrammar.diversityCharge
      tripleGrammar.equalShares x 0 = 2 / (1 + (1 / 4 + 2 * x 0)⁻¹) := by
  change (if Fintype.card (Fin 2) = 0 then 0 else (Fintype.card (Fin 2) : ℝ) /
    ∑ p : Fin 2, 1 * (tripleGrammar.diversityCharge 0 p +
      ∑ S, ((Condensation.cutGraph tripleGrammar).mult 0 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_cutMult, tripleGrammar_diversityCharge, Fin.sum_univ_two]

/-- The cut operator of the self-tripling grammar at `T`, at the Diversity charge and equal shares.
-/
theorem tripleGrammar_cutPhi_one (x : Fin 2 → ℝ) :
    (Condensation.cutGraph tripleGrammar).chargedPhiAtShares tripleGrammar.diversityCharge
      tripleGrammar.equalShares x 1 = 1 := by
  change (if Fintype.card (Fin 4) = 0 then 0 else (Fintype.card (Fin 4) : ℝ) /
    ∑ p : Fin 4, 1 * (tripleGrammar.diversityCharge 1 p +
      ∑ S, ((Condensation.cutGraph tripleGrammar).mult 1 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_cutMult, tripleGrammar_diversityCharge]

/-- The operator of the self-tripling grammar itself at `A`, at the Diversity charge and equal
shares. -/
theorem tripleGrammar_phi_zero (x : Fin 2 → ℝ) :
    tripleGrammar.chargedPhiAtShares tripleGrammar.diversityCharge tripleGrammar.equalShares x 0 =
      2 / (1 + (1 / 4 + (2 * x 0 + x 1))⁻¹) := by
  change (if Fintype.card (Fin 2) = 0 then 0 else (Fintype.card (Fin 2) : ℝ) /
    ∑ p : Fin 2, 1 * (tripleGrammar.diversityCharge 0 p +
      ∑ S, (tripleGrammar.mult 0 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_diversityCharge, Fin.sum_univ_two]

/-- The operator of the self-tripling grammar itself at `T`, at the Diversity charge and equal
shares. -/
theorem tripleGrammar_phi_one (x : Fin 2 → ℝ) :
    tripleGrammar.chargedPhiAtShares tripleGrammar.diversityCharge tripleGrammar.equalShares
        x 1 = 1 := by
  change (if Fintype.card (Fin 4) = 0 then 0 else (Fintype.card (Fin 4) : ℝ) /
    ∑ p : Fin 4, 1 * (tripleGrammar.diversityCharge 1 p +
      ∑ S, (tripleGrammar.mult 1 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_diversityCharge]

/-- The root solved charge of the self-tripling grammar at the Diversity charge and equal shares on
its cut skeleton, the positive root of `8x² − 11x − 2 = 0`. -/
noncomputable def cutRoot : ℝ := (11 + Real.sqrt 185) / 16

/-- The root solved charge of the self-tripling grammar at the Diversity charge and equal shares on
the grammar itself, with the reference to `T` priced in: the positive root of `8x² − 7x − 10 = 0`.
-/
noncomputable def pricedRoot : ℝ := (7 + Real.sqrt 369) / 16

/-- The cut root solved charge of the self-tripling grammar is positive. -/
theorem cutRoot_pos : 0 < cutRoot := by
  unfold cutRoot
  positivity

/-- The priced-in root solved charge of the self-tripling grammar is positive. -/
theorem pricedRoot_pos : 0 < pricedRoot := by
  unfold pricedRoot
  positivity

/-- The cut root solved charge `x` of the self-tripling grammar solves `2/x = 1 + 1/(1/4 + 2x)`. -/
theorem cutRoot_fixed : 2 / (1 + (1 / 4 + 2 * cutRoot)⁻¹) = cutRoot := by
  have hs : Real.sqrt 185 ^ 2 = 185 := Real.sq_sqrt (by norm_num)
  have hw := cutRoot_pos
  have ha : 0 < 1 / 4 + 2 * cutRoot := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  unfold cutRoot
  nlinarith [hs]

/-- The priced-in root solved charge solves `2/x = 1 + 1/(1/4 + 2x + 1)`. -/
theorem pricedRoot_fixed : 2 / (1 + (1 / 4 + (2 * pricedRoot + 1))⁻¹) = pricedRoot := by
  have hs : Real.sqrt 369 ^ 2 = 369 := Real.sq_sqrt (by norm_num)
  have hw := pricedRoot_pos
  have ha : 0 < 1 / 4 + (2 * pricedRoot + 1) := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  unfold pricedRoot
  nlinarith [hs]

/-- The Diversity base solved charges of the self-tripling grammar. -/
theorem tripleGrammar_diversityBase_solvedCharge :
    tripleGrammar.diversityBase.solvedCharge = fun R => if R = 0 then cutRoot else 1 := by
  have hγ : (Condensation.cutGraph tripleGrammar).IsPositiveCharge tripleGrammar.diversityCharge :=
    fun R p => tripleGrammar.diversityCharge_pos R p
  have hm : (Condensation.cutGraph tripleGrammar).IsUnnormalizedShares tripleGrammar.equalShares :=
    fun _ _ => one_pos
  have hfix : (Condensation.cutGraph
      tripleGrammar).IsNonnegFixedPoint tripleGrammar.diversityCharge
      tripleGrammar.equalShares (fun R => if R = 0 then cutRoot else 1) := by
    refine ⟨fun R => ?_, fun R => ?_⟩
    · dsimp only
      split_ifs
      · exact cutRoot_pos.le
      · exact zero_le_one
    · fin_cases R
      · simpa [tripleGrammar_cutPhi_zero] using cutRoot_fixed
      · simp [tripleGrammar_cutPhi_one]
  rw [diversityBase_solvedCharge, diversityChargedLfp_eq, ← diversityCharge_eq]
  exact ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ
      hm hfix

/-- The solved charges of the self-tripling grammar itself at the Diversity charge and equal shares.
-/
theorem tripleGrammar_chargedLfp :
    tripleGrammar.chargedLfp tripleGrammar.diversityCharge tripleGrammar.equalShares =
      fun R => if R = 0 then pricedRoot else 1 := by
  have hγ : tripleGrammar.IsPositiveCharge tripleGrammar.diversityCharge :=
    fun R p => tripleGrammar.diversityCharge_pos R p
  have hm : tripleGrammar.IsUnnormalizedShares tripleGrammar.equalShares := fun _ _ => one_pos
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm
    ⟨fun R => ?_, fun R => ?_⟩
  · dsimp only
    split_ifs
    · exact pricedRoot_pos.le
    · exact zero_le_one
  · fin_cases R
    · simpa [tripleGrammar_phi_zero] using pricedRoot_fixed
    · simp [tripleGrammar_phi_one]

/-- The base stay probability of `A` on the self-tripling grammar, through the cut root solved
charge. -/
theorem tripleGrammar_baseRow :
    tripleGrammar.diversityBase.rows 0 1 = cutRoot / (2 * (1 / 4 + 2 * cutRoot)) := by
  rw [diversityBase_rows, diversityRows_apply]
  change 1 * tripleGrammar.diversityChargedLfp tripleGrammar.diversityExportVector
      tripleGrammar.equalShares 0 /
    ((tripleGrammar.n 0 : ℝ) * (tripleGrammar.diversityCharge 0 1 +
      ∑ S, ((Condensation.cutGraph tripleGrammar).mult 0 (1 : tripleGrammar.Production 0) S : ℝ) *
        tripleGrammar.diversityChargedLfp tripleGrammar.diversityExportVector
            tripleGrammar.equalShares S)) = _
  rw [← diversityBase_solvedCharge, tripleGrammar_diversityBase_solvedCharge, tripleGrammar_n,
    tripleGrammar_diversityCharge]
  simp [Fin.sum_univ_two, tripleGrammar_cutMult]

/-- The priced-in stay probability of `A` on the self-tripling grammar, at the Diversity charge and
equal shares, through the priced-in root solved charge. -/
theorem tripleGrammar_pricedRow :
    tripleGrammar.chart tripleGrammar.diversityCharge tripleGrammar.equalShares 0 1 =
      pricedRoot / (2 * (1 / 4 + (2 * pricedRoot + 1))) := by
  rw [chart_eq, pricingOutput_apply, tripleGrammar_chargedLfp]
  change 1 * _ / ((tripleGrammar.n 0 : ℝ) * (tripleGrammar.diversityCharge 0 1 +
      ∑ S, (tripleGrammar.mult 0 1 S : ℝ) * _)) = _
  rw [tripleGrammar_n, tripleGrammar_diversityCharge]
  simp [Fin.sum_univ_two]

/-- Decimal bounds on the cut root solved charge. -/
theorem cutRoot_bounds : 1.5375875 < cutRoot ∧ cutRoot < 1.53759375 := by
  have hl : (13.6014 : ℝ) < Real.sqrt 185 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 185 < 13.6015 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold cutRoot
  constructor <;> linarith

/-- Decimal bounds on the priced-in root solved charge of the self-tripling grammar. -/
theorem pricedRoot_bounds : 1.63808125 < pricedRoot ∧ pricedRoot < 1.6380875 := by
  have hl : (19.2093 : ℝ) < Real.sqrt 369 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 369 < 19.2094 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold pricedRoot
  constructor <;> linarith

/-- The base stay probability of the self-tripling grammar is `0.2312` to within half a unit in the
last digit. -/
theorem abs_cutRow_sub_lt : |cutRoot / (2 * (1 / 4 + 2 * cutRoot)) - 0.2312| < 0.00005 := by
  obtain ⟨hl, hu⟩ := cutRoot_bounds
  have hd : 0 < 2 * (1 / 4 + 2 * cutRoot) := by linarith
  rw [abs_sub_lt_iff]
  constructor
  · have := (div_lt_iff₀ hd).2 (show cutRoot < (0.00005 + 0.2312) * (2 * (1 / 4 + 2 * cutRoot))
      by linarith)
    linarith
  · have := (lt_div_iff₀ hd).2 (show (0.2312 - 0.00005) * (2 * (1 / 4 + 2 * cutRoot)) < cutRoot
      by linarith)
    linarith

/-- The priced-in stay probability of the self-tripling grammar is `0.1810` to within half a unit in
the last digit. -/
theorem abs_pricedRow_sub_lt :
    |pricedRoot / (2 * (1 / 4 + (2 * pricedRoot + 1))) - 0.1810| < 0.00005 := by
  obtain ⟨hl, hu⟩ := pricedRoot_bounds
  have hd : 0 < 2 * (1 / 4 + (2 * pricedRoot + 1)) := by linarith
  rw [abs_sub_lt_iff]
  constructor
  · have := (div_lt_iff₀ hd).2
      (show pricedRoot < (0.00005 + 0.1810) * (2 * (1 / 4 + (2 * pricedRoot + 1))) by linarith)
    linarith
  · have := (lt_div_iff₀ hd).2
      (show (0.1810 - 0.00005) * (2 * (1 / 4 + (2 * pricedRoot + 1))) < pricedRoot by linarith)
    linarith

/-- **Cut, not priced-in.** On the self-tripling grammar the Diversity base has root solved charge
`(11 + √185)/16 ≈ 1.5376` and stay probability `≈ 0.2312`; the solve of the grammar itself at the
Diversity charge and equal shares, the reference to `T` priced in, has root solved charge
`(7 + √369)/16 ≈ 1.6381` and stay probability `≈ 0.1810`, so its output is not the base law. -/
theorem triple_cutWitness :
    tripleGrammar.diversityBase.solvedCharge 0 = (11 + Real.sqrt 185) / 16 ∧
    |tripleGrammar.diversityBase.solvedCharge 0 - 1.5376| < 0.00005 ∧
    |tripleGrammar.diversityBase.rows 0 1 - 0.2312| < 0.00005 ∧
    tripleGrammar.chargedLfp tripleGrammar.diversityCharge tripleGrammar.equalShares 0 =
      (7 + Real.sqrt 369) / 16 ∧
    |tripleGrammar.chargedLfp tripleGrammar.diversityCharge
        tripleGrammar.equalShares 0 - 1.6381| < 0.00005 ∧
    |tripleGrammar.chart tripleGrammar.diversityCharge tripleGrammar.equalShares 0 1 -
        0.1810| < 0.00005 ∧
    tripleGrammar.chart tripleGrammar.diversityCharge tripleGrammar.equalShares ≠
      tripleGrammar.diversityBase.rows := by
  have hW : tripleGrammar.diversityBase.solvedCharge 0 = cutRoot := by
    rw [tripleGrammar_diversityBase_solvedCharge]
    rfl
  have hW' : tripleGrammar.chargedLfp tripleGrammar.diversityCharge
      tripleGrammar.equalShares 0 = pricedRoot := by
    rw [tripleGrammar_chargedLfp]
    rfl
  obtain ⟨hl, hu⟩ := cutRoot_bounds
  obtain ⟨hl', hu'⟩ := pricedRoot_bounds
  have hbase := abs_cutRow_sub_lt
  have hpriced := abs_pricedRow_sub_lt
  rw [← tripleGrammar_baseRow] at hbase
  rw [← tripleGrammar_pricedRow] at hpriced
  refine ⟨hW, ?_, hbase, hW', ?_, hpriced, fun h => ?_⟩
  · rw [hW, abs_sub_lt_iff]
    constructor <;> linarith
  · rw [hW', abs_sub_lt_iff]
    constructor <;> linarith
  · rw [h] at hpriced
    rw [abs_sub_lt_iff] at hbase hpriced
    linarith [hbase.2, hpriced.1]

end FrozenChargeWitness

namespace UniformCostFamily

open FrozenChargeWitness in
/-- **The Diversity family is not a data family** (rules in `Type`). On the witness skeleton
`R → c | ⟨S⟩`, `S → s₁ | s₂` the production `R → ⟨S⟩` (surcharge `0`, one reference) is charged
`1/2`; on the mask keeping only `s₁` at `S` the same production is charged `1`. -/
theorem not_isDataFamily_diversity : ¬ UniformCostFamily.diversity.{0}.IsDataFamily := by
  intro h
  obtain ⟨h₁, p, hp, h₂⟩ := shortcut_maskWitness
  have := h.charge_eq_of_content_eq shortcutGrammar
    (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩)
    (R := 0) (R' := 0) 1 p (by simp [Skeleton.maskSub]) (by simp [Skeleton.maskSub, hp])
  change shortcutGrammar.diversityCharge 0 1 =
    (shortcutGrammar.maskSub ⟨shortcutMask, isKeptSet_shortcutMask⟩).diversityCharge 0 p at this
  rw [h₁, h₂] at this
  norm_num at this

end UniformCostFamily

end PricedGrammars
