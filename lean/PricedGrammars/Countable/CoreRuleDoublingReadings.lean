/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleDoubling
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.RowScaledTaboo

/-!
# What the core-rule doubling move changes at the core rule

The core-rule doubling move at a rule `o` adjoins `o → ⟨o⟩⟨o⟩` at probability `t` and scales the
other productions of `o` by `1 − t` (`CountableSkeleton.ProperLaw.coreRuleDoublingLaw`, a law of the
doubled skeleton, read and never installed). At the core rule `o` it moves the first-return mass to
`2t + (1 − t) frm_o(1)`, where `M_Q(o, o) < ∞`, and at `t < 1` it keeps the block data: the block
growth rate `ρ_blk(o)`, whether the block series `bg_o(1)` is finite, and whether the unfinished
mass at `{o}` is positive (it is multiplied by `1 − t`).

## Main results

* `CountableSkeleton.firstReturnMass_coreRuleDoublingLaw` — `t ≤ 1`, `M_Q(o, o) < ∞`:
  `frm'_o(1) = 2t + (1 − t) frm_o(1)`.
* `CountableSkeleton.exists_firstReturnMass_coreRuleDoublingLaw_eq` — `M_Q(o, o) < ∞`: every value
  in `[frm_o(1), 2)` is reached at some `t < 1`.
* `CountableSkeleton.blockGrowthRate_coreRuleDoublingLaw` — `t < 1`: `ρ'_blk(o) = ρ_blk(o)`.
* `CountableSkeleton.evalENNReal_tabooRowSumSeries_coreRuleDoublingLaw_eq_top_iff` — `t < 1`:
  `bg'_o(1) = ∞ ⇔ bg_o(1) = ∞`.
* `CountableSkeleton.unfinishedMass_coreRuleDoublingLaw` — `t ≤ 1`:
  `em'_{{o}}(o) = (1 − t) em_{{o}}(o)`.

## Modeling decisions

* The doubled law lives on the doubled skeleton `CountableSkeleton.coreRuleDoubling G o`, over the
  same rules; its mean matrix agrees with that of `Q` off the row of `o` and is `1 − t` times it on
  that row off the column of `o`, which is what the readings at `o` use
  (`NonnegKernel.taboo_pow_succ_apply_of_rowScale`).
* The row mass at `{o}` is the finishing probability of the killed region; the unfinished mass is
  one minus it.

## Scope

* The identities are at the core rule `o` only; nothing is claimed at the other rules. Which
  combinations of the coordinates occur is
  `CountableSkeleton.CoreRuleCombinationsWitness.coreRuleCombinations_occur`.

## Tags

countable skeleton, core rule, doubling move, first-return mass, block growth rate, unfinished mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw} {o : V} {t : ℝ≥0∞}

/-- Off the row of `o` the doubled law's mean matrix is that of `Q`, and on it, off the column of
`o`, it is `1 − t` times it. -/
theorem ProperLaw.meanMatrix_coreRuleDoublingLaw_rowScale (ht : t ≤ 1) :
    (∀ R, R ≠ o → ∀ S, (G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht).rows R S =
      G.meanMatrix Q.rows R S) ∧
    (∀ S, S ≠ o → (G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht).rows o S =
      (1 - t) * G.meanMatrix Q.rows o S) := by
  classical
  refine ⟨fun R hR S => ProperLaw.meanMatrix_coreRuleDoublingLaw_of_ne ht hR S, fun S hS => ?_⟩
  rw [ProperLaw.meanMatrix_coreRuleDoublingLaw_self ht, if_neg hS, mul_zero, add_zero]

/-- **The doubling move moves the first-return mass at `o` to `2t + (1 − t) frm_o(1)`** (for
`t ≤ 1` and a finite mean `M_Q(o, o)`). -/
theorem firstReturnMass_coreRuleDoublingLaw (ht : t ≤ 1) (hoo : G.meanMatrix Q.rows o o ≠ ⊤) :
    (G.coreRuleDoubling o).firstReturnMass (Q.coreRuleDoublingLaw o ht).rows o =
      2 * t + (1 - t) * G.firstReturnMass Q.rows o := by
  classical
  obtain ⟨hrow, hself⟩ := ProperLaw.meanMatrix_coreRuleDoublingLaw_rowScale (Q := Q) (o := o) ht
  have h := NonnegKernel.evalENNReal_firstReturnSeries_add_of_rowScale hrow hself 1
  rw [ProperLaw.meanMatrix_coreRuleDoublingLaw_self ht, if_pos rfl] at h
  simp only [mul_one] at h
  rw [firstReturnMass_eq, firstReturnMass_eq]
  have hfin : (1 - t) * G.meanMatrix Q.rows o o ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hoo
  refine (ENNReal.add_left_inj hfin).mp ?_
  rw [h]
  ring

/-- **The doubling move reaches every first-return mass in `[frm_o(1), 2)`**: for a finite mean
`M_Q(o, o)` and every `v` with `frm_o(1) ≤ v < 2` some `t < 1` gives `frm'_o(1) = v`. -/
theorem exists_firstReturnMass_coreRuleDoublingLaw_eq (hoo : G.meanMatrix Q.rows o o ≠ ⊤)
    {v : ℝ≥0∞} (hfv : G.firstReturnMass Q.rows o ≤ v) (hv : v < 2) :
    ∃ (t : ℝ≥0∞) (ht : t < 1),
      (G.coreRuleDoubling o).firstReturnMass (Q.coreRuleDoublingLaw o ht.le).rows o = v := by
  have hv2 : v ≠ ⊤ := ne_top_of_lt hv
  have hf2 : G.firstReturnMass Q.rows o ≠ ⊤ := ne_top_of_le_ne_top hv2 hfv
  lift v to ℝ≥0 using hv2
  set f := G.firstReturnMass Q.rows o with hfdef
  lift f to ℝ≥0 using hf2 with f' hf'
  have hfv' : f' ≤ v := by exact_mod_cast hfv
  have hv' : (v : ℝ) < 2 := by
    have : v < 2 := by exact_mod_cast hv
    exact_mod_cast this
  have hfv'' : (f' : ℝ) ≤ v := by exact_mod_cast hfv'
  have hnn : 0 ≤ ((v : ℝ) - f') / (2 - f') := div_nonneg (by linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (((v : ℝ) - f') / (2 - f')) with htdef
  have htc : (t : ℝ) = ((v : ℝ) - f') / (2 - f') := Real.coe_toNNReal _ hnn
  have ht1 : t < 1 := by
    rw [← NNReal.coe_lt_coe, htc, NNReal.coe_one, div_lt_one (by linarith)]
    linarith
  refine ⟨t, by exact_mod_cast ht1, ?_⟩
  rw [firstReturnMass_coreRuleDoublingLaw _ hoo, ← hfdef, ← ENNReal.coe_one,
    ← ENNReal.coe_sub, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub ht1.le]
  rw [htc]
  have h2 : (2 : ℝ) - f' ≠ 0 := by linarith
  field_simp
  ring

/-- **The doubling move at `t < 1` keeps the block growth rate at `o`.** -/
theorem blockGrowthRate_coreRuleDoublingLaw (ht : t < 1) :
    (G.coreRuleDoubling o).blockGrowthRate (Q.coreRuleDoublingLaw o ht.le).rows o =
      G.blockGrowthRate Q.rows o := by
  obtain ⟨hrow, hself⟩ := ProperLaw.meanMatrix_coreRuleDoublingLaw_rowScale (Q := Q) (o := o) ht.le
  rw [blockGrowthRate_eq, blockGrowthRate_eq]
  exact NonnegKernel.coeffGrowthRate_tabooRowSumSeries_of_rowScale hrow hself
    (tsub_pos_of_lt ht).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)

/-- **The doubling move at `t < 1` keeps the finiteness of the block series at one.** -/
theorem evalENNReal_tabooRowSumSeries_coreRuleDoublingLaw_eq_top_iff (ht : t < 1) :
    evalENNReal (((G.coreRuleDoubling o).meanMatrix
        (Q.coreRuleDoublingLaw o ht.le).rows).tabooRowSumSeries o) 1 = ⊤ ↔
      evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries o) 1 = ⊤ := by
  obtain ⟨hrow, hself⟩ := ProperLaw.meanMatrix_coreRuleDoublingLaw_rowScale (Q := Q) (o := o) ht.le
  exact NonnegKernel.evalENNReal_tabooRowSumSeries_eq_top_iff_of_rowScale hrow hself
    (tsub_pos_of_lt ht).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top) 1

/-! ### The unfinished mass at the core rule -/

/-- The killed region's tree system of the doubled law at a rule other than `o` is that of `Q`. -/
theorem generatingMap_killedRegion_coreRuleDoublingLaw_of_ne (ht : t ≤ 1) (s : V → ℝ≥0∞)
    {R : V} (hR : R ≠ o) :
    ((G.coreRuleDoubling o).killedRegion {o}).generatingMap (Q.coreRuleDoublingLaw o ht).rows s R =
      (G.killedRegion {o}).generatingMap Q.rows s R := by
  rw [generatingMap_apply, generatingMap_apply, tsum_coreRuleDoubling_of_ne hR]
  refine tsum_congr fun p => ?_
  rw [ProperLaw.coreRuleDoublingLaw_rows, coreRuleDoublingRows_inl, if_neg hR, one_mul]
  rfl

/-- The killed region's tree system of the doubled law at `o` is `t + (1 − t)` times that of
`Q`. -/
theorem generatingMap_killedRegion_coreRuleDoublingLaw_self (ht : t ≤ 1) (s : V → ℝ≥0∞) :
    ((G.coreRuleDoubling o).killedRegion {o}).generatingMap (Q.coreRuleDoublingLaw o ht).rows s o =
      t + (1 - t) * (G.killedRegion {o}).generatingMap Q.rows s o := by
  rw [generatingMap_apply, generatingMap_apply, tsum_coreRuleDoubling_self, add_comm,
    ← ENNReal.tsum_mul_left]
  congr 1
  · rw [ProperLaw.coreRuleDoublingLaw_rows, coreRuleDoublingRows_inr]
    simp [Finsupp.filter_single_of_neg]
  · refine tsum_congr fun p => ?_
    rw [ProperLaw.coreRuleDoublingLaw_rows, coreRuleDoublingRows_inl, if_pos rfl, mul_assoc]
    rfl

/-- The killed region's tree system at `{o}` does not read the value at `o`. -/
theorem generatingMap_killedRegion_congr_of_eqOn (Q' : ∀ R, G.Production R → ℝ≥0∞)
    {s s' : V → ℝ≥0∞} (h : ∀ S, S ≠ o → s S = s' S) (R : V) :
    (G.killedRegion {o}).generatingMap Q' s R = (G.killedRegion {o}).generatingMap Q' s' R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  congr 1
  refine Finsupp.prod_congr fun S hS => ?_
  have hS' : S ≠ o := by
    intro hSo
    rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_pos (by simp [hSo])] at hS
    exact hS rfl
  rw [h S hS']

/-- **The doubling move puts row mass `t + (1 − t) rm_{{o}}(o)` at `o`.** -/
theorem rowMass_coreRuleDoublingLaw (ht : t ≤ 1) :
    (G.coreRuleDoubling o).rowMass (Q.coreRuleDoublingLaw o ht).rows {o} o =
      t + (1 - t) * G.rowMass Q.rows {o} o := by
  classical
  rw [rowMass_eq_extinctionVector, rowMass_eq_extinctionVector]
  set T := (G.killedRegion {o}).generatingMap Q.rows
  set T' := ((G.coreRuleDoubling o).killedRegion {o}).generatingMap
    (Q.coreRuleDoublingLaw o ht).rows
  set q := (G.killedRegion {o}).extinctionVector Q.rows
  set q' := ((G.coreRuleDoubling o).killedRegion {o}).extinctionVector
    (Q.coreRuleDoublingLaw o ht).rows
  have hq : T q = q := generatingMap_extinctionVector _
  have hq' : T' q' = q' := generatingMap_extinctionVector _
  -- `q' ≤ s`
  set s := Function.update q o (t + (1 - t) * q o)
  have hsq : ∀ S, S ≠ o → s S = q S := fun S hS => Function.update_of_ne hS _ _
  have hso : s o = t + (1 - t) * q o := Function.update_self _ _ _
  have hTs : T' s ≤ s := by
    intro R
    by_cases hR : R = o
    · subst hR
      rw [generatingMap_killedRegion_coreRuleDoublingLaw_self,
        generatingMap_killedRegion_congr_of_eqOn _ hsq, hq, hso]
    · rw [generatingMap_killedRegion_coreRuleDoublingLaw_of_ne ht _ hR,
        generatingMap_killedRegion_congr_of_eqOn _ hsq, hq, hsq R hR]
  have h1 : q' o ≤ t + (1 - t) * q o := by
    have := extinctionVector_le_of_generatingMap_le hTs o
    rwa [hso] at this
  -- `q ≤ r`
  set r := Function.update q' o (T q' o)
  have hrq : ∀ S, S ≠ o → r S = q' S := fun S hS => Function.update_of_ne hS _ _
  have hro : r o = T q' o := Function.update_self _ _ _
  have hTr : T r ≤ r := by
    intro R
    rw [generatingMap_killedRegion_congr_of_eqOn _ hrq]
    by_cases hR : R = o
    · subst hR; rw [hro]
    · rw [hrq R hR, ← generatingMap_killedRegion_coreRuleDoublingLaw_of_ne ht _ hR, hq']
  have h2 : q o ≤ T q' o := by
    have := extinctionVector_le_of_generatingMap_le hTr o
    rwa [hro] at this
  refine le_antisymm h1 ?_
  calc t + (1 - t) * q o ≤ t + (1 - t) * T q' o := by gcongr
    _ = T' q' o := (generatingMap_killedRegion_coreRuleDoublingLaw_self ht q').symm
    _ = q' o := by rw [hq']

/-- **The doubling move multiplies the unfinished mass at `{o}` at `o` by `1 − t`**, so it keeps
whether that mass is positive when `t < 1`. -/
theorem unfinishedMass_coreRuleDoublingLaw (ht : t ≤ 1) :
    (G.coreRuleDoubling o).unfinishedMass (Q.coreRuleDoublingLaw o ht).rows {o} o =
      (1 - t) * G.unfinishedMass Q.rows {o} o := by
  rw [unfinishedMass, unfinishedMass, rowMass_coreRuleDoublingLaw ht]
  have hx : G.rowMass Q.rows {o} o ≤ 1 := rowMass_le_one Q {o} o
  have hxt : G.rowMass Q.rows {o} o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht
  refine ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.mpr ⟨htt,
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hxt⟩) ?_
  calc (1 : ℝ≥0∞) = (1 - t) * (1 - G.rowMass Q.rows {o} o + G.rowMass Q.rows {o} o) + t := by
        rw [tsub_add_cancel_of_le hx, mul_one, tsub_add_cancel_of_le ht]
    _ = (1 - t) * (1 - G.rowMass Q.rows {o} o) + (t + (1 - t) * G.rowMass Q.rows {o} o) := by
        ring

end CountableSkeleton

end PricedGrammars
