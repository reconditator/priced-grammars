/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleDoubling
public import PricedGrammars.Witness.CountableBlockClimbWitness
public import PricedGrammars.Witness.CountableFiniteSizeRateOneWitness
public import PricedGrammars.Witness.CountableInlinedSizeTailWitness
public import PricedGrammars.Witness.CountableSupercriticalCoreRuleWitness
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.CoreRuleDoublingOccurrence
import PricedGrammars.Countable.CoreRuleDoublingReadings
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.PhaseCells
import PricedGrammars.Witness.CountableBlockClimbRatesWitness
import PricedGrammars.Witness.CountableFiniteSizeRateOneBlockWitness
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# Which coordinates occur together at a one-rule core rule set

At a rule `o`, a law on a countable skeleton has, read on the core rule set `{o}`: the
first-return mass `frm_o(1)` (below, at or above one), the unfinished mass `em_{{o}}(o)` (zero or
positive), and the block data — the block growth rate `ρ_blk(o)` against one and, at `ρ_blk(o) = 1`,
whether the block series `bg_o(1)` is finite. The combinations `em > 0` with `ρ_blk(o) < 1` and
`em > 0` with `bg_o(1) < ∞` are impossible (`CountableSkeleton.one_le_blockGrowthRate`,
`CountableSkeleton.evalENNReal_tabooRowSumSeries_one_eq_top`). This module shows that each of the
eighteen other combinations occurs at a strictly positive law with irreducible mean matrix on a
productive skeleton with finitely many productions at every rule.

Six base laws, each with first-return mass below one at its core rule, carry the six possible
pairs of block data and unfinished-mass bit:
* the one-rule law `o → ⟨o⟩⟨o⟩ | a` at `(1/4, 3/4)` (`frm = 1/2`, `ρ_blk = 0`, `em = 0`);
* the boundary walk of `PricedGrammars.CountableSkeleton.FiniteSizeRateOneWitness` at its law
  (`ρ_blk = 1`,
  `bg(1) < ∞`, `em = 0`);
* the two laws A and B of the climb with returns of
  `PricedGrammars.CountableSkeleton.TwoFatesClimbWitness`
  (`ρ_blk = 1`, `bg(1) = ∞`; `em = 0` under A, `em > 0` under B);
* the block climb of `PricedGrammars.CountableSkeleton.BlockClimbWitness` (`frm = 1/2`, `ρ_blk =
  3/2`, `em = 0`);
* the binary walk of `PricedGrammars.CountableSkeleton.SurvivingOutputWitness` at `(3/2, 9/10)`
  (`ρ_blk = 3/2`,
  `em > 0`, local rate `9/10`).
The core-rule doubling then moves the first-return mass to one or above it while keeping the block
data and the unfinished-mass bit
(`CountableSkeleton.exists_firstReturnMass_compare_of_firstReturnMass_lt_one`).

## Main definitions

* `CountableSkeleton.CoreRuleCombinationsWitness.quarterBranchLaw` — the law `(1/4, 3/4)` on
  `o → ⟨o⟩⟨o⟩ | a`.

## Main results

* `CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_quarterBranchLaw`,
  `CountableSkeleton.CoreRuleCombinationsWitness.blockGrowthRate_quarterBranchLaw` — `frm = 1/2`
  and `ρ_blk = 0` for the one-rule law.
* `CountableSkeleton.CoreRuleCombinationsWitness.unfinishedMass_law_eq_zero`,
  `CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_finishingLaw_lt_one`,
  `CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_survivingLaw_lt_one`,
  `CountableSkeleton.CoreRuleCombinationsWitness.unfinishedMass_blockLaw`,
  `CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_walkSurvivingLaw_lt_one`,
  `CountableSkeleton.CoreRuleCombinationsWitness.unfinishedMass_walkSurvivingLaw_ne_zero` — the
  coordinates of the other bases not already recorded with them.
* `CountableSkeleton.CoreRuleCombinationsWitness.coreRuleCombinations_occur` — for every place
  `c` of the first-return mass against one, each of the six possible pairs of block data and
  unfinished-mass bit occurs at a strictly positive law with irreducible mean matrix on a
  productive skeleton with finitely many productions at every rule (rules and productions in
  `Type`).
* `CountableSkeleton.CoreRuleCombinationsWitness.isCell5_coreRuleDoublingLaw_blockLaw` — the block
  climb doubled at `t = 1/3` is in cell 5; its first-return mass at `R_0` is exactly one
  (`CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_coreRuleDoublingLaw_blockLaw`).
* `CountableSkeleton.CoreRuleCombinationsWitness.exists_isCell4_coreRuleDoublingLaw_survivingLaw`
  — law B of the climb doubled at some `t ∈ [3/7, 19/43]` has first-return mass exactly one at
  `R_0` and is in cell 4.
* `CountableSkeleton.CoreRuleCombinationsWitness.one_lt_firstReturnMass_supercriticalPairLaw` —
  the supercritical pair `A → ⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | ⟨A⟩ | b` has first-return mass above one at
  `A`, so it is not a base with first-return mass below one.

## Modeling decisions

* The place of `frm_o(1)` against one is `compare (frm_o(1)) 1 : Ordering`.
* Each occurrence is an existential over a rule type, a skeleton, a law and a core rule; the laws
  are read as they stand, never installed. The ones at first-return mass one or above are doubled
  laws (`CountableSkeleton.ProperLaw.coreRuleDoublingLaw`) of the bases; their `t` is not computed
  (for law B of the climb the base mass `frm` is only bracketed, in `[5/24, 1/4]`, by
  `CountableSkeleton.TwoFatesClimbWitness.firstReturnMass_mem`).

## Scope

* Only the coordinates at the core rule are claimed; the cells of the laws produced are not
  computed here (they follow from the coordinates by `CountableSkeleton.isCell_iff_coreRule`).
* The value of `t` at which the doubled law B reaches first-return mass one is not computed: it
  exists and lies in `[3/7, 19/43]`
  (`CountableSkeleton.CoreRuleCombinationsWitness.exists_isCell4_coreRuleDoublingLaw_survivingLaw`);
  no decimal value is claimed.

## Tags

witness, countable skeleton, core rule, first-return mass, block growth rate, unfinished mass
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoreRuleCombinationsWitness

open InlinedSizeTailWitness

/-! ### The one-rule base `o → ⟨o⟩⟨o⟩ | a` at `(1/4, 3/4)` -/

/-- **The law `(1/4, 3/4)` on `o → ⟨o⟩⟨o⟩ | a`**: branch with probability `1/4`, halt with
probability `3/4`. -/
def quarterBranchLaw : branchHalt.ProperLaw where
  productionLaw _ := PMF.ofFintype ![1 / 4, 3 / 4] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

theorem quarterBranchLaw_rows (p : branchHalt.Production ()) :
    quarterBranchLaw.rows () p = ![1 / 4, 3 / 4] p := rfl

theorem isPositiveLaw_quarterBranchLaw : IsPositiveLaw quarterBranchLaw := fun R p => by
  change 0 < quarterBranchLaw.rows R p
  rw [quarterBranchLaw_rows]
  fin_cases p <;> simp

theorem productive_branchHalt : branchHalt.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) fun S h => (h (branchHalt_mult_one S)).elim

theorem hasFiniteProductions_branchHalt : branchHalt.HasFiniteProductions := fun _ =>
  inferInstanceAs (Finite (Fin 2))

/-- The mean matrix of the one-rule law `(1/4, 3/4)` on `o → ⟨o⟩⟨o⟩ | a` is `1/2`. -/
theorem meanMatrix_quarterBranchLaw (R S : Unit) :
    branchHalt.meanMatrix quarterBranchLaw.rows R S = 1 / 2 := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 2, quarterBranchLaw.rows () p * (branchHalt.mult () p S : ℝ≥0∞) = _
  rw [Fin.sum_univ_two, quarterBranchLaw_rows, quarterBranchLaw_rows, branchHalt_mult_zero,
    branchHalt_mult_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
    add_zero]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

theorem isIrreducible_quarterBranchLaw :
    (branchHalt.meanMatrix quarterBranchLaw.rows).IsIrreducible := fun R S =>
  Relation.TransGen.single (by rw [meanMatrix_quarterBranchLaw]; norm_num)

/-- On one rule the taboo kernel at that rule vanishes. Here the law is the one-rule law
`(1/4, 3/4)` on `o → ⟨o⟩⟨o⟩ | a`. -/
theorem taboo_meanMatrix_quarterBranchLaw :
    (branchHalt.meanMatrix quarterBranchLaw.rows).taboo {()} = 0 := by
  funext i j
  exact NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton j) i

/-- **The one-rule law has first-return mass `1/2`.** Here it is the law `(1/4, 3/4)` on
`o → ⟨o⟩⟨o⟩ | a`. -/
theorem firstReturnMass_quarterBranchLaw :
    branchHalt.firstReturnMass quarterBranchLaw.rows () = 1 / 2 := by
  rw [firstReturnMass_eq, NonnegKernel.firstReturnSeries,
    NonnegKernel.evalENNReal_firstPassageSeries_eq, taboo_meanMatrix_quarterBranchLaw,
    tsum_eq_single 0 fun n hn => by rw [zero_pow hn]; simp]
  rw [pow_zero, one_mul, one_pow, one_mul, meanMatrix_quarterBranchLaw]

/-- **The one-rule law has block growth rate `0`.** Here it is the law `(1/4, 3/4)` on
`o → ⟨o⟩⟨o⟩ | a`. -/
theorem blockGrowthRate_quarterBranchLaw :
    branchHalt.blockGrowthRate quarterBranchLaw.rows () = 0 := by
  rw [blockGrowthRate_eq, coeffGrowthRate]
  have h : (fun n : ℕ => coeff n ((branchHalt.meanMatrix quarterBranchLaw.rows).tabooRowSumSeries
      ()) ^ (1 / (n : ℝ))) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [NonnegKernel.coeff_tabooRowSumSeries, taboo_meanMatrix_quarterBranchLaw,
      zero_pow (by omega), zero_smul]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  rw [limsup_congr h, limsup_const]

/-! ### The coordinates of the other bases -/

/-- The boundary walk at its law has no unfinished mass at `{R_0}` (its block series is finite
at one). -/
theorem unfinishedMass_law_eq_zero :
    FiniteSizeRateOneWitness.binaryBoundaryWalk.unfinishedMass
      FiniteSizeRateOneWitness.law.rows {0} 0 = 0 := by
  by_contra h
  exact FiniteSizeRateOneWitness.evalENNReal_tabooRowSumSeries_law_one_ne_top
    (evalENNReal_tabooRowSumSeries_one_eq_top _ h)

theorem isPositiveLaw_boundaryWalkLaw : IsPositiveLaw FiniteSizeRateOneWitness.law :=
  FiniteSizeRateOneWitness.isPositiveLaw_lawAt (by norm_num) (by norm_num)

theorem hasFiniteProductions_climbSkeleton : TwoFatesClimbWitness.climbSkeleton.HasFiniteProductions
    := fun _ =>
  inferInstanceAs (Finite (Fin 5))

/-- Law A of the climb has first-return mass below one at `R_0`. -/
theorem firstReturnMass_finishingLaw_lt_one :
    TwoFatesClimbWitness.climbSkeleton.firstReturnMass TwoFatesClimbWitness.finishingLaw.rows 0 < 1
        :=
  (TwoFatesClimbWitness.firstReturnMass_mem _ rfl).2.trans_lt
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, one_pos⟩)

/-- Law B of the climb has first-return mass below one at `R_0`. -/
theorem firstReturnMass_survivingLaw_lt_one :
    TwoFatesClimbWitness.climbSkeleton.firstReturnMass TwoFatesClimbWitness.survivingLaw.rows 0 <
      1 :=
  (TwoFatesClimbWitness.firstReturnMass_mem _
    TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm).2.trans_lt
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, one_pos⟩)

theorem isIrreducible_survivingLaw :
    (TwoFatesClimbWitness.climbSkeleton.meanMatrix
      TwoFatesClimbWitness.survivingLaw.rows).IsIrreducible := by
  rw [← TwoFatesClimbWitness.meanMatrix_finishingLaw_eq]
  exact TwoFatesClimbWitness.isIrreducible_meanMatrix

theorem productive_blockSkeleton : BlockClimbWitness.blockSkeleton.Productive := by
  intro R
  cases R with
  | root => exact IsProductive.step (1 : Fin 2) fun S h => (h rfl).elim
  | gate j => exact IsProductive.step (2 : Fin 3) fun S h => (h rfl).elim
  | block j i =>
    refine IsProductive.step (1 : Fin 2) fun S h => (h ?_).elim
    change (if h : (i : ℕ) < (j + 1) ^ 2 then
      ![Finsupp.single (BlockClimbWitness.BlockRule.block j ⟨i + 1, by omega⟩) 2, 0]
      else ![Finsupp.single BlockClimbWitness.BlockRule.root 1, 0]) 1 S = 0
    split_ifs <;> rfl

/-- The block climb has no unfinished mass at `{R_0}`: its law finishes. -/
theorem unfinishedMass_blockLaw :
    BlockClimbWitness.blockSkeleton.unfinishedMass BlockClimbWitness.blockLaw.rows
      {BlockClimbWitness.BlockRule.root} BlockClimbWitness.BlockRule.root = 0 :=
  unfinishedMass_eq_zero_of_extinctionVector_eq_one _ _
    (congrFun BlockClimbWitness.isFinishing_blockLaw _)

theorem productive_binaryWalk : SurvivingOutputWitness.binaryWalk.Productive := fun _ =>
  IsProductive.step (0 : Fin 4) fun S h => (h (by
    change Finsupp.equivMapDomain _ (SurvivingOutputWitness.shift 0) S = 0
    simp [SurvivingOutputWitness.shift])).elim

theorem hasFiniteProductions_binaryWalk : SurvivingOutputWitness.binaryWalk.HasFiniteProductions
    := fun _ =>
  inferInstanceAs (Finite (Fin 4))

theorem isPositiveLaw_walkSurvivingLaw : IsPositiveLaw SurvivingOutputWitness.survivingLaw :=
  SurvivingOutputWitness.isPositiveLaw_familyLaw (by norm_num)
    (by rw [← NNReal.coe_lt_coe]; norm_num) (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num)

theorem isIrreducible_walkSurvivingLaw :
    (SurvivingOutputWitness.binaryWalk.meanMatrix
      SurvivingOutputWitness.survivingLaw.rows).IsIrreducible :=
  WalkFamilyRatesWitness.isIrreducible_meanMatrix_familyLaw _ _ (by norm_num) (by norm_num)
    (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- The binary walk at `(3/2, 9/10)` has first-return mass below one (its local rate is
`9/10`). -/
theorem firstReturnMass_walkSurvivingLaw_lt_one :
    SurvivingOutputWitness.binaryWalk.firstReturnMass
      SurvivingOutputWitness.survivingLaw.rows 0 < 1 :=
  firstReturnMass_lt_one_of_localRate_lt_one (by
    rw [WalkFamilyRatesWitness.localRate_survivingLaw, ENNReal.div_lt_iff (by norm_num)
      (by norm_num)]
    norm_num)

/-- The binary walk at `(3/2, 9/10)` has unfinished mass at `{R_0}`: it does not finish from `R_0`
while its first-return mass is below one
(`CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_walkSurvivingLaw_lt_one`). -/
theorem unfinishedMass_walkSurvivingLaw_ne_zero :
    SurvivingOutputWitness.binaryWalk.unfinishedMass
      SurvivingOutputWitness.survivingLaw.rows {0} 0 ≠ 0 := by
  intro h
  have hq := (extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one
    productive_binaryWalk isPositiveLaw_walkSurvivingLaw 0).2
    ⟨h, firstReturnMass_walkSurvivingLaw_lt_one.le⟩
  rw [SurvivingOutputWitness.extinctionVector_survivingLaw] at hq
  exact absurd hq (by norm_num)

/-! ### Every possible combination occurs -/

/-- From a base law with first-return mass below one, every place of the first-return mass against
one occurs with the base's block data and unfinished-mass bit, read through any predicate `P` of the
block growth rate, "the block series is infinite at one" and "the unfinished mass is zero". Here `G`
is productive with finitely many productions at every rule, `Q` is strictly positive with
irreducible mean matrix, and `P` holds of the data of `Q` at `o`. -/
theorem exists_of_base {V : Type} {G : CountableSkeleton.{0, 0} V} (hG : G.Productive)
    (hfr : G.HasFiniteProductions) {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hf : G.firstReturnMass Q.rows o < 1)
    (P : ℝ≥0∞ → Prop → Prop → Prop)
    (hP : P (G.blockGrowthRate Q.rows o)
      (((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤)
      (G.unfinishedMass Q.rows {o} o = 0)) (c : Ordering) :
    ∃ (W : Type) (G' : CountableSkeleton.{0, 0} W) (Q' : G'.ProperLaw) (o' : W),
      G'.Productive ∧ G'.HasFiniteProductions ∧ IsPositiveLaw Q' ∧
      (G'.meanMatrix Q'.rows).IsIrreducible ∧ compare (G'.firstReturnMass Q'.rows o') 1 = c ∧
      P (G'.blockGrowthRate Q'.rows o')
        (((G'.meanMatrix Q'.rows).tabooRowSumSeries o').evalENNReal 1 = ⊤)
        (G'.unfinishedMass Q'.rows {o'} o' = 0) := by
  obtain ⟨G', Q', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_firstReturnMass_compare_of_firstReturnMass_lt_one hG hfr hpos hirr hf c
  refine ⟨V, G', Q', o, h1, h2, h3, h4, h5, ?_⟩
  rw [h6, propext h7, propext h8]
  exact hP

/-- **Every combination of the core-rule coordinates that is not excluded occurs**: for every
place `c` of the first-return mass `frm_o(1)` against one, and for each of the six pairs of block
data and unfinished-mass bit other than the impossible ones — `ρ_blk(o) < 1` with `em = 0`;
`ρ_blk(o) = 1`, `bg_o(1) < ∞` with `em = 0`; `ρ_blk(o) = 1`, `bg_o(1) = ∞` with `em = 0`, and with
`em > 0`; `ρ_blk(o) > 1` with `em = 0`, and with `em > 0` — some strictly positive law with
irreducible mean matrix on a productive skeleton with finitely many productions at every rule has
these coordinates at a rule `o`. -/
theorem coreRuleCombinations_occur (c : Ordering) :
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧
      G.blockGrowthRate Q.rows o < 1 ∧ G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧ G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 ≠ ⊤ ∧
      G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧ G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ∧
      G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧ G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ∧
      G.unfinishedMass Q.rows {o} o ≠ 0) ∧
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧
      1 < G.blockGrowthRate Q.rows o ∧ G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      compare (G.firstReturnMass Q.rows o) 1 = c ∧
      1 < G.blockGrowthRate Q.rows o ∧ G.unfinishedMass Q.rows {o} o ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base productive_branchHalt
        hasFiniteProductions_branchHalt
      isPositiveLaw_quarterBranchLaw isIrreducible_quarterBranchLaw
      (o := ()) (by rw [firstReturnMass_quarterBranchLaw]; norm_num)
      (fun r _ e => r < 1 ∧ e)
      ⟨by rw [blockGrowthRate_quarterBranchLaw]; norm_num, by
        by_contra h
        have := one_le_blockGrowthRate _ h
        rw [blockGrowthRate_quarterBranchLaw] at this
        exact absurd this (by norm_num)⟩ c
    exact ⟨W, G', Q', o', h⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base
      FiniteSizeRateOneWitness.productive_binaryBoundaryWalk
      FiniteSizeRateOneWitness.hasFiniteProductions_binaryBoundaryWalk isPositiveLaw_boundaryWalkLaw
      FiniteSizeRateOneWitness.isIrreducible_meanMatrix_law
      FiniteSizeRateOneWitness.firstReturnMass_law_lt_one
      (fun r b e => r = 1 ∧ ¬ b ∧ e)
      ⟨FiniteSizeRateOneWitness.blockGrowthRate_law_zero,
        FiniteSizeRateOneWitness.evalENNReal_tabooRowSumSeries_law_one_ne_top,
        unfinishedMass_law_eq_zero⟩ c
    exact ⟨W, G', Q', o', h⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base TwoFatesClimbWitness.productive
      hasFiniteProductions_climbSkeleton TwoFatesClimbWitness.isPositiveLaw_rowLaw
      TwoFatesClimbWitness.isIrreducible_meanMatrix firstReturnMass_finishingLaw_lt_one
      (fun r b e => r = 1 ∧ b ∧ e)
      ⟨TwoFatesClimbWitness.blockGrowthRate_eq_one _ rfl,
        TwoFatesClimbWitness.evalENNReal_tabooRowSumSeries_one _ rfl,
        TwoFatesClimbWitness.unfinishedMass_finishingLaw⟩ c
    exact ⟨W, G', Q', o', h⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base TwoFatesClimbWitness.productive
      hasFiniteProductions_climbSkeleton TwoFatesClimbWitness.isPositiveLaw_rowLaw
      isIrreducible_survivingLaw firstReturnMass_survivingLaw_lt_one
      (fun r b e => r = 1 ∧ b ∧ ¬ e)
      ⟨TwoFatesClimbWitness.blockGrowthRate_eq_one _
          TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm,
        TwoFatesClimbWitness.evalENNReal_tabooRowSumSeries_one _
          TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm,
        TwoFatesClimbWitness.unfinishedMass_survivingLaw_ne_zero⟩ c
    exact ⟨W, G', Q', o', h⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base productive_blockSkeleton
      BlockClimbWitness.hasFiniteProductions BlockClimbWitness.isPositiveLaw_blockLaw
      BlockClimbWitness.isIrreducible_meanMatrix
      (by rw [BlockClimbWitness.firstReturnMass_root]; norm_num)
      (fun r _ e => 1 < r ∧ e)
      ⟨by rw [BlockClimbWitness.blockGrowthRate_root, ENNReal.lt_div_iff_mul_lt (by norm_num)
          (by norm_num)]; norm_num, unfinishedMass_blockLaw⟩ c
    exact ⟨W, G', Q', o', h⟩
  · obtain ⟨W, G', Q', o', h⟩ := exists_of_base productive_binaryWalk
        hasFiniteProductions_binaryWalk
      isPositiveLaw_walkSurvivingLaw isIrreducible_walkSurvivingLaw
      firstReturnMass_walkSurvivingLaw_lt_one
      (fun r _ e => 1 < r ∧ ¬ e)
      ⟨by rw [WalkFamilyRatesWitness.blockGrowthRate_survivingLaw, ENNReal.lt_div_iff_mul_lt
          (by norm_num) (by norm_num)]; norm_num, unfinishedMass_walkSurvivingLaw_ne_zero⟩ c
    exact ⟨W, G', Q', o', h⟩

/-! ### Two doubled laws at first-return mass one -/

theorem one_third_lt_one : (1 / 3 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- **The block climb doubled at `t = 1/3` has first-return mass exactly one at `R_0`.** -/
theorem firstReturnMass_coreRuleDoublingLaw_blockLaw :
    (BlockClimbWitness.blockSkeleton.coreRuleDoubling
        BlockClimbWitness.BlockRule.root).firstReturnMass
      (BlockClimbWitness.blockLaw.coreRuleDoublingLaw BlockClimbWitness.BlockRule.root
        one_third_lt_one.le).rows BlockClimbWitness.BlockRule.root = 1 := by
  rw [firstReturnMass_coreRuleDoublingLaw _
    (meanMatrix_ne_top_of_hasFiniteProductions BlockClimbWitness.hasFiniteProductions _ _ _),
    BlockClimbWitness.firstReturnMass_root]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le one_third_lt_one.le (by simp)]
  simp
  norm_num

/-- **The block climb doubled at `t = 1/3` is in cell 5**, with first-return mass one at the core
rule `R_0`
(`CountableSkeleton.CoreRuleCombinationsWitness.firstReturnMass_coreRuleDoublingLaw_blockLaw`). -/
theorem isCell5_coreRuleDoublingLaw_blockLaw :
    (BlockClimbWitness.blockSkeleton.coreRuleDoubling BlockClimbWitness.BlockRule.root).IsCell5
      (BlockClimbWitness.blockLaw.coreRuleDoublingLaw BlockClimbWitness.BlockRule.root
        one_third_lt_one.le).rows := by
  have ht0 : (0 : ℝ≥0∞) < 1 / 3 := by norm_num
  refine ((isCell_iff_coreRule
    (productive_coreRuleDoubling productive_blockSkeleton _)
    (hasFiniteProductions_coreRuleDoubling BlockClimbWitness.hasFiniteProductions _)
    (ProperLaw.isPositiveLaw_coreRuleDoublingLaw BlockClimbWitness.isPositiveLaw_blockLaw ht0
      one_third_lt_one)
    (ProperLaw.isIrreducible_coreRuleDoublingLaw BlockClimbWitness.isIrreducible_meanMatrix
      one_third_lt_one) BlockClimbWitness.BlockRule.root).2.2.2.2.1).2
    ⟨firstReturnMass_coreRuleDoublingLaw_blockLaw.le, ?_, ?_⟩
  · rw [unfinishedMass_coreRuleDoublingLaw, unfinishedMass_blockLaw, mul_zero]
  · rw [blockGrowthRate_coreRuleDoublingLaw one_third_lt_one,
      BlockClimbWitness.blockGrowthRate_root, ENNReal.lt_div_iff_mul_lt (by norm_num)
        (by norm_num)]
    norm_num

/-- **Law B of the climb, doubled, reaches first-return mass one in cell 4**: some
`t ∈ [3/7, 19/43]` gives first-return mass exactly one at `R_0` (an R-recurrent core rule),
and the doubled law is in cell 4. -/
theorem exists_isCell4_coreRuleDoublingLaw_survivingLaw :
    ∃ (t : ℝ≥0∞) (ht : t < 1), ENNReal.ofReal (3 / 7) ≤ t ∧ t ≤ ENNReal.ofReal (19 / 43) ∧
      (TwoFatesClimbWitness.climbSkeleton.coreRuleDoubling 0).firstReturnMass
        (TwoFatesClimbWitness.survivingLaw.coreRuleDoublingLaw 0 ht.le).rows 0 = 1 ∧
      (TwoFatesClimbWitness.climbSkeleton.coreRuleDoubling 0).IsCell4
        (TwoFatesClimbWitness.survivingLaw.coreRuleDoublingLaw 0 ht.le).rows := by
  have hoo := meanMatrix_ne_top_of_hasFiniteProductions hasFiniteProductions_climbSkeleton
    TwoFatesClimbWitness.survivingLaw 0 0
  obtain ⟨t, ht, hfrm⟩ := exists_firstReturnMass_coreRuleDoublingLaw_eq hoo
    firstReturnMass_survivingLaw_lt_one.le (by norm_num)
  obtain ⟨hf1, hf2⟩ := TwoFatesClimbWitness.firstReturnMass_mem _
    TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm
  have heq := hfrm
  rw [firstReturnMass_coreRuleDoublingLaw _ hoo] at heq
  set f := TwoFatesClimbWitness.climbSkeleton.firstReturnMass
    TwoFatesClimbWitness.survivingLaw.rows 0 with hfdef
  have hft : f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf2
  have htt : t ≠ ⊤ := ht.ne_top
  have hreal : 2 * t.toReal + (1 - t.toReal) * f.toReal = 1 := by
    have := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le ht.le (by simp)] at this
    simpa using this
  have hf1' : 5 / 24 ≤ f.toReal := by
    have := ENNReal.toReal_mono hft hf1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hf2' : f.toReal ≤ 1 / 4 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf2
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have ht1 : t.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal htt (by simp)).2 ht
    simpa using this
  refine ⟨t, ht, ?_, ?_, hfrm, ?_⟩
  · rw [← ENNReal.ofReal_toReal htt]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [← ENNReal.ofReal_toReal htt]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0] at heq
      simp only [mul_zero, zero_add, tsub_zero, one_mul] at heq
      exact absurd (heq ▸ firstReturnMass_survivingLaw_lt_one) (lt_irrefl _)
    refine ((isCell_iff_coreRule
      (productive_coreRuleDoubling TwoFatesClimbWitness.productive _)
      (hasFiniteProductions_coreRuleDoubling hasFiniteProductions_climbSkeleton _)
      (ProperLaw.isPositiveLaw_coreRuleDoublingLaw TwoFatesClimbWitness.isPositiveLaw_rowLaw
        ht0 ht)
      (ProperLaw.isIrreducible_coreRuleDoublingLaw isIrreducible_survivingLaw ht) 0).2.2.2.1).2
      ⟨hfrm.le, ?_, ?_⟩
    · rw [unfinishedMass_coreRuleDoublingLaw, mul_ne_zero_iff]
      exact ⟨(tsub_pos_of_lt ht).ne', TwoFatesClimbWitness.unfinishedMass_survivingLaw_ne_zero⟩
    · rw [blockGrowthRate_coreRuleDoublingLaw ht]
      exact TwoFatesClimbWitness.blockGrowthRate_eq_one _
        TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm

/-! ### The supercritical pair is not a base -/

theorem isPositiveLaw_supercriticalPairLaw :
    IsPositiveLaw SupercriticalCoreRuleWitness.supercriticalPairLaw := fun b p => by
  change 0 < SupercriticalCoreRuleWitness.supercriticalPairLaw.rows b p
  rw [SupercriticalCoreRuleWitness.supercriticalPairLaw_rows, ENNReal.ofReal_pos]
  cases b <;> fin_cases p <;> norm_num [SupercriticalCoreRuleWitness.supercriticalPairRow]

theorem isIrreducible_supercriticalPairLaw :
    (SupercriticalCoreRuleWitness.supercriticalPair.meanMatrix
      SupercriticalCoreRuleWitness.supercriticalPairLaw.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_supercriticalPairLaw]
  have hab : SupercriticalCoreRuleWitness.supercriticalPair.Refs false true :=
    ⟨(0 : Fin 2), by simp [SupercriticalCoreRuleWitness.supercriticalPairMult]⟩
  have hba : SupercriticalCoreRuleWitness.supercriticalPair.Refs true false :=
    ⟨(1 : Fin 3), by simp [SupercriticalCoreRuleWitness.supercriticalPairMult]⟩
  intro R S
  cases R <;> cases S
  · exact Relation.TransGen.head hab (Relation.TransGen.single hba)
  · exact Relation.TransGen.single hab
  · exact Relation.TransGen.single hba
  · exact Relation.TransGen.head hba (Relation.TransGen.single hab)

/-- **The supercritical pair has first-return mass above one at `A`**: with local rate at least
`8/5` at `B` (`CountableSkeleton.SupercriticalCoreRuleWitness.eight_fifths_le_localRate`) and
unfinished mass `3/8` at `{A}`
(`CountableSkeleton.SupercriticalCoreRuleWitness.unfinishedMass_supercriticalPairLaw`), it has
`frm_A(1) > 1` and is not a base with first-return mass below one. -/
theorem one_lt_firstReturnMass_supercriticalPairLaw :
    1 < SupercriticalCoreRuleWitness.supercriticalPair.firstReturnMass
      SupercriticalCoreRuleWitness.supercriticalPairLaw.rows false := by
  refine lt_of_not_ge fun h => ?_
  have h1 := (firstReturnMass_le_one_iff_localRate_le_one _ false).1 h
  rw [localRate_eq, isIrreducible_supercriticalPairLaw.convergenceNorm_eq false true,
    ← localRate_eq] at h1
  have h2 := SupercriticalCoreRuleWitness.eight_fifths_le_localRate.trans h1
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  norm_num at h2

end CoreRuleCombinationsWitness

end CountableSkeleton

end PricedGrammars

end
