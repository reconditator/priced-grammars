/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.CoreRuleDoublingOccurrence
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Witness.CountableBlockClimbRatesWitness
import PricedGrammars.Witness.CountableCoreRuleCombinationsWitness
import PricedGrammars.Witness.CountableFiniteSizeRateOneBlockWitness
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# The phase cells and the core-rule combinations occur on countably many rules

Each of the cells 1–6 holds at a strictly positive law with irreducible mean matrix on a
productive skeleton with finitely many productions at every rule whose rule type is countable; and
for every place of the first-return mass against one, each of the six possible pairs of block data
and unfinished-mass bit occurs at such a law on such a skeleton with countably many rules. The
witnesses are those of `PricedGrammars.Witness.CountablePhaseCellOccupancyWitness` and
`PricedGrammars.Witness.CountableCoreRuleCombinationsWitness`, on the rule types `ℤ`, `ℕ`, `Unit`
and `PricedGrammars.CountableSkeleton.BlockClimbWitness.BlockRule`.

## Main results

* `CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell1_countable`, …,
  `exists_isCell6_countable` — for each cell 1–6, a countable rule type, a productive skeleton with
  finitely many productions at every rule on it, and a strictly positive law with irreducible mean
  matrix in that cell.
* `CountableSkeleton.CoreRuleCombinationsWitness.exists_of_base_countable` — from a strictly
  positive base law with irreducible mean matrix on a productive skeleton with finitely many
  productions at every rule and a countable rule type, with first-return mass below one at `o`,
  every place of the first-return mass against one occurs, on the same countable rule type, with the
  base's block data and unfinished-mass bit.
* `CountableSkeleton.CoreRuleCombinationsWitness.coreRuleCombinations_occur_countable` — for every
  place `c` of the first-return mass against one, each of the six possible pairs of block data and
  unfinished-mass bit occurs at a strictly positive law with irreducible mean matrix on a
  productive skeleton with finitely many productions at every rule and countably many rules.

## Modeling decisions

* Countability of the rules is carried as an anonymous `Countable V` binder inside each
  existential, beside the rule type `V : Type`; the skeletons themselves already carry countably
  many productions at every rule.
* The laws are read as they stand on the witness skeletons; nothing is installed.

## Scope

* Cells 7s and 7n are not treated here.
* Only the coordinates at the core rule are claimed for the combinations; the cells of the laws
  produced are not computed here.

## Tags

witness, countable skeleton, phase cells, core rule, first-return mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PhaseCellOccupancyWitness

open CoreRuleCombinationsWitness

/-- **Cell 1 is occupied on countably many rules**: the walk family at `(4/5, 1/2)`, rules `ℤ`. -/
theorem exists_isCell1_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell1 Q.rows :=
  ⟨ℤ, inferInstance, _, _, productive_binaryWalk, hasFiniteProductions_binaryWalk,
    SurvivingOutputWitness.isPositiveLaw_familyLaw (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num) (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num),
    WalkFamilyRatesWitness.isIrreducible_meanMatrix_familyLaw _ _ (by norm_num) (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num),
    WalkFamilyRatesWitness.isCell1_familyLaw⟩

/-- **Cell 2 is occupied on countably many rules**: the boundary walk at its law, rules `ℕ`. -/
theorem exists_isCell2_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell2 Q.rows :=
  ⟨ℕ, inferInstance, _, _, FiniteSizeRateOneWitness.productive_binaryBoundaryWalk,
    FiniteSizeRateOneWitness.hasFiniteProductions_binaryBoundaryWalk, isPositiveLaw_boundaryWalkLaw,
    FiniteSizeRateOneWitness.isIrreducible_meanMatrix_law, FiniteSizeRateOneWitness.isCell2_law⟩

/-- **Cell 3 is occupied on countably many rules**: law A of the climb with returns, rules `ℕ`. -/
theorem exists_isCell3_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell3 Q.rows :=
  ⟨ℕ, inferInstance, _, _, TwoFatesClimbWitness.productive, hasFiniteProductions_climbSkeleton,
    TwoFatesClimbWitness.isPositiveLaw_rowLaw, TwoFatesClimbWitness.isIrreducible_meanMatrix,
    TwoFatesClimbWitness.isCell3_finishingLaw⟩

/-- **Cell 4 is occupied on countably many rules**: law B of the climb with returns, rules `ℕ`. -/
theorem exists_isCell4_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell4 Q.rows :=
  ⟨ℕ, inferInstance, _, _, TwoFatesClimbWitness.productive, hasFiniteProductions_climbSkeleton,
    TwoFatesClimbWitness.isPositiveLaw_rowLaw, isIrreducible_survivingLaw,
    TwoFatesClimbWitness.isCell4_survivingLaw⟩

/-- **Cell 5 is occupied on countably many rules**: the block climb. -/
theorem exists_isCell5_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell5 Q.rows :=
  ⟨BlockClimbWitness.BlockRule, inferInstance, _, _, productive_blockSkeleton,
    BlockClimbWitness.hasFiniteProductions, BlockClimbWitness.isPositiveLaw_blockLaw,
    BlockClimbWitness.isIrreducible_meanMatrix, BlockClimbWitness.isCell5⟩

/-- **Cell 6 is occupied on countably many rules**: the walk family at `(3/2, 9/10)`, rules
`ℤ`. -/
theorem exists_isCell6_countable :
    ∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ G.IsCell6 Q.rows :=
  ⟨ℤ, inferInstance, _, _, productive_binaryWalk, hasFiniteProductions_binaryWalk,
    isPositiveLaw_walkSurvivingLaw, isIrreducible_walkSurvivingLaw,
    WalkFamilyRatesWitness.isCell6_survivingLaw⟩

end PhaseCellOccupancyWitness

namespace CoreRuleCombinationsWitness

open InlinedSizeTailWitness

/-- From a base law with first-return mass below one on a countable rule type, every place of the
first-return mass against one occurs on the same countable rule type with the base's block data and
unfinished-mass bit, read through any predicate `P` of the block growth rate, "the block series is
infinite at one" and "the unfinished mass is zero". Here `G` is productive with finitely many
productions at every rule, `Q` is strictly positive, `G.meanMatrix Q.rows` is irreducible, and `P`
holds of the base data. -/
theorem exists_of_base_countable {V : Type} [Countable V] {G : CountableSkeleton.{0, 0} V}
    (hG : G.Productive) (hfr : G.HasFiniteProductions) {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hf : G.firstReturnMass Q.rows o < 1)
    (P : ℝ≥0∞ → Prop → Prop → Prop)
    (hP : P (G.blockGrowthRate Q.rows o)
      (((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤)
      (G.unfinishedMass Q.rows {o} o = 0)) (c : Ordering) :
    ∃ (W : Type) (_ : Countable W) (G' : CountableSkeleton.{0, 0} W) (Q' : G'.ProperLaw) (o' : W),
      G'.Productive ∧ G'.HasFiniteProductions ∧ IsPositiveLaw Q' ∧
      (G'.meanMatrix Q'.rows).IsIrreducible ∧ compare (G'.firstReturnMass Q'.rows o') 1 = c ∧
      P (G'.blockGrowthRate Q'.rows o')
        (((G'.meanMatrix Q'.rows).tabooRowSumSeries o').evalENNReal 1 = ⊤)
        (G'.unfinishedMass Q'.rows {o'} o' = 0) := by
  obtain ⟨G', Q', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_firstReturnMass_compare_of_firstReturnMass_lt_one hG hfr hpos hirr hf c
  refine ⟨V, inferInstance, G', Q', o, h1, h2, h3, h4, h5, ?_⟩
  rw [h6, propext h7, propext h8]
  exact hP

/-- **Every combination of the core-rule coordinates that is not excluded occurs on countably
many rules**: for every place `c` of the first-return mass `frm_o(1)` against one, and for each of
the six pairs of block data and unfinished-mass bit other than the impossible ones —
`ρ_blk(o) < 1` with `em = 0`; `ρ_blk(o) = 1`, `bg_o(1) < ∞` with `em = 0`; `ρ_blk(o) = 1`,
`bg_o(1) = ∞` with `em = 0`, and with `em > 0`; `ρ_blk(o) > 1` with `em = 0`, and with `em > 0` —
some strictly positive law with irreducible mean matrix on a productive skeleton with finitely many
productions at every rule and a countable rule type has these coordinates at a rule `o`. -/
theorem coreRuleCombinations_occur_countable (c : Ordering) :
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      G.blockGrowthRate Q.rows o < 1 ∧ G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 ≠ ⊤ ∧
      G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ∧
      G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      G.blockGrowthRate Q.rows o = 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ∧
      G.unfinishedMass Q.rows {o} o ≠ 0) ∧
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      1 < G.blockGrowthRate Q.rows o ∧ G.unfinishedMass Q.rows {o} o = 0) ∧
    (∃ (V : Type) (_ : Countable V) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw) (o : V),
      G.Productive ∧ G.HasFiniteProductions ∧ IsPositiveLaw Q ∧
      (G.meanMatrix Q.rows).IsIrreducible ∧ compare (G.firstReturnMass Q.rows o) 1 = c ∧
      1 < G.blockGrowthRate Q.rows o ∧ G.unfinishedMass Q.rows {o} o ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_of_base_countable productive_branchHalt hasFiniteProductions_branchHalt
      isPositiveLaw_quarterBranchLaw isIrreducible_quarterBranchLaw
      (o := ()) (by rw [firstReturnMass_quarterBranchLaw]; norm_num)
      (fun r _ e => r < 1 ∧ e)
      ⟨by rw [blockGrowthRate_quarterBranchLaw]; norm_num, by
        by_contra h
        have := one_le_blockGrowthRate _ h
        rw [blockGrowthRate_quarterBranchLaw] at this
        exact absurd this (by norm_num)⟩ c
  · exact exists_of_base_countable
      FiniteSizeRateOneWitness.productive_binaryBoundaryWalk
      FiniteSizeRateOneWitness.hasFiniteProductions_binaryBoundaryWalk isPositiveLaw_boundaryWalkLaw
      FiniteSizeRateOneWitness.isIrreducible_meanMatrix_law
      FiniteSizeRateOneWitness.firstReturnMass_law_lt_one
      (fun r b e => r = 1 ∧ ¬ b ∧ e)
      ⟨FiniteSizeRateOneWitness.blockGrowthRate_law_zero,
        FiniteSizeRateOneWitness.evalENNReal_tabooRowSumSeries_law_one_ne_top,
        unfinishedMass_law_eq_zero⟩ c
  · exact exists_of_base_countable TwoFatesClimbWitness.productive
      hasFiniteProductions_climbSkeleton TwoFatesClimbWitness.isPositiveLaw_rowLaw
      TwoFatesClimbWitness.isIrreducible_meanMatrix firstReturnMass_finishingLaw_lt_one
      (fun r b e => r = 1 ∧ b ∧ e)
      ⟨TwoFatesClimbWitness.blockGrowthRate_eq_one _ rfl,
        TwoFatesClimbWitness.evalENNReal_tabooRowSumSeries_one _ rfl,
        TwoFatesClimbWitness.unfinishedMass_finishingLaw⟩ c
  · exact exists_of_base_countable TwoFatesClimbWitness.productive
      hasFiniteProductions_climbSkeleton TwoFatesClimbWitness.isPositiveLaw_rowLaw
      isIrreducible_survivingLaw firstReturnMass_survivingLaw_lt_one
      (fun r b e => r = 1 ∧ b ∧ ¬ e)
      ⟨TwoFatesClimbWitness.blockGrowthRate_eq_one _
          TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm,
        TwoFatesClimbWitness.evalENNReal_tabooRowSumSeries_one _
          TwoFatesClimbWitness.meanMatrix_finishingLaw_eq.symm,
        TwoFatesClimbWitness.unfinishedMass_survivingLaw_ne_zero⟩ c
  · exact exists_of_base_countable productive_blockSkeleton
      BlockClimbWitness.hasFiniteProductions BlockClimbWitness.isPositiveLaw_blockLaw
      BlockClimbWitness.isIrreducible_meanMatrix
      (by rw [BlockClimbWitness.firstReturnMass_root]; norm_num)
      (fun r _ e => 1 < r ∧ e)
      ⟨by rw [BlockClimbWitness.blockGrowthRate_root, ENNReal.lt_div_iff_mul_lt (by norm_num)
          (by norm_num)]; norm_num, unfinishedMass_blockLaw⟩ c
  · exact exists_of_base_countable productive_binaryWalk hasFiniteProductions_binaryWalk
      isPositiveLaw_walkSurvivingLaw isIrreducible_walkSurvivingLaw
      firstReturnMass_walkSurvivingLaw_lt_one
      (fun r _ e => 1 < r ∧ ¬ e)
      ⟨by rw [WalkFamilyRatesWitness.blockGrowthRate_survivingLaw, ENNReal.lt_div_iff_mul_lt
          (by norm_num) (by norm_num)]; norm_num, unfinishedMass_walkSurvivingLaw_ne_zero⟩ c

end CoreRuleCombinationsWitness

end CountableSkeleton

end PricedGrammars

end
