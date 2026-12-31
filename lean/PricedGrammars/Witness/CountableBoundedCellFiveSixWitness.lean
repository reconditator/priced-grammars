/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LinkedSum
public import PricedGrammars.Witness.CountableBlockClimbWitness
public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LocalSurvivalIrreducible
import PricedGrammars.Witness.CountableBlockClimbRatesWitness
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness
import PricedGrammars.Witness.CountableTwoFatesMomentWitness

/-!
# Boundedly many references and one mean matrix, on the two sides of cell 5 and cell 6

The climb with returns of `PricedGrammars.CountableSkeleton.TwoFatesClimbWitness` has two laws A and
B with one mean matrix, at global rate one: A finishes and B does not. The block climb of
`PricedGrammars.CountableSkeleton.BlockClimbWitness` finishes at global rate `3/2`. Their linked sum
at `R_0` and the root of the block climb, with one link back on the terminal production of the root,
carries two laws with one irreducible mean matrix and at most four references per production, at
global rate above one: the one from A finishes, the one from B does not, and its local rate is at
most one. So the split between cell 5 and cell 6 is not a function of the mean matrix with boundedly
many references per production either.

Why A still finishes: below the root the block climb returns to it `1/2` times in expectation, so
the root is visited twice and links back `1/2` times; the first-return mass of the climb at `R_0` is
at most `1/4`, so that of the sum is at most `3/2 · 1/4 = 3/8`.

## Main definitions

* `CountableSkeleton.BoundedCellFiveSixWitness.linkedClimb` — the skeleton;
  `CountableSkeleton.BoundedCellFiveSixWitness.lawA`,
  `CountableSkeleton.BoundedCellFiveSixWitness.lawB` — the two laws.

## Main results

* `CountableSkeleton.BoundedCellFiveSixWitness.isCell5_lawA`,
  `CountableSkeleton.BoundedCellFiveSixWitness.isCell6_lawB` — the two cells.
* `CountableSkeleton.BoundedCellFiveSixWitness.meanMatrix_lawA_eq`,
  `CountableSkeleton.BoundedCellFiveSixWitness.isIrreducible_meanMatrix_lawA`,
  `CountableSkeleton.BoundedCellFiveSixWitness.refsBoundedBy_four` — one irreducible mean matrix,
  at most four references per production.

## Modeling decisions

* The sum is `CountableSkeleton.linkedSum`: every reference to `R_0` in the climb is accompanied by
  one to the root of the block climb.

## Scope

A witness at two laws. The global rate is stated above one, not computed.

## Tags

witness, countable skeleton, mean matrix, cells, global rate, finishing, bounded references
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundedCellFiveSixWitness

open TwoFatesClimbWitness BlockClimbWitness BlockRule

/-- The law of the block climb. -/
abbrev climbTower : blockSkeleton.ProperLaw := BlockClimbWitness.blockLaw

/-- The links back to `R_0`: one on the terminal production of the root. -/
def linkBack : ∀ S, blockSkeleton.Production S → ℕ
  | root => ![0, 1]
  | gate _ => fun _ => 0
  | block _ _ => fun _ => 0

/-- **The climb with returns linked to the block climb.** -/
abbrev linkedClimb : CountableSkeleton (ℕ ⊕ BlockRule) :=
  climbSkeleton.linkedSum blockSkeleton 0 root linkBack

/-- **The law from A**: the finishing law of the climb with returns, linked to the block climb. -/
def lawA : linkedClimb.ProperLaw := finishingLaw.linkedSum 0 root linkBack climbTower

/-- **The law from B**: the surviving law of the climb with returns, linked to the block climb. -/
def lawB : linkedClimb.ProperLaw := survivingLaw.linkedSum 0 root linkBack climbTower

theorem isPositiveLaw_lawA : IsPositiveLaw lawA :=
  isPositiveLaw_linkedSum _ _ _ _ _ isPositiveLaw_rowLaw isPositiveLaw_blockLaw

theorem isPositiveLaw_lawB : IsPositiveLaw lawB :=
  isPositiveLaw_linkedSum _ _ _ _ _ isPositiveLaw_rowLaw isPositiveLaw_blockLaw

/-- **The laws from A and from B on the linked climbs have one mean matrix.** -/
theorem meanMatrix_lawA_eq :
    linkedClimb.meanMatrix lawA.rows = linkedClimb.meanMatrix lawB.rows :=
  meanMatrix_linkedSum _ _ _ _ _ meanMatrix_finishingLaw_eq

theorem refs_inl {R S : ℕ} (h : climbSkeleton.Refs R S) : linkedClimb.Refs (.inl R) (.inl S) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rwa [linkedSum_mult_inl_inl]⟩

theorem refs_inr {R S : BlockRule} (h : blockSkeleton.Refs R S) :
    linkedClimb.Refs (.inr R) (.inr S) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rwa [linkedSum_mult_inr_inr]⟩

theorem refs_out : linkedClimb.Refs (.inl 0) (.inr root) :=
  ⟨(3 : Fin 5), by rw [linkedSum_mult_inl_inr, if_pos rfl, mult_three]; simp⟩

theorem refs_back : linkedClimb.Refs (.inr root) (.inl 0) :=
  ⟨(1 : Fin 2), by rw [linkedSum_mult_inr_inl, if_pos rfl]; exact one_ne_zero⟩

/-- **The mean matrix of the law from A on the linked climbs is irreducible.** -/
theorem isIrreducible_meanMatrix_lawA : (linkedClimb.meanMatrix lawA.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_lawA]
  have hC := (isIrreducible_meanMatrix_iff isPositiveLaw_rowLaw).1
    TwoFatesClimbWitness.isIrreducible_meanMatrix
  have hB := (isIrreducible_meanMatrix_iff isPositiveLaw_blockLaw).1
    BlockClimbWitness.isIrreducible_meanMatrix
  have h1 : ∀ R S, Relation.TransGen linkedClimb.Refs (.inl R) (.inl S) := fun R S =>
    (hC R S).lift Sum.inl fun _ _ => refs_inl
  have h2 : ∀ R S, Relation.TransGen linkedClimb.Refs (.inr R) (.inr S) := fun R S =>
    (hB R S).lift Sum.inr fun _ _ => refs_inr
  rintro (R | R) (S | S)
  · exact h1 R S
  · exact ((h1 R 0).tail refs_out).trans (h2 root S)
  · exact ((h2 R root).tail refs_back).trans (h1 0 S)
  · exact h2 R S

/-- **At most four references per production** of the linked climbs. -/
theorem refsBoundedBy_four : linkedClimb.RefsBoundedBy 4 := by
  refine linkedSum_refCount_le 0 root linkBack refsBoundedBy_climbSkeleton
    BlockClimbWitness.refsBoundedBy_two (bk := 2) fun R p => ?_
  cases R with
  | root => fin_cases p <;> simp [linkBack]
  | gate j => simp [linkBack]
  | block j i => simp [linkBack]

/-- **Every rule of the linked climbs derives.** -/
theorem productive_linkedClimb : linkedClimb.Productive := by
  have h0 : linkedClimb.IsProductive (.inl 0) := .step (4 : Fin 5) fun x hx => by
    rcases x with S | S
    · rw [linkedSum_mult_inl_inl, mult_four] at hx
      exact absurd rfl hx
    · rw [linkedSum_mult_inl_inr, mult_four] at hx
      simp at hx
  rintro (R | R)
  · refine .step (4 : Fin 5) fun x hx => ?_
    rcases x with S | S
    · rw [linkedSum_mult_inl_inl, mult_four] at hx
      exact absurd rfl hx
    · rw [linkedSum_mult_inl_inr, mult_four] at hx
      simp at hx
  · have hterm : ∀ (r : blockSkeleton.Production R), blockSkeleton.mult R r = 0 →
        linkedClimb.IsProductive (.inr R) := fun r hr => .step r fun x hx => by
      rcases x with S | S
      · rw [linkedSum_mult_inr_inl] at hx
        split_ifs at hx with hS
        · exact hS ▸ h0
        · exact absurd rfl hx
      · rw [linkedSum_mult_inr_inr, hr] at hx
        exact absurd rfl hx
    cases R with
    | root => exact hterm (1 : Fin 2) mult_root_one
    | gate j => exact hterm (2 : Fin 3) (mult_gate_two j)
    | block j i =>
      by_cases h : (i : ℕ) < (j + 1) ^ 2
      · exact hterm (1 : Fin 2) (mult_block_lt h).2
      · exact hterm (1 : Fin 2) (mult_block_last h).2

/-- The mean number of links back is `1/4` at the root and zero elsewhere. -/
theorem meanLinks_eq : meanLinks linkBack climbTower =
    fun S => ENNReal.ofReal (1 / 4) * (1 : NonnegKernel BlockRule) S root := by
  funext S
  rw [NonnegKernel.one_apply]
  cases S with
  | root =>
    change ∑' r : Fin 2, blockRows root r * ((![0, 1] : Fin 2 → ℕ) r : ℝ≥0∞) = _
    rw [tsum_fintype, Fin.sum_univ_two]
    simp [blockRows]
  | gate j => simp [meanLinks, linkBack]
  | block j i => simp [meanLinks, linkBack]

/-- **The expected number of links back in a derivation from the root is `1/2`.** Here the law is
that of the block climb, with one link back on the terminal production of the root. -/
theorem potential_meanLinks :
    (blockSkeleton.meanMatrix climbTower.rows).potential (meanLinks linkBack climbTower) root =
      2⁻¹ := by
  have h : (blockSkeleton.meanMatrix climbTower.rows).potential
      (meanLinks linkBack climbTower) root =
        ENNReal.ofReal (1 / 4) * (blockSkeleton.meanMatrix climbTower.rows).green root root := by
    rw [NonnegKernel.potential_apply, NonnegKernel.green_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [meanLinks_eq, NonnegKernel.smul_apply]
    rw [tsum_eq_single root fun S hS => by rw [NonnegKernel.one_apply, if_neg hS]; simp,
      NonnegKernel.one_apply_self]
    ring
  rw [h, NonnegKernel.green_apply_self_eq_inv, ← firstReturnMass_eq, firstReturnMass_root,
    ENNReal.one_sub_inv_two, inv_inv, show (1 / 4 : ℝ) = 4⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- **The law from A on the linked climbs finishes.** -/
theorem isFinishing_lawA : linkedClimb.IsFinishing lawA.rows := by
  have h0 : linkedClimb.extinctionVector lawA.rows (.inl 0) = 1 := by
    refine extinctionVector_linkedSum_inl_eq_one 0 root linkBack finishingLaw climbTower
      productive_linkedClimb isPositiveLaw_rowLaw isPositiveLaw_blockLaw
      unfinishedMass_finishingLaw isFinishing_blockLaw ?_
    rw [potential_meanLinks]
    refine (mul_le_mul_right (firstReturnMass_mem _ rfl).2 _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  funext x
  exact extinctionVector_eq_one_of_reach isPositiveLaw_lawA
    (((isIrreducible_meanMatrix_iff isPositiveLaw_lawA).1 isIrreducible_meanMatrix_lawA
      (.inl 0) x).to_reflTransGen) h0

/-- **The law from B on the linked climbs does not finish.** -/
theorem not_isFinishing_lawB : ¬ linkedClimb.IsFinishing lawB.rows := fun h => by
  have h1 := (extinctionVector_linkedSum_inl_le 0 root linkBack survivingLaw climbTower 0).trans
    (extinctionVector_survivingLaw_le 0)
  have h2 : linkedClimb.extinctionVector lawB.rows (.inl 0) = 1 := congrFun h _
  exact absurd (h2.symm.le.trans h1) (not_le.2 (by rw [ENNReal.ofReal_lt_one]; norm_num))

/-- **The global rate of the law from A on the linked climbs is above one** at every rule. -/
theorem one_lt_globalRate_lawA (x : ℕ ⊕ BlockRule) : 1 < linkedClimb.globalRate lawA.rows x := by
  have h1 : 1 < linkedClimb.globalRate lawA.rows (.inr root) := by
    refine lt_of_lt_of_le ?_ (globalRate_le_globalRate_linkedSum 0 root linkBack finishingLaw
      climbTower root)
    rw [(rates_eq_three_halves root).2.1]
    rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
    norm_num
  rwa [globalRate_eq, isIrreducible_meanMatrix_lawA.rowGrowthRate_eq x (.inr root), ← globalRate_eq]

/-- **The law from A on the linked climbs is in cell 5.** -/
theorem isCell5_lawA : linkedClimb.IsCell5 lawA.rows := ⟨one_lt_globalRate_lawA, isFinishing_lawA⟩

/-- **The law from B on the linked climbs is in cell 6.** -/
theorem isCell6_lawB : linkedClimb.IsCell6 lawB.rows := by
  refine ⟨fun x => ?_, not_isFinishing_lawB, fun x => ?_⟩
  · rw [globalRate_eq, ← meanMatrix_lawA_eq, ← globalRate_eq]
    exact one_lt_globalRate_lawA x
  · rw [localRate_eq, ← meanMatrix_lawA_eq, ← localRate_eq]
    by_contra h
    have h1 := extinctionVector_lt_one_of_one_lt_localRate productive_linkedClimb
      isPositiveLaw_lawA isIrreducible_meanMatrix_lawA (not_le.1 h) x
    rw [show linkedClimb.extinctionVector lawA.rows x = 1 from congrFun isFinishing_lawA x] at h1
    exact lt_irrefl _ h1

end BoundedCellFiveSixWitness

end CountableSkeleton

end PricedGrammars
