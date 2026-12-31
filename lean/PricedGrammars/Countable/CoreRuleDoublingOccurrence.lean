/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleDoubling
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Countable.CoreRuleDoublingReadings
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The core-rule doubling keeps a law strictly positive, irreducible and with finitely many
productions at every rule

The doubled law `CountableSkeleton.ProperLaw.coreRuleDoublingLaw` at `0 < t < 1` keeps the standing
properties of the law it is read from: the doubled skeleton is productive and has finitely many
productions at every rule when the skeleton does, the doubled law is strictly positive when the law
is, and its mean matrix is irreducible when that of the law is. So, on a productive skeleton, from
one strictly positive irreducible law with finitely many productions at every rule and first-return
mass below one at a rule `o`, the doubling move gives laws of the same kind with first-return mass
at `o` below one, equal to one, or above one, with the same block growth rate at `o`, the same
finiteness of the block series at one, and the same positivity of the unfinished mass at `{o}`.

## Main results

* `CountableSkeleton.productive_coreRuleDoubling`,
  `CountableSkeleton.hasFiniteProductions_coreRuleDoubling` — productivity and finitely many
  productions at every rule pass to the doubled skeleton.
* `CountableSkeleton.ProperLaw.isPositiveLaw_coreRuleDoublingLaw` — `0 < t < 1`: the doubled law
  of a strictly positive law is strictly positive.
* `CountableSkeleton.ProperLaw.isIrreducible_coreRuleDoublingLaw` — `t < 1`: irreducibility of
  the mean matrix passes to the doubled law.
* `CountableSkeleton.meanMatrix_ne_top_of_hasFiniteProductions` — finitely many productions at every
  rule give finite entries of the mean matrix of every law.
* `CountableSkeleton.firstReturnMass_lt_one_of_localRate_lt_one` — any row function: local rate
  below one at `o` gives first-return mass below one at `o`.
* `CountableSkeleton.exists_firstReturnMass_compare_of_firstReturnMass_lt_one` — on a productive
  skeleton with finitely many productions at every rule, a strictly positive law with irreducible
  mean matrix and `frm_o(1) < 1`: for every place of `frm_o(1)` against one there is a law of the
  same kind on a skeleton over the same rules with that place and the same block data and
  unfinished-mass bit at `o`.

## Modeling decisions

* The place of the first-return mass against one is the `Ordering` `compare (frm_o(1)) 1`, so
  "below, at or above one" is one quantifier.
* The laws produced live on the doubled skeleton (or on the skeleton itself, for "below one");
  they are laws read as they stand, used to show which coordinates occur together.

## Scope

* Only the coordinates at the core rule `o` are tracked; the other rules are not read.
* "Above one" is reached with the value `3/2`; the move reaches every value in `[frm_o(1), 2)` at
  some `t < 1` (`CountableSkeleton.exists_firstReturnMass_coreRuleDoublingLaw_eq`).

## Tags

countable skeleton, core rule, doubling move, first-return mass, irreducible, strictly positive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- **The doubled skeleton of a productive skeleton is productive.** -/
theorem productive_coreRuleDoubling (hG : G.Productive) (o : V) :
    (G.coreRuleDoubling o).Productive := by
  intro R
  induction hG R with
  | step p _ ih => exact IsProductive.step (Sum.inl p) fun S h => ih S h

/-- **The doubled skeleton of a skeleton with finitely many productions at every rule has
finitely many productions at every rule.** -/
theorem hasFiniteProductions_coreRuleDoubling (hfr : G.HasFiniteProductions) (o : V) :
    (G.coreRuleDoubling o).HasFiniteProductions := fun R => by
  have := hfr R
  exact inferInstanceAs (Finite (G.Production R ⊕ PLift (R = o)))

/-- **At `0 < t < 1` the doubled law of a strictly positive law is strictly positive.** -/
theorem ProperLaw.isPositiveLaw_coreRuleDoublingLaw {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    {o : V} {t : ℝ≥0∞} (ht0 : 0 < t) (ht : t < 1) :
    IsPositiveLaw (Q.coreRuleDoublingLaw o ht.le) := by
  classical
  intro R x
  change 0 < (Q.coreRuleDoublingLaw o ht.le).rows R x
  rw [coreRuleDoublingLaw_rows]
  rcases x with p | h
  · rw [coreRuleDoublingRows_inl]
    refine ENNReal.mul_pos ?_ (hpos R p).ne'
    split_ifs
    · exact (tsub_pos_of_lt ht).ne'
    · exact one_ne_zero
  · exact ht0

/-- **At `t < 1` the doubled law of a law with irreducible mean matrix has an irreducible mean
matrix.** -/
theorem ProperLaw.isIrreducible_coreRuleDoublingLaw {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} {t : ℝ≥0∞} (ht : t < 1) :
    ((G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht.le).rows).IsIrreducible := by
  classical
  intro R S
  refine Relation.TransGen.mono (fun a b hab => ?_) R S (hirr R S)
  by_cases ha : a = o
  · subst ha
    rw [meanMatrix_coreRuleDoublingLaw_self ht.le]
    intro h0
    have h1 := (add_eq_zero.1 h0).1
    rcases mul_eq_zero.1 h1 with h | h
    · exact (tsub_pos_of_lt ht).ne' h
    · exact hab h
  · rw [meanMatrix_coreRuleDoublingLaw_of_ne ht.le ha]
    exact hab

/-- **Local rate below one gives first-return mass below one**, for any row function. -/
theorem firstReturnMass_lt_one_of_localRate_lt_one {Q : ∀ R, G.Production R → ℝ≥0∞} {o : V}
    (h : G.localRate Q o < 1) : G.firstReturnMass Q o < 1 := by
  rw [firstReturnMass_eq]
  refine NonnegKernel.evalENNReal_firstReturnSeries_lt_one _ _ ?_
  rw [← localRate_eq]
  exact ENNReal.one_lt_inv.2 h

/-- **A skeleton with finitely many productions at every rule has finite entries of the mean
matrix** under every law. -/
theorem meanMatrix_ne_top_of_hasFiniteProductions (hfr : G.HasFiniteProductions) (Q : G.ProperLaw)
    (R S : V) :
    G.meanMatrix Q.rows R S ≠ ⊤ := by
  have h1 := pow_smul_one_ne_top_of_hasFiniteProductions hfr Q 1 R
  rw [pow_one] at h1
  refine ne_top_of_le_ne_top h1 ?_
  rw [NonnegKernel.smul_apply]
  exact (le_of_eq (mul_one _).symm).trans (ENNReal.le_tsum (f := fun S =>
    G.meanMatrix Q.rows R S * 1) S)

/-- **From a base law with first-return mass below one, the doubling move reaches every place of
the first-return mass against one, keeping the block data and the unfinished-mass bit**: on a
productive skeleton with finitely many productions at every rule, for a strictly positive law with
irreducible mean matrix and `frm_o(1) < 1`, and for every `c : Ordering`, some strictly positive law
with irreducible mean matrix on a productive skeleton with finitely many productions at every rule
over the same rules has `compare (frm'_o(1)) 1 = c`, the same block growth rate at `o`, a block
series at one infinite exactly when that of the base is, and unfinished mass at `{o}` zero exactly
when that of the base is. -/
theorem exists_firstReturnMass_compare_of_firstReturnMass_lt_one (hG : G.Productive)
    (hfr : G.HasFiniteProductions) {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hf : G.firstReturnMass Q.rows o < 1)
    (c : Ordering) :
    ∃ (G' : CountableSkeleton.{u, v} V) (Q' : G'.ProperLaw), G'.Productive ∧ G'.HasFiniteProductions
        ∧
      IsPositiveLaw Q' ∧ (G'.meanMatrix Q'.rows).IsIrreducible ∧
      compare (G'.firstReturnMass Q'.rows o) 1 = c ∧
      G'.blockGrowthRate Q'.rows o = G.blockGrowthRate Q.rows o ∧
      (((G'.meanMatrix Q'.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ↔
        ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤) ∧
      (G'.unfinishedMass Q'.rows {o} o = 0 ↔ G.unfinishedMass Q.rows {o} o = 0) := by
  have hoo := meanMatrix_ne_top_of_hasFiniteProductions hfr Q o o
  -- the doubled law at a target value `v ∈ [1, 2)`
  have key : ∀ v : ℝ≥0∞, 1 ≤ v → v < 2 →
      ∃ (G' : CountableSkeleton.{u, v} V) (Q' : G'.ProperLaw), G'.Productive
          ∧ G'.HasFiniteProductions ∧
        IsPositiveLaw Q' ∧ (G'.meanMatrix Q'.rows).IsIrreducible ∧
        G'.firstReturnMass Q'.rows o = v ∧
        G'.blockGrowthRate Q'.rows o = G.blockGrowthRate Q.rows o ∧
        (((G'.meanMatrix Q'.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤ ↔
          ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤) ∧
        (G'.unfinishedMass Q'.rows {o} o = 0 ↔ G.unfinishedMass Q.rows {o} o = 0) := by
    intro v hv1 hv2
    obtain ⟨t, ht, hfrm⟩ := exists_firstReturnMass_coreRuleDoublingLaw_eq hoo (hf.le.trans hv1) hv2
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      subst h0
      rw [firstReturnMass_coreRuleDoublingLaw _ hoo, mul_zero, zero_add, tsub_zero,
        one_mul] at hfrm
      exact absurd (hfrm ▸ hf) (not_lt.2 hv1)
    refine ⟨G.coreRuleDoubling o, Q.coreRuleDoublingLaw o ht.le, productive_coreRuleDoubling hG o,
      hasFiniteProductions_coreRuleDoubling hfr o, ProperLaw.isPositiveLaw_coreRuleDoublingLaw hpos
          ht0 ht,
      ProperLaw.isIrreducible_coreRuleDoublingLaw hirr ht, hfrm,
      blockGrowthRate_coreRuleDoublingLaw ht,
      evalENNReal_tabooRowSumSeries_coreRuleDoublingLaw_eq_top_iff ht, ?_⟩
    rw [unfinishedMass_coreRuleDoublingLaw ht.le, mul_eq_zero, or_iff_right]
    exact (tsub_pos_of_lt ht).ne'
  cases c with
  | lt =>
    exact ⟨G, Q, hG, hfr, hpos, hirr, compare_lt_iff_lt.2 hf, rfl, Iff.rfl, Iff.rfl⟩
  | eq =>
    obtain ⟨G', Q', h1, h2, h3, h4, h5, h6⟩ := key 1 le_rfl (by norm_num)
    exact ⟨G', Q', h1, h2, h3, h4, compare_eq_iff_eq.2 h5, h6⟩
  | gt =>
    obtain ⟨G', Q', h1, h2, h3, h4, h5, h6⟩ := key (3 / 2)
      (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)
      (by rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num)
    refine ⟨G', Q', h1, h2, h3, h4, compare_gt_iff_gt.2 ?_, h6⟩
    rw [h5, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    norm_num

end CountableSkeleton

end PricedGrammars

end
