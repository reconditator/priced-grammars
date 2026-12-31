/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleDoubling
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.FirstReturnLeastFixedPoint
import PricedGrammars.Classical.NonnegKernel.RowScaledTaboo
import PricedGrammars.Countable.CoreRuleDoublingReadings

/-!
# The doubling move's first-return mass at every diagonal entry

The core-rule doubling move at `o` (`CountableSkeleton.ProperLaw.coreRuleDoublingLaw`, a law of the
doubled skeleton, read and never installed) moves the first-return mass at `o` to
`2t + (1 − t) frm_o(1)` at every `t ≤ 1`, whether the mean `M_Q(o, o)` is finite or not, and reaches
every value in `[frm_o(1), 2)` at some `t < 1`.

## Main results

* `CountableSkeleton.ProperLaw.firstReturnMass_coreRuleDoublingLaw` — every proper law, `t ≤ 1`:
  `frm'_o(1) = 2t + (1 − t) frm_o(1)`.
* `CountableSkeleton.ProperLaw.exists_firstReturnMass_coreRuleDoublingLaw_eq` — every proper law:
  every `v` with `frm_o(1) ≤ v < 2` is `frm'_o(1)` at some `t < 1`.

## Modeling decisions

* The identities are in `[0, ∞]` and take no hypothesis on `M_Q(o, o)`. At an infinite diagonal
  entry and `t < 1` both sides are `∞`, the first-return mass at `o` being at least the diagonal
  entry (`CountableSkeleton.meanMatrix_le_firstReturnMass`).
* The second result needs no hypothesis on `M_Q(o, o)`: `frm_o(1) ≤ v < 2` makes it finite.

## Scope

* Only the first-return mass at the core rule `o` is treated; the block data and the unfinished
  mass under the move are `CountableSkeleton.blockGrowthRate_coreRuleDoublingLaw`,
  `CountableSkeleton.evalENNReal_tabooRowSumSeries_coreRuleDoublingLaw_eq_top_iff` and
  `CountableSkeleton.unfinishedMass_coreRuleDoublingLaw`.

## Tags

countable skeleton, core rule, doubling move, first-return mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {o : V} {t : ℝ≥0∞}

/-- The first-return mass at `o` is at least the diagonal mean `M_Q(o, o)`. -/
theorem meanMatrix_le_firstReturnMass (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.meanMatrix Q o o ≤ G.firstReturnMass Q o := by
  rw [firstReturnMass_eq, NonnegKernel.evalENNReal_firstReturnSeries_one_eq_add_tsum]
  exact le_self_add

/-- **The doubling move moves the first-return mass at `o` to `2t + (1 − t) frm_o(1)`, at every
diagonal entry**: for every proper law and `t ≤ 1`, finite `M_Q(o, o)` or not. -/
theorem ProperLaw.firstReturnMass_coreRuleDoublingLaw (Q : G.ProperLaw) (ht : t ≤ 1) :
    (G.coreRuleDoubling o).firstReturnMass (Q.coreRuleDoublingLaw o ht).rows o =
      2 * t + (1 - t) * G.firstReturnMass Q.rows o := by
  by_cases hoo : G.meanMatrix Q.rows o o ≠ ⊤ ∨ t = 1
  · rcases hoo with hoo | rfl
    · exact CountableSkeleton.firstReturnMass_coreRuleDoublingLaw ht hoo
    · classical
      obtain ⟨hrow, hself⟩ := ProperLaw.meanMatrix_coreRuleDoublingLaw_rowScale (Q := Q) (o := o) ht
      have h := NonnegKernel.evalENNReal_firstReturnSeries_add_of_rowScale hrow hself 1
      rw [ProperLaw.meanMatrix_coreRuleDoublingLaw_self ht, if_pos rfl] at h
      simpa [firstReturnMass_eq] using h
  rw [not_or, not_not] at hoo
  obtain ⟨hoo, ht1⟩ := hoo
  have hpos : 1 - t ≠ 0 := (tsub_pos_of_lt (lt_of_le_of_ne ht ht1)).ne'
  have hf : G.firstReturnMass Q.rows o = ⊤ := top_unique (hoo ▸ meanMatrix_le_firstReturnMass _ o)
  rw [hf, ENNReal.mul_top hpos, add_top]
  refine top_unique ((le_of_eq ?_).trans (meanMatrix_le_firstReturnMass _ o))
  rw [ProperLaw.meanMatrix_coreRuleDoublingLaw_self ht, hoo, ENNReal.mul_top hpos, top_add]

/-- **The doubling move reaches every first-return mass in `[frm_o(1), 2)`, at every diagonal
entry**: for every proper law and every `v` with `frm_o(1) ≤ v < 2`, some `t < 1` gives
`frm'_o(1) = v`. -/
theorem ProperLaw.exists_firstReturnMass_coreRuleDoublingLaw_eq (Q : G.ProperLaw) {v : ℝ≥0∞}
    (hfv : G.firstReturnMass Q.rows o ≤ v) (hv : v < 2) :
    ∃ (t : ℝ≥0∞) (ht : t < 1),
      (G.coreRuleDoubling o).firstReturnMass (Q.coreRuleDoublingLaw o ht.le).rows o = v :=
  CountableSkeleton.exists_firstReturnMass_coreRuleDoublingLaw_eq
    (ne_top_of_lt ((meanMatrix_le_firstReturnMass _ o).trans hfv |>.trans_lt hv)) hfv hv

end CountableSkeleton

end PricedGrammars
