/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterRates
public import PricedGrammars.Witness.CountableOneCounterFinishingWitness

/-!
# The killed-walk criterion of one-counter laws needs a productive skeleton

On a productive one-counter skeleton, a strictly positive, law-homogeneous one-counter law with one
rule per level and an irreducible mean matrix finishes exactly when its local rate is at most one
and the branching walk of its interior, killed below the boundary, dies out
(`OneCounterPattern.isFinishing_oneCounter_iff`). At a nondegenerate interior the criterion holds on
every one-counter skeleton
(`OneCounterPattern.isFinishing_oneCounter_iff_of_not_isDegenerateInterior`). This module shows that
at a degenerate interior it does not.

The skeleton is `R_0 → ⟨R_1⟩` with the interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at the rows
`(3/10, 7/10)` (`n ≥ 1`): `OneCounterPattern.OneCounterFinishingWitness.upPattern` at the law
`OneCounterPattern.OneCounterFinishingWitness.upLaw`. Every interior production has exactly one
reference, so the interior is degenerate; no rule has a finite derivation, so the skeleton is not
productive. Every local rate is at most one. The killed walk dies: its mean step series
`3/10 · 𝔷 + 7/10 · 𝔷⁻¹` is `11/12 < 1` at `𝔷 = 3/2`. Yet nothing finishes.

## Main results

* `OneCounterPattern.OneCounterKilledWalkDiesWitness.witness_upPattern_killedWalk_dies` — on
  `upPattern` at `upLaw`: not productive, strictly positive, law-homogeneous, irreducible,
  degenerate interior, every local rate at most one, the killed walk dies, and the law does not
  finish; so the equivalence of finishing with "local rate at most one and the killed walk dies"
  fails at every rule.

## Modeling decisions

* The killed walk is `KilledBranchingWalk` at the interior weights `interiorWeight` and counts
  `interiorCount` of the pattern; it dies when its extinction vector is `1` at every position.
* The walk's death is read from the mean step series below one at one point `𝔷 ≥ 1`
  (`KilledBranchingWalk.extinctionVector_eq_one_of_stepGenFun_lt_one`), which carries no
  nondegeneracy hypothesis.

## Scope

A witness: one skeleton at one law. It bounds the killed-walk criterion of one-counter laws at a
degenerate interior; it says nothing about nondegenerate interiors, where the criterion holds
without a productive skeleton.

## Tags

witness, one-counter pattern, killed branching walk, degenerate interior, productive, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterKilledWalkDiesWitness

open CountableSkeleton OneCounterFinishingWitness

/-- The interior weights of `upLaw` add to one. -/
theorem sum_interiorWeight_upLaw : ∑ p, upPattern.interiorWeight upLaw.rows p = 1 := by
  rw [Fin.sum_univ_two]
  simp only [interiorWeight, upLaw, interiorRow_pmLaw_zero, interiorRow_pmLaw_one,
    ENNReal.toNNReal_coe]
  rw [← NNReal.coe_inj]
  push_cast [three_tenths_le_one]
  norm_num

/-- **The killed walk of `upLaw` dies**: its mean step series is below one at `𝔷 = 3/2`. -/
theorem killedWalk_upLaw_dies :
    KilledBranchingWalk.extinctionVector (upPattern.interiorWeight upLaw.rows)
      upPattern.interiorCount = 1 := by
  refine KilledBranchingWalk.extinctionVector_eq_one_of_stepGenFun_lt_one sum_interiorWeight_upLaw
    (z := 3 / 2) (by norm_num) ?_
  change NonnegKernel.stepGenFun (upPattern.interiorStep upLaw.rows) (3 / 2) < 1
  rw [stepGenFun_interiorStep, upLaw, interiorMean_pmLaw]
  push_cast [three_tenths_le_one]
  norm_num

/-- **At a degenerate interior the killed-walk criterion needs a productive skeleton.** On
`upPattern` at `upLaw` the skeleton is not productive, the law is strictly positive and
law-homogeneous with an irreducible mean matrix, the interior is degenerate, every local rate is at
most one and the killed walk dies, yet the law does not finish: at every rule `o`, finishing is
not equivalent to "the local rate at `o` is at most one and the killed walk dies". -/
theorem witness_upPattern_killedWalk_dies :
    ¬ (oneCounter upPattern).Productive ∧ IsPositiveLaw upLaw ∧
      upPattern.IsLawHomogeneous upLaw ∧
      ((oneCounter upPattern).meanMatrix upLaw.rows).IsIrreducible ∧
      upPattern.IsDegenerateInterior ∧
      (∀ o, (oneCounter upPattern).localRate upLaw.rows o ≤ 1) ∧
      KilledBranchingWalk.extinctionVector (upPattern.interiorWeight upLaw.rows)
        upPattern.interiorCount = 1 ∧
      ¬ (oneCounter upPattern).IsFinishing upLaw.rows ∧
      ∀ o, ¬ ((oneCounter upPattern).IsFinishing upLaw.rows ↔
        (oneCounter upPattern).localRate upLaw.rows o ≤ 1 ∧
          KilledBranchingWalk.extinctionVector (upPattern.interiorWeight upLaw.rows)
            upPattern.interiorCount = 1) := by
  obtain ⟨hnp, hpos, hhom, hirr, hdeg, hloc, -, hq⟩ := productive_needed_witness
  have hnf : ¬ (oneCounter upPattern).IsFinishing upLaw.rows := fun h => by
    have h0 := congrFun (h.symm.trans hq) (0, ())
    simp at h0
  exact ⟨hnp, hpos, hhom, hirr, hdeg, hloc, killedWalk_upLaw_dies, hnf,
    fun o h => hnf (h.2 ⟨hloc o, killedWalk_upLaw_dies⟩)⟩

end OneCounterKilledWalkDiesWitness

end OneCounterPattern

end PricedGrammars
