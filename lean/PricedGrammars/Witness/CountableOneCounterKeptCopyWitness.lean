/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterKeptCopy
public import PricedGrammars.Witness.CountableOneCounterWalkWitness

/-!
# Witness: the named law of the kept table is not the law on the boundary walk

On the boundary walk read as a one-counter pattern (`R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`,
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩ | ⟨R_{n−1}⟩`), take the rows `1/3` at every production, the
root-choice law of equal shares at the unit charge, whose finishing probabilities are
`(1 + √2)^{−(n+1)} < 1`. The kept table of these rows on the rooted labelled copy of the base
grammar by the levels has named-law rows that are the conditioned rows: at level `1` the downward
production (the reference at shift `−1`, to level `0`) gets `(1 + √2)/3 = (1/3)·q_0/q_1`, not
`1/3`. So the named law of the kept table is the law itself
only where the law finishes; here it does not.

## Main results

* `OneCounterPattern.OneCounterKeptCopyWitness.extinctionDualRows_levelTable_thirdPattern` — the
  named-law row of the kept table at the downward production (shift `−1`) of level `1` is
  `(1 + √2)/3`.
* `OneCounterPattern.OneCounterKeptCopyWitness.exists_namedLaw_ne_thirdPattern` — for every start
  weight of the copy, some named-law row of the kept table differs from the row of the law.

## Modeling decisions

* The pattern, its rows and the closed-form finishing probabilities and conditioned rows are those
  of `PricedGrammars.OneCounterPattern.OneCounterWalkWitness`; the kept table is
  `OneCounterPattern.levelTable` at the start index `()` and any start weight.

## Scope

* One witness: one pattern, one row function, one production. The general identification
  (named-law rows are the conditioned rows; they are the law's rows exactly when the law finishes)
  is `OneCounterPattern.levelTable_namedLaw`.

## Tags

witness, one-counter pattern, boundary walk, labelled copy, conditioned law, named law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton CountableSkeleton.LabeledCopy OneCounterWalkWitness

namespace OneCounterKeptCopyWitness

/-- **The kept table of the equal rows of the boundary walk conditions the downward step at level
`1`**: its named-law row at the kept production over the interior production of shift `−1` at level
`1` is `(1 + √2)/3`. -/
theorem extinctionDualRows_levelTable_thirdPattern (π : ℕ → ℝ≥0∞) :
    (rootedCopy boundaryWalkPattern.baseSkeleton (fun _ => ℕ) ()).extinctionDualRows
        (boundaryWalkPattern.levelTable () π thirdPattern) (some ⟨(), 1⟩)
        (boundaryWalkPattern.toKept (boundaryWalkPattern.interiorProd (n := 0 + 1) (by simp)
          0)).1 =
      3⁻¹ * BoundaryWalkWitness.growth := by
  rw [extinctionDualRows_levelTable]
  change (oneCounter boundaryWalkPattern).extinctionDualRows thirdPattern (0 + 1, ())
    (boundaryWalkPattern.keptProductionEquiv ⟨(), 0 + 1⟩ (boundaryWalkPattern.toKept _)) = _
  rw [keptProductionEquiv_toKept]
  exact (boundaryWalkPattern_facts.2.2.2.2.2 0).1

/-- **The named law of the kept table is not the law** on the boundary walk at the equal rows:
for every start weight, some named-law row of the kept table differs from the row of `1/3`. -/
theorem exists_namedLaw_ne_thirdPattern (π : ℕ → ℝ≥0∞) :
    ∃ (x : Σ _ : Unit, ℕ) (e : boundaryWalkPattern.levelCopy.Production x),
      (rootedCopy boundaryWalkPattern.baseSkeleton (fun _ => ℕ) ()).extinctionDualRows
          (boundaryWalkPattern.levelTable () π thirdPattern) (some x) e.1 ≠
        thirdPattern (levelRuleEquiv x) (boundaryWalkPattern.keptProductionEquiv x e) := by
  refine ⟨⟨(), 1⟩, boundaryWalkPattern.toKept (boundaryWalkPattern.interiorProd (n := 0 + 1)
    (by simp) 0), ?_⟩
  rw [extinctionDualRows_levelTable_thirdPattern]
  change 3⁻¹ * BoundaryWalkWitness.growth ≠ 3⁻¹
  intro h
  have h3 : (3⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have h3' : (3⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hg : BoundaryWalkWitness.growth = 1 := by
    exact (ENNReal.mul_right_inj h3 h3').mp (h.trans (mul_one _).symm)
  rw [BoundaryWalkWitness.growth, ENNReal.ofReal_eq_one] at hg
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end OneCounterKeptCopyWitness

end OneCounterPattern

end PricedGrammars

end
