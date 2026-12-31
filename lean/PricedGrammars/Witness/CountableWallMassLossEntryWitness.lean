/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableWallMassLossWitness

/-!
# Witness: the facts of the rule with infinitely many productions that loses its mass at the wall

The grammar `R → ⟨C_k⟩` (`k ≥ 1`) at `6/(π²k²)`, `C_k → ⟨C_k⟩ | a` at `(1 − 1/k, 1/k)`, unit charge
(`CountableSkeleton.WallMassLossWitness.lossLaw`; the rule `C_k` is `some (k − 1)`), with its
facts in one statement: at most one reference per production; every `C_k` has finitely many
productions (`R` is the rule with infinitely many productions:
`CountableSkeleton.WallMassLossWitness.not_hasFiniteProductions`); the rows in closed form; the loop
at `C_1` has probability `0`; the mean matrix at `C_k` is multiplication by `1 − 1/k`;
`Σ_k k·6/(π²k²) = ∞`; and the expected charge of `C_k` is at most `k` at every share scale
`1 < 𝔰 < ∞` and at least `k` at `𝔰 = 1`.

## Main results

* `CountableSkeleton.WallMassLossWitness.lossLaw_entry` — the facts above.

## Modeling decisions

* `k = n + 1` for the rule `some n`; the rows are read in `[0, ∞]`, the start row
  `6/(π²k²)` through `ENNReal.ofReal` as `6/π² · 1/k²`, and `Σ_k k·6/(π²k²)` through
  `CountableSkeleton.WallMassLossWitness.startRow`.

## Scope

* Witness facts at one law; the read-off at the wall is
  `CountableSkeleton.WallMassLossWitness.wallReadOff_loses_rowMass`.

## Tags

witness, countable skeleton, infinitely many productions, wall
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WallMassLossWitness

/-- **The facts of the law `lossLaw`** on `R → ⟨C_k⟩`, `C_k → ⟨C_k⟩ | a`: at most one reference per
production; every `C_k` has finitely many productions; `Q(⟨C_k⟩ | R) = 6/(π²k²)` and `C_k` at
`(1 − 1/k, 1/k)`; the loop at `C_1` has probability `0`; the mean matrix at `C_k` multiplies by
`1 − 1/k`; `Σ_k k·Q(⟨C_k⟩ | R) = ∞`; the expected charge of `C_k` at the unit charge is at most `k`
above the wall and at least `k` at it (`k = n + 1`). -/
theorem lossLaw_entry :
    lossSkeleton.RefsBoundedBy 1 ∧
      (∀ n : ℕ, Finite (lossSkeleton.Production (some n))) ∧
      (∀ n : ℕ,
        lossLaw.rows none n = ENNReal.ofReal (6 / Real.pi ^ 2 * (1 / ((n : ℝ) + 1) ^ 2))) ∧
      (∀ n : ℕ, lossLaw.rows (some n) true = 1 - ((n : ℝ≥0∞) + 1)⁻¹ ∧
        lossLaw.rows (some n) false = ((n : ℝ≥0∞) + 1)⁻¹) ∧
      lossLaw.rows (some 0) true = 0 ∧
      (∀ (y : Option ℕ → ℝ≥0∞) (n : ℕ), (lossSkeleton.meanMatrix lossLaw.rows • y) (some n) =
        (1 - ((n : ℝ≥0∞) + 1)⁻¹) * y (some n)) ∧
      ∑' n : ℕ, startRow n * ((n : ℝ≥0∞) + 1) = ⊤ ∧
      (∀ {s : ℝ≥0∞}, 1 < s → s ≠ ⊤ → ∀ n : ℕ,
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n) ≤
          n + 1) ∧
      ∀ n : ℕ, (n : ℝ≥0∞) + 1 ≤
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows 1 (some n) := by
  refine ⟨refsBoundedBy_one, fun _ => inferInstanceAs (Finite Bool), fun _ => rfl,
    fun n => ?_, ?_, meanMatrix_smul_some, tsum_startRow_mul_succ,
    fun hs hst n => discountedExpectedCharge_some_le hs hst n, le_discountedExpectedCharge_one_some⟩
  · rw [lossLaw_rows_some, lossLaw_rows_some]
    exact ⟨rfl, rfl⟩
  · rw [lossLaw_rows_some, if_pos rfl, stopProb]
    simp

end WallMassLossWitness

end CountableSkeleton

end PricedGrammars
