/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableDoublingOnlyWitness
import PricedGrammars.Countable.ChargeTiltReading

/-!
# The rule that only doubles: the end of the charge tilt is not a law

On `S → ⟨S⟩⟨S⟩` at its only law (`CountableSkeleton.DoublingOnlyWitness.doublingOnly`,
`CountableSkeleton.DoublingOnlyWitness.doublingLaw`) no rule can finish: `q = 0` and `L_x = 0`.
The charge-tilted rows at every `x` and the conditioned rows are then the zero rows (`0/0 = 0`), so
the identities that read the conditioned law as the end of the charge tilt hold only between zero
rows, none of which is a law:
* at `x = 1`, `L_1 = q = 0` and `Q^{(1)} = Q_fin = 0`;
* the finishing probabilities `q = 0` are a fixed point of the tree system and the rows they
  condition are zero;
* the expected charges `𝔼_{Q^{(x)}}[Γ]` and `𝔼_{Q_fin}[Γ]`, read as the expected charge of the zero
  rows, are `0` at every `x`: the limit as `x ↑ 1` holds as `0 → 0` and says nothing about a law.

## Main results

All in `PricedGrammars.CountableSkeleton.DoublingOnlyWitness`.
* `chargeTiltRows_eq_zero`, `extinctionDualRows_eq_zero` — the charge-tilted rows (every charge,
  every `x`) and the conditioned rows are zero.
* `chargeTiltRows_one_eq_extinctionDualRows_not_law` — at `x = 1`: `L_1 = q = 0`,
  `Q^{(1)} = Q_fin`, and their row sums are `0`.
* `isTreeSystemFixedPoint_extinctionVector_fixedPointDualRows_eq_zero` — `q` is a fixed point of
  the tree system and conditions the zero rows.
* `expectedCharge_chargeTiltRows_eq_zero`, `expectedCharge_extinctionDualRows_eq_zero` —
  both expected charges are `0`.

## Modeling decisions

* "Not a law" is read as a row sum different from one, as in the witness module.

## Scope

* A witness: one skeleton that is not productive. It shows that the conditioned-law readings of
  the charge tilt are not available where a rule cannot finish; it does not exhibit a law at
  which the limit of the expected charges fails.

## Tags

witness, countable skeleton, productive, charge tilt, conditioned law, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoublingOnlyWitness

/-- **The charge-tilted rows are zero**, at every charge and every `x`. Here the grammar is
`S → ⟨S⟩⟨S⟩` at its only law. -/
theorem chargeTiltRows_eq_zero (γ : ∀ R, doublingOnly.Production R → ℝ≥0) (x : ℝ≥0∞) :
    doublingOnly.chargeTiltRows γ doublingLaw.rows x = fun _ _ => 0 := by
  funext R p
  exact ENNReal.tsum_eq_zero.1 (tsum_chargeTiltRows_eq_zero γ x R) p

/-- **The conditioned rows are zero.** Here the grammar is `S → ⟨S⟩⟨S⟩` at its only law. -/
theorem extinctionDualRows_eq_zero :
    doublingOnly.extinctionDualRows doublingLaw.rows = fun _ _ => 0 := by
  funext R p
  exact ENNReal.tsum_eq_zero.1 (tsum_extinctionDualRows_eq_zero R) p

/-- **At `x = 1` the tilt is the conditioned rows, and neither is a law**: `L_1 = q = 0`,
`Q^{(1)} = Q_fin`, and their row sums are `0`. Here the grammar is `S → ⟨S⟩⟨S⟩` at its only law. -/
theorem chargeTiltRows_one_eq_extinctionDualRows_not_law
    (γ : ∀ R, doublingOnly.Production R → ℝ≥0) :
    doublingOnly.chargeTransform γ doublingLaw.rows 1 =
        doublingOnly.extinctionVector doublingLaw.rows ∧
      doublingOnly.extinctionVector doublingLaw.rows = 0 ∧
      doublingOnly.chargeTiltRows γ doublingLaw.rows 1 =
        doublingOnly.extinctionDualRows doublingLaw.rows ∧
      ∀ R, ∑' p, doublingOnly.extinctionDualRows doublingLaw.rows R p = 0 :=
  ⟨chargeTransform_one γ _, extinctionVector_eq_zero, chargeTiltRows_one γ _,
    tsum_extinctionDualRows_eq_zero⟩

/-- **The finishing probabilities condition the zero rows**: `q = 0` is a fixed point of the tree
system in `[0, 1]`, and the rows it conditions are zero. Here the grammar is `S → ⟨S⟩⟨S⟩` at its
only law. -/
theorem isTreeSystemFixedPoint_extinctionVector_fixedPointDualRows_eq_zero :
    doublingOnly.IsTreeSystemFixedPoint doublingLaw.rows
        (doublingOnly.extinctionVector doublingLaw.rows) ∧
      doublingOnly.fixedPointDualRows doublingLaw.rows
        (doublingOnly.extinctionVector doublingLaw.rows) = fun _ _ => 0 :=
  ⟨⟨extinctionVector_le_one doublingLaw, generatingMap_extinctionVector _⟩,
    (fixedPointDualRows_extinctionVector _).trans extinctionDualRows_eq_zero⟩

/-- The expected charge of the zero rows is zero, at every charge. Here the grammar is `S → ⟨S⟩⟨S⟩`.
-/
theorem expectedCharge_zero_rows (γ : ∀ R, doublingOnly.Production R → ℝ≥0) :
    doublingOnly.expectedCharge γ (fun _ _ => 0) = 0 := by
  funext R
  have hd : doublingOnly.chargePerNode γ (fun _ _ => 0) = 0 := by
    funext S; simp [chargePerNode_apply]
  simp [expectedCharge, hd, NonnegKernel.potential_apply]

/-- **The expected charge of the charge-tilted rows is zero** at every `x`. Here the grammar is
`S → ⟨S⟩⟨S⟩` at its only law. -/
theorem expectedCharge_chargeTiltRows_eq_zero (γ : ∀ R, doublingOnly.Production R → ℝ≥0)
    (x : ℝ≥0∞) :
    doublingOnly.expectedCharge γ (doublingOnly.chargeTiltRows γ doublingLaw.rows x) = 0 := by
  rw [chargeTiltRows_eq_zero, expectedCharge_zero_rows]

/-- **The expected charge of the conditioned rows is zero.** Here the grammar is `S → ⟨S⟩⟨S⟩` at its
only law. -/
theorem expectedCharge_extinctionDualRows_eq_zero
    (γ : ∀ R, doublingOnly.Production R → ℝ≥0) :
    doublingOnly.expectedCharge γ (doublingOnly.extinctionDualRows doublingLaw.rows) = 0 := by
  rw [extinctionDualRows_eq_zero, expectedCharge_zero_rows]

end DoublingOnlyWitness

end CountableSkeleton

end PricedGrammars
