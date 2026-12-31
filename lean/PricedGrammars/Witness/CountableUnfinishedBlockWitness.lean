/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoStaysWitness

/-!
# The charge of the blocks through a production needs the row mass one

On the two stays at the uniform law the stay with the reference to the loop has no finished block:
the loop outside the component never ends. The blocks through it carry the charge zero, while its
row entry times its charge is positive.

## Main results

* `CountableSkeleton.TwoStaysWitness.blocks_ne_pricedIn_of_rowMass_zero` — the two sides, zero and
  not zero.

## Modeling decisions

* The skeleton and the law are those of `PricedGrammars.Witness.CountableTwoStaysWitness`, at the
  unit charge.

## Scope

* One law, at one production.

## Tags

witness, component, block law, row mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoStaysWitness

open Classical in
/-- **Without the row mass one the charge of the blocks can fall short**: at the stay that
references the loop, the blocks carry the charge zero, and the row entry times the charge of the
production with the expected charge outside is not zero. Here the grammar is the two stays, the law
is the uniform law and the charge is the unit charge. -/
theorem blocks_ne_pricedIn_of_rowMass_zero :
    (0 : Fin 3) ∈ twoStays.component 0 ∧
      ∑' ch : (∀ S, Fin ((twoStays.killedRegion (twoStays.component 0)).mult 0 1 S) →
          twoStays.Block (twoStays.component 0) S),
          twoStays.blockLaw thirdLaw.rows (twoStays.component 0) 0 (.node 1 ch) *
            Derivation.accumulatedCharge (G := twoStays.killedRegion (twoStays.component 0))
              twoStays.unitCharge (.node 1 ch) = 0 ∧
      thirdLaw.rows 0 1 * (twoStays.unitCharge 0 1 +
        ∑ S ∈ ((twoStays.killedRegion (twoStays.component 0)).mult 0 1).support,
          ((twoStays.killedRegion (twoStays.component 0)).mult 0 1 S : ℝ≥0∞) *
            twoStays.expectedCharge twoStays.unitCharge thirdLaw.rows S) ≠ 0 := by
  have h1 : (1 : Fin 3) ∉ twoStays.component 0 := fun h =>
    absurd (mem_component_iff.mp h) (by decide)
  have hb : (twoStays.killedRegion (twoStays.component 0)).mult 0 1 1 = 1 := by
    rw [killedRegion_mult_apply, if_neg h1]
    simp
  have hE : IsEmpty (∀ S, Fin ((twoStays.killedRegion (twoStays.component 0)).mult 0 1 S) →
      twoStays.Block (twoStays.component 0) S) :=
    ⟨fun ch => (isEmpty_block_one h1).false (ch 1 ⟨0, by rw [hb]; exact one_pos⟩)⟩
  refine ⟨mem_component_iff.mpr rfl, tsum_empty, mul_ne_zero ?_ fun h => ?_⟩
  · rw [thirdLaw_rows]; simp
  · refine absurd (add_eq_zero.1 h).1 ?_
    change ((1 : ℝ≥0) : ℝ≥0∞) ≠ 0
    simp

end TwoStaysWitness

end CountableSkeleton

end PricedGrammars
