/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern
import PricedGrammars.Countable.OneCounterPricing

/-!
# One-counter patterns: the largest downward shift, and a descending production with a root

Two facts on a one-counter pattern (`OneCounterPattern`, read as the countable skeleton
`CountableSkeleton.oneCounter`). The largest downward shift `j_dn` of the interior references is at
most the boundary `n_∂`. On a productive pattern with no interior terminal production, at a share
profile, some index carries an interior production with a reference and all its shifts negative,
and the share series `shr` of that index has a root in `[1, ∞)`.

## Main results

* `OneCounterPattern.downShift_le_nBd` — `j_dn ≤ n_∂`, finitely many rules per level.
* `OneCounterPattern.exists_interiorMult_shift_neg_and_shareHarmonic` — on a productive pattern
  with at least one rule per level and no interior terminal production, at a share profile: one
  index with a descending interior production and a root of `shr` in `[1, ∞)`.

## Modeling decisions

* `j_dn` is `OneCounterPattern.downShift` (`0` when no reference goes down); `shr` is
  `OneCounterPattern.shareHarmonic`. A root in `[1, ∞)` is a real `𝔷 ≥ 1` with `shr(𝔷) = 1`.

## Scope

* The root statement needs no charge: it is the charge-free part of
  `OneCounterPattern.oneCounter_pricing_of_no_interior_terminal`. The productive pattern cannot
  be dropped: `OneCounterPattern.OneCounterWitness.climb_witness` (the doubling climb).

## Tags

one-counter pattern, downward shift, share series, productive
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type*} (O : OneCounterPattern Φ)

/-- **The largest downward shift is at most the boundary**: `j_dn ≤ n_∂`, since no interior
reference falls below level `0`. -/
theorem downShift_le_nBd [Fintype Φ] : O.downShift ≤ O.nBd := by
  refine Finset.sup_le fun φ _ => Finset.sup_le fun p _ => Finset.sup_le fun y hy => ?_
  have := O.neg_nBd_le_shift φ p y (Finsupp.mem_support_iff.mp hy)
  omega

variable {O}

/-- **A descending production and a root of the share series**: on a productive pattern with no
interior terminal production, at a share profile, some index `φ` has an interior production with
a reference and all its shifts negative, and `shr` at `φ` has a root in `[1, ∞)`. -/
theorem exists_interiorMult_shift_neg_and_shareHarmonic [Nonempty Φ]
    (hG : (oneCounter O).Productive) {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hsp : (oneCounter O).IsShareProfile sp)
    (hnt : ∀ φ (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0) :
    ∃ (φ : Φ) (p : O.InteriorProduction φ), O.interiorMult φ p ≠ 0 ∧
      (∀ y, O.interiorMult φ p y ≠ 0 → y.1 < 0) ∧ ∃ z, 1 ≤ z ∧ O.shareHarmonic sp φ z = 1 := by
  obtain ⟨φ, p, hp, hneg⟩ := exists_interiorMult_shift_neg hnt
    ⟨O.nBd, Classical.arbitrary Φ, le_rfl, hG _⟩
  exact ⟨φ, p, hp, hneg, exists_shareHarmonic_eq_one hsp (hnt φ) hneg⟩

end OneCounterPattern

end PricedGrammars
