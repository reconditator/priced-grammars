/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableThirdFixedPointFibreWitness

/-!
# The third fixed point's conditioned walk: its harmonic vectors in one statement

At the witness law `CountableSkeleton.ThirdFixedPointWitness.law` on the binary walk, the mean
matrix of the law conditioned on finishing has two positive harmonic vectors, the rising one
`risingHarmonicR` (equal to `((10 − √91)/9)^k` at `−k` and at least `2^k` at `k`) and its mirror
`fallingHarmonicR`; and a finite vector is harmonic iff it is a nonnegative combination of the two.

## Main results

* `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_iff_combination_rising_falling` — the two
  harmonic vectors, their values, and the description of all finite harmonic vectors.

## Modeling decisions

* The harmonic vectors are real sequences on `ℤ` read in `[0, ∞]` through `ENNReal.ofReal`.

## Scope

* A witness: one law on one skeleton.

## Tags

witness, countable skeleton, conditioned law, harmonic vector, binary walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ThirdFixedPointWitness

open SurvivingOutputWitness

/-- **The harmonic vectors of the conditioned walk.** The conditioned mean matrix has the positive
harmonic vectors `risingHarmonicR` and `fallingHarmonicR` (the mirror), with
`risingHarmonicR(−k) = ((10 − √91)/9)^k` and `risingHarmonicR(k) ≥ 2^k`; a finite vector is
harmonic iff it is `α·rising + β·falling` with `α, β ≥ 0`. -/
theorem isHarmonic_iff_combination_rising_falling :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
        (fun n => ENNReal.ofReal (risingHarmonicR n)) ∧
      (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
        (fun n => ENNReal.ofReal (fallingHarmonicR n)) ∧
      (∀ n, 0 < risingHarmonicR n) ∧
      (∀ k : ℕ, risingHarmonicR (-(k : ℤ)) = ((10 - √91) / 9) ^ k) ∧
      (∀ k : ℕ, (2 : ℝ) ^ k ≤ risingHarmonicR k) ∧
      (∀ n, fallingHarmonicR n = risingHarmonicR (-n)) ∧
      ∀ h : ℤ → ℝ≥0∞, (∀ n, h n ≠ ⊤) →
        ((binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic h ↔
          ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
            h = fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n)) :=
  ⟨isHarmonic_risingHarmonicR, isHarmonic_fallingHarmonicR, risingHarmonicR_pos,
    risingHarmonicR_neg_natCast,
    fun k => (two_pow_le_harmonicSeq two_le_four_sub_decayRatio k).trans_eq
      (risingHarmonicR_natCast k).symm,
    fallingHarmonicR_eq_neg, isHarmonic_iff_exists_eq_combination⟩

end ThirdFixedPointWitness

end CountableSkeleton

end PricedGrammars
