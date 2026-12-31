/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
public import PricedGrammars.Classical.PolynomialSystem.Basic
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival

/-!
# The second-order defect of the complement map in the entries a row reads

For a probabilistic system with mean matrix `M`, the defect `(M y)_R - (1 - 𝔉(𝟙 - y)_R)` of the
complement map at `y ∈ [0, 1]^V` is bounded by a constant times the square of the sum of the
entries of `y` at the indices where the row `R` of `M` is nonzero.

## Main results

* `MonotonePolySystem.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum` — the defect
  `(M y)_R - (1 - 𝔉(𝟙 - y)_R)` is quadratic in the entries of `y` that the row `R` reads.

## Modeling decisions

* The entries a row reads are collected by `Matrix.rowSupportSum`.
* The constant `K` is one for all `y` and all `R`.

## Scope

* Finite probabilistic systems.
* An upper bound only; no lower bound on the defect is stated here.

## Tags

polynomial system, mean matrix, second-order remainder
-/

@[expose] public section

open MonotonePolySystem
open scoped Matrix

/-- **The defect is quadratic in the entries a row reads.** For a probabilistic system there is
`K ≥ 0` with `(M y)_R - (1 - 𝔉(𝟙 - y)_R) ≤ K (rowSupportSum M y R) ^ 2` for every
`y ∈ [0, 1]^V` and every `R`, where `M` is the mean matrix. -/
theorem MonotonePolySystem.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum {V : Type*}
    [Fintype V] (F : MonotonePolySystem V) (hF : F.IsProbabilistic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → (∀ S, y S ≤ 1) → ∀ R,
      (F.meanMatrix *ᵥ y) R - (1 - F.evalReal (1 - y) R) ≤
        K * Matrix.rowSupportSum F.meanMatrix y R ^ 2 := by
  classical
  obtain ⟨K, hK0, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_one_sub_le hF
  refine ⟨K, hK0, fun y hy0 hy1 R => ?_⟩
  obtain ⟨yt, hyt⟩ : ∃ yt : V → ℝ, ∀ S, yt S = if F.meanMatrix R S = 0 then 0 else y S :=
    ⟨_, fun _ => rfl⟩
  have hyt0 : ∀ S, 0 ≤ yt S := fun S => by
    rw [hyt]; split_ifs; exacts [le_rfl, hy0 S]
  have hyt1 : ∀ S, yt S ≤ 1 := fun S => by
    rw [hyt]; split_ifs; exacts [zero_le_one, hy1 S]
  have h1 := hK yt hyt0 hyt1 R
  have h2 : (F.meanMatrix *ᵥ yt) R = (F.meanMatrix *ᵥ y) R := by
    refine Finset.sum_congr rfl fun S _ => ?_
    change F.meanMatrix R S * yt S = F.meanMatrix R S * y S
    by_cases hM0 : F.meanMatrix R S = 0
    · rw [hM0, zero_mul, zero_mul]
    · rw [hyt, if_neg hM0]
  have h3 : F.evalReal (1 - y) R ≤ F.evalReal (1 - yt) R :=
    evalReal_le_of_le_of_meanMatrix_ne_zero (fun S => sub_nonneg.2 (hy1 S)) fun S hM0 => by
      rw [Pi.sub_apply, Pi.sub_apply, hyt, if_neg hM0]
  have h4 : ∑ S, yt S = Matrix.rowSupportSum F.meanMatrix y R :=
    Finset.sum_congr rfl fun S _ => hyt S
  rw [h2, h4] at h1
  linarith
