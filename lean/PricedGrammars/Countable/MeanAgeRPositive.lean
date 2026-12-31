/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BlockChargeSeries
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.RPositivity

/-!
# The mean age at the local rate is finite exactly at an R-positive rule

At a rule `o` where the mean matrix `M_Q` is R-recurrent, the local rate `ρ = ρ_loc(o)` is finite
and nonzero, and the mean return time is `ρ⁻¹` times the mean age `frm_o′(1/ρ)`
(`CountableSkeleton.meanReturnTime_eq_inv_mul_meanAge`). Hence the mean age at the local rate is
finite iff the mean return time is, that is iff `M_Q` is R-positive at `o`.

## Main results

* `CountableSkeleton.meanAge_ne_top_iff_isRPositive` — at an R-recurrent rule, the mean age at the
  local rate is finite iff the rule is R-positive.
* `CountableSkeleton.meanAge_eq_mul_meanReturnTime_and_isRPositive` — at every rule with
  `0 < ρ_loc < ∞` the mean age at `ρ_loc` is `ρ_loc` times the mean return time; at an R-recurrent
  rule `0 < ρ_loc < ∞` and the mean age is finite iff the rule is R-positive.

## Modeling decisions

* R-recurrence and R-positivity are those of the mean matrix (`NonnegKernel.IsRRecurrent`,
  `NonnegKernel.IsRPositive`); the mean age is `CountableSkeleton.meanAge` at the local rate.

## Scope

* At an R-transient rule only the identity between the mean age and the mean return time is
  stated.

## Tags

countable skeleton, mean age, R-positive, R-recurrent, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finite mean age at the local rate is R-positivity.** At a rule where the mean matrix is
R-recurrent, the mean age at the local rate is finite iff the mean matrix is R-positive there. -/
theorem meanAge_ne_top_iff_isRPositive (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    (h : (G.meanMatrix Q).IsRRecurrent o) :
    G.meanAge Q o (G.localRate Q o) ≠ ⊤ ↔ (G.meanMatrix Q).IsRPositive o := by
  have hρ0 : (G.localRate Q o)⁻¹ ≠ ⊤ := NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one
    ((NonnegKernel.isRRecurrent_iff _ _).1 h)
  have hρt : (G.localRate Q o)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent h)
  rw [NonnegKernel.IsRPositive, meanReturnTime_eq_inv_mul_meanAge, and_iff_right h]
  refine ⟨fun ha => ENNReal.mul_ne_top hρ0 ha, fun hm ha => hm ?_⟩
  rw [ha, ENNReal.mul_top hρt]

/-- **The mean age and the mean return time.** At a rule `o` with `0 < ρ_loc(o) < ∞` the mean age
at the local rate is `ρ_loc(o)` times the mean return time; at an R-recurrent `o`,
`0 < ρ_loc(o) < ∞`, and the mean age at the local rate is finite iff `o` is R-positive. -/
theorem meanAge_eq_mul_meanReturnTime_and_isRPositive (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    (G.localRate Q o ≠ 0 → G.localRate Q o ≠ ⊤ →
      G.meanAge Q o (G.localRate Q o) = G.localRate Q o * (G.meanMatrix Q).meanReturnTime o) ∧
      ((G.meanMatrix Q).IsRRecurrent o → G.localRate Q o ≠ 0 ∧ G.localRate Q o ≠ ⊤ ∧
        (G.meanAge Q o (G.localRate Q o) ≠ ⊤ ↔ (G.meanMatrix Q).IsRPositive o)) := by
  refine ⟨fun h0 ht => ?_, fun h => ⟨?_, NonnegKernel.convergenceNorm_ne_top_of_isRRecurrent h,
    meanAge_ne_top_iff_isRPositive Q h⟩⟩
  · rw [meanReturnTime_eq_inv_mul_meanAge, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
  · exact ENNReal.inv_ne_top.1 (NonnegKernel.ne_top_of_evalENNReal_firstReturnSeries_eq_one
      ((NonnegKernel.isRRecurrent_iff _ _).1 h))

end CountableSkeleton

end PricedGrammars
