/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBranchingWalkWallWitness
import PricedGrammars.Countable.SafeLawApproximation

/-!
# The branching walk: the read-off rows near the global rate, and safe laws approaching the law

On the branching walk of `PricedGrammars.CountableSkeleton.BranchingWalkWallWitness` (global rate
`5/4`, not attained), the read-off at share scale `𝔰` and a constant charge is `Q(p)·(𝔰 − 5/4 +
|p|)/𝔰` (`CountableSkeleton.BranchingWalkWallWitness.shareScaleReadOff_law`). Here it is evaluated
exactly at the two share scales `𝔰 = (5/4)(1 + 10^{−2}) = 101/80` and `𝔰 = (5/4)(1 + 10^{−4}) =
10001/8000`, and each value is bracketed against its five-place decimal. In the production order
`ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n−1}⟩`, `⟨R_{n−1}⟩⟨R_{n−1}⟩`:
* at `101/80` the row is `(3/808, 322/505, 161/505, 161/4040)`, within `5·10^{−6}` of
  `(0.00371, 0.63762, 0.31881, 0.03985)`;
* at `10001/8000` the row is `(3/80008, 32002/50005, 16001/50005, 16001/400040)`, within
  `5·10^{−6}` of `(0.00004, 0.63998, 0.31999, 0.04)`.
Both rows approach the dial limit `(0, 16/25, 8/25, 1/25)` of
`CountableSkeleton.BranchingWalkWallWitness.tendsto_shareScaleReadOff_law`.

Every rule of the walk has the terminal production `ε` and the local rate is one, so the law,
weakly surviving at global rate `5/4`, is a row-by-row limit of safe laws
(`CountableSkeleton.exists_tendsto_rows_isSafeLaw`).

## Main results

* `CountableSkeleton.BranchingWalkWallWitness.shareScaleReadOff_law_hundredth` — the read-off at
  `𝔰 = 101/80`, at every constant positive charge and every level, is
  `(3/808, 322/505, 161/505, 161/4040)`.
* `CountableSkeleton.BranchingWalkWallWitness.shareScaleReadOff_law_tenThousandth` — the read-off
  at `𝔰 = 10001/8000` is `(3/80008, 32002/50005, 16001/50005, 16001/400040)`.
* `CountableSkeleton.BranchingWalkWallWitness.abs_rowHundredth_sub_lt`,
  `CountableSkeleton.BranchingWalkWallWitness.abs_rowTenThousandth_sub_lt` — each entry lies
  within `5·10^{−6}` of its five-place decimal.
* `CountableSkeleton.BranchingWalkWallWitness.exists_tendsto_rows_isSafeLaw_law` — there exist
  safe laws converging to the law row by row.

## Modeling decisions

* The rows are stated as the exact rationals; the decimals enter only through the brackets, in
  `ℝ`.
* The charge is any constant positive charge, as in
  `CountableSkeleton.BranchingWalkWallWitness.shareScaleReadOff_law`; at a charge that is not
  constant the read-off at these share scales is not computed here.

## Scope

* A witness: one law on one skeleton; the rows at two share scales, at constant charges only.

## Tags

witness, countable skeleton, branching random walk, read-off, share scale, dial limit, safe law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchingWalkWallWitness

open SurvivingOutputWitness

/-- **The read-off row at `𝔰 = (5/4)(1 + 10^{−2})`** in the order `ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`,
`⟨R_{n+1}⟩⟨R_{n−1}⟩`, `⟨R_{n−1}⟩⟨R_{n−1}⟩`. -/
def rowHundredth : Fin 4 → ℚ := ![3 / 808, 322 / 505, 161 / 505, 161 / 4040]

/-- **The read-off row at `𝔰 = (5/4)(1 + 10^{−4})`**, in the same order. -/
def rowTenThousandth : Fin 4 → ℚ :=
  ![3 / 80008, 32002 / 50005, 16001 / 50005, 16001 / 400040]

/-- The read-off at share scale `s`, a constant charge, computed in `ℝ` from the closed form. Here
`s` is a rational above `5/4` and the constant charge is positive. -/
theorem shareScaleReadOff_law_eq_ofReal {c : ℝ≥0} (hc : c ≠ 0) {s : ℚ} (hs : 5 / 4 < s)
    (n : ℤ) (p : Fin 4) :
    binaryWalk.shareScaleReadOff (fun _ _ => c) (ENNReal.ofReal s) law n p =
      ENNReal.ofReal ((((![3 / 8, 2 / 5, 1 / 5, 1 / 40] : Fin 4 → ℝ≥0) p : ℝ≥0) : ℝ) *
        ((s : ℝ) - 5 / 4 + ((if p = 0 then 0 else 2 : ℕ) : ℝ)) / s) := by
  have hs' : (5 / 4 : ℝ) < s := by
    have h := (Rat.cast_lt (K := ℝ)).2 hs
    push_cast at h
    exact h
  have hs0 : (0 : ℝ) < s := by linarith
  have h54 : (5 / 4 : ℝ≥0∞) = ENNReal.ofReal (5 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [shareScaleReadOff_law hc (by rw [h54]; exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 hs')
    ENNReal.ofReal_ne_top n p, law_rows, refCount_shift]
  have hsub : ENNReal.ofReal s - 5 / 4 = ENNReal.ofReal ((s : ℝ) - 5 / 4) := by
    rw [h54, ENNReal.ofReal_sub _ (by norm_num)]
  rw [hsub, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hs0]

/-- **The read-off at `𝔰 = (5/4)(1 + 10^{−2}) = 101/80`**: at every constant positive charge and
every level it is `(3/808, 322/505, 161/505, 161/4040)`. -/
theorem shareScaleReadOff_law_hundredth {c : ℝ≥0} (hc : c ≠ 0) (n : ℤ) (p : Fin 4) :
    binaryWalk.shareScaleReadOff (fun _ _ => c) (ENNReal.ofReal ((101 / 80 : ℚ) : ℝ)) law n p =
      ENNReal.ofReal (rowHundredth p : ℝ) := by
  rw [shareScaleReadOff_law_eq_ofReal hc (by norm_num) n p]
  congr 1
  fin_cases p <;> simp [rowHundredth] <;> norm_num

/-- **The read-off at `𝔰 = (5/4)(1 + 10^{−4}) = 10001/8000`**: at every constant positive charge
and every level it is `(3/80008, 32002/50005, 16001/50005, 16001/400040)`. -/
theorem shareScaleReadOff_law_tenThousandth {c : ℝ≥0} (hc : c ≠ 0) (n : ℤ) (p : Fin 4) :
    binaryWalk.shareScaleReadOff (fun _ _ => c) (ENNReal.ofReal ((10001 / 8000 : ℚ) : ℝ)) law n
      p = ENNReal.ofReal (rowTenThousandth p : ℝ) := by
  rw [shareScaleReadOff_law_eq_ofReal hc (by norm_num) n p]
  congr 1
  fin_cases p <;> simp [rowTenThousandth] <;> norm_num

/-- **Five places at `101/80`**: each entry of the read-off row lies within `5·10^{−6}` of
`(0.00371, 0.63762, 0.31881, 0.03985)`. -/
theorem abs_rowHundredth_sub_lt (p : Fin 4) :
    |rowHundredth p - ![0.00371, 0.63762, 0.31881, 0.03985] p| < 5 / 10 ^ 6 := by
  fin_cases p <;> simp [rowHundredth] <;> norm_num [abs_lt]

/-- **Five places at `10001/8000`**: each entry of the read-off row lies within `5·10^{−6}` of
`(0.00004, 0.63998, 0.31999, 0.04)`. -/
theorem abs_rowTenThousandth_sub_lt (p : Fin 4) :
    |rowTenThousandth p - ![0.00004, 0.63998, 0.31999, 0.04] p| < 5 / 10 ^ 6 := by
  fin_cases p <;> simp [rowTenThousandth] <;> norm_num [abs_lt]

/-- **The branching walk law is a row-by-row limit of safe laws**: every rule has the terminal
production `ε` and the local rate is one at every rule. -/
theorem exists_tendsto_rows_isSafeLaw_law :
    ∃ Qn : ℕ → binaryWalk.ProperLaw, (∀ n, binaryWalk.IsSafeLaw (Qn n)) ∧
      ∀ R p, Filter.Tendsto (fun n => (Qn n).rows R p) Filter.atTop (nhds (law.rows R p)) :=
  exists_tendsto_rows_isSafeLaw
    (fun n => ⟨(0 : Fin 4), (Finsupp.degree_eq_zero_iff _).1 (by
      change binaryWalk.refCount (R := n) 0 = 0
      rw [refCount_shift, if_pos rfl])⟩)
    law fun R => (localRate_law R).le

end BranchingWalkWallWitness

end CountableSkeleton

end PricedGrammars

end
