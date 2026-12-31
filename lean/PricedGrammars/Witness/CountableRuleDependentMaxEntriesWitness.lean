/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableRuleDependentMaxWitness
import PricedGrammars.Classical.NonnegKernel.PointMassAction

/-!
# The rule-dependent maximum witness: finite entries, one infinite row sum

On the witness
`PricedGrammars.CountableSkeleton.RuleDependentMaxWitness` (rules `o`, `a`, `s`, `d j`), every
entry of the mean matrix is finite (`1/3`, `1/2`, `1/2`, `2^{-(j+1)}` or `0`), while the row sum
at `s` is infinite: the mean matrix is an irreducible matrix of finite entries with one infinite
row.

## Main results

* `CountableSkeleton.RuleDependentMaxWitness.meanMatrix_ne_top` — every entry is finite.
* `CountableSkeleton.RuleDependentMaxWitness.meanMatrix_smul_one_s` — the row sum at `s` is `∞`.

## Modeling decisions

* The entries are read through `NonnegKernel.smul_ite_eq_apply` from the action of the mean
  matrix at each rule.

## Scope

* Only finiteness of the entries is proved; their values are not stated as theorems.

## Tags

witness, countable skeleton, mean matrix, finite entries, infinite row
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleDependentMaxWitness

open Rule

/-- **Every entry of the mean matrix is finite.** -/
theorem meanMatrix_ne_top :
    ∀ R S, skeleton.meanMatrix law.rows R S ≠ ⊤ := by
  intro R S
  rw [← NonnegKernel.smul_ite_eq_apply (skeleton.meanMatrix law.rows) R S]
  have hi : ∀ T : Rule, (if T = S then (1 : ℝ≥0∞) else 0) ≠ ⊤ := fun T => by
    split_ifs <;> simp
  cases R with
  | o =>
    rw [smul_apply_o]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hi a),
      ENNReal.mul_ne_top (by simp) (hi s)⟩
  | a =>
    rw [smul_apply_a]
    exact ENNReal.mul_ne_top (by simp) (hi o)
  | s =>
    rw [smul_apply_s]
    cases S with
    | d j =>
      rw [tsum_eq_single j fun k hk => by simp [hk]]
      simp
    | o => simp
    | a => simp
    | s => simp
  | d j =>
    rw [smul_apply_d]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)) (hi o)

/-- **The row sum of the mean matrix at `s` is infinite.** -/
theorem meanMatrix_smul_one_s :
    (skeleton.meanMatrix law.rows • fun _ => (1 : ℝ≥0∞)) s = ⊤ := by
  rw [smul_apply_s]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

end RuleDependentMaxWitness

end CountableSkeleton

end PricedGrammars
