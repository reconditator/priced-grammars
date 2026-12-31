/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GeometricMixture
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness

/-!
# Two heavy laws on a terminal rule: powered sums above one and beyond the segment

On the rule whose productions are all terminal, the second law of `HeavyTerminalProductionsWitness`
is proportional to the square of the first. Its powered sum at the exponent `1/2` is finite and
above one: a law can have a finite powered sum above one. The two-law powered sum
`Σ_τ P(τ)^α Q(τ)^{1−α}` of the first law `P` and the second `Q` is infinite at every `α > 1`,
although it is at most one on the segment `0 ≤ α ≤ 1` (`CountableSkeleton.twoLawPoweredSum_le_one`).

## Main results

* `CountableSkeleton.HeavyTerminalProductionsWitness.one_lt_poweredSum_lawB_half` — a finite powered
  sum above one.
* `CountableSkeleton.HeavyTerminalProductionsWitness.twoLawPoweredSum_lawA_lawB_eq_top` — the
  two-law sum beyond the segment.

## Modeling decisions

* The laws are `lawA` and `lawB` of
  `PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness`: their row entries are
  proportional to `1/((k+1) ln²(k+1))` at `a_k` and to its square.

## Scope

* One rule and two laws.

## Tags

witness, powered sum, two-law powered sum, heavy tail
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-- **A finite powered sum above one**: at the exponent `1/2` the powered sum of the second law lies
strictly between one and `∞`. -/
theorem one_lt_poweredSum_lawB_half :
    1 < terminalSkeleton.poweredSum lawB.rows (1 / 2) () ∧
      terminalSkeleton.poweredSum lawB.rows (1 / 2) () ≠ ⊤ := by
  refine ⟨?_, poweredSum_lawB_ne_top_iff.2 le_rfl⟩
  rw [poweredSum_of_isTerminal (fun _ => rfl), ← lawB.tsum_rows ()]
  have hle : ∀ p, lawB.rows () p ≤ 1 := fun p =>
    (ENNReal.le_tsum p).trans_eq (lawB.tsum_rows ())
  have hpos : ∀ p : ℕ, 0 < lawB.rows () p := fun p => by
    rw [lawB, bertrandLaw_rows]
    exact ENNReal.ofReal_pos.2 (div_pos (bertrandWeight_pos _ _ _)
      (tsum_bertrandWeight_pos (Or.inl (by norm_num))))
  have hlt : lawB.rows () (0 : ℕ) < 1 := by
    refine lt_of_lt_of_le ?_ ((ENNReal.sum_le_tsum ({0, 1} : Finset ℕ)).trans_eq
      (lawB.tsum_rows ()))
    rw [Finset.sum_pair zero_ne_one]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (hle _)) (hpos 1).ne'
  refine ENNReal.tsum_lt_tsum (i := (0 : ℕ)) ?_ (fun p => ?_) ?_
  · rw [lawB.tsum_rows]; exact ENNReal.one_ne_top
  · conv_lhs => rw [← ENNReal.rpow_one (lawB.rows () p)]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (hle p) (by norm_num)
  · conv_lhs => rw [← ENNReal.rpow_one (lawB.rows () (0 : ℕ))]
    exact ENNReal.rpow_lt_rpow_of_exponent_gt (hpos 0) hlt (by norm_num)

/-- **Beyond the segment the two-law powered sum is infinite**: `Σ_τ P(τ)^α Q(τ)^{1−α} = ∞` at every
`α > 1`, for the first law `P` and the second law `Q`. -/
theorem twoLawPoweredSum_lawA_lawB_eq_top {α : ℝ} (hα : 1 < α) :
    terminalSkeleton.twoLawPoweredSum lawA.rows lawB.rows α () = ⊤ := by
  set ZA := ∑' i, bertrandWeight 1 2 i
  set ZB := ∑' i, bertrandWeight 2 4 i
  have hZA : 0 < ZA := tsum_bertrandWeight_pos (Or.inr ⟨rfl, by norm_num⟩)
  have hZB : 0 < ZB := tsum_bertrandWeight_pos (Or.inl (by norm_num))
  have hκ : 0 < ZA ^ 2 / ZB := by positivity
  set κ : ℝ≥0∞ := ENNReal.ofReal (ZA ^ 2 / ZB) with hκdef
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  have hB : ∀ j : ℕ, lawB.rows () j = κ * lawA.rows () j ^ (2 : ℝ) := fun j => by
    rw [lawB, lawA, bertrandLaw_rows, bertrandLaw_rows, bertrandMass, bertrandMass,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (bertrandWeight_pos _ _ _).le hZA.le) (by norm_num),
      hκdef, ← ENNReal.ofReal_mul hκ.le, Real.div_rpow (bertrandWeight_pos _ _ _).le hZA.le,
      bertrandWeight_rpow]
    congr 1
    change bertrandWeight 2 4 j / ZB = _ * (bertrandWeight _ _ j / _)
    norm_num
    field_simp
  have hA0 : ∀ j : ℕ, lawA.rows () j ≠ 0 := fun j => by
    rw [lawA, bertrandLaw_rows]
    exact (ENNReal.ofReal_pos.2 (div_pos (bertrandWeight_pos _ _ _) hZA)).ne'
  have hAt : ∀ j : ℕ, lawA.rows () j ≠ ⊤ := fun j => by
    rw [lawA, bertrandLaw_rows]; exact ENNReal.ofReal_ne_top
  have hterm : ∀ j : ℕ, lawA.rows () j ^ α * lawB.rows () j ^ (1 - α) =
      κ ^ (1 - α) * lawA.rows () j ^ (2 - α) := fun j => by
    rw [hB, ENNReal.mul_rpow_of_ne_zero hκ0
      (fun h => hA0 j ((ENNReal.rpow_eq_zero_iff_of_pos two_pos).1 h)), ← ENNReal.rpow_mul,
      mul_left_comm, ← ENNReal.rpow_add _ _ (hA0 j) (hAt j)]
    congr 2; ring
  rw [twoLawPoweredSum, tsum_derivation_of_isTerminal (fun _ => rfl)]
  simp_rw [derivMass_leaf]
  change ∑' j : ℕ, lawA.rows () j ^ α * lawB.rows () j ^ (1 - α) = ⊤
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  have h := poweredSum_lawA_eq_top (β := 2 - α) (by linarith)
  rw [poweredSum_of_isTerminal (fun _ => rfl)] at h
  change ∑' j : ℕ, _ = ⊤ at h
  rw [h]
  exact ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hκ0) ENNReal.ofReal_ne_top).ne'

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars
