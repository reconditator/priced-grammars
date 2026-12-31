/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ExcessiveWitness
public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible

/-!
# Witness: the bounded Collatz–Wielandt number is not attained without irreducibility

The kernel of the Jordan block `[[1, 1], [0, 1]]` on two indices (`NonnegKernel.jordanBlockTwo`)
has finite entries and is not irreducible (index `1` does not reach index `0`). Its bounded
Collatz–Wielandt number is `1` at both indices, and no vector finite and positive at both indices
has `(K y)(j) / y(j)` equal to it at both indices, since `(K y)(0) = y(0) + y(1)`. So the
attainment of `NonnegKernel.IsIrreducible.exists_smul_div_eq_boundedCollatzWielandt` fails once
irreducibility is dropped, every other hypothesis kept.

## Main results

* `NonnegKernel.not_isIrreducible_jordanBlockTwo` — the kernel is not irreducible.
* `NonnegKernel.boundedCollatzWielandt_jordanBlockTwo` — its bounded Collatz–Wielandt number is
  `1` at each index.
* `NonnegKernel.not_exists_smul_div_eq_boundedCollatzWielandt_jordanBlockTwo` — no vector finite
  and positive at both indices has every ratio `(K • y) j / y j` equal to that number.
* `NonnegKernel.jordanBlockTwo_bracket_witness` — finite entries, these three facts together.

## Modeling decisions

* The kernel is the one of `PricedGrammars.Classical.NonnegKernel.ExcessiveWitness`; its action is
  read off as `(K • y)(0) = y(0) + y(1)` and `(K • y)(1) = y(1)`.

## Scope

A witness only: one kernel on two indices; nothing general is claimed.

## Tags

witness, nonnegative kernel, Collatz–Wielandt, Perron vector, irreducibility, Jordan block
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

theorem jordanBlockTwo_apply (i j : Fin 2) :
    jordanBlockTwo i j = ENNReal.ofReal ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) := rfl

theorem jordanBlockTwo_smul_apply_zero (y : Fin 2 → ℝ≥0∞) :
    (jordanBlockTwo • y) 0 = y 0 + y 1 := by
  rw [smul_apply, tsum_fintype, Fin.sum_univ_two]
  simp [jordanBlockTwo_apply]

theorem jordanBlockTwo_smul_apply_one (y : Fin 2 → ℝ≥0∞) : (jordanBlockTwo • y) 1 = y 1 := by
  rw [smul_apply, tsum_fintype, Fin.sum_univ_two]
  simp [jordanBlockTwo_apply]

/-- The Jordan block kernel is **not irreducible**: index `1` does not reach index `0`. -/
theorem not_isIrreducible_jordanBlockTwo : ¬ jordanBlockTwo.IsIrreducible := by
  intro h
  have key : ∀ b, Relation.TransGen (fun a b => jordanBlockTwo a b ≠ 0) 1 b → b = 1 := by
    have step : ∀ c : Fin 2, jordanBlockTwo 1 c ≠ 0 → c = 1 := by
      intro c hc
      fin_cases c
      · simp [jordanBlockTwo_apply] at hc
      · rfl
    intro b hb
    induction hb with
    | single hab => exact step _ hab
    | tail _ hbc ih => exact step _ (ih ▸ hbc)
  exact absurd (key 0 (h 1 0)) (by decide)

/-- The **bounded Collatz–Wielandt number** of the Jordan block kernel is `1` at each index. -/
theorem boundedCollatzWielandt_jordanBlockTwo (i : Fin 2) :
    boundedCollatzWielandt jordanBlockTwo i = 1 := by
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hui h => ?_) ?_
  · have hfin : ∀ j, u j ≠ ⊤ := fun j => ne_top_of_le_ne_top hu (le_iSup u j)
    obtain ⟨j, hj0, hj⟩ : ∃ j, u j ≠ 0 ∧ (jordanBlockTwo • u) j = u j := by
      by_cases h1 : u 1 = 0
      · refine ⟨0, ?_, by rw [jordanBlockTwo_smul_apply_zero, h1, add_zero]⟩
        fin_cases i
        · exact hui
        · exact absurd h1 hui
      · exact ⟨1, h1, jordanBlockTwo_smul_apply_one u⟩
    have hρ := h j
    rw [Pi.smul_apply, smul_eq_mul, hj] at hρ
    exact (ENNReal.mul_le_mul_iff_left hj0 (hfin j)).1 (hρ.trans (one_mul (u j)).ge)
  · refine le_boundedCollatzWielandt (u := fun _ => 1) (by simp) one_ne_zero fun j => ?_
    fin_cases j
    · simp [jordanBlockTwo_smul_apply_zero]
    · simp [jordanBlockTwo_smul_apply_one]

/-- **The bracket is not attained**: no vector finite and positive at both indices has every
ratio `(K • y) j / y j` equal to the bounded Collatz–Wielandt number of the Jordan block kernel. -/
theorem not_exists_smul_div_eq_boundedCollatzWielandt_jordanBlockTwo (i : Fin 2) :
    ¬ ∃ v : Fin 2 → ℝ≥0∞, (∀ j, 0 < v j) ∧ (∀ j, v j ≠ ⊤) ∧
      ∀ j, (jordanBlockTwo • v) j / v j = boundedCollatzWielandt jordanBlockTwo i := by
  rintro ⟨v, hv0, hvt, hv⟩
  have h0 := hv 0
  rw [boundedCollatzWielandt_jordanBlockTwo, jordanBlockTwo_smul_apply_zero,
    ENNReal.div_eq_one_iff (hv0 0).ne' (hvt 0)] at h0
  have h1 : v 0 + v 1 ≤ v 0 + 0 := by rw [add_zero, h0]
  exact (hv0 1).ne' ((ENNReal.add_le_add_iff_left (hvt 0)).mp h1 |>.antisymm zero_le)

/-- **The attained-bracket witness**: the Jordan block kernel has finite entries and is not
irreducible, its bounded Collatz–Wielandt number is `1` at each index, and at no index is it
attained by a vector finite and positive at both indices. -/
theorem jordanBlockTwo_bracket_witness :
    (∀ i j, jordanBlockTwo i j ≠ ⊤) ∧ ¬ jordanBlockTwo.IsIrreducible ∧
      (∀ i, boundedCollatzWielandt jordanBlockTwo i = 1) ∧
      ∀ i, ¬ ∃ v : Fin 2 → ℝ≥0∞, (∀ j, 0 < v j) ∧ (∀ j, v j ≠ ⊤) ∧
        ∀ j, (jordanBlockTwo • v) j / v j = boundedCollatzWielandt jordanBlockTwo i :=
  ⟨fun _ _ => ENNReal.ofReal_ne_top, not_isIrreducible_jordanBlockTwo,
    boundedCollatzWielandt_jordanBlockTwo,
    not_exists_smul_div_eq_boundedCollatzWielandt_jordanBlockTwo⟩

end NonnegKernel
