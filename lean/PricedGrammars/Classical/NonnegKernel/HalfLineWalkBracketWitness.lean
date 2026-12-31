/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation

/-!
# Witness: on a countable index the lower bracket need not attain a finite Collatz–Wielandt number

The killed symmetric walk on `ℕ` (`K(n, n ± 1) = 1`, no step below `0`;
`NonnegKernel.halfLineWalk`) is irreducible with finite entries, and its bounded Collatz–Wielandt
number is `2` at every index. No vector positive and bounded has lower bracket
`inf_j (K y)(j)/y(j)` equal to `2`: `K y ≥ 2y` forces `y(n + 1) − y(n) ≥ y(0)`, so `y` grows at
least linearly. The vector `y(n) = n + 1` is positive and finite, with `(K y)(j)/y(j) = 2` at every
index, and is unbounded. So on a countable index the attainment of
`NonnegKernel.IsIrreducible.exists_smul_div_eq_boundedCollatzWielandt` fails for the bounded
vectors over which the number and its lower brackets are taken, while a constant-ratio vector
outside that class exists.

## Main definitions

* `NonnegKernel.halfLineWalk` — the kernel, `halfLineKernel` of the steps `+1` and `−1`.

## Main results

* `NonnegKernel.halfLineWalk_bracket_witness` — irreducible, finite entries, bounded
  Collatz–Wielandt number `2` at every index, no positive bounded vector with lower bracket `2`,
  and a positive finite unbounded vector with every ratio `2`.

## Modeling decisions

* The bounded Collatz–Wielandt number and the lower brackets are those of
  `PricedGrammars.Classical.NonnegKernel.GlobalRate` and
  `PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket` (bounded test vectors).

## Scope

A witness only: one kernel on `ℕ`; nothing general is claimed. Whether every irreducible kernel
with finite entries on a countable index has a positive finite vector with every ratio equal to
the bounded Collatz–Wielandt number is not settled here.

## Tags

witness, nonnegative kernel, Collatz–Wielandt, lower bracket, half-line walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

/-- **The killed symmetric walk on `ℕ`**: `K(n, n + 1) = K(n + 1, n) = 1`, every other entry `0`. -/
def halfLineWalk : NonnegKernel ℕ := halfLineKernel (Finsupp.single 1 1 + Finsupp.single (-1) 1)

theorem halfLineWalk_apply (m n : ℕ) :
    halfLineWalk m n = if (n : ℤ) = m + 1 ∨ (n : ℤ) = m - 1 then 1 else 0 := by
  simp only [halfLineWalk, halfLineKernel_apply, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply]
  split_ifs <;> first | omega | simp

theorem halfLineWalk_smul_zero (y : ℕ → ℝ≥0∞) : (halfLineWalk • y) 0 = y 1 := by
  rw [smul_apply, tsum_eq_single 1 fun m hm => by rw [halfLineWalk_apply, if_neg (by omega),
    zero_mul]]
  simp [halfLineWalk_apply]

theorem halfLineWalk_smul_succ (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (halfLineWalk • y) (n + 1) = y n + y (n + 2) := by
  rw [smul_apply, tsum_eq_sum (s := {n, n + 2}) fun m hm => ?_]
  · rw [Finset.sum_pair (by omega)]
    simp [halfLineWalk_apply, show ((n : ℤ) + 2 = n + 1 + 1) by ring]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [halfLineWalk_apply, if_neg (by omega), zero_mul]

theorem isIrreducible_halfLineWalk : halfLineWalk.IsIrreducible := by
  have up : ∀ n, halfLineWalk n (n + 1) ≠ 0 := fun n => by simp [halfLineWalk_apply]
  have down : ∀ n, halfLineWalk (n + 1) n ≠ 0 := fun n => by simp [halfLineWalk_apply]
  have reach : ∀ i k, Relation.TransGen (fun a b => halfLineWalk a b ≠ 0) i (i + k + 1) ∧
      Relation.TransGen (fun a b => halfLineWalk a b ≠ 0) (i + k + 1) i := by
    intro i k
    induction k with
    | zero => exact ⟨.single (up i), .single (down i)⟩
    | succ k ih => exact ⟨ih.1.tail (up _), .head (down _) ih.2⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact (reach i k).1
  · exact (reach i 0).1.trans (reach i 0).2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact (reach j k).2

theorem boundedCollatzWielandt_halfLineWalk (i : ℕ) :
    boundedCollatzWielandt halfLineWalk i = 2 := by
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hui h => ?_) ?_
  · set S := ⨆ j, u j
    have hS0 : S ≠ 0 := fun h0 => hui (le_antisymm ((le_iSup u i).trans h0.le) zero_le)
    have hK : ∀ n, (halfLineWalk • u) n ≤ 2 * S := fun n => by
      rw [two_mul]
      cases n with
      | zero => rw [halfLineWalk_smul_zero]; exact (le_iSup u 1).trans le_self_add
      | succ n => rw [halfLineWalk_smul_succ]; exact add_le_add (le_iSup u _) (le_iSup u _)
    have hρS : ρ * S ≤ 2 * S := by
      rw [ENNReal.mul_iSup]
      exact iSup_le fun n => (h n).trans (hK n)
    exact (ENNReal.mul_le_mul_iff_left hS0 hu).1 hρS
  · set a : ℤ →₀ NNReal := Finsupp.single 1 1 + Finsupp.single (-1) 1 with ha
    have a1 : a 1 ≠ 0 := by simp [ha]
    have a2 : a (-((1 : ℕ) : ℤ)) ≠ 0 := by simp [ha]
    have hdrift : stepDrift a 1 = 0 := by
      rw [stepDrift, ha,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
    have hgen : stepGenFun a 1 = 2 := by
      rw [stepGenFun, ha,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
    have h := le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero one_pos one_pos a1 a2
      one_pos hdrift i
    rw [hgen, ENNReal.ofReal_ofNat] at h
    exact h.trans (convergenceNorm_le_boundedCollatzWielandt _ i)

/-- **The lower bracket does not attain `2`**: no vector positive and bounded at every index has
`inf_j (K • y) j / y j = 2` for the killed symmetric walk. -/
theorem not_exists_iInf_smul_div_eq_two_halfLineWalk :
    ¬ ∃ y : ℕ → ℝ≥0∞, (∀ j, 0 < y j) ∧ (⨆ j, y j) ≠ ⊤ ∧
      ⨅ j, (halfLineWalk • y) j / y j = 2 := by
  rintro ⟨y, hy0, hyb, hinf⟩
  have hfin : ∀ j, y j ≠ ⊤ := fun j => ne_top_of_le_ne_top hyb (le_iSup y j)
  have hge : ∀ j, 2 * y j ≤ (halfLineWalk • y) j := fun j => by
    have := hinf ▸ iInf_le (fun j => (halfLineWalk • y) j / y j) j
    exact (ENNReal.le_div_iff_mul_le (Or.inl (hy0 j).ne') (Or.inl (hfin j))).1 this
  have hstep : ∀ n, y n + y 0 ≤ y (n + 1) := fun n => by
    induction n with
    | zero => simpa [two_mul, halfLineWalk_smul_zero] using hge 0
    | succ n ih =>
      have h := hge (n + 1)
      rw [halfLineWalk_smul_succ, two_mul] at h
      have h' : y n + (y (n + 1) + y 0) ≤ y n + y (n + 2) :=
        calc y n + (y (n + 1) + y 0) = (y n + y 0) + y (n + 1) := by ring
          _ ≤ y (n + 1) + y (n + 1) := add_le_add ih le_rfl
          _ ≤ _ := h
      exact (ENNReal.add_le_add_iff_left (hfin n)).1 h'
  have hlin : ∀ n : ℕ, (n : ℝ≥0∞) * y 0 ≤ y n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ((n + 1 : ℕ) : ℝ≥0∞) * y 0 = n * y 0 + y 0 := by push_cast; ring
        _ ≤ y n + y 0 := add_le_add ih le_rfl
        _ ≤ y (n + 1) := hstep n
  have hsup : (⨆ n : ℕ, (n : ℝ≥0∞)) * y 0 ≤ ⨆ j, y j := by
    rw [ENNReal.iSup_mul]
    exact iSup_le fun n => (hlin n).trans (le_iSup y n)
  rw [ENNReal.iSup_natCast, ENNReal.top_mul (hy0 0).ne'] at hsup
  exact hyb (top_le_iff.1 hsup)

/-- **An unbounded vector with every ratio `2`**: `y(n) = n + 1` has `(K • y)(j) / y(j) = 2` at
every index `j` of the killed symmetric walk. -/
theorem halfLineWalk_smul_div_natCast_add_one (j : ℕ) :
    (halfLineWalk • fun n : ℕ => (n : ℝ≥0∞) + 1) j / ((j : ℝ≥0∞) + 1) = 2 := by
  rw [eq_comm, ENNReal.eq_div_iff (by simp) (by simp), mul_comm]
  cases j with
  | zero => rw [halfLineWalk_smul_zero]; simp [one_add_one_eq_two]
  | succ n => rw [halfLineWalk_smul_succ]; push_cast; ring

/-- **The countable-index witness for the attained bracket**: the killed symmetric walk on `ℕ` is
irreducible with finite entries and bounded Collatz–Wielandt number `2` at every index; no positive
bounded vector has lower bracket `2`; the positive finite vector `n + 1`, unbounded, has every
ratio `2`. -/
theorem halfLineWalk_bracket_witness :
    halfLineWalk.IsIrreducible ∧ (∀ i j, halfLineWalk i j ≠ ⊤) ∧
      (∀ i, boundedCollatzWielandt halfLineWalk i = 2) ∧
      (¬ ∃ y : ℕ → ℝ≥0∞, (∀ j, 0 < y j) ∧ (⨆ j, y j) ≠ ⊤ ∧
        ⨅ j, (halfLineWalk • y) j / y j = 2) ∧
      ∃ y : ℕ → ℝ≥0∞, (∀ j, 0 < y j) ∧ (∀ j, y j ≠ ⊤) ∧ (⨆ j, y j) = ⊤ ∧
        ∀ j, (halfLineWalk • y) j / y j = 2 := by
  refine ⟨isIrreducible_halfLineWalk, fun _ _ => ENNReal.coe_ne_top,
    boundedCollatzWielandt_halfLineWalk, not_exists_iInf_smul_div_eq_two_halfLineWalk,
    fun n : ℕ => (n : ℝ≥0∞) + 1, fun _ => by positivity, fun _ => by simp, ?_,
    halfLineWalk_smul_div_natCast_add_one⟩
  refine top_le_iff.1 ((ENNReal.iSup_natCast).ge.trans (iSup_mono fun n => le_self_add))

end NonnegKernel
