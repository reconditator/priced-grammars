/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.RuleCountOrder
public import PricedGrammars.Witness.BranchOrStopWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers

/-!
# Witness: the order of a count may depend on the residue

Five rules, each with a production that branches, of probability `3/4`, and one that stops, of
probability `1/4`:

* `0 → ⟨1⟩⟨3⟩ | x`;
* `1 → ⟨2⟩⟨2⟩⟨3⟩ | x` and `2 → ⟨1⟩⟨1⟩ | x`;
* `3 → ⟨4⟩⟨4⟩ | x` and `4 → ⟨3⟩⟨3⟩ | x`.

The two pairs are critical classes of rate `3/2` and period two. From rule `0` a walk of odd length
to rule `3` meets the second pair only; one of even length may pass through the first pair as well.
So the count of rule `3` is of the order `n (3/2) ^ n` in the even generations and `(3/2) ^ n` in
the odd ones.

## Main definitions

* `table` — the table of counts of the branching productions.

## Main results

* `ruleCount_order_depends_on_residue` — the two orders, each with a limit of positive mean.

## Modeling decisions

* The grammar is `BranchOrStopWitness.branchOrStop` of the table; residues are read modulo two.

## Scope

* One grammar: a witness that the order of a count is that of a rule in a residue class, not that
  of a rule alone.

## Tags

witness, grammar, period, branching process
-/

@[expose] public section

open PricedGrammars.BranchOrStopWitness Matrix MeasureTheory MultitypeGaltonWatson
  PricedGrammars.DepthTail

namespace PricedGrammars.ResidueOrderWitness

/-- The counts of the branching productions of the five rules: `0 → ⟨1⟩⟨3⟩`, `1 → ⟨2⟩⟨2⟩⟨3⟩`,
`2 → ⟨1⟩⟨1⟩`, `3 → ⟨4⟩⟨4⟩`, `4 → ⟨3⟩⟨3⟩`. -/
def table : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1, 0, 1, 0], ![0, 0, 2, 1, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, 2], ![0, 0, 0, 2, 0]]

/-- The rank of a rule: two at rule `0`, one at the first pair, zero at the second. -/
def rank : Fin 5 → ℕ := ![2, 1, 1, 0, 0]

/-- The place of a rule inside its pair, `0` or `1`; rule `0` has `0`. -/
def parity : Fin 5 → ℕ := ![0, 1, 0, 0, 1]

/-- **What a reference of `table` does**: it never raises the rank and never returns to rule `0`;
between rules other than `0` it changes the place inside the pair; from rule `0` the first pair is
entered at rule `1`. -/
theorem table_pos : ∀ a b : Fin 5, 0 < table a b →
    rank b ≤ rank a ∧ b ≠ 0 ∧ (a ≠ 0 → parity a + parity b = 1) ∧
      (rank b = 1 → a = 0 → parity b = 1) := by
  decide

/-- The rank does not rise along a walk in the table over two. -/
theorem rank_le_of_reachable {i j : Fin 5} (h : (halfTable table).Reachable i j) :
    rank j ≤ rank i := by
  refine mem_of_reachable_of_closed (U := {x | rank x ≤ rank i}) (halfTable_nonneg _) ?_
    (le_refl (rank i)) h
  intro R hR S hS
  by_contra hne
  have h1 := (table_pos R S ((halfTable_pos_iff _).1
    (lt_of_le_of_ne (halfTable_nonneg _ R S) (Ne.symm hne)))).1
  exact hS (h1.trans hR)

/-- No rule reaches rule `0` in the table over two. -/
theorem not_reachable_zero (i : Fin 5) : ¬ (halfTable table).Reachable i 0 := by
  rintro ⟨n, hn, h⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one, pow_succ, Matrix.mul_apply] at h
  refine h.ne' (Finset.sum_eq_zero fun l _ => ?_)
  have h1 : table l 0 = 0 := by
    clear h
    revert l
    decide
  rw [halfTable, h1, Nat.cast_zero, zero_div, mul_zero]

/-- The rules `1` and `2` reach each other, and so do `3` and `4`, in the table over two. -/
theorem reachable_pair {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (h : rank i = rank j) :
    (halfTable table).Reachable i j := by
  have hstep : ∀ a b : Fin 5, 0 < table a b → (halfTable table).Reachable a b := fun a b h =>
    Matrix.reachable_of_apply_pos ((halfTable_pos_iff _).2 h)
  have h2 : 0 < table i j ∨ ∃ k, 0 < table i k ∧ 0 < table k j := by
    revert i j
    decide
  rcases h2 with h2 | ⟨k, h2, h3⟩
  · exact hstep _ _ h2
  · exact (hstep _ _ h2).trans (halfTable_nonneg _) (hstep _ _ h3)

/-- A pair, `{1, 2}` at rank one and `{3, 4}` at rank zero, is a class of the table over two. -/
theorem isClass_rank {k : ℕ} (hk : k < 2) : (halfTable table).IsClass {x | rank x = k} := by
  have h0 : ∀ x : Fin 5, rank x = k → x ≠ 0 := by
    rintro x h rfl
    exact absurd h (by change (2 : ℕ) ≠ k; omega)
  refine ⟨?_, fun i hi j hj => reachable_pair (h0 i hi) (h0 j hj) (hi.trans hj.symm), ?_⟩
  · interval_cases k
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro v ⟨a, ha, hva⟩ ⟨b, hb, hbv⟩
    exact le_antisymm ((rank_le_of_reachable hbv).trans_eq hb)
      (ha.symm.trans_le (rank_le_of_reachable hva))

/-- **The two pairs are critical classes of the table over two**, classes of rate `3/2` of the mean
matrix of the grammar, which is `3/2` times that table (`BranchOrStopWitness.meanMatrix_branchLaw`).
-/
theorem isCriticalClass_rank {k : ℕ} (hk : k < 2) :
    IsCriticalClass (halfTable table) {x | rank x = k} := by
  refine ⟨isClass_rank hk, ?_⟩
  have h := Matrix.spectralRadius_blockOn_class (M := halfTable table) (C := {x | rank x = k})
    (rho := 1) (u := fun i => if rank i = k then 1 else 0) (halfTable_nonneg _)
    (isClass_rank hk).nonempty one_pos (fun i hi => by
      have hi' : rank i = k := hi
      rw [if_pos hi']; exact one_pos) (fun i hi => if_neg hi) (by
      funext j
      rw [one_smul, Matrix.vecMul, dotProduct]
      by_cases hj : rank j = k
      · have h1 : ∀ i, (if rank i = k then (1 : ℝ) else 0) *
            (halfTable table).blockOn {x | rank x = k} i j =
            if rank i = rank j then halfTable table i j else 0 := fun i => by
          rw [hj]
          by_cases hi : rank i = k
          · rw [if_pos hi, if_pos hi, one_mul]
            exact Matrix.blockOn_of_mem (S := {x | rank x = k}) hi hj
          · rw [if_neg hi, if_neg hi, zero_mul]
        simp only [h1]
        have hj0 : j ≠ 0 := by
          rintro rfl
          exact absurd hj (by change (2 : ℕ) ≠ k; omega)
        rw [if_pos hj]
        clear h1 hj
        fin_cases j
        · exact absurd rfl hj0
        all_goals simp [Fin.sum_univ_five, halfTable, table, rank]
      · rw [if_neg hj]
        exact Finset.sum_eq_zero fun i _ => by
          rw [Matrix.blockOn_of_notMem_right (S := {x | rank x = k}) hj, mul_zero])
  rw [h, ENNReal.ofReal_one]

/-- The table over two has no other classes than the two pairs. -/
theorem eq_rank_of_isClass {C : Set (Fin 5)} (hC : (halfTable table).IsClass C) :
    C = {x | rank x = 0} ∨ C = {x | rank x = 1} := by
  obtain ⟨x, hx⟩ := hC.nonempty
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact not_reachable_zero 0 (hC.connected 0 hx 0 hx)
  have h : rank x = 0 ∨ rank x = 1 := by
    clear hx hC
    revert x
    decide
  exact h.imp (fun h => IsClass.eq_of_mem hC (isClass_rank (by norm_num)) hx h)
    fun h => IsClass.eq_of_mem hC (isClass_rank (by norm_num)) hx h

/-- The table over two has radius at most one. -/
theorem realRadius_halfTable_le : (halfTable table).realRadius ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Matrix.realRadius_le_of_mulVec_le (v := ![2, 1, 1, 2 * ε, 2 * ε]) (halfTable_nonneg _)
    ?_ (by positivity) ?_
  · intro i; fin_cases i <;> simp [hε]
  · intro i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, halfTable, table] <;>
      nlinarith [sq_nonneg ε]

/-- Two is a common multiple of the periods of the table over two. -/
theorem isPeriodMultiple_two : IsPeriodMultiple (halfTable table) 2 := by
  refine isPeriodMultiple_of_loop (halfTable_nonneg _) fun C hC c hc => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact not_reachable_zero 0 (hC.1.connected 0 hc 0 hc)
  obtain ⟨k, h1, h2⟩ : ∃ k, 0 < table c k ∧ 0 < table k c := by
    clear hc hC
    revert c
    decide
  exact Matrix.pow_add_apply_pos (a := 1) (b := 1) (l := c) (j := k) (halfTable_nonneg _)
    (by rw [pow_one]; exact (halfTable_pos_iff _).2 h1)
    (by rw [pow_one]; exact (halfTable_pos_iff _).2 h2)

/-- **A walk from rule `0` to rule `3` in the table over two that meets the first pair has even
length.** -/
theorem even_of_walk {w : ℕ → Fin 5} {n i : ℕ} (h0 : w 0 = 0) (hn : w n = 3)
    (hw : ∀ i < n, 0 < halfTable table (w i) (w (i + 1))) (hi : i ≤ n) (hwi : rank (w i) = 1) :
    n % 2 = 0 := by
  have hstep : ∀ k < n, _ := fun k hk =>
    table_pos (w k) (w (k + 1)) ((halfTable_pos_iff _).1 (hw k hk))
  have hne : ∀ k, 0 < k → k ≤ n → w k ≠ 0 := fun k hk hkn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (hstep k (by omega)).2.1
  -- inside the first pair the place in the pair is the parity of the time
  have h1 : ∀ k ≤ n, rank (w k) = 1 → parity (w k) = k % 2 := fun k => by
    induction k with
    | zero => intro _ h; rw [h0] at h; exact absurd h (by decide)
    | succ k ih =>
      intro hk h
      obtain ⟨hr, -, hs, he⟩ := hstep k (by omega)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact he h h0
      · have hw0 := hne k hk0 (by omega)
        have hr1 : rank (w k) = 1 := by
          have h2 : ∀ x : Fin 5, x ≠ 0 → rank x ≤ 1 := by decide
          exact le_antisymm (h2 _ hw0) (h ▸ hr)
        have h3 := ih (by omega) hr1
        have h4 := hs hw0
        omega
  -- after it as well
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by
    rw [h, h0] at hwi; exact absurd hwi (by decide)
  have h2 : ∀ k, i ≤ k → k ≤ n → parity (w k) = k % 2 := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => intro h; exact h1 i h hwi
    | succ k hk ih =>
      intro hkn
      have h3 := ih (by omega)
      have h4 := (hstep k (by omega)).2.2.1 (hne k (by omega) (by omega))
      omega
  have h3 := h2 n hi le_rfl
  rw [hn] at h3
  exact h3.symm

/-- No walk in the table over two meets three critical classes. -/
theorem not_hasClassWalk_three (n : ℕ) (R S : Fin 5) : ¬ HasClassWalk (halfTable table) 3 n R S :=
    by
  classical
  rintro ⟨w, -, -, -, s, hs, hsC⟩
  have h1 : s ⊆ {{x | rank x = 0}, {x | rank x = 1}} := fun C hC => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact eq_rank_of_isClass (hsC C hC).1.1
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
  omega

/-- A walk from rule `0` to rule `3` in the table over two that meets two critical classes has even
length. -/
theorem even_of_hasClassWalk_two {n : ℕ} (h : HasClassWalk (halfTable table) 2 n 0 3) : n % 2 = 0 :=
    by
  obtain ⟨w, h0, hn, hw, s, hs, hsC⟩ := h
  obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) {x : Fin 5 | rank x = 0}
  obtain ⟨hcrit, i, hi, hiC⟩ := hsC C hC
  rw [(eq_rank_of_isClass hcrit.1).resolve_left hne] at hiC
  exact even_of_walk h0 hn hw hi hiC

/-- The walk `0, 1, 3` of the table over two meets both pairs. -/
theorem hasClassWalk_two : HasClassWalk (halfTable table) 2 2 0 3 := by
  classical
  refine ⟨fun i => if i = 0 then 0 else if i = 1 then 1 else 3, rfl, rfl, fun i hi => ?_,
    {{x | rank x = 1}, {x | rank x = 0}}, Finset.card_pair fun e => ?_, fun C hC => ?_⟩
  · interval_cases i <;> exact (halfTable_pos_iff _).2 (by decide)
  · have h : (1 : Fin 5) ∈ {x : Fin 5 | rank x = 0} := e ▸ (rfl : rank 1 = 1)
    exact absurd h (by change ¬ rank 1 = 0; decide)
  · rw [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨isCriticalClass_rank (by norm_num), 1, by norm_num, rfl⟩
    · exact ⟨isCriticalClass_rank (by norm_num), 2, le_rfl, rfl⟩

/-- The walk `0, 3` of the table over two meets the second pair. -/
theorem hasClassWalk_one : HasClassWalk (halfTable table) 1 1 0 3 := by
  refine ⟨fun i => if i = 0 then 0 else 3, rfl, rfl, fun i hi => ?_, {{x | rank x = 0}},
    Finset.card_singleton _, fun C hC => ?_⟩
  · obtain rfl : i = 0 := by omega
    exact (halfTable_pos_iff _).2 (by decide)
  · rw [Finset.mem_singleton.1 hC]
    exact ⟨isCriticalClass_rank (by norm_num), 1, le_rfl, rfl⟩

/-- **The order of a count depends on the residue.** On the grammar of `table` at the law
`branchLaw table`, from rule `0`: in the even generations the count of rule `3` has a limit at the
order `n (3/2) ^ n`, in the odd ones at the order `(3/2) ^ n` (`HasRuleCountLimitAt`), and in each
case some walk of the residue meets the critical classes asked for. -/
theorem ruleCount_order_depends_on_residue :
    haveI : ∀ R, IsProbabilityMeasure (((branchOrStop table).offspringSystem (branchLaw table)
        (isProperLaw_branchLaw table).1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem (isProperLaw_branchLaw table))
    (HasRuleCountLimitAt ((branchOrStop table).offspringSystem (branchLaw table)
        (isProperLaw_branchLaw table).1).offspringMeasure
        ((branchOrStop table).meanMatrix (branchLaw table)) (3 / 2) 2 1 0 0 3 ∧
      ∃ n, n % 2 = 0 % 2 ∧ HasClassWalk ((3 / 2 : ℝ)⁻¹ •
        (branchOrStop table).meanMatrix (branchLaw table)) (1 + 1) n 0 3) ∧
    (HasRuleCountLimitAt ((branchOrStop table).offspringSystem (branchLaw table)
        (isProperLaw_branchLaw table).1).offspringMeasure
        ((branchOrStop table).meanMatrix (branchLaw table)) (3 / 2) 2 0 1 0 3 ∧
      ∃ n, n % 2 = 1 % 2 ∧ HasClassWalk ((3 / 2 : ℝ)⁻¹ •
        (branchOrStop table).meanMatrix (branchLaw table)) (0 + 1) n 0 3) := by
  have hrad : ∀ C, (((branchOrStop table).meanMatrix (branchLaw table)).blockOn C).realRadius ≤
      3 / 2 := fun C => by
    have hnn : ∀ i j, 0 ≤ (branchOrStop table).meanMatrix (branchLaw table) i j := by
      rw [meanMatrix_branchLaw]
      exact fun i j => mul_nonneg (by norm_num) (halfTable_nonneg _ i j)
    refine (Matrix.realRadius_mono (Matrix.blockOn_nonneg hnn C)
      (Matrix.blockOn_le hnn C)).trans ?_
    rw [meanMatrix_branchLaw, Matrix.realRadius_smul_of_nonneg (halfTable_nonneg _)
      (by norm_num)]
    linarith [realRadius_halfTable_le]
  have hM : IsPeriodMultiple ((3 / 2 : ℝ)⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) 2 := by
    rw [inv_smul_meanMatrix_branchLaw]; exact isPeriodMultiple_two
  have h2 : ∃ n, n % 2 = 0 % 2 ∧ HasClassWalk ((3 / 2 : ℝ)⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) (1 + 1) n 0 3 := by
    rw [inv_smul_meanMatrix_branchLaw]; exact ⟨2, rfl, hasClassWalk_two⟩
  have h1 : ∃ n, n % 2 = 1 % 2 ∧ HasClassWalk ((3 / 2 : ℝ)⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) (0 + 1) n 0 3 := by
    rw [inv_smul_meanMatrix_branchLaw]; exact ⟨1, rfl, hasClassWalk_one⟩
  refine ⟨⟨?_, h2⟩, ?_, h1⟩
  · exact Skeleton.hasRuleCountLimitAt_of_residue (branchLaw table) (isProperLaw_branchLaw table)
      (by norm_num) two_pos hM (fun C _ _ _ _ _ _ _ _ => hrad C) h2 fun n _ => by
        rw [inv_smul_meanMatrix_branchLaw]; exact not_hasClassWalk_three n 0 3
  · exact Skeleton.hasRuleCountLimitAt_of_residue (branchLaw table) (isProperLaw_branchLaw table)
      (by norm_num) two_pos hM (fun C _ _ _ _ _ _ _ _ => hrad C) h1 fun n hn h => by
        rw [inv_smul_meanMatrix_branchLaw] at h
        have := even_of_hasClassWalk_two h
        omega

end PricedGrammars.ResidueOrderWitness
