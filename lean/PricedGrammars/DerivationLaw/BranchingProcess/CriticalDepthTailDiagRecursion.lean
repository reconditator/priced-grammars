/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import PricedGrammars.Classical.Analysis.DepthTailLinearRecursion

/-!
# The double-indexed linear recursion above the critical classes

For `w n (k+1) = D (w n k) + g n k` with `D` a nonnegative matrix that contracts in a weighted sup
norm, `g` dominated by `A/(k+1)` and `n • g n (n−1−i) → β` for every fixed `i`, and the initial
values `w n 0` bounded uniformly in `n`, the diagonal `n • w n n` tends to any `L` with
`L = D L + β`. This is the above-class recursion (`DepthTail.tendsto_smul_of_recursion`) read along
the diagonal, by the explicit sum formula and dominated convergence.

## Main results

* `DepthTail.tendsto_diag_recursion` — the diagonal limit.

## Modeling decisions

* The perturbation `g = b − e` is a single sequence: its domination and its limits are the
  hypotheses; the caller splits `b` (the critical-class inflow) and `e` (the quadratic defect).

## Scope

General mathematics on `V → ℝ`; no grammar appears.

## Tags

linear recursion, dominated convergence, diagonal limit
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open _root_.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Matrix V V ℝ} {h : V → ℝ} {q : ℝ}

theorem pow_mulVec_abs_le (hD : ∀ i j, 0 ≤ D i j) (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i)
    (hq0 : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) {y : V → ℝ} (hy : ∀ j, |y j| ≤ t * h j) (j : ℕ)
    (i : V) : |((D ^ j) *ᵥ y) i| ≤ q ^ j * t * h i := by
  induction j generalizing i with
  | zero => simpa using hy i
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have := abs_mulVec_le hD hDh (mul_nonneg (pow_nonneg hq0 j) ht) ih i
    calc _ ≤ q * (q ^ j * t) * h i := this
      _ = q ^ (j + 1) * t * h i := by ring

theorem exists_sum_formula {w g : ℕ → ℕ → V → ℝ}
    (hrec : ∀ n k, w n (k + 1) = D *ᵥ w n k + g n k) (n k : ℕ) :
    w n k = (D ^ k) *ᵥ w n 0 + ∑ j ∈ Finset.range k, (D ^ j) *ᵥ g n (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec, ih, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_range_succ' _ k, pow_succ',
      ← Matrix.mulVec_mulVec]
    have e : ∀ j ∈ Finset.range k, D *ᵥ (D ^ j *ᵥ g n (k - 1 - j)) =
        (D ^ (j + 1)) *ᵥ g n (k + 1 - 1 - (j + 1)) := by
      intro j _
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      congr 2; omega
    rw [Finset.sum_congr rfl e]
    simp only [Nat.add_sub_cancel, pow_zero, Matrix.one_mulVec, Nat.sub_zero]
    abel

theorem sum_formula_fixed {L β : V → ℝ} (hL : L = D *ᵥ L + β) (k : ℕ) :
    L = (D ^ k) *ᵥ L + ∑ j ∈ Finset.range k, (D ^ j) *ᵥ β := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hDL : D *ᵥ L = L - β := eq_sub_of_add_eq hL.symm
    have h2 : (D ^ (k + 1)) *ᵥ L = (D ^ k) *ᵥ L - (D ^ k) *ᵥ β := by
      rw [pow_succ, ← Matrix.mulVec_mulVec, hDL, Matrix.mulVec_sub]
    rw [Finset.sum_range_succ, h2]
    conv_lhs => rw [ih]
    abel

omit [DecidableEq V] in
/-- **The diagonal of the double-indexed recursion.** If `w n (k+1) = D (w n k) + g n k`, `D ≥ 0`
contracts `h > 0` (`D h ≤ q h`, `0 ≤ q < 1`), `|g n k| ≤ A / (k + 1)`, `|w n 0| ≤ B`,
`n g n (n − 1 − i) → β` for each `i` and `L = D L + β`, then `n w n n → L`. -/
theorem tendsto_diag_recursion (hD : ∀ i j, 0 ≤ D i j) (hh : ∀ i, 0 < h i)
    (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) (hq0 : 0 ≤ q) (hq1 : q < 1) {w g : ℕ → ℕ → V → ℝ}
    {β L : V → ℝ} (hL : L = D *ᵥ L + β) (hrec : ∀ n k, w n (k + 1) = D *ᵥ w n k + g n k)
    {A B : ℝ} (hA : 0 ≤ A) (hg : ∀ n k R, |g n k R| ≤ A / ((k : ℝ) + 1))
    (hw0 : ∀ n R, |w n 0 R| ≤ B)
    (hlim : ∀ i : ℕ, Tendsto (fun n : ℕ => (n : ℝ) • g n (n - 1 - i)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (n : ℝ) • w n n) atTop (𝓝 L) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact tendsto_pi_nhds.2 fun R => (hV.false R).elim
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have hmin : ∀ i, h i0 ≤ h i := fun i => hi0 i (Finset.mem_univ i)
  have hmax : ∀ i, h i ≤ h i1 := fun i => hi1 i (Finset.mem_univ i)
  have hm := hh i0
  have bnd : ∀ {c : ℝ}, 0 ≤ c → ∀ {y : V → ℝ}, (∀ i, |y i| ≤ c) → ∀ (j : ℕ) (R : V),
      |((D ^ j) *ᵥ y) R| ≤ q ^ j * (c / h i0 * h i1) := by
    intro c hc y hy j R
    have hy' : ∀ i, |y i| ≤ c / h i0 * h i := fun i => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul (hy i) (hmin i) hm.le hc
    have := pow_mulVec_abs_le hD hDh hq0 (div_nonneg hc hm.le) hy' j R
    refine this.trans ?_
    have : 0 ≤ q ^ j * (c / h i0) := mul_nonneg (pow_nonneg hq0 j) (div_nonneg hc hm.le)
    nlinarith [hmax R]
  have hsum_bd : ∀ y : V → ℝ, ∀ i, |y i| ≤ ∑ k, |y k| := fun y i =>
    Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  have hdiff : ∀ n : ℕ, (n : ℝ) • w n n - L = (n : ℝ) • ((D ^ n) *ᵥ w n 0) - (D ^ n) *ᵥ L +
      ∑ j ∈ Finset.range n, (D ^ j) *ᵥ ((n : ℝ) • g n (n - 1 - j) - β) := by
    intro n
    have h1 := exists_sum_formula hrec n n
    have h2 := sum_formula_fixed hL n
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib]
    rw [h1, smul_add, Finset.smul_sum]
    conv_lhs => rw [h2]
    abel
  rw [tendsto_pi_nhds]
  intro R
  have key : Tendsto (fun n : ℕ => ((n : ℝ) • w n n - L) R) atTop (𝓝 0) := by
    simp_rw [hdiff, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have t1 : Tendsto (fun n : ℕ => ((n : ℝ) • (D ^ n *ᵥ w n 0)) R) atTop (𝓝 0) := by
      have hB : 0 ≤ B := (abs_nonneg _).trans (hw0 0 R)
      have hlim0 : Tendsto (fun n : ℕ => (B / h i0 * h i1) * ((n : ℝ) * q ^ n)) atTop (𝓝 0) := by
        simpa using (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul (B / h i0 * h i1)
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
        (fun n => ?_) hlim0)
      have := bnd hB (fun i => hw0 n i) n R
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      calc (n : ℝ) * |(D ^ n *ᵥ w n 0) R| ≤ n * (q ^ n * (B / h i0 * h i1)) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
        _ = (B / h i0 * h i1) * ((n : ℝ) * q ^ n) := by ring
    have t2 : Tendsto (fun n : ℕ => (D ^ n *ᵥ L) R) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun n : ℕ => q ^ n * ((∑ k, |L k|) / h i0 * h i1)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
          ((∑ k, |L k|) / h i0 * h i1)
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
        (fun n => ?_) hlim0)
      simpa using bnd (Finset.sum_nonneg fun k _ => abs_nonneg (L k)) (hsum_bd L) n R
    have t3 : Tendsto (fun n : ℕ =>
        ∑ j ∈ Finset.range n, (D ^ j *ᵥ ((n : ℝ) • g n (n - 1 - j) - β)) R) atTop (𝓝 0) := by
      set Cβ : ℝ := ∑ k, |β k| with hCβ
      have hCβ0 : 0 ≤ Cβ := Finset.sum_nonneg fun k _ => abs_nonneg _
      set cc : ℕ → ℝ := fun j => A * (2 + 2 * j) + Cβ with hcc
      have hcc0 : ∀ j, 0 ≤ cc j := fun j => by positivity
      set f : ℕ → ℕ → ℝ := fun n j =>
        if j < n then (D ^ j *ᵥ ((n : ℝ) • g n (n - 1 - j) - β)) R else 0 with hf
      have hts : ∀ n : ℕ, ∑ j ∈ Finset.range n, (D ^ j *ᵥ ((n : ℝ) • g n (n - 1 - j) - β)) R =
          ∑' j, f n j := by
        intro n
        rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by
          simp only [hf]; rw [if_neg (by simpa using hj)])]
        exact Finset.sum_congr rfl fun j hj => by simp [hf, Finset.mem_range.1 hj]
      simp_rw [hts]
      have s1 : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0 hq1
      have s2 : Summable (fun j : ℕ => (j : ℝ) ^ 1 * q ^ j) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
      have hsum : Summable (fun j : ℕ => q ^ j * (cc j / h i0 * h i1)) := by
        refine (((s1.mul_left ((2 * A + Cβ) / h i0 * h i1)).add
          (s2.mul_left (2 * A / h i0 * h i1)))).congr fun j => ?_
        simp only [hcc]; ring
      have hab : ∀ j : ℕ, Tendsto (fun n : ℕ => f n j) atTop (𝓝 0) := by
        intro j
        have hy := (hlim j).sub_const β
        have hc : Continuous fun y : V → ℝ => (D ^ j *ᵥ y) R :=
          (continuous_apply R).comp (Continuous.matrix_mulVec continuous_const continuous_id)
        have h3 := (hc.tendsto (β - β)).comp (by simpa using hy)
        simp only [sub_self, Matrix.mulVec_zero, Pi.zero_apply] at h3
        refine h3.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop j] with n hn
        simp [hf, hn]
      have hbd : ∀ n j, ‖f n j‖ ≤ q ^ j * (cc j / h i0 * h i1) := by
        intro n j
        have hnn : 0 ≤ q ^ j * (cc j / h i0 * h i1) :=
          mul_nonneg (pow_nonneg hq0 j) (mul_nonneg (div_nonneg (hcc0 j) hm.le) (hh i1).le)
        by_cases hj : j < n
        · simp only [hf, hj, if_true, Real.norm_eq_abs]
          refine bnd (hcc0 j) (fun i => ?_) j R
          have hnj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
          have hcast : (((n - 1 - j : ℕ) : ℝ) + 1) = n - j := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have h1 := hg n (n - 1 - j) i
          rw [hcast] at h1
          have hpos : (0 : ℝ) < n - j := by linarith
          have h2 : (n : ℝ) * (A / (n - j)) ≤ A * (2 + 2 * j) := by
            rw [← mul_div_assoc, div_le_iff₀ hpos]
            nlinarith [mul_nonneg hA (by positivity : (0 : ℝ) ≤ (j : ℝ)), mul_nonneg hA
              (sub_nonneg.2 hnj), mul_nonneg (mul_nonneg hA (by positivity : (0 : ℝ) ≤ j))
              (sub_nonneg.2 hnj)]
          have h3 : |(n : ℝ) * g n (n - 1 - j) i| ≤ A * (2 + 2 * j) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans h2
          have h4 := hsum_bd β i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          calc |(n : ℝ) * g n (n - 1 - j) i - β i| ≤ |(n : ℝ) * g n (n - 1 - j) i| + |β i| :=
                abs_sub _ _
            _ ≤ cc j := by simp only [hcc]; linarith
        · simp only [hf, hj, if_false, norm_zero]; exact hnn
      have := tendsto_tsum_of_dominated_convergence hsum hab (Eventually.of_forall hbd)
      simpa using this
    simpa using (t1.sub t2).add t3
  simpa using key.add_const (L R)

end PricedGrammars.DepthTail
