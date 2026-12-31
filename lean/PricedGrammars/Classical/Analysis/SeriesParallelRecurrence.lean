/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The series–parallel recurrence: a conserved cross term and the gap between two solutions

A positive real sequence `X` solves the *series–parallel recurrence* with series resistances
`ρ n ≥ 0` and shunt conductances `g n ≥ 0` when

`(X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹` for every `n`:

`X n` is the resistance seen at stage `n` of an infinite chain in which stage `n` carries a shunt of
conductance `g n` in parallel with a series resistor `ρ n` followed by the rest of the chain. At
root voltage `1` such a solution carries a voltage `V` and a current `I` down the chain
(`V (n + 1) = V n − ρ n·I (n + 1)`, `I (n + 1) = I n − g n·V n`), and for two such voltage/current
pairs the cross term `I n·V' n − I' n·V n` does not depend on `n`. Read at the root, it bounds the
gap between two solutions by the partial sums of the resistances and of the conductances; so when
either sum diverges, all positive solutions agree at the root.

## Main definitions

* `seriesParallelCurrent` — the current of a positive solution at root voltage `1`.

## Main results

* `seriesParallel_cross_eq` — the cross term of two voltage/current pairs is conserved (no sign
  or positivity hypothesis).
* `seriesParallel_gap_bound` — two nonnegative voltage/current pairs with root voltage `1`:
  `(I 0 − I' 0)·Σ_{n<N} ρ n ≤ 1` and `(I 0 − I' 0)·Σ_{n<N} g n ≤ I 0·I' 0` at every `N`
  (`ρ, g ≥ 0`).
* `seriesParallel_inv_sub_inv_bound` — two positive solutions `X, X'` of the recurrence:
  `((X 0)⁻¹ − (X' 0)⁻¹)·Σ_{n<N} ρ n ≤ 1` and `(X' 0 − X 0)·Σ_{n<N} g n ≤ 1` at every `N`.
* `seriesParallel_apply_zero_eq_of_not_summable_resistance`,
  `seriesParallel_apply_zero_eq_of_not_summable_conductance` — when `Σ ρ n` or `Σ g n` diverges,
  two positive solutions agree at `0`.

## Modeling decisions

* Everything is a real sequence indexed by `ℕ`; the shunt is given by its conductance `g n ≥ 0`
  (a zero conductance is an open shunt), the series element by its resistance `ρ n ≥ 0`.
* The bounds hold for any two solutions, in either order: when `X 0 ≥ X' 0` the left-hand sides
  are at most zero.

## Scope

* Only the upper bounds on the gap and the uniqueness at `0` from a divergent sum are proved; the
  converse (both sums finite give two different positive solutions) is not treated here.
* Uniqueness is stated at the index `0`; the solutions are not shown to agree elsewhere (that
  needs the recurrence to be solvable forward, which these hypotheses do not give).

## Tags

recurrence, continued fraction, resistance, conductance, cross term, uniqueness
-/

@[expose] public section

noncomputable section

open Finset Filter

section CrossTerm

variable (ρ g V I V' I' : ℕ → ℝ)

/-- **The cross term is conserved**: for two voltage/current pairs of the same chain of series
resistances `ρ` and shunt conductances `g`, `I n·V' n − I' n·V n` does not depend on `n`. -/
theorem seriesParallel_cross_eq (hV : ∀ n, V (n + 1) = V n - ρ n * I (n + 1))
    (hI : ∀ n, I (n + 1) = I n - g n * V n)
    (hV' : ∀ n, V' (n + 1) = V' n - ρ n * I' (n + 1))
    (hI' : ∀ n, I' (n + 1) = I' n - g n * V' n) (n : ℕ) :
    I n * V' n - I' n * V n = I 0 * V' 0 - I' 0 * V 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : I (n + 1) * V' (n + 1) - I' (n + 1) * V (n + 1)
        = I (n + 1) * V' n - I' (n + 1) * V n := by
      rw [hV n, hV' n]; ring
    have e2 : I (n + 1) * V' n - I' (n + 1) * V n = I n * V' n - I' n * V n := by
      rw [hI n, hI' n]; ring
    rw [e1, e2, ih]

/-- **The gap of two voltage/current pairs at the root**: with nonnegative voltages and currents and
root voltage `1`, `(I 0 − I' 0)·Σ_{n<N} ρ n ≤ 1` and `(I 0 − I' 0)·Σ_{n<N} g n ≤ I 0·I' 0`. Here the
series resistances `ρ n` and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_gap_bound (hρ : ∀ n, 0 ≤ ρ n) (hg : ∀ n, 0 ≤ g n)
    (hV : ∀ n, V (n + 1) = V n - ρ n * I (n + 1))
    (hI : ∀ n, I (n + 1) = I n - g n * V n)
    (hV' : ∀ n, V' (n + 1) = V' n - ρ n * I' (n + 1))
    (hI' : ∀ n, I' (n + 1) = I' n - g n * V' n)
    (h0 : V 0 = 1) (h0' : V' 0 = 1)
    (pV : ∀ n, 0 ≤ V n) (pI : ∀ n, 0 ≤ I n) (pV' : ∀ n, 0 ≤ V' n) (pI' : ∀ n, 0 ≤ I' n)
    (N : ℕ) :
    (I 0 - I' 0) * ∑ n ∈ range N, ρ n ≤ 1 ∧
      (I 0 - I' 0) * ∑ n ∈ range N, g n ≤ I 0 * I' 0 := by
  have cross : ∀ n, I n * V' n - I' n * V n = I 0 - I' 0 := by
    intro n
    rw [seriesParallel_cross_eq ρ g V I V' I' hV hI hV' hI' n, h0, h0']; ring
  have V'le : ∀ n, V' n ≤ 1 := by
    intro n
    induction n with
    | zero => exact h0'.le
    | succ n ih =>
      have := mul_nonneg (hρ n) (pI' (n + 1))
      rw [hV' n]; linarith
  have Ile : ∀ n, I n ≤ I 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := mul_nonneg (hg n) (pV n)
      rw [hI n]; linarith
  have WleI : ∀ n, I 0 - I' 0 ≤ I n := by
    intro n
    have h1 := cross n
    have h2 := mul_nonneg (pI' n) (pV n)
    have h3 : I n * V' n ≤ I n * 1 := mul_le_mul_of_nonneg_left (V'le n) (pI n)
    linarith
  have WleV' : ∀ n, I 0 - I' 0 ≤ I 0 * V' n := by
    intro n
    have h1 := cross n
    have h2 := mul_nonneg (pI' n) (pV n)
    have h3 : I n * V' n ≤ I 0 * V' n := mul_le_mul_of_nonneg_right (Ile n) (pV' n)
    linarith
  constructor
  · have key : ∀ M, V M + (I 0 - I' 0) * ∑ n ∈ range M, ρ n ≤ 1 := by
      intro M
      induction M with
      | zero => simp [h0]
      | succ M ih =>
        have h1 : (I 0 - I' 0) * ρ M ≤ I (M + 1) * ρ M :=
          mul_le_mul_of_nonneg_right (WleI (M + 1)) (hρ M)
        rw [Finset.sum_range_succ, hV M]; nlinarith
    have := key N
    have := pV N
    linarith
  · have key : ∀ M, I 0 * I' M + (I 0 - I' 0) * ∑ n ∈ range M, g n ≤ I 0 * I' 0 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have h1 : (I 0 - I' 0) * g M ≤ I 0 * V' M * g M :=
          mul_le_mul_of_nonneg_right (WleV' M) (hg M)
        rw [Finset.sum_range_succ, hI' M]; nlinarith
    have := key N
    have := mul_nonneg (pI 0) (pI' N)
    linarith

end CrossTerm

/-- **The current of a positive solution of the series–parallel recurrence** at root voltage `1`:
`I 0 = (X 0)⁻¹`, `I (n + 1) = I n·X n/(ρ n + X (n + 1))`; the voltage at stage `n` is `I n·X n`. -/
def seriesParallelCurrent (ρ X : ℕ → ℝ) : ℕ → ℝ
  | 0 => (X 0)⁻¹
  | n + 1 => seriesParallelCurrent ρ X n * X n / (ρ n + X (n + 1))

theorem seriesParallelCurrent_pos {ρ X : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hX : ∀ n, 0 < X n)
    (n : ℕ) : 0 < seriesParallelCurrent ρ X n := by
  induction n with
  | zero => exact inv_pos.mpr (hX 0)
  | succ n ih =>
    have : 0 < ρ n + X (n + 1) := add_pos_of_nonneg_of_pos (hρ n) (hX (n + 1))
    exact div_pos (mul_pos ih (hX n)) this

section Solutions

variable {ρ g X X' : ℕ → ℝ}

/-- A positive solution carries its voltage `I n·X n` and current `I n` by the two laws of the
chain. Here the series resistances `ρ n` are nonnegative. -/
theorem seriesParallelCurrent_laws (hρ : ∀ n, 0 ≤ ρ n) (hX : ∀ n, 0 < X n)
    (eX : ∀ n, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹) :
    (∀ n, seriesParallelCurrent ρ X (n + 1) * X (n + 1) =
        seriesParallelCurrent ρ X n * X n - ρ n * seriesParallelCurrent ρ X (n + 1)) ∧
      ∀ n, seriesParallelCurrent ρ X (n + 1) =
        seriesParallelCurrent ρ X n - g n * (seriesParallelCurrent ρ X n * X n) := by
  have hd : ∀ n, ρ n + X (n + 1) ≠ 0 := fun n =>
    (add_pos_of_nonneg_of_pos (hρ n) (hX (n + 1))).ne'
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := hd n
    change seriesParallelCurrent ρ X n * X n / (ρ n + X (n + 1)) * X (n + 1)
      = seriesParallelCurrent ρ X n * X n -
        ρ n * (seriesParallelCurrent ρ X n * X n / (ρ n + X (n + 1)))
    field_simp
    ring
  · have hy := (hX n).ne'
    have e : (ρ n + X (n + 1))⁻¹ = (X n)⁻¹ - g n := by rw [eX n]; ring
    change seriesParallelCurrent ρ X n * X n / (ρ n + X (n + 1)) = _
    rw [div_eq_mul_inv, e]
    field_simp

/-- **The gap between two positive solutions of the series–parallel recurrence**: at every `N`,
`((X 0)⁻¹ − (X' 0)⁻¹)·Σ_{n<N} ρ n ≤ 1` and `(X' 0 − X 0)·Σ_{n<N} g n ≤ 1`. Here the series
resistances `ρ n` and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_inv_sub_inv_bound (hρ : ∀ n, 0 ≤ ρ n) (hg : ∀ n, 0 ≤ g n)
    (hX : ∀ n, 0 < X n) (hX' : ∀ n, 0 < X' n)
    (eX : ∀ n, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹)
    (eX' : ∀ n, (X' n)⁻¹ = g n + (ρ n + X' (n + 1))⁻¹) (N : ℕ) :
    ((X 0)⁻¹ - (X' 0)⁻¹) * ∑ n ∈ range N, ρ n ≤ 1 ∧
      (X' 0 - X 0) * ∑ n ∈ range N, g n ≤ 1 := by
  obtain ⟨a1, a2⟩ := seriesParallelCurrent_laws hρ hX eX
  obtain ⟨b1, b2⟩ := seriesParallelCurrent_laws hρ hX' eX'
  have h := seriesParallel_gap_bound ρ g (fun n => seriesParallelCurrent ρ X n * X n)
    (seriesParallelCurrent ρ X) (fun n => seriesParallelCurrent ρ X' n * X' n)
    (seriesParallelCurrent ρ X') hρ hg a1 a2 b1 b2
    (by change (X 0)⁻¹ * X 0 = 1; exact inv_mul_cancel₀ (hX 0).ne')
    (by change (X' 0)⁻¹ * X' 0 = 1; exact inv_mul_cancel₀ (hX' 0).ne')
    (fun n => (mul_pos (seriesParallelCurrent_pos hρ hX n) (hX n)).le)
    (fun n => (seriesParallelCurrent_pos hρ hX n).le)
    (fun n => (mul_pos (seriesParallelCurrent_pos hρ hX' n) (hX' n)).le)
    (fun n => (seriesParallelCurrent_pos hρ hX' n).le) N
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  change ((X 0)⁻¹ - (X' 0)⁻¹) * ∑ n ∈ range N, g n ≤ (X 0)⁻¹ * (X' 0)⁻¹ at h2
  have hp : 0 < X 0 * X' 0 := mul_pos (hX 0) (hX' 0)
  have hx0 := (hX 0).ne'
  have hx0' := (hX' 0).ne'
  have e : X' 0 - X 0 = X 0 * X' 0 * ((X 0)⁻¹ - (X' 0)⁻¹) := by
    field_simp
  have e2 : X 0 * X' 0 * ((X 0)⁻¹ * (X' 0)⁻¹) = 1 := by
    field_simp
  rw [e, mul_assoc]
  calc X 0 * X' 0 * (((X 0)⁻¹ - (X' 0)⁻¹) * ∑ n ∈ range N, g n)
      ≤ X 0 * X' 0 * ((X 0)⁻¹ * (X' 0)⁻¹) := mul_le_mul_of_nonneg_left h2 hp.le
    _ = 1 := e2

/-- A real `d` with `d·S_N ≤ b` for every partial sum `S_N` of a nonnegative non-summable sequence
is at most zero. -/
theorem nonpos_of_mul_sum_range_le_of_not_summable {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : ¬ Summable u) {d b : ℝ} (h : ∀ N, d * ∑ n ∈ range N, u n ≤ b) : d ≤ 0 := by
  by_contra hd
  rw [not_le] at hd
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hu).mp hs
  obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (b / d)).exists
  have := h N
  rw [div_lt_iff₀ hd] at hN
  linarith

/-- **A divergent sum of series resistances gives one solution at the root**: two positive solutions
of the series–parallel recurrence with `Σ ρ n = ∞` agree at `0`. Here the series resistances `ρ n`
and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_apply_zero_eq_of_not_summable_resistance (hρ : ∀ n, 0 ≤ ρ n)
    (hg : ∀ n, 0 ≤ g n) (hX : ∀ n, 0 < X n) (hX' : ∀ n, 0 < X' n)
    (eX : ∀ n, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹)
    (eX' : ∀ n, (X' n)⁻¹ = g n + (ρ n + X' (n + 1))⁻¹) (hs : ¬ Summable ρ) : X 0 = X' 0 := by
  have h1 := nonpos_of_mul_sum_range_le_of_not_summable hρ hs
    fun N => (seriesParallel_inv_sub_inv_bound hρ hg hX hX' eX eX' N).1
  have h2 := nonpos_of_mul_sum_range_le_of_not_summable hρ hs
    fun N => (seriesParallel_inv_sub_inv_bound hρ hg hX' hX eX' eX N).1
  have : (X 0)⁻¹ = (X' 0)⁻¹ := by linarith
  exact inv_injective this

/-- **A divergent sum of shunt conductances gives one solution at the root**: two positive solutions
of the series–parallel recurrence with `Σ g n = ∞` agree at `0`. Here the series resistances `ρ n`
and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_apply_zero_eq_of_not_summable_conductance (hρ : ∀ n, 0 ≤ ρ n)
    (hg : ∀ n, 0 ≤ g n) (hX : ∀ n, 0 < X n) (hX' : ∀ n, 0 < X' n)
    (eX : ∀ n, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹)
    (eX' : ∀ n, (X' n)⁻¹ = g n + (ρ n + X' (n + 1))⁻¹) (hs : ¬ Summable g) : X 0 = X' 0 := by
  have h1 := nonpos_of_mul_sum_range_le_of_not_summable hg hs
    fun N => (seriesParallel_inv_sub_inv_bound hρ hg hX hX' eX eX' N).2
  have h2 := nonpos_of_mul_sum_range_le_of_not_summable hg hs
    fun N => (seriesParallel_inv_sub_inv_bound hρ hg hX' hX eX' eX N).2
  linarith

end Solutions
