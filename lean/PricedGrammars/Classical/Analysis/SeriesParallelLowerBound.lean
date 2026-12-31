/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Classical.Analysis.SeriesParallelRecurrence
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The series–parallel recurrence: solutions on a window and a lower bound on the gap

A positive real sequence `X` solves the *series–parallel recurrence* on the window `n < N`, with
series resistances `ρ n ≥ 0` and shunt conductances `g n ≥ 0`, when
`(X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹` for every `n < N`. Any positive tail `t` can be continued
backwards to such a solution that equals `t` from `N` on, and the continuation lies below (above)
`t` when `t` is a supersolution (subsolution) of the recurrence. For two solutions on the window,
the gap at the root is the cross term at depth `N`:
`(X 0)⁻¹ − (X' 0)⁻¹ = I N·I' N·(X' N − X N)`, with `I`, `I'` the currents at root voltage `1`.
Bounding the current of `X` from below through a bound `a` on the resistance it sees, and the
voltage of `X'` from below through a bound `b` on its conductance, gives a lower bound on the gap
with the factor `exp(−(a·Σ_{n<N} g n + b·Σ_{n<N} ρ n))/a`.

## Main results

* `seriesParallel_exists_eq_tail` — a positive tail `t` continues backwards to a positive solution
  on the window `n < N` equal to `t` from `N` on; below `t` when `t` is a supersolution, above `t`
  when it is a subsolution.
* `seriesParallel_inv_sub_inv_eq_current_mul` — for two positive solutions on the window, the
  gap of the inverses at the root equals `I N·I' N·(X' N − X N)`.
* `seriesParallelCurrent_ge` — the current at depth `N` is at least
  `(X 0)⁻¹·exp(−a·Σ_{n<N} g n)` when `ρ n + X (n + 1) ≤ a` on the window.
* `seriesParallelCurrent_mul_ge` — the voltage `I N·X N` is at least `exp(−b·Σ_{n<N} ρ n)` when
  `1 ≤ b·X (n + 1)` on the window (no recurrence needed).
* `tsum_nat_add_eq_add_tsum` — a tail `Σ_j f (j + n)` of a summable real sequence is
  `f n + Σ_j f (j + (n + 1))`.
* `seriesParallel_inv_sub_inv_ge` — the lower bound on the gap at the root:
  `exp(−(a·Σ g + b·Σ ρ))/a·(1 − X N/X' N) ≤ (X 0)⁻¹ − (X' 0)⁻¹`, when `X 0 ≤ a`,
  `ρ n + X (n + 1) ≤ a` and `1 ≤ b·X' (n + 1)` on the window and `X N ≤ X' N`.

## Modeling decisions

* Everything is a real sequence indexed by `ℕ`, as in
  `PricedGrammars.Classical.Analysis.SeriesParallelRecurrence`, whose current
  `seriesParallelCurrent` is used unchanged; positivity is asked of the solutions at every index,
  the recurrence only on the window.
* A supersolution `t` is written `(t n)⁻¹ ≤ g n + (ρ n + t (n + 1))⁻¹` (the step of `t (n + 1)` is
  at most `t n`), a subsolution with the inequality reversed.

## Scope

* The bounds are finite-depth statements; no limit `N → ∞` is taken here, and nothing is said about
  a solution on all of `ℕ` (the window's continuation is a solution only below `N`).
* The lower bound needs the three bounds `a`, `b` and `X N ≤ X' N` as hypotheses; it is not
  claimed without them.

## Tags

recurrence, continued fraction, resistance, conductance, cross term, lower bound
-/

@[expose] public section

noncomputable section

open Finset

/-- **Backward continuation of a tail**: a positive tail `t` continues backwards to a positive
solution `X` of the series–parallel recurrence on the window `n < N` with `X n = t n` for `n ≥ N`;
`X ≤ t` when `t` is a supersolution and `t ≤ X` when `t` is a subsolution. Here the series
resistances `ρ n` and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_exists_eq_tail {ρ g t : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hg : ∀ n, 0 ≤ g n)
    (ht : ∀ n, 0 < t n) (N : ℕ) :
    ∃ X : ℕ → ℝ, (∀ n, 0 < X n) ∧ (∀ n, N ≤ n → X n = t n) ∧
      (∀ n < N, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹) ∧
      ((∀ n, (t n)⁻¹ ≤ g n + (ρ n + t (n + 1))⁻¹) → ∀ n, X n ≤ t n) ∧
      ((∀ n, g n + (ρ n + t (n + 1))⁻¹ ≤ (t n)⁻¹) → ∀ n, t n ≤ X n) := by
  induction N generalizing ρ g t with
  | zero =>
    exact ⟨t, ht, fun _ _ => rfl, fun n h => absurd h (Nat.not_lt_zero n), fun _ _ => le_rfl,
      fun _ _ => le_rfl⟩
  | succ N ih =>
    obtain ⟨Y, hY, hYt, hYr, hYs, hYu⟩ := ih (ρ := fun n => ρ (n + 1)) (g := fun n => g (n + 1))
      (t := fun n => t (n + 1)) (fun n => hρ _) (fun n => hg _) (fun n => ht _)
    have hD : 0 < g 0 + (ρ 0 + Y 0)⁻¹ := add_pos_of_nonneg_of_pos (hg 0)
      (inv_pos.mpr (add_pos_of_nonneg_of_pos (hρ 0) (hY 0)))
    refine ⟨fun n => match n with | 0 => (g 0 + (ρ 0 + Y 0)⁻¹)⁻¹ | n + 1 => Y n, ?_, ?_, ?_, ?_,
      ?_⟩
    · rintro (_ | n)
      · exact inv_pos.mpr hD
      · exact hY n
    · rintro (_ | n) hn
      · omega
      · exact hYt n (by omega)
    · rintro (_ | n) hn
      · simp only [inv_inv]
      · exact hYr n (by omega)
    · intro hs
      have hY1 := hYs (fun n => hs (n + 1)) 0
      rintro (_ | n)
      · change (g 0 + (ρ 0 + Y 0)⁻¹)⁻¹ ≤ t 0
        rw [inv_le_comm₀ hD (ht 0)]
        refine (hs 0).trans (add_le_add le_rfl ?_)
        exact inv_anti₀ (add_pos_of_nonneg_of_pos (hρ 0) (hY 0)) (by simpa using hY1)
      · exact hYs (fun n => hs (n + 1)) n
    · intro hs
      have hY1 := hYu (fun n => hs (n + 1)) 0
      rintro (_ | n)
      · change t 0 ≤ (g 0 + (ρ 0 + Y 0)⁻¹)⁻¹
        rw [le_inv_comm₀ (ht 0) hD]
        refine le_trans (add_le_add le_rfl ?_) (hs 0)
        exact inv_anti₀ (add_pos_of_nonneg_of_pos (hρ 0) (ht 1)) (by simpa using hY1)
      · exact hYu (fun n => hs (n + 1)) n

/-- **A tail of a summable real sequence splits off its first term**:
`Σ_{j} f (j + n) = f n + Σ_{j} f (j + (n + 1))`. -/
theorem tsum_nat_add_eq_add_tsum {f : ℕ → ℝ} (hf : Summable f) (n : ℕ) :
    ∑' j, f (j + n) = f n + ∑' j, f (j + (n + 1)) := by
  rw [((summable_nat_add_iff n).mpr hf).tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  exact tsum_congr fun j => by rw [add_right_comm, add_assoc]

section Window

variable {ρ g X X' : ℕ → ℝ} {N : ℕ}

/-- **The gap at the root is the cross term at depth `N`**: for two positive solutions of the
series–parallel recurrence on the window `n < N`, `(X 0)⁻¹ − (X' 0)⁻¹ = I N·I' N·(X' N − X N)` with
`I`, `I'` their currents at root voltage `1`. Here the series resistances `ρ n` are nonnegative. -/
theorem seriesParallel_inv_sub_inv_eq_current_mul (hρ : ∀ n, 0 ≤ ρ n) (hX : ∀ n, 0 < X n)
    (hX' : ∀ n, 0 < X' n) (eX : ∀ n < N, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹)
    (eX' : ∀ n < N, (X' n)⁻¹ = g n + (ρ n + X' (n + 1))⁻¹) :
    (X 0)⁻¹ - (X' 0)⁻¹ =
      seriesParallelCurrent ρ X N * seriesParallelCurrent ρ X' N * (X' N - X N) := by
  suffices h : ∀ n ≤ N, (X 0)⁻¹ - (X' 0)⁻¹ =
      seriesParallelCurrent ρ X n * seriesParallelCurrent ρ X' n * (X' n - X n) from h N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := (hX 0).ne'
    have h0' := (hX' 0).ne'
    simp only [seriesParallelCurrent]
    field_simp
  | succ n ih =>
    intro hn
    have hlt : n < N := by omega
    rw [ih (by omega)]
    have ha : 0 < ρ n + X (n + 1) := add_pos_of_nonneg_of_pos (hρ n) (hX (n + 1))
    have ha' : 0 < ρ n + X' (n + 1) := add_pos_of_nonneg_of_pos (hρ n) (hX' (n + 1))
    have hxn := (hX n).ne'
    have hxn' := (hX' n).ne'
    have key : X' n - X n = X n * X' n * ((ρ n + X (n + 1))⁻¹ - (ρ n + X' (n + 1))⁻¹) := by
      rw [show (ρ n + X (n + 1))⁻¹ - (ρ n + X' (n + 1))⁻¹ = (X n)⁻¹ - (X' n)⁻¹ by
        rw [eX n hlt, eX' n hlt]; ring]
      field_simp
    rw [key]
    simp only [seriesParallelCurrent]
    field_simp
    ring

/-- **The current at depth `N` from below**: for a positive solution on the window `n < N` with
`ρ n + X (n + 1) ≤ a` there, `I N ≥ (X 0)⁻¹·exp(−a·Σ_{n<N} g n)`. Here the series resistances `ρ n`
and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallelCurrent_ge (hρ : ∀ n, 0 ≤ ρ n) (hg : ∀ n, 0 ≤ g n) (hX : ∀ n, 0 < X n)
    (eX : ∀ n < N, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹) {a : ℝ}
    (ha : ∀ n < N, ρ n + X (n + 1) ≤ a) :
    (X 0)⁻¹ * Real.exp (-(a * ∑ n ∈ range N, g n)) ≤ seriesParallelCurrent ρ X N := by
  have hel : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ (1 + u)⁻¹ := fun u hu => by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  suffices h : ∀ M ≤ N, (X 0)⁻¹ * Real.exp (-(a * ∑ n ∈ range M, g n)) ≤
      seriesParallelCurrent ρ X M from h N le_rfl
  intro M
  induction M with
  | zero => intro _; simp [seriesParallelCurrent]
  | succ M ih =>
    intro hM
    have hlt : M < N := by omega
    have hs : 0 < ρ M + X (M + 1) := add_pos_of_nonneg_of_pos (hρ M) (hX (M + 1))
    have hI := seriesParallelCurrent_pos hρ hX M
    have hstep : seriesParallelCurrent ρ X (M + 1) =
        seriesParallelCurrent ρ X M * (1 + g M * (ρ M + X (M + 1)))⁻¹ := by
      have e := eX M hlt
      have hxm := (hX M).ne'
      have e2 : X M = (ρ M + X (M + 1)) / (1 + g M * (ρ M + X (M + 1))) := by
        have h1 : 0 < 1 + g M * (ρ M + X (M + 1)) := by
          have := mul_nonneg (hg M) hs.le; linarith
        rw [← inv_inv (X M), e, eq_div_iff h1.ne']
        field_simp
        rw [div_eq_one_iff_eq (by linarith)]
        ring
      simp only [seriesParallelCurrent]
      rw [e2]
      field_simp
    have hexp : Real.exp (-(a * g M)) ≤ (1 + g M * (ρ M + X (M + 1)))⁻¹ := by
      refine le_trans ?_ (hel _ (mul_nonneg (hg M) hs.le))
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left (ha M hlt) (hg M)
    rw [hstep, Finset.sum_range_succ, mul_add, neg_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (ih (by omega)) hexp (Real.exp_pos _).le hI.le

/-- **The voltage at depth `N` from below**: for positive `X` with `1 ≤ b·X (n + 1)` on the window
`n < N`, the voltage `I N·X N` at root voltage `1` is at least `exp(−b·Σ_{n<N} ρ n)`. Here the
series resistances `ρ n` are nonnegative. -/
theorem seriesParallelCurrent_mul_ge (hρ : ∀ n, 0 ≤ ρ n) (hX : ∀ n, 0 < X n) {b : ℝ}
    (hb : ∀ n < N, 1 ≤ b * X (n + 1)) :
    Real.exp (-(b * ∑ n ∈ range N, ρ n)) ≤ seriesParallelCurrent ρ X N * X N := by
  have hel : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ (1 + u)⁻¹ := fun u hu => by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  suffices h : ∀ M ≤ N, Real.exp (-(b * ∑ n ∈ range M, ρ n)) ≤
      seriesParallelCurrent ρ X M * X M from h N le_rfl
  intro M
  induction M with
  | zero =>
    intro _
    simp [seriesParallelCurrent, inv_mul_cancel₀ (hX 0).ne']
  | succ M ih =>
    intro hM
    have hlt : M < N := by omega
    have hx1 := hX (M + 1)
    have hs : 0 < ρ M + X (M + 1) := add_pos_of_nonneg_of_pos (hρ M) hx1
    have hV := mul_pos (seriesParallelCurrent_pos hρ hX M) (hX M)
    have hstep : seriesParallelCurrent ρ X (M + 1) * X (M + 1) =
        seriesParallelCurrent ρ X M * X M * (1 + ρ M / X (M + 1))⁻¹ := by
      have e : (1 + ρ M / X (M + 1))⁻¹ = X (M + 1) / (ρ M + X (M + 1)) := by
        field_simp
        rw [div_eq_one_iff_eq (by linarith)]
        ring
      rw [e]
      simp only [seriesParallelCurrent]
      ring
    have hexp : Real.exp (-(b * ρ M)) ≤ (1 + ρ M / X (M + 1))⁻¹ := by
      refine le_trans ?_ (hel _ (div_nonneg (hρ M) hx1.le))
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_iff₀ hx1]
      have := hb M hlt
      have := hρ M
      nlinarith
    rw [hstep, Finset.sum_range_succ, mul_add, neg_add, Real.exp_add]
    exact mul_le_mul (ih (by omega)) hexp (Real.exp_pos _).le hV.le

/-- **A lower bound on the gap at the root**: for two positive solutions of the series–parallel
recurrence on the window `n < N`, with `X 0 ≤ a`, `ρ n + X (n + 1) ≤ a` and `1 ≤ b·X' (n + 1)` on
the window and `X N ≤ X' N`,
`exp(−(a·Σ_{n<N} g n + b·Σ_{n<N} ρ n))/a·(1 − X N/X' N) ≤ (X 0)⁻¹ − (X' 0)⁻¹`. Here the series
resistances `ρ n` and the shunt conductances `g n` are nonnegative. -/
theorem seriesParallel_inv_sub_inv_ge (hρ : ∀ n, 0 ≤ ρ n) (hg : ∀ n, 0 ≤ g n)
    (hX : ∀ n, 0 < X n) (hX' : ∀ n, 0 < X' n)
    (eX : ∀ n < N, (X n)⁻¹ = g n + (ρ n + X (n + 1))⁻¹)
    (eX' : ∀ n < N, (X' n)⁻¹ = g n + (ρ n + X' (n + 1))⁻¹) {a b : ℝ} (ha0 : X 0 ≤ a)
    (ha : ∀ n < N, ρ n + X (n + 1) ≤ a) (hb : ∀ n < N, 1 ≤ b * X' (n + 1))
    (hN : X N ≤ X' N) :
    Real.exp (-(a * ∑ n ∈ range N, g n + b * ∑ n ∈ range N, ρ n)) / a * (1 - X N / X' N) ≤
      (X 0)⁻¹ - (X' 0)⁻¹ := by
  have hapos : 0 < a := (hX 0).trans_le ha0
  have hxN' := hX' N
  have hc : 0 ≤ 1 - X N / X' N := by
    rw [sub_nonneg, div_le_one hxN']; exact hN
  have hI := seriesParallelCurrent_ge hρ hg hX eX ha
  have hV := seriesParallelCurrent_mul_ge hρ hX' hb
  have hIa : a⁻¹ * Real.exp (-(a * ∑ n ∈ range N, g n)) ≤ seriesParallelCurrent ρ X N :=
    le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (hX 0) ha0) (Real.exp_pos _).le) hI
  rw [seriesParallel_inv_sub_inv_eq_current_mul hρ hX hX' eX eX']
  have e : seriesParallelCurrent ρ X N * seriesParallelCurrent ρ X' N * (X' N - X N) =
      seriesParallelCurrent ρ X N * (seriesParallelCurrent ρ X' N * X' N) *
        (1 - X N / X' N) := by
    field_simp
  rw [e, neg_add, Real.exp_add, div_eq_mul_inv]
  have e2 : Real.exp (-(a * ∑ n ∈ range N, g n)) * Real.exp (-(b * ∑ n ∈ range N, ρ n)) *
      a⁻¹ = a⁻¹ * Real.exp (-(a * ∑ n ∈ range N, g n)) *
        Real.exp (-(b * ∑ n ∈ range N, ρ n)) := by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul hIa hV (Real.exp_pos _).le ?_) hc
  exact (seriesParallelCurrent_pos hρ hX N).le

end Window
