/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageClock
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Growth of checkpoints with slack

Checkpoints with slack `σ` satisfy `N_0 ≥ 1` and `e·N_j ≤ N_{j+1} ≤ e·N_j + σ`. This file derives
the growth facts every stage-by-stage argument reads: the checkpoints increase strictly and grow at
least like `e^j·N_0`; the certified length `M_j = ⌈e·N_j⌉ − N_j` is at least `(e − 1)·N_j`, hence
at least `2`, and tends to infinity; the draws of index `N_j ≤ i < N_{j+1}` all belong to stage
`j`; the certified block `N_j ≤ i < N_j + M_j` ends at or before `N_{j+1}`; and the checkpoint two
stages later is at most a constant multiple of `M_j`.

## Main results

* `StageClock.IsSlackCheckpoints.monotone`, `.lt_succ`, `.one_le` — strict growth, `N_j ≥ 1`.
* `StageClock.IsSlackCheckpoints.strictMono`, `.le_succ` — the checkpoints increase.
* `StageClock.IsSlackCheckpoints.exp_mul_le_apply`, `.two_pow_le` — `e^j·N_0 ≤ N_j`,
  `2^j ≤ N_j`.
* `StageClock.IsSlackCheckpoints.sub_one_mul_le_certifiedLength` — `(e − 1)·N_j ≤ M_j`.
* `StageClock.IsSlackCheckpoints.le_certifiedLength`, `.two_le_certifiedLength`,
  `.two_pow_le_certifiedLength`, `.tendsto_certifiedLength` — `N_j ≤ M_j`, `2 ≤ M_j`,
  `2^j ≤ M_j` and `M_j → ∞`.
* `StageClock.IsSlackCheckpoints.add_certifiedLength` — `N_j + M_j = ⌈e·N_j⌉`.
* `StageClock.IsSlackCheckpoints.add_certifiedLength_le` — `N_j + M_j ≤ N_{j+1}`.
* `StageClock.IsSlackCheckpoints.stageOf_eq` — the stage of a draw between two checkpoints.
* `StageClock.IsSlackCheckpoints.le_mul_certifiedLength` — `N_{j+2} ≤ K·M_j` with a constant
  `K` depending on the slack only.
* `StageClock.IsSlackCheckpoints.exists_between` — every late index lies between two late
  consecutive checkpoints.

## Modeling decisions

* Every statement is about an arbitrary sequence of checkpoints with slack; nothing is specific to
  the rounded, geometric or batch checkpoints.
* The constant of `le_mul_certifiedLength` is explicit: `(e² + (e + 1)·σ) / (e − 1)`.

## Scope

Deterministic growth facts only. No law, draw or count appears here.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).
-/

@[expose] public section

open Filter

namespace PricedGrammars

namespace StageClock

namespace IsSlackCheckpoints

variable {N : ℕ → ℕ} {σ : ℝ}

/-- Each checkpoint is at most the next one, for checkpoints with slack. -/
lemma le_succ (hN : IsSlackCheckpoints N σ) (j : ℕ) : N j ≤ N (j + 1) := by
  have h := hN.exp_mul_le j
  have h1 : (N j : ℝ) ≤ Real.exp 1 * N j :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_lt_exp_iff.2 one_pos).le
  exact_mod_cast h1.trans h

/-- Checkpoints with slack are monotone. -/
lemma monotone (hN : IsSlackCheckpoints N σ) : Monotone N :=
  monotone_nat_of_le_succ hN.le_succ

/-- Every checkpoint is at least one draw. -/
lemma one_le (hN : IsSlackCheckpoints N σ) (j : ℕ) : 1 ≤ N j :=
  hN.one_le_start.trans (hN.monotone (Nat.zero_le j))

/-- Checkpoints with slack increase strictly. -/
lemma lt_succ (hN : IsSlackCheckpoints N σ) (j : ℕ) : N j < N (j + 1) := by
  have h := hN.exp_mul_le j
  have hpos : (0 : ℝ) < N j := by exact_mod_cast hN.one_le j
  have h1 : (N j : ℝ) < Real.exp 1 * N j :=
    lt_mul_of_one_lt_left hpos (Real.one_lt_exp_iff.2 one_pos)
  exact_mod_cast h1.trans_le h

/-- **Exponential growth**: `e^j·N_0 ≤ N_j`, on checkpoints with slack. -/
lemma exp_mul_le_apply (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    Real.exp j * N 0 ≤ N j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hN.exp_mul_le j
    calc Real.exp ((j + 1 : ℕ) : ℝ) * N 0 = Real.exp 1 * (Real.exp j * N 0) := by
          rw [Nat.cast_succ, Real.exp_add]; ring
      _ ≤ Real.exp 1 * N j := mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le
      _ ≤ N (j + 1) := h

/-- The checkpoint is at most the ceiling of `e` times itself. -/
lemma le_ceil (j : ℕ) : N j ≤ ⌈Real.exp 1 * (N j : ℝ)⌉₊ := by
  have h1 : (N j : ℝ) ≤ Real.exp 1 * N j :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_lt_exp_iff.2 one_pos).le
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- The certified block of stage `j` ends at `⌈e·N_j⌉`: `N_j + M_j = ⌈e·N_j⌉`, `M_j` the certified
length. -/
lemma add_certifiedLength (j : ℕ) : N j + certifiedLength N j = ⌈Real.exp 1 * (N j : ℝ)⌉₊ := by
  rw [certifiedLength_eq]
  exact Nat.add_sub_of_le (le_ceil (N := N) j)

/-- **The certified block fits in its stage**: `N_j + M_j ≤ N_{j+1}`, `M_j` the certified length of
stage `j`, on checkpoints with slack. -/
lemma add_certifiedLength_le (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    N j + certifiedLength N j ≤ N (j + 1) := by
  rw [add_certifiedLength]
  exact Nat.ceil_le.2 (hN.exp_mul_le j)

/-- **The certified length is at least `(e − 1)·N_j`.** -/
lemma sub_one_mul_le_certifiedLength (j : ℕ) :
    (Real.exp 1 - 1) * N j ≤ certifiedLength N j := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (add_certifiedLength (N := N) j)
  simp only [Nat.cast_add] at h
  have hc := Nat.le_ceil (Real.exp 1 * (N j : ℝ))
  linarith

/-- **The certified length is at least two**, on checkpoints with slack. -/
lemma two_le_certifiedLength (hN : IsSlackCheckpoints N σ) (j : ℕ) : 2 ≤ certifiedLength N j := by
  have h := sub_one_mul_le_certifiedLength (N := N) j
  have h1 : (1 : ℝ) ≤ N j := by exact_mod_cast hN.one_le j
  have he := Real.exp_one_gt_two
  have hgt : (1 : ℝ) < certifiedLength N j := by nlinarith
  have : 1 < certifiedLength N j := by exact_mod_cast hgt
  omega

/-- Checkpoints with slack are strictly monotone. -/
lemma strictMono (hN : IsSlackCheckpoints N σ) : StrictMono N :=
  strictMono_nat_of_lt_succ hN.lt_succ

/-- The certified length is at least the checkpoint. -/
lemma le_certifiedLength (j : ℕ) : N j ≤ certifiedLength N j := by
  have h := sub_one_mul_le_certifiedLength (N := N) j
  have he := Real.exp_one_gt_two
  have h0 : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
  have : (N j : ℝ) ≤ certifiedLength N j := by nlinarith
  exact_mod_cast this

/-- **The certified length tends to infinity** along the stages, on checkpoints with slack. -/
lemma tendsto_certifiedLength (hN : IsSlackCheckpoints N σ) :
    Tendsto (certifiedLength N) atTop atTop :=
  tendsto_atTop_mono (fun j => (hN.strictMono.id_le j).trans (le_certifiedLength (N := N) j))
    tendsto_id

/-- **Doubling**: `2^j ≤ N_j`, on checkpoints with slack. -/
lemma two_pow_le (hN : IsSlackCheckpoints N σ) (j : ℕ) : 2 ^ j ≤ N j := by
  induction j with
  | zero => simpa using hN.one_le_start
  | succ j ih =>
    have h := hN.exp_mul_le j
    have h2 : (2 : ℝ) * N j ≤ N (j + 1) := by
      nlinarith [Real.exp_one_gt_two, (Nat.cast_nonneg (N j) : (0 : ℝ) ≤ N j)]
    have h2' : 2 * N j ≤ N (j + 1) := by exact_mod_cast h2
    rw [pow_succ]
    omega

/-- **Doubling of the certified length**: `2^j ≤ M_j`, `M_j` the certified length of stage `j`, on
checkpoints with slack. -/
lemma two_pow_le_certifiedLength (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    2 ^ j ≤ certifiedLength N j :=
  (hN.two_pow_le j).trans (le_certifiedLength j)

/-- **The stage of a draw between two checkpoints**: on checkpoints with slack, `N_j ≤ i < N_{j+1}`
gives the draw of index `i` the stage `j`. -/
lemma stageOf_eq (hN : IsSlackCheckpoints N σ) {i j : ℕ} (hi : N j ≤ i) (hi' : i < N (j + 1)) :
    stageOf N i = j := by
  rw [StageClock.stageOf_eq]
  refine le_antisymm (Nat.sInf_le hi') (le_csInf ⟨j, hi'⟩ fun k hk => ?_)
  by_contra hlt
  push Not at hlt
  have := hN.monotone (Nat.succ_le_of_lt hlt)
  exact absurd (hk.trans_le this) (not_lt.2 hi)

/-- **Two stages later, at most a constant multiple of the certified length**:
`N_{j+2} ≤ ((e² + (e + 1)·σ) / (e − 1))·M_j`, `M_j` the certified length of stage `j`, on
checkpoints with slack `σ`. -/
lemma le_mul_certifiedLength (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    (N (j + 2) : ℝ) ≤
      (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) / (Real.exp 1 - 1) * certifiedLength N j := by
  have h1 := hN.le_exp_mul_add j
  have h2 := hN.le_exp_mul_add (j + 1)
  have hM := sub_one_mul_le_certifiedLength (N := N) j
  have hNj : (1 : ℝ) ≤ N j := by exact_mod_cast hN.one_le j
  have hσ := hN.one_le_slack
  have he : 0 < Real.exp 1 - 1 := by linarith [(Real.one_lt_exp_iff.2 one_pos)]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  have hstep : (N (j + 2) : ℝ) ≤ (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) * N j := by
    have : (N (j + 2) : ℝ) ≤ Real.exp 1 * (Real.exp 1 * N j + σ) + σ := by
      calc (N (j + 2) : ℝ) ≤ Real.exp 1 * N (j + 1) + σ := h2
        _ ≤ Real.exp 1 * (Real.exp 1 * N j + σ) + σ := by gcongr
    have hextra : 0 ≤ (Real.exp 1 + 1) * σ * ((N j : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hK : 0 ≤ Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ := by positivity
  calc (N (j + 2) : ℝ) * (Real.exp 1 - 1)
      ≤ (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) * N j * (Real.exp 1 - 1) :=
        mul_le_mul_of_nonneg_right hstep he.le
    _ = (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) * ((Real.exp 1 - 1) * N j) := by ring
    _ ≤ (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) * certifiedLength N j :=
        mul_le_mul_of_nonneg_left hM hK

/-- **Every late index lies between two late consecutive checkpoints**: on checkpoints with slack,
if `N_{j₀+1} ≤ n` there is `j ≥ j₀` with `N_{j+1} ≤ n < N_{j+2}`. -/
lemma exists_between (hN : IsSlackCheckpoints N σ) {j₀ n : ℕ} (hn : N (j₀ + 1) ≤ n) :
    ∃ j, j₀ ≤ j ∧ N (j + 1) ≤ n ∧ n < N (j + 2) := by
  have hex : ∃ k, n < N k :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hN.strictMono.id_le _)⟩
  classical
  set k := Nat.find hex with hk
  have hkspec : n < N k := Nat.find_spec hex
  have hkmin : ∀ m < k, ¬ n < N m := fun m hm => Nat.find_min hex hm
  have hk2 : j₀ + 2 ≤ k := by
    by_contra h
    push Not at h
    exact absurd (hkspec.trans_le (hN.monotone (Nat.lt_succ_iff.1 h))) (not_lt.2 hn)
  refine ⟨k - 2, by omega, ?_, ?_⟩
  · have := hkmin (k - 2 + 1) (by omega)
    exact not_lt.1 this
  · rwa [show k - 2 + 2 = k by omega]

end IsSlackCheckpoints

end StageClock

end PricedGrammars
