/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Sweep.StageCheckpoints

/-!
# Every stage draws at least twice

At checkpoints with slack `σ` (`N_0 ≥ 1`, `e·N_j ≤ N_{j+1} ≤ e·N_j + σ`), stage `0` takes the draws
below `N 1` and stage `k + 1` the draws in `[N (k + 1), N (k + 2))`. This file shows that every
stage `j` has at least two draws among the first `N (j + 1)` draws: `N 1 ≥ e·N 0 ≥ e > 2`, and
`N (k + 2) − N (k + 1) ≥ (e − 1)·N (k + 1) ≥ (e − 1)·e > 2`.

## Main results

* `StageClock.IsSlackCheckpoints.two_le_stageDrawCount` — `2 ≤ stageDrawCount N (N (j + 1)) j`.
* `StageClock.IsSlackCheckpoints.stageDrawCount_pos` — the same count is positive.

## Modeling decisions

* The count is the `StageClock.stageDrawCount` at the stage's end `N (j + 1)`, the
  number of draws of a stage that every per-stage quantity (the expected repeats per draw of the
  stage, the coincidence probabilities) divides by or reads through `m − 1`.

## Scope

A deterministic count bound on checkpoints with slack; no law or draw appears.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

checkpoints, stage, draw count
-/

@[expose] public section

namespace PricedGrammars

namespace StageClock

namespace IsSlackCheckpoints

variable {N : ℕ → ℕ} {σ : ℝ}

/-- **Every stage draws at least twice** among the draws up to its end, on checkpoints with
slack: stage `0` has `N 1 ≥ 3` draws and stage `k + 1` has `N (k + 2) − N (k + 1) ≥ (e − 1)·3`
draws. -/
theorem two_le_stageDrawCount (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    2 ≤ stageDrawCount N (N (j + 1)) j := by
  cases j with
  | zero =>
    rw [hN.stageDrawCount_zero le_rfl]
    exact le_trans (by norm_num) (hN.three_le_succ 0)
  | succ k =>
    rw [hN.stageDrawCount_succ le_rfl]
    have h := hN.exp_mul_le (k + 1)
    have h3 : (3 : ℝ) ≤ N (k + 1) := by exact_mod_cast hN.three_le_succ k
    have hlt : N (k + 1) ≤ N (k + 2) := hN.le_succ (k + 1)
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsub : ((N (k + 2) - N (k + 1) : ℕ) : ℝ) = (N (k + 2) : ℝ) - N (k + 1) := by
      push_cast [hlt]; ring
    have h2 : (1 : ℝ) < ((N (k + 2) - N (k + 1) : ℕ) : ℝ) := by
      rw [hsub]; nlinarith
    have h4 : 1 < N (k + 2) - N (k + 1) := by exact_mod_cast h2
    omega

/-- Every stage has a draw among the draws up to its end, on checkpoints with slack. -/
lemma stageDrawCount_pos (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    0 < stageDrawCount N (N (j + 1)) j :=
  lt_of_lt_of_le (by norm_num) (hN.two_le_stageDrawCount j)

end IsSlackCheckpoints

end StageClock

end PricedGrammars
