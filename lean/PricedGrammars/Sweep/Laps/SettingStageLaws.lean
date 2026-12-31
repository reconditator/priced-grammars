/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.Sweep.Laps.PacedGreedySearch

/-!
# Stage settings and stage laws from a paced greedy search, stage by stage

A run draws in stages along a clock `N : ℕ → ℕ` (stage `j` ends at the checkpoint `N (j + 1)`).
At every stage a search (`StageSearch.SearchInput.search`) picks a setting from a space `S`:
stage `j`'s search starts from the setting installed at stage `j − 1` (from an initial setting at
stage `0`), and its data — candidate steps, readings, cost — are built by the caller from the
stage index, the clock and the outcomes of the earlier stages. The stage law is the law of the
installed setting under a map `law : S → ProbabilityMeasure T`. This file defines the stage
outcomes, settings and laws by recursion over the stages and proves that they are a function of
the inputs alone, and of the clock only up to the checkpoint that ends the stage.

## Main definitions

* `StageSearch.stageStart` — the start of a stage's search: the last installed setting of the
  history, or the initial setting when the history is empty.
* `StageSearch.stageHistory` — the outcomes of stages `0, …, j − 1`, built stage by stage.
* `StageSearch.stageOutcome`, `StageSearch.stageSetting`, `StageSearch.stageLaws` — stage `j`'s
  search outcome, its installed setting, and the law of that setting.
* `StageSearch.ReadsClockUpTo` — the stage data read the clock only up to the checkpoint ending
  the stage.

## Main results

* `StageSearch.stageOutcome_eq` — stage `j`'s outcome is the search on the data built from the
  earlier outcomes, started at the previous stage's installed setting.
* `StageSearch.stageStart_stageHistory_zero`, `StageSearch.stageStart_stageHistory_succ` — stage
  `0` starts at the initial setting, stage `j + 1` at stage `j`'s installed setting.
* `StageSearch.stageHistory_succ`, `StageSearch.length_stageHistory` — the history of stage
  `j + 1` is that of stage `j` followed by stage `j`'s outcome, and the history of stage `j` has
  length `j`.
* `StageSearch.stageOutcome_congr_clock`, `StageSearch.stageLaws_congr_clock` — when the stage
  data read the clock only up to the checkpoint ending each stage (`ReadsClockUpTo`), two clocks
  that agree up to `N (j + 1)` give the same outcomes and laws at every stage up to `j`.
* `StageSearch.stageSetting_eq_initial_of_steps_nil` — when the initial setting offers no
  candidate step at any stage, every stage installs it.

## Modeling decisions

* **Statelessness by construction.** `stageLaws init mode stepCap N inputs law` is a function of
  its arguments: the initial setting, the search mode (budget and node cap), the step cap, the
  clock, the stage data and the law map. No draw enters: the run's law is then
  `StageClock.sweepMeasure N (stageLaws …)`, whose draws are indexed by count alone, so the
  number of draws a caller requests in one call does not enter either (nothing to add here).
* **What the stage data may read.** `inputs j N H` is the search data of stage `j`, given the
  clock `N` and the list `H` of earlier outcomes (installed setting, `met`, every setting read).
  The whole outcomes are passed, so a reading built on everything an earlier stage read (a
  cumulative set of heavy derivations, for instance) is expressible. That the data read the clock
  only up to `N (j + 1)` is the hypothesis `ReadsClockUpTo`, not built in: draw counts of earlier
  stages computed from the clock satisfy it at checkpoints that only increase, a fact not proved
  here.
* **The clock is any `ℕ → ℕ`.** Checkpoints with slack (`StageClock.IsSlackCheckpoints`) are
  what a caller supplies; no statement here needs them.
* **The law map is an input.** `law : S → ProbabilityMeasure T` names the law of each setting;
  the object installed at a stage is the setting, and a caller whose laws are draw laws draws
  from them; the door share vector pricing such a law is not formed, and no row is installed.
* **One mode per run.** The budget, the node cap and the step cap are the same at every stage.

## Scope

Definitions, unfolding lemmas, the start of every stage, the dependence on the clock prefix and
the case with no candidate step. Nothing here instantiates the settings, the readings or the law
map, proves that any stage meets its budget, or proves that the stage laws are proper laws of a
grammar; those are the caller's. The pause-and-resume and parallel-worker readings of
statelessness are consequences of the run's law being indexed by the draw count, not separate
theorems here.

## Tags

stage law, stateless sweep, greedy search, checkpoints
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace StageSearch

variable {S : Type*}

/-- **The start of a stage's search**: the installed setting of the last outcome of the history,
or the initial setting when the history is empty. -/
def stageStart (init : S) (H : List (SearchOutcome S)) : S :=
  (H.getLast?.map SearchOutcome.installed).getD init

/-- **The history of stage `j`**: the outcomes of stages `0, …, j − 1`, each stage's search run
on the data `inputs i N H` built from the clock and the outcomes before it, started at
`stageStart init H`. -/
noncomputable def stageHistory (init : S) (mode : SearchMode) (stepCap : ℕ) (N : ℕ → ℕ)
    (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S) :
    ℕ → List (SearchOutcome S)
  | 0 => []
  | j + 1 =>
    stageHistory init mode stepCap N inputs j ++
      [(inputs j N (stageHistory init mode stepCap N inputs j)).search mode stepCap
        (stageStart init (stageHistory init mode stepCap N inputs j))]

/-- **The outcome of stage `j`**: the search on `inputs j N H` from `stageStart init H`, `H` the
history of stage `j`. -/
noncomputable def stageOutcome (init : S) (mode : SearchMode) (stepCap : ℕ) (N : ℕ → ℕ)
    (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S) (j : ℕ) :
    SearchOutcome S :=
  (inputs j N (stageHistory init mode stepCap N inputs j)).search mode stepCap
    (stageStart init (stageHistory init mode stepCap N inputs j))

/-- **The setting of stage `j`**: the installed setting of its search. -/
noncomputable def stageSetting (init : S) (mode : SearchMode) (stepCap : ℕ) (N : ℕ → ℕ)
    (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S) (j : ℕ) : S :=
  (stageOutcome init mode stepCap N inputs j).installed

/-- **The stage laws**: the law of each stage's installed setting under the law map. -/
noncomputable def stageLaws {T : Type*} [MeasurableSpace T] (init : S) (mode : SearchMode)
    (stepCap : ℕ) (N : ℕ → ℕ)
    (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S)
    (law : S → ProbabilityMeasure T) (j : ℕ) : ProbabilityMeasure T :=
  law (stageSetting init mode stepCap N inputs j)

/-- **The stage data read the clock only up to the end of the stage**: the data of stage `j`
are the same at two clocks agreeing at `0, …, j + 1`. -/
def ReadsClockUpTo (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S) : Prop :=
  ∀ j (N N' : ℕ → ℕ) H, (∀ i ≤ j + 1, N i = N' i) → inputs j N H = inputs j N' H

variable (init : S) (mode : SearchMode) (stepCap : ℕ) (N : ℕ → ℕ)
  (inputs : ℕ → (ℕ → ℕ) → List (SearchOutcome S) → SearchInput S)

/-- **The history grows by one outcome**: the history of stage `j + 1` is the history of stage `j`
followed by the outcome of stage `j`. -/
lemma stageHistory_succ (j : ℕ) :
    stageHistory init mode stepCap N inputs (j + 1) =
      stageHistory init mode stepCap N inputs j ++ [stageOutcome init mode stepCap N inputs j] :=
  rfl

/-- **The recursion**: stage `j`'s outcome is the search on the data built from its history,
started at the previous stage's installed setting (the initial setting at stage `0`). -/
lemma stageOutcome_eq (j : ℕ) :
    stageOutcome init mode stepCap N inputs j =
      (inputs j N (stageHistory init mode stepCap N inputs j)).search mode stepCap
        (stageStart init (stageHistory init mode stepCap N inputs j)) :=
  rfl

lemma stageLaws_eq {T : Type*} [MeasurableSpace T] (law : S → ProbabilityMeasure T) (j : ℕ) :
    stageLaws init mode stepCap N inputs law j =
      law (stageOutcome init mode stepCap N inputs j).installed :=
  rfl

/-- **One outcome per earlier stage**: the history of stage `j` has length `j`. -/
@[simp]
lemma length_stageHistory (j : ℕ) : (stageHistory init mode stepCap N inputs j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [stageHistory_succ, ih]

/-- **Stage `0` starts at the initial setting.** -/
@[simp]
lemma stageStart_stageHistory_zero :
    stageStart init (stageHistory init mode stepCap N inputs 0) = init :=
  rfl

/-- **Stage `j + 1` starts at stage `j`'s installed setting.** -/
lemma stageStart_stageHistory_succ (j : ℕ) :
    stageStart init (stageHistory init mode stepCap N inputs (j + 1)) =
      stageSetting init mode stepCap N inputs j := by
  simp [stageStart, stageHistory_succ, stageSetting]

/-- **The stage outcomes read the clock only up to the end of the stage**: when the stage data
read the clock only up to the checkpoint ending each stage, two clocks that agree at
`0, …, j + 1` give the same outcome at stage `j`. -/
theorem stageOutcome_congr_clock {inputs} (hread : ReadsClockUpTo inputs) {N N' : ℕ → ℕ} {j : ℕ}
    (hN : ∀ i ≤ j + 1, N i = N' i) :
    stageOutcome init mode stepCap N inputs j = stageOutcome init mode stepCap N' inputs j := by
  have hH : ∀ k ≤ j, stageHistory init mode stepCap N inputs k =
      stageHistory init mode stepCap N' inputs k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ j := Nat.le_of_succ_le hk
      rw [stageHistory_succ, stageHistory_succ, stageOutcome_eq, stageOutcome_eq, ih hk',
        hread k N N' _ fun i hi => hN i (by omega)]
  rw [stageOutcome_eq, stageOutcome_eq, hH j le_rfl, hread j N N' _ hN]

/-- **Statelessness of the stage laws**: when the stage data read the clock only up to the
checkpoint ending each stage, the law of stage `j` is the same at two clocks that agree at
`0, …, j + 1`; it is a function of the initial setting, the mode, the step cap, the stage data, the
law map and the clock up to `N (j + 1)`. -/
theorem stageLaws_congr_clock {inputs} (hread : ReadsClockUpTo inputs) {T : Type*}
    [MeasurableSpace T] (law : S → ProbabilityMeasure T) {N N' : ℕ → ℕ} {j : ℕ}
    (hN : ∀ i ≤ j + 1, N i = N' i) :
    stageLaws init mode stepCap N inputs law j = stageLaws init mode stepCap N' inputs law j := by
  rw [stageLaws_eq, stageLaws_eq, stageOutcome_congr_clock init mode stepCap hread hN]

/-- **No candidate step from the initial setting**: when it offers no step at any stage, every
stage installs the initial setting. -/
theorem stageSetting_eq_initial_of_steps_nil
    (hnil : ∀ j N H, (inputs j N H).steps init = []) (j : ℕ) :
    stageSetting init mode stepCap N inputs j = init := by
  induction j with
  | zero =>
    simp [stageSetting, stageOutcome_eq, SearchInput.search_of_steps_nil _ _ _ (hnil _ _ _)]
  | succ j ih =>
    rw [stageSetting, stageOutcome_eq, stageStart_stageHistory_succ, ih,
      SearchInput.search_of_steps_nil _ _ _ (hnil _ _ _)]

end StageSearch

end PricedGrammars
