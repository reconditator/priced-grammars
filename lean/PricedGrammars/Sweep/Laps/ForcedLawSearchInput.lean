/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.LawExpectedSize
public import PricedGrammars.Skeleton.ComponentDepth
public import PricedGrammars.Skeleton.DownClosureSize
public import PricedGrammars.Sweep.HeavyHeadMeasure
public import PricedGrammars.Sweep.Laps.DecoratedLaw
public import PricedGrammars.Sweep.Laps.SettingStageLaws

/-!
# The greedy search over Laps settings, stage by stage

A setting of a grammar `G` (`Laps.DecoratedSkeleton`: a minimum and a positive width per cyclic
component, and a switch) names a law on the derivations from a start `s`, the forced law
`Laps.DecoratedSkeleton.forcedLaw`. This file instantiates the paced greedy search
(`StageSearch.SearchInput`) over the settings, stage by stage along a clock `N`:

* the *candidate steps* of a setting, in a fixed tie order: for every cyclic component reachable
  from `s`, in a fixed admissible order of the components, the minimum raised by `1, 2, 4, …` up to
  `max (W_C, 2)`, then the width raised by one step (`+1` below `8`, doubling from `8`); last,
  the switch turned on, offered while it is off, the start's component is acyclic and some cyclic
  component is reachable from `s`;
* the *history* of stage `j`: the laws of the settings installed at the earlier stages, each with
  its draws among the first `N (j + 1)` draws (`StageClock.earlierStages`), and the laws each
  earlier stage read;
* the *certifying reading* of a setting: the head-exact reading
  (`Ramp.headExactReading`) of its law against the history, at the cumulative head of
  the earlier stages united with the law's own heavy head at `1/N (j + 1)`
  (`Ramp.stageReadHead`);
* the *steering reading*: the collision measure's reading of the same law against the same
  history, with its *fixed part* the history's coinciding pairs per draw;
* the *cost*: the expected size of a derivation under the law.

## Main definitions

* `Laps.DecoratedSkeleton.unforced` — minimum `0` and width `1` on every component, switch off.
* `Laps.componentList`, `Laps.IsReachedComponent` — the fixed order of the cyclic
  components and reachability of a component from the start.
* `Laps.minimumSteps`, `Laps.widthIncrement`, `DecoratedSkeleton.raiseMinimum`,
  `DecoratedSkeleton.raiseWidth`, `DecoratedSkeleton.switchOn`, `DecoratedSkeleton.componentSteps`,
  `DecoratedSkeleton.candidateSteps` — the candidate steps.
* `Laps.forcedLawMap` — the forced law of every setting as a probability measure.
* `Laps.installedAt`, `Laps.historyLaws`, `Laps.historyReads`,
  `Laps.historyFamily` — the history read off the earlier search outcomes.
* `Laps.stageSearchInput` — the search data of stage `j`.
* `Laps.forcedStageLaws` — the stage laws of the search, from the unforced setting.

## Main results

* `Laps.readsClockUpTo_stageSearchInput` — the stage data read the clock only up to the
  checkpoint ending the stage (`StageSearch.ReadsClockUpTo`), at every law map; hence
  `Laps.forcedStageLaws_congr_clock`: stage `j`'s law is the same at two clocks
  agreeing at `0, …, j + 1`.
* `StageClock.stageOf_congr_clock`, `StageClock.stageDrawCount_congr_clock`,
  `Ramp.cumulativeHead_congr_clock`, `Ramp.stageReadHead_congr_clock` — the
  clock-prefix facts behind it.

## Modeling decisions

* **The law map is an argument.** `stageSearchInput s law` takes any map from settings to
  probability laws on the derivations from `s`; `forcedLawMap` is the forced law, packaged under the
  hypothesis that it is a probability law at every setting (true when the decorated skeleton's rows
  are subcritical, `Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw`; the transfer of
  subcriticality from the caller's law is not proved here). The rows of the decorated skeleton only
  name that law; a generator draws from their draw law, whose door share vector is
  `Laps.DecoratedSkeleton.installedShares`.
* **The component order** is `componentList G`, a fixed choice of an admissible order
  (`Skeleton.IsAdmissibleOrder`: every component after the components strictly below it);
  components incomparable in the condensation appear in that fixed but unspecified order. The
  candidate list is grouped by component, each component's minimum steps (smaller first) before its
  width step; the switch comes last. The list order breaks ties in the search.
* **The step sizes.** The minimum steps are `2^k ≤ max (W_C, 2)`; the width has one step, `+1`
  below `8` and doubling (`+W_C`) from `8`.
* **The history.** At stage `j` with outcomes `H`, stage `i < j` contributes the law of its
  installed setting with `StageClock.stageDrawCount N (N (j + 1)) i` draws, and the stage
  itself draws `stageDrawCount N (N (j + 1)) j`; together these are the first `N (j + 1)` draws
  at every clock (`StageClock.drawCount_extend_earlierStages`). The laws stage `i` read are
  the laws of every setting in its `readList`, so the cumulative head adds the heavy heads of
  every law a stop test read. JUNK VALUE: past the end of `H` the installed setting is the
  unforced one and the read list is empty; along the recursion `H` has exactly `j` entries
  (`StageSearch.length_stageHistory`), so this is never read there.
* **The fixed part** is `collisionMeasure.total F / N (j + 1)`: the expected coinciding pairs
  among the earlier stages' draws (pairs within and across earlier stages) per draw of the run.
  It does not depend on the candidate setting.
* **Readings are exact values.** The certified brackets of an implementation (outward rounding,
  head and walk caps) are not modelled: `read` and `steer` are the exact readings, which every
  certified upper end dominates.

## Scope

Definitions, unfolding and identification lemmas, and the clock-prefix property. Not proved here:
that the forced law is a probability law at every setting (it is an argument), that any stage
meets its budget, that the search's candidate steps raise the readings' falls, any statement on
the costs, or the finiteness of the expected size (`Skeleton.expectedNodeCount` is `0` when
the size is not integrable). The head cap and the walk cap of an implementation are not
modelled; the node cap and the step cap are the search's (`StageSearch.SearchMode`).

## Tags

greedy search, decorated skeleton, forced law, heavy head, collision measure, pace rule
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

/-! ### The clock prefix read by a stage's draw counts and heads -/

namespace StageClock

/-- **The stage of a draw before `N (j + 1)` reads the clock only up to `N (j + 1)`.** -/
theorem stageOf_congr_clock {N N' : ℕ → ℕ} {j x : ℕ} (hN : ∀ i ≤ j + 1, N i = N' i)
    (hx : x < N (j + 1)) : stageOf N x = stageOf N' x := by
  have key : ∀ M M' : ℕ → ℕ, (∀ i ≤ j + 1, M i = M' i) → x < M (j + 1) →
      stageOf M' x ≤ stageOf M x := by
    intro M M' hM hxM
    have hle : stageOf M x ≤ j := stageOf_le_of_lt hxM
    have hmem : x < M (stageOf M x + 1) :=
      Nat.sInf_mem (s := {k : ℕ | x < M (k + 1)}) ⟨j, hxM⟩
    rw [hM _ (by omega)] at hmem
    exact Nat.sInf_le (s := {k : ℕ | x < M' (k + 1)}) hmem
  refine le_antisymm (key N' N (fun i hi => (hN i hi).symm) ?_) (key N N' hN hx)
  rwa [← hN (j + 1) le_rfl]

/-- **The draw counts of the first `N (j + 1)` draws read the clock only up to `N (j + 1)`.** -/
theorem stageDrawCount_congr_clock {N N' : ℕ → ℕ} {j : ℕ} (hN : ∀ i ≤ j + 1, N i = N' i)
    (k : ℕ) : stageDrawCount N (N (j + 1)) k = stageDrawCount N' (N' (j + 1)) k := by
  rw [← hN (j + 1) le_rfl, stageDrawCount_eq, stageDrawCount_eq]
  congr 1
  exact Finset.filter_congr fun x hx => by
    rw [stageOf_congr_clock hN (Finset.mem_range.1 hx)]

end StageClock

namespace Ramp

variable {T : Type*} [MeasurableSpace T] [DecidableEq T]

/-- **The cumulative head before stage `k` reads the clock only up to `N k`.** -/
theorem cumulativeHead_congr_clock (reads : ℕ → Finset (Measure T)) {N N' : ℕ → ℕ} {k : ℕ}
    (hN : ∀ i ≤ k, N i = N' i) : cumulativeHead reads N k = cumulativeHead reads N' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cumulativeHead_succ, cumulativeHead_succ, ih fun i hi => hN i (by omega),
      hN (k + 1) le_rfl]

/-- **The head at which stage `j` reads a law reads the clock only up to `N (j + 1)`.** -/
theorem stageReadHead_congr_clock (reads : ℕ → Finset (Measure T)) {N N' : ℕ → ℕ} {j : ℕ}
    (hN : ∀ i ≤ j + 1, N i = N' i) (Q : Measure T) :
    stageReadHead reads N j Q = stageReadHead reads N' j Q := by
  rw [stageReadHead, stageReadHead, cumulativeHead_congr_clock reads fun i hi => hN i (by omega),
    hN (j + 1) le_rfl]

end Ramp

namespace Laps

open Skeleton Condensation StageSearch

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The unforced setting and the order of the cyclic components -/

/-- **The unforced setting**: minimum `0` and width `1` on every cyclic component, switch off. -/
def DecoratedSkeleton.unforced (G : Skeleton V) : DecoratedSkeleton G where
  minimum _ := 0
  width _ := 1
  width_pos _ := Nat.one_pos
  switch := false

/-- **The cyclic components in a fixed admissible order**: every component listed once, after every
component strictly below it (`Skeleton.IsAdmissibleOrder`); a fixed choice among such
orders. -/
noncomputable def componentList (G : Skeleton V) : List G.CycComponent :=
  (exists_isAdmissibleOrder G).choose

/-- **A cyclic component reachable from the start** `s`: some rule of the component is `s` or
reachable from `s` (`Skeleton.ReachesSet` at the set of the component). -/
def IsReachedComponent (G : Skeleton V) (s : V) (C : G.CycComponent) : Prop :=
  G.ReachesSet s C.1

/-! ### The candidate steps -/

/-- **The minimum steps at width `w`**: the powers of two `1, 2, 4, …` up to `max w 2`. -/
def minimumSteps (w : ℕ) : List ℕ :=
  (List.range (Nat.log 2 (max w 2) + 1)).map (2 ^ ·)

/-- **The width increment at width `W`**: `1` below `8`, and `W` from `8` (the width doubles). -/
def widthIncrement (W : ℕ) : ℕ := if W < 8 then 1 else W

variable {G : Skeleton V}

/-- **The minimum of the component `C` raised by `d`**, everything else unchanged. -/
def DecoratedSkeleton.raiseMinimum (σ : DecoratedSkeleton G) (C : G.CycComponent) (d : ℕ) :
    DecoratedSkeleton G where
  minimum := Function.update σ.minimum C (σ.minimum C + d)
  width := σ.width
  width_pos := σ.width_pos
  switch := σ.switch

/-- **The width of the component `C` raised by `d`**, everything else unchanged. -/
def DecoratedSkeleton.raiseWidth (σ : DecoratedSkeleton G) (C : G.CycComponent) (d : ℕ) :
    DecoratedSkeleton G where
  minimum := σ.minimum
  width := Function.update σ.width C (σ.width C + d)
  width_pos D := by
    rcases eq_or_ne D C with rfl | h
    · rw [Function.update_self]
      exact Nat.add_pos_left (σ.width_pos D) d
    · rw [Function.update_of_ne h]
      exact σ.width_pos D
  switch := σ.switch

/-- **The switch turned on**, the ranges unchanged. -/
def DecoratedSkeleton.switchOn (σ : DecoratedSkeleton G) : DecoratedSkeleton G where
  minimum := σ.minimum
  width := σ.width
  width_pos := σ.width_pos
  switch := true

@[simp]
lemma DecoratedSkeleton.raiseMinimum_minimum_self (σ : DecoratedSkeleton G) (C : G.CycComponent) (d
    : ℕ) :
    (σ.raiseMinimum C d).minimum C = σ.minimum C + d := by
  simp [raiseMinimum]

@[simp]
lemma DecoratedSkeleton.raiseWidth_width_self (σ : DecoratedSkeleton G) (C : G.CycComponent) (d : ℕ)
    :
    (σ.raiseWidth C d).width C = σ.width C + d := by
  simp [raiseWidth]

/-- **The steps on one component**: its minimum raised by each minimum step at its width (smaller
first), then its width raised by its width increment. -/
def DecoratedSkeleton.componentSteps (σ : DecoratedSkeleton G) (C : G.CycComponent) : List
    (DecoratedSkeleton G) :=
  (minimumSteps (σ.width C)).map (σ.raiseMinimum C) ++
    [σ.raiseWidth C (widthIncrement (σ.width C))]

open Classical in
/-- **The candidate steps of a setting** at the start `s`, in the fixed tie order: the steps of
every cyclic component reachable from `s`, in the order `componentList G`, then the switch turned
on, offered while it is off, the start's component is acyclic and some cyclic component is reachable
from `s`. -/
noncomputable def DecoratedSkeleton.candidateSteps (s : V) (σ : DecoratedSkeleton G) : List
    (DecoratedSkeleton G) :=
  ((componentList G).filter fun C => decide (IsReachedComponent G s C)).flatMap σ.componentSteps ++
    if ¬ σ.switch = true ∧ IsAcyclicComponent G s ∧ ¬ IsAcyclicBelow G s then [σ.switchOn] else []

/-! ### The forced law as a probability law -/

/-- **The forced law of every setting, as a probability law**, for a proper law `P` whose forced law
is a probability law at every setting. It names the law of each setting; a generator draws from the
draw law of the decorated skeleton's rows, whose door share vector is
`Laps.DecoratedSkeleton.installedShares`. -/
noncomputable def forcedLawMap (P : G.ProdFun) (hP : G.IsProperLaw P) (s : V)
    (hprob : ∀ σ : DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hP s)) :
    DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s) :=
  fun σ => ⟨σ.forcedLaw P hP s, hprob σ⟩

@[simp]
lemma coe_forcedLawMap (P : G.ProdFun) (hP : G.IsProperLaw P) (s : V)
    (hprob : ∀ σ : DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hP s)) (σ :
        DecoratedSkeleton G) :
    (forcedLawMap P hP s hprob σ : Measure (G.Derivation s)) = σ.forcedLaw P hP s :=
  rfl

/-! ### The history of a stage -/

/-- **The setting installed at stage `i`** of a list of outcomes; JUNK VALUE the unforced setting
past the end of the list. -/
def installedAt (H : List (SearchOutcome (DecoratedSkeleton G))) (i : ℕ) : DecoratedSkeleton G :=
  (H[i]?.map SearchOutcome.installed).getD (DecoratedSkeleton.unforced G)

variable {s : V}

/-- **The laws of the earlier stages**: the law of the setting installed at each stage. JUNK VALUE:
past the end of `H`, the law of the unforced setting. -/
def historyLaws (law : DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s))
    (H : List (SearchOutcome (DecoratedSkeleton G))) (i : ℕ) : ProbabilityMeasure (G.Derivation s)
        :=
  law (installedAt H i)

open Classical in
/-- **The laws stage `i` read**: the laws of every setting in its read list (its stop tests);
JUNK VALUE `∅` past the end of the list. -/
noncomputable def historyReads (law : DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s))
    (H : List (SearchOutcome (DecoratedSkeleton G))) (i : ℕ) : Finset (Measure (G.Derivation s)) :=
  (((H[i]?.map SearchOutcome.readList).getD []).map fun σ => (law σ : Measure _)).toFinset

/-- **The history of stage `j`**: the earlier stages' laws, stage `i` with its draws among the
first `N (j + 1)` draws. -/
noncomputable def historyFamily (law : DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s))
    (N : ℕ → ℕ) (j : ℕ) (H : List (SearchOutcome (DecoratedSkeleton G))) :
    Occupancy.DrawFamily (G.Derivation s) (Fin j) :=
  StageClock.earlierStages N (historyLaws law H) j

/-! ### The search data of a stage -/

variable [DecidableEq (G.Derivation s)]

/-- **The search data of stage `j`** at the clock `N` with earlier outcomes `H`: the candidate steps
`DecoratedSkeleton.candidateSteps`; the certifying reading of a setting, the head-exact reading of
its law against the history at the cumulative head of the laws the earlier stages read united with
the law's heavy head at `1/N (j + 1)`; the steering reading, the collision measure's reading of the
same law against the same history; the fixed part, the history's coinciding pairs per draw of the
run (`0` when `N (j + 1) = 0`); the cost, the expected size of a derivation under the law (`0` when
the size is not integrable). The stage draws `stageDrawCount N (N (j + 1)) j` times. -/
noncomputable def stageSearchInput (s : V) [DecidableEq (G.Derivation s)]
    (law : DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s)) (j : ℕ) (N : ℕ → ℕ)
    (H : List (SearchOutcome (DecoratedSkeleton G))) : SearchInput (DecoratedSkeleton G) where
  steps := DecoratedSkeleton.candidateSteps s
  read σ := Ramp.headExactReading
    (Ramp.stageReadHead (historyReads law H) N j (law σ)) (historyFamily law N j H)
    (law σ) (StageClock.stageDrawCount N (N (j + 1)) j)
  steer σ := Ramp.collisionMeasure.reading (historyFamily law N j H) (law σ)
    (StageClock.stageDrawCount N (N (j + 1)) j)
  fixed := Ramp.collisionMeasure.total (historyFamily law N j H) / N (j + 1)
  nodes σ := expectedNodeCount (law σ : Measure (G.Derivation s))

variable (law : DecoratedSkeleton G → ProbabilityMeasure (G.Derivation s))

omit [DecidableEq (G.Derivation s)] in
/-- **The history reads the clock only up to `N (j + 1)`.** -/
theorem historyFamily_congr_clock {N N' : ℕ → ℕ} {j : ℕ} (hN : ∀ i ≤ j + 1, N i = N' i)
    (H : List (SearchOutcome (DecoratedSkeleton G))) :
    historyFamily law N j H = historyFamily law N' j H := by
  simp only [historyFamily, StageClock.earlierStages,
    StageClock.stageDrawCount_congr_clock hN]

/-- **The search data of a stage read the clock only up to the checkpoint ending the stage**, at
every law map. -/
theorem readsClockUpTo_stageSearchInput : ReadsClockUpTo (stageSearchInput s law) := by
  intro j N N' H hN
  have hc := StageClock.stageDrawCount_congr_clock hN j
  simp only [stageSearchInput]
  rw [hc]
  simp only [historyFamily_congr_clock law hN H, Ramp.stageReadHead_congr_clock _ hN,
    hN (j + 1) le_rfl]

/-! ### The stage laws -/

/-- **The stage laws of the search over settings**: `StageSearch.stageLaws` started at the unforced
setting, on the stage data `stageSearchInput`, with the forced law of every setting as the law map
(for a proper law `P` whose forced law is a probability law at every setting). -/
noncomputable def forcedStageLaws (G : Skeleton V) (s : V) [DecidableEq (G.Derivation s)]
    (P : G.ProdFun) (hP : G.IsProperLaw P)
    (hprob : ∀ σ : DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hP s)) (mode :
        SearchMode)
    (stepCap : ℕ) (N : ℕ → ℕ) : ℕ → ProbabilityMeasure (G.Derivation s) :=
  stageLaws (DecoratedSkeleton.unforced G) mode stepCap N (stageSearchInput s (forcedLawMap P hP s
      hprob))
    (forcedLawMap P hP s hprob)

/-- **Statelessness**: the law of stage `j` of the search over settings is the same at two clocks
agreeing at `0, …, j + 1`. Here `P` is proper and the forced law of every setting is a probability
law. -/
theorem forcedStageLaws_congr_clock (P : G.ProdFun) (hP : G.IsProperLaw P)
    (hprob : ∀ σ : DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hP s)) (mode :
        SearchMode)
    (stepCap : ℕ) {N N' : ℕ → ℕ} {j : ℕ} (hN : ∀ i ≤ j + 1, N i = N' i) :
    forcedStageLaws G s P hP hprob mode stepCap N j =
      forcedStageLaws G s P hP hprob mode stepCap N' j :=
  stageLaws_congr_clock _ _ _ (readsClockUpTo_stageSearchInput _) _ hN

end Laps

end PricedGrammars
