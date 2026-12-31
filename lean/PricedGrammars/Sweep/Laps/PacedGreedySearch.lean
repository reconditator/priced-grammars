/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Real.Basic

/-!
# A greedy search with a pace rule and a hold, over an abstract space of settings

A search moves through a space `S` of *settings*. From every setting it is offered a finite list
of *candidate steps* (other settings), and it can *read* each setting: a real number certifying
how far the setting is from a budget, a second real number *steering* the choice of step, and a
*cost* (expected nodes per draw). This file defines one greedy search over such data and proves
what its output means.

* In the *budgeted* mode with budget `δ`, the search reads the current setting and stops as soon
  as the certifying reading is at most `δ` (`met = some true`). Otherwise it takes an *eligible*
  step — a positive fall of the steering reading which keeps pace with the gap still to close
  over the steps left under the step cap, within an optional node cap — and repeats. When no step
  is eligible or the step cap is spent, it *holds*: it fixes the setting of least certifying
  reading among those it read and reports `met = some false`.
* In the *cost* mode there is no budget, a node cap is required, eligibility is a positive fall
  within the node cap, the search steps until no step is eligible or the cap is spent, and it
  fixes the setting of least certifying reading among those it read; `met = none`.

## Main definitions

* `StageSearch.SearchMode` — the budgeted mode (budget, optional node cap) or the cost mode
  (node cap).
* `StageSearch.SearchInput` — the candidate steps, the certifying and steering readings, the
  fixed part of the steering reading and the cost of every setting.
* `StageSearch.SearchInput.gap`, `StageSearch.SearchInput.fall`,
  `StageSearch.SearchInput.Eligible`, `StageSearch.SearchInput.eligibleSteps` — the pace rule.
* `StageSearch.SearchInput.choose` — the chosen step: among the eligible steps that cost no
  more nodes, one of greatest fall; otherwise one of greatest fall per added node.
* `StageSearch.SearchInput.searchFrom`, `StageSearch.SearchInput.search` — the search and its
  `StageSearch.SearchOutcome` (installed setting, `met`, the settings read in order).

## Main results

* `StageSearch.SearchInput.read_installed_le_of_met` — an outcome with `met = some true` comes
  from the budgeted mode at some budget `δ`, and its installed setting reads at most `δ`.
* `StageSearch.SearchInput.read_installed_search_le` — the same for the search from a start at
  `SearchMode.budgeted δ k`: `met = some true` gives a certifying reading at most `δ`.
* `StageSearch.SearchInput.read_installed_le_of_met_ne` — an outcome without `met = some true`
  (a hold, or any cost-mode outcome) installs a setting whose certifying reading is at most that
  of every setting read.
* `StageSearch.SearchInput.installed_mem_readList` — the installed setting is one of those read.
* `StageSearch.SearchInput.length_readList_search_le` — at most `stepCap + 1` settings are read,
  so at most `stepCap` steps are taken.
* `StageSearch.SearchInput.met_searchFrom_eq_map_of_ne`,
  `StageSearch.SearchInput.met_search_eq_map_of_ne` — an outcome that does not report
  `met = some true` reports `met = some false` in the budgeted mode and `none` in the cost mode.
* `StageSearch.SearchInput.choose_eq_none_iff`, `StageSearch.SearchInput.choose_mem` — the
  chosen step exists iff some step is eligible, and is eligible.
* `StageSearch.SearchInput.search_of_steps_nil` — with no candidate step from the start, the
  search installs the start, reads only it, and reports whether its reading meets the budget.

## Modeling decisions

* **Generic settings.** `S` is any type; the data at a setting are inputs. Nothing here reads a
  grammar or a law: the readings are supplied by the caller (as functions of the setting alone,
  the history of earlier stages being already fixed when the input is built).
* **Readings are certified upper ends, taken as given.** `read` and `steer` are the upper ends
  of certified brackets; outward rounding is not modelled (a bracket `lo ≤ value ≤ hi` is an
  input, as for `Ramp.stageProjection_certifiedReadings`). The budget is
  met when the upper end is at most `δ`, so the true value is at most `δ` by transitivity.
* **Candidate steps are a list; the list order breaks ties.** `steps s : List S` carries the
  fixed order of the candidates. `List.argmax` returns the first maximiser in list order, so a
  tie is broken in favour of the candidate listed first. The hold uses `List.argmin`, so a tie
  among the settings read is broken in favour of the one read first.
* **The two modes are one inductive type.** `SearchMode.budgeted δ nodeCap` has an optional node
  cap; `SearchMode.cost nodeCap` must carry one. So the budget and the node cap never stand in
  for each other: the cost mode cannot be entered without a node cap and has no budget.
* **The pace rule.** The gap at budget `δ` is `steer s − fixed − max (δ − fixed) 0`; a step to
  `c` falls by `steer s − steer c`; with `r` steps left it keeps pace when `gap / r ≤ fall`.
  The search only evaluates eligibility with `r ≥ 1`; at `r = 0` the quotient is `gap / 0 = 0`
  (JUNK VALUE, never read by the search).
* **The choice rule.** Among the eligible steps whose cost is at most the current one, the
  greatest fall; if there is none, the greatest `fall / (nodes c − nodes s)` among all eligible
  steps (every one of them then costs strictly more, so the denominator is positive).
* **The search is by recursion on the steps left.** `searchFrom mode r seen s` has `r` steps
  left and has already read `seen`; `search mode stepCap s` starts with nothing read. Each round
  reads the current setting first, so the start is always read.
* **The hold.** `leastRead l d` is the first setting of least certifying reading in `l`, and `d`
  when `l` is empty (JUNK VALUE, never used by the search, which always holds over a nonempty
  list).

## Scope

This file defines the search and proves the properties listed above, at any data. It does not
claim that the installed setting is cheapest among those meeting the budget, that a budget is
ever met, that the readings mean anything (they are inputs), or anything about rounding. The
re-reading of the installed setting for a report is not modelled. The cost of a round (the solves
behind each reading) is outside the model.

## Tags

greedy search, pace rule, step cap, node cap, hold, certified reading
-/

@[expose] public section

namespace PricedGrammars

namespace StageSearch

/-- **The mode of the search**: `budgeted δ nodeCap` stops at the first setting whose certifying
reading is at most the budget `δ`, under an optional node cap; `cost nodeCap` has no budget and
must carry a node cap. -/
inductive SearchMode where
  /-- The budgeted mode: a budget and an optional node cap. -/
  | budgeted (δ : ℝ) (nodeCap : Option ℝ)
  /-- The cost mode: no budget, a node cap. -/
  | cost (nodeCap : ℝ)

namespace SearchMode

/-- **The budget of a mode**: `some δ` in the budgeted mode, `none` in the cost mode. -/
def budget : SearchMode → Option ℝ
  | budgeted δ _ => some δ
  | cost _ => none

end SearchMode

/-- **A value within an optional cap**: always when there is no cap, `x ≤ k` under the cap
`k`. -/
def WithinCap : Option ℝ → ℝ → Prop
  | none, _ => True
  | some k, x => x ≤ k

/-- **The data of one search** over a space `S` of settings: the candidate steps from each
setting (a list, whose order breaks ties), the certifying reading `read` (a certified upper
end), the steering reading `steer` (a certified upper end), the part `fixed` of the steering
reading that no step can move, and the cost `nodes` (expected nodes per draw). -/
structure SearchInput (S : Type*) where
  /-- The candidate steps from a setting, in the fixed tie-breaking order. -/
  steps : S → List S
  /-- The certifying reading: the certified upper end of the measure the budget is tested on. -/
  read : S → ℝ
  /-- The steering reading: the certified upper end of the measure that ranks the steps. -/
  steer : S → ℝ
  /-- The part of the steering reading that no step moves. -/
  fixed : ℝ
  /-- The cost of a setting: expected nodes per draw. -/
  nodes : S → ℝ

/-- **The outcome of a search**: the installed setting, `met` (`some true` when the budget was
met, `some false` on a hold in the budgeted mode, `none` in the cost mode), and the settings
read, in order. -/
structure SearchOutcome (S : Type*) where
  /-- The installed setting. -/
  installed : S
  /-- Whether the budget was met; `none` in the cost mode. -/
  met : Option Bool
  /-- The settings read, in the order read. -/
  readList : List S

variable {S : Type*}

namespace SearchInput

variable (I : SearchInput S)

/-- **The gap at budget `δ`** from the setting `s`: the steering reading less its fixed part,
less what remains of the budget after the fixed part. -/
def gap (δ : ℝ) (s : S) : ℝ :=
  I.steer s - I.fixed - max (δ - I.fixed) 0

/-- **The fall of a step** from `s` to `c`: the drop of the steering reading. -/
def fall (s c : S) : ℝ :=
  I.steer s - I.steer c

/-- **An eligible step** from `s` to `c` with `r` steps left. Budgeted mode: a positive fall,
at least the gap divided by `r` (JUNK VALUE `gap / 0 = 0` at `r = 0`, never read by the search),
and the cost of `c` within the optional node cap. Cost mode: a positive fall and the cost of `c`
within the node cap. -/
def Eligible : SearchMode → ℕ → S → S → Prop
  | .budgeted δ k, r, s, c =>
      0 < I.fall s c ∧ I.gap δ s / r ≤ I.fall s c ∧ WithinCap k (I.nodes c)
  | .cost k, _, s, c => 0 < I.fall s c ∧ I.nodes c ≤ k

open scoped Classical in
/-- **The eligible steps** from `s` with `r` steps left, in the candidates' order. -/
noncomputable def eligibleSteps (mode : SearchMode) (r : ℕ) (s : S) : List S :=
  (I.steps s).filter fun c => decide (I.Eligible mode r s c)

open scoped Classical in
/-- **The eligible steps that cost no more** nodes than the setting `s`. -/
noncomputable def cheapSteps (mode : SearchMode) (r : ℕ) (s : S) : List S :=
  (I.eligibleSteps mode r s).filter fun c => decide (I.nodes c ≤ I.nodes s)

/-- **The chosen step** from `s` with `r` steps left: among the eligible steps that cost no more
nodes, the first of greatest fall; when there is none, the first eligible step of greatest fall
per added node `fall / (nodes c − nodes s)`; `none` when no step is eligible. -/
noncomputable def choose (mode : SearchMode) (r : ℕ) (s : S) : Option S :=
  match I.cheapSteps mode r s with
  | [] => (I.eligibleSteps mode r s).argmax fun c => I.fall s c / (I.nodes c - I.nodes s)
  | c :: l => (c :: l).argmax fun c => I.fall s c

/-- **The first setting of least certifying reading** in a list; JUNK VALUE `d` for the empty
list. -/
noncomputable def leastRead (l : List S) (d : S) : S :=
  (l.argmin I.read).getD d

open scoped Classical in
/-- **The search** with `r` steps left, the settings `seen` already read, from the setting `s`.
It reads `s`; in the budgeted mode it stops and installs `s` (`met = some true`) when the
reading is at most the budget; otherwise, with no step left or no eligible step, it holds
(installs the least reading among the settings read; `met = some false` in the budgeted mode,
`none` in the cost mode); otherwise it moves to the chosen step. -/
noncomputable def searchFrom (mode : SearchMode) : ℕ → List S → S → SearchOutcome S
  | 0, seen, s =>
    if ∃ δ ∈ mode.budget, I.read s ≤ δ then ⟨s, some true, seen ++ [s]⟩
    else ⟨I.leastRead (seen ++ [s]) s, mode.budget.map fun _ => false, seen ++ [s]⟩
  | r + 1, seen, s =>
    if ∃ δ ∈ mode.budget, I.read s ≤ δ then ⟨s, some true, seen ++ [s]⟩
    else
      match I.choose mode (r + 1) s with
      | some c => searchFrom mode r (seen ++ [s]) c
      | none => ⟨I.leastRead (seen ++ [s]) s, mode.budget.map fun _ => false, seen ++ [s]⟩

/-- **The search from a start setting** with `stepCap` steps allowed and nothing read yet. -/
noncomputable def search (mode : SearchMode) (stepCap : ℕ) (s : S) : SearchOutcome S :=
  I.searchFrom mode stepCap [] s

/-! ### The choice rule -/

lemma mem_eligibleSteps {mode : SearchMode} {r : ℕ} {s c : S} :
    c ∈ I.eligibleSteps mode r s ↔ c ∈ I.steps s ∧ I.Eligible mode r s c := by
  classical
  simp [eligibleSteps]

lemma mem_cheapSteps {mode : SearchMode} {r : ℕ} {s c : S} :
    c ∈ I.cheapSteps mode r s ↔ c ∈ I.eligibleSteps mode r s ∧ I.nodes c ≤ I.nodes s := by
  classical
  simp [cheapSteps]

/-- **A step is chosen exactly when some step is eligible.** -/
theorem choose_eq_none_iff {mode : SearchMode} {r : ℕ} {s : S} :
    I.choose mode r s = none ↔ I.eligibleSteps mode r s = [] := by
  unfold choose
  split
  · next h => simp [List.argmax_eq_none]
  · next c l h =>
    simp only [List.argmax_eq_none, reduceCtorEq, false_iff]
    intro hE
    have : c ∈ I.cheapSteps mode r s := by rw [h]; exact List.mem_cons_self
    rw [mem_cheapSteps, hE] at this
    exact List.not_mem_nil this.1

/-- **The chosen step is an eligible candidate.** -/
theorem choose_mem {mode : SearchMode} {r : ℕ} {s c : S} (h : I.choose mode r s = some c) :
    c ∈ I.eligibleSteps mode r s := by
  unfold choose at h
  split at h
  · exact List.argmax_mem h
  · next heq =>
    have : c ∈ I.cheapSteps mode r s := by rw [heq]; exact List.argmax_mem h
    exact ((I.mem_cheapSteps).1 this).1

/-! ### What the search returns -/

lemma read_leastRead_le {l : List S} {d t : S} (ht : t ∈ l) :
    I.read (I.leastRead l d) ≤ I.read t := by
  unfold leastRead
  cases hx : l.argmin I.read with
  | none => simp [List.argmin_eq_none] at hx; simp [hx] at ht
  | some m => exact List.le_of_mem_argmin ht hx

lemma leastRead_mem {l : List S} {d : S} (hl : l ≠ []) : I.leastRead l d ∈ l := by
  unfold leastRead
  cases hx : l.argmin I.read with
  | none => exact absurd (List.argmin_eq_none.1 hx) hl
  | some m => exact List.argmin_mem hx

/-- The three ways a round of the search ends: it stops at `s`, it moves to a chosen step, or it
holds over the settings read. -/
lemma searchFrom_cases (mode : SearchMode) (r : ℕ) (seen : List S) (s : S) :
    ((∃ δ ∈ mode.budget, I.read s ≤ δ) ∧
        I.searchFrom mode r seen s = ⟨s, some true, seen ++ [s]⟩) ∨
      (∃ r' c, r = r' + 1 ∧ I.choose mode r s = some c ∧
        I.searchFrom mode r seen s = I.searchFrom mode r' (seen ++ [s]) c) ∨
      (¬ (∃ δ ∈ mode.budget, I.read s ≤ δ) ∧
        I.searchFrom mode r seen s =
          ⟨I.leastRead (seen ++ [s]) s, mode.budget.map fun _ => false, seen ++ [s]⟩) := by
  cases r with
  | zero =>
    rw [searchFrom]
    split_ifs with hstop
    · exact Or.inl ⟨hstop, rfl⟩
    · exact Or.inr (Or.inr ⟨hstop, rfl⟩)
  | succ r =>
    rw [searchFrom]
    split_ifs with hstop
    · exact Or.inl ⟨hstop, rfl⟩
    · cases hc : I.choose mode (r + 1) s with
      | none => exact Or.inr (Or.inr ⟨hstop, rfl⟩)
      | some c => exact Or.inr (Or.inl ⟨r, c, rfl, rfl, rfl⟩)

/-- **The settings read** by the search from `s` with `r` steps left: the settings already read,
then `s`, then a path of at most `r` settings, each a candidate step of the one before. -/
theorem readList_searchFrom (mode : SearchMode) (r : ℕ) (seen : List S) (s : S) :
    ∃ path : List S, (I.searchFrom mode r seen s).readList = seen ++ s :: path ∧
      (s :: path).IsChain (fun a b => b ∈ I.steps a) ∧ path.length ≤ r := by
  induction r generalizing seen s with
  | zero =>
    rcases I.searchFrom_cases mode 0 seen s with ⟨-, h⟩ | ⟨r', c, hr, -⟩ | ⟨-, h⟩
    · exact ⟨[], by simp [h], List.IsChain.singleton _, le_rfl⟩
    · exact absurd hr (Nat.zero_ne_add_one r')
    · exact ⟨[], by simp [h], List.IsChain.singleton _, le_rfl⟩
  | succ r ih =>
    rcases I.searchFrom_cases mode (r + 1) seen s with ⟨-, h⟩ | ⟨r', c, hr, hc, h⟩ | ⟨-, h⟩
    · exact ⟨[], by simp [h], List.IsChain.singleton _, Nat.zero_le _⟩
    · obtain rfl : r = r' := Nat.succ_injective hr
      obtain ⟨path, hp, hchain, hlen⟩ := ih (seen ++ [s]) c
      refine ⟨c :: path, by simp [h, hp], List.IsChain.cons_cons ?_ hchain, by simpa using hlen⟩
      exact ((I.mem_eligibleSteps).1 (I.choose_mem hc)).1
    · exact ⟨[], by simp [h], List.IsChain.singleton _, Nat.zero_le _⟩

/-- **The installed setting is one of the settings read.** -/
theorem installed_mem_readList (mode : SearchMode) (r : ℕ) (seen : List S) (s : S) :
    (I.searchFrom mode r seen s).installed ∈ (I.searchFrom mode r seen s).readList := by
  induction r generalizing seen s with
  | zero =>
    rcases I.searchFrom_cases mode 0 seen s with ⟨-, h⟩ | ⟨r', c, hr, -⟩ | ⟨-, h⟩
    · simp [h]
    · exact absurd hr (Nat.zero_ne_add_one r')
    · rw [h]; exact I.leastRead_mem (by simp)
  | succ r ih =>
    rcases I.searchFrom_cases mode (r + 1) seen s with ⟨-, h⟩ | ⟨r', c, hr, -, h⟩ | ⟨-, h⟩
    · simp [h]
    · obtain rfl : r = r' := Nat.succ_injective hr
      rw [h]; exact ih _ _
    · rw [h]; exact I.leastRead_mem (by simp)

/-- **Met means under budget**: an outcome reporting `met = some true` is in the budgeted mode
at some budget `δ`, and its installed setting reads at most `δ`. -/
theorem read_installed_le_of_met (mode : SearchMode) (r : ℕ) (seen : List S) (s : S)
    (hmet : (I.searchFrom mode r seen s).met = some true) :
    ∃ δ ∈ mode.budget, I.read (I.searchFrom mode r seen s).installed ≤ δ := by
  induction r generalizing seen s with
  | zero =>
    rcases I.searchFrom_cases mode 0 seen s with ⟨hs, h⟩ | ⟨r', c, hr, -⟩ | ⟨-, h⟩
    · rw [h]; exact hs
    · exact absurd hr (Nat.zero_ne_add_one r')
    · rw [h] at hmet; cases hb : mode.budget <;> simp [hb] at hmet
  | succ r ih =>
    rcases I.searchFrom_cases mode (r + 1) seen s with ⟨hs, h⟩ | ⟨r', c, hr, -, h⟩ | ⟨-, h⟩
    · rw [h]; exact hs
    · obtain rfl : r = r' := Nat.succ_injective hr
      rw [h] at hmet ⊢; exact ih _ _ hmet
    · rw [h] at hmet; cases hb : mode.budget <;> simp [hb] at hmet

/-- **A hold installs the least reading**: an outcome that does not report `met = some true` (a
hold in the budgeted mode, or any outcome of the cost mode) installs a setting whose certifying
reading is at most that of every setting read. -/
theorem read_installed_le_of_met_ne (mode : SearchMode) (r : ℕ) (seen : List S) (s : S)
    (hmet : (I.searchFrom mode r seen s).met ≠ some true) :
    ∀ t ∈ (I.searchFrom mode r seen s).readList,
      I.read (I.searchFrom mode r seen s).installed ≤ I.read t := by
  induction r generalizing seen s with
  | zero =>
    rcases I.searchFrom_cases mode 0 seen s with ⟨-, h⟩ | ⟨r', c, hr, -⟩ | ⟨-, h⟩
    · rw [h] at hmet; exact absurd rfl hmet
    · exact absurd hr (Nat.zero_ne_add_one r')
    · rw [h]; exact fun t ht => I.read_leastRead_le ht
  | succ r ih =>
    rcases I.searchFrom_cases mode (r + 1) seen s with ⟨-, h⟩ | ⟨r', c, hr, -, h⟩ | ⟨-, h⟩
    · rw [h] at hmet; exact absurd rfl hmet
    · obtain rfl : r = r' := Nat.succ_injective hr
      rw [h] at hmet ⊢; exact ih _ _ hmet
    · rw [h]; exact fun t ht => I.read_leastRead_le ht

/-! ### The search from a start setting -/

/-- **At most `stepCap` steps**: the search from a start setting reads at most `stepCap + 1`
settings. -/
theorem length_readList_search_le (mode : SearchMode) (stepCap : ℕ) (s : S) :
    (I.search mode stepCap s).readList.length ≤ stepCap + 1 := by
  obtain ⟨path, hp, -, hlen⟩ := I.readList_searchFrom mode stepCap [] s
  rw [search, hp]
  simpa using hlen

/-- **The installed setting of a search with a budget meets it when `met = some true`.** -/
theorem read_installed_search_le {δ : ℝ} {k : Option ℝ} {stepCap : ℕ} {s : S}
    (hmet : (I.search (.budgeted δ k) stepCap s).met = some true) :
    I.read (I.search (.budgeted δ k) stepCap s).installed ≤ δ := by
  obtain ⟨δ', hδ', hle⟩ := I.read_installed_le_of_met _ _ _ _ hmet
  simp only [SearchMode.budget, Option.mem_def, Option.some.injEq] at hδ'
  exact hδ' ▸ hle

/-- **No candidate step**: when the start setting offers no step, the search installs the start,
reads only it, and reports `met` as whether its reading is at most the budget (`none` in the
cost mode). -/
theorem search_of_steps_nil (mode : SearchMode) (stepCap : ℕ) {s : S} (hs : I.steps s = []) :
    I.search mode stepCap s =
      ⟨s, mode.budget.map fun δ => decide (I.read s ≤ δ), [s]⟩ := by
  classical
  have hE : ∀ r, I.choose mode r s = none := fun r => by
    rw [choose_eq_none_iff, eligibleSteps, hs, List.filter_nil]
  have hl : I.leastRead [s] s = s := by
    have := I.leastRead_mem (l := [s]) (d := s) (by simp)
    simpa using this
  cases stepCap with
  | zero =>
    rw [search, searchFrom]
    cases hb : mode.budget with
    | none => simp [hl]
    | some δ => by_cases h : I.read s ≤ δ <;> simp [h, hl]
  | succ r =>
    rw [search, searchFrom, hE]
    cases hb : mode.budget with
    | none => simp [hl]
    | some δ => by_cases h : I.read s ≤ δ <;> simp [h, hl]

/-- **A hold reports `met = false` in the budgeted mode and `none` in the cost mode**: an
outcome that does not report `met = some true` reports `mode.budget.map fun _ => false`. -/
theorem met_searchFrom_eq_map_of_ne {S : Type*}
    (I : PricedGrammars.StageSearch.SearchInput S)
    (mode : PricedGrammars.StageSearch.SearchMode) (r : ℕ) (seen : List S) (s : S)
    (hmet : (I.searchFrom mode r seen s).met ≠ Option.some Bool.true) : (I.searchFrom mode r seen
    s).met = Option.map (fun _ ↦ Bool.false) mode.budget := by
  induction r generalizing seen s with
  | zero =>
    rcases I.searchFrom_cases mode 0 seen s with ⟨-, h⟩ | ⟨r', c, hr, -⟩ | ⟨-, h⟩
    · rw [h] at hmet; exact absurd rfl hmet
    · exact absurd hr (Nat.zero_ne_add_one r')
    · rw [h]
  | succ r ih =>
    rcases I.searchFrom_cases mode (r + 1) seen s with ⟨-, h⟩ | ⟨r', c, hr, -, h⟩ | ⟨-, h⟩
    · rw [h] at hmet; exact absurd rfl hmet
    · obtain rfl : r = r' := Nat.succ_injective hr
      rw [h] at hmet ⊢; exact ih _ _ hmet
    · rw [h]

/-- **A hold of the search from a start setting** reports `met = false` in the budgeted mode and
`none` in the cost mode. -/
theorem met_search_eq_map_of_ne {S : Type*} (I : PricedGrammars.StageSearch.SearchInput S)
    (mode : PricedGrammars.StageSearch.SearchMode) (stepCap : ℕ) (s : S)
    (hmet : (I.search mode stepCap s).met ≠ Option.some Bool.true) : (I.search mode stepCap s).met =
    Option.map (fun _ ↦ Bool.false) mode.budget :=
  I.met_searchFrom_eq_map_of_ne mode stepCap [] s hmet

end SearchInput

end StageSearch

end PricedGrammars
