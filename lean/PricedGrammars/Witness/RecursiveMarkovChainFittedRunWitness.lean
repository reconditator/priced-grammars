/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainFittedRuns
public import PricedGrammars.Countable.RecursiveMarkovChainOfRows

/-!
# A chain fitted from one finished run that does not return with probability one

One finished run of a chain, with nine visits to its ordinary vertex and its calls. The chain whose
rows are the relative frequencies of the run at the vertices returns with probability `14/15` only.
The shares fitted from the same run on the returnable pairs price a law that finishes from the start
with probability one.

## Main results

* `RecursiveMarkovChain.FittedRunWitness.run_frequencies` — the run visits `e` five times and each
  call twice, and the row of the chain at `e` is the relative frequencies of its steps.
* `RecursiveMarkovChain.FittedRunWitness.ret_zero` — the chain returns by `x₁` with probability
  `1/3` and by `x₂` with probability `3/5`, the least root of `15 b² - 19 b + 6`.
* `RecursiveMarkovChain.FittedRunWitness.tsum_returnProb` — it returns with probability `14/15`.
* `RecursiveMarkovChain.FittedRunWitness.fittedRun_prices` — the law that the shares
  fitted on the returnable pairs price finishes from the start, at every positive charge.

## Modeling decisions

* The run is a derivation on the returnable pairs of the chain it is compared with; these depend
  on the steps of the chain and not on its probabilities.

## Scope

One explicit chain on five vertices and one run.

## Tags

recursive Markov chain, returnable pair, fitted shares, relative frequencies, return probability,
witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace FittedRunWitness

/-- The return vertices of the fitted chain: `d` goes on to `x₁` after `x₁` and to `c` after `x₂`;
`c` goes on to `x₂` after `x₁` and to `c` after `x₂`. -/
def back : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 3, 2], ![0, 0, 0, 4, 2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

/-- The rows of the chain `e → d | x₁ | x₂` at the probabilities `2/5`, `1/5`, `2/5`, both calls
entering at `e`; this is the fitted chain. The vertex `e = 0` is ordinary, `d, c = 1, 2` are calls,
`x₁, x₂ = 3, 4` are outlets. -/
def rows : Rows (Fin 5) Unit where
  routine _ := ()
  kind := ![.ordinary, .call, .call, .outlet, .outlet]
  row := ![![0, 2 / 5, 0, 1 / 5, 2 / 5], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]
  inlet _ := 0
  returnVertex := back
  sum_row v := by
    apply NNReal.eq
    fin_cases v
    · simp only [Fin.zero_eta, Fin.sum_univ_five, Matrix.cons_val]
      push_cast
      norm_num
    all_goals simp [Fin.sum_univ_five]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The fitted chain `e → d | x₁ | x₂`. -/
abbrev fitted : RecursiveMarkovChain (Fin 5) Unit := rows.program

/-- The table of return probabilities of the fitted chain. -/
def table : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 1 / 3, 3 / 5], ![0, 0, 0, 1 / 3, 1 / 2], ![0, 0, 0, 0, 5 / 6], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

theorem ret_le_table (v x : Fin 5) : rows.ret v x ≤ table v x := by
  refine rows.ret_le (fun v x => ?_) (fun v hv x => ?_) (fun x hx => ?_) (fun c hc x => ?_) v x
  · fin_cases v <;> fin_cases x <;> simp [table] <;> norm_num
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) v = _ at hv
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    fin_cases x <;> simp [table, rows, Fin.sum_univ_five] <;> norm_num
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [table]
  · change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [table, rows, back, Fin.sum_univ_five]
    all_goals norm_num

/-- **The return probabilities of the fitted chain**: from `e` it returns by `x₁` with probability
`1/3` and by `x₂` with probability `3/5`, the least root of `15 b² - 19 b + 6 = 0`. -/
theorem ret_zero : rows.ret 0 3 = 1 / 3 ∧ rows.ret 0 4 = 3 / 5 := by
  have o33 : rows.ret 3 3 = 1 := (rows.ret_outlet rfl 3).trans (if_pos rfl)
  have o34 : rows.ret 3 4 = 0 := (rows.ret_outlet rfl 4).trans (if_neg (by decide))
  have o43 : rows.ret 4 3 = 0 := (rows.ret_outlet rfl 3).trans (if_neg (by decide))
  have o44 : rows.ret 4 4 = 1 := (rows.ret_outlet rfl 4).trans (if_pos rfl)
  have z : ∀ y : Fin 5, y ≠ 3 → y ≠ 4 → rows.ret 0 y = 0 := fun y h3 h4 =>
    rows.ret_eq_zero_of_kind (by
      change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) y ≠ _
      fin_cases y <;> first | decide | exact absurd rfl h3 | exact absurd rfl h4) 0
  have eo : ∀ x, rows.ret 0 x = 2 / 5 * rows.ret 1 x + 1 / 5 * rows.ret 3 x +
      2 / 5 * rows.ret 4 x := fun x => by
    rw [rows.ret_ordinary (v := 0) rfl, Fin.sum_univ_five]
    simp [rows]
  have ed : ∀ x, rows.ret 1 x = rows.ret 0 3 * rows.ret 3 x + rows.ret 0 4 * rows.ret 2 x :=
    fun x => by
      refine (rows.ret_call (c := 1) rfl x).trans ((Fin.sum_univ_five _).trans ?_)
      change rows.ret 0 0 * rows.ret 0 x + rows.ret 0 1 * rows.ret 0 x +
        rows.ret 0 2 * rows.ret 0 x + rows.ret 0 3 * rows.ret 3 x + rows.ret 0 4 * rows.ret 2 x = _
      rw [z 0 (by decide) (by decide), z 1 (by decide) (by decide), z 2 (by decide) (by decide)]
      ring
  have ec : ∀ x, rows.ret 2 x = rows.ret 0 3 * rows.ret 4 x + rows.ret 0 4 * rows.ret 2 x :=
    fun x => by
      refine (rows.ret_call (c := 2) rfl x).trans ((Fin.sum_univ_five _).trans ?_)
      change rows.ret 0 0 * rows.ret 0 x + rows.ret 0 1 * rows.ret 0 x +
        rows.ret 0 2 * rows.ret 0 x + rows.ret 0 3 * rows.ret 4 x + rows.ret 0 4 * rows.ret 2 x = _
      rw [z 0 (by decide) (by decide), z 1 (by decide) (by decide), z 2 (by decide) (by decide)]
      ring
  have hb : rows.ret 0 4 ≤ 3 / 5 := (ret_le_table 0 4).trans_eq (by simp [table])
  have h1 := eo 3
  have h2 := eo 4
  have h3 := ed 3
  have h4 := ed 4
  have h5 := ec 3
  have h6 := ec 4
  rw [o33, o43] at h1
  rw [o34, o44] at h2
  rw [o33] at h3
  rw [o34] at h4
  rw [o43] at h5
  rw [o44] at h6
  generalize rows.ret 0 3 = a at *
  generalize rows.ret 0 4 = b at *
  generalize rows.ret 2 3 = c₃ at *
  generalize rows.ret 2 4 = c₄ at *
  have hc : c₃ = 0 := by
    have h7 : c₃ * (1 - b) = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h7 | h7
    · exact h7
    · linarith
  subst hc
  have ha : a = 1 / 3 := by linarith
  subst ha
  refine ⟨rfl, ?_⟩
  have h7 : (b - 3 / 5) * (b - 2 / 3) = 0 := by
    rw [h4] at h2
    have h8 : c₄ * (1 - b) = 1 / 3 := by linarith
    have h9 : (1 - b) * b = 2 / 5 * (b * (c₄ * (1 - b))) + 2 / 5 * (1 - b) := by
      nth_rewrite 2 [h2]
      ring
    rw [h8] at h9
    nlinarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · linarith
  · linarith

/-- **The fitted chain returns from `e` with probability `14/15`.** -/
theorem tsum_returnProb : ∑' x, fitted.returnProb 0 x = ENNReal.ofReal (14 / 15) := by
  rw [rows.tsum_returnProb_eq_ofReal, Fin.sum_univ_five, ret_zero.1, ret_zero.2,
    rows.ret_eq_zero_of_kind (x := 0) (by
      change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) 0 ≠ _; decide),
    rows.ret_eq_zero_of_kind (x := 1) (by
      change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) 1 ≠ _; decide),
    rows.ret_eq_zero_of_kind (x := 2) (by
      change (![.ordinary, .call, .call, .outlet, .outlet] : Fin 5 → VertexKind) 2 ≠ _; decide)]
  norm_num

theorem step_ne_zero : fitted.transition 0 1 ≠ 0 ∧ fitted.transition 0 3 ≠ 0 ∧
    fitted.transition 0 4 ≠ 0 := by
  simp only [rows.program_transition]
  simp [rows]

theorem mem_outlets (c : Fin 5) : (3 : Fin 5) ∈ fitted.outlets (fitted.routine (fitted.inlet c)) ∧
    (4 : Fin 5) ∈ fitted.outlets (fitted.routine (fitted.inlet c)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem can_zero_three : fitted.CanReturnBy (0 : Fin 5) (3 : Fin 5) :=
  .ordinary rfl step_ne_zero.2.1 (.outlet rfl)

theorem can_zero_four : fitted.CanReturnBy (0 : Fin 5) (4 : Fin 5) :=
  .ordinary rfl step_ne_zero.2.2 (.outlet rfl)

theorem can_two_four : fitted.CanReturnBy (2 : Fin 5) (4 : Fin 5) :=
  .call (x' := (3 : Fin 5)) rfl (mem_outlets 2).1 can_zero_three
    (show fitted.CanReturnBy (4 : Fin 5) 4 from .outlet rfl)

/-- The run `e → x₁` of the fitted chain. -/
def runOne : fitted.returnPairSkeleton.Derivation ⟨((0 : Fin 5), (3 : Fin 5)), can_zero_three⟩ :=
  stepRun rfl step_ne_zero.2.1 (.outlet rfl) (outletRun rfl)

/-- The run `e → x₂` of the fitted chain. -/
def runTwo : fitted.returnPairSkeleton.Derivation ⟨((0 : Fin 5), (4 : Fin 5)), can_zero_four⟩ :=
  stepRun rfl step_ne_zero.2.2 (.outlet rfl) (outletRun rfl)

/-- A run of the fitted chain: `e → d`, and `d` calls a run that returns by `x₁`. -/
def runThree : fitted.returnPairSkeleton.Derivation ⟨((0 : Fin 5), (3 : Fin 5)), can_zero_three⟩ :=
  stepRun (w := (1 : Fin 5)) rfl step_ne_zero.1 _
    (callRun (c := (1 : Fin 5)) (y := (3 : Fin 5)) (x := (3 : Fin 5)) rfl (mem_outlets 1).1
      can_zero_three (.outlet rfl) runOne (outletRun (x := (3 : Fin 5)) rfl))

/-- `c` calls a run that returns by `x₁` and goes on to `x₂`, a run of the fitted chain. -/
def runFour : fitted.returnPairSkeleton.Derivation ⟨((2 : Fin 5), (4 : Fin 5)), can_two_four⟩ :=
  callRun (c := (2 : Fin 5)) (y := (3 : Fin 5)) (x := (4 : Fin 5)) rfl (mem_outlets 2).1
    can_zero_three (.outlet rfl) runThree (outletRun (x := (4 : Fin 5)) rfl)

/-- `c` calls a run that returns by `x₂` and calls again, a run of the fitted chain. -/
def runFive : fitted.returnPairSkeleton.Derivation ⟨((2 : Fin 5), (4 : Fin 5)), can_two_four⟩ :=
  callRun (c := (2 : Fin 5)) (y := (4 : Fin 5)) (x := (4 : Fin 5)) rfl (mem_outlets 2).2
    can_zero_four can_two_four runTwo runFour

/-- **The finished run of the fitted chain**: `e, d, e, x₂, c, e, x₂, c, e, d, e, x₁, x₁, x₂`, five
visits to `e`, two to `d` and two to `c`, returning by `x₂`. -/
def run : fitted.returnPairSkeleton.Derivation ⟨((0 : Fin 5), (4 : Fin 5)), can_zero_four⟩ :=
  stepRun (w := (1 : Fin 5)) rfl step_ne_zero.1 _
    (callRun (c := (1 : Fin 5)) (y := (4 : Fin 5)) (x := (4 : Fin 5)) rfl (mem_outlets 1).2
      can_zero_four can_two_four runTwo runFive)

theorem runVisits_runOne (v : Fin 5) : runVisits v runOne =
    (if (0 : Fin 5) = v then 1 else 0) + (if (3 : Fin 5) = v then 1 else 0) :=
  (runVisits_stepRun v _ _ _ _).trans (congrArg _ (runVisits_outletRun v _))

theorem runVisits_runTwo (v : Fin 5) : runVisits v runTwo =
    (if (0 : Fin 5) = v then 1 else 0) + (if (4 : Fin 5) = v then 1 else 0) :=
  (runVisits_stepRun v _ _ _ _).trans (congrArg _ (runVisits_outletRun v _))

theorem runVisits_runThree (v : Fin 5) : runVisits v runThree =
    (if (0 : Fin 5) = v then 1 else 0) + ((if (1 : Fin 5) = v then 1 else 0) +
      (runVisits v runOne + (if (3 : Fin 5) = v then 1 else 0))) :=
  (runVisits_stepRun v _ _ _ _).trans (congrArg _ ((runVisits_callRun v _ _ _ _ _ _).trans
    (congrArg _ (congrArg _ (runVisits_outletRun v _)))))

theorem runVisits_runFour (v : Fin 5) : runVisits v runFour =
    (if (2 : Fin 5) = v then 1 else 0) +
      (runVisits v runThree + (if (4 : Fin 5) = v then 1 else 0)) :=
  (runVisits_callRun v _ _ _ _ _ _).trans (congrArg _ (congrArg _ (runVisits_outletRun v _)))

theorem runVisits_runFive (v : Fin 5) : runVisits v runFive =
    (if (2 : Fin 5) = v then 1 else 0) + (runVisits v runTwo + runVisits v runFour) :=
  runVisits_callRun v _ _ _ _ _ _

theorem runVisits_run (v : Fin 5) : runVisits v run =
    (if (0 : Fin 5) = v then 1 else 0) + ((if (1 : Fin 5) = v then 1 else 0) +
      (runVisits v runTwo + runVisits v runFive)) :=
  (runVisits_stepRun v _ _ _ _).trans (congrArg _ (runVisits_callRun v _ _ _ _ _ _))

theorem runSteps_runOne (u w : Fin 5) : runSteps u w runOne =
    (if (0 : Fin 5) = u ∧ (3 : Fin 5) = w then 1 else 0) :=
  (runSteps_stepRun u w _ _ _ _).trans
    ((congrArg _ (runSteps_outletRun u w _)).trans (add_zero _))

theorem runSteps_runTwo (u w : Fin 5) : runSteps u w runTwo =
    (if (0 : Fin 5) = u ∧ (4 : Fin 5) = w then 1 else 0) :=
  (runSteps_stepRun u w _ _ _ _).trans
    ((congrArg _ (runSteps_outletRun u w _)).trans (add_zero _))

theorem runSteps_runThree (u w : Fin 5) : runSteps u w runThree =
    (if (0 : Fin 5) = u ∧ (1 : Fin 5) = w then 1 else 0) +
      ((if (1 : Fin 5) = u ∧ (3 : Fin 5) = w then 1 else 0) + (runSteps u w runOne + 0)) :=
  (runSteps_stepRun u w _ _ _ _).trans (congrArg _ ((runSteps_callRun u w _ _ _ _ _ _).trans
    (congrArg _ (congrArg _ (runSteps_outletRun u w _)))))

theorem runSteps_runFour (u w : Fin 5) : runSteps u w runFour =
    (if (2 : Fin 5) = u ∧ (3 : Fin 5) = w then 1 else 0) + (runSteps u w runThree + 0) :=
  (runSteps_callRun u w _ _ _ _ _ _).trans (congrArg _ (congrArg _ (runSteps_outletRun u w _)))

theorem runSteps_runFive (u w : Fin 5) : runSteps u w runFive =
    (if (2 : Fin 5) = u ∧ (4 : Fin 5) = w then 1 else 0) +
      (runSteps u w runTwo + runSteps u w runFour) :=
  runSteps_callRun u w _ _ _ _ _ _

theorem runSteps_run (u w : Fin 5) : runSteps u w run =
    (if (0 : Fin 5) = u ∧ (1 : Fin 5) = w then 1 else 0) +
      ((if (1 : Fin 5) = u ∧ (4 : Fin 5) = w then 1 else 0) +
        (runSteps u w runTwo + runSteps u w runFive)) :=
  (runSteps_stepRun u w _ _ _ _).trans (congrArg _ (runSteps_callRun u w _ _ _ _ _ _))

/-- **The fitted chain has the relative frequencies of the run**: the run visits `e` five times,
`d` and `c` twice each, and `transition e w` is the number of its steps from `e` to `w` over
five. -/
theorem run_frequencies : runVisits (0 : Fin 5) run = 5 ∧ runVisits (1 : Fin 5) run = 2 ∧
    runVisits (2 : Fin 5) run = 2 ∧
    ∀ w : Fin 5, fitted.transition 0 w =
      runSteps (0 : Fin 5) w run / runVisits (0 : Fin 5) run := by
  have h0 : runVisits (0 : Fin 5) run = 5 := by
    simp [runVisits_run, runVisits_runFive, runVisits_runFour, runVisits_runThree,
      runVisits_runTwo, runVisits_runOne]
    norm_num
  have h1 : runVisits (1 : Fin 5) run = 2 := by
    simp [runVisits_run, runVisits_runFive, runVisits_runFour, runVisits_runThree,
      runVisits_runTwo, runVisits_runOne]
    norm_num
  have h2 : runVisits (2 : Fin 5) run = 2 := by
    simp [runVisits_run, runVisits_runFive, runVisits_runFour, runVisits_runThree,
      runVisits_runTwo, runVisits_runOne]
    norm_num
  refine ⟨h0, h1, h2, fun w => ?_⟩
  rw [h0, rows.program_transition]
  fin_cases w <;>
    simp [rows, runSteps_run, runSteps_runFive, runSteps_runFour, runSteps_runThree,
      runSteps_runTwo, runSteps_runOne, one_add_one_eq_two]

/-- Some outlet of the fitted chain is returnable from `e`. -/
instance : Nonempty {x // fitted.CanReturnBy (0 : Fin 5) x} := ⟨⟨4, can_zero_four⟩⟩

/-- **The same run fits a law that finishes from the start with probability one.** The shares fitted
from the run on the returnable pairs, with a start rule, price a law that finishes from the start,
at every positive charge and whatever the base shares; the fitted chain, which has the run's
relative frequencies at its vertices, returns with probability `14/15` only. -/
theorem fittedRun_prices
    {γ : ∀ r, (fitted.returnPairSkeleton.addStart (fitted.startPair (0 : Fin 5))).Production r →
      ℝ≥0}
    (hγ : (fitted.returnPairSkeleton.addStart (fitted.startPair (0 : Fin 5))).IsPositiveCharge γ)
    (m0 : ∀ r, (fitted.returnPairSkeleton.addStart (fitted.startPair (0 : Fin 5))).Production r →
      ℝ≥0∞) :
    let G := fitted.returnPairSkeleton.addStart (fitted.startPair (0 : Fin 5))
    let c := startCorpus (fitted.startPair (0 : Fin 5)) (n := 1)
      (fun _ => ⟨⟨4, can_zero_four⟩, run⟩) (fun _ => 1) fun _ => one_pos
    G.extinctionVector (G.chart γ (c.plugInEstimate γ m0)) none = 1 ∧
      ∑' x, fitted.returnProb 0 x = ENNReal.ofReal (14 / 15) :=
  ⟨(fittedRuns_prices (𝔠 := fitted) (0 : Fin 5) one_ne_zero
    (fun _ => ⟨⟨4, can_zero_four⟩, run⟩) (fun _ => 1) (fun _ => one_pos) hγ m0).1,
    tsum_returnProb⟩

end FittedRunWitness

end RecursiveMarkovChain

end PricedGrammars
