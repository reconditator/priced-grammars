/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HelperRuleReplacement
import PricedGrammars.Countable.Finishing

/-!
# A witness: helper rules along an automaton that may never stop

One rule `S → ε`, and an automaton for its references with two states. From the start state it stops
with probability `1/2` and emits nothing, or with probability `1/2` it emits one reference to `S`
and moves to a state where it stays for ever. The runs that stop emit nothing, as the production of
`S` does, but they have mass `1/2`. With helper rules along this automaton in place of the
production of `S`, the expected number of nodes at `S` is `2` instead of `1`, and the expected
charge is infinite at every positive charge, where on the old skeleton it is finite at every charge.
So the statement that helper rules keep the visits and the expected charge needs the automaton to
stop almost surely. The new finishing probability is `1/2`: that is the old one where the row of `S`
is the automaton's row, of mass `1/2`, and not where the row of `S` is the law of the references
given that the automaton stops, which is the law of `S → ε`; there the old one is `1`.

## Main definitions

* `CountableSkeleton.HelperRuleReplacementWitness.skeleton`,
  `CountableSkeleton.HelperRuleReplacementWitness.law` — the rule `S → ε` and its law.
* `CountableSkeleton.HelperRuleReplacementWitness.automaton` — the automaton.

## Main results

* `CountableSkeleton.HelperRuleReplacementWitness.stopMass_start` — the automaton stops with
  probability `1/2`.
* `CountableSkeleton.HelperRuleReplacementWitness.runRow_not_keeps` — at the automaton's row, of
  mass `1/2`, the finishing probability is kept, the visits and the expected charge are not.
* `CountableSkeleton.HelperRuleReplacementWitness.law_not_keeps` — at the law of `S → ε`, the
  automaton's row given that it stops, none of the three is kept.

## Modeling decisions

* The rows are written as they are; nothing is priced here (a read law).

## Scope

* One witness grammar; nothing is said about other automata that may never stop.

## Tags

witness, helper rule, child automaton, almost sure stopping
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HelperRuleReplacementWitness

/-- The skeleton of the one rule `S → ε`. -/
def skeleton : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- The law of the one rule `S → ε`. -/
def law : skeleton.ProperLaw := ⟨fun _ => PMF.pure ()⟩

/-- The two states of the automaton. -/
inductive State
  /-- The start state. -/
  | start
  /-- The state that is never left. -/
  | loop

/-- The transitions: two out of the start state, one out of the other. -/
def Move : State → Type
  | .start => Bool
  | .loop => Unit

/-- The automaton: from the start state it stops (`true`), or emits one reference to `S` and moves
to the state it never leaves (`false`), each with probability `1/2`. -/
def automaton : ChildAutomaton State Unit where
  Transition := Move
  transitionFintype
    | .start => inferInstanceAs (Fintype Bool)
    | .loop => inferInstanceAs (Fintype Unit)
  prob
    | .start, _ => 1 / 2
    | .loop, _ => 1
  prob_nonneg
    | .start, _ => by norm_num
    | .loop, _ => zero_le_one
  sum_prob
    | .start => by
      change ∑ _t : Bool, (1 / 2 : ℝ) = 1
      norm_num
    | .loop => by
      change ∑ _t : Unit, (1 : ℝ) = 1
      simp
  emit
    | .start => fun t : Bool => if t then 0 else Finsupp.single () 1
    | .loop => fun _ => 0
  next
    | .start => fun t : Bool => if t then none else some .loop
    | .loop => fun _ => some .loop

/-- The rule `S` is replaced, and its visits start at the start state. -/
def start : Unit → Option State := fun _ => some .start

/-- There is no run from the state `loop`: no sequence of transitions from it stops. -/
theorem isEmpty_run_loop : IsEmpty (automaton.Run .loop) := by
  refine ⟨fun r => ?_⟩
  have key : ∀ {i : State} (_ : automaton.Run i), i ≠ .loop := by
    intro i r
    induction r with
    | @stop i t h =>
      rintro rfl
      exact nomatch (h : some State.loop = none)
    | @step i j t h r ih =>
      rintro rfl
      exact ih (Option.some.inj (h : some State.loop = some j)).symm
  exact key r rfl

/-- The one run from the start state that stops. -/
def stopRun : automaton.Run .start := .stop (A := automaton) (i := .start) true rfl

/-- Every run from the start state is the one that stops at once. -/
theorem eq_stopRun (r : automaton.Run .start) : r = stopRun := by
  cases r with
  | stop t h =>
    cases (t : Bool) with
    | true => rfl
    | false => exact nomatch (h : some State.loop = none)
  | @step j _ t h r =>
    cases (t : Bool) with
    | true => exact nomatch (h : none = some _)
    | false =>
      obtain rfl := Option.some.inj (h : some State.loop = some _)
      exact isEmpty_run_loop.elim r

/-- A sum over the runs from the start state has one term. -/
theorem tsum_run_start (F : automaton.Run .start → ℝ≥0∞) : ∑' r, F r = F stopRun :=
  tsum_eq_single _ fun r hr => (hr (eq_stopRun r)).elim

theorem ofReal_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem mass_stopRun : stopRun.mass = 2⁻¹ := ofReal_half

/-- **The automaton stops with probability `1/2`.** -/
theorem stopMass_start : automaton.stopMass .start = 2⁻¹ := by
  rw [ChildAutomaton.stopMass, tsum_run_start, mass_stopRun]

/-- The rows of `S → ε` at a constant `c`. -/
def rowAt (c : ℝ≥0∞) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun _ _ => c

theorem law_rows : law.rows = rowAt 1 := by
  funext R p
  exact PMF.pure_apply_self _

/-- A sum over the productions of `S`, on the skeleton `S → ε`, has one term. -/
theorem tsum_production {R : Unit} (F : skeleton.Production R → ℝ≥0∞) : ∑' p, F p = F () :=
  haveI : Unique (skeleton.Production R) := inferInstanceAs (Unique Unit)
  (hasSum_unique F).tsum_eq

/-- The law of the references at the constant row is `c` times the automaton's row from its start
state over the mass `1/2` of that row. Here the skeleton is `S → ε` at the constant row `c`. -/
theorem countVectorLaw_rowAt (c : ℝ≥0∞) (R : Unit) (b : Unit →₀ ℕ) :
    skeleton.countVectorLaw (rowAt c) R b = c * (automaton.rowLaw .start b / 2⁻¹) := by
  rw [ChildAutomaton.rowLaw, tsum_run_start, mass_stopRun, countVectorLaw]
  rw [tsum_production]
  change ({p : Unit | (0 : Unit →₀ ℕ) = b}.indicator (fun _ => c) ()) =
    c * ((if (0 : Unit →₀ ℕ) = b then 2⁻¹ else 0) / 2⁻¹)
  by_cases hb : (0 : Unit →₀ ℕ) = b
  · rw [if_pos hb, Set.indicator_of_mem (by exact hb),
      ENNReal.div_self (by simp) (by simp), mul_one]
  · rw [if_neg hb, Set.indicator_of_notMem (by exact hb), ENNReal.zero_div, mul_zero]

/-- The new skeleton: helper rules along the automaton in place of the production of `S`. -/
abbrev newSkeleton : CountableSkeleton (Unit ⊕ State) := skeleton.withHelperRules automaton start

/-- The rows on the new skeleton; the old row does not enter. -/
abbrev newRows : ∀ x, newSkeleton.Production x → ℝ≥0∞ :=
  skeleton.withHelperRulesRows automaton start (rowAt 2⁻¹)

theorem newRows_eq (c : ℝ≥0∞) :
    skeleton.withHelperRulesRows automaton start (rowAt c) = newRows := by
  funext x p
  cases x <;> rfl

/-- The old finishing probability is the mass of the row. Here the skeleton is `S → ε` at the
constant row `c`. -/
theorem extinctionVector_rowAt (c : ℝ≥0∞) (R : Unit) :
    skeleton.extinctionVector (rowAt c) R = c := by
  rw [← generatingMap_extinctionVector, generatingMap_apply, tsum_production]
  change c * (0 : Unit →₀ ℕ).prod _ = c
  rw [Finsupp.prod_zero_index, mul_one]

/-- With helper rules the finishing probability at `S` is `1/2`. Here the skeleton is the new one,
at the rows `newRows`. -/
theorem extinctionVector_newRows : newSkeleton.extinctionVector newRows (.inl ()) = 2⁻¹ := by
  refine (extinctionVector_withHelperRules (fun R i h => ?_) ()).trans (extinctionVector_rowAt _ _)
  obtain rfl := Option.some.inj h
  funext b
  rw [countVectorLaw_rowAt, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- One step of the old mean matrix is zero. Here the skeleton is `S → ε` at the constant row `c`.
-/
theorem meanMatrix_rowAt_smul (c : ℝ≥0∞) (y : Unit → ℝ≥0∞) :
    skeleton.meanMatrix (rowAt c) • y = 0 := by
  funext R
  rw [meanMatrix_smul_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  change c * ∑ S ∈ (0 : Unit →₀ ℕ).support, _ = 0
  simp

/-- The old potential of a function is the function. Here the skeleton is `S → ε` at the constant
row `c`. -/
theorem potential_rowAt (c : ℝ≥0∞) (d : Unit → ℝ≥0∞) :
    (skeleton.meanMatrix (rowAt c)).potential d = d := by
  rw [NonnegKernel.potential_eq, meanMatrix_rowAt_smul, add_zero]

/-- The old expected number of nodes at `S` is `1`. Here the skeleton is `S → ε` at the constant row
`c`. -/
theorem treeLawVisitation_rowAt (c : ℝ≥0∞) :
    skeleton.treeLawVisitation (rowAt c) () () = 1 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply_eq_potential, potential_rowAt]
  simp

/-- One step of the new mean matrix at `S`. Here the skeleton is the new one, at the rows `newRows`.
-/
theorem meanMatrix_newRows_smul_inl (y : Unit ⊕ State → ℝ≥0∞) :
    (newSkeleton.meanMatrix newRows • y) (.inl ()) = y (.inr .start) :=
  meanMatrix_withHelperRules_smul_inl y ()

/-- One step of the new mean matrix at the start state: half the sum of the values at `S` and at the
state `loop`. Here the skeleton is the new one, at the rows `newRows`. -/
theorem meanMatrix_newRows_smul_start (y : Unit ⊕ State → ℝ≥0∞) :
    (newSkeleton.meanMatrix newRows • y) (.inr .start) =
      2⁻¹ * (y (.inl ()) + y (.inr .loop)) := by
  rw [meanMatrix_withHelperRules_smul_inr]
  change ∑ t : Bool, _ = _
  rw [Fintype.sum_bool]
  change ENNReal.ofReal (1 / 2) * (((0 : Unit →₀ ℕ).sum fun S k => (k : ℝ≥0∞) * y (.inl S)) + 0) +
    ENNReal.ofReal (1 / 2) * (((Finsupp.single () (1 : ℕ)).sum fun S k => (k : ℝ≥0∞) * y (.inl S)) +
      y (.inr .loop)) = _
  rw [ofReal_half, Finsupp.sum_single_index (by simp)]
  simp

/-- One step of the new mean matrix at the state `loop`, which is never left. Here the skeleton is
the new one, at the rows `newRows`. -/
theorem meanMatrix_newRows_smul_loop (y : Unit ⊕ State → ℝ≥0∞) :
    (newSkeleton.meanMatrix newRows • y) (.inr .loop) = y (.inr .loop) := by
  rw [meanMatrix_withHelperRules_smul_inr]
  change ∑ t : Unit, ENNReal.ofReal 1 *
    (((0 : Unit →₀ ℕ).sum fun S k => (k : ℝ≥0∞) * y (.inl S)) + y (.inr .loop)) = _
  simp

/-- The three equations of a total over the nodes of the new skeleton, at `S`, at the start state
and at the state `loop`. Here the rows are `newRows`. -/
theorem potential_newRows (f : Unit ⊕ State → ℝ≥0∞) :
    let Y := (newSkeleton.meanMatrix newRows).potential f
    Y (.inl ()) = f (.inl ()) + Y (.inr .start) ∧
    Y (.inr .start) = f (.inr .start) + 2⁻¹ * (Y (.inl ()) + Y (.inr .loop)) ∧
    Y (.inr .loop) = f (.inr .loop) + Y (.inr .loop) := by
  intro Y
  have h : Y = f + newSkeleton.meanMatrix newRows • Y := NonnegKernel.potential_eq _ f
  refine ⟨(congrFun h _).trans ?_, (congrFun h _).trans ?_, (congrFun h _).trans ?_⟩
  · rw [Pi.add_apply, meanMatrix_newRows_smul_inl]
  · rw [Pi.add_apply, meanMatrix_newRows_smul_start]
  · rw [Pi.add_apply, meanMatrix_newRows_smul_loop]

/-- With helper rules the expected number of nodes at `S` is `2`. Here the skeleton is the new one,
at the rows `newRows`. -/
theorem treeLawVisitation_newRows :
    newSkeleton.treeLawVisitation newRows (.inl ()) (.inl ()) = 2 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply_eq_potential]
  set f : Unit ⊕ State → ℝ≥0∞ := fun x => (1 : NonnegKernel (Unit ⊕ State)) x (.inl ()) with hf
  have hf0 : f (.inl ()) = 1 := by classical simp [hf, NonnegKernel.one_apply]
  have hf1 : ∀ i, f (.inr i) = 0 := fun i => by classical simp [hf, NonnegKernel.one_apply]
  have hhalf : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  have hle : (newSkeleton.meanMatrix newRows).potential f (.inl ()) ≤ 2 := by
    refine NonnegKernel.potential_le_of_le _
      (y := Sum.elim (fun _ => 2) fun i => match i with | .start => 1 | .loop => 0)
      (fun x => ?_) (.inl ())
    rcases x with ⟨⟩ | (_ | _)
    · rw [Pi.add_apply, meanMatrix_newRows_smul_inl, hf0]
      exact one_add_one_eq_two.le
    · rw [Pi.add_apply, meanMatrix_newRows_smul_start, hf1, zero_add]
      simp [hhalf]
    · rw [Pi.add_apply, meanMatrix_newRows_smul_loop, hf1, zero_add]
  obtain ⟨h1, h2, h3⟩ := potential_newRows f
  set Y := (newSkeleton.meanMatrix newRows).potential f
  refine le_antisymm hle ?_
  rw [hf0] at h1
  rw [hf1, zero_add] at h2
  have hge : 1 + 2⁻¹ * Y (.inl ()) ≤ Y (.inl ()) := by
    conv_rhs => rw [h1, h2]
    gcongr
    exact le_self_add
  have hne : Y (.inl ()) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  lift Y (.inl ()) to ℝ≥0 using hne with a
  have : (1 : ℝ≥0) + 2⁻¹ * a ≤ a := by
    have := hge
    rw [← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero] at this
    exact_mod_cast this
  have h4 : (1 : ℝ) + 2⁻¹ * a ≤ a := by exact_mod_cast this
  have h5 : (2 : ℝ) ≤ a := by linarith
  exact_mod_cast h5

/-- With helper rules the expected charge at `S` is infinite, at every positive charge. Here the
skeleton is the new one, at the rows `newRows`. -/
theorem expectedCharge_newRows {γ' : ∀ x, newSkeleton.Production x → ℝ≥0}
    (hγ' : newSkeleton.IsPositiveCharge γ') :
    newSkeleton.expectedCharge γ' newRows (.inl ()) = ⊤ := by
  obtain ⟨h1, h2, h3⟩ := potential_newRows (newSkeleton.chargePerNode γ' newRows)
  rw [expectedCharge]
  set Y := (newSkeleton.meanMatrix newRows).potential (newSkeleton.chargePerNode γ' newRows)
  have hpos : newSkeleton.chargePerNode γ' newRows (.inr .loop) ≠ 0 := by
    have h : newSkeleton.chargePerNode γ' newRows (.inr .loop) =
        ∑ t : Unit, ENNReal.ofReal 1 * (γ' (.inr .loop) (ULift.up t) : ℝ≥0∞) :=
      tsum_withHelperRulesRows_inr fun p => (γ' _ p : ℝ≥0∞)
    rw [h]
    simpa using (hγ' (.inr .loop) (ULift.up ())).ne'
  have hloop : Y (.inr .loop) = ⊤ := by
    by_contra hne
    exact hpos ((ENNReal.add_left_inj hne).1 (h3.symm.trans (zero_add _).symm))
  rw [h1, h2, hloop]
  simp

/-- The old expected charge is finite at every charge and every finite constant row. Here the
skeleton is `S → ε` at the constant row `c`. -/
theorem expectedCharge_rowAt_ne_top {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (γ : ∀ R, skeleton.Production R → ℝ≥0) (R : Unit) :
    skeleton.expectedCharge γ (rowAt c) R ≠ ⊤ := by
  rw [expectedCharge, potential_rowAt, chargePerNode_apply, tsum_production]
  exact ENNReal.mul_ne_top hc ENNReal.coe_ne_top

/-- **Helper rules along an automaton that may never stop, at the automaton's row.** The law of the
references of `S` is the automaton's row, of mass `1/2`. The finishing probability is kept; the
expected number of nodes at `S` goes from `1` to `2`, and the expected charge from finite, at every
charge on the old skeleton, to infinite, at every positive charge on the new one. Here the old
skeleton is `S → ε` at the constant row `1/2`, and the new one is at the rows `newRows`. -/
theorem runRow_not_keeps :
    (∀ R i, start R = some i → skeleton.countVectorLaw (rowAt 2⁻¹) R = automaton.rowLaw i) ∧
    automaton.stopMass .start = 2⁻¹ ∧
    skeleton.extinctionVector (rowAt 2⁻¹) () = 2⁻¹ ∧
    newSkeleton.extinctionVector newRows (.inl ()) = 2⁻¹ ∧
    skeleton.treeLawVisitation (rowAt 2⁻¹) () () = 1 ∧
    newSkeleton.treeLawVisitation newRows (.inl ()) (.inl ()) = 2 ∧
    (∀ γ, skeleton.expectedCharge γ (rowAt 2⁻¹) () ≠ ⊤) ∧
    ∀ γ', newSkeleton.IsPositiveCharge γ' →
      newSkeleton.expectedCharge γ' newRows (.inl ()) = ⊤ := by
  refine ⟨fun R i h => ?_, stopMass_start, extinctionVector_rowAt _ _, extinctionVector_newRows,
    treeLawVisitation_rowAt _, treeLawVisitation_newRows,
    fun γ => expectedCharge_rowAt_ne_top (by simp) γ (), fun γ' => expectedCharge_newRows⟩
  obtain rfl := Option.some.inj h
  funext b
  rw [countVectorLaw_rowAt, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- **Helper rules along an automaton that may never stop, at a law.** The law of the references of
`S` is the automaton's row given that it stops. The finishing probability at `S` goes from `1` to
`1/2`, the expected number of nodes at `S` from `1` to `2`, and the expected charge from finite, at
every charge on the old skeleton, to infinite, at every positive charge on the new one. Here the old
skeleton is `S → ε` at its law, and the new one is at the law with helper rules that this law gives.
-/
theorem law_not_keeps :
    (∀ R b, skeleton.countVectorLaw law.rows R b =
      automaton.rowLaw .start b / automaton.stopMass .start) ∧
    automaton.stopMass .start = 2⁻¹ ∧
    skeleton.extinctionVector law.rows () = 1 ∧
    newSkeleton.extinctionVector (law.withHelperRules automaton start).rows (.inl ()) = 2⁻¹ ∧
    skeleton.treeLawVisitation law.rows () () = 1 ∧
    newSkeleton.treeLawVisitation (law.withHelperRules automaton start).rows
      (.inl ()) (.inl ()) = 2 ∧
    (∀ γ, skeleton.expectedCharge γ law.rows () ≠ ⊤) ∧
    ∀ γ', newSkeleton.IsPositiveCharge γ' →
      newSkeleton.expectedCharge γ' (law.withHelperRules automaton start).rows (.inl ()) = ⊤ := by
  rw [ProperLaw.rows_withHelperRules, law_rows, newRows_eq]
  exact ⟨fun R b => by rw [countVectorLaw_rowAt, one_mul, stopMass_start], stopMass_start,
    extinctionVector_rowAt _ _, extinctionVector_newRows, treeLawVisitation_rowAt _,
    treeLawVisitation_newRows, fun γ => expectedCharge_rowAt_ne_top (by simp) γ (),
    fun γ' => expectedCharge_newRows⟩

end HelperRuleReplacementWitness

end CountableSkeleton

end PricedGrammars
