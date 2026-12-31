/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Conditional rows below a fresh start with a supplied start row

Let `𝒜` be a tree automaton over a grammar `G`, `P` a law of `G` and `P_𝒜(R, q)` its evaluation
probabilities (`evalProb`). The constrained grammar of `𝒜` has a fresh start whose production `q`
references the copy `⟨s, q⟩`, one per state, of which the accepting ones are kept. Below the
fresh start the rows of `P` conditioned on the state are `P(p|R)·Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)` at
a production `⟨p, c⟩` of the copy `⟨R, q⟩`. The conditional rows (`conditionalRawRows`) fix the
start row to `P_𝒜(s, q) / Σ_{q' accepting} P_𝒜(s, q')`; this file lets the start row be supplied.

## Main definitions

* `TreeAutomaton.startRowRawRows` — the conditional rows below the fresh start with a supplied start
  row, on the product skeleton with a fresh start.
* `TreeAutomaton.startRowRows` — the same, read on the constrained grammar (its restriction along
  the transitions, formed when the constraint is not refused).
* `TreeAutomaton.rootStateStartRow` — the start row
  `P_𝒜(s, q)·f(q) / Σ_{q' accepting} P_𝒜(s, q')·f(q')` of a factor `f` on the states.
* `TreeAutomaton.liftedCharge` — the charge carried by copying onto the constrained grammar, with
  one value at every fresh start production.
* `TreeAutomaton.keepAccepting` — the automaton with its accepting states restricted to a kept set.

## Main results

* `TreeAutomaton.startRowRawRows_evalProb` — at the start row
  `P_𝒜(s, q) / Σ_{q' accepting} P_𝒜(s, q')` the supplied rows are the conditional rows;
  `startRowRows_rootStateStartRow_one` — the same at the factor `1`.
* `TreeAutomaton.sum_rootStateStartRow` — the start row of a factor sums to one over the accepting
  states when its normaliser does not vanish.
* `TreeAutomaton.isPositiveCharge_liftedCharge` — the lifted charge is positive when the charge of
  `G` and the start value are.
* `TreeAutomaton.evalState_keepAccepting`, `evalProb_keepAccepting` — restricting the accepting
  states changes neither the state of a derivation nor the evaluation probabilities.
* `TreeAutomaton.isProperLaw_startRowLaw_rootStateStartRow`,
  `TreeAutomaton.isPositiveLaw_startRowLaw_rootStateStartRow` — at the start row of a factor
  positive on the accepting states the rows are proper and strictly positive, for a proper, strictly
  positive, subcritical law `P` and every tree automaton whose constraint is not refused.
* `TreeAutomaton.prob_startRowRows_rootStateStartRow_of_constrainedForget` — under such a law `P`,
  the likelihood of a derivation of the constrained grammar forgotten to `τ`, `q` the state of `τ`,
  is `f(q)·P(τ) / Σ_{q' accepting} P_𝒜(s, q')·f(q')`.

## Modeling decisions

* **Pricing coordinates.** The rows here name a target law; nothing here installs them. What a
  grammar installs is a share vector: the chart's read-off (`chartInv`) of such a law at a positive
  charge of the constrained grammar, whose pricing output is the law. The start
  row is never an edit of probabilities of `G`.
* **One start value.** The fresh start productions differ only by the copy they reference, so the
  lifted charge gives all of them one value `γ₀`; the `constrainedProdFun` takes a function
  of the state and is read here at a constant.
* **A start row is a function of the state.** The product skeleton is formed over a nonempty
  state type with one fresh start production per state; the kept family keeps those of the
  accepting states. A start row `ν` (and the start row of a factor) is therefore a function on all
  the states, and its values off the accepting states are read by no production of the
  constrained grammar.
* **Masking the start is shrinking the accepting set.** The fresh start of the constrained grammar
  keeps one production per accepting state, so the kept family of `keepAccepting F` is that of `𝒜`
  with the fresh start productions cut to the accepting states in `F`, and the constrained grammar
  of `keepAccepting F` is the restriction of the same product skeleton along it.

## Scope

Definitions, their unfolding, the agreement with the conditional rows, the normalisation
of the start row and the positivity of the lifted charge; at the start row of a factor, the rows
are proper and strictly positive, and the likelihood of a derivation is read through forgetting.
That those rows are subcritical, and the law their derivation law forgets to, are not proved here.

## Tags

tree automaton, constrained grammar, conditional law, start row, lifted charge, mask
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

section StartRow

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-! ### The conditional rows with a supplied start row -/

/-- **The conditional rows with a supplied start row `ν`**, on the product skeleton with a fresh
start: the value `ν q` at the fresh start production `q`; at a production `⟨p, c⟩` of the copy
`⟨R, q⟩`, the rows of the law `P` conditioned on the state, `P(p|R)·Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)`
with `P_𝒜` the evaluation probabilities of `P` under the tree automaton `𝒜`. The rows name a target
law, never installed as rows. The start row is defined at every state and read at the accepting
ones: the values of `ν` off the accepting states are read by no production of the constrained
grammar. JUNK VALUE: `0` at a copy where `P_𝒜(R, q)` vanishes (under a proper, strictly positive,
subcritical law no derivation follows the transitions from such a copy,
`evalProb_pos_of_isMaskProductive`). -/
noncomputable def startRowRawRows (s : V) (P : G.ProdFun)
    (ν : Q → ℝ) : (productStart G Q s).ProdFun :=
  (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun (stateTarget s)
    (replicateCondRows P (𝒜.evalProb P)) ν

/-- The supplied rows at a fresh start production are the supplied start row. -/
@[simp]
theorem startRowRawRows_none (s : V) (P : G.ProdFun) (ν : Q → ℝ)
    (q : (productStart G Q s).Production none) : 𝒜.startRowRawRows s P ν none q = ν q := rfl

/-- The supplied rows below the fresh start are the rows `P` conditioned on the state, whatever the
start row. -/
@[simp]
theorem startRowRawRows_some (s : V) (P : G.ProdFun) (ν : Q → ℝ)
    (x : Σ _ : V, Q) (e : (productStart G Q s).Production (some x)) :
    𝒜.startRowRawRows s P ν (some x) e =
      P x.1 e.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1 S), 𝒜.evalProb P y.1 (e.2 y)) /
        𝒜.evalProb P x.1 x.2 := rfl

/-- **At the start row** `P_𝒜(s, q) / Σ_{q' accepting} P_𝒜(s, q')` the rows with a supplied start
row are the conditional rows given acceptance. Here `P_𝒜(s, q)` is the evaluation probability of the
state `q` from the start `s`, for the rows `P` and the tree automaton `𝒜`. -/
theorem startRowRawRows_evalProb (s : V) (P : G.ProdFun) :
    𝒜.startRowRawRows s P
        (fun q => 𝒜.evalProb P s q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q') =
      𝒜.conditionalRawRows s P := by
  funext x e
  cases x with
  | none => rfl
  | some x => rfl

/-- **The conditional rows with a supplied start row `ν`**, read on the constrained grammar (the
restriction of the product skeleton along the transitions), formed when the constraint is not
refused (`hs`). This is the law on which the chart's entry conditions and the chart are read. It
inherits the junk values of `startRowRawRows`; the values of `ν` off the accepting states are not
read. -/
noncomputable def startRowRows (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) (ν : Q → ℝ) :
    (𝒜.constrainedGrammar s hs).ProdFun :=
  (productStart G Q s).keptProdFun (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs) (𝒜.startRowRawRows s P ν)

/-- Unfolding the rows with a supplied start row on the constrained grammar. Here the constraint of
the tree automaton `𝒜` is not refused at the start `s`. -/
@[simp]
theorem startRowRows_apply (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) (ν : Q → ℝ)
    (x : 𝒜.ConstrainedRule s hs)
    (e : (𝒜.constrainedGrammar s hs).Production x) :
    𝒜.startRowRows s hs P ν x e = 𝒜.startRowRawRows s P ν x.1 e.1 := rfl

/-! ### The start row of a factor on the root state -/

omit [Nonempty Q] in
/-- **The start row of a factor `f` on the root state**: at the state `q`,
`P_𝒜(s, q)·f(q) / Σ_{q' accepting} P_𝒜(s, q')·f(q')`, with `P_𝒜` the evaluation probabilities of `P`
under the tree automaton `𝒜`. It is the start row of the law on accepted derivations whose
probability of `τ` is proportional to `f(q)·P(τ)`, `q` the state of `τ`; it names a target law and
is never installed as rows (the installed object is the share vector the chart reads off the
resulting law). It is defined at every state and read at the accepting ones: its values off the
accepting states are read by no production of the constrained grammar. JUNK VALUE: `0` at every
state when the normaliser `Σ P_𝒜(s, ·)·f` vanishes. -/
noncomputable def rootStateStartRow (s : V) (P : G.ProdFun) (f : Q → ℝ) : Q → ℝ :=
  fun q => 𝒜.evalProb P s q * f q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * f q'

omit [Nonempty Q] in
/-- Unfolding the start row of a factor. -/
theorem rootStateStartRow_apply (s : V) (P : G.ProdFun) (f : Q → ℝ) (q : Q) :
    𝒜.rootStateStartRow s P f q =
      𝒜.evalProb P s q * f q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * f q' := rfl

omit [Nonempty Q] in
/-- **The start row of a factor sums to one** over the accepting states when its normaliser does
not vanish. -/
theorem sum_rootStateStartRow (s : V) (P : G.ProdFun) (f : Q → ℝ)
    (h : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * f q ≠ 0) :
    ∑ q ∈ 𝒜.accepting, 𝒜.rootStateStartRow s P f q = 1 := by
  simp only [rootStateStartRow_apply]
  rw [← Finset.sum_div, div_eq_one_iff_eq h]

omit [Nonempty Q] in
/-- At the factor `1` the start row of a factor is the start row
`P_𝒜(s, q) / Σ_{q' accepting} P_𝒜(s, q')`. Here `P_𝒜(s, q)` is the evaluation probability of the
state `q` from the start `s`, for the rows `P` and the tree automaton `𝒜`. -/
theorem rootStateStartRow_one (s : V) (P : G.ProdFun) :
    𝒜.rootStateStartRow s P (fun _ => 1) =
      fun q => 𝒜.evalProb P s q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' := by
  funext q
  simp only [rootStateStartRow_apply, mul_one]

/-- **At the factor `1`** the rows with the start row of a factor are the conditional rows given
acceptance, on the constrained grammar. Here the constraint of the tree automaton `𝒜` is not refused
at the start `s`. -/
theorem startRowRows_rootStateStartRow_one (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) :
    𝒜.startRowRows s hs P (𝒜.rootStateStartRow s P fun _ => 1) = 𝒜.conditionalRows s hs P := by
  rw [rootStateStartRow_one]
  unfold startRowRows conditionalRows
  rw [startRowRawRows_evalProb]

/-! ### The charge lifted by copying -/

/-- **The charge lifted by copying** onto the constrained grammar: a production `⟨p, c⟩` of a
copy `⟨R, q⟩` carries the charge `γ(p)` of the production it copies, and every fresh start
production the one value `γ₀`. It is the carried production function
`constrainedProdFun s hs γ (fun _ => γ₀)`, formed when the constraint is not refused (`hs`). No
junk value. -/
noncomputable def liftedCharge (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) (γ : G.ProdFun)
    (γ₀ : ℝ) :
    (𝒜.constrainedGrammar s hs).ProdFun :=
  𝒜.constrainedProdFun s hs γ fun _ => γ₀

/-- **The lifted charge is positive** when the charge of `G` and the start value are. Here the
constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem isPositiveCharge_liftedCharge (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (𝒜.constrainedGrammar s hs).IsPositiveCharge (𝒜.liftedCharge s hs γ γ₀) := by
  rintro ⟨x, h⟩ e
  cases x with
  | none => exact hγ₀
  | some x => exact hγ x.1 e.1.1

/-- **The lifted charge of an admissible grammar is positive** at every positive start value. Here
the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem isPositiveCharge_liftedCharge_of_isAdmissibleGrammar (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (𝒜.constrainedGrammar s hs).IsPositiveCharge (𝒜.liftedCharge s hs γ γ₀) :=
  𝒜.isPositiveCharge_liftedCharge s hs hadm.charge_pos hγ₀

end StartRow

/-! ### Restricting the accepting states -/

section Keep

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type} [DecidableEq Q]
  (𝒜 : G.TreeAutomaton Q)

/-- **The automaton with its accepting states restricted to a kept set** `F`: the same transition,
the accepting states `𝒜.accepting ∩ F`. The kept family of its constraint is that of `𝒜` with the
fresh start productions cut to the accepting states in `F`. No junk value. -/
def keepAccepting (F : Finset Q) : G.TreeAutomaton Q where
  step := 𝒜.step
  accepting := 𝒜.accepting ∩ F

/-- The accepting states of the restricted automaton. -/
@[simp]
theorem keepAccepting_accepting (F : Finset Q) :
    (𝒜.keepAccepting F).accepting = 𝒜.accepting ∩ F := rfl

/-- The restricted automaton has the same transition. -/
@[simp]
theorem keepAccepting_step (F : Finset Q) : (𝒜.keepAccepting F).step = 𝒜.step := rfl

/-- Restricting the accepting states does not change the state of a derivation. -/
@[simp]
theorem evalState_keepAccepting (F : Finset Q) {R : V} (τ : G.Derivation R) :
    (𝒜.keepAccepting F).evalState τ = 𝒜.evalState τ := by
  induction τ with
  | node p ch ih =>
    simp only [evalState, ih, keepAccepting_step]

end Keep

section KeepEval

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

/-- Restricting the accepting states does not change the evaluation probabilities. -/
@[simp]
theorem evalProb_keepAccepting (F : Finset Q) (P : G.ProdFun) :
    (𝒜.keepAccepting F).evalProb P = 𝒜.evalProb P := rfl

open MeasureTheory in
open scoped ENNReal NNReal in
/-- No production of the constrained grammar references its fresh start. Here the constraint of the
tree automaton `𝒜` is not refused at the start `s`. -/
theorem constrainedGrammar_mult_constrainedStart {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs)
    (e : (𝒜.constrainedGrammar s hs).Production R) :
    (𝒜.constrainedGrammar s hs).mult R e (𝒜.constrainedStart s hs) = (0 : ℕ) := by
  obtain ⟨y, hy⟩ := R
  cases y with
  | none =>
    exact (Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
      (stateTarget s) e.1 _).trans (if_neg (Option.some_ne_none _).symm)
  | some x => rfl

end KeepEval

section StartRowLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P) {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s)
  {f : Q → ℝ} (hf : ∀ q ∈ 𝒜.accepting, 0 < f q)
include hP hsub hpos hrefuse hf

/-- **The rows of a factor on the root state are a proper law** on the constrained grammar, for a
factor positive on the accepting states. Here `P` is proper, strictly positive and subcritical, and
the constraint `𝒜` is not refused at the start `s`. -/
theorem isProperLaw_startRowLaw_rootStateStartRow :
    (𝒜.constrainedGrammar s
        hrefuse).IsProperLaw
      (𝒜.startRowRows s hrefuse P
        (𝒜.rootStateStartRow s P f)) := by
  have hZ := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse hf
  have hβ0 := 𝒜.zero_le_evalProb P
  have hcond := 𝒜.isProperLaw_conditionalRows hP hsub hrefuse hpos
  refine ⟨fun R e => ?_, fun R => ?_⟩
  · obtain ⟨y, hy⟩ := R
    cases y with
    | none =>
      exact div_nonneg (mul_nonneg (hβ0 _ _)
        (hf _ ((mem_keptProductiveMask _ _).1 e.2).1).le) hZ.le
    | some x => exact hcond.1 ⟨some x, hy⟩ e
  · obtain ⟨y, hy⟩ := R
    cases y with
    | none =>
      change ∑ e : (𝒜.constrainedGrammar s hrefuse).Production ⟨none, hy⟩,
        𝒜.rootStateStartRow s P f e.1 = 1
      rw [𝒜.sum_constrainedGrammar_production s _ ⟨none, hy⟩
        (fun e => 𝒜.rootStateStartRow s P f e) fun e hek he => ?_]
      · exact 𝒜.sum_rootStateStartRow s P f hZ.ne'
      · change 𝒜.evalProb P s e * f e / _ = 0
        have hng : ¬ ∀ S, (productStart G Q s).mult none e S ≠ 0 →
            (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) S :=
          fun hall => he ((mem_keptProductiveMask _ _).2 ⟨hek, hall⟩)
        simp only [not_forall] at hng
        obtain ⟨S, hS, hng⟩ := hng
        have hS' : S = some ⟨s, e⟩ := by
          by_contra hne
          exact hS ((Skeleton.addStart_mult_none (ι := Q) _ _ e S).trans (if_neg hne))
        subst hS'
        rw [𝒜.evalProb_eq_zero_of_not_isMaskProductive hP hsub fun h =>
          hng ((𝒜.isMaskProductive_productStart_some_iff s).2 h), zero_mul, zero_div]
    | some x => exact hcond.2 ⟨some x, hy⟩

/-- **The rows of a factor on the root state are strictly positive** on the constrained grammar, for
a factor positive on the accepting states. Here `P` is proper, strictly positive and subcritical,
and the constraint `𝒜` is not refused at the start `s`. -/
theorem isPositiveLaw_startRowLaw_rootStateStartRow :
    (𝒜.constrainedGrammar s
        hrefuse).IsPositiveLaw
      (𝒜.startRowRows s hrefuse P
        (𝒜.rootStateStartRow s P f)) := by
  have hZ := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse hf
  have hcond := 𝒜.isPositiveLaw_conditionalRows hP hsub hrefuse hpos
  intro R e
  obtain ⟨y, hy⟩ := R
  cases y with
  | none =>
    change 0 < 𝒜.evalProb P s e.1 * f e.1 / _
    refine div_pos (mul_pos ?_ (hf _ ((mem_keptProductiveMask _ _).1 e.2).1)) hZ
    have hg := ((mem_keptProductiveMask _ _).1 e.2).2 (some ⟨s, e.1⟩) (by
      exact ne_of_eq_of_ne
        ((Skeleton.addStart_mult_none (ι := Q) _ _ e.1 _).trans (if_pos rfl))
        one_ne_zero)
    exact 𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos
      ((𝒜.isMaskProductive_productStart_some_iff s).1 hg)
  | some x => exact hcond ⟨some x, hy⟩ e

end StartRowLaw

section Forget

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **Rows with a supplied start row, along forgetting**: a derivation of the constrained grammar
forgotten to `τ` applies the fresh production of the state `q` of `τ` above a part whose likelihood
`X` does not depend on the start row, so its likelihood is `ν(q)·X` for every start row `ν`. Here
the rows below the fresh start are the conditional rows of `P`, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem exists_prob_startRowRows_eq_mul (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (P : G.ProdFun)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting}, 𝒜.evalState τ = some q.1 ∧ ∃ X : ℝ,
      ∀ ν : Q → ℝ, τ'.prob (𝒜.startRowRows s hs P ν) = ν q * X := by
  obtain ⟨q, ρ, h₁, hT, h₃⟩ := 𝒜.exists_of_constrainedForget_eq_some s hs h
  refine ⟨q, ?_, (ρ.uses.map fun u => replicateCondRows P (𝒜.evalProb P) u.1 u.2).prod,
    fun ν => ?_⟩
  · rw [← h₃]
    exact 𝒜.evalState_forget_replicate _ ρ hT
  · have e₁ : τ'.prob (𝒜.startRowRows s hs P ν) =
        ((τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)).map
          fun v => 𝒜.startRowRawRows s P ν v.1 v.2).prod := by
      rw [Derivation.prob_eq, Multiset.map_map]
      rfl
    rw [e₁, h₁, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
    rfl

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)
include hP hsub hpos

/-- **Rows with a supplied start row `ν` give a derivation of the constrained grammar the likelihood
`ν(q)·P(τ) / P_𝒜(s, q)`** of its forgotten derivation `τ`, `q` the state of `τ` (and
`P_𝒜(s, q) > 0`), for a proper, strictly positive, subcritical law `P` of a grammar. Here
`P_𝒜(s, q)` is the evaluation probability of the state `q` from the start `s`, for the rows `P` and
the tree automaton `𝒜`, and the constraint of `𝒜` is not refused at `s`. -/
theorem prob_startRowRows_mul_evalProb (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting}, 𝒜.evalState τ = some q.1 ∧ 0 < 𝒜.evalProb P s q.1 ∧
      ∀ ν : Q → ℝ,
        τ'.prob (𝒜.startRowRows s hs P ν) * 𝒜.evalProb P s q.1 = ν q * τ.prob P := by
  obtain ⟨q, hq, X, hX⟩ := 𝒜.exists_prob_startRowRows_eq_mul s hs P h
  have hZ := 𝒜.sum_evalProb_accepting_pos hP hsub hs hpos
  have hc := 𝒜.prob_conditionalRows_of_constrainedForget hP hsub hpos s hs h
  have hcX : τ'.prob (𝒜.conditionalRows s hs P) =
      𝒜.evalProb P s q.1 * X / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' := by
    rw [← 𝒜.startRowRows_rootStateStartRow_one s hs P, hX, rootStateStartRow_apply]
    simp only [mul_one]
    ring
  have hβX : 𝒜.evalProb P s q.1 * X = τ.prob P :=
    ((div_left_inj' hZ.ne').1 (hcX.symm.trans hc))
  have hτ := RootConditioning.prob_pos hpos τ
  have hβ : 0 < 𝒜.evalProb P s q.1 := by
    rcases (𝒜.zero_le_evalProb _ s q.1).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hβX
      linarith
  refine ⟨q, hq, hβ, fun ν => ?_⟩
  rw [hX, ← hβX]
  ring

/-- **The rows of a factor on the root state give a derivation of the constrained grammar the
likelihood `f(q)·P(τ) / Σ_{q' accepting} P_𝒜(s, q')·f(q')`** of its forgotten derivation `τ`, `q`
the state of `τ`: the law on accepted derivations proportional to `f(q)·P(τ)`. Here `P` is proper,
strictly positive and subcritical, and the constraint is not refused at `s`. -/
theorem prob_startRowRows_rootStateStartRow_of_constrainedForget (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (f : Q → ℝ)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting}, 𝒜.evalState τ = some q.1 ∧
      τ'.prob (𝒜.startRowRows s hs P (𝒜.rootStateStartRow s P f)) =
        f q.1 * τ.prob P / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * f q' := by
  obtain ⟨q, hq, hβ, hν⟩ := 𝒜.prob_startRowRows_mul_evalProb hP hsub hpos s hs h
  refine ⟨q, hq, mul_right_cancel₀ hβ.ne' ?_⟩
  rw [hν, rootStateStartRow_apply]
  ring

end Forget

end TreeAutomaton

end Skeleton

end PricedGrammars
