/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChildAutomatonRunTotals
public import PricedGrammars.Countable.CountVectorLaw
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.Finishing

/-!
# Helper rules in place of the productions of rules, over a whole skeleton

Where the references of a production of a rule are produced by a child automaton, the rule's
productions can be replaced by *helper rules*: one helper rule for every state of the automaton, one
production of it for every transition, which references the rules the transition emits and, unless
the automaton stops there, the helper rule of the next state. The rule itself keeps one production,
which references the helper rule of its start state. This module builds the skeleton in which this
is done at every rule of a chosen set at once, and proves that at every old rule the finishing
probability, the expected number of nodes at each old rule and the expected charge are kept, the
last two where the automaton stops almost surely from the start states, and the last for a charge
whose expected total over one visit is the old charge per node.

## Main definitions

* `CountableSkeleton.withHelperRules` — the skeleton with helper rules, on the old rules and the
  states of the automaton.
* `CountableSkeleton.withHelperRulesRows`, `CountableSkeleton.ProperLaw.withHelperRules` — the rows
  on it, and the law on it a law gives.
* `CountableSkeleton.helperVisitCharge` — the expected charge of one visit to an old rule: of its
  own node and of the helper nodes below it, over the runs that stop.

## Main results

* `CountableSkeleton.extinctionVector_withHelperRules` — the finishing probability at every old rule
  is kept, whether or not the automaton stops almost surely.
* `CountableSkeleton.treeLawVisitation_withHelperRules` — the expected number of nodes at each old
  rule is kept where the automaton stops almost surely from the start states;
  `CountableSkeleton.treeLawVisitation_le_withHelperRules` — without this it does not fall.
* `CountableSkeleton.expectedCharge_withHelperRules_eq_potential` — under the same hypothesis, and
  at every charge on the new skeleton, the expected charge from an old rule is the total over the
  old skeleton of the expected charges of the visits;
  `CountableSkeleton.expectedCharge_withHelperRules` — it is the old expected charge where the
  expected charge of a visit is the old charge per node.
* `CountableSkeleton.isFinishing_withHelperRules_iff` — the new rows finish exactly when the old
  ones do and the automaton stops almost surely from every state.
* `CountableSkeleton.ProperLaw.withHelperRules_keeps` — the three equalities for a law; a chosen
  rule's row being the automaton's row, the automaton stops almost surely from its start state.
* `CountableSkeleton.withHelperRules_sigma_keeps` — the three equalities when every chosen rule has
  an automaton of its own.

## Modeling decisions

* The chosen rules and their start states are one map `start : V → Option σ`: `none` where the rule
  keeps its productions, `some i` where they are replaced and the visit starts at the state `i`. Any
  number of rules may be chosen. One automaton serves them all; a family with one automaton per rule
  is the case `ChildAutomaton.sigma`.
* The hypothesis on a chosen rule is that the law of its references (`countVectorLaw`) is the
  automaton's row (`ChildAutomaton.rowLaw`): the productions themselves are not compared, only their
  reference multisets.
* The states form any type, finitely many or not, and every state has finitely many transitions.
  The rows are any functions into `[0, ∞]`; a law is the case of rows that sum to one.
* The expected number of nodes is `treeLawVisitation`, and the expected charge `expectedCharge`:
  both count the nodes of a derivation that does not finish as well.

## Scope

* The laws of the derivations of the two skeletons are not compared: a derivation of the new
  skeleton has helper nodes.
* The solved charges of the two skeletons, and the share vectors that give the rows, are not
  compared.
* Nothing is claimed about the expected number of nodes at the helper rules.

## Tags

helper rule, child automaton, finishing probability, expected charge, expected visits
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v w

namespace CountableSkeleton

variable {V : Type u} {σ : Type v}

/-! ### The skeleton with helper rules -/

/-- The productions an old rule has beside the helper rules: its own where it is not chosen, one
where it is. -/
def EntryProduction (P : Type w) : Option σ → Type w
  | none => P
  | some _ => PUnit

/-- The references of the productions an old rule has beside the helper rules: the old ones where it
is not chosen, one reference to the helper rule of the start state where it is. -/
def entryMult {P : Type w} (m : P → V →₀ ℕ) : ∀ o : Option σ, EntryProduction P o → V ⊕ σ →₀ ℕ
  | none, p => (m p).sumElim 0
  | some i, _ => Finsupp.sumElim 0 (Finsupp.single i 1)

/-- The row of an old rule beside the helper rules: the old one where it is not chosen, all on the
one production where it is. -/
def entryRow {P : Type w} (q : P → ℝ≥0∞) : ∀ o : Option σ, EntryProduction P o → ℝ≥0∞
  | none, p => q p
  | some _, _ => 1

/-- Sums over the productions an old rule has beside the helper rules. -/
theorem tsum_entryRow_mul {P : Type w} (q : P → ℝ≥0∞) (m : P → V →₀ ℕ) (o : Option σ)
    (F : (V ⊕ σ →₀ ℕ) → ℝ≥0∞) :
    ∑' p, entryRow q o p * F (entryMult m o p) =
      o.elim (∑' p, q p * F ((m p).sumElim 0))
        fun i => F (Finsupp.sumElim 0 (Finsupp.single i 1)) := by
  cases o with
  | none => rfl
  | some i =>
    have : Unique (EntryProduction P (some i)) := inferInstanceAs (Unique PUnit)
    rw [tsum_eq_single default fun b hb => (hb (Unique.eq_default b)).elim]
    exact one_mul _

variable (G : CountableSkeleton.{u, w} V) (A : ChildAutomaton σ V) (start : V → Option σ)

/-- The **skeleton with helper rules** in place of the productions of the chosen rules, those `R`
with `start R = some i`. Its rules are the old rules and one helper rule for every state of the
automaton. An old rule that is not chosen keeps its productions; a chosen one has one production,
which references the helper rule of its start state. A helper rule has one production for every
transition out of its state, which references the rules the transition emits and, unless it stops
there, the helper rule of the next state. -/
def withHelperRules : CountableSkeleton.{max u v, w} (V ⊕ σ) where
  Production
    | .inl R => EntryProduction (G.Production R) (start R)
    | .inr i => ULift.{w} (A.Transition i)
  countable
    | .inl R => by
      dsimp only
      cases start R with
      | none => exact G.countable R
      | some i => exact inferInstanceAs (Countable PUnit)
    | .inr i => inferInstanceAs (Countable (ULift.{w} (A.Transition i)))
  nonempty
    | .inl R => by
      dsimp only
      cases start R with
      | none => exact G.nonempty R
      | some i => exact inferInstanceAs (Nonempty PUnit)
    | .inr i => by
      have : Nonempty (A.Transition i) := by
        by_contra h
        have : IsEmpty (A.Transition i) := not_nonempty_iff.1 h
        simpa using A.sum_prob i
      exact inferInstanceAs (Nonempty (ULift.{w} (A.Transition i)))
  mult
    | .inl R => entryMult (G.mult R) (start R)
    | .inr i => fun t => (A.emit i t.down).sumElim
        ((A.next i t.down).elim 0 fun j => Finsupp.single j 1)

/-- The **rows on the skeleton with helper rules**: the old row where a rule is not chosen, all on
the one production where it is, and the automaton's probabilities at the helper rules. -/
def withHelperRulesRows (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ x, (G.withHelperRules A start).Production x → ℝ≥0∞
  | .inl R => entryRow (Q R) (start R)
  | .inr i => fun t => ENNReal.ofReal (A.prob i t.down)

/-- The **expected charge of one visit to an old rule** in the skeleton with helper rules: the
charge per node of the rule itself and, where the rule is chosen, the expected total charge of the
helper nodes over the automaton's runs from its start state that stop. -/
def helperVisitCharge (γ' : ∀ x, (G.withHelperRules A start).Production x → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  (G.withHelperRules A start).chargePerNode γ' (G.withHelperRulesRows A start Q) (.inl R) +
    (start R).elim 0 fun i =>
      ∑' r : A.Run i, r.mass * r.total fun j t => (γ' (.inr j) (ULift.up t) : ℝ≥0∞)

variable {G A start} {Q : ∀ R, G.Production R → ℝ≥0∞}

/-! ### Sums over the productions of the new skeleton -/

/-- A sum over the productions of an old rule. -/
theorem tsum_withHelperRulesRows_inl (F : (V ⊕ σ →₀ ℕ) → ℝ≥0∞) (R : V) :
    ∑' p, G.withHelperRulesRows A start Q (.inl R) p *
        F ((G.withHelperRules A start).mult (.inl R) p) =
      (start R).elim (∑' p, Q R p * F ((G.mult R p).sumElim 0))
        fun i => F (Finsupp.sumElim 0 (Finsupp.single i 1)) :=
  tsum_entryRow_mul (Q R) (G.mult R) (start R) F

/-- A sum over the productions of a helper rule. -/
theorem tsum_withHelperRulesRows_inr
    {i : σ} (F : (G.withHelperRules A start).Production (.inr i) → ℝ≥0∞) :
    ∑' p, G.withHelperRulesRows A start Q (.inr i) p * F p =
      ∑ t, ENNReal.ofReal (A.prob i t) * F (ULift.up t) := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact (Equiv.ulift.{w}.symm.tsum_eq
    fun p => G.withHelperRulesRows A start Q (.inr i) p * F p).symm

/-- The rows on the skeleton with helper rules sum to one where the old rows do. -/
theorem tsum_withHelperRulesRows (hQ : ∀ R, ∑' p, Q R p = 1) (x : V ⊕ σ) :
    ∑' p, G.withHelperRulesRows A start Q x p = 1 := by
  cases x with
  | inl R =>
    have h := tsum_withHelperRulesRows_inl (A := A) (start := start) (Q := Q) (fun _ => 1) R
    simp only [mul_one] at h
    rw [h]
    cases start R with
    | none => exact hQ R
    | some i => rfl
  | inr i =>
    have h := tsum_withHelperRulesRows_inr (A := A) (start := start) (Q := Q) (i := i) fun _ => 1
    simp only [mul_one] at h
    rw [h, ChildAutomaton.sum_ofReal_prob]

/-- The **law on the skeleton with helper rules** that a law of the old skeleton gives. -/
def ProperLaw.withHelperRules (Q : G.ProperLaw) (A : ChildAutomaton σ V) (start : V → Option σ) :
    (G.withHelperRules A start).ProperLaw where
  productionLaw x := ⟨G.withHelperRulesRows A start Q.rows x,
    (tsum_withHelperRulesRows Q.tsum_rows x) ▸ ENNReal.summable.hasSum⟩

@[simp]
theorem ProperLaw.rows_withHelperRules (Q : G.ProperLaw) (A : ChildAutomaton σ V)
    (start : V → Option σ) :
    (Q.withHelperRules A start).rows = G.withHelperRulesRows A start Q.rows := rfl

/-- One step of the mean matrix at an old rule. -/
theorem meanMatrix_withHelperRules_smul_inl (y : V ⊕ σ → ℝ≥0∞) (R : V) :
    ((G.withHelperRules A start).meanMatrix (G.withHelperRulesRows A start Q) • y) (.inl R) =
      (start R).elim ((G.meanMatrix Q • fun S => y (.inl S)) R) fun i => y (.inr i) := by
  rw [meanMatrix_smul_apply, meanMatrix_smul_apply]
  refine (tsum_withHelperRulesRows_inl
    (fun m => m.sum fun x k => (k : ℝ≥0∞) * y x) R).trans ?_
  cases start R with
  | none => simp [Finsupp.sum]
  | some i => simp [Finsupp.sum_sumElim, Finsupp.sum_single_index]

/-- One step of the mean matrix at a helper rule. -/
theorem meanMatrix_withHelperRules_smul_inr (y : V ⊕ σ → ℝ≥0∞) (i : σ) :
    ((G.withHelperRules A start).meanMatrix (G.withHelperRulesRows A start Q) • y) (.inr i) =
      ∑ t, ENNReal.ofReal (A.prob i t) *
        (((A.emit i t).sum fun S k => (k : ℝ≥0∞) * y (.inl S)) +
          (A.next i t).elim 0 fun j => y (.inr j)) := by
  rw [meanMatrix_smul_apply]
  refine (tsum_withHelperRulesRows_inr fun p =>
    ((G.withHelperRules A start).mult (.inr i) p).sum fun x k => (k : ℝ≥0∞) * y x).trans ?_
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  change ((A.emit i t).sumElim ((A.next i t).elim 0 fun j => Finsupp.single j 1)).sum _ = _
  rw [Finsupp.sum_sumElim]
  cases A.next i t <;> simp [Finsupp.sum_single_index, Function.comp_def]

/-- The tree system at an old rule. -/
theorem generatingMap_withHelperRules_inl (s : V ⊕ σ → ℝ≥0∞) (R : V) :
    (G.withHelperRules A start).generatingMap (G.withHelperRulesRows A start Q) s (.inl R) =
      (start R).elim (G.generatingMap Q (fun S => s (.inl S)) R) fun i => s (.inr i) := by
  rw [generatingMap_apply, generatingMap_apply]
  refine (tsum_withHelperRulesRows_inl (fun m => m.prod fun x k => s x ^ k) R).trans ?_
  cases start R with
  | none => simp [Finsupp.prod_sumElim, Function.comp_def]
  | some i => simp [Finsupp.prod_sumElim, Finsupp.prod_single_index]

/-- The tree system at a helper rule. -/
theorem generatingMap_withHelperRules_inr (s : V ⊕ σ → ℝ≥0∞) (i : σ) :
    (G.withHelperRules A start).generatingMap (G.withHelperRulesRows A start Q) s (.inr i) =
      ∑ t, ENNReal.ofReal (A.prob i t) *
        (((A.emit i t).prod fun S k => s (.inl S) ^ k) *
          (A.next i t).elim 1 fun j => s (.inr j)) := by
  rw [generatingMap_apply]
  refine (tsum_withHelperRulesRows_inr fun p =>
    ((G.withHelperRules A start).mult (.inr i) p).prod fun x k => s x ^ k).trans ?_
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  change ((A.emit i t).sumElim ((A.next i t).elim 0 fun j => Finsupp.single j 1)).prod _ = _
  rw [Finsupp.prod_sumElim]
  cases A.next i t <;> simp [Finsupp.prod_single_index, Function.comp_def]

/-- An additive reading of the references. -/
theorem sum_cast_mul_add (y : V → ℝ≥0∞) (m n : V →₀ ℕ) :
    ((m + n).sum fun S k => (k : ℝ≥0∞) * y S) =
      (m.sum fun S k => (k : ℝ≥0∞) * y S) + n.sum fun S k => (k : ℝ≥0∞) * y S :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

/-- What the visits to an old rule add, over the nodes of one visit. -/
theorem one_apply_inl_add_elim (S : V) :
    (fun R => (1 : NonnegKernel (V ⊕ σ)) (.inl R) (.inl S) +
      (start R).elim 0 fun i => ∑' r : A.Run i, r.mass * r.total fun _ _ => 0) =
      fun R => (1 : NonnegKernel V) R S := by
  have h0 : ∀ {i : σ} (r : A.Run i), (r.total fun _ _ => 0) = 0 := fun r => by
    induction r with
    | stop t h => rfl
    | step t h r ih => simp [ChildAutomaton.Run.total, ih]
  funext R
  have h1 : (1 : NonnegKernel (V ⊕ σ)) (.inl R) (.inl S) = (1 : NonnegKernel V) R S := by
    classical
    simp [NonnegKernel.one_apply]
  cases start R <;> simp [h0, h1]

section Keep

variable [DecidableEq V]

/-- Sums over the productions of a chosen rule are sums over the runs of the automaton. Here the law
of the rule's references is the automaton's row from the state where the runs start. -/
theorem tsum_rows_mul_eq_tsum_run {R : V} {i : σ} (h : G.countVectorLaw Q R = A.rowLaw i)
    (f : (V →₀ ℕ) → ℝ≥0∞) :
    ∑' p, Q R p * f (G.mult R p) = ∑' r : A.Run i, r.mass * f r.mult := by
  rw [← tsum_countVectorLaw_mul, h, ChildAutomaton.tsum_rowLaw_mul]

/-- **Where the law of a rule's references is the automaton's row, the mass of the rule's row is the
probability that the automaton stops**: at a law, it stops almost surely. -/
theorem stopMass_eq_tsum_rows {R : V} {i : σ} (h : G.countVectorLaw Q R = A.rowLaw i) :
    A.stopMass i = ∑' p, Q R p := by
  rw [← tsum_countVectorLaw, h, ChildAutomaton.tsum_rowLaw]

/-! ### Finishing -/

/-- The finishing probabilities on the skeleton with helper rules, at every rule: the old ones at
the old rules, and at a helper rule the expectation, over the runs from its state that stop, of the
product of the old finishing probabilities of the emitted references. Here at every chosen rule the
law of its references is the automaton's row from its start state. -/
theorem extinctionVector_withHelperRules_eq
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i) :
    (G.withHelperRules A start).extinctionVector (G.withHelperRulesRows A start Q) =
      Sum.elim (G.extinctionVector Q) fun i =>
        ∑' r : A.Run i, r.mass * r.mult.prod fun S k => G.extinctionVector Q S ^ k := by
  have hφ : ∀ (s : V → ℝ≥0∞) (m n : V →₀ ℕ), ((m + n).prod fun S k => s S ^ k) =
      (m.prod fun S k => s S ^ k) * n.prod fun S k => s S ^ k := fun s m n =>
    Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  set q' := (G.withHelperRules A start).extinctionVector (G.withHelperRulesRows A start Q) with hq'
  have hfix := generatingMap_extinctionVector (G.withHelperRulesRows A start Q)
  rw [← hq'] at hfix
  have hhelp : ∀ i, ∑' r : A.Run i, r.mass * (r.mult.prod fun S k => q' (.inl S) ^ k) ≤
      q' (.inr i) := by
    refine ChildAutomaton.tsum_mass_mul_mult_le
      (φ := fun m => m.prod fun S k => q' (.inl S) ^ k) (hφ _)
      (z := fun i => q' (.inr i)) fun i => ?_
    exact ((generatingMap_withHelperRules_inr q' i).symm.trans (congrFun hfix _)).le
  have hold : G.extinctionVector Q ≤ fun S => q' (.inl S) := by
    refine extinctionVector_le_of_generatingMap_le fun R => ?_
    have h := (generatingMap_withHelperRules_inl q' R).symm.trans (congrFun hfix _)
    cases hs : start R with
    | none => rw [hs] at h; exact h.le
    | some i =>
      rw [hs] at h
      rw [generatingMap_apply, tsum_rows_mul_eq_tsum_run (hrow R i hs)
        fun m => m.prod fun S k => q' (.inl S) ^ k]
      exact (hhelp i).trans h.le
  refine le_antisymm (extinctionVector_le_of_generatingMap_le fun x => ?_) fun x => ?_
  · cases x with
    | inl R =>
      rw [generatingMap_withHelperRules_inl]
      have h := congrFun (generatingMap_extinctionVector Q) R
      cases hs : start R with
      | none => exact h.le
      | some i =>
        rw [generatingMap_apply, tsum_rows_mul_eq_tsum_run (hrow R i hs)
          fun m => m.prod fun S k => G.extinctionVector Q S ^ k] at h
        exact h.le
    | inr i =>
      rw [generatingMap_withHelperRules_inr]
      exact (ChildAutomaton.tsum_mass_mul_mult_eq
        (φ := fun m => m.prod fun S k => G.extinctionVector Q S ^ k) (hφ _) i).ge
  · cases x with
    | inl R => exact hold R
    | inr i =>
      refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) (hhelp i)
      gcongr
      exact Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hold S) _

/-- **Helper rules keep the finishing probability at every old rule.** No hypothesis asks that the
automaton stop almost surely. Here at every chosen rule the law of its references is the automaton's
row from its start state. -/
theorem extinctionVector_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i) (R : V) :
    (G.withHelperRules A start).extinctionVector (G.withHelperRulesRows A start Q) (.inl R) =
      G.extinctionVector Q R := by
  rw [extinctionVector_withHelperRules_eq hrow, Sum.elim_inl]

/-- **The rows with helper rules finish exactly when the old rows finish and the automaton stops
almost surely from every state.** Here at every chosen rule the law of its references is the
automaton's row from its start state. -/
theorem isFinishing_withHelperRules_iff
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i) :
    (G.withHelperRules A start).IsFinishing (G.withHelperRulesRows A start Q) ↔
      G.IsFinishing Q ∧ ∀ i, A.stopMass i = 1 := by
  rw [IsFinishing, IsFinishing, extinctionVector_withHelperRules_eq hrow]
  constructor
  · intro h
    have hq : G.extinctionVector Q = 1 := funext fun R => congrFun h (.inl R)
    refine ⟨hq, fun i => ?_⟩
    have hi := congrFun h (.inr i)
    simpa [hq, Finsupp.prod, ChildAutomaton.stopMass] using hi
  · rintro ⟨hq, hs⟩
    funext x
    cases x with
    | inl R => exact congrFun hq R
    | inr i => simpa [hq, Finsupp.prod, ChildAutomaton.stopMass] using hs i

/-! ### Totals over the nodes -/

/-- One step of the old mean matrix at a chosen rule, read over the runs. Here the law of the rule's
references is the automaton's row from the state where the runs start. -/
theorem tsum_mass_mul_total_add_eq {R : V} {i : σ} (h : G.countVectorLaw Q R = A.rowLaw i)
    (c : ∀ i, A.Transition i → ℝ≥0∞) (y : V → ℝ≥0∞) :
    ∑' r : A.Run i, r.mass *
        r.total (fun i t => c i t + (A.emit i t).sum fun S k => (k : ℝ≥0∞) * y S) =
      ∑' r : A.Run i, r.mass * r.total c + (G.meanMatrix Q • y) R := by
  have h2 := tsum_rows_mul_eq_tsum_run h fun m => m.sum fun S k => (k : ℝ≥0∞) * y S
  rw [meanMatrix_smul_apply]
  refine Eq.trans ?_ (congrArg _ h2.symm)
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun r => by
    rw [ChildAutomaton.Run.total_add_emit c
      (ψ := fun m => m.sum fun S k => (k : ℝ≥0∞) * y S) (sum_cast_mul_add y), mul_add]

/-- The total over the nodes of the old skeleton, a visit counted with its helper nodes over the
runs that stop, is at most the total over the nodes of the skeleton with helper rules. Here what is
summed at the helper rule of a state is the mean over its transitions of what each transition adds,
and at every chosen rule the law of its references is the automaton's row from its start state. -/
theorem potential_le_potential_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i)
    {f : V ⊕ σ → ℝ≥0∞} {c : ∀ i, A.Transition i → ℝ≥0∞}
    (hf : ∀ i, f (.inr i) = ∑ t, ENNReal.ofReal (A.prob i t) * c i t) (R : V) :
    (G.meanMatrix Q).potential (fun R => f (.inl R) +
        (start R).elim 0 fun i => ∑' r : A.Run i, r.mass * r.total c) R ≤
      ((G.withHelperRules A start).meanMatrix
        (G.withHelperRulesRows A start Q)).potential f (.inl R) := by
  set Y := ((G.withHelperRules A start).meanMatrix
    (G.withHelperRulesRows A start Q)).potential f with hY
  have heq := NonnegKernel.potential_eq ((G.withHelperRules A start).meanMatrix
    (G.withHelperRulesRows A start Q)) f
  rw [← hY] at heq
  refine NonnegKernel.potential_le_of_le _ (y := fun S => Y (.inl S)) (fun R => ?_) R
  have h := congrFun heq (.inl R)
  rw [Pi.add_apply, meanMatrix_withHelperRules_smul_inl] at h
  rw [Pi.add_apply]
  cases hs : start R with
  | none => rw [hs] at h; simpa using h.ge
  | some i =>
    rw [hs] at h
    refine le_of_le_of_eq ?_ h.symm
    simp only [Option.elim]
    rw [add_assoc, ← tsum_mass_mul_total_add_eq (hrow R i hs)]
    gcongr
    refine ChildAutomaton.tsum_mass_mul_total_le _ (z := fun i => Y (.inr i)) (fun i => ?_) i
    have hi := congrFun heq (.inr i)
    rw [Pi.add_apply, meanMatrix_withHelperRules_smul_inr, hf, ← Finset.sum_add_distrib] at hi
    refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hi.symm)
    ring

/-- **Totals over the nodes are kept, visit by visit**, where the automaton stops almost surely from
the start states: the total of `f` over the nodes of the skeleton with helper rules, from an old
rule, is the total over the nodes of the old skeleton of what one visit adds. Here what is summed at
the helper rule of a state is the mean over its transitions of what each transition adds, and at
every chosen rule the law of its references is the automaton's row from its start state. -/
theorem potential_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i)
    (hstop : ∀ R i, start R = some i → A.stopMass i = 1)
    {f : V ⊕ σ → ℝ≥0∞} {c : ∀ i, A.Transition i → ℝ≥0∞}
    (hf : ∀ i, f (.inr i) = ∑ t, ENNReal.ofReal (A.prob i t) * c i t) (R : V) :
    ((G.withHelperRules A start).meanMatrix
        (G.withHelperRulesRows A start Q)).potential f (.inl R) =
      (G.meanMatrix Q).potential (fun R => f (.inl R) +
        (start R).elim 0 fun i => ∑' r : A.Run i, r.mass * r.total c) R := by
  classical
  refine le_antisymm ?_ (potential_le_potential_withHelperRules hrow hf R)
  set d : V → ℝ≥0∞ := fun R => f (.inl R) +
    (start R).elim 0 fun i => ∑' r : A.Run i, r.mass * r.total c with hd
  set y := (G.meanMatrix Q).potential d with hy
  have heq := NonnegKernel.potential_eq (G.meanMatrix Q) d
  rw [← hy] at heq
  set E : σ → ℝ≥0∞ := fun i => ∑' r : A.Run i, r.mass *
    r.total (fun i t => c i t + (A.emit i t).sum fun S k => (k : ℝ≥0∞) * y S) with hE
  refine NonnegKernel.potential_le_of_le _
    (y := Sum.elim y fun i => if A.stopMass i = 1 then E i else ⊤) (fun x => ?_) (.inl R)
  cases x with
  | inl R =>
    rw [Pi.add_apply, meanMatrix_withHelperRules_smul_inl]
    have h := congrFun heq R
    rw [Pi.add_apply] at h
    rw [Sum.elim_inl, h]
    simp only [hd, Sum.elim_inl, Sum.elim_inr]
    cases hs : start R with
    | none => simp
    | some i =>
      simp only [Option.elim]
      rw [if_pos (hstop R i hs), hE, add_assoc]
      simp only
      rw [tsum_mass_mul_total_add_eq (hrow R i hs)]
  | inr i =>
    rw [Pi.add_apply, meanMatrix_withHelperRules_smul_inr, hf, ← Finset.sum_add_distrib,
      Sum.elim_inr]
    split_ifs with hi
    · rw [hE]
      simp only
      rw [ChildAutomaton.tsum_mass_mul_total_eq _ hi]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases ht : ENNReal.ofReal (A.prob i t) = 0
      · simp [ht]
      · rw [← mul_add, add_assoc]
        refine mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add le_rfl ?_))
        cases hn : A.next i t with
        | none => exact le_rfl
        | some j =>
          exact (if_pos (ChildAutomaton.stopMass_eq_one_of_next hi ht hn)).le
    · exact le_top

/-! ### Visits and charges -/

/-- **Helper rules do not lower the expected number of nodes at an old rule**, whether or not the
automaton stops almost surely. Here at every chosen rule the law of its references is the
automaton's row from its start state. -/
theorem treeLawVisitation_le_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i) (s R : V) :
    G.treeLawVisitation Q s R ≤ (G.withHelperRules A start).treeLawVisitation
      (G.withHelperRulesRows A start Q) (.inl s) (.inl R) := by
  rw [treeLawVisitation_apply, treeLawVisitation_apply, NonnegKernel.green_apply_eq_potential,
    NonnegKernel.green_apply_eq_potential, ← one_apply_inl_add_elim (A := A) (start := start) R]
  refine potential_le_potential_withHelperRules hrow
    (f := fun x => (1 : NonnegKernel (V ⊕ σ)) x (.inl R)) (fun i => ?_) s
  classical
  simp [NonnegKernel.one_apply]

/-- **Helper rules keep the expected number of nodes at every old rule**, from every old rule, where
the automaton stops almost surely from the start states. Here at every chosen rule the law of its
references is the automaton's row from its start state. -/
theorem treeLawVisitation_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i)
    (hstop : ∀ R i, start R = some i → A.stopMass i = 1) (s R : V) :
    (G.withHelperRules A start).treeLawVisitation (G.withHelperRulesRows A start Q)
      (.inl s) (.inl R) = G.treeLawVisitation Q s R := by
  rw [treeLawVisitation_apply, treeLawVisitation_apply, NonnegKernel.green_apply_eq_potential,
    NonnegKernel.green_apply_eq_potential, ← one_apply_inl_add_elim (A := A) (start := start) R]
  refine potential_withHelperRules hrow hstop
    (f := fun x => (1 : NonnegKernel (V ⊕ σ)) x (.inl R)) (fun i => ?_) s
  classical
  simp [NonnegKernel.one_apply]

/-- **The expected charge with helper rules is the total of the expected charges of the visits**, at
every charge on the new skeleton, where the automaton stops almost surely from the start states.
Here at every chosen rule the law of its references is the automaton's row from its start state. -/
theorem expectedCharge_withHelperRules_eq_potential
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i)
    (hstop : ∀ R i, start R = some i → A.stopMass i = 1)
    (γ' : ∀ x, (G.withHelperRules A start).Production x → ℝ≥0) (R : V) :
    (G.withHelperRules A start).expectedCharge γ' (G.withHelperRulesRows A start Q) (.inl R) =
      (G.meanMatrix Q).potential (G.helperVisitCharge A start γ' Q) R :=
  potential_withHelperRules hrow hstop
    (f := (G.withHelperRules A start).chargePerNode γ' (G.withHelperRulesRows A start Q))
    (fun _ => tsum_withHelperRulesRows_inr fun p => (γ' _ p : ℝ≥0∞)) R

/-- **Helper rules keep the expected charge at every old rule**, where the automaton stops almost
surely from the start states and the expected charge of one visit is the old charge per node. Here
at every chosen rule the law of its references is the automaton's row from its start state. -/
theorem expectedCharge_withHelperRules
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q R = A.rowLaw i)
    (hstop : ∀ R i, start R = some i → A.stopMass i = 1)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ x, (G.withHelperRules A start).Production x → ℝ≥0}
    (hγ : ∀ R, G.helperVisitCharge A start γ' Q R = G.chargePerNode γ Q R) (R : V) :
    (G.withHelperRules A start).expectedCharge γ' (G.withHelperRulesRows A start Q) (.inl R) =
      G.expectedCharge γ Q R := by
  rw [expectedCharge_withHelperRules_eq_potential hrow hstop, funext hγ, expectedCharge]

/-- **Helper rules in place of the productions of the chosen rules of a law** keep, at every old
rule, the finishing probability, the expected number of nodes at each old rule and, for a charge
whose expected total over one visit is the old charge per node, the expected charge. The automaton
stops almost surely from the start states because the rows of a law sum to one
(`stopMass_eq_tsum_rows`). Here at every chosen rule the law of its references is the automaton's
row from its start state. -/
theorem ProperLaw.withHelperRules_keeps (Q : G.ProperLaw)
    (hrow : ∀ R i, start R = some i → G.countVectorLaw Q.rows R = A.rowLaw i) :
    (∀ R, (G.withHelperRules A start).extinctionVector (Q.withHelperRules A start).rows (.inl R) =
      G.extinctionVector Q.rows R) ∧
    (∀ s R, (G.withHelperRules A start).treeLawVisitation (Q.withHelperRules A start).rows
      (.inl s) (.inl R) = G.treeLawVisitation Q.rows s R) ∧
    ∀ (γ : ∀ R, G.Production R → ℝ≥0) (γ' : ∀ x, (G.withHelperRules A start).Production x → ℝ≥0),
      (∀ R, G.helperVisitCharge A start γ' Q.rows R = G.chargePerNode γ Q.rows R) →
      ∀ R, (G.withHelperRules A start).expectedCharge γ' (Q.withHelperRules A start).rows
        (.inl R) = G.expectedCharge γ Q.rows R := by
  have hstop : ∀ R i, start R = some i → A.stopMass i = 1 := fun R i h =>
    (stopMass_eq_tsum_rows (hrow R i h)).trans (Q.tsum_rows R)
  exact ⟨extinctionVector_withHelperRules hrow, treeLawVisitation_withHelperRules hrow hstop,
    fun γ γ' hγ => expectedCharge_withHelperRules hrow hstop hγ⟩

/-! ### An automaton for every chosen rule -/

/-- **An automaton of its own for every chosen rule**: helper rules in place of the productions of
the rules `R` with `st R = some i`, each along its own automaton `B R` from the state `i`, keep at
every old rule the finishing probability, the expected number of nodes at each old rule and the
expected charge, where the law of the references of `R` is the row of `B R` from `i` and `B R` stops
almost surely from `i`, the last for a charge whose expected total over one visit is the old charge
per node. -/
theorem withHelperRules_sigma_keeps {τ : V → Type v} (B : ∀ R, ChildAutomaton (τ R) V)
    (st : ∀ R, Option (τ R))
    (hrow : ∀ R i, st R = some i → G.countVectorLaw Q R = (B R).rowLaw i)
    (hstop : ∀ R i, st R = some i → (B R).stopMass i = 1) :
    let A := ChildAutomaton.sigma B
    let start := fun R => (st R).map (Sigma.mk R)
    (∀ R, (G.withHelperRules A start).extinctionVector (G.withHelperRulesRows A start Q) (.inl R) =
      G.extinctionVector Q R) ∧
    (∀ s R, (G.withHelperRules A start).treeLawVisitation (G.withHelperRulesRows A start Q)
      (.inl s) (.inl R) = G.treeLawVisitation Q s R) ∧
    ∀ (γ : ∀ R, G.Production R → ℝ≥0) (γ' : ∀ x, (G.withHelperRules A start).Production x → ℝ≥0),
      (∀ R, (G.withHelperRules A start).chargePerNode γ'
          (G.withHelperRulesRows A start Q) (.inl R) +
        ((st R).elim 0 fun i => ∑' r : (B R).Run i, r.mass *
          r.total fun j t => (γ' (.inr ⟨R, j⟩) (ULift.up t) : ℝ≥0∞)) = G.chargePerNode γ Q R) →
      ∀ R, (G.withHelperRules A start).expectedCharge γ' (G.withHelperRulesRows A start Q)
        (.inl R) = G.expectedCharge γ Q R := by
  intro A start
  have hst : ∀ R x, start R = some x → ∃ i, st R = some i ∧ x = ⟨R, i⟩ := fun R x h => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i, hi, rfl⟩
  have hrow' : ∀ R x, start R = some x → G.countVectorLaw Q R = A.rowLaw x := fun R x h => by
    obtain ⟨i, hi, rfl⟩ := hst R x h
    rw [hrow R i hi, ChildAutomaton.rowLaw_sigma]
  have hstop' : ∀ R x, start R = some x → A.stopMass x = 1 := fun R x h => by
    obtain ⟨i, hi, rfl⟩ := hst R x h
    rw [ChildAutomaton.stopMass_sigma, hstop R i hi]
  refine ⟨extinctionVector_withHelperRules hrow', treeLawVisitation_withHelperRules hrow' hstop',
    fun γ γ' hγ => expectedCharge_withHelperRules hrow' hstop' fun R => ?_⟩
  rw [← hγ R, helperVisitCharge]
  congr 1
  change ((st R).map (Sigma.mk R)).elim 0 _ = _
  cases st R with
  | none => rfl
  | some i => exact ChildAutomaton.tsum_mass_mul_total_sigma B _ R i

end Keep

end CountableSkeleton

end PricedGrammars
