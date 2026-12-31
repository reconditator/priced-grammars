/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount

/-!
# Automaton rows: rows that are finite grammars in disguise

A rule whose children are produced by a *finite probabilistic automaton* — finitely many states, at
each a finite choice of transitions with probabilities summing to one, each transition emitting a
finite multiset of children and moving on or stopping — has as its row the law of the emitted
multiset (`ChildAutomaton.rowLaw`, one production per emitted multiset, each with the mass of the
runs that emit it); with children of one kind this is a discrete phase-type count. This module
builds the *helper-rule skeleton* of the automaton (`ChildAutomaton.helperSkeleton`: its states are
helper rules, its transitions productions, the emitted children the emission data of
`DerivationLaw.emittedMult`), the map that *forgets the helper nodes*
(`ChildAutomaton.forgetHelpers`, a bijection from the helper derivations to the runs), and proves
that the helper rules reproduce the row's law exactly; then that, when the automaton stops almost
surely and the original expected charge is finite, the desugared visit, whose helper productions are
positively charged, has a strictly larger expected charge.

## Main definitions

* `PricedGrammars.DerivationLaw.emittedMult`, `PricedGrammars.DerivationLaw.emittedMultLaw` — the
  multiset of children a derivation emits, and its law (the multiset form of
  `DerivationLaw.emittedCount`).
* `PricedGrammars.ChildAutomaton` — a probabilistic automaton emitting children, with finitely many
  transitions at each state; `ChildAutomaton.Run`, `ChildAutomaton.Run.mass`,
  `ChildAutomaton.Run.mult` — its runs, their probabilities and emitted children;
  `ChildAutomaton.rowLaw` — the automaton row.
* `ChildAutomaton.helperSkeleton`, `ChildAutomaton.helperRows` — the helper-rule skeleton and the
  automaton's probabilities on it; `ChildAutomaton.forgetHelpers`, `ChildAutomaton.forgetEquiv` —
  forgetting the helper nodes, a bijection onto the runs.

## Main results

* `ChildAutomaton.emittedMultLaw_helperRows` — **helper rules reproduce the automaton row
  exactly, up to forgetting the helper nodes**: the law of the children emitted by the helper
  derivations from `i` is the row from `i` (no hypothesis: runs that never stop carry no mass on
  either side).
* `ChildAutomaton.emittedCountLaw_helperRows` — the same for the count of children of one kind (the
  phase-type count), through `DerivationLaw.emittedCountLaw`;
  `ChildAutomaton.exists_mul_mk_count_eq` — when the automaton stops almost surely from every state,
  that count has a rational generating function `p / q`, `q(0) ≠ 0`.
* `ChildAutomaton.mass_helperRows` — the mass of the helper derivations is the mass of the runs.
* `ChildAutomaton.tsum_desugared_charge_eq` — the expected charge of a desugared visit is the
  original expected charge (charge `κ` on the emitted multiset) plus the expected charge of the
  helper nodes; `ChildAutomaton.tsum_mass_mul_lt_desugared` — with a charge at least `c > 0` on
  every helper production, the automaton stopping almost surely and a finite original expected
  charge, the desugared one exceeds it by at least `c`: the forgetting map does not carry the
  expected charge, so the desugared skeleton's chart is its own.
* `ChildAutomaton.ofReal_le_accumulatedCharge` — with a charge at least `c` on every helper
  production, every helper derivation carries an accumulated charge of at least `c`.

## Modeling decisions

* The automaton row is represented by its law on emitted multisets (`W →₀ ℕ`, the reference
  multisets of the productions of the induced row); a run is a finite sequence of transitions ending
  in a stop. Children are recorded as a multiset, the form a production's reference multiset has,
  not as an ordered word.
* The helper-rule skeleton is a finite `Skeleton` on the states (every state has a
  transition), read at the automaton's probabilities through `Skeleton.rowsLaw`; the emitted
  children are not rules of it. Its derivations are the chains of helper nodes of one visit, and
  forgetting them leaves the run, hence the emitted multiset: the original production.
* "Expected charge" here is the expected charge of one visit under the law read:
  `κ` charges the original production with reference multiset `b`, and `Skeleton.accumulatedCharge`
  charges the helper nodes (charges read in `[0, ∞]`).

## Scope

* The forgetting map is built for one visit to the automaton row (the helper chain from the start
  state). The derivation-level statement for a whole skeleton in which a rule's row is replaced
  by helper rules — the combined skeleton on rules and states, the recursive forgetting of every
  visit with the re-indexing of the children, and the transport of the derivation law — is not
  built here.
* The charge comparison is for one visit; the comparison of the two skeletons' charts as maps of
  share vectors is not stated.
* Only finitely many states; automata with infinitely many states are not covered.

## References

* M. F. Neuts, *Matrix-Geometric Solutions in Stochastic Models*, Johns Hopkins, 1981, ch. 2.

## Tags

phase-type count, probabilistic automaton, helper rules, desugaring, forgetting map
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PricedGrammars

namespace DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V} {W : Type*}

/-- The **emitted multiset of a derivation**: given, for every production, the multiset `e R p` of
children it emits, the sum of the emitted multisets over the nodes of the derivation. -/
def emittedMult (e : ∀ R, G.Production R → W →₀ ℕ) : ∀ {R : V}, G.Derivation R → W →₀ ℕ
  | R, .node p ch => e R p + ∑ c : Σ S : V, Fin (G.mult R p S), emittedMult e (ch c.1 c.2)

/-- The **law of the emitted multiset** from `R` at an offspring law `L`: the mass of the complete
derivations from `R` whose emitted multiset is `b`. -/
def emittedMultLaw [DecidableEq W] (L : ProperLaw G) (e : ∀ R, G.Production R → W →₀ ℕ)
    (R : V) (b : W →₀ ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if emittedMult e τ = b then derivMass L τ else 0

/-- The count of the children of one kind `w` is the `w`-coordinate of the emitted multiset. -/
theorem emittedCount_apply (e : ∀ R, G.Production R → W →₀ ℕ) (w : W) {R : V}
    (τ : G.Derivation R) : emittedCount (fun R p ↦ e R p w) τ = emittedMult e τ w := by
  induction τ with
  | node p ch ih =>
    simp only [emittedCount, emittedMult, Finsupp.add_apply, Finsupp.finsetSum_apply]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ ih c.1 c.2

end DerivationLaw

/-- A **probabilistic automaton emitting children**: states `σ`; at each state finitely many
transitions with probabilities summing to one; each transition emits a finite multiset of children
(of the kinds `W`) and moves to a next state or stops. -/
structure ChildAutomaton (σ W : Type*) where
  /-- The transitions out of each state. -/
  Transition : σ → Type
  /-- Each state has finitely many transitions. -/
  transitionFintype : ∀ i, Fintype (Transition i)
  /-- The probability of a transition. -/
  prob : ∀ i, Transition i → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ i t, 0 ≤ prob i t
  /-- The probabilities out of every state sum to one. -/
  sum_prob : ∀ i, ∑ t, prob i t = 1
  /-- The children a transition emits. -/
  emit : ∀ i, Transition i → W →₀ ℕ
  /-- The next state of a transition, or `none` when it stops. -/
  next : ∀ i, Transition i → Option σ

namespace ChildAutomaton

attribute [instance] transitionFintype

variable {σ W : Type*} (A : ChildAutomaton σ W)

/-- A **run** of the automaton from a state: transitions followed until one stops. -/
inductive Run : σ → Type _
  /-- A stopping transition. -/
  | stop {i : σ} (t : A.Transition i) (h : A.next i t = none) : Run i
  /-- A transition to `j`, followed by a run from `j`. -/
  | step {i j : σ} (t : A.Transition i) (h : A.next i t = some j) (r : Run j) : Run i

variable {A}

/-- The probability of a run: the product of the probabilities of its transitions. -/
def Run.mass : ∀ {i : σ}, A.Run i → ℝ≥0∞
  | i, .stop t _ => ENNReal.ofReal (A.prob i t)
  | i, .step t _ r => ENNReal.ofReal (A.prob i t) * r.mass

/-- The children a run emits: the sum of the emitted multisets of its transitions. -/
def Run.mult : ∀ {i : σ}, A.Run i → W →₀ ℕ
  | i, .stop t _ => A.emit i t
  | i, .step t _ r => A.emit i t + r.mult

variable (A)

/-- The **automaton row** from the state `i`: the law of the emitted children, the mass of the
runs from `i` that emit the multiset `b`. -/
def rowLaw [DecidableEq W] (i : σ) (b : W →₀ ℕ) : ℝ≥0∞ :=
  ∑' r : A.Run i, if r.mult = b then r.mass else 0

variable [Fintype σ] [DecidableEq σ]

/-- The **helper-rule skeleton** of the automaton: its states are the helper rules, its transitions
the productions; a transition to `j` references `j` once, a stopping transition nothing. -/
@[reducible] def helperSkeleton : Skeleton σ where
  Production := A.Transition
  eFin := A.transitionFintype
  nonempty := fun i => by
    by_contra h
    have : IsEmpty (A.Transition i) := not_nonempty_iff.1 h
    have hs := A.sum_prob i
    simp at hs
  mult i t j := if A.next i t = some j then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The automaton's probabilities as rows of the helper-rule skeleton. -/
def helperRows : A.helperSkeleton.ProdFun := A.prob

theorem isProperLaw_helperRows : A.helperSkeleton.IsProperLaw A.helperRows :=
  ⟨A.prob_nonneg, fun i ↦ A.sum_prob i⟩

variable {A}

theorem sigma_eq_of_next_eq_some {i j : σ} {t : A.Transition i} (h : A.next i t = some j)
    (c : Σ S : σ, Fin (A.helperSkeleton.mult i t S)) :
    c = ⟨j, ⟨0, by simp [h]⟩⟩ := by
  obtain ⟨S, k⟩ := c
  have hS : S = j := by
    by_contra hne
    have hk := k.2
    simp [h, Ne.symm hne] at hk
  subst hS
  have hk : (k : ℕ) = 0 := by
    have := k.2
    simp [h] at this
    omega
  congr
  exact Fin.ext hk

theorem not_lt_mult_of_next_eq_none {i : σ} {t : A.Transition i} (h : A.next i t = none)
    (S : σ) (k : ℕ) : ¬ k < A.helperSkeleton.mult i t S := by
  simp [h]

/-- **Forgetting the helper nodes**: a derivation of the helper-rule skeleton from `i` is a chain
of helper nodes; forgetting them leaves the run of the automaton it follows. -/
def forgetHelpers : ∀ {i : σ}, A.helperSkeleton.Derivation i → A.Run i
  | i, .node t ch =>
    match hn : A.next i t with
    | none => .stop t hn
    | some j => .step t hn (forgetHelpers (ch j ⟨0, by simp [hn]⟩))

/-- The derivation of the helper-rule skeleton that follows a run. -/
def Run.toDerivation : ∀ {i : σ}, A.Run i → A.helperSkeleton.Derivation i
  | _, .stop t h => .node t fun S k ↦ absurd k.2 (not_lt_mult_of_next_eq_none h S k)
  | _, @Run.step _ _ _ _ j t h r => .node t fun S k ↦
      if hS : j = S then hS ▸ r.toDerivation
      else absurd k.2 (by simp [h, hS])

theorem forgetHelpers_node_of_none {i : σ} {t : A.Transition i} (h : A.next i t = none)
    (ch : ∀ S, Fin (A.helperSkeleton.mult i t S) → A.helperSkeleton.Derivation S) :
    forgetHelpers (.node t ch) = .stop t h := by
  unfold forgetHelpers
  split
  · rfl
  · rename_i j hj
    rw [h] at hj
    cases hj

theorem forgetHelpers_node_of_some {i j : σ} {t : A.Transition i} (h : A.next i t = some j)
    (ch : ∀ S, Fin (A.helperSkeleton.mult i t S) → A.helperSkeleton.Derivation S) :
    forgetHelpers (.node t ch) =
      .step t h (forgetHelpers (ch j ⟨0, by simp [h]⟩)) := by
  conv_lhs => unfold forgetHelpers
  split
  · rename_i hn
    rw [h] at hn
    cases hn
  · rename_i j' hj
    obtain rfl : j' = j := Option.some_injective _ (hj.symm.trans h)
    rfl

theorem forgetHelpers_toDerivation {i : σ} (r : A.Run i) : forgetHelpers r.toDerivation = r := by
  induction r with
  | stop t h =>
    simp only [Run.toDerivation]
    rw [forgetHelpers_node_of_none h]
  | step t h r ih =>
    simp only [Run.toDerivation]
    rw [forgetHelpers_node_of_some h]
    simp only [dite_true, ih]

theorem toDerivation_forgetHelpers {i : σ} (τ : A.helperSkeleton.Derivation i) :
    (forgetHelpers τ).toDerivation = τ := by
  induction τ with
  | @node i t ch ih =>
    cases hn : A.next i t with
    | none =>
      rw [forgetHelpers_node_of_none hn]
      simp only [Run.toDerivation]
      congr 1
      funext S k
      exact absurd k.2 (not_lt_mult_of_next_eq_none hn S k)
    | some j =>
      rw [forgetHelpers_node_of_some hn]
      simp only [Run.toDerivation]
      congr 1
      funext S k
      by_cases hS : j = S
      · subst hS
        rw [dif_pos rfl, ih]
        have := sigma_eq_of_next_eq_some hn ⟨j, k⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
        rw [this]
      · exact absurd k.2 (by simp [hn, hS])

/-- **Forgetting the helper nodes is a bijection** between the derivations of the helper-rule
skeleton from `i` and the runs of the automaton from `i`. -/
def forgetEquiv (i : σ) : A.helperSkeleton.Derivation i ≃ A.Run i where
  toFun := forgetHelpers
  invFun := Run.toDerivation
  left_inv := toDerivation_forgetHelpers
  right_inv := forgetHelpers_toDerivation


open DerivationLaw

/-- Along the bijection, the derivation law of the helper-rule skeleton at the automaton's rows
is the probability of the run. -/
theorem derivMass_toDerivation {i : σ} (r : A.Run i) :
    derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) r.toDerivation =
      r.mass := by
  induction r with
  | @stop i t h =>
    have : IsEmpty (Σ S : σ, Fin (A.helperSkeleton.mult i t S)) :=
      ⟨fun c ↦ not_lt_mult_of_next_eq_none h c.1 c.2 c.2.2⟩
    simp only [Run.toDerivation, derivMass, Run.mass, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
    rw [Skeleton.rowsLaw_productionLaw_apply]
    rfl
  | @step i j t h r ih =>
    simp only [Run.toDerivation, derivMass, Run.mass]
    rw [Fintype.prod_eq_single ⟨j, ⟨0, by simp [h]⟩⟩
      fun c hc ↦ (hc (sigma_eq_of_next_eq_some h c)).elim]
    simp only [dite_true, ih]
    rw [Skeleton.rowsLaw_productionLaw_apply]
    rfl

/-- Along the bijection, the children emitted by the helper nodes are the children the run
emits. -/
theorem emittedMult_toDerivation {i : σ} (r : A.Run i) :
    emittedMult A.emit r.toDerivation = r.mult := by
  induction r with
  | @stop i t h =>
    have : IsEmpty (Σ S : σ, Fin (A.helperSkeleton.mult i t S)) :=
      ⟨fun c ↦ not_lt_mult_of_next_eq_none h c.1 c.2 c.2.2⟩
    simp only [Run.toDerivation, emittedMult, Run.mult, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]
  | @step i j t h r ih =>
    simp only [Run.toDerivation, emittedMult, Run.mult]
    rw [Fintype.sum_eq_single ⟨j, ⟨0, by simp [h]⟩⟩
      fun c hc ↦ (hc (sigma_eq_of_next_eq_some h c)).elim]
    simp only [dite_true, ih]

/-- **Helper rules reproduce the automaton row exactly, up to forgetting the helper nodes**: the
law of the children emitted by the helper-rule skeleton from `i`, at the automaton's
probabilities, is the automaton row from `i`. -/
theorem emittedMultLaw_helperRows [DecidableEq W] (i : σ) (b : W →₀ ℕ) :
    emittedMultLaw (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) A.emit i b =
      A.rowLaw i b := by
  rw [emittedMultLaw, rowLaw, ← (forgetEquiv i).symm.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  simp only [forgetEquiv, Equiv.coe_fn_symm_mk, derivMass_toDerivation, emittedMult_toDerivation]

/-- The mass of the derivations of the helper-rule skeleton from `i` is the mass of the runs. -/
theorem mass_helperRows (i : σ) :
    mass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) i =
      ∑' r : A.Run i, r.mass := by
  rw [mass, ← (forgetEquiv i).symm.tsum_eq]
  exact tsum_congr fun r ↦ derivMass_toDerivation r

/-- **The phase-type count**: for children of one kind `w`, the law of their count under the
helper-rule skeleton is the law of the number of `w`-children the automaton emits. -/
theorem emittedCountLaw_helperRows (w : W) (i : σ) (k : ℕ) :
    emittedCountLaw (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows)
        (fun i t ↦ A.emit i t w) i k =
      ∑' r : A.Run i, if r.mult w = k then r.mass else 0 := by
  rw [emittedCountLaw, ← (forgetEquiv i).symm.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  simp only [forgetEquiv, Equiv.coe_fn_symm_mk, emittedCount_apply, derivMass_toDerivation,
    emittedMult_toDerivation]

omit [Fintype σ] [DecidableEq σ] in
/-- **A phase-type count has a rational generating function**: when the automaton stops almost
surely from every state, the generating function of the number of `w`-children it emits from
`i` is `p / q` for polynomials with `q(0) ≠ 0`. -/
theorem exists_mul_mk_count_eq [Finite σ] (hstop : ∀ i, ∑' r : A.Run i, r.mass = 1) (w : W)
    (i : σ) :
    ∃ p q : Polynomial ℝ, q.coeff 0 ≠ 0 ∧ (q : PowerSeries ℝ) *
      PowerSeries.mk (fun k ↦ (∑' r : A.Run i, if r.mult w = k then r.mass else 0).toReal) =
        p := by
  classical
  have := Fintype.ofFinite σ
  have hlin : ∀ i (t : A.helperSkeleton.Production i), A.helperRows i t ≠ 0 →
      ∑ S, A.helperSkeleton.mult i t S ≤ 1 := fun i t _ ↦ by
    cases h : A.next i t <;> simp [h]
  have h := Skeleton.exists_mul_mk_emittedCountLaw_eq_of_linear
    A.isProperLaw_helperRows (fun i ↦ by rw [mass_helperRows]; exact hstop i) hlin
    (fun i t ↦ A.emit i t w) i
  simp_rw [emittedCountLaw_helperRows] at h
  exact h

/-- Every derivation of the helper-rule skeleton carries at least the lower bound on the helper
charges: with a charge at least `c` on every helper production, its accumulated charge is at least
`c`. -/
theorem ofReal_le_accumulatedCharge {γ : A.helperSkeleton.ProdFun} {c : ℝ}
    (hγ : ∀ i t, c ≤ γ i t) {i : σ} (τ : A.helperSkeleton.Derivation i) :
    ENNReal.ofReal c ≤ A.helperSkeleton.accumulatedCharge γ i τ := by
  cases τ with
  | node t ch =>
    rw [Skeleton.accumulatedCharge_apply, derivTotalStat]
    exact le_trans (ENNReal.ofReal_le_ofReal (hγ i t)) (ENNReal.le_tsum 0)

/-- **The desugared expected charge counts the helper nodes**: if each run's emitted children are
charged `κ` (the charge of the original production with that reference multiset) and the helper
productions carry a charge, the expected charge of the desugared visit is the original expected
charge plus the expected charge of the helper nodes. -/
theorem tsum_desugared_charge_eq (κ : (W →₀ ℕ) → ℝ≥0∞) (γ : A.helperSkeleton.ProdFun) (i : σ) :
    ∑' τ : A.helperSkeleton.Derivation i,
        derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
          (κ (emittedMult A.emit τ) + A.helperSkeleton.accumulatedCharge γ i τ) =
      ∑' r : A.Run i, r.mass * κ r.mult +
        ∑' τ : A.helperSkeleton.Derivation i,
          derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
            A.helperSkeleton.accumulatedCharge γ i τ := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add]
  congr 1
  rw [← (forgetEquiv i).symm.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  simp only [forgetEquiv, Equiv.coe_fn_symm_mk, derivMass_toDerivation, emittedMult_toDerivation]

/-- **The desugared expected charge is strictly larger**: when the automaton stops almost surely
from `i`, the helper productions carry a charge at least `c > 0`, and the original expected
charge `Σ_r P(r) κ(body r)` is finite, the desugared expected charge exceeds it by at least
`c`. -/
theorem tsum_mass_mul_lt_desugared (κ : (W →₀ ℕ) → ℝ≥0∞) {γ : A.helperSkeleton.ProdFun}
    {c : ℝ} (hc : 0 < c) (hγ : ∀ i t, c ≤ γ i t) {i : σ}
    (hstop : ∑' r : A.Run i, r.mass = 1) (hκ : ∑' r : A.Run i, r.mass * κ r.mult ≠ ⊤) :
    ∑' r : A.Run i, r.mass * κ r.mult + ENNReal.ofReal c ≤
        ∑' τ : A.helperSkeleton.Derivation i,
          derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
            (κ (emittedMult A.emit τ) + A.helperSkeleton.accumulatedCharge γ i τ) ∧
      ∑' r : A.Run i, r.mass * κ r.mult <
        ∑' τ : A.helperSkeleton.Derivation i,
          derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
            (κ (emittedMult A.emit τ) + A.helperSkeleton.accumulatedCharge γ i τ) := by
  have hle : ∑' r : A.Run i, r.mass * κ r.mult + ENNReal.ofReal c ≤
      ∑' τ : A.helperSkeleton.Derivation i,
        derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
          (κ (emittedMult A.emit τ) + A.helperSkeleton.accumulatedCharge γ i τ) := by
    rw [tsum_desugared_charge_eq]
    gcongr
    calc ENNReal.ofReal c
        = ∑' τ : A.helperSkeleton.Derivation i,
            derivMass (A.helperSkeleton.rowsLaw A.helperRows A.isProperLaw_helperRows) τ *
              ENNReal.ofReal c := by
          rw [ENNReal.tsum_mul_right, ← mass, mass_helperRows, hstop, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun τ ↦ mul_le_mul_right (ofReal_le_accumulatedCharge hγ τ) _
  exact ⟨hle, lt_of_lt_of_le (ENNReal.lt_add_right hκ (by simpa using hc)) hle⟩

end ChildAutomaton

end PricedGrammars
