/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LabeledCopy
public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.WeightTable
import PricedGrammars.Countable.DrawLaw

/-!
# Tree automata with countably many states on the rooted labelled copy

A *transition* of a deterministic bottom-up tree automaton of a countable skeleton `G`, with a
countable nonempty state set `Φ R` at every rule, gives a state `δ(p, c) ∈ Φ R` to every production
`p` of `R` and state tuple `c` on its references; the *state* of a derivation is computed
bottom-up.
On the rooted labelled copy of `G` by `Φ` the *masked table* of `δ` at a row function `P` and a
start weight `π` gives the replicated production `⟨p, c⟩` at the copy `⟨R, a⟩` the weight `P(p|R)`
when `δ(p, c) = a` and `0` otherwise, and the root production of a start state `a` the weight
`π(a)`. A derivation of `G` then has fibre mass `P(τ)` at its own state and `0` elsewhere, so the
tree total at `⟨R, a⟩` is the *evaluation probability* `P_δ(R, a)`, the mass of the derivations
from `R` in state `a`. The height (one more than the largest child height) and the node count
(one more than the sum of the children's) are transitions on the state set `ℕ`, with the height
table and the size table as their masked tables: the uncapped height automaton and the uncapped
node counter.

Two general facts about weight tables carry the copy into a grammar. The *productive table* of a
table keeps the productions all of whose children have nonzero tree total; it has the same
derivation masses, tree totals and named-law rows, and from a start of nonzero tree total every
live rule of it has nonzero tree total, so its live part is a countable skeleton: the *constrained
grammar* of the automaton. And a rank that strictly decreases along every reference puts a
skeleton in class WF; along the masked table a state rank that the transition raises does so for
the constrained grammar.

## Main definitions

* `CountableSkeleton.LabeledCopy.evalState` — the state of a derivation.
* `CountableSkeleton.LabeledCopy.evalProb` — the evaluation probability `P_δ(R, a)`.
* `CountableSkeleton.LabeledCopy.maskedTable` — the masked table of a transition with a start
  weight.
* `CountableSkeleton.LabeledCopy.constrainedGrammar` — the live part of its productive table.
* `CountableSkeleton.LabeledCopy.heightStep`, `CountableSkeleton.LabeledCopy.sizeStep` — the
  height and node-count transitions; `CountableSkeleton.LabeledCopy.heightTable`,
  `CountableSkeleton.LabeledCopy.sizeTable` — their masked tables.

## Main results

* `CountableSkeleton.isClassWF_of_rank` — a rank into a well-founded order strictly decreasing
  along every reference puts a skeleton in class WF (every component a singleton).
* `CountableSkeleton.isClassWF_livePart_of_rank` — the same read on the narrowed live part of a
  table from a start of nonzero tree total, the rank decreasing along the references of the
  productions of nonzero weight.
* `CountableSkeleton.LabeledCopy.fiberMass_maskedTable` — the fibre mass of `τ` at `a` is `P(τ)`
  when `τ` is in state `a`, else `0`; any row function, transition and start weight.
* `CountableSkeleton.LabeledCopy.extinctionVector_maskedTable_some`,
  `CountableSkeleton.LabeledCopy.extinctionVector_maskedTable_none` — the tree totals: `P_δ(R, a)`
  at a copy, `Σ_τ π(state of τ)·P(τ)` at the root.
* `CountableSkeleton.LabeledCopy.extinctionDualRows_maskedTable_some`,
  `CountableSkeleton.LabeledCopy.extinctionDualRows_maskedTable_none` — the named-law rows:
  `P(p|R)·Π_z P_δ(S_z, c_z)/P_δ(R, a)` at a copy when `δ(p, c) = a`, and
  `π(a)·P_δ(s, a)/Z(root)` at the root.
* `CountableSkeleton.LabeledCopy.isClassWF_constrainedGrammar` — a state rank into a well-founded
  order, raised by the transition, puts the constrained grammar in class WF.
* `CountableSkeleton.LabeledCopy.evalState_heightStep`,
  `CountableSkeleton.LabeledCopy.evalState_sizeStep` — the states of the two transitions are the
  height and the node count.
* `CountableSkeleton.LabeledCopy.isClassWF_constrainedGrammar_heightStep`,
  `CountableSkeleton.LabeledCopy.isClassWF_constrainedGrammar_sizeStep` — the uncapped height
  automaton and the uncapped node counter give constrained grammars in class WF.
* `CountableSkeleton.extinctionVector_ne_zero_of_productiveTable_ne_zero` — a child of a
  production kept by the productive table has nonzero tree total; any table.

## Modeling decisions

* **States per rule.** The state set is the value set `Φ R` of the rooted labelled copy, countable
  and nonempty at every rule; a single state set is the constant family. A transition is a function,
  so the automaton is deterministic; every derivation of a countable skeleton is finite and has a
  state (no junk value).
* **Acceptance is the start weight.** The masked table's root row is a start weight `π` in `[0, ∞]`
  on the start states; the indicator of an accepting set is the constraint automaton's acceptance,
  and any other start weight is a table row on the start states (a size class, the size tilt's start
  row).
* **The productive table** (`CountableSkeleton.productiveTable`, with its masses, tree totals and
  named-law rows, in `PricedGrammars.Countable.NarrowPart`) is the program's restriction to the
  productive part read on the table: a production with a child of zero tree total gets the weight
  `0`. No derivation mass, tree total or named-law row changes; the live part of the productive
  table is the constrained grammar.
* **Weights in `[0, ∞]`.** Every table is a row function in `[0, ∞]`; no law is formed: the
  named law of a table is a reading where its tree totals are finite and nonzero.

## Scope

* The transition is deterministic; a nondeterministic automaton enters through its subset
  construction, which is not formalised here.
* The constrained grammar is the live part of the productive table; its identification with a
  finite constrained grammar of a finite skeleton is not stated here.
* Class WF of the constrained grammar is proved from a state rank raised by the transition; the
  lexicographic ranks of other annotations are not treated here.

## Tags

tree automaton, constraint automaton, labelled copy, masked table, height, node counter, class WF,
rank, productive table, live part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

/-! ### The rank lemma -/

section Rank

variable {V : Type*} {G : CountableSkeleton V} {α : Type*} [Preorder α]

theorem rank_le_of_reach {r : V → α} (hr : ∀ R S, G.Refs R S → r S < r R) {R S : V}
    (h : G.Reach R S) : r S ≤ r R := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (hr _ _ hbc).le.trans ih

theorem rank_lt_of_transGen {r : V → α} (hr : ∀ R S, G.Refs R S → r S < r R) {R S : V}
    (h : Relation.TransGen G.Refs R S) : r S < r R := by
  induction h with
  | single hab => exact hr _ _ hab
  | tail _ hbc ih => exact (hr _ _ hbc).trans ih

theorem rank_lt_of_reach {r : V → α} (hr : ∀ R S, G.Refs R S → r S < r R) {R S : V}
    (h : G.Reach R S) (hne : R ≠ S) : r S < r R := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact absurd h.symm hne
  · exact rank_lt_of_transGen hr h

/-- **The rank lemma**: a rank into a well-founded order that strictly decreases along every
reference puts a countable skeleton in class WF; every component is then a single rule. -/
theorem isClassWF_of_rank [WellFoundedLT α] (r : V → α) (hr : ∀ R S, G.Refs R S → r S < r R) :
    G.IsClassWF := by
  have heq : ∀ R S, G.Reach R S → G.Reach S R → R = S := fun R S h₁ h₂ => by
    by_contra hne
    exact lt_asymm (rank_lt_of_reach hr h₁ hne) (rank_lt_of_reach hr h₂ (Ne.symm hne))
  refine ⟨fun R => (Set.finite_singleton R).subset fun S hS => (heq R S hS.1 hS.2).symm, ?_⟩
  let f : G.Component → α := Quotient.lift r fun R S h => by rw [heq R S h.1 h.2]
  have hf : ∀ C D : G.Component, C < D → f C < f D := by
    intro C D
    induction C using Quotient.inductionOn with
    | h R =>
    induction D using Quotient.inductionOn with
    | h S =>
    intro hlt
    have hRS : G.Reach S R := hlt.le
    have hne : S ≠ R := fun h => hlt.ne (by rw [h])
    exact rank_lt_of_reach hr hRS hne
  exact ⟨Subrelation.wf (fun {C D} h => hf C D h) (InvImage.wf f wellFounded_lt)⟩

/-- **The rank lemma on a live part**: if a rank into a well-founded order strictly decreases from
`R` to every rule referenced by a production of `R` of nonzero weight, the narrowed live part of
the table from a start of nonzero tree total is in class WF. -/
theorem isClassWF_livePart_of_rank [WellFoundedLT α] (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (r : V → α)
    (hr : ∀ R (p : G.Production R) S, ω R p ≠ 0 → G.mult R p S ≠ 0 → r S < r R) :
    (narrowPart G ω s hs).IsClassWF :=
  isClassWF_of_rank (fun R => r R.1) fun R S ⟨p, hp⟩ =>
    hr R.1 p.1 S.1 ((productiveTable_ne_zero_iff ω R.1 p.1).mp p.2).1 hp

end Rank

/-! ### Tree automata on the rooted labelled copy -/

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}

/-- **The state of a derivation** under a transition `δ`, computed bottom-up: the transition at the
root production applied to the children's states. -/
def evalState (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) :
    ∀ {R : V}, G.Derivation R → Φ R
  | R, .node p ch => δ R p fun z => evalState δ (ch z.1.1 z.2)

theorem evalState_node (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    evalState δ (.node p ch) = δ R p fun z => evalState δ (G.childrenEquiv p ch z) := by
  rw [evalState]
  rfl

open Classical in
/-- **The evaluation probability** `P_δ(R, a)`: the mass under the row function `P` of the
derivations from `R` in state `a`. -/
def evalProb (P : ∀ R, G.Production R → ℝ≥0∞) (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R)
    (R : V) (a : Φ R) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if evalState δ τ = a then G.derivMass P τ else 0

open Classical in
/-- **The evaluation probabilities partition the finishing mass**: `Σ_a P_δ(R, a) = q_P(R)`. -/
theorem tsum_evalProb (P : ∀ R, G.Production R → ℝ≥0∞)
    (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (R : V) :
    ∑' a, evalProb P δ R a = G.extinctionVector P R := by
  rw [← tsum_derivMass]
  unfold evalProb
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun τ => by
    rw [tsum_eq_single (evalState δ τ) fun a ha => if_neg (Ne.symm ha), if_pos rfl]

/-- A reference of a replicated production with nonzero copy reference multiset is the copy named at
some reference of the base production. -/
theorem exists_refTarget_of_copyMult_ne_zero {R : V} (e : ReplicatedProduction G Φ R)
    {y : Option (Σ R : V, Φ R)} (hy : copyMult G Φ e y ≠ 0) : ∃ z, refTarget G Φ e z = y := by
  classical
  rw [copyMult_apply, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨z, (Finset.mem_filter.mp hz).2⟩

variable [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

variable (G Φ) in
open Classical in
/-- **The masked table** of a transition `δ` at a row function `P` with a start weight `π`: on the
rooted labelled copy, the replicated production `⟨p, c⟩` at the copy `⟨R, a⟩` weighs `P(p|R)` when
`δ(p, c) = a` and `0` otherwise; the root production of the start state `a` weighs `π(a)`. -/
def maskedTable (P : ∀ R, G.Production R → ℝ≥0∞)
    (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (s : V) (π : Φ s → ℝ≥0∞) :
    ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞
  | none, a => π (ULift.down a)
  | some x, e => if δ x.1 e.1 e.2 = x.2 then P x.1 e.1 else 0

variable (P : ∀ R, G.Production R → ℝ≥0∞) (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R)
  (s : V) (π : Φ s → ℝ≥0∞)

/-- The masked table is a weight table on the rooted labelled copy with start weight `π`. -/
theorem isWeightTableOn_maskedTable : IsWeightTableOn Φ s π (maskedTable G Φ P δ s π) :=
  fun _ => rfl

open Classical in
/-- **The fibre masses of the masked table**: a derivation `τ` of `G` has fibre mass `P(τ)` at its
own state and `0` at every other value; any row function, transition and start weight. -/
theorem fiberMass_maskedTable {R : V} (τ : G.Derivation R) (a : Φ R) :
    fiberMass s (maskedTable G Φ P δ s π) τ a =
      if evalState δ τ = a then G.derivMass P τ else 0 := by
  induction τ with
  | @node R p ch ih =>
    have ih' : ∀ z b, fiberMass s (maskedTable G Φ P δ s π) (G.childrenEquiv p ch z) b =
        if evalState δ (G.childrenEquiv p ch z) = b then G.derivMass P (G.childrenEquiv p ch z)
        else 0 := fun z b => ih z.1.1 z.2 b
    rw [fiberMass_node, evalState_node, derivMass_node_eq_prod_ref]
    set c₀ : ValueTuple G Φ p := fun z => evalState δ (G.childrenEquiv p ch z)
    rw [tsum_eq_single c₀]
    · have hprod : ∏ z, fiberMass s (maskedTable G Φ P δ s π) (G.childrenEquiv p ch z) (c₀ z) =
          ∏ z, G.derivMass P (G.childrenEquiv p ch z) :=
        Finset.prod_congr rfl fun z _ => by rw [ih' z (c₀ z), if_pos rfl]
      rw [hprod]
      change (if δ R p c₀ = a then P R p else 0) * _ = _
      split_ifs <;> simp
    · intro c hc
      obtain ⟨z, hz⟩ : ∃ z, c z ≠ c₀ z := by
        by_contra h
        push Not at h
        exact hc (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ z) (by rw [ih' z (c z), if_neg (Ne.symm hz)]),
        mul_zero]

/-- **The tree total at a copy is the evaluation probability**: `Z(⟨R, a⟩) = P_δ(R, a)`. -/
theorem extinctionVector_maskedTable_some (R : V) (a : Φ R) :
    (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) (some ⟨R, a⟩) =
      evalProb P δ R a := by
  rw [extinctionVector_rootedCopy_some]
  exact tsum_congr fun τ => fiberMass_maskedTable P δ s π τ a

/-- **The tree total at the root** is `Σ_a π(a)·P_δ(s, a)`. -/
theorem extinctionVector_maskedTable_none :
    (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) none =
      ∑' a, π a * evalProb P δ s a := by
  rw [(isWeightTableOn_maskedTable P δ s π).extinctionVector_none]
  simp_rw [extinctionVector_maskedTable_some]

open Classical in
/-- **The tree total at the root as a sum over the derivations of `G`**:
`Z(root) = Σ_τ π(state of τ)·P(τ)`. -/
theorem extinctionVector_maskedTable_none_eq_tsum :
    (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) none =
      ∑' τ : G.Derivation s, π (evalState δ τ) * G.derivMass P τ := by
  rw [extinctionVector_maskedTable_none]
  unfold evalProb
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (evalState δ τ) fun a ha => by rw [if_neg (Ne.symm ha), mul_zero], if_pos rfl]

open Classical in
/-- **The named-law rows of the masked table at a copy**: at `⟨R, a⟩`, the replicated production
`⟨p, c⟩` has the row `P(p|R)·Π_z P_δ(S_z, c_z)/P_δ(R, a)` when `δ(p, c) = a` and `0` otherwise, the
product over the references `z = (S_z, i)` of `p`. -/
theorem extinctionDualRows_maskedTable_some (x : Σ R : V, Φ R)
    (e : (rootedCopy G Φ s).Production (some x)) :
    (rootedCopy G Φ s).extinctionDualRows (maskedTable G Φ P δ s π) (some x) e =
      if δ x.1 e.1 e.2 = x.2 then
        P x.1 e.1 * (∏ z, evalProb P δ z.1.1 (e.2 z)) / evalProb P δ x.1 x.2
      else 0 := by
  obtain ⟨R, a⟩ := x
  rw [extinctionDualRows_apply, rootedCopy_mult_some, copyMult_prod,
    extinctionVector_maskedTable_some]
  simp_rw [refTarget, extinctionVector_maskedTable_some]
  change (if δ R e.1 e.2 = a then P R e.1 else 0) * _ / _ = _
  split_ifs
  · rfl
  · rw [zero_mul, ENNReal.zero_div]

/-- **The named-law row of the masked table at the root**: the start state `a` has the row
`π(a)·P_δ(s, a)/Z(root)`. -/
theorem extinctionDualRows_maskedTable_none (a : (rootedCopy G Φ s).Production none) :
    (rootedCopy G Φ s).extinctionDualRows (maskedTable G Φ P δ s π) none a =
      π (ULift.down a) * evalProb P δ s (ULift.down a) /
        ∑' b, π b * evalProb P δ s b := by
  rw [extinctionDualRows_apply, rootedCopy_mult_none, Finsupp.prod_single_index (by rw [pow_zero]),
    pow_one, extinctionVector_maskedTable_some, extinctionVector_maskedTable_none]
  rfl

/-! ### The constrained grammar -/

variable {P δ s π} in
/-- From a root of nonzero tree total every live rule of the productive masked table has nonzero
tree total. -/
theorem constrainedGrammar_h0
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) none ≠ 0) :
    ∀ x, (rootedCopy G Φ s).IsLive ((rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s π))
        none x →
      (rootedCopy G Φ s).extinctionVector
        ((rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s π)) x ≠ 0 :=
  extinctionVector_ne_zero_of_isLive_productiveTable hs

/-- **The constrained grammar** of a transition `δ` at a row function `P` with a start weight `π`,
where the root has nonzero tree total: the live part, from the root, of the productive masked
table — the copies reached from the root through productions of nonzero weight all of whose
children have nonzero tree total. -/
abbrev constrainedGrammar
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) none ≠ 0) :
    CountableSkeleton {x // (rootedCopy G Φ s).IsLive
      ((rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s π)) none x} :=
  (rootedCopy G Φ s).livePart _ none (constrainedGrammar_h0 hs)

/-- **The constrained grammar is in class WF** when a state rank into a well-founded order is
raised by the transition: every child state ranks strictly below the state the transition gives. -/
theorem isClassWF_constrainedGrammar {α : Type*} [Preorder α] [WellFoundedLT α]
    (rk : ∀ R, Φ R → α) (hrk : ∀ R (p : G.Production R) (c : ValueTuple G Φ p) z,
      rk z.1.1 (c z) < rk R (δ R p c))
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s π) none ≠ 0) :
    (constrainedGrammar P δ s π hs).IsClassWF := by
  classical
  let r : Option (Σ R : V, Φ R) → WithTop α := fun x => x.elim ⊤ fun y => (rk y.1 y.2 : WithTop α)
  refine isClassWF_livePart_of_rank _ none hs r fun x e y hm hy => ?_
  cases x with
  | none =>
    rw [rootedCopy_mult_none, Finsupp.single_apply] at hy
    have hy' : y = some ⟨s, ULift.down e⟩ := by
      by_contra h
      exact hy (if_neg (Ne.symm h))
    subst hy'
    exact WithTop.coe_lt_top _
  | some x =>
    obtain ⟨R, a⟩ := x
    have hδ : δ R e.1 e.2 = a := by
      by_contra h
      exact hm (if_neg h)
    rw [rootedCopy_mult_some] at hy
    obtain ⟨z, rfl⟩ := exists_refTarget_of_copyMult_ne_zero _ hy
    change (rk z.1.1 (e.2 z) : WithTop α) < (rk R a : WithTop α)
    rw [WithTop.coe_lt_coe, ← hδ]
    exact hrk R e.1 e.2 z

/-! ### The height and the node count -/

variable (G) in
/-- **The height transition** on the state set `ℕ`: one more than the largest child state (one at
a terminal production). -/
def heightStep : ∀ R (p : G.Production R), ValueTuple G (fun _ => ℕ) p → ℕ :=
  fun _ _ c => Finset.univ.sup c + 1

variable (G) in
/-- **The node-count transition** on the state set `ℕ`: one more than the sum of the child
states. -/
def sizeStep : ∀ R (p : G.Production R), ValueTuple G (fun _ => ℕ) p → ℕ :=
  fun _ _ c => 1 + ∑ z, c z

/-- **The state of the height transition is the height.** -/
theorem evalState_heightStep {R : V} (τ : G.Derivation R) :
    evalState (heightStep G) τ = τ.height := by
  induction τ with
  | @node R p ch ih =>
    have ih' : ∀ z, evalState (heightStep G) (G.childrenEquiv p ch z) =
        (G.childrenEquiv p ch z).height := fun z => ih z.1.1 z.2
    rw [evalState_node, Derivation.height_node]
    simp_rw [ih']
    rw [heightStep]
    congr 1
    rw [← Finset.univ_sigma_univ, Finset.sup_sigma, Finset.univ_eq_attach]
    exact Finset.sup_attach _ fun S => Finset.univ.sup fun i => (ch S i).height

/-- **The state of the node-count transition is the node count.** -/
theorem evalState_sizeStep {R : V} (τ : G.Derivation R) :
    evalState (sizeStep G) τ = τ.nodeCount := by
  induction τ with
  | @node R p ch ih =>
    have ih' : ∀ z, evalState (sizeStep G) (G.childrenEquiv p ch z) =
        (G.childrenEquiv p ch z).nodeCount := fun z => ih z.1.1 z.2
    rw [evalState_node, Derivation.nodeCount_node_eq_sum_ref]
    simp_rw [ih']
    rw [sizeStep]

variable (G) in
/-- **The height table** at a row function `P` with a start weight `π` on the heights: the masked
table of the height transition (the uncapped height automaton). -/
abbrev heightTable (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (π : ℕ → ℝ≥0∞) :
    ∀ x, (rootedCopy G (fun _ => ℕ) s).Production x → ℝ≥0∞ :=
  maskedTable G (fun _ => ℕ) P (heightStep G) s π

variable (G) in
/-- **The size table** at a row function `P` with a start weight `π` on the sizes: the masked table
of the node-count transition (the uncapped node counter). -/
abbrev sizeTable (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) (π : ℕ → ℝ≥0∞) :
    ∀ x, (rootedCopy G (fun _ => ℕ) s).Production x → ℝ≥0∞ :=
  maskedTable G (fun _ => ℕ) P (sizeStep G) s π

/-- **The uncapped height automaton gives a constrained grammar in class WF**: every copy
references copies of strictly smaller height. -/
theorem isClassWF_constrainedGrammar_heightStep (P : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (π : ℕ → ℝ≥0∞)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (heightTable G P s π) none ≠ 0) :
    (constrainedGrammar P (heightStep G) s π hs).IsClassWF :=
  isClassWF_constrainedGrammar (Φ := fun _ => ℕ) P (heightStep G) s π (α := ℕ) (fun _ h => h)
    (fun _ _ c z => Nat.lt_succ_of_le (Finset.le_sup (f := c) (Finset.mem_univ z))) hs

/-- **The uncapped node counter gives a constrained grammar in class WF**: every copy references
copies of strictly smaller size. -/
theorem isClassWF_constrainedGrammar_sizeStep (P : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (π : ℕ → ℝ≥0∞)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G P s π) none ≠ 0) :
    (constrainedGrammar P (sizeStep G) s π hs).IsClassWF :=
  isClassWF_constrainedGrammar (Φ := fun _ => ℕ) P (sizeStep G) s π (α := ℕ) (fun _ n => n)
    (fun _ _ c z => Nat.lt_one_add_iff.mpr
      (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))) hs

end LabeledCopy

end CountableSkeleton

namespace CountableSkeleton

/-- **A child of a production kept by the productive table has nonzero tree total.** -/
theorem extinctionVector_ne_zero_of_productiveTable_ne_zero
    {W : Type*} {H : CountableSkeleton W} {ω : ∀ R, H.Production R → ℝ≥0∞} {R : W}
    {p : H.Production R} (h : H.productiveTable ω R p ≠ 0) {S : W} (hS : H.mult R p S ≠ 0) :
    H.extinctionVector ω S ≠ 0 := by
  intro hz
  apply h
  unfold CountableSkeleton.productiveTable
  rw [if_pos]
  rw [Finsupp.prod, Finset.prod_eq_zero_iff]
  exact ⟨S, Finsupp.mem_support_iff.mpr hS, by rw [hz]; exact zero_pow hS⟩

end CountableSkeleton

end PricedGrammars

end
