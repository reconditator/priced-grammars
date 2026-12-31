/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
public import PricedGrammars.Countable.RecursiveMarkovChainRuns
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.MarkArraySlots
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.PathProbability
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# The outcome law read on vertex labels is the run of a recursive Markov chain

Let `𝔠` be a recursive Markov chain on countably many vertices, `ot` its outcome probabilities and
`Q^oc` its outcome law (`RecursiveMarkovChain.outcomeLaw`), on the pairs `(v, ℴ)` with
`ot(v, ℴ) > 0`. A tree of `Q^oc` is read on its vertex labels as a tree of vertices
(`RecursiveMarkovChain.vertexTreeOf`): the outcomes are forgotten, the child of an ordinary vertex
and the inlet child of a call vertex are the first child, the return child of a call vertex the
second. The *outcome law from `v` read on vertex labels*
(`RecursiveMarkovChain.outcomeVertexTreeLaw`) is `Σ_{ℴ ∈ oc(v)} ot(v, ℴ)` times the law of the
tree read from `(v, ℴ)`.

Under `Q^oc` the subtree at a node of outcome an outlet `x` is finite almost surely and its last
vertex read depth first is `x`; at a node of outcome `nr` it is infinite almost surely. So the
outcome of a node is almost surely a function of the vertex labels of its subtree. The outcome law
from `v` read on vertex labels obeys the run's one-step rule
(`RecursiveMarkovChain.IsRunFamily`), and by `RecursiveMarkovChain.IsRunFamily.unique` it is the
only family that does.

## Main definitions

* `RecursiveMarkovChain.inletPair`, `RecursiveMarkovChain.returnPair` — the first and second child
  pair of a production of the outcome skeleton.
* `RecursiveMarkovChain.vertexTreeOf` — the tree of vertices read from a production array from a
  pair with `ot > 0`.
* `RecursiveMarkovChain.pairVertexTreeLaw` — the law of that tree (zero at a pair with `ot = 0`).
* `RecursiveMarkovChain.outcomeVertexTreeLaw` — the outcome law from a vertex read on vertex
  labels.
* `RecursiveMarkovChain.VertexTree.endOf` — the last vertex read depth first of a finite tree of
  vertices, `none` for an infinite one.

## Main results

* `RecursiveMarkovChain.isRunFamily_outcomeVertexTreeLaw` — the outcome law read on vertex labels
  obeys the run's one-step rule.
* `RecursiveMarkovChain.isRunFamily_iff` — a family of laws on trees of vertices obeys the rule iff
  it is the outcome law read on vertex labels: existence and uniqueness.
* `RecursiveMarkovChain.ae_vertexTreeOf_mem_endsAt`,
  `RecursiveMarkovChain.ae_vertexTreeOf_notMem_range` — from a pair `(v, x)` the tree is almost
  surely finite and ends at `x`; from `(v, nr)` it is almost surely infinite.
* `RecursiveMarkovChain.ae_forall_isNode_endOf` — almost surely, at every node of the tree, the
  outcome is the end of the subtree's vertex labels.
* `RecursiveMarkovChain.outcomeRun` — in one statement: the subtrees and their ends, the sum
  `Σ_{ℴ ∈ oc(v)} ot(v, ℴ) = 1`, existence and uniqueness.

## Modeling decisions

* **The tree read from a production array.** The tree of `Q^oc` from a pair is read from the
  production array of `CountableSkeleton.ProperLaw.productionArrayLaw`; its first child is the
  reference to the inlet pair of the production, its second the reference to the return pair (the
  second copy when the two pairs are one). A child whose pair has `ot = 0` is not a rule of the
  sub-skeleton; such a production has probability zero.
* **Weights at a pair.** `RecursiveMarkovChain.pairVertexTreeLaw` is zero at a pair with `ot = 0`,
  so the outcome law from `v` is the sum over all outcomes of `v`.
* **Read, never installed.** The outcome law and its reading are read from the chain's rows; no row
  is formed or changed.

## Scope

* No stack appears here. That the family, read depth first, is the chain's run on stack
  configurations is `PricedGrammars.RecursiveMarkovChain.map_depthFirstRun_outcomeVertexTreeLaw`.
* The vertices are countable.

## Tags

recursive Markov chain, outcome law, run, tree of vertices, one-step rule, uniqueness
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory
open MarkedGaltonWatson (Sample shift Extinct generation IsNode typeAt slots markArrayLaw)

namespace PricedGrammars

open scoped CountableSkeleton.ProductionSpace

namespace RecursiveMarkovChain

open CountableSkeleton VertexTree

variable {V : Type*} {Rt : Type*}

/-! ### The children of a production -/

/-- The reference vector of an optional rule: one reference to it, or none. -/
def optSingle {α : Type*} : Option α → α →₀ ℕ
  | none => 0
  | some a => Finsupp.single a 1

/-- The optional factor of a vector at an optional rule: the value there, or one. -/
def optFactor {α : Type*} (s : α → ℝ≥0∞) : Option α → ℝ≥0∞
  | none => 1
  | some a => s a

theorem prod_optSingle_add {α : Type*} (I J : Option α) (s : α → ℝ≥0∞) :
    (optSingle I + optSingle J).prod (fun S k => s S ^ k) = optFactor s I * optFactor s J := by
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)]
  cases I <;> cases J <;> simp [optSingle, optFactor]

open scoped Classical in
/-- The reference to an optional rule in the sub-skeleton on `A`: `(S, k)` when the rule `S` lies
in `A`, none otherwise. -/
def refOf {α : Type*} {A : Set α} (I : Option α) (k : ℕ) : Option (A × ℕ) :=
  I.bind fun S => if h : S ∈ A then some (⟨S, h⟩, k) else none

theorem refOf_eq_some {α : Type*} {A : Set α} {I : Option α} {k : ℕ} {s : A × ℕ}
    (h : refOf I k = some s) : I = some s.1.1 ∧ s.2 = k := by
  cases I with
  | none => simp [refOf] at h
  | some S =>
    simp only [refOf, Option.bind_some] at h
    split_ifs at h with hS
    cases h
    exact ⟨rfl, rfl⟩

open scoped Classical in
/-- The index of the second reference: `1` when the two optional rules are one, `0` otherwise. -/
def secondIndex {α : Type*} (I J : Option α) : ℕ := if I = J then 1 else 0

open scoped Classical in
/-- **The references of a production with at most two of them**: the references of
`(⟨I⟩ + ⟨J⟩)` cut to `A` are `(I, 0)` and `(J, k)`, `k = 1` when the two are one rule. -/
theorem lt_subtypeDomain_iff {α : Type*} {A : Set α} (I J : Option α) (s : A × ℕ) :
    s.2 < ((optSingle I + optSingle J).subtypeDomain (· ∈ A)) s.1 ↔
      refOf I 0 = some s ∨ refOf J (secondIndex I J) = some s := by
  unfold secondIndex
  obtain ⟨⟨S, hS⟩, i⟩ := s
  simp only [Finsupp.subtypeDomain_apply, Finsupp.coe_add, Pi.add_apply]
  cases I with
  | none =>
    cases J with
    | none => simp [optSingle, refOf]
    | some T =>
      by_cases hT : T = S
      · subst hT
        simp [optSingle, refOf, hS, eq_comm]
      · simp [optSingle, refOf, hT]
  | some T =>
    cases J with
    | none =>
      by_cases hT : T = S
      · subst hT
        simp [optSingle, refOf, hS, eq_comm]
      · simp [optSingle, refOf, hT]
    | some U =>
      by_cases hT : T = S <;> by_cases hU : U = S
      · subst hT hU
        simp only [optSingle, Finsupp.single_eq_same, refOf, Option.bind_some, hS, dite_true,
          Option.some.injEq, Prod.mk.injEq, true_and, if_true]
        omega
      · subst hT
        have : ¬ (some T = some U) := fun h => hU (Option.some.inj h).symm
        simp [optSingle, refOf, hS, hU, this, eq_comm]
      · subst hU
        have : ¬ (some T = some U) := fun h => hT (Option.some.inj h)
        simp [optSingle, refOf, hS, hT, this, eq_comm]
      · simp [optSingle, refOf, hT, hU]

variable (𝔠 : RecursiveMarkovChain V Rt)

open scoped Classical in
/-- **The first child pair** of the production named by `s` at the pair `R`: `(v′, ℴ)` at an
ordinary vertex; at a call vertex `c` the inlet pair `(il(c), x′)` of the production `some x′`
and `(il(c), nr)` of the production `⟨(il(c), nr)⟩`; none otherwise. -/
def inletPair (R : 𝔠.OutcomePair) (s : Option V) : Option 𝔠.OutcomePair :=
  match s, 𝔠.kind R.1.1 with
  | some w, .ordinary => some (𝔠.pair w R.1.2)
  | some w, .call => some (𝔠.pair (𝔠.inlet R.1.1) (some w))
  | none, .call => if R.1.2 = none then some (𝔠.pair (𝔠.inlet R.1.1) none) else none
  | _, _ => none

/-- **The second child pair** of the production named by `s` at the pair `R`: the return pair
`(rv(c, x′), ℴ)` of the production `some x′` at a call vertex `c`; none otherwise. -/
def returnPair (R : 𝔠.OutcomePair) (s : Option V) : Option 𝔠.OutcomePair :=
  match s, 𝔠.kind R.1.1 with
  | some w, .call => some (𝔠.pair (𝔠.returnVertex R.1.1 w) R.1.2)
  | _, _ => none

variable {𝔠}

/-- The references of a production of the outcome skeleton are its first and its second child pair.
-/
theorem outcomeMult_eq_optSingle (R : 𝔠.OutcomePair) (s : Option V) :
    𝔠.outcomeMult R.1.1 R.1.2 s = optSingle (𝔠.inletPair R s) + optSingle (𝔠.returnPair R s) := by
  cases s <;> rcases hk : 𝔠.kind R.1.1 <;>
    simp only [outcomeMult, inletPair, returnPair, hk, optSingle, add_zero]
  split_ifs <;> rfl

/-! ### The tree of vertices read from a production array -/

variable (𝔠) [Countable V]

/-- **The reference to a child** of the production named by `s` at a pair `R` with `ot(R) > 0`, in
the sub-skeleton of the pairs with `ot > 0`: `false` the reference to the first child pair, `true`
that to the second (its second copy when the two pairs are one); none when there is no such child
or its pair has `ot = 0`. -/
def childRef (R : {R | 0 < 𝔠.outcomeProb R}) (s : Option V) :
    Bool → Option ({R | 0 < 𝔠.outcomeProb R} × ℕ)
  | false => refOf (𝔠.inletPair R.1 s) 0
  | true => refOf (𝔠.returnPair R.1 s) (secondIndex (𝔠.inletPair R.1 s) (𝔠.returnPair R.1 s))

/-- The label at the address `a` of the tree of vertices read from the production array `ω` from
the pair `R`: the vertex of the node reached by following the references to the children, none when
there is no node there. -/
def vertexTreeAt : List Bool →
    Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production →
    {R | 0 < 𝔠.outcomeProb R} → Option V
  | [], _, R => some R.1.1.1
  | b :: a, ω, R => match 𝔠.childRef R (ω [] R).1 b with
    | none => none
    | some s => vertexTreeAt a (shift [s] ω) s.1

/-- **The tree of vertices read from a production array** from a pair `R` with `ot(R) > 0`: the
tree of the outcome law from `R` with its outcomes forgotten, the first child the inlet child. -/
def vertexTreeOf
    (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
    (R : {R | 0 < 𝔠.outcomeProb R}) : VertexTree V := fun a => 𝔠.vertexTreeAt a ω R

/-- The tree of vertices read at a child of the root (empty when there is no such child). -/
def childTree
    (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
    (R : {R | 0 < 𝔠.outcomeProb R}) (b : Bool) : VertexTree V :=
  match 𝔠.childRef R (ω [] R).1 b with
  | none => VertexTree.empty
  | some s => 𝔠.vertexTreeOf (shift [s] ω) s.1

variable {𝔠}

theorem vertexTreeOf_eq_mk
    (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
    (R : {R | 0 < 𝔠.outcomeProb R}) :
    𝔠.vertexTreeOf ω R =
      VertexTree.mk (some R.1.1.1) (𝔠.childTree ω R false) (𝔠.childTree ω R true) := by
  funext a
  rcases a with _ | ⟨_ | _, a⟩
  · rfl
  all_goals
    simp only [vertexTreeOf, vertexTreeAt, VertexTree.mk, childTree]
    split <;> rename_i h <;> simp only [h] <;> rfl

theorem subtree_vertexTreeOf
    (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
    (R : {R | 0 < 𝔠.outcomeProb R}) (b : Bool) :
    subtree b (𝔠.vertexTreeOf ω R) = 𝔠.childTree ω R b := by
  rw [vertexTreeOf_eq_mk, subtree_mk]
  cases b <;> rfl

@[simp] theorem vertexTreeOf_nil
    (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
    (R : {R | 0 < 𝔠.outcomeProb R}) : 𝔠.vertexTreeOf ω R [] = some R.1.1.1 := rfl

/-- **The children of a production are its references in the sub-skeleton**: a reference of a
production in the sub-skeleton of the pairs with `ot > 0` is the one to its first or to its second
child. -/
theorem mem_slots_iff_childRef (R : {R | 0 < 𝔠.outcomeProb R})
    (p : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production R)
    (s : {R | 0 < 𝔠.outcomeProb R} × ℕ) :
    s ∈ slots ((𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p) ↔
      𝔠.childRef R p.1 false = some s ∨ 𝔠.childRef R p.1 true = some s := by
  rw [MarkedGaltonWatson.mem_slots]
  change s.2 < ((𝔠.outcomeMult R.1.1.1 R.1.1.2 p.1).subtypeDomain _) s.1 ↔ _
  rw [outcomeMult_eq_optSingle]
  exact lt_subtypeDomain_iff (𝔠.inletPair R.1 p.1) (𝔠.returnPair R.1 p.1) s

/-- Each label of the tree read from a production array is a measurable function of the array. -/
theorem measurable_vertexTreeAt (a : List Bool) (R : {R | 0 < 𝔠.outcomeProb R}) :
    @Measurable _ _ _ ⊤ (fun ω => 𝔠.vertexTreeAt a ω R) := by
  let _ : MeasurableSpace (Option V) := ⊤
  induction a generalizing R with
  | nil => exact measurable_const
  | cons b a ih =>
    let g : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production ×
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production R →
        Option V := fun x => match 𝔠.childRef R x.2.1 b with
      | none => none
      | some s => 𝔠.vertexTreeAt a (shift [s] x.1) s.1
    have hg : Measurable g := by
      refine measurable_from_prod_countable_left fun p => ?_
      simp only [g]
      split
      · exact measurable_const
      · exact (ih _).comp (MarkedGaltonWatson.measurable_shift _)
    exact hg.comp (measurable_id.prodMk ((measurable_pi_apply R).comp (measurable_pi_apply [])))

theorem measurable_vertexTreeOf (R : {R | 0 < 𝔠.outcomeProb R}) :
    Measurable fun ω => 𝔠.vertexTreeOf ω R :=
  measurable_of_apply fun a _ =>
    measurable_vertexTreeAt a R (MeasurableSpace.measurableSet_top)

variable (𝔠)

/-- **The law of the tree of vertices from a pair** `R`: the outcome law's tree from `R` read on
its vertex labels when `ot(R) > 0`; zero when `ot(R) = 0`. -/
def pairVertexTreeLaw (R : 𝔠.OutcomePair) : Measure (VertexTree V) :=
  if h : 0 < 𝔠.outcomeProb R then
    𝔠.outcomeLaw.productionArrayLaw.map fun ω => 𝔠.vertexTreeOf ω ⟨R, h⟩
  else 0

/-- **The outcome law from `v` read on vertex labels**: `Σ_{ℴ ∈ oc(v)} ot(v, ℴ)` times the law of
the tree of vertices read from `(v, ℴ)`. -/
def outcomeVertexTreeLaw (v : V) : Measure (VertexTree V) :=
  Measure.sum fun o : 𝔠.Outcome v =>
    𝔠.outcomeProb ⟨(v, o.1), o.2⟩ • 𝔠.pairVertexTreeLaw ⟨(v, o.1), o.2⟩

/-- The weighted law at an optional child pair: `ot(S)` times the law of the tree from `S`, and
the point mass at the empty tree when there is no child (read on an event). -/
def childWeight (I : Option 𝔠.OutcomePair) (E : Set (VertexTree V)) : ℝ≥0∞ :=
  match I with
  | none => E.indicator 1 VertexTree.empty
  | some S => 𝔠.outcomeProb S * 𝔠.pairVertexTreeLaw S E

variable {𝔠}

theorem pairVertexTreeLaw_of_pos (R : {R | 0 < 𝔠.outcomeProb R}) :
    𝔠.pairVertexTreeLaw R.1 =
      𝔠.outcomeLaw.productionArrayLaw.map fun ω => 𝔠.vertexTreeOf ω R := by
  rw [pairVertexTreeLaw, dif_pos (show 0 < 𝔠.outcomeProb R.1 from R.2)]

theorem pairVertexTreeLaw_of_not_pos {R : 𝔠.OutcomePair} (h : ¬ 0 < 𝔠.outcomeProb R) :
    𝔠.pairVertexTreeLaw R = 0 := by
  rw [pairVertexTreeLaw, dif_neg h]

theorem pairVertexTreeLaw_le_one (R : 𝔠.OutcomePair) (E : Set (VertexTree V)) :
    𝔠.pairVertexTreeLaw R E ≤ 1 := by
  by_cases h : 0 < 𝔠.outcomeProb R
  · rw [pairVertexTreeLaw_of_pos ⟨R, h⟩]
    have := Measure.isProbabilityMeasure_map (μ := 𝔠.outcomeLaw.productionArrayLaw)
      (measurable_vertexTreeOf ⟨R, h⟩).aemeasurable
    exact prob_le_one
  · rw [pairVertexTreeLaw_of_not_pos h]
    simp

theorem pairVertexTreeLaw_univ {R : 𝔠.OutcomePair} (h : 0 < 𝔠.outcomeProb R) :
    𝔠.pairVertexTreeLaw R Set.univ = 1 := by
  rw [pairVertexTreeLaw_of_pos ⟨R, h⟩, Measure.map_apply (measurable_vertexTreeOf _)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The law at an optional reference: the law of the tree from its pair, or the point mass at the
empty tree (read on an event). -/
def refLaw (σ : Option ({R | 0 < 𝔠.outcomeProb R} × ℕ)) (E : Set (VertexTree V)) : ℝ≥0∞ :=
  match σ with
  | none => E.indicator 1 VertexTree.empty
  | some s => 𝔠.pairVertexTreeLaw s.1.1 E

/-- The optional factor of the outcome probabilities `ot` times the law at the reference to an
optional child pair is its weighted law. -/
theorem optFactor_mul_refLaw (I : Option 𝔠.OutcomePair) (k : ℕ) (E : Set (VertexTree V)) :
    optFactor 𝔠.outcomeProb I * refLaw (refOf I k) E = 𝔠.childWeight I E := by
  cases I with
  | none => simp [optFactor, refOf, refLaw, childWeight]
  | some S =>
    by_cases hS : 0 < 𝔠.outcomeProb S
    · simp [optFactor, refOf, refLaw, childWeight, hS]
    · have h0 : 𝔠.outcomeProb S = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hS)
      simp [optFactor, refOf, refLaw, childWeight, h0]

theorem childWeight_le_optFactor (I : Option 𝔠.OutcomePair) (E : Set (VertexTree V)) :
    𝔠.childWeight I E ≤ optFactor 𝔠.outcomeProb I := by
  cases I with
  | none =>
    simp only [childWeight, optFactor]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  | some S =>
    simp only [childWeight, optFactor]
    exact mul_le_of_le_one_right' (pairVertexTreeLaw_le_one S E)

theorem secondIndex_le_one {α : Type*} (I J : Option α) : secondIndex I J ≤ 1 := by
  unfold secondIndex
  split_ifs <;> omega

theorem secondIndex_of_ne {α : Type*} {I J : Option α} (h : I ≠ J) : secondIndex I J = 0 := by
  unfold secondIndex
  rw [if_neg h]

theorem secondIndex_self {α : Type*} (I : Option α) : secondIndex I I = 1 := by
  unfold secondIndex
  rw [if_pos rfl]

/-! ### The first step of the tree read from a production array -/

variable (𝔠) in
/-- The reference and the event at a child of the root: the reference to the child and the event
that the tree read there lies in `E`; when there is no child, a reference no production uses and the
event, sure or impossible, that the empty tree lies in `E`. -/
def refEvent (R : {R | 0 < 𝔠.outcomeProb R}) (s : Option V) (b : Bool) (E : Set (VertexTree V)) :
    ({R | 0 < 𝔠.outcomeProb R} × ℕ) ×
      Set (Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production) :=
  match 𝔠.childRef R s b with
  | none => ((R, 5 + b.toNat), {_ω | VertexTree.empty ∈ E})
  | some t => (t, (fun ω => 𝔠.vertexTreeOf ω t.1) ⁻¹' E)

theorem childTree_mem_iff
    {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production}
    {R : {R | 0 < 𝔠.outcomeProb R}}
    {p : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production R}
    (hω : ω [] R = p) (b : Bool) (E : Set (VertexTree V)) :
    𝔠.childTree ω R b ∈ E ↔
      shift [(𝔠.refEvent R p.1 b E).1] ω ∈ (𝔠.refEvent R p.1 b E).2 := by
  unfold childTree refEvent
  rw [hω]
  split <;> rfl

theorem measure_refEvent (R : {R | 0 < 𝔠.outcomeProb R}) (s : Option V) (b : Bool)
    {E : Set (VertexTree V)} (hE : MeasurableSet E) :
    𝔠.outcomeLaw.productionArrayLaw (𝔠.refEvent R s b E).2 = refLaw (𝔠.childRef R s b) E := by
  unfold refEvent refLaw
  split
  · by_cases h : VertexTree.empty ∈ E
    · simp [h]
    · simp [h]
  · rename_i t _
    rw [pairVertexTreeLaw_of_pos t.1, Measure.map_apply (measurable_vertexTreeOf _) hE]

theorem refEvent_fst_ne (R : {R | 0 < 𝔠.outcomeProb R}) (s : Option V)
    (E₁ E₂ : Set (VertexTree V)) :
    (𝔠.refEvent R s false E₁).1 ≠ (𝔠.refEvent R s true E₂).1 := by
  unfold refEvent childRef
  rcases h₀ : refOf (𝔠.inletPair R.1 s) 0 with _ | t₀ <;>
    rcases h₁ : refOf (𝔠.returnPair R.1 s)
      (secondIndex (𝔠.inletPair R.1 s) (𝔠.returnPair R.1 s)) with _ | t₁
  · simp
  · intro h
    have h₂ := congrArg Prod.snd h
    have e := (refOf_eq_some h₁).2
    have := secondIndex_le_one (𝔠.inletPair R.1 s) (𝔠.returnPair R.1 s)
    simp only [Bool.toNat_false] at h₂
    omega
  · intro h
    have h₂ := congrArg Prod.snd h
    have e := (refOf_eq_some h₀).2
    simp only [Bool.toNat_true] at h₂
    omega
  · have e₀ := refOf_eq_some h₀
    have e₁ := refOf_eq_some h₁
    intro h
    simp only at h
    subst h
    by_cases hIJ : 𝔠.inletPair R.1 s = 𝔠.returnPair R.1 s
    · rw [hIJ, secondIndex_self] at e₁
      omega
    · exact hIJ (e₀.1.trans e₁.1.symm)

/-- **The first step of the tree read from a production array**: the probability that the trees
read at the two children of the root lie in `E₁` and `E₂` is the sum over the productions `p` of
the root of `Q^oc(p)` times the laws at the references of `p` to the two children. -/
theorem productionArrayLaw_childTree (R : {R | 0 < 𝔠.outcomeProb R}) {E₁ E₂ : Set (VertexTree V)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeLaw.productionArrayLaw {ω | 𝔠.childTree ω R false ∈ E₁ ∧ 𝔠.childTree ω R true ∈ E₂} =
      ∑' p, 𝔠.outcomeLaw.rows R p * refLaw (𝔠.childRef R p.1 false) E₁ *
        refLaw (𝔠.childRef R p.1 true) E₂ := by
  classical
  set X := {ω | 𝔠.childTree ω R false ∈ E₁ ∧ 𝔠.childTree ω R true ∈ E₂} with hXdef
  have hX : MeasurableSet X := by
    have : X = (fun ω => 𝔠.vertexTreeOf ω R) ⁻¹' (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) := by
      ext ω
      simp [hXdef, subtree_vertexTreeOf]
    rw [this]
    exact measurable_vertexTreeOf R
      (((measurable_subtree false) hE₁).inter ((measurable_subtree true) hE₂))
  have hroot : ∀ p, MeasurableSet {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
      {R | 0 < 𝔠.outcomeProb R}).Production | ω [] R = p} := fun p =>
    (measurable_pi_apply R).comp (measurable_pi_apply []) (measurableSet_singleton p)
  have hU : X = ⋃ p, {ω | ω [] R = p} ∩ X := by
    ext ω
    simp
  rw [hU, measure_iUnion]
  · refine tsum_congr fun p => ?_
    set d₀ := 𝔠.refEvent R p.1 false E₁
    set d₁ := 𝔠.refEvent R p.1 true E₂
    have hne : d₀.1 ≠ d₁.1 := refEvent_fst_ne R p.1 E₁ E₂
    let B : {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production) :=
      fun s => if s = d₀.1 then d₀.2 else d₁.2
    have hB : ∀ s, MeasurableSet (B s) := by
      have h₀ : MeasurableSet d₀.2 := by
        unfold d₀ refEvent
        split
        · exact MeasurableSet.const _
        · exact measurable_vertexTreeOf _ hE₁
      have h₁ : MeasurableSet d₁.2 := by
        unfold d₁ refEvent
        split
        · exact MeasurableSet.const _
        · exact measurable_vertexTreeOf _ hE₂
      intro s
      simp only [B]
      split_ifs
      · exact h₀
      · exact h₁
    have hT : MeasurableSet {x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
        {R | 0 < 𝔠.outcomeProb R}).Production R | x R = p} :=
      measurable_pi_apply R (measurableSet_singleton p)
    have hset : {ω | ω [] R = p} ∩ X =
        {ω | ω [] ∈ {x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production R | x R = p} ∧
          ∀ s ∈ ({d₀.1, d₁.1} : Finset _), shift [s] ω ∈ B s} := by
      ext ω
      simp only [hXdef, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, B, if_neg hne.symm]
      constructor
      · rintro ⟨hω, h₁, h₂⟩
        exact ⟨hω, (childTree_mem_iff hω false E₁).1 h₁, (childTree_mem_iff hω true E₂).1 h₂⟩
      · rintro ⟨hω, h₁, h₂⟩
        exact ⟨hω, (childTree_mem_iff hω false E₁).2 h₁, (childTree_mem_iff hω true E₂).2 h₂⟩
    rw [hset, MarkedGaltonWatson.markArrayLaw_root_mem_forall_shift_mem _ hT _ hB,
      Finset.prod_pair hne]
    simp only [B, if_pos rfl, if_neg hne.symm]
    have hp : Measure.infinitePi 𝔠.outcomeLaw.productionMeasure
        {x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production R |
          x R = p} = 𝔠.outcomeLaw.rows R p := by
      rw [← ProperLaw.productionMeasure_singleton]
      exact (measurePreserving_eval_infinitePi 𝔠.outcomeLaw.productionMeasure R).measure_preimage
        (measurableSet_singleton p).nullMeasurableSet
    rw [measure_refEvent _ _ _ hE₁, measure_refEvent _ _ _ hE₂, hp, mul_assoc]
  · intro p q hpq
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    rw [Set.disjoint_left]
    intro ω hp hq
    exact hpq (hp.symm.trans hq)
  · exact fun p => (hroot p).inter hX

/-! ### The weighted first step at a pair -/

/-- **The weighted first step at a pair**: `ot(R)` times the probability that the trees at the two
children of the root of the tree from `R` lie in `E₁` and `E₂` is the sum over the productions `p`
of `R` of their weight times the weighted laws at the two child pairs of `p`. -/
theorem outcomeProb_mul_pairVertexTreeLaw (R : 𝔠.OutcomePair) {E₁ E₂ : Set (VertexTree V)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeProb R * 𝔠.pairVertexTreeLaw R (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      ∑' p : 𝔠.outcomeSkeleton.Production R, 𝔠.outcomeTable R p *
        𝔠.childWeight (𝔠.inletPair R p.1) E₁ * 𝔠.childWeight (𝔠.returnPair R p.1) E₂ := by
  have hb : ∀ p : 𝔠.outcomeSkeleton.Production R,
      (𝔠.outcomeSkeleton.mult R p).prod (fun S k => 𝔠.outcomeProb S ^ k) =
        optFactor 𝔠.outcomeProb (𝔠.inletPair R p.1) *
          optFactor 𝔠.outcomeProb (𝔠.returnPair R p.1) := fun p => by
    rw [outcomeSkeleton_mult, outcomeMult_eq_optSingle, prod_optSingle_add]
  by_cases h : 0 < 𝔠.outcomeProb R
  · have hS := ((measurable_subtree false) hE₁).inter ((measurable_subtree true) hE₂)
    rw [pairVertexTreeLaw_of_pos ⟨R, h⟩, Measure.map_apply (measurable_vertexTreeOf _) hS]
    have hset : (fun ω => 𝔠.vertexTreeOf ω ⟨R, h⟩) ⁻¹' (subtree false ⁻¹' E₁ ∩
        subtree true ⁻¹' E₂) = {ω | 𝔠.childTree ω ⟨R, h⟩ false ∈ E₁ ∧
          𝔠.childTree ω ⟨R, h⟩ true ∈ E₂} := by
      ext ω
      simp [subtree_vertexTreeOf]
    rw [hset, productionArrayLaw_childTree _ hE₁ hE₂, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [outcomeLaw_rows, fixedPointDualRows_apply]
    change 𝔠.outcomeProb R * (𝔠.outcomeTable R p *
      ((𝔠.outcomeSkeleton.mult R p).prod fun S k => 𝔠.outcomeProb S ^ k) / 𝔠.outcomeProb R *
        refLaw (refOf (𝔠.inletPair R p.1) 0) E₁ *
        refLaw (refOf (𝔠.returnPair R p.1) (secondIndex (𝔠.inletPair R p.1)
          (𝔠.returnPair R p.1))) E₂) = _
    rw [mul_assoc, mul_assoc, ← mul_assoc (𝔠.outcomeProb R), ENNReal.mul_div_cancel h.ne'
      (outcomeProb_ne_top R), hb, ← optFactor_mul_refLaw (𝔠.inletPair R p.1) 0,
      ← optFactor_mul_refLaw (𝔠.returnPair R p.1)
        (secondIndex (𝔠.inletPair R p.1) (𝔠.returnPair R p.1))]
    ring
  · have h0 : 𝔠.outcomeProb R = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
    rw [h0, zero_mul, eq_comm]
    have hfix := congrFun (generatingMap_outcomeProb (𝔠 := 𝔠)) R
    rw [generatingMap_apply, h0] at hfix
    refine ENNReal.tsum_eq_zero.2 fun p => le_antisymm ?_ (by simp)
    calc 𝔠.outcomeTable R p * 𝔠.childWeight (𝔠.inletPair R p.1) E₁ *
          𝔠.childWeight (𝔠.returnPair R p.1) E₂ ≤
        𝔠.outcomeTable R p * optFactor 𝔠.outcomeProb (𝔠.inletPair R p.1) *
          optFactor 𝔠.outcomeProb (𝔠.returnPair R p.1) := by
          gcongr
          · exact childWeight_le_optFactor _ _
          · exact childWeight_le_optFactor _ _
      _ = 0 := by rw [mul_assoc, ← hb]; exact ENNReal.tsum_eq_zero.1 hfix p

/-- The weighted first step at a pair of an ordinary vertex. -/
theorem tsum_childWeight_ordinary {R : 𝔠.OutcomePair} (hk : 𝔠.kind R.1.1 = .ordinary)
    (E₁ E₂ : Set (VertexTree V)) :
    ∑' p : 𝔠.outcomeSkeleton.Production R, 𝔠.outcomeTable R p *
        𝔠.childWeight (𝔠.inletPair R p.1) E₁ * 𝔠.childWeight (𝔠.returnPair R p.1) E₂ =
      ∑' w, 𝔠.transition R.1.1 w * 𝔠.childWeight (some (𝔠.pair w R.1.2)) E₁ *
        E₂.indicator 1 VertexTree.empty := by
  refine (tsum_outcomeProduction (R := R) (fun s => 𝔠.outcomeWeight R.1.1 R.1.2 s *
      𝔠.childWeight (𝔠.inletPair R s) E₁ * 𝔠.childWeight (𝔠.returnPair R s) E₂)
    fun s hs => by simp [outcomeWeight_eq_zero_of_not_isOutcomeStep hs]).trans ?_
  simp [outcomeWeight, inletPair, returnPair, hk, childWeight]

open scoped Classical in
/-- The weighted first step at a pair of an outlet. -/
theorem tsum_childWeight_outlet {R : 𝔠.OutcomePair} (hk : 𝔠.kind R.1.1 = .outlet)
    (E₁ E₂ : Set (VertexTree V)) :
    ∑' p : 𝔠.outcomeSkeleton.Production R, 𝔠.outcomeTable R p *
        𝔠.childWeight (𝔠.inletPair R p.1) E₁ * 𝔠.childWeight (𝔠.returnPair R p.1) E₂ =
      (if R.1.2 = some R.1.1 then 1 else 0) * E₁.indicator 1 VertexTree.empty *
        E₂.indicator 1 VertexTree.empty := by
  classical
  refine (tsum_outcomeProduction (R := R) (fun s => 𝔠.outcomeWeight R.1.1 R.1.2 s *
      𝔠.childWeight (𝔠.inletPair R s) E₁ * 𝔠.childWeight (𝔠.returnPair R s) E₂)
    fun s hs => by simp [outcomeWeight_eq_zero_of_not_isOutcomeStep hs]).trans ?_
  simp [outcomeWeight, inletPair, returnPair, hk, childWeight]

open scoped Classical in
/-- The weighted first step at a pair of a call vertex. -/
theorem tsum_childWeight_call {R : 𝔠.OutcomePair} (hk : 𝔠.kind R.1.1 = .call)
    (E₁ E₂ : Set (VertexTree V)) :
    ∑' p : 𝔠.outcomeSkeleton.Production R, 𝔠.outcomeTable R p *
        𝔠.childWeight (𝔠.inletPair R p.1) E₁ * 𝔠.childWeight (𝔠.returnPair R p.1) E₂ =
      (if R.1.2 = none then 𝔠.childWeight (some (𝔠.pair (𝔠.inlet R.1.1) none)) E₁ *
          E₂.indicator 1 VertexTree.empty else 0) +
        ∑' w, (𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1))).indicator (fun w =>
          𝔠.childWeight (some (𝔠.pair (𝔠.inlet R.1.1) (some w))) E₁ *
            𝔠.childWeight (some (𝔠.pair (𝔠.returnVertex R.1.1 w) R.1.2)) E₂) w := by
  classical
  refine (tsum_outcomeProduction (R := R) (fun s => 𝔠.outcomeWeight R.1.1 R.1.2 s *
      𝔠.childWeight (𝔠.inletPair R s) E₁ * 𝔠.childWeight (𝔠.returnPair R s) E₂)
    fun s hs => by simp [outcomeWeight_eq_zero_of_not_isOutcomeStep hs]).trans ?_
  congr 1
  · by_cases ho : R.1.2 = none
    · simp [outcomeWeight, inletPair, returnPair, hk, ho, childWeight]
    · simp [outcomeWeight, inletPair, returnPair, hk, ho]
  · refine tsum_congr fun w => ?_
    by_cases hw : w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1))
    · simp only [outcomeWeight, inletPair, returnPair, hk, if_pos hw,
        Set.indicator_of_mem hw, one_mul]
    · simp only [outcomeWeight, hk, if_neg hw, Set.indicator_of_notMem hw, zero_mul]

/-! ### Sums over the outcomes of a vertex -/

omit [Countable V] in
/-- A sum over the outcomes of `v` is the value at no return plus the sum over the outlets of the
routine of `v`. -/
theorem tsum_outcome (v : V) (f : Option V → ℝ≥0∞) :
    ∑' o : 𝔠.Outcome v, f o.1 = f none + ∑' x : 𝔠.outlets (𝔠.routine v), f (some x.1) := by
  classical
  have h₁ : ∑' o : 𝔠.Outcome v, f o.1 = ∑' t, {t | 𝔠.IsOutcome v t}.indicator f t :=
    tsum_subtype {t | 𝔠.IsOutcome v t} f
  rw [h₁, ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  · simp [Set.indicator, IsOutcome]
  · rw [tsum_subtype (𝔠.outlets (𝔠.routine v)) (fun x => f (some x))]
    have key := (Option.some_injective V).tsum_eq
      (f := fun t => if t = none then 0 else {t | 𝔠.IsOutcome v t}.indicator f t)
      (by
        intro t ht
        cases t with
        | none => simp at ht
        | some w => exact ⟨w, rfl⟩)
    convert key.symm using 1
    all_goals
      refine tsum_congr fun x => ?_
      simp [Set.indicator, IsOutcome]

omit [Countable V] in
/-- The sum of `g(w, ℴ)` over the outcomes `ℴ` of `v` equals that over the outcomes of `w`, when `v`
and `w` lie in one routine. -/
theorem tsum_outcome_pair {v w : V} (h : 𝔠.routine w = 𝔠.routine v) (g : 𝔠.OutcomePair → ℝ≥0∞) :
    ∑' o : 𝔠.Outcome v, g (𝔠.pair w o.1) = ∑' o : 𝔠.Outcome w, g (𝔠.pair w o.1) := by
  rw [tsum_outcome v (fun o => g (𝔠.pair w o)), tsum_outcome w (fun o => g (𝔠.pair w o)), h]

theorem outcomeVertexTreeLaw_apply (v : V) {E : Set (VertexTree V)} (hE : MeasurableSet E) :
    𝔠.outcomeVertexTreeLaw v E = ∑' o : 𝔠.Outcome v, 𝔠.childWeight (some (𝔠.pair v o.1)) E := by
  rw [outcomeVertexTreeLaw, Measure.sum_apply _ hE]
  refine tsum_congr fun o => ?_
  rw [Measure.smul_apply, smul_eq_mul, childWeight, pair_of_isOutcome o.2]

theorem outcomeVertexTreeLaw_apply_eq_add (v : V) {E : Set (VertexTree V)}
    (hE : MeasurableSet E) :
    𝔠.outcomeVertexTreeLaw v E = 𝔠.childWeight (some (𝔠.pair v none)) E +
      ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.childWeight (some (𝔠.pair v (some x.1))) E := by
  rw [outcomeVertexTreeLaw_apply v hE,
    tsum_outcome v (fun o => 𝔠.childWeight (some (𝔠.pair v o)) E)]

/-- The outcome law from `v` read on vertex labels on the event that the subtrees at the two
children of the root lie in `E₁` and `E₂`: the sum over the outcomes `ℴ` of `v` of the weighted
first step at `(v, ℴ)`. -/
theorem outcomeVertexTreeLaw_subtree (v : V) {E₁ E₂ : Set (VertexTree V)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeVertexTreeLaw v (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      ∑' o : 𝔠.Outcome v, ∑' p : 𝔠.outcomeSkeleton.Production ⟨(v, o.1), o.2⟩,
        𝔠.outcomeTable ⟨(v, o.1), o.2⟩ p * 𝔠.childWeight (𝔠.inletPair ⟨(v, o.1), o.2⟩ p.1) E₁ *
          𝔠.childWeight (𝔠.returnPair ⟨(v, o.1), o.2⟩ p.1) E₂ := by
  rw [outcomeVertexTreeLaw, Measure.sum_apply _
    (((measurable_subtree false) hE₁).inter ((measurable_subtree true) hE₂))]
  refine tsum_congr fun o => ?_
  rw [Measure.smul_apply, smul_eq_mul, outcomeProb_mul_pairVertexTreeLaw _ hE₁ hE₂]

/-! ### Finite and infinite trees -/

theorem childTree_of_eq_none
    {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production}
    {R : {R | 0 < 𝔠.outcomeProb R}} {b : Bool} (h : 𝔠.childRef R (ω [] R).1 b = none) :
    𝔠.childTree ω R b = VertexTree.empty := by
  unfold childTree
  rw [h]

theorem childTree_of_eq_some
    {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production}
    {R : {R | 0 < 𝔠.outcomeProb R}} {b : Bool} {s : {R | 0 < 𝔠.outcomeProb R} × ℕ}
    (h : 𝔠.childRef R (ω [] R).1 b = some s) :
    𝔠.childTree ω R b = 𝔠.vertexTreeOf (shift [s] ω) s.1 := by
  unfold childTree
  rw [h]

theorem refOf_some_of_pos {I : 𝔠.OutcomePair} (h : 0 < 𝔠.outcomeProb I) (k : ℕ) :
    refOf (A := {R | 0 < 𝔠.outcomeProb R}) (some I) k = some (⟨I, h⟩, k) := by
  simp [refOf, h]

/-- **A finite tree read from a production array comes from a finished derivation**: when the
tree of vertices read from `R` is the tree of a finite tree, the tree of the outcome law from `R`
is finite. -/
theorem mem_extinct_of_vertexTreeOf_eq (σ : FiniteVertexTree V) :
    ∀ (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
      (R : {R | 0 < 𝔠.outcomeProb R}), 𝔠.vertexTreeOf ω R = σ.toVertexTree →
      ω ∈ Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R := by
  induction σ with
  | empty =>
    intro ω R h
    have := congrFun h []
    simp [VertexTree.empty] at this
  | node v l r ihl ihr =>
    intro ω R h
    rw [vertexTreeOf_eq_mk, FiniteVertexTree.toVertexTree_node, VertexTree.mk_inj] at h
    rw [MarkedGaltonWatson.mem_extinct_iff_slots]
    intro s hs
    rcases (mem_slots_iff_childRef R (ω [] R) s).1 hs with h₀ | h₁
    · exact ihl _ _ ((childTree_of_eq_some h₀).symm.trans h.2.1)
    · exact ihr _ _ ((childTree_of_eq_some h₁).symm.trans h.2.2)

theorem generation_shift_eq_empty
    {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production}
    {R : {R | 0 < 𝔠.outcomeProb R}} {N : ℕ}
    (hN : generation (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult
      (N + 1) R ω = ∅)
    {s : {R | 0 < 𝔠.outcomeProb R} × ℕ}
    (hs : s ∈ slots ((𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R
      (ω [] R))) :
    generation (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult N s.1
      (shift [s] ω) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨hl, hn⟩ := MarkedGaltonWatson.mem_generation.1 hu
  have : s :: u ∈ generation (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult
      (N + 1) R ω := by
    obtain ⟨S, i⟩ := s
    rw [MarkedGaltonWatson.mem_generation, List.length_cons, hl, MarkedGaltonWatson.isNode_cons]
    exact ⟨rfl, MarkedGaltonWatson.mem_slots.1 hs, hn⟩
  rw [hN] at this
  simp at this

/-- **From an outlet pair a finite tree ends at its outlet**: when every production in the array
has positive probability and the tree of the outcome law from `R = (v, x)` dies out by generation
`N`, the tree of vertices read from `R` is finite and its last vertex read depth first is `x`. -/
theorem vertexTreeOf_mem_endsAt_of_generation (N : ℕ) :
    ∀ (ω : Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
      (R : {R | 0 < 𝔠.outcomeProb R}) (x : V), (∀ u R', 𝔠.outcomeLaw.rows R' (ω u R') ≠ 0) →
      generation (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult N R ω =
        ∅ →
      R.1.1.2 = some x → 𝔠.vertexTreeOf ω R ∈ EndsAt x := by
  induction N with
  | zero =>
    intro ω R x _ h0 _
    have : ([] : MarkedGaltonWatson.Address _) ∈ generation
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult 0 R ω := by
      simp
    rw [h0] at this
    simp at this
  | succ N ih =>
    intro ω R x hpos hN hx
    have hp := hpos [] R
    have hchild : ∀ {b : Bool} {s : {R | 0 < 𝔠.outcomeProb R} × ℕ} {y : V},
        𝔠.childRef R (ω [] R).1 b = some s → s.1.1.1.2 = some y →
        𝔠.vertexTreeOf (shift [s] ω) s.1 ∈ EndsAt y := by
      intro b s y hs hy
      refine ih _ _ y (fun u R' => hpos _ R') (generation_shift_eq_empty hN ?_) hy
      exact (mem_slots_iff_childRef R (ω [] R) s).2 (by cases b <;> simp [hs])
    have htab := outcomeTable_ne_zero_of_outcomeLaw_rows_ne_zero hp
    have hRx : x ∈ 𝔠.outlets (𝔠.routine R.1.1.1) := by
      have := R.1.2
      rw [hx] at this
      exact this
    rcases hk : 𝔠.kind R.1.1.1
    · -- an outlet
      obtain ⟨hp1, -, ht⟩ := outcomeTable_outlet hk (ω [] R)
      have hxv : R.1.1.2 = some R.1.1.1 := by
        by_contra hne
        rw [ht, if_neg hne] at htab
        exact htab rfl
      rw [hx, Option.some.injEq] at hxv
      have hI : 𝔠.childRef R (ω [] R).1 false = none := by
        simp [childRef, inletPair, hp1, hk, refOf]
      have hJ : 𝔠.childRef R (ω [] R).1 true = none := by
        simp [childRef, returnPair, hp1, hk, refOf]
      refine ⟨.node R.1.1.1 .empty .empty, by simp [FiniteVertexTree.last, hxv], ?_⟩
      rw [vertexTreeOf_eq_mk, childTree_of_eq_none hI, childTree_of_eq_none hJ]
      rfl
    · -- an ordinary vertex
      obtain ⟨w, hpw, hw, -, hb⟩ := outcomeTable_ordinary hk (ω [] R)
      have hpos' : 0 < 𝔠.outcomeProb (𝔠.pair w R.1.1.2) :=
        outcomeProb_pos_of_outcomeLaw_rows_ne_zero hp (by rw [hb]; simp)
      have hI : 𝔠.childRef R (ω [] R).1 false = some (⟨𝔠.pair w R.1.1.2, hpos'⟩, 0) := by
        simp only [childRef, inletPair, hpw, hk]
        exact refOf_some_of_pos hpos' 0
      have hJ : 𝔠.childRef R (ω [] R).1 true = none := by
        simp [childRef, returnPair, hpw, hk, refOf]
      have hwx : x ∈ 𝔠.outlets (𝔠.routine w) := by
        rw [𝔠.transition_routine _ hk w hw]
        exact hRx
      obtain ⟨σ, hσ, he⟩ := hchild (y := x) hI (by
        change (𝔠.pair w R.1.1.2).1.2 = some x
        rw [hx]
        exact pair_snd_some hwx)
      have hσ' : σ.last = some x := hσ
      refine ⟨.node R.1.1.1 σ .empty, by simp [FiniteVertexTree.last, hσ'], ?_⟩
      rw [vertexTreeOf_eq_mk, childTree_of_eq_some hI, childTree_of_eq_none hJ, ← he]
      rfl
    · -- a call vertex
      cases hpc : (ω [] R).1 with
      | none =>
        rcases outcomeTable_call_none hk (ω [] R) hpc with h | h
        · rw [hx] at h
          exact absurd h.1 (by simp)
        · exact absurd h.2.2.1 htab
      | some x' =>
        obtain ⟨hx', -, hb⟩ := outcomeTable_call_some hk (ω [] R) hpc
        have hI0 : 0 < 𝔠.outcomeProb (𝔠.pair (𝔠.inlet R.1.1.1) (some x')) :=
          outcomeProb_pos_of_outcomeLaw_rows_ne_zero hp (by rw [hb]; simp)
        have hJ0 : 0 < 𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex R.1.1.1 x') R.1.1.2) :=
          outcomeProb_pos_of_outcomeLaw_rows_ne_zero hp (by rw [hb]; simp)
        have hI : 𝔠.childRef R (ω [] R).1 false =
            some (⟨𝔠.pair (𝔠.inlet R.1.1.1) (some x'), hI0⟩, 0) := by
          simp only [childRef, inletPair, hpc, hk]
          exact refOf_some_of_pos hI0 0
        have hJ : 𝔠.childRef R (ω [] R).1 true =
            some (⟨𝔠.pair (𝔠.returnVertex R.1.1.1 x') R.1.1.2, hJ0⟩,
              secondIndex (𝔠.inletPair R.1 (some x')) (𝔠.returnPair R.1 (some x'))) := by
          simp only [childRef, hpc]
          simp only [returnPair, hk]
          exact refOf_some_of_pos hJ0 _
        have hrx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.returnVertex R.1.1.1 x')) := by
          rw [routine_returnVertex hk hx']
          exact hRx
        obtain ⟨σ₁, -, he₁⟩ := hchild (y := x') hI (pair_snd_some hx')
        obtain ⟨σ₂, hσ₂, he₂⟩ := hchild (y := x) hJ (by
          change (𝔠.pair (𝔠.returnVertex R.1.1.1 x') R.1.1.2).1.2 = some x
          rw [hx]
          exact pair_snd_some hrx)
        have hσ₂' : σ₂.last = some x := hσ₂
        refine ⟨.node R.1.1.1 σ₁ σ₂, by simp [FiniteVertexTree.last, hσ₂'], ?_⟩
        rw [vertexTreeOf_eq_mk, childTree_of_eq_some hI, childTree_of_eq_some hJ, ← he₁, ← he₂]
        rfl

/-- **From an outlet pair the tree is finite and ends at the outlet, almost surely**: under the
outcome law, the tree of vertices read from a pair `(v, x)` with `ot(v, x) > 0` is almost surely
the tree of a finite tree whose last vertex read depth first is `x`. -/
theorem ae_vertexTreeOf_mem_endsAt (R : {R | 0 < 𝔠.outcomeProb R}) {x : V}
    (hx : R.1.1.2 = some x) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, 𝔠.vertexTreeOf ω R ∈ EndsAt x := by
  have hext : ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw,
      ω ∈ Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R := by
    refine (ae_iff_measure_eq (MarkedGaltonWatson.measurableSet_extinct measurableChildren_mult
      R).nullMeasurableSet).2 ?_
    change 𝔠.outcomeLaw.productionArrayLaw
      (Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R) = _
    rw [productionArrayLaw_extinct,
      extinctionVector_outcomeLaw_of_ne_none R (by rw [hx]; simp), measure_univ]
  filter_upwards [hext, ProperLaw.ae_rows_ne_zero 𝔠.outcomeLaw] with ω hω hpos
  obtain ⟨N, hN⟩ := hω
  exact vertexTreeOf_mem_endsAt_of_generation N ω R x hpos hN hx

/-- **From a no-return pair the tree is infinite, almost surely**: under the outcome law, the tree
of vertices read from a pair `(v, nr)` with `ot(v, nr) > 0` is almost surely the tree of no finite
tree. -/
theorem ae_vertexTreeOf_notMem_range (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw,
      𝔠.vertexTreeOf ω R ∉ Set.range FiniteVertexTree.toVertexTree := by
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (productionArrayLaw_extinct_noReturn R hR)
  simp only [not_not, Set.mem_ofPred_eq] at hω
  obtain ⟨σ, hσ⟩ := hω
  exact mem_extinct_of_vertexTreeOf_eq σ ω R hσ.symm

theorem pairVertexTreeLaw_compl_endsAt {S : 𝔠.OutcomePair} {x : V} (hx : S.1.2 = some x) :
    𝔠.pairVertexTreeLaw S (EndsAt x)ᶜ = 0 := by
  by_cases h : 0 < 𝔠.outcomeProb S
  · rw [pairVertexTreeLaw_of_pos ⟨S, h⟩, Measure.map_apply (measurable_vertexTreeOf _)
      (measurableSet_endsAt x).compl]
    exact ae_iff.1 (ae_vertexTreeOf_mem_endsAt ⟨S, h⟩ hx)
  · rw [pairVertexTreeLaw_of_not_pos h]
    rfl

theorem pairVertexTreeLaw_range_noReturn {S : 𝔠.OutcomePair} (hS : S.1.2 = none) :
    𝔠.pairVertexTreeLaw S (Set.range FiniteVertexTree.toVertexTree) = 0 := by
  by_cases h : 0 < 𝔠.outcomeProb S
  · rw [pairVertexTreeLaw_of_pos ⟨S, h⟩, Measure.map_apply (measurable_vertexTreeOf _)
      (Set.countable_range _).measurableSet]
    have := ae_iff.1 (ae_vertexTreeOf_notMem_range ⟨S, h⟩ hS)
    simp only [not_not] at this
    exact this
  · rw [pairVertexTreeLaw_of_not_pos h]
    rfl

theorem childWeight_eq_zero_of_subset {S : 𝔠.OutcomePair} {x : V} (hx : S.1.2 = some x)
    {E : Set (VertexTree V)} (hE : E ⊆ (EndsAt x)ᶜ) : 𝔠.childWeight (some S) E = 0 := by
  simp [childWeight, measure_mono_null hE (pairVertexTreeLaw_compl_endsAt hx)]

theorem childWeight_eq_zero_of_subset_range {S : 𝔠.OutcomePair} (hS : S.1.2 = none)
    {E : Set (VertexTree V)} (hE : E ⊆ Set.range FiniteVertexTree.toVertexTree) :
    𝔠.childWeight (some S) E = 0 := by
  simp [childWeight, measure_mono_null hE (pairVertexTreeLaw_range_noReturn hS)]

theorem childWeight_univ (S : 𝔠.OutcomePair) :
    𝔠.childWeight (some S) Set.univ = 𝔠.outcomeProb S := by
  by_cases h : 0 < 𝔠.outcomeProb S
  · rw [childWeight, pairVertexTreeLaw_univ h, mul_one]
  · rw [childWeight, nonpos_iff_eq_zero.1 (not_lt.1 h), zero_mul]

/-! ### The one-step rule of the outcome law read on vertex labels -/

/-- **The outcome law read on vertex labels is a probability law** at every vertex: the outcome
probabilities of a vertex sum to one. -/
theorem isProbabilityMeasure_outcomeVertexTreeLaw (v : V) :
    IsProbabilityMeasure (𝔠.outcomeVertexTreeLaw v) := by
  refine ⟨?_⟩
  rw [outcomeVertexTreeLaw_apply_eq_add v MeasurableSet.univ, childWeight_univ]
  simp_rw [childWeight_univ]
  rw [← outcomeProb_pair_none_add_tsum_eq_one v]
  congr 1
  exact tsum_congr fun x => outcomeProb_pair_some x.2

theorem outcomeVertexTreeLaw_univ (v : V) : 𝔠.outcomeVertexTreeLaw v Set.univ = 1 := by
  have := isProbabilityMeasure_outcomeVertexTreeLaw (𝔠 := 𝔠) v
  exact measure_univ

/-- The joint law, under the outcome law read on vertex labels, of the two subtrees of the root at
an outlet: both empty. -/
theorem outcomeVertexTreeLaw_subtree_outlet {x : V} (hk : 𝔠.kind x = .outlet)
    {E₁ E₂ : Set (VertexTree V)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeVertexTreeLaw x (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      E₁.indicator 1 VertexTree.empty * E₂.indicator 1 VertexTree.empty := by
  classical
  rw [outcomeVertexTreeLaw_subtree x hE₁ hE₂]
  refine (tsum_congr fun (o : 𝔠.Outcome x) =>
    tsum_childWeight_outlet (R := ⟨(x, o.1), o.2⟩) hk E₁ E₂).trans ?_
  have hx : x ∈ 𝔠.outlets (𝔠.routine x) := ⟨hk, rfl⟩
  rw [tsum_outcome x (fun o => (if o = some x then 1 else 0) * E₁.indicator 1 VertexTree.empty *
    E₂.indicator 1 VertexTree.empty), tsum_eq_single (⟨x, hx⟩ : 𝔠.outlets (𝔠.routine x))]
  · simp
  · intro y hy
    rw [if_neg (fun h => hy (Subtype.ext (Option.some.inj h))), zero_mul, zero_mul]

/-- The joint law, under the outcome law read on vertex labels, of the two subtrees of the root at
an ordinary vertex `v`: no return child, and the child's subtree of the law
`Σ_{v′} tr(v, v′)·μ(v′)`, where `μ(v′)` is that law from `v′`. -/
theorem outcomeVertexTreeLaw_subtree_ordinary {v : V} (hk : 𝔠.kind v = .ordinary)
    {E₁ E₂ : Set (VertexTree V)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeVertexTreeLaw v (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      E₂.indicator 1 VertexTree.empty *
        ∑' w, 𝔠.transition v w * 𝔠.outcomeVertexTreeLaw w E₁ := by
  rw [outcomeVertexTreeLaw_subtree v hE₁ hE₂]
  refine (tsum_congr fun (o : 𝔠.Outcome v) =>
    tsum_childWeight_ordinary (R := ⟨(v, o.1), o.2⟩) hk E₁ E₂).trans ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  by_cases hw : 𝔠.transition v w = 0
  · simp [hw]
  · rw [outcomeVertexTreeLaw_apply w hE₁, ← tsum_outcome_pair (𝔠.transition_routine v hk w hw)
      (fun S => 𝔠.childWeight (some S) E₁), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun o => ?_
    ring

/-- The joint law, under the outcome law read on vertex labels, of the two subtrees of the root at a
call vertex `c`: the inlet's subtree at no return with no return child, plus, for every outlet `x′`
of the called routine, the inlet's subtree ending at `x′` and the return child's subtree of the law
from `rv(c, x′)`. -/
theorem outcomeVertexTreeLaw_subtree_call {c : V} (hk : 𝔠.kind c = .call)
    {E₁ E₂ : Set (VertexTree V)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    𝔠.outcomeVertexTreeLaw c (subtree false ⁻¹' E₁ ∩ subtree true ⁻¹' E₂) =
      𝔠.childWeight (some (𝔠.pair (𝔠.inlet c) none)) E₁ * E₂.indicator 1 VertexTree.empty +
        ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
          𝔠.childWeight (some (𝔠.pair (𝔠.inlet c) (some x.1))) E₁ *
            𝔠.outcomeVertexTreeLaw (𝔠.returnVertex c x.1) E₂ := by
  classical
  rw [outcomeVertexTreeLaw_subtree c hE₁ hE₂]
  refine (tsum_congr fun (o : 𝔠.Outcome c) =>
    tsum_childWeight_call (R := ⟨(c, o.1), o.2⟩) hk E₁ E₂).trans ?_
  rw [ENNReal.tsum_add]
  congr 1
  · rw [tsum_outcome c (fun o => if o = none then 𝔠.childWeight (some (𝔠.pair (𝔠.inlet c) none))
      E₁ * E₂.indicator 1 VertexTree.empty else 0)]
    simp
  · rw [ENNReal.tsum_comm, tsum_subtype (𝔠.outlets (𝔠.routine (𝔠.inlet c))) (fun w =>
      𝔠.childWeight (some (𝔠.pair (𝔠.inlet c) (some w))) E₁ *
        𝔠.outcomeVertexTreeLaw (𝔠.returnVertex c w) E₂)]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))
    · simp only [Set.indicator_of_mem hw]
      rw [outcomeVertexTreeLaw_apply _ hE₂, ← tsum_outcome_pair (routine_returnVertex hk hw)
        (fun S => 𝔠.childWeight (some S) E₂), ← ENNReal.tsum_mul_left]
    · simp only [Set.indicator_of_notMem hw, tsum_zero]

/-- **The outcome law read on vertex labels obeys the run's one-step rule.** -/
theorem isRunFamily_outcomeVertexTreeLaw : 𝔠.IsRunFamily 𝔠.outcomeVertexTreeLaw where
  isProbabilityMeasure := isProbabilityMeasure_outcomeVertexTreeLaw
  root v := by
    rw [outcomeVertexTreeLaw, Measure.ae_sum_iff]
    intro o
    refine Measure.ae_smul_measure ?_ _
    by_cases h : 0 < 𝔠.outcomeProb ⟨(v, o.1), o.2⟩
    · rw [pairVertexTreeLaw_of_pos ⟨_, h⟩]
      refine (ae_map_iff (measurable_vertexTreeOf _).aemeasurable
        (p := fun t : VertexTree V => t [] = some v) (measurableSet_apply_mem [] {some v})).2 ?_
      exact Filter.Eventually.of_forall fun ω => rfl
    · rw [pairVertexTreeLaw_of_not_pos h]
      simp
  outlet x hk := by
    have := isProbabilityMeasure_outcomeVertexTreeLaw (𝔠 := 𝔠) x
    have hm :=
      ((measurable_subtree (V := V) false) (measurableSet_singleton VertexTree.empty)).inter
      ((measurable_subtree (V := V) true) (measurableSet_singleton VertexTree.empty))
    have h : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw x, t ∈ subtree false ⁻¹' {VertexTree.empty} ∩
        subtree true ⁻¹' {VertexTree.empty} := (ae_iff_measure_eq hm.nullMeasurableSet).2 (by
      change 𝔠.outcomeVertexTreeLaw x (subtree false ⁻¹' {VertexTree.empty} ∩
        subtree true ⁻¹' {VertexTree.empty}) = _
      rw [outcomeVertexTreeLaw_subtree_outlet hk (measurableSet_singleton _)
        (measurableSet_singleton _), measure_univ]
      simp)
    filter_upwards [h] with t ht
    exact ht
  ordinary_noReturn v hk := by
    have := isProbabilityMeasure_outcomeVertexTreeLaw (𝔠 := 𝔠) v
    have hm := (measurable_subtree (V := V) true) (measurableSet_singleton VertexTree.empty)
    have h : ∀ᵐ t ∂𝔠.outcomeVertexTreeLaw v, t ∈ subtree true ⁻¹' {VertexTree.empty} :=
        (ae_iff_measure_eq hm.nullMeasurableSet).2 (by
      have e := outcomeVertexTreeLaw_subtree_ordinary (𝔠 := 𝔠) hk MeasurableSet.univ
        (measurableSet_singleton VertexTree.empty)
      rw [Set.preimage_univ, Set.univ_inter] at e
      change 𝔠.outcomeVertexTreeLaw v (subtree true ⁻¹' {VertexTree.empty}) = _
      rw [e, measure_univ]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul]
      simp_rw [outcomeVertexTreeLaw_univ, mul_one]
      exact (𝔠.transition v).tsum_coe)
    filter_upwards [h] with t ht
    exact ht
  ordinary_child v hk := by
    ext E hE
    rw [Measure.map_apply (measurable_subtree false) hE, Measure.sum_apply _ hE]
    have e := outcomeVertexTreeLaw_subtree_ordinary (𝔠 := 𝔠) hk hE MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ] at e
    rw [e]
    simp
  call_inlet c hk := by
    ext E hE
    rw [Measure.map_apply (measurable_subtree false) hE]
    have e := outcomeVertexTreeLaw_subtree_call (𝔠 := 𝔠) hk hE MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ] at e
    rw [e, outcomeVertexTreeLaw_apply_eq_add _ hE]
    simp [outcomeVertexTreeLaw_univ]
  call_return c hk x' hx' A B hA hB := by
    have hAE := hA.inter (measurableSet_endsAt x')
    rw [outcomeVertexTreeLaw_subtree_call hk hAE hB, outcomeVertexTreeLaw_apply_eq_add _ hAE,
      childWeight_eq_zero_of_subset_range (by simp) (Set.inter_subset_right.trans
        (endsAt_subset_range x')), zero_mul, zero_add, zero_add,
      tsum_eq_single (⟨x', hx'⟩ : 𝔠.outlets (𝔠.routine (𝔠.inlet c))),
      tsum_eq_single (⟨x', hx'⟩ : 𝔠.outlets (𝔠.routine (𝔠.inlet c)))]
    · intro y hy
      rw [childWeight_eq_zero_of_subset (pair_snd_some y.2) (Set.inter_subset_right.trans
        (Set.disjoint_left.1 (disjoint_endsAt fun h => hy (Subtype.ext h.symm))))]
    · intro y hy
      rw [childWeight_eq_zero_of_subset (pair_snd_some y.2) (Set.inter_subset_right.trans
        (Set.disjoint_left.1 (disjoint_endsAt fun h => hy (Subtype.ext h.symm)))),
        zero_mul]
  call_noReturn c hk := by
    rw [ae_iff]
    have hU := measurableSet_endsAtOutlet (𝔠 := 𝔠) (𝔠.routine (𝔠.inlet c))
    refine measure_mono_null (t := subtree false ⁻¹' (𝔠.endsAtOutlet (𝔠.routine (𝔠.inlet c)))ᶜ ∩
      subtree true ⁻¹' ({VertexTree.empty}ᶜ : Set (VertexTree V))) ?_ ?_
    · intro t ht
      simp only [Classical.not_imp, Set.mem_ofPred_eq] at ht
      refine ⟨fun hU' => ?_, ht.2⟩
      obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hU'
      exact ht.1 y.1 y.2 hy
    · rw [outcomeVertexTreeLaw_subtree_call hk hU.compl (measurableSet_singleton _).compl]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
        not_false_eq_true, Set.indicator_of_notMem, mul_zero, zero_add]
      refine ENNReal.tsum_eq_zero.2 fun y => ?_
      rw [childWeight_eq_zero_of_subset (E := (𝔠.endsAtOutlet (𝔠.routine (𝔠.inlet c)))ᶜ)
        (pair_snd_some y.2) (Set.compl_subset_compl.2
        (Set.subset_iUnion (fun x' : 𝔠.outlets (𝔠.routine (𝔠.inlet c)) => EndsAt x'.1) y)),
        zero_mul]

/-- **Existence and uniqueness of the run**: a family of laws on trees of vertices, one from each
vertex, obeys the run's one-step rule exactly when it is the outcome law read on vertex labels. -/
theorem isRunFamily_iff {μ : V → Measure (VertexTree V)} :
    𝔠.IsRunFamily μ ↔ μ = 𝔠.outcomeVertexTreeLaw :=
  ⟨fun h => h.unique isRunFamily_outcomeVertexTreeLaw,
    fun h => h ▸ isRunFamily_outcomeVertexTreeLaw⟩

/-! ### The outcome of a node is read from its subtree -/

open scoped Classical in
/-- **The end of a tree of vertices**: the last vertex read depth first of a finite tree, `none`
for a tree that is the tree of no finite tree. -/
def VertexTree.endOf (t : VertexTree V) : Option V :=
  if h : t ∈ Set.range FiniteVertexTree.toVertexTree then h.choose.last else none

omit [Countable V] in
theorem VertexTree.endOf_of_mem_endsAt {t : VertexTree V} {x : V} (h : t ∈ EndsAt x) :
    t.endOf = some x := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have hr : σ.toVertexTree ∈ Set.range FiniteVertexTree.toVertexTree := ⟨σ, rfl⟩
  rw [VertexTree.endOf, dif_pos hr, FiniteVertexTree.toVertexTree_injective hr.choose_spec]
  exact hσ

omit [Countable V] in
theorem VertexTree.endOf_of_notMem_range {t : VertexTree V}
    (h : t ∉ Set.range FiniteVertexTree.toVertexTree) : t.endOf = none := by
  rw [VertexTree.endOf, dif_neg h]

/-- **The subtree at every node, almost surely**: under the outcome law from a pair `R` with
`ot(R) > 0`, almost surely at every node `u` of the tree, of pair `S`, the tree of vertices read
at `u` is finite and ends at `x` when `S` has the outcome `x`, and is infinite when `S` has the
outcome `nr`. -/
theorem ae_forall_isNode_subtree (R : {R | 0 < 𝔠.outcomeProb R}) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (∀ x, (typeAt R u).1.1.2 = some x →
        𝔠.vertexTreeOf (shift u ω) (typeAt R u) ∈ EndsAt x) ∧
      ((typeAt R u).1.1.2 = none →
        𝔠.vertexTreeOf (shift u ω) (typeAt R u) ∉ Set.range FiniteVertexTree.toVertexTree) := by
  rw [ae_all_iff]
  intro u
  set S := typeAt R u
  let N : Set (Sample (𝔠.outcomeSkeleton.componentSkeleton
      {R | 0 < 𝔠.outcomeProb R}).Production) :=
    match S.1.1.2 with
    | some x => (fun ω => 𝔠.vertexTreeOf ω S) ⁻¹' (EndsAt x)ᶜ
    | none => (fun ω => 𝔠.vertexTreeOf ω S) ⁻¹' Set.range FiniteVertexTree.toVertexTree
  have hN : MeasurableSet N ∧ 𝔠.outcomeLaw.productionArrayLaw N = 0 := by
    simp only [N]
    split
    · rename_i x hx
      exact ⟨measurable_vertexTreeOf S (measurableSet_endsAt x).compl,
        ae_iff.1 (ae_vertexTreeOf_mem_endsAt S hx)⟩
    · rename_i hx
      refine ⟨measurable_vertexTreeOf S (Set.countable_range _).measurableSet, ?_⟩
      have := ae_iff.1 (ae_vertexTreeOf_notMem_range S hx)
      simp only [not_not] at this
      exact this
  rw [ae_iff]
  refine measure_mono_null (t := {ω | IsNode (𝔠.outcomeSkeleton.componentSkeleton
    {R | 0 < 𝔠.outcomeProb R}).mult R ω u ∧ shift u ω ∈ N}) ?_ ?_
  · intro ω hω
    simp only [Classical.not_imp, Set.mem_ofPred_eq] at hω
    refine ⟨hω.1, ?_⟩
    simp only [N]
    split
    · rename_i x hx
      intro hmem
      apply hω.2
      exact ⟨fun y hy => by rw [hx] at hy; cases hy; exact hmem, fun h => by simp [hx] at h⟩
    · rename_i hx
      by_contra hmem
      apply hω.2
      exact ⟨fun y hy => by simp [hx] at hy, fun _ => hmem⟩
  · rw [MarkedGaltonWatson.markArrayLaw_isNode_shift_mem _ _ measurableChildren_mult R u hN.1,
      hN.2, mul_zero]

/-- **The outcome of a node is a function of its subtree's vertex labels**, almost surely: under
the outcome law from `R`, almost surely at every node the outcome of its pair is the end of the
tree of vertices read at it. -/
theorem ae_forall_isNode_endOf (R : {R | 0 < 𝔠.outcomeProb R}) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (𝔠.vertexTreeOf (shift u ω) (typeAt R u)).endOf = (typeAt R u).1.1.2 := by
  filter_upwards [ae_forall_isNode_subtree R] with ω h u hu
  cases hx : (typeAt R u).1.1.2 with
  | none => exact VertexTree.endOf_of_notMem_range ((h u hu).2 hx)
  | some x => exact VertexTree.endOf_of_mem_endsAt ((h u hu).1 x hx)

/-- The outcome probabilities of a vertex sum to one. -/
theorem tsum_outcomeProb_outcome (v : V) :
    ∑' o : 𝔠.Outcome v, 𝔠.outcomeProb ⟨(v, o.1), o.2⟩ = 1 := by
  have := isProbabilityMeasure_outcomeVertexTreeLaw (𝔠 := 𝔠) v
  rw [← outcomeVertexTreeLaw_univ (𝔠 := 𝔠) v, outcomeVertexTreeLaw_apply v MeasurableSet.univ]
  refine tsum_congr fun o => ?_
  rw [childWeight_univ, pair_of_isOutcome o.2]

/-- **The outcome is the subtree's; the run's one-step rule.** Under the outcome law, almost surely
at every node the tree of vertices read there is finite and ends at `x` when the node's outcome is
the outlet `x`, and is infinite when it is `nr`, so the outcome is the end of the subtree's vertex
labels; the outcome probabilities of every vertex sum to one; and the outcome law read on vertex
labels obeys the run's one-step rule and is the only family of laws on trees of vertices that
does. -/
theorem outcomeRun :
    (∀ R : {R | 0 < 𝔠.outcomeProb R}, ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (∀ x, (typeAt R u).1.1.2 = some x →
        𝔠.vertexTreeOf (shift u ω) (typeAt R u) ∈ EndsAt x) ∧
      ((typeAt R u).1.1.2 = none →
        𝔠.vertexTreeOf (shift u ω) (typeAt R u) ∉ Set.range FiniteVertexTree.toVertexTree)) ∧
    (∀ R : {R | 0 < 𝔠.outcomeProb R}, ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (𝔠.vertexTreeOf (shift u ω) (typeAt R u)).endOf = (typeAt R u).1.1.2) ∧
    (∀ v, ∑' o : 𝔠.Outcome v, 𝔠.outcomeProb ⟨(v, o.1), o.2⟩ = 1) ∧
    𝔠.IsRunFamily 𝔠.outcomeVertexTreeLaw ∧
    (∀ μ : V → Measure (VertexTree V), 𝔠.IsRunFamily μ → μ = 𝔠.outcomeVertexTreeLaw) :=
  ⟨ae_forall_isNode_subtree, ae_forall_isNode_endOf, tsum_outcomeProb_outcome,
    isRunFamily_outcomeVertexTreeLaw, fun _ h => h.unique isRunFamily_outcomeVertexTreeLaw⟩

end RecursiveMarkovChain

end PricedGrammars
