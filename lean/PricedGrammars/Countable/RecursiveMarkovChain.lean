/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TreeSystem

/-!
# Recursive Markov chains read as laws on countable skeletons

A *recursive Markov chain* has countably many vertices, each in one *routine*, and each of one of
three kinds: an *outlet* of its routine; an *ordinary vertex*, with a probability row over the
vertices of its own routine; a *call vertex*, which names an *inlet* (a vertex of some routine)
and, for every outlet `x` of that routine, a *return vertex* of its own routine. A run moves along
the row at an ordinary vertex; at a call vertex it runs from the inlet and, when that run reaches
an outlet `x` of its routine, continues from the return vertex of `x`.

This module expresses such a chain by two countable skeletons. When every routine has at most one
outlet, the *vertex skeleton* has the vertices as rules: an ordinary vertex has one production
`⟨v′⟩` for every `v′` its row reaches, an outlet one production with no references, a call vertex
one production with references `⟨inlet⟩⟨return vertex⟩` (`⟨inlet⟩` when the called routine has no
outlet); the *vertex law* gives `⟨v′⟩` the row's probability and every other production
probability one. For any chain the *outcome skeleton* has as rules the pairs `(v, ℴ)` of a vertex
and an *outcome* of it, an outlet of its routine or *no return*; the *outcome table* weights its
productions, its tree total is the probability of returning by each outlet (the *outcome
probabilities*), and the probability of no return is one minus their sum.

## Main definitions

* `RecursiveMarkovChain` — the chain: routines, kinds, rows, inlets, return vertices.
* `RecursiveMarkovChain.outlets`, `RecursiveMarkovChain.AtMostOneOutlet` — the outlets of a
  routine; at most one outlet per routine.
* `RecursiveMarkovChain.vertexSkeleton`, `RecursiveMarkovChain.vertexLaw` — the vertex skeleton
  and the vertex law.
* `RecursiveMarkovChain.IsOutcome`, `RecursiveMarkovChain.Outcome`,
  `RecursiveMarkovChain.OutcomePair` — the outcomes of a vertex and the pairs of a vertex and an
  outcome.
* `RecursiveMarkovChain.outcomeSkeleton`, `RecursiveMarkovChain.outcomeTable` — the outcome
  skeleton and its weight table.
* `RecursiveMarkovChain.outcomeTotal`, `RecursiveMarkovChain.outcomeProb` — the tree total of
  the outcome table and the outcome probabilities.
* `RecursiveMarkovChain.noReturnKernel` — the kernel of the no-return line, a nonnegative kernel.

## Main results

* `RecursiveMarkovChain.vertexLaw_rows_ordinary`,
  `RecursiveMarkovChain.vertexLaw_rows_of_not_ordinary` — the rows of the vertex law;
  `RecursiveMarkovChain.isPositiveLaw_vertexLaw` — it is strictly positive.
* `RecursiveMarkovChain.vertexSkeleton_mult_ordinary`,
  `RecursiveMarkovChain.vertexSkeleton_mult_outlet`,
  `RecursiveMarkovChain.vertexSkeleton_mult_call` — the references of the productions of the vertex
  skeleton.
* `RecursiveMarkovChain.outcomeTable_ordinary`, `RecursiveMarkovChain.outcomeTable_outlet`,
  `RecursiveMarkovChain.outcomeTable_call_some`, `RecursiveMarkovChain.outcomeTable_call_none` —
  the rows of the outcome table.
* `RecursiveMarkovChain.outcomeTotal_outlet_of_ne`,
  `RecursiveMarkovChain.outcomeTotal_call_of_empty` — the dead pairs have tree total zero.

## Modeling decisions

* **Kinds and junk fields.** A vertex carries a kind; the row `transition v`, the inlet
  `inlet v` and the return vertices `returnVertex v x` are total fields read only at an ordinary
  vertex, at a call vertex, and at a call vertex and an outlet `x` of the called routine. The
  constraints that rows stay in their routine and return vertices lie in the caller's routine are
  fields.
* **Countably many vertices** is the instance `[Countable V]` on the skeletons; it gives every
  rule of both skeletons countably many productions. The routines are any type.
* **The vertex skeleton at several outlets.** The references of a call vertex's production name an
  outlet of the called routine by choice; it is the chain's encoding only under
  `RecursiveMarkovChain.AtMostOneOutlet`.
* **Productions as the targets they name.** A production of the vertex skeleton is the vertex it
  steps to (the vertex itself for the single production of an outlet or a call vertex); a
  production of the outcome skeleton is an `Option V`: the next vertex at an ordinary vertex, the
  outlet `x′` by which the called routine returns at a call vertex, and `none` for the single
  production of an outlet, the production `⟨(inlet, nr)⟩` at a no-return pair of a call vertex,
  and the dead production of a call whose called routine has no outlet.
* **Dead pairs.** A pair `(x, ℴ)` of an outlet `x` and an outcome `ℴ ≠ x`, and a pair of a call
  vertex and an outlet when the called routine has no outlet, keep one production with no
  references at weight zero (a countable skeleton has a production at every rule).
* **No return as the outcome `none`.** An outcome is an `Option V`: `some x` for an outlet `x` of
  the vertex's routine, `none` for no return. `RecursiveMarkovChain.pair` sends a pair that is not
  an outcome pair to the no-return pair of its vertex (a junk value never met in the references of a
  production).
* **Read, never installed.** The rows `transition` are read as an external law's; the vertex law
  and the outcome table are read from them, and nothing installs them.

## Scope

* A run is read as a derivation. The run as a chain on stack configurations is
  `PricedGrammars.RecursiveMarkovChain.stackRun`, in a module that imports this one.
* The outcome law (the outcome table conditioned at the outcome probabilities) and the theorems
  on the two skeletons are in the modules that import this one; here only the objects and their
  row facts.
* The vertex skeleton is the chain's encoding only with at most one outlet per routine; the vertex
  skeleton at every outlet is `PricedGrammars.RecursiveMarkovChain.everyOutletSkeleton`.

## References

* K. Etessami, M. Yannakakis, Recursive Markov chains, stochastic grammars, and monotone systems
  of nonlinear equations, J. ACM 56(1), 2009.
* K. Etessami, M. Yannakakis, Model checking of recursive probabilistic systems, ACM Trans.
  Comput. Log. 13(2), Article 12, 2012.

## Tags

recursive Markov chain, routine, outlet, inlet, call vertex, vertex skeleton, outcome skeleton,
weight table, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

/-- The **kind of a vertex** of a recursive Markov chain: an outlet of its routine, an ordinary
vertex (with a probability row), or a call vertex. -/
inductive RecursiveMarkovChain.VertexKind
  /-- An outlet of its routine. -/
  | outlet
  /-- An ordinary vertex, with a probability row over its routine. -/
  | ordinary
  /-- A call vertex, naming an inlet and return vertices. -/
  | call
  deriving DecidableEq

/-- A **recursive Markov chain** on the vertex type `V` with routines in `Rt`: every vertex lies in
one routine and has a kind; an ordinary vertex `v` has the probability row `transition v` over the
vertices of its own routine; a call vertex `c` names the inlet `inlet c` and, for every outlet `x`
of the routine of `inlet c`, the return vertex `returnVertex c x` of its own routine. -/
structure RecursiveMarkovChain (V : Type*) (Rt : Type*) where
  /-- The routine of a vertex. -/
  routine : V → Rt
  /-- The kind of a vertex. -/
  kind : V → RecursiveMarkovChain.VertexKind
  /-- The probability row of an ordinary vertex (read only there). -/
  transition : V → PMF V
  /-- The inlet named by a call vertex (read only there). -/
  inlet : V → V
  /-- The return vertex of a call vertex for an outlet of the called routine (read only there). -/
  returnVertex : V → V → V
  /-- The row of an ordinary vertex stays in its routine. -/
  transition_routine : ∀ v, kind v = .ordinary → ∀ v', transition v v' ≠ 0 →
    routine v' = routine v
  /-- A return vertex lies in the routine of its call vertex. -/
  returnVertex_routine : ∀ c, kind c = .call → ∀ x, kind x = .outlet →
    routine x = routine (inlet c) → routine (returnVertex c x) = routine c

namespace RecursiveMarkovChain

variable {V : Type*} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-! ### Outlets -/

/-- The **outlets** of a routine `r`: the vertices of kind outlet in `r` (possibly none, possibly
infinitely many). -/
def outlets (r : Rt) : Set V := {x | 𝔠.kind x = .outlet ∧ 𝔠.routine x = r}

/-- **At most one outlet** in every routine. -/
def AtMostOneOutlet : Prop := ∀ r, (𝔠.outlets r).Subsingleton

variable {𝔠}

@[simp]
theorem mem_outlets {r : Rt} {x : V} : x ∈ 𝔠.outlets r ↔ 𝔠.kind x = .outlet ∧ 𝔠.routine x = r :=
  Iff.rfl

/-- A return vertex for an outlet of the called routine lies in the caller's routine. -/
theorem routine_returnVertex {c x : V} (hc : 𝔠.kind c = .call)
    (hx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))) :
    𝔠.routine (𝔠.returnVertex c x) = 𝔠.routine c :=
  𝔠.returnVertex_routine c hc x hx.1 hx.2

variable (𝔠)

/-! ### The vertex skeleton and the vertex law -/

/-- A **step of the vertex skeleton** from `v` to `v′`: at an ordinary vertex, a vertex its row
reaches; at an outlet or a call vertex, the vertex itself (its single production). -/
def IsVertexStep (v v' : V) : Prop :=
  (𝔠.kind v = .ordinary ∧ 𝔠.transition v v' ≠ 0) ∨ (𝔠.kind v ≠ .ordinary ∧ v' = v)

/-- The **return part of the references of a call**: `⟨rv(c, x)⟩` for an outlet `x` of the called
routine (the outlet, under at most one outlet per routine; one chosen otherwise), empty when the
called routine has no outlet. -/
def callReturnMult (c : V) : V →₀ ℕ :=
  open scoped Classical in
  if h : (𝔠.outlets (𝔠.routine (𝔠.inlet c))).Nonempty then
    Finsupp.single (𝔠.returnVertex c h.some) 1
  else 0

/-- The **references of a production of the vertex skeleton**: `⟨v′⟩` at an ordinary vertex, empty
at an outlet, `⟨il(c)⟩⟨rv(c, x)⟩` at a call vertex `c`, `x` an outlet of the called routine (chosen
where there are several), or `⟨il(c)⟩` when it has none. -/
def vertexMult (v v' : V) : V →₀ ℕ :=
  match 𝔠.kind v with
  | .ordinary => Finsupp.single v' 1
  | .outlet => 0
  | .call => Finsupp.single (𝔠.inlet v) 1 + 𝔠.callReturnMult v

theorem exists_isVertexStep (v : V) : ∃ v', 𝔠.IsVertexStep v v' := by
  by_cases h : 𝔠.kind v = .ordinary
  · obtain ⟨v', hv'⟩ := (𝔠.transition v).support_nonempty
    exact ⟨v', Or.inl ⟨h, hv'⟩⟩
  · exact ⟨v, Or.inr ⟨h, rfl⟩⟩

/-- **The vertex skeleton** of a chain: the vertices as rules; an ordinary vertex `v` has one
production `⟨v′⟩` for every `v′` with `tr(v, v′) > 0`, an outlet one production with no
references, a call vertex `c` one production with references `⟨il(c)⟩⟨rv(c, x)⟩`, `x` the outlet of
the called routine (`⟨il(c)⟩` when it has none). The chain's encoding under at most one outlet per
routine. -/
def vertexSkeleton [Countable V] : CountableSkeleton V where
  Production v := {v' : V // 𝔠.IsVertexStep v v'}
  countable _ := inferInstance
  nonempty v := let ⟨v', h⟩ := 𝔠.exists_isVertexStep v; ⟨⟨v', h⟩⟩
  mult v p := 𝔠.vertexMult v p.1

section VertexLaw

variable [Countable V]

/-- The **row of the vertex law**: `tr(v, v′)` at a production `⟨v′⟩` of an ordinary vertex, one
at the single production of an outlet or a call vertex. -/
def vertexRow (v : V) (p : 𝔠.vertexSkeleton.Production v) : ℝ≥0∞ :=
  if 𝔠.kind v = .ordinary then 𝔠.transition v p.1 else 1

theorem tsum_vertexRow (v : V) : ∑' p, 𝔠.vertexRow v p = 1 := by
  by_cases h : 𝔠.kind v = .ordinary
  · simp only [vertexRow, h, if_true]
    change ∑' p : {v' // 𝔠.IsVertexStep v v'}, 𝔠.transition v p.1 = 1
    exact (tsum_subtype_eq_of_support_subset (s := {v' | 𝔠.IsVertexStep v v'})
      (f := fun v' => 𝔠.transition v v') (fun v' hv' => Or.inl ⟨h, hv'⟩)).trans
      (𝔠.transition v).tsum_coe
  · simp only [vertexRow, h, if_false]
    change ∑' _ : {v' // 𝔠.IsVertexStep v v'}, (1 : ℝ≥0∞) = 1
    rw [tsum_eq_single (⟨v, Or.inr ⟨h, rfl⟩⟩ : {v' // 𝔠.IsVertexStep v v'})]
    rintro ⟨w, hw⟩ hne
    rcases hw with hw | ⟨_, rfl⟩
    · exact absurd hw.1 h
    · exact absurd rfl hne

/-- **The vertex law** of a chain: the law on the vertex skeleton giving `⟨v′⟩` at an ordinary
vertex `v` the probability `tr(v, v′)` and every other production the probability one. -/
def vertexLaw : 𝔠.vertexSkeleton.ProperLaw where
  productionLaw v := ⟨𝔠.vertexRow v, ENNReal.summable.hasSum_iff.mpr (𝔠.tsum_vertexRow v)⟩

variable {𝔠}

theorem vertexLaw_rows (v : V) (p : 𝔠.vertexSkeleton.Production v) :
    𝔠.vertexLaw.rows v p = 𝔠.vertexRow v p := rfl

/-- At an ordinary vertex the vertex law steps along the chain's row. -/
theorem vertexLaw_rows_ordinary {v : V} (h : 𝔠.kind v = .ordinary)
    (p : 𝔠.vertexSkeleton.Production v) : 𝔠.vertexLaw.rows v p = 𝔠.transition v p.1 := by
  rw [vertexLaw_rows, vertexRow, if_pos h]

/-- At an outlet or a call vertex the single production has probability one. -/
theorem vertexLaw_rows_of_not_ordinary {v : V} (h : 𝔠.kind v ≠ .ordinary)
    (p : 𝔠.vertexSkeleton.Production v) : 𝔠.vertexLaw.rows v p = 1 := by
  rw [vertexLaw_rows, vertexRow, if_neg h]

/-- **The vertex law is strictly positive.** -/
theorem isPositiveLaw_vertexLaw : CountableSkeleton.IsPositiveLaw 𝔠.vertexLaw := by
  intro v p
  change 0 < 𝔠.vertexLaw.rows v p
  by_cases h : 𝔠.kind v = .ordinary
  · rw [vertexLaw_rows_ordinary h]
    rcases p.2 with hp | hp
    · exact pos_iff_ne_zero.2 hp.2
    · exact absurd h hp.1
  · rw [vertexLaw_rows_of_not_ordinary h]
    exact one_pos

theorem vertexSkeleton_mult (v : V) (p : 𝔠.vertexSkeleton.Production v) :
    𝔠.vertexSkeleton.mult v p = 𝔠.vertexMult v p.1 := rfl

/-- The references of a production `⟨v′⟩` of an ordinary vertex. -/
theorem vertexSkeleton_mult_ordinary {v : V} (h : 𝔠.kind v = .ordinary)
    (p : 𝔠.vertexSkeleton.Production v) :
    𝔠.vertexSkeleton.mult v p = Finsupp.single p.1 1 := by
  simp [vertexSkeleton_mult, vertexMult, h]

/-- The production of an outlet has no references. -/
theorem vertexSkeleton_mult_outlet {v : V} (h : 𝔠.kind v = .outlet)
    (p : 𝔠.vertexSkeleton.Production v) : 𝔠.vertexSkeleton.mult v p = 0 := by
  simp [vertexSkeleton_mult, vertexMult, h]

/-- The production of a call vertex has the references `⟨il(c)⟩` plus the return part. -/
theorem vertexSkeleton_mult_call {c : V} (h : 𝔠.kind c = .call)
    (p : 𝔠.vertexSkeleton.Production c) :
    𝔠.vertexSkeleton.mult c p = Finsupp.single (𝔠.inlet c) 1 + 𝔠.callReturnMult c := by
  simp [vertexSkeleton_mult, vertexMult, h]

end VertexLaw

variable {𝔠}

/-- Under at most one outlet per routine, the return part of a call `c` is `⟨rv(c, x)⟩` for the
outlet `x` of the called routine. -/
theorem callReturnMult_eq_of_mem {c x : V} (h1 : 𝔠.AtMostOneOutlet)
    (hx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))) :
    𝔠.callReturnMult c = Finsupp.single (𝔠.returnVertex c x) 1 := by
  have hne : (𝔠.outlets (𝔠.routine (𝔠.inlet c))).Nonempty := ⟨x, hx⟩
  rw [callReturnMult, dif_pos hne, h1 _ hne.some_mem hx]

/-- When the called routine has no outlet the return part of a call is empty. -/
theorem callReturnMult_eq_zero {c : V} (h : 𝔠.outlets (𝔠.routine (𝔠.inlet c)) = ∅) :
    𝔠.callReturnMult c = 0 := by
  rw [callReturnMult, dif_neg (by rw [h]; exact Set.not_nonempty_empty)]

variable (𝔠)

/-! ### Outcomes, the outcome skeleton and the outcome table -/

/-- `o` is an **outcome** of `v`: `none` (no return), or `some x` for an outlet `x` of the routine
of `v`. -/
def IsOutcome (v : V) : Option V → Prop
  | none => True
  | some x => x ∈ 𝔠.outlets (𝔠.routine v)

/-- The **outcomes** `oc(v)` of a vertex: the outlets of its routine and no return (`none`). -/
abbrev Outcome (v : V) : Type _ := {o : Option V // 𝔠.IsOutcome v o}

/-- The **pairs** `(v, ℴ)` of a vertex and one of its outcomes: the rules of the outcome
skeleton. -/
abbrev OutcomePair : Type _ := {p : V × Option V // 𝔠.IsOutcome p.1 p.2}

/-- The pair `(v, o)` as an outcome pair; JUNK VALUE `(v, nr)` when `o` is not an outcome of
`v` (never met in the references of a production of the outcome skeleton). -/
def pair (v : V) (o : Option V) : 𝔠.OutcomePair :=
  open scoped Classical in
  if h : 𝔠.IsOutcome v o then ⟨(v, o), h⟩ else ⟨(v, none), trivial⟩

variable {𝔠} in
theorem pair_of_isOutcome {v : V} {o : Option V} (h : 𝔠.IsOutcome v o) :
    𝔠.pair v o = ⟨(v, o), h⟩ := by
  rw [pair, dif_pos h]

variable {𝔠} in
@[simp]
theorem pair_none (v : V) : 𝔠.pair v none = ⟨(v, none), trivial⟩ :=
  pair_of_isOutcome (𝔠 := 𝔠) (o := none) trivial

variable {𝔠} in
theorem pair_val (R : 𝔠.OutcomePair) : 𝔠.pair R.1.1 R.1.2 = R :=
  pair_of_isOutcome R.2

variable {𝔠} in
/-- The vertex of a pair is its first argument. -/
@[simp]
theorem pair_fst (v : V) (o : Option V) : (𝔠.pair v o).1.1 = v := by
  unfold pair; split_ifs <;> rfl

variable {𝔠} in
/-- The outcome of a pair is its second argument when that is an outcome of the vertex. -/
theorem pair_snd_of_isOutcome {v : V} {o : Option V} (h : 𝔠.IsOutcome v o) :
    (𝔠.pair v o).1.2 = o := by
  rw [pair_of_isOutcome h]

variable {𝔠} in
/-- The pair of a vertex and an outlet of its routine has that outlet as its outcome. -/
@[simp]
theorem pair_snd_some {v x : V} (h : x ∈ 𝔠.outlets (𝔠.routine v)) :
    (𝔠.pair v (some x)).1.2 = some x :=
  pair_snd_of_isOutcome (𝔠 := 𝔠) (o := some x) h

/-- The **productions of the outcome skeleton** at the pair `(v, ℴ)`, named by an `Option V`: at
an ordinary vertex `some v′` for every `v′` with `tr(v, v′) > 0`; at an outlet the single
production `none`; at a call vertex `some x′` for every outlet `x′` of the called routine, and
`none` at a no-return pair (the production `⟨(il(c), nr)⟩`) or when the called routine has no
outlet (the dead production). -/
def IsOutcomeStep (v : V) (o : Option V) : Option V → Prop
  | none => match 𝔠.kind v with
    | .ordinary => False
    | .outlet => True
    | .call => o = none ∨ 𝔠.outlets (𝔠.routine (𝔠.inlet v)) = ∅
  | some w => match 𝔠.kind v with
    | .ordinary => 𝔠.transition v w ≠ 0
    | .outlet => False
    | .call => w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v))

open scoped Classical in
/-- The **references of a production of the outcome skeleton**: at an ordinary vertex `⟨(v′, ℴ)⟩`;
at an outlet empty; at a call vertex `c` the production `some x′` has `⟨(il(c), x′)⟩⟨(rv(c, x′),
ℴ)⟩`, and `none` has `⟨(il(c), nr)⟩` at a no-return pair and is empty otherwise. -/
def outcomeMult (v : V) (o : Option V) : Option V → 𝔠.OutcomePair →₀ ℕ
  | none => match 𝔠.kind v with
    | .call => if o = none then Finsupp.single (𝔠.pair (𝔠.inlet v) none) 1 else 0
    | _ => 0
  | some w => match 𝔠.kind v with
    | .ordinary => Finsupp.single (𝔠.pair w o) 1
    | .outlet => 0
    | .call => Finsupp.single (𝔠.pair (𝔠.inlet v) (some w)) 1 +
        Finsupp.single (𝔠.pair (𝔠.returnVertex v w) o) 1

theorem exists_isOutcomeStep (v : V) (o : Option V) : ∃ s, 𝔠.IsOutcomeStep v o s := by
  rcases h : 𝔠.kind v
  · exact ⟨none, by simp [IsOutcomeStep, h]⟩
  · obtain ⟨w, hw⟩ := (𝔠.transition v).support_nonempty
    exact ⟨some w, by simpa [IsOutcomeStep, h] using hw⟩
  · by_cases he : (𝔠.outlets (𝔠.routine (𝔠.inlet v))).Nonempty
    · obtain ⟨x, hx⟩ := he
      exact ⟨some x, by simpa [IsOutcomeStep, h] using hx⟩
    · exact ⟨none, by simp [IsOutcomeStep, h, Set.not_nonempty_iff_eq_empty.1 he]⟩

variable [Countable V]

/-- **The outcome skeleton** of a chain: the pairs `(v, ℴ)` of a vertex and an outcome as rules,
with the productions of `RecursiveMarkovChain.IsOutcomeStep` and the references given by
`RecursiveMarkovChain.outcomeMult`. -/
def outcomeSkeleton : CountableSkeleton 𝔠.OutcomePair where
  Production R := {s : Option V // 𝔠.IsOutcomeStep R.1.1 R.1.2 s}
  countable _ := inferInstance
  nonempty R := let ⟨s, h⟩ := 𝔠.exists_isOutcomeStep R.1.1 R.1.2; ⟨⟨s, h⟩⟩
  mult R p := 𝔠.outcomeMult R.1.1 R.1.2 p.1

open scoped Classical in
/-- The **weight of a production of the outcome table** named by `s` at the pair `(v, ℴ)`; it is
zero at every `s` that names no production there
(`RecursiveMarkovChain.outcomeWeight_eq_zero_of_not_isOutcomeStep`). -/
def outcomeWeight (v : V) (o : Option V) : Option V → ℝ≥0∞
  | none => match 𝔠.kind v with
    | .ordinary => 0
    | .outlet => if o = some v then 1 else 0
    | .call => if o = none then 1 else 0
  | some w => match 𝔠.kind v with
    | .ordinary => 𝔠.transition v w
    | .outlet => 0
    | .call => if w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v)) then 1 else 0

/-- **The outcome table** of a chain, a weight table on the outcome skeleton, read and never
installed: `tr(v, v′)` at `(v, ℴ) → ⟨(v′, ℴ)⟩`; one at the production of `(x, x)` and zero at the
production of a pair `(x, ℴ)`, `ℴ ≠ x`, of an outlet; one at every production
`⟨(il(c), x′)⟩⟨(rv(c, x′), ℴ)⟩` of a call vertex and at `⟨(il(c), nr)⟩`, and zero at the dead
production of a call whose called routine has no outlet. -/
def outcomeTable (R : 𝔠.OutcomePair) (p : 𝔠.outcomeSkeleton.Production R) : ℝ≥0∞ :=
  𝔠.outcomeWeight R.1.1 R.1.2 p.1

/-- The **tree total** of the outcome table, `Z_{ω^oc}`: the sum over the
finished derivations from a pair of the products of their weights. -/
abbrev outcomeTotal : 𝔠.OutcomePair → ℝ≥0∞ :=
  𝔠.outcomeSkeleton.extinctionVector 𝔠.outcomeTable

/-- **The outcome probabilities** `ot`: the tree total `Z_{ω^oc}(v, x)` at an outlet outcome, and
`ot(v, nr) = 1 − Σ_{x ∈ ol(ro(v))} ot(v, x)` at no return (truncated at zero). -/
def outcomeProb (R : 𝔠.OutcomePair) : ℝ≥0∞ :=
  match R.1.2 with
  | some _ => 𝔠.outcomeTotal R
  | none => 1 - ∑' x : 𝔠.outlets (𝔠.routine R.1.1), 𝔠.outcomeTotal (𝔠.pair R.1.1 (some x.1))

/-- **The kernel of the no-return line**, a nonnegative kernel on the vertices: `nk(v, v′)`, the
formula of the probability that the production at `(v, nr)` has the child `(v′, nr)` under the
outcome law: `tr(v, v′)·ot(v′, nr)/ot(v, nr)` at an ordinary vertex; at a call vertex `c`,
`ot(il(c), nr)/ot(c, nr)` at `v′ = il(c)` plus `ot(il(c), x′)·ot(rv(c, x′), nr)/ot(c, nr)` summed
over the outlets `x′` of the called routine with `rv(c, x′) = v′`; zero at an outlet. JUNK VALUE:
at a vertex `v` of outcome probability `ot(v, nr) = 0` every numerator vanishes too, and the row
`nk(v, ·)` is `0` (`RecursiveMarkovChain.noReturnKernel_eq_zero_of_left`); it is not a law
there. -/
def noReturnKernel : NonnegKernel V := fun v v' =>
  open scoped Classical in
  match 𝔠.kind v with
  | .ordinary => 𝔠.transition v v' * 𝔠.outcomeProb (𝔠.pair v' none) /
      𝔠.outcomeProb (𝔠.pair v none)
  | .outlet => 0
  | .call =>
    ((if v' = 𝔠.inlet v then 𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) none) else 0) +
      ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet v)),
        if 𝔠.returnVertex v x.1 = v' then
          𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) (some x.1)) *
            𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex v x.1) none)
        else 0) / 𝔠.outcomeProb (𝔠.pair v none)

variable {𝔠}

/-! ### Row facts of the outcome table -/

theorem outcomeSkeleton_mult (R : 𝔠.OutcomePair) (p : 𝔠.outcomeSkeleton.Production R) :
    𝔠.outcomeSkeleton.mult R p = 𝔠.outcomeMult R.1.1 R.1.2 p.1 := rfl

theorem outcomeTable_apply (R : 𝔠.OutcomePair) (p : 𝔠.outcomeSkeleton.Production R) :
    𝔠.outcomeTable R p = 𝔠.outcomeWeight R.1.1 R.1.2 p.1 := rfl

/-- At an ordinary vertex every production is `some v′` with `tr(v, v′) > 0`, of weight
`tr(v, v′)` and references `⟨(v′, ℴ)⟩`. -/
theorem outcomeTable_ordinary {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .ordinary)
    (p : 𝔠.outcomeSkeleton.Production R) :
    ∃ w, p.1 = some w ∧ 𝔠.transition R.1.1 w ≠ 0 ∧
      𝔠.outcomeTable R p = 𝔠.transition R.1.1 w ∧
      𝔠.outcomeSkeleton.mult R p = Finsupp.single (𝔠.pair w R.1.2) 1 := by
  have hs : 𝔠.IsOutcomeStep R.1.1 R.1.2 p.1 := p.2
  rw [outcomeTable_apply, outcomeSkeleton_mult]
  cases hp : p.1 with
  | none => rw [hp] at hs; simp [IsOutcomeStep, h] at hs
  | some w =>
    rw [hp] at hs
    exact ⟨w, rfl, by simpa [IsOutcomeStep, h] using hs, by simp [outcomeWeight, h],
      by simp [outcomeMult, h]⟩

open scoped Classical in
/-- At an outlet `x` the single production has no references and weight one at `(x, x)`, zero at
every other outcome. -/
theorem outcomeTable_outlet {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .outlet)
    (p : 𝔠.outcomeSkeleton.Production R) :
    p.1 = none ∧ 𝔠.outcomeSkeleton.mult R p = 0 ∧
      𝔠.outcomeTable R p = if R.1.2 = some R.1.1 then 1 else 0 := by
  have hs : 𝔠.IsOutcomeStep R.1.1 R.1.2 p.1 := p.2
  rw [outcomeTable_apply, outcomeSkeleton_mult]
  cases hp : p.1 with
  | none => exact ⟨rfl, by simp [outcomeMult, h], by simp [outcomeWeight, h]⟩
  | some w => rw [hp] at hs; simp [IsOutcomeStep, h] at hs

/-- At a call vertex a production `some x′` names an outlet `x′` of the called routine, has
weight one and references `⟨(il(c), x′)⟩⟨(rv(c, x′), ℴ)⟩`. -/
theorem outcomeTable_call_some {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .call)
    (p : 𝔠.outcomeSkeleton.Production R) {x : V} (hp : p.1 = some x) :
    x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) ∧ 𝔠.outcomeTable R p = 1 ∧
      𝔠.outcomeSkeleton.mult R p = Finsupp.single (𝔠.pair (𝔠.inlet R.1.1) (some x)) 1 +
        Finsupp.single (𝔠.pair (𝔠.returnVertex R.1.1 x) R.1.2) 1 := by
  have hs : 𝔠.IsOutcomeStep R.1.1 R.1.2 p.1 := p.2
  rw [outcomeTable_apply, outcomeSkeleton_mult, hp]
  rw [hp] at hs
  have hx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) := by simpa [IsOutcomeStep, h] using hs
  exact ⟨hx, by simp only [outcomeWeight, h]; exact if_pos hx, by simp [outcomeMult, h]⟩

/-- At a call vertex the production `none` has weight one and references `⟨(il(c), nr)⟩` at a
no-return pair; at an outlet outcome it exists only when the called routine has no outlet, with
weight zero and no references. -/
theorem outcomeTable_call_none {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .call)
    (p : 𝔠.outcomeSkeleton.Production R) (hp : p.1 = none) :
    (R.1.2 = none ∧ 𝔠.outcomeTable R p = 1 ∧
      𝔠.outcomeSkeleton.mult R p = Finsupp.single (𝔠.pair (𝔠.inlet R.1.1) none) 1) ∨
    (R.1.2 ≠ none ∧ 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) = ∅ ∧ 𝔠.outcomeTable R p = 0 ∧
      𝔠.outcomeSkeleton.mult R p = 0) := by
  have hs : 𝔠.IsOutcomeStep R.1.1 R.1.2 p.1 := p.2
  rw [outcomeTable_apply, outcomeSkeleton_mult, hp]
  rw [hp] at hs
  by_cases ho : R.1.2 = none
  · left
    exact ⟨ho, by simp [outcomeWeight, h, ho], by simp [outcomeMult, h, ho]⟩
  · right
    have he : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) = ∅ := by
      simpa [IsOutcomeStep, h, ho] using hs
    exact ⟨ho, he, by simp [outcomeWeight, h, ho], by simp [outcomeMult, h, ho]⟩


omit [Countable V] in
/-- **The weight vanishes off the productions**: an `Option V` that names no production of the
pair `(v, o)` has weight zero. -/
theorem outcomeWeight_eq_zero_of_not_isOutcomeStep {v : V} {o s : Option V}
    (hs : ¬𝔠.IsOutcomeStep v o s) : 𝔠.outcomeWeight v o s = 0 := by
  cases s with
  | none =>
    rcases h : 𝔠.kind v
    · simp [IsOutcomeStep, h] at hs
    · simp [outcomeWeight, h]
    · simp only [IsOutcomeStep, h, not_or] at hs
      simp [outcomeWeight, h, hs.1]
  | some w =>
    rcases h : 𝔠.kind v
    · simp [outcomeWeight, h]
    · simpa [IsOutcomeStep, outcomeWeight, h] using hs
    · simp only [IsOutcomeStep, h] at hs
      simp [outcomeWeight, h, hs]

/-! ### Dead pairs -/

/-- A rule all of whose productions have weight zero has tree total zero. -/
theorem outcomeTotal_eq_zero_of_forall {R : 𝔠.OutcomePair}
    (h : ∀ p, 𝔠.outcomeTable R p = 0) : 𝔠.outcomeTotal R = 0 := by
  have hfix := congrFun (CountableSkeleton.generatingMap_extinctionVector
    (G := 𝔠.outcomeSkeleton) 𝔠.outcomeTable) R
  rw [CountableSkeleton.generatingMap_apply] at hfix
  rw [outcomeTotal, ← hfix]
  simp [h]

/-- **A dead pair of an outlet**: at an outlet `x` and an outcome `ℴ ≠ x` the tree total is
zero. -/
theorem outcomeTotal_outlet_of_ne {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .outlet)
    (hne : R.1.2 ≠ some R.1.1) : 𝔠.outcomeTotal R = 0 :=
  outcomeTotal_eq_zero_of_forall fun p => by
    rw [(outcomeTable_outlet h p).2.2, if_neg hne]

/-- **A dead pair of a call**: at a call vertex whose called routine has no outlet, the tree total
at an outlet outcome is zero. -/
theorem outcomeTotal_call_of_empty {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .call)
    (he : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) = ∅) (ho : R.1.2 ≠ none) :
    𝔠.outcomeTotal R = 0 :=
  outcomeTotal_eq_zero_of_forall fun p => by
    cases hp : p.1 with
    | none =>
      rcases outcomeTable_call_none h p hp with h1 | h1
      · exact absurd h1.1 ho
      · exact h1.2.2.1
    | some x =>
      have := (outcomeTable_call_some h p hp).1
      rw [he] at this
      exact absurd this (Set.notMem_empty x)

/-- At an outlet outcome the outcome probability is the tree total. -/
theorem outcomeProb_some {R : 𝔠.OutcomePair} {x : V} (h : R.1.2 = some x) :
    𝔠.outcomeProb R = 𝔠.outcomeTotal R := by
  simp [outcomeProb, h]

/-- At no return the outcome probability is one minus the outlet probabilities. -/
theorem outcomeProb_none {R : 𝔠.OutcomePair} (h : R.1.2 = none) :
    𝔠.outcomeProb R =
      1 - ∑' x : 𝔠.outlets (𝔠.routine R.1.1), 𝔠.outcomeTotal (𝔠.pair R.1.1 (some x.1)) := by
  simp [outcomeProb, h]

end RecursiveMarkovChain

end PricedGrammars
