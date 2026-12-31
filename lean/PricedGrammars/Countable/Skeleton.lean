/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Logic.Relation

/-!
# Countable skeletons: rules, productions, references, reach and productivity

A *countable skeleton* has a type `V` of rules, at every rule a countable nonempty type of
productions, and at every production `p` its *reference multiset* (the field `mult`), finitely
supported `c_p : V →₀ ℕ`: the *references* of `p`, `c_p(S)` of them to the rule `S`. This module
defines the structure and the combinatorial objects read off it without any charge or share: the
number of references of a production, terminal productions, the dependency relation, the reach of a
start rule, active productions and preconditioning, the predicates of finitely many rules and of
finitely many productions at every rule, boundedly many references per production, the productive
rules with their stages and productive depth, a witness production at every productive rule, and the
rules productive within the rules of index at most `N` of an indexing, called the first `N` rules.

## Main definitions

* `PricedGrammars.CountableSkeleton` — the structure: `Production`, `countable`, `nonempty`,
  `mult`.
* `CountableSkeleton.refCount`, `CountableSkeleton.IsTerminal` — `|p| = Σ_S c_p(S)` and
  `c_p = 0`.
* `CountableSkeleton.Refs`, `CountableSkeleton.Reach`, `CountableSkeleton.reachSet`,
  `CountableSkeleton.IsActive`, `CountableSkeleton.IsPreconditioned`,
  `CountableSkeleton.precondition` — the dependency relation, the reach of a start rule (the
  start included), active productions, the preconditioned predicate and the preconditioned
  skeleton.
* `CountableSkeleton.IsFiniteRule`, `CountableSkeleton.HasFiniteProductions`,
  `CountableSkeleton.RefsBoundedBy`, `CountableSkeleton.HasBoundedRefs` — finitely many
  rules; finitely many productions at every rule; `|p| ≤ bd` for every production.
* `CountableSkeleton.IsProductive`, `CountableSkeleton.Productive`,
  `CountableSkeleton.prodStage`, `CountableSkeleton.depth`,
  `CountableSkeleton.witnessProduction` — the productive rules, the stages `Prod_k ⊆ V`, productive
  depth, and a witness production.
* `CountableSkeleton.IsProductiveWithin` — for an indexing `e : V → ℕ`, the rules productive using
  only the rules of index at most `N`.

## Main results

* `CountableSkeleton.isProductive_iff_exists_mem_prodStage` — a rule is productive iff it lies
  in some stage, so the productive set is the union of the stages; no hypothesis.
* `CountableSkeleton.witnessProduction_spec` — at a productive rule the witness production
  references only productive rules of strictly smaller productive depth.

## Modeling decisions

* **A new structure beside the finite one.** `PricedGrammars.Skeleton` binds `[Fintype V]` and
  finitely many productions at every rule; the countable skeleton carries no finiteness or
  countability of `V`. A statement that needs `[Countable V]`, `[Finite V]` or `[Fintype V]` takes
  it as its own binder. The productions of a rule are countable and nonempty by fields: every rule
  has a production, as every admissible skeleton has.
* **The references of a production are finitely supported.** `mult R p : V →₀ ℕ` is the reference
  multiset `c_p(·)` (the number of references to each rule, not their order), finite by type, so a
  production has finitely many references even when `V` is infinite.
* **Productions in any universe.** `Production : V → Type*` is universe-polymorphic, so that a
  skeleton whose productions are themselves composite objects (for instance pieces of derivations)
  is a countable skeleton.
* **No charge in the structure.** The charge and the shares are arguments of the objects that read
  them, as the charge is an argument of the pricing.
* **Stages from the empty set.** `prodStage 0 = ∅` and `prodStage (k + 1)` holds the rules with a
  production whose references all lie in `prodStage k`; a rule with a terminal production enters
  at stage `1`. Productive depth is the least stage, with junk value `0` off the productive set.
* **The reach includes its start.** `Reach s` is the reflexive-transitive closure of `Refs` from
  `s`.

## Scope

No charge, share or law is read here. Components, the condensation, infinite derivations and the
dependency graph's cycle structure are not defined. Nothing is claimed about how many stages a rule
needs (on infinitely many rules productive depth can be unbounded,
`CountableSkeleton.BoundaryWalkWitness.not_bddAbove_depth_boundaryWalk`), nor that the reach is
closed under references beyond its definition.

## Tags

countable skeleton, grammar, productive, productive depth, reach, preconditioning
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

/-- A **countable skeleton** on a rule type `V`: every rule `R` has a countable nonempty type
`Production R` of productions, and every production `p` a finitely supported reference multiset
`mult R p : V →₀ ℕ`, whose value at `S` is the number `c_p(S)` of references of `p` to `S`. -/
structure CountableSkeleton (V : Type*) where
  /-- The productions of each rule. -/
  Production : V → Type*
  /-- Each rule has countably many productions. -/
  countable : ∀ R, Countable (Production R)
  /-- Each rule has a production. -/
  nonempty : ∀ R, Nonempty (Production R)
  /-- The references of a production: `mult R p S = c_p(S)` references to `S`, finitely many in all.
-/
  mult : ∀ R, Production R → V →₀ ℕ

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

attribute [instance] CountableSkeleton.countable CountableSkeleton.nonempty

/-! ### References -/

/-- The **size** `|p| = Σ_S c_p(S)` of a production: its number of references. -/
def refCount {R : V} (p : G.Production R) : ℕ := (G.mult R p).degree

/-- A production is **terminal** when its reference multiset is empty: it references no rule. -/
def IsTerminal {R : V} (p : G.Production R) : Prop := G.mult R p = 0

/-- A production is terminal exactly when its number of references is zero. -/
theorem isTerminal_iff_refCount_eq_zero {R : V} (p : G.Production R) :
    G.IsTerminal p ↔ G.refCount p = 0 :=
  (Finsupp.degree_eq_zero_iff _).symm

/-! ### The dependency relation, reach, preconditioning -/

/-- The **dependency relation**: `R` references `S` when some production of `R` carries `S` in
its references. -/
def Refs (R S : V) : Prop := ∃ p : G.Production R, G.mult R p S ≠ 0

/-- **Reachability** from a start rule `s`: the reflexive-transitive closure of `Refs` from `s`
(the start is reachable from itself). -/
def Reach (s : V) : V → Prop := Relation.ReflTransGen G.Refs s

/-- The **reach** `Reach(s)` of a start rule `s`: the set of rules reachable from `s`. -/
def reachSet (s : V) : Set V := {R | G.Reach s R}

/-- Membership in the reach is reachability. -/
@[simp]
theorem mem_reachSet {s R : V} : R ∈ G.reachSet s ↔ G.Reach s R := Iff.rfl

/-- The start rule lies in its own reach. -/
theorem self_mem_reachSet (s : V) : s ∈ G.reachSet s := Relation.ReflTransGen.refl

/-- A production is **active** for the start `s` when its rule is reachable from `s`. -/
def IsActive (s : V) {R : V} (_p : G.Production R) : Prop := G.Reach s R

/-- The skeleton is **preconditioned** at `s` when every rule is reachable from `s`. -/
def IsPreconditioned (s : V) : Prop := ∀ R : V, G.Reach s R

/-- The **preconditioned skeleton** at `s`: the rules of the reach of `s`, with their
productions, and each reference multiset restricted to the reach. -/
def precondition (s : V) : CountableSkeleton {R : V // G.Reach s R} where
  Production R := G.Production R.1
  countable R := G.countable R.1
  nonempty R := G.nonempty R.1
  mult R p := (G.mult R.1 p).subtypeDomain (G.Reach s)

/-- The productions of a preconditioned rule are the ambient productions. -/
@[simp]
theorem precondition_production (s : V) (R : {R : V // G.Reach s R}) :
    (G.precondition s).Production R = G.Production R.1 := rfl

/-- The reference multisets of the preconditioned skeleton read the ambient reference multisets. -/
@[simp]
theorem precondition_mult_apply (s : V) (R : {R : V // G.Reach s R}) (p : G.Production R.1)
    (S : {R : V // G.Reach s R}) : (G.precondition s).mult R p S = G.mult R.1 p S.1 := rfl

/-! ### Finitely many rules, finitely many productions at every rule, boundedly many references per
production -/

/-- The skeleton has **finitely many rules**. -/
def IsFiniteRule : Prop := Finite V

/-- The skeleton has **finitely many productions at every rule**. -/
def HasFiniteProductions : Prop := ∀ R, Finite (G.Production R)

/-- The skeleton has **at most `bd` references per production**: every production has at most `bd`
references. -/
def RefsBoundedBy (bd : ℕ) : Prop := ∀ R (p : G.Production R), G.refCount p ≤ bd

/-- The skeleton has **boundedly many references per production** when some `bd` bounds the size of
every production. -/
def HasBoundedRefs : Prop := ∃ bd : ℕ, G.RefsBoundedBy bd

/-! ### Productive rules, stages and productive depth -/

/-- The **productive rules** `Prod(G)`, inductively: `R` is productive when some production of
`R` references only productive rules (a rule with a terminal production is productive). -/
inductive IsProductive : V → Prop
  | step {R : V} (p : G.Production R) (h : ∀ S, G.mult R p S ≠ 0 → IsProductive S) :
      IsProductive R

/-- **Productive within the first `N` rules** for an indexing `e : V → ℕ`, inductively: `R` has
index at most `N` and a production all of whose references are productive within the first `N`
rules. The "first `N` rules" are those of index at most `N`; `e` need not be injective. -/
inductive IsProductiveWithin (e : V → ℕ) (N : ℕ) : V → Prop
  | step {R : V} (hR : e R ≤ N) (p : G.Production R)
      (h : ∀ S, G.mult R p S ≠ 0 → IsProductiveWithin e N S) : IsProductiveWithin e N R

/-- A **productive skeleton**: every rule is productive. -/
def Productive : Prop := ∀ R, G.IsProductive R

/-- The **stages** `Prod_k ⊆ V`: `Prod_0 = ∅`, and `Prod_{k+1}` holds the rules with a production
whose references all lie in `Prod_k ⊆ V`. -/
def prodStage : ℕ → Set V
  | 0 => ∅
  | k + 1 => {R | ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∈ prodStage k}

/-- The zeroth stage is empty. -/
@[simp]
theorem prodStage_zero : G.prodStage 0 = ∅ := rfl

/-- Membership in a successor stage. -/
theorem mem_prodStage_succ {k : ℕ} {R : V} :
    R ∈ G.prodStage (k + 1) ↔ ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∈ G.prodStage k :=
  Iff.rfl

/-- Every stage is contained in the next. -/
theorem prodStage_subset_succ (k : ℕ) : G.prodStage k ⊆ G.prodStage (k + 1) := by
  induction k with
  | zero => intro R hR; exact absurd hR (Set.notMem_empty R)
  | succ k ih =>
    rintro R ⟨p, hp⟩
    exact ⟨p, fun S hS => ih (hp S hS)⟩

/-- The stages increase. -/
theorem prodStage_mono : Monotone G.prodStage :=
  monotone_nat_of_le_succ G.prodStage_subset_succ

/-- A rule in some stage is productive. -/
theorem isProductive_of_mem_prodStage {k : ℕ} {R : V} (h : R ∈ G.prodStage k) :
    G.IsProductive R := by
  induction k generalizing R with
  | zero => exact absurd h (Set.notMem_empty R)
  | succ k ih =>
    obtain ⟨p, hp⟩ := h
    exact .step p fun S hS => ih (hp S hS)

/-- Every productive rule lies in some stage. -/
theorem exists_mem_prodStage {R : V} (h : G.IsProductive R) : ∃ k, R ∈ G.prodStage k := by
  induction h with
  | @step R p _ ih =>
    choose f hf using ih
    refine ⟨((G.mult R p).support.attach.sup fun S =>
      f S.1 (Finsupp.mem_support_iff.mp S.2)) + 1, p, fun S hS => ?_⟩
    refine G.prodStage_mono ?_ (hf S hS)
    exact Finset.le_sup (f := fun S : (G.mult R p).support =>
      f S.1 (Finsupp.mem_support_iff.mp S.2))
      (Finset.mem_attach _ ⟨S, Finsupp.mem_support_iff.mpr hS⟩)

/-- **The productive rules are the union of the stages.** -/
theorem isProductive_iff_exists_mem_prodStage {R : V} :
    G.IsProductive R ↔ ∃ k, R ∈ G.prodStage k :=
  ⟨G.exists_mem_prodStage, fun ⟨_, hk⟩ => G.isProductive_of_mem_prodStage hk⟩

open Classical in
/-- The **productive depth** of a rule: the least stage containing it (junk value `0` at a rule
that is not productive). -/
def depth (R : V) : ℕ :=
  if h : ∃ k, R ∈ G.prodStage k then Nat.find h else 0

/-- A productive rule lies in the stage of its productive depth. -/
theorem mem_prodStage_depth {R : V} (h : G.IsProductive R) : R ∈ G.prodStage (G.depth R) := by
  classical
  have h' := G.exists_mem_prodStage h
  rw [depth, dif_pos h']
  exact Nat.find_spec h'

/-- Productive depth is at most every stage containing the rule. -/
theorem depth_le {R : V} {k : ℕ} (hk : R ∈ G.prodStage k) : G.depth R ≤ k := by
  classical
  have h' : ∃ k, R ∈ G.prodStage k := ⟨k, hk⟩
  rw [depth, dif_pos h']
  exact Nat.find_min' h' hk

/-- A productive rule has positive productive depth (the zeroth stage is empty). -/
theorem depth_pos {R : V} (h : G.IsProductive R) : 0 < G.depth R := by
  have hm := G.mem_prodStage_depth h
  rcases hd : G.depth R with _ | d
  · rw [hd, prodStage_zero] at hm
    exact absurd hm (Set.notMem_empty R)
  · exact Nat.succ_pos d

/-- At a productive rule some production references only productive rules of strictly smaller
productive depth. -/
theorem exists_witness_production {R : V} (h : G.IsProductive R) :
    ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → G.IsProductive S ∧ G.depth S < G.depth R := by
  have hm := G.mem_prodStage_depth h
  obtain ⟨d, hd⟩ : ∃ d, G.depth R = d + 1 := Nat.exists_eq_add_one.mpr (G.depth_pos h)
  rw [hd] at hm
  obtain ⟨p, hp⟩ := hm
  exact ⟨p, fun S hS => ⟨G.isProductive_of_mem_prodStage (hp S hS),
    hd ▸ Nat.lt_succ_of_le (G.depth_le (hp S hS))⟩⟩

/-- A **witness production** `p^wit_R` of a productive rule: a production whose references are
productive rules of strictly smaller productive depth. -/
def witnessProduction {R : V} (h : G.IsProductive R) : G.Production R :=
  (G.exists_witness_production h).choose

/-- The witness production references only productive rules of strictly smaller productive
depth. -/
theorem witnessProduction_spec {R : V} (h : G.IsProductive R) {S : V}
    (hS : G.mult R (G.witnessProduction h) S ≠ 0) :
    G.IsProductive S ∧ G.depth S < G.depth R :=
  (G.exists_witness_production h).choose_spec S hS

end CountableSkeleton

end PricedGrammars

end
