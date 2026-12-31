/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CarriedTriple

/-!
# Factoring a production through a fresh rule

A production `p` of a rule `R` references a multiset of rules (`c_p(S)` occurrences of each `S`).
*Factoring* `p` splits that multiset in two: a part `kept` stays at `R`, and the rest, the part
`moved`, is handed to a fresh rule `M` with exactly one production. The production `p` of `R`
then references the kept part and `M` once; the one production of `M` references the moved part.
Every other rule and production is unchanged. On a derivation, each application of `p` becomes an
application of the factored `p` followed, at its one reference to `M`, by the application of `M`'s
production, which carries the subderivations of the moved references.

The intended use is a *stay* `p` (a production referencing its rule's component). The construction
itself asks nothing of `p`.

## Main definitions

* `Skeleton.Factoring G` — a rule, a production of it, and the kept multiplicities
  (bounded by those of the production); `moved` is the rest.
* `Factoring.IsFactored`, `Factoring.IsOnStay`, `Factoring.moveAll` — the factored
  production as a predicate on productions; the factored production is a stay; the factoring
  that moves every reference.
* `Factoring.graph` — the factored skeleton on `Option V`, the fresh rule being `none`;
  `Factoring.oldProduction`, `Factoring.freshProduction` — its productions.
* `Factoring.liftProdFun`, `Factoring.carriedCharge`, `Factoring.carriedShares` — production
  functions carried onto the factored skeleton: a function of `G` at the old productions and a
  supplied value at the fresh one; the carried charge; the shares, with share `1` at the fresh
  production.
* `Factoring.keptRef`, `Factoring.movedRef` — the reference correspondences.
* `Factoring.embed` — the tree map from derivations of `G` to derivations of the factored
  skeleton; `Factoring.forget` — the tree map back (at an old rule a derivation of `G`, at the
  fresh rule the family of subderivations of the moved references).
* `Factoring.change` — the factoring as a structure change, at supplied shares (for
  instance the carried shares).

## Main results

Definitional lemmas: the multiplicities, production counts, carried production functions, the
charge, shares, tree map and warm start of the change. The reference counts:
`sum_graph_mult_factored` (the factored production has `1 + Σ kept` references),
`sum_graph_mult_none` (the fresh production has the moved ones), and
`sum_graph_mult_factored_eq_iff` (the factored production keeps the reference count of `p` exactly
when one reference is moved). Shape: `graph_productive` (the factored skeleton is productive
when `G` is), `reach_graph_some` (every rule `G` reaches from an old rule the factored skeleton
reaches from it, a moved reference through the fresh rule), and `exists_reach_of_reach_graph` (from
an old rule that does not reach the factored rule, it reaches no other rule).

## Modeling decisions

* **Fresh rule `none`.** The factored skeleton lives on `Option V`; the rule `some R` keeps the
  productions of `R` (`Production (some R)` is `G.Production R`), and the fresh rule `none` has the
  one
  production `()`. The `cost` field (the surcharge) is inherited at old productions, the factored
  one keeping the whole surcharge of `p`, and is `0` at the fresh one.
* **The factored production is a `Sigma` equality.** `IsFactored R p` is
  `⟨R, p⟩ = ⟨rule, prod⟩` in `Σ R, G.Production R`; productions carry no decidable equality, so the
  multiplicities are classical `if`s.
* **Order of references.** At the factored production, the kept references to `S` are the first
  `kept S` references to `S` in `G`, and reference `j` to `S` at the fresh production is reference
  `kept S + j` in `G`.
* **Pricing coordinates only.** A factoring carries a charge, shares and a warm start. No
  probability row is copied or edited; the rows of the factored skeleton are outputs of its own
  pricing.
* **The charge at the fresh production is supplied**: no production of `G` is its origin. General
  charge and general shares throughout: `liftProdFun` takes any production function of `G`.
* **Carried shares.** The shares of `G` are kept at every old production (production counts of old
  rules do not change) and the fresh production takes share `1`, the only share of a rule with
  one production.
* **The warm start** at the fresh rule is a supplied value; every old rule is its own origin.

## Scope

Objects, definitional lemmas, the reference counts, productivity and reachability away from the
factored rule only. Nothing here proves that the tree maps are mutually inverse, that factoring
preserves admissibility or the stay property, which component the fresh rule joins, that the exports
below the rule's component are unchanged, or that the exit ratios of the rule are kept. The
Diversity field of the rule can move under a factoring, as a witness in another module shows
(`StaySplitWitness.diversityExportVector_some_bounds` against
`StaySplitWitness.diversityExportVector_zero_bounds`); nothing here computes by how much.

## Tags

structure change, factoring, fresh rule, stay, tree map, carried charge, carried shares,
reference count
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A **stay factoring** of `G`: a rule `rule`, a production `prod` of it, and the multiplicities
`kept` of the references `prod` keeps at `rule`, bounded by those of `prod`. The remaining
references (`moved`) go to a fresh rule with one production, which `prod` then references once. -/
structure Factoring where
  /-- The rule whose production is factored. -/
  rule : V
  /-- The factored production. -/
  prod : G.Production rule
  /-- The multiplicities of the references kept at `rule`. -/
  kept : V → ℕ
  /-- The kept multiplicities are at most those of the factored production. -/
  kept_le : ∀ S, kept S ≤ G.mult rule prod S

namespace Factoring

variable {G} (f : G.Factoring)

/-- The **moved multiplicities**: the references of the factored production not kept at its rule,
handed to the fresh rule. -/
def moved (S : V) : ℕ := G.mult f.rule f.prod S - f.kept S

/-- The kept and the moved multiplicities add up to those of the factored production. -/
theorem kept_add_moved (S : V) : f.kept S + f.moved S = G.mult f.rule f.prod S :=
  Nat.add_sub_cancel' (f.kept_le S)

/-- A production `p` of `R` **is the factored production** when `⟨R, p⟩ = ⟨rule, prod⟩`. -/
def IsFactored (R : V) (p : G.Production R) : Prop :=
  (⟨R, p⟩ : Σ R, G.Production R) = ⟨f.rule, f.prod⟩

/-- Unfolding the factored production. -/
theorem isFactored_iff (R : V) (p : G.Production R) :
    f.IsFactored R p ↔ (⟨R, p⟩ : Σ R, G.Production R) = ⟨f.rule, f.prod⟩ := Iff.rfl

/-- The factored production is the factored production. -/
theorem isFactored_self : f.IsFactored f.rule f.prod := rfl

/-- The factored production has the multiplicities of `prod`. -/
theorem mult_eq_of_isFactored {R : V} {p : G.Production R} (h : f.IsFactored R p) (S : V) :
    G.mult R p S = G.mult f.rule f.prod S :=
  congrArg (fun x : Σ R, G.Production R => G.mult x.1 x.2 S) h

/-- The factoring is **on a stay** when the factored production references the component of its rule
in `G`. -/
def IsOnStay [DecidableEq V] : Prop := Condensation.IsStay G f.rule f.prod

/-- The factoring of the production `p` of `R` that **moves every reference**: nothing is kept, and
`p` references only the fresh rule. -/
def moveAll (R : V) (p : G.Production R) : G.Factoring where
  rule := R
  prod := p
  kept := 0
  kept_le _ := Nat.zero_le _

/-- The factoring moving every reference keeps nothing. -/
@[simp]
theorem moveAll_kept (R : V) (p : G.Production R) (S : V) : (moveAll R p).kept S = 0 := rfl

/-- The factoring moving every reference moves every multiplicity. -/
@[simp]
theorem moveAll_moved (R : V) (p : G.Production R) (S : V) : (moveAll R p).moved S = G.mult R p S :=
  Nat.sub_zero _

/-! ### The factored skeleton -/

open Classical in
/-- The **factored skeleton** on `Option V`: the rule `some R` keeps the productions of `R`; the
factored production references the kept multiplicities and the fresh rule `none` once, every other
production its multiplicities in `G`; the fresh rule has the one production `()`, which references
the moved multiplicities. The `cost` field is inherited at old productions (the factored one keeps
its whole surcharge) and is `0` at the fresh one. -/
noncomputable def graph : Skeleton (Option V) where
  Production
    | none => Unit
    | some R => G.Production R
  eFin
    | none => inferInstance
    | some R => G.eFin R
  nonempty := fun R => by cases R <;> infer_instance
  mult
    | none, _, none => 0
    | none, _, some S => f.moved S
    | some R, p, none => if f.IsFactored R p then 1 else 0
    | some R, p, some S => if f.IsFactored R p then f.kept S else G.mult R p S
  cost
    | none, _ => 0
    | some R, p => G.cost R p
  cost_nonneg
    | none, _ => le_rfl
    | some R, p => G.cost_nonneg R p

/-- A production of `G` read as a production of the old rule of the factored skeleton. -/
def oldProduction {R : V} (p : G.Production R) : f.graph.Production (some R) := p

/-- The one production of the fresh rule. -/
def freshProduction : f.graph.Production none := ()

/-- Every production of the fresh rule is its one production. -/
theorem eq_freshProduction (u : f.graph.Production none) : u = f.freshProduction := rfl

open Classical in
/-- An old production references an old rule with its multiplicity in `G`, or the kept
multiplicity at the factored production. -/
theorem graph_mult_some_some (R : V) (p : G.Production R) (S : V) :
    f.graph.mult (some R) (f.oldProduction p) (some S) =
      if f.IsFactored R p then f.kept S else G.mult R p S := rfl

open Classical in
/-- An old production references the fresh rule once at the factored production, else never. -/
theorem graph_mult_some_none (R : V) (p : G.Production R) :
    f.graph.mult (some R) (f.oldProduction p) none = if f.IsFactored R p then 1 else 0 := rfl

/-- The fresh production references an old rule with the moved multiplicity. -/
@[simp]
theorem graph_mult_none_some (u : f.graph.Production none) (S : V) :
    f.graph.mult none u (some S) = f.moved S := rfl

/-- The fresh production does not reference the fresh rule. -/
@[simp]
theorem graph_mult_none_none (u : f.graph.Production none) : f.graph.mult none u none = 0 := rfl

/-- The factored production references an old rule with the kept multiplicity. -/
@[simp]
theorem graph_mult_factored_some (S : V) :
    f.graph.mult (some f.rule) (f.oldProduction f.prod) (some S) = f.kept S := by
  rw [graph_mult_some_some, if_pos f.isFactored_self]

/-- The factored production references the fresh rule once. -/
@[simp]
theorem graph_mult_factored_none :
    f.graph.mult (some f.rule) (f.oldProduction f.prod) none = 1 := by
  rw [graph_mult_some_none, if_pos f.isFactored_self]

/-- A production other than the factored one keeps its multiplicities. -/
theorem graph_mult_some_some_of_not {R : V} {p : G.Production R} (h : ¬ f.IsFactored R p) (S : V) :
    f.graph.mult (some R) (f.oldProduction p) (some S) = G.mult R p S := by
  rw [graph_mult_some_some, if_neg h]

/-- A production other than the factored one does not reference the fresh rule. -/
theorem graph_mult_some_none_of_not {R : V} {p : G.Production R} (h : ¬ f.IsFactored R p) :
    f.graph.mult (some R) (f.oldProduction p) none = 0 := by
  rw [graph_mult_some_none, if_neg h]

/-- At a production equal to the factored one, an old rule is referenced with the kept
multiplicity. -/
theorem graph_mult_factored_of {R : V} {p : G.Production R} (h : f.IsFactored R p) (S : V) :
    f.graph.mult (some R) (f.oldProduction p) (some S) = f.kept S := by
  rw [graph_mult_some_some, if_pos h]

/-- At a production equal to the factored one, the fresh rule is referenced once. -/
theorem graph_mult_factored_none_of {R : V} {p : G.Production R} (h : f.IsFactored R p) :
    f.graph.mult (some R) (f.oldProduction p) none = 1 := by
  rw [graph_mult_some_none, if_pos h]

/-- An old rule keeps its production count. -/
@[simp]
theorem graph_n_some (R : V) : f.graph.n (some R) = G.n R := rfl

/-- The fresh rule has one production. -/
@[simp]
theorem graph_n_none : f.graph.n none = 1 := Fintype.card_unit

/-- A reference to the fresh rule exists only at the factored production. -/
theorem isFactored_of_freshRef {R : V} {p : G.Production R}
    (k : Fin (f.graph.mult (some R) (f.oldProduction p) none)) : f.IsFactored R p := by
  by_contra h
  exact (f.graph_mult_some_none_of_not h ▸ k).elim0

/-! ### Carried production functions -/

/-- The **lift of a production function** `φ` of `G` to the factored skeleton, with value `c` at the
fresh production: `φ` at every old production. -/
def liftProdFun (φ : G.ProdFun) (c : ℝ) : f.graph.ProdFun
  | none, _ => c
  | some R, p => φ R p

/-- The lift at an old production. -/
@[simp]
theorem liftProdFun_some (φ : G.ProdFun) (c : ℝ) (R : V) (p : G.Production R) :
    f.liftProdFun φ c (some R) (f.oldProduction p) = φ R p := rfl

/-- The lift at the fresh production. -/
@[simp]
theorem liftProdFun_none (φ : G.ProdFun) (c : ℝ) (u : f.graph.Production none) :
    f.liftProdFun φ c none u = c := rfl

/-- The **charge carried** onto the factored skeleton from a charge `γ` of `G`: an old production
carries the charge of the production it comes from, and the fresh production, which comes from none,
takes the supplied value `c`. -/
noncomputable def carriedCharge (γ : G.ProdFun) (c : ℝ) : f.graph.ProdFun := f.liftProdFun γ c

/-- The carried charge is the lift. -/
@[simp]
theorem carriedCharge_eq_liftProdFun (γ : G.ProdFun) (c : ℝ) :
    f.carriedCharge γ c = f.liftProdFun γ c := rfl

/-- The **carried shares** of shares `m` of `G`: `m` at old productions, `1` at the fresh
production (the only share of a rule with one production). -/
def carriedShares (m : G.ProdFun) : f.graph.ProdFun := f.liftProdFun m 1

/-- Unfolding the carried shares. -/
theorem carriedShares_eq (m : G.ProdFun) : f.carriedShares m = f.liftProdFun m 1 := rfl

/-! ### References and tree maps -/

/-- An old production references an old rule at most as often as in `G`. -/
theorem graph_mult_some_some_le (R : V) (p : G.Production R) (S : V) :
    f.graph.mult (some R) (f.oldProduction p) (some S) ≤ G.mult R p S := by
  by_cases h : f.IsFactored R p
  · rw [f.graph_mult_factored_of h, f.mult_eq_of_isFactored h]
    exact f.kept_le S
  · rw [graph_mult_some_some_of_not f h]

/-- The **kept reference**: reference `k` to `S` at the old production `p` of the factored skeleton
is reference `k` to `S` at `p` in `G` (at the factored production, the kept ones are the first
`kept S`). -/
def keptRef {R : V} (p : G.Production R) (S : V)
    (k : Fin (f.graph.mult (some R) (f.oldProduction p) (some S))) : Fin (G.mult R p S) :=
  ⟨k.val, lt_of_lt_of_le k.isLt (f.graph_mult_some_some_le R p S)⟩

/-- The kept reference has the same index. -/
@[simp]
theorem keptRef_val {R : V} (p : G.Production R) (S : V)
    (k : Fin (f.graph.mult (some R) (f.oldProduction p) (some S))) : (f.keptRef p S k).val = k.val
        :=
  rfl

/-- The **moved reference**: reference `j` to `S` at the fresh production is reference `kept S + j`
to `S` at the factored production in `G`. -/
def movedRef {R : V} {p : G.Production R} (h : f.IsFactored R p) (S : V) (j : Fin (f.moved S)) :
    Fin (G.mult R p S) :=
  ⟨f.kept S + j.val, by
    rw [f.mult_eq_of_isFactored h, ← f.kept_add_moved S]
    exact Nat.add_lt_add_left j.isLt _⟩

/-- The moved reference at the factored production is shifted by the kept multiplicity. -/
@[simp]
theorem movedRef_val {R : V} {p : G.Production R} (h : f.IsFactored R p) (S : V)
    (j : Fin (f.moved S)) : (f.movedRef h S j).val = f.kept S + j.val := rfl

/-- The **tree map** of the factoring: a derivation of `G` from a rule `R`, read in the factored
skeleton from `some R`. A node applying a production `p` applies `p`; its old references carry the
images of the children at the corresponding references; at the factored production, its reference to
the fresh rule carries a node applying the fresh production, whose references carry the images of
the children at the moved references. -/
noncomputable def embed : ∀ {R : V}, G.Derivation R → f.graph.Derivation (some R)
  | _, .node p ch => .node (f.oldProduction p) fun
      | none => fun k => .node f.freshProduction fun
          | none => fun j => j.elim0
          | some S => fun j => embed (ch S (f.movedRef (f.isFactored_of_freshRef k) S j))
      | some S => fun k => embed (ch S (f.keptRef p S k))

/-- What a derivation of the factored skeleton reads back to: at an old rule `some R` a derivation
of `G` from `R`; at the fresh rule the family of derivations of `G` at the moved references. -/
def ForgetTarget : Option V → Type _
  | none => ∀ S : V, Fin (f.moved S) → G.Derivation S
  | some R => G.Derivation R

open Classical in
/-- The **tree map back**, forgetting the fresh rule. At an old rule, a node applying `p` applies
`p`; at the factored production the children at the first `kept S` references to `S` are read from
the old references, and the rest from the references of the node at the fresh rule. At the fresh
rule, the node reads to the family of its children. -/
noncomputable def forget : ∀ {x : Option V}, f.graph.Derivation x → f.ForgetTarget x
  | none, .node _ ch => fun S j => forget (ch (some S) j)
  | some R, .node p ch => .node p fun S j =>
      if h : f.IsFactored R p then
        if hj : j.val < f.kept S then
          forget (ch (some S) ⟨j.val, lt_of_lt_of_eq hj (f.graph_mult_factored_of h S).symm⟩)
        else
          forget (ch none ⟨0, lt_of_lt_of_eq Nat.one_pos (f.graph_mult_factored_none_of h).symm⟩) S
            ⟨j.val - f.kept S, by
              have hj' := lt_of_lt_of_eq j.isLt (f.mult_eq_of_isFactored h S)
              have hsum := f.kept_add_moved S
              omega⟩
      else
        forget (ch (some S) ⟨j.val, lt_of_lt_of_eq j.isLt (f.graph_mult_some_some_of_not h S).symm⟩)

/-- The tree map back at a node of the fresh rule: the family of its children. -/
@[simp]
theorem forget_node_none (u : f.graph.Production none)
    (ch : ∀ S : Option V, Fin (f.graph.mult none u S) → f.graph.Derivation S) (S : V)
    (j : Fin (f.moved S)) :
    (f.forget (.node u ch : f.graph.Derivation none) : ∀ S : V, Fin (f.moved S) →
      G.Derivation S) S j = f.forget (ch (some S) j) := rfl

/-! ### The factoring as a structure change -/

/-- The **factoring as a structure change** from `G` at start `s` to the factored skeleton at
`some s`: every old rule is its own origin and the fresh rule has none; an old production carries
the charge under `γ` of the production it comes from, and the fresh one takes `c`; the shares are
the supplied `shares`; the tree map is `embed`; the warm start at the fresh rule is `start`. -/
noncomputable def change (s : V) (γ : G.ProdFun) (c : ℝ)
    (shares : f.graph.ProdFun) (start : ℝ) : StructureChange G s f.graph (some s) where
  origin := id
  charge := f.carriedCharge γ c
  shares := shares
  treeMap := f.embed
  newRuleStart := fun _ => start

section Change

variable (s : V) (γ : G.ProdFun) (c : ℝ)
  (shares : f.graph.ProdFun) (start : ℝ)

/-- Every rule of the factored skeleton has itself as origin (the fresh rule `none` has none). -/
@[simp]
theorem change_origin (x : Option V) : (f.change s γ c shares start).origin x = x := rfl

/-- The charge of the factoring is the carried charge. -/
@[simp]
theorem change_charge :
    (f.change s γ c shares start).charge = f.carriedCharge γ c := rfl

/-- The shares of the factoring are the supplied shares. -/
@[simp]
theorem change_shares : (f.change s γ c shares start).shares = shares := rfl

/-- The tree map of the factoring is `embed`. -/
@[simp]
theorem change_treeMap : (f.change s γ c shares start).treeMap = f.embed := rfl

/-- The warm start of the factoring at an old rule is the old state's value. -/
@[simp]
theorem warmStart_change_some (x : V → ℝ) (R : V) :
    (f.change s γ c shares start).warmStart x (some R) = x R := rfl

/-- The warm start of the factoring at the fresh rule is the supplied start value. -/
@[simp]
theorem warmStart_change_none (x : V → ℝ) :
    (f.change s γ c shares start).warmStart x none = start := rfl

end Change

/-- An old production that references the fresh rule in the factored skeleton is the factored
production. -/
theorem isFactored_of_mult_none_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring) {R : V} {p : G.Production
        R}
    (h : f.graph.mult (Option.some R) (f.oldProduction p) Option.none ≠ (0 : ℕ)) : f.IsFactored R p
        := by
  by_contra hf
  exact h (f.graph_mult_some_none_of_not hf)

/-- The factored skeleton is productive when `G` is. -/
theorem graph_productive {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (f : G.Factoring) (hG : G.Productive) : f.graph.Productive := by
  have fresh : (∀ S, f.moved S ≠ 0 → f.graph.IsProductive (some S)) →
      f.graph.IsProductive none := fun h =>
    .step f.freshProduction fun
      | none, hY => absurd (f.graph_mult_none_none _) hY
      | some S, hY => h S hY
  have key : ∀ R, G.IsProductive R → f.graph.IsProductive (some R) := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      refine .step (f.oldProduction p) fun
        | some S, hX => ih S fun h0 => hX (Nat.eq_zero_of_le_zero
            (h0 ▸ f.graph_mult_some_some_le R p S))
        | none, hX => fresh fun S hS => ih S ?_
      rw [f.mult_eq_of_isFactored (f.isFactored_of_mult_none_ne_zero hX), ← f.kept_add_moved S]
      omega
  intro X
  cases X with
  | none => exact fresh fun S _ => key S (hG S)
  | some R => exact key R (hG R)

/-- **Reachability lifts to the factored skeleton**: every rule reachable from a rule `S` in `G` is
reachable, as an old rule, from `some S`. A step through the factored production that follows a
moved reference goes through the fresh rule. -/
theorem reach_graph_some {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (f : G.Factoring) {S T : V} (hT : G.Reach S T) :
    f.graph.Reach (some S) (some T) := by
  induction hT with
  | refl => exact CountFlow.UsedReaches.refl
  | @step U T _ q _ hm ih =>
    by_cases hq : f.IsFactored U q
    · by_cases hk : f.kept T = 0
      · have hmv : f.moved T ≠ 0 := by
          have h1 := f.kept_add_moved T
          rw [← f.mult_eq_of_isFactored hq] at h1
          omega
        have hnone : f.graph.Reach (some S) none :=
          CountFlow.UsedReaches.step ih (f.oldProduction q) trivial (by
            rw [f.graph_mult_factored_none_of hq]
            exact one_ne_zero)
        exact CountFlow.UsedReaches.step hnone f.freshProduction trivial hmv
      · refine CountFlow.UsedReaches.step ih (f.oldProduction q) trivial ?_
        rwa [f.graph_mult_factored_of hq]
    · refine CountFlow.UsedReaches.step ih (f.oldProduction q) trivial ?_
      rwa [f.graph_mult_some_some_of_not hq]

/-- From an old rule that does not reach the factored rule in `G`, every rule reachable in the
factored skeleton is an old rule reachable in `G`. -/
theorem exists_reach_of_reach_graph {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (f : G.Factoring) {S : V}
    (hS : ¬G.Reach S f.rule) {X : Option V} (hX : f.graph.Reach (Option.some S) X) : ∃ T, G.Reach S
    T ∧ X = Option.some T := by
  induction hX with
  | refl => exact ⟨S, CountFlow.UsedReaches.refl, rfl⟩
  | @step Y Z _ q _ hm ih =>
    obtain ⟨T, hT, rfl⟩ := ih
    have hnf : ¬ f.IsFactored T q := fun h =>
      hS ((show T = f.rule from congrArg Sigma.fst h) ▸ hT)
    cases Z with
    | none => exact absurd (f.graph_mult_some_none_of_not (p := q) hnf) hm
    | some U =>
      refine ⟨U, CountFlow.UsedReaches.step hT q trivial ?_, rfl⟩
      rwa [← f.graph_mult_some_some_of_not (p := q) hnf]

/-- The fresh production of the factored skeleton carries zero surcharge. -/
theorem graph_cost_none {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (f : G.Factoring) (u : f.graph.Production Option.none) : f.graph.cost Option.none u = (0 :
        ℝ) :=
    rfl

/-- An old production keeps its surcharge in the factored skeleton. -/
theorem graph_cost_some {R : V} (p : G.Production R) : f.graph.cost (some R) (f.oldProduction p)
    = G.cost R p :=
  rfl

/-- **The factored production has `1 + Σ kept` references**: its kept references and one reference
to the fresh rule. -/
theorem sum_graph_mult_factored :
    ∑ S, f.graph.mult (some f.rule) (f.oldProduction f.prod) S = 1 + ∑ S, f.kept S := by
  rw [Fintype.sum_option, f.graph_mult_factored_none]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun S _ => f.graph_mult_factored_some S)

/-- **The fresh production has exactly the moved references.** -/
theorem sum_graph_mult_none (u : f.graph.Production none) :
    ∑ S, f.graph.mult none u S = ∑ S, f.moved S := by
  rw [Fintype.sum_option, f.graph_mult_none_none, zero_add]
  exact Finset.sum_congr rfl fun S _ => f.graph_mult_none_some u S

/-- The kept and the moved references add up to the references of the factored production. -/
theorem sum_kept_add_sum_moved :
    ∑ S, f.kept S + ∑ S, f.moved S = ∑ S, G.mult f.rule f.prod S := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => f.kept_add_moved S

/-- **The factored production keeps the reference count it has in `G` if and only if exactly one
reference is moved.** -/
theorem sum_graph_mult_factored_eq_iff :
    ∑ S, f.graph.mult (some f.rule) (f.oldProduction f.prod) S = ∑ S, G.mult f.rule f.prod S ↔
      ∑ S, f.moved S = 1 := by
  rw [f.sum_graph_mult_factored, ← f.sum_kept_add_sum_moved]
  omega

/-- When exactly one reference is moved, the factored production keeps the reference count it has in
`G`. -/
theorem sum_graph_mult_factored_eq_of_sum_moved_eq_one (h : ∑ S, f.moved S = 1) :
    ∑ S, f.graph.mult (some f.rule) (f.oldProduction f.prod) S = ∑ S, G.mult f.rule f.prod S :=
  f.sum_graph_mult_factored_eq_iff.mpr h

end Factoring

end Skeleton

end PricedGrammars
