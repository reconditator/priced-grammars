/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.CarriedTriple
import Mathlib.Algebra.Order.Ring.Star

/-!
# Gathering productions of a rule under a fresh rule

A *grouping* of a rule `R` by a set `K` of at least two of its productions adds a fresh rule `X`
whose productions are copies of the members of `K` (same references, same surcharge), replaces the
members of `K` at `R` by one production `R → ⟨X⟩` (one reference to `X`, zero surcharge), and
changes nothing else. On a derivation, every node applying a member `x ∈ K` becomes a node applying
`R → ⟨X⟩` whose one child applies the copy of `x`.

## Main definitions

* `Skeleton.Grouping G` — a rule and a set of at least two of its productions.
* `Grouping.IsGrouped` — a production is a member of the grouped set.
* `Grouping.graph` — the grouped skeleton on `Option V`, the fresh rule being `none`;
  `Grouping.copyProduction`, `Grouping.keptProduction`, `Grouping.groupProduction` — its
  productions.
* `Grouping.embed` — the tree map from derivations of `G` to derivations of the grouped skeleton;
  `Grouping.forget` — the tree map back (at the fresh rule, a derivation of `G` from the grouped
  rule).
* `Grouping.useCount` — the number of nodes of a derivation applying a grouped production.
* `Grouping.keptEquiv` — at a rule other than the grouped rule, the productions of `G` and of the
  grouped skeleton correspond one to one.
* `Grouping.prodOrigin` — the production correspondence: a copy
  comes from the member it copies, a kept production from itself, `R → ⟨X⟩` is new.
* `Grouping.change` — the grouping as a structure change, at a supplied charge and shares.
* `Grouping.groupedMass`, `Grouping.carriedLaw` — the law of `G` carried along the tree map: at the
  grouped rule the old row with the grouped mass on `R → ⟨X⟩`, at the fresh rule the old row of the
  members conditioned on the grouped set.

## Main results

* `Grouping.graph_n_none`, `Grouping.graph_n_rule`, `Grouping.graph_n_some_of_ne` — the fresh rule
  has `|K|` productions, the grouped rule `n − |K| + 1`, every other rule keeps its count.
* `Grouping.forget_embed`, `Grouping.embed_forget`, `Grouping.embed_bijective` — the tree map is a
  bijection at every old rule, with inverse `forget`.
* `Grouping.nodeCount_embed` — the image has one more node per use of a grouped production;
  `Grouping.useCount_eq_sum_prodCount` — that number is the sum of the uses of the members.
* `Grouping.graph_isPreconditioned`, `Grouping.graph_productive`,
  `Grouping.graph_isAdmissibleGrammar` — the grouped skeleton of an admissible grammar is
  preconditioned and productive, and admissible at every family holding the skeleton
  ticket.
* `Grouping.sum_carriedLaw_some`, `Grouping.sum_carriedLaw_none`, `Grouping.isProperLaw_carriedLaw`
  — the carried rows keep the old row totals; when the grouped mass is nonzero, the fresh row sums
  to one and the carried law of a proper law is a proper law.

## Modeling decisions

* **Fresh rule `none`.** The grouped skeleton lives on `Option V`, as the factored skeleton does.
  A production of the fresh rule is a member of the grouped set, read as a production of `G`
  (`Σ R, G.Production R`); a production of `some R` is a production of `R` outside the grouped set,
  or
  the one production `R → ⟨X⟩`, present exactly when `R` is the grouped rule.
* **A direct construction.** The grouping is built in one step, not as a composite of duplicating
  a rule, adding a production and masking; the production correspondence is given directly.
* **Production data.** A copy keeps the references and surcharge of its member; `R → ⟨X⟩` has one
  reference, to the fresh rule, and surcharge `0`.
* **No charge is copied.** The change takes the charge of the grouped skeleton as supplied (the
  family's own charge on it) and supplied shares.
* **Pricing coordinates.** `carriedLaw` is a target law, named so that a statement can ask which
  share vector prices it; the object installed on the grouped skeleton is the share vector the chart
  reads off that law at the new charge (`Skeleton.chartInv`), never these rows.

## Junk values

* `carriedLaw` at the fresh rule is `0` when the grouped mass is `0` (division by zero).

## Scope

Objects, the bijection of derivations, the node count, admissibility of the grouped skeleton and the
row sums of the carried law. Nothing here proves that the carried law is the pricing of the grouped
skeleton at some share vector (that needs its subcriticality), computes any base or export, or
states that inlining the fresh rule returns `G`.

## Tags

structure change, grouping, fresh rule, tree map, bijection, node count, production
correspondence, carried law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] (G : Skeleton V)

/-- A **grouping** of `G`: a rule `rule` and a set `members` of at least two of its productions,
to be gathered under a fresh rule. -/
structure Grouping where
  /-- The rule whose productions are grouped. -/
  rule : V
  /-- The grouped productions. -/
  members : Finset (G.Production rule)
  /-- At least two productions are grouped. -/
  two_le_card : 2 ≤ members.card

namespace Grouping

variable {G} (g : G.Grouping)

/-- The grouped productions as productions of `G` tagged with their rule. -/
def memberSet : Finset (Σ R, G.Production R) := g.members.map (Function.Embedding.sigmaMk g.rule)

/-- A production `q` of `R` **is grouped** when `⟨R, q⟩` is a grouped production. -/
def IsGrouped (R : V) (q : G.Production R) : Prop := (⟨R, q⟩ : Σ R, G.Production R) ∈ g.memberSet

/-- A production of the grouped rule is grouped exactly when it is a member. -/
theorem isGrouped_rule_iff (q : G.Production g.rule) : g.IsGrouped g.rule q ↔ q ∈ g.members := by
  simp [IsGrouped, memberSet]

/-- A grouped production belongs to the grouped rule. -/
theorem rule_eq_of_mem {e : Σ R, G.Production R} (h : e ∈ g.memberSet) : e.1 = g.rule := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 h
  rfl

/-- The grouped rule has at least two productions. -/
theorem two_le_n_rule : 2 ≤ G.n g.rule :=
  g.two_le_card.trans (Finset.card_le_univ _)

/-! ### The grouped skeleton -/

open Classical in
/-- The **grouped skeleton** on `Option V`. The fresh rule `none` has one production per grouped
production (its copy), with the references (to old rules) and the surcharge of the member. The rule
`some R` has the productions of `R` outside the grouped set, with their references and surcharges,
and, when `R` is the grouped rule, one more production `R → ⟨X⟩`, which references the fresh rule
once and has surcharge `0`. -/
noncomputable def graph : Skeleton (Option V) where
  Production
    | none => {e : Σ R, G.Production R // e ∈ g.memberSet}
    | some R => {q : G.Production R // ¬ g.IsGrouped R q} ⊕ {_u : Unit // R = g.rule}
  eFin
    | none => inferInstance
    | some _ => inferInstance
  nonempty := fun
    | none => by
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) g.two_le_card)
      exact ⟨⟨⟨g.rule, q⟩, Finset.mem_map_of_mem _ hq⟩⟩
    | some R => by
      by_cases h : R = g.rule
      · exact ⟨Sum.inr ⟨(), h⟩⟩
      · exact ⟨Sum.inl ⟨Classical.arbitrary _, fun hg => h (Grouping.rule_eq_of_mem g hg)⟩⟩
  mult
    | none, _, none => 0
    | none, e, some S => G.mult e.1.1 e.1.2 S
    | some _, .inl _, none => 0
    | some R, .inl q, some S => G.mult R q.1 S
    | some _, .inr _, none => 1
    | some _, .inr _, some _ => 0
  cost
    | none, e => G.cost e.1.1 e.1.2
    | some R, .inl q => G.cost R q.1
    | some _, .inr _ => 0
  cost_nonneg
    | none, e => G.cost_nonneg e.1.1 e.1.2
    | some R, .inl q => G.cost_nonneg R q.1
    | some _, .inr _ => le_rfl

/-- A production of `R` outside the grouped set, read as a production of `some R`. -/
def keptProduction {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) : g.graph.Production (some
    R) :=
  Sum.inl ⟨q, h⟩

/-- The copy of a grouped production, a production of the fresh rule. -/
def copyProduction {R : V} (q : G.Production R) (h : g.IsGrouped R q) : g.graph.Production none
    := ⟨⟨R, q⟩, h⟩

/-- The production `R → ⟨X⟩` to the fresh rule `X`, at a rule `R` equal to the grouped rule. -/
def groupProductionOf {R : V} (h : R = g.rule) : g.graph.Production (some R) := Sum.inr ⟨(), h⟩

/-- The production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X`. -/
def groupProduction : g.graph.Production (some g.rule) := g.groupProductionOf rfl

/-- A copy references an old rule as its member does. -/
@[simp]
theorem graph_mult_copy (e : g.graph.Production none) (S : V) :
    g.graph.mult none e (some S) = G.mult e.1.1 e.1.2 S := rfl

/-- A copy does not reference the fresh rule. -/
@[simp]
theorem graph_mult_copy_none (e : g.graph.Production none) : g.graph.mult none e none = 0 := rfl

/-- A kept production references an old rule as in `G`. -/
@[simp]
theorem graph_mult_kept {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) (S : V) :
    g.graph.mult (some R) (g.keptProduction q h) (some S) = G.mult R q S := rfl

/-- A kept production does not reference the fresh rule. -/
@[simp]
theorem graph_mult_kept_none {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    g.graph.mult (some R) (g.keptProduction q h) none = 0 := rfl

/-- The production `R → ⟨X⟩` of the grouped rule `R` references the fresh rule `X` once. -/
@[simp]
theorem graph_mult_groupProductionOf_none {R : V} (h : R = g.rule) :
    g.graph.mult (some R) (g.groupProductionOf h) none = 1 := rfl

/-- The production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X` references no old rule.
-/
@[simp]
theorem graph_mult_groupProductionOf_some {R : V} (h : R = g.rule) (S : V) :
    g.graph.mult (some R) (g.groupProductionOf h) (some S) = 0 := rfl

/-- A copy keeps the surcharge of its member. -/
@[simp]
theorem graph_cost_copy (e : g.graph.Production none) : g.graph.cost none e = G.cost e.1.1 e.1.2
    := rfl

/-- A kept production keeps its surcharge. -/
@[simp]
theorem graph_cost_kept {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    g.graph.cost (some R) (g.keptProduction q h) = G.cost R q := rfl

/-- The production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X` has surcharge `0`. -/
@[simp]
theorem graph_cost_groupProductionOf {R : V} (h : R = g.rule) :
    g.graph.cost (some R) (g.groupProductionOf h) = 0 := rfl

/-- The fresh rule has one production per grouped production. -/
theorem graph_n_none : g.graph.n none = g.members.card := by
  change Fintype.card {e : Σ R, G.Production R // e ∈ g.memberSet} = _
  rw [Fintype.card_coe, memberSet, Finset.card_map]

open Classical in
/-- A rule other than the grouped rule keeps its production count. -/
theorem graph_n_some_of_ne {R : V} (hR : R ≠ g.rule) : g.graph.n (some R) = G.n R := by
  change Fintype.card ({q : G.Production R // ¬ g.IsGrouped R q} ⊕ {_u : Unit // R = g.rule}) = _
  rw [Fintype.card_sum]
  have h1 : Fintype.card {_u : Unit // R = g.rule} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun u => hR u.2⟩
  have h2 : Fintype.card {q : G.Production R // ¬ g.IsGrouped R q} = G.n R := by
    refine Fintype.card_of_subtype _ fun q => ?_
    simp only [Finset.mem_univ, true_iff]
    intro hq
    exact hR (g.rule_eq_of_mem hq)
  rw [h1, h2, add_zero]

open Classical in
/-- The grouped rule loses its grouped productions and gains the production to the fresh rule:
`n' = n − |K| + 1`, with `K` the grouped set and `n`, `n'` the rule's production counts before and
after. -/
theorem graph_n_rule : g.graph.n (some g.rule) + g.members.card = G.n g.rule + 1 := by
  change Fintype.card ({q : G.Production g.rule // ¬ g.IsGrouped g.rule q} ⊕
    {_u : Unit // g.rule = g.rule}) + _ = _
  rw [Fintype.card_sum]
  have h1 : Fintype.card {_u : Unit // g.rule = g.rule} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨(), rfl⟩, fun _ => rfl⟩
  have h2 : Fintype.card {q : G.Production g.rule // ¬ g.IsGrouped g.rule q} =
      (Finset.univ.filter fun q => q ∉ g.members).card := by
    refine Fintype.card_of_subtype _ fun q => ?_
    simp [g.isGrouped_rule_iff]
  rw [h1, h2, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have h3 : (Finset.univ.filter fun q => q ∈ g.members) = g.members := by
    ext q; simp
  rw [h3]
  have h4 : g.members.card ≤ G.n g.rule := Finset.card_le_univ _
  change Fintype.card (G.Production g.rule) - _ + 1 + _ = Fintype.card (G.Production g.rule) + 1
  change g.members.card ≤ Fintype.card (G.Production g.rule) at h4
  omega



/-! ### Tree maps -/

open Classical in
/-- The **tree map** of the grouping: a derivation of `G` from `R`, read in the grouped skeleton
from `some R`. A node applying a production outside the grouped set applies it; a node applying a
grouped production `x` becomes a node applying the production `R → ⟨X⟩` to the fresh rule `X`, whose
one child applies the copy of `x` over the images of the children. -/
noncomputable def embed : ∀ {R : V}, G.Derivation R → g.graph.Derivation (some R)
  | R, .node q ch =>
      if h : g.IsGrouped R q then
        .node (g.groupProductionOf (g.rule_eq_of_mem h)) fun
          | none => fun _ => .node (g.copyProduction q h) fun
              | none => fun k => k.elim0
              | some S => fun k => embed (ch S k)
          | some _ => fun k => k.elim0
      else
        .node (g.keptProduction q h) fun
          | none => fun k => k.elim0
          | some S => fun k => embed (ch S k)

/-- What a derivation of the grouped skeleton reads back to: at an old rule `some R` a derivation
of `G` from `R`; at the fresh rule a derivation of `G` from the grouped rule. -/
def ForgetTarget : Option V → Type _
  | none => G.Derivation g.rule
  | some R => G.Derivation R

/-- The **tree map back**, forgetting the fresh rule `X`: a node applying a kept production applies
it; a node applying `R → ⟨X⟩` reads back to what its child reads back to; a node of the fresh rule
applying the copy of `x` applies `x`. -/
noncomputable def forget : ∀ {x : Option V}, g.graph.Derivation x → g.ForgetTarget x
  | none, .node e ch =>
      (g.rule_eq_of_mem e.2 ▸ (.node e.1.2 fun S k => forget (ch (some S) k) :
        G.Derivation e.1.1) : G.Derivation g.rule)
  | some _, .node (.inl q) ch => (.node q.1 fun S k => forget (ch (some S) k) : G.Derivation _)
  | some _, .node (.inr u) ch =>
      (u.2 ▸ (forget (ch none ⟨0, Nat.one_pos⟩) : G.Derivation g.rule) : G.Derivation _)

/-- **Forgetting after the tree map is the identity**: `forget (embed τ) = τ` for every derivation
`τ` of `G`. -/
theorem forget_embed : ∀ {R : V} (τ : G.Derivation R), g.forget (g.embed τ) = τ := by
  intro R τ
  induction τ with
  | @node R q ch ih =>
    classical
    by_cases h : g.IsGrouped R q
    · simp only [embed, dif_pos h]
      have hR : R = g.rule := g.rule_eq_of_mem h
      subst hR
      simp only [forget, ForgetTarget, copyProduction, groupProductionOf]
      exact congrArg (Derivation.node q) (funext fun S => funext fun k => ih S k)
    · simp only [embed, dif_neg h]
      change Derivation.node q (fun S k => g.forget (g.embed (ch S k))) = _
      simp only [ih]

/-- The tree map at a node applying a grouped production. -/
theorem embed_node_of_isGrouped {R : V} (q : G.Production R) (h : g.IsGrouped R q)
    (ch : ∀ S, Fin (G.mult R q S) → G.Derivation S) :
    g.embed (.node q ch) = .node (g.groupProductionOf (g.rule_eq_of_mem h)) fun
      | none => fun _ => .node (g.copyProduction q h) fun
          | none => fun k => k.elim0
          | some S => fun k => g.embed (ch S k)
      | some _ => fun k => k.elim0 := by
  classical
  rw [embed, dif_pos h]

/-- The tree map at a node applying a production outside the grouped set. -/
theorem embed_node_of_not_isGrouped {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q)
    (ch : ∀ S, Fin (G.mult R q S) → G.Derivation S) :
    g.embed (.node q ch) = .node (g.keptProduction q h) fun
      | none => fun k => k.elim0
      | some S => fun k => g.embed (ch S k) := by
  classical
  rw [embed, dif_neg h]

/-- The two tree maps are inverse on the grouped skeleton, stated at every rule: at an old rule
the tree map undoes the tree map back; at the fresh rule, the tree map of what a derivation reads
back to is the node of `R → ⟨X⟩` over that derivation. -/
theorem embed_forget_gen : ∀ {x : Option V} (σ : g.graph.Derivation x),
    match x, σ with
    | some _, σ => g.embed (g.forget σ) = σ
    | none, σ => g.embed (g.forget σ : G.Derivation g.rule) = .node g.groupProduction fun
        | none => fun _ => σ
        | some _ => fun k => k.elim0 := by
  intro x σ
  induction σ with
  | @node x u ch ih =>
    cases x with
    | none =>
      obtain ⟨⟨R, q⟩, hq⟩ := u
      have hR : R = g.rule := g.rule_eq_of_mem hq
      subst hR
      refine Eq.trans (g.embed_node_of_isGrouped q hq fun S k => g.forget (ch (some S) k)) ?_
      congr 1
      funext y k
      cases y with
      | none =>
        refine congrArg (Derivation.node (g.copyProduction q hq)) (funext fun z => funext fun j
            => ?_)
        cases z with
        | none => exact j.elim0
        | some S => exact ih (some S) j
      | some S => exact k.elim0
    | some R =>
      rcases u with q | ⟨⟨⟩, hR⟩
      · refine Eq.trans
          (g.embed_node_of_not_isGrouped q.1 q.2 fun S k => g.forget (ch (some S) k)) ?_
        congr 1
        funext y k
        cases y with
        | none => exact k.elim0
        | some S => exact ih (some S) k
      · subst hR
        have h0 := ih none ⟨0, Nat.one_pos⟩
        change g.embed (g.forget (ch none ⟨0, Nat.one_pos⟩) : G.Derivation g.rule) = _
        rw [h0]
        congr 1
        funext y k
        cases y with
        | none =>
          have : Subsingleton (Fin (g.graph.mult (some g.rule) g.groupProduction none)) :=
            (inferInstance : Subsingleton (Fin 1))
          rw [Subsingleton.elim k ⟨0, Nat.one_pos⟩]
          rfl
        | some S => exact k.elim0

/-- **The tree map after forgetting is the identity** at every old rule. -/
theorem embed_forget {R : V} (σ : g.graph.Derivation (some R)) : g.embed (g.forget σ) = σ :=
  g.embed_forget_gen σ

/-- **The tree map is a bijection** from the derivations of `G` from `R` onto those of the grouped
skeleton from `some R`. -/
theorem embed_bijective (R : V) : Function.Bijective (g.embed (R := R)) :=
  ⟨fun a b hab => by
      have h := congrArg g.forget hab
      rwa [forget_embed, forget_embed] at h,
    fun σ => ⟨g.forget σ, g.embed_forget σ⟩⟩

/-! ### The node count -/

open Classical in
/-- The **number of uses of a grouped production** in a derivation of `G`: the number of its nodes
applying a member of the grouped set. -/
noncomputable def useCount : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node q ch => (if g.IsGrouped R q then 1 else 0) + ∑ S, ∑ i, useCount (ch S i)

open Classical in
/-- The number of uses at a node. -/
theorem useCount_node {R : V} (q : G.Production R) (ch : ∀ S, Fin (G.mult R q S) → G.Derivation S) :
    g.useCount (.node q ch) = (if g.IsGrouped R q then 1 else 0) + ∑ S, ∑ i, g.useCount (ch S i) :=
  rfl

/-- A sum over a type of references with one element. -/
private theorem sum_fin_of_eq_one {n : ℕ} (φ : Fin n → ℕ) (hn : n = 1) :
    ∑ k, φ k = φ ⟨0, hn ▸ Nat.one_pos⟩ := by
  subst hn
  rw [Fin.sum_univ_one]
  rfl

/-- A sum over an empty type of references. -/
private theorem sum_fin_of_eq_zero {n : ℕ} (φ : Fin n → ℕ) (hn : n = 0) : ∑ k, φ k = 0 := by
  subst hn
  rfl

/-- **One node per use of a grouped production**: the tree map adds to a derivation exactly one
node, applying the production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X`, for every
node applying a grouped production. -/
theorem nodeCount_embed : ∀ {R : V} (τ : G.Derivation R),
    DerivationLaw.nodeCount (g.embed τ) = DerivationLaw.nodeCount τ + g.useCount τ := by
  intro R τ
  induction τ with
  | @node R q ch ih =>
    classical
    rw [DerivationLaw.nodeCount_node_sum, useCount_node]
    by_cases h : g.IsGrouped R q
    · rw [g.embed_node_of_isGrouped q h, DerivationLaw.nodeCount_node_sum, Fintype.sum_option,
        sum_fin_of_eq_one _ (g.graph_mult_groupProductionOf_none _),
            DerivationLaw.nodeCount_node_sum,
        Fintype.sum_option, sum_fin_of_eq_zero _ (g.graph_mult_copy_none _), if_pos h]
      have hs' : ∀ S : V, ∑ k : Fin (g.graph.mult (some R)
          (g.groupProductionOf (g.rule_eq_of_mem h)) (some S)), DerivationLaw.nodeCount
            ((fun k : Fin 0 => (k.elim0 : g.graph.Derivation (some S))) k) = 0 :=
        fun S => sum_fin_of_eq_zero _ rfl
      simp only [hs']
      change 1 + (1 + (0 + ∑ S : V, ∑ k : Fin (G.mult R q S),
        DerivationLaw.nodeCount (g.embed (ch S k))) + ∑ S : V, 0) = _
      simp only [ih, Finset.sum_add_distrib, Finset.sum_const_zero]
      ring
    · rw [g.embed_node_of_not_isGrouped q h, DerivationLaw.nodeCount_node_sum, Fintype.sum_option,
        sum_fin_of_eq_zero _ (g.graph_mult_kept_none q h), if_neg h]
      change 1 + (0 + ∑ S : V, ∑ k : Fin (G.mult R q S), DerivationLaw.nodeCount (g.embed (ch S k)))
          = _
      simp only [ih, Finset.sum_add_distrib]
      ring

open Classical in
/-- The number of uses of a grouped production is the sum over the members of the number of uses
of each. -/
theorem useCount_eq_sum_prodCount : ∀ {R : V} (τ : G.Derivation R),
    g.useCount τ = ∑ k ∈ g.members, ResidualLedger.prodCount G k τ := by
  intro R τ
  induction τ with
  | @node R q ch ih =>
    rw [useCount_node]
    simp only [ResidualLedger.prodCount, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_boole]
      by_cases h : g.IsGrouped R q
      · rw [if_pos h]
        have hR : R = g.rule := g.rule_eq_of_mem h
        subst hR
        have hq : q ∈ g.members := (g.isGrouped_rule_iff q).1 h
        rw [Nat.cast_id, eq_comm, Finset.card_eq_one]
        refine ⟨q, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_singleton, Sigma.mk.injEq, heq_eq_eq, true_and]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨hq, rfl⟩
      · rw [if_neg h]
        symm
        rw [Nat.cast_id, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hRk
        apply h
        rw [IsGrouped, hRk]
        exact Finset.mem_map_of_mem _ hk
    · rw [Finset.sum_comm, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i

/-! ### Admissibility -/

/-- **Reachability lifts to the grouped skeleton**: every rule reachable from `S` in `G` is
reachable, as an old rule, from `some S`; a step through a grouped production goes through the
fresh rule. -/
theorem reach_graph_some {S T : V} (hT : G.Reach S T) : g.graph.Reach (some S) (some T) := by
  induction hT with
  | refl => exact CountFlow.UsedReaches.refl
  | @step U T _ q _ hm ih =>
    by_cases hq : g.IsGrouped U q
    · have hU : U = g.rule := g.rule_eq_of_mem hq
      have hnone : g.graph.Reach (some S) none :=
        CountFlow.UsedReaches.step ih (g.groupProductionOf hU) trivial (by
          rw [g.graph_mult_groupProductionOf_none]
          exact one_ne_zero)
      exact CountFlow.UsedReaches.step hnone (g.copyProduction q hq) trivial hm
    · exact CountFlow.UsedReaches.step ih (g.keptProduction q hq) trivial hm

/-- The fresh rule is reachable from `some S` when the grouped rule is reachable from `S`. -/
theorem reach_graph_none {S : V} (hS : G.Reach S g.rule) : g.graph.Reach (some S) none :=
  CountFlow.UsedReaches.step (g.reach_graph_some hS) g.groupProduction trivial (by
    rw [groupProduction, g.graph_mult_groupProductionOf_none]
    exact one_ne_zero)

/-- **The grouped skeleton is preconditioned** at `some s` when `G` is preconditioned at `s`. -/
theorem graph_isPreconditioned {s : V} (h : G.IsPreconditioned s) :
    g.graph.IsPreconditioned (some s)
  | none => g.reach_graph_none (h g.rule)
  | some T => g.reach_graph_some (h T)

/-- **The grouped skeleton is productive** when `G` is. -/
theorem graph_productive (hG : G.Productive) : g.graph.Productive := by
  have copy : ∀ e : g.graph.Production none, (∀ S, G.mult e.1.1 e.1.2 S ≠ 0 →
      g.graph.IsProductive (some S)) → g.graph.IsProductive none := fun e he =>
    .step e fun
      | none, hY => absurd (g.graph_mult_copy_none e) hY
      | some S, hY => he S hY
  have key : ∀ R, G.IsProductive R → g.graph.IsProductive (some R) := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      by_cases hq : g.IsGrouped R p
      · exact .step (g.groupProductionOf (g.rule_eq_of_mem hq)) fun
          | none, _ => copy (g.copyProduction p hq) ih
          | some S, hY => absurd (g.graph_mult_groupProductionOf_some _ S) hY
      · exact .step (g.keptProduction p hq) fun
          | none, hY => absurd (g.graph_mult_kept_none p hq) hY
          | some S, hY => ih S hY
  intro X
  cases X with
  | none =>
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos g.two_le_card)
    exact copy ⟨⟨g.rule, k⟩, Finset.mem_map_of_mem _ hk⟩ fun S _ => key S (hG S)
  | some R => exact key R (hG R)

/-- **The grouped skeleton of an admissible grammar is admissible at every family with the
skeleton ticket**: it is preconditioned at `some s` and productive, and every family on
every type of rules holding the skeleton ticket charges it as an admissible grammar. -/
theorem graph_isAdmissibleGrammar [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) :
    (g.graph.IsPreconditioned (some s) ∧ g.graph.Productive) ∧
    ∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
      g.graph.IsAdmissibleGrammar (some s) ((𝓕.family (Option V)).charge g.graph) :=
  ⟨⟨g.graph_isPreconditioned hadm.preconditioned,
      g.graph_productive hadm.productive⟩,
    fun _ h𝓕 => (h𝓕 (Option V)).isAdmissibleGrammar
      (g.graph_isPreconditioned hadm.preconditioned) (g.graph_productive hadm.productive)⟩

/-! ### The production correspondence -/

open Classical in
/-- The **origin of a production** of the grouped skeleton: a copy comes from the member it copies,
a kept production from itself, and the production `R → ⟨X⟩` of the grouped rule `R` to the fresh
rule `X` has none. -/
noncomputable def prodOrigin : GrammarCoarsening.Prods g.graph → Option (GrammarCoarsening.Prods G)
  | ⟨none, e⟩ => some e.1
  | ⟨some R, .inl q⟩ => some ⟨R, q.1⟩
  | ⟨some _, .inr _⟩ => none

/-- The origin of a copy is its member. -/
@[simp]
theorem prodOrigin_copy (e : g.graph.Production none) : g.prodOrigin ⟨none, e⟩ = some e.1 := rfl

/-- The origin of a kept production is itself. -/
@[simp]
theorem prodOrigin_kept {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    g.prodOrigin ⟨some R, g.keptProduction q h⟩ = some ⟨R, q⟩ := rfl

/-- The production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X` has no origin. -/
@[simp]
theorem prodOrigin_groupProductionOf {R : V} (h : R = g.rule) :
    g.prodOrigin ⟨some R, g.groupProductionOf h⟩ = none := rfl

/-! ### The grouping as a structure change -/

/-- The **grouping as a structure change** from `G` at start `s` to the grouped skeleton at
`some s`: every old rule is its own origin and the fresh rule has none; the charge and the shares
are supplied (the charge a family puts on the grouped skeleton, and shares on it); the tree map is
`embed`; the warm start at the fresh rule is `start`. -/
noncomputable def change (s : V) (charge shares : g.graph.ProdFun) (start : ℝ) :
    StructureChange G s g.graph (some s) where
  origin := id
  charge := charge
  shares := shares
  treeMap := g.embed
  newRuleStart := fun _ => start

section Change

variable (s : V) (charge shares : g.graph.ProdFun) (start : ℝ)

/-- Every rule of the grouped skeleton has itself as origin (the fresh rule `none` has none). -/
@[simp]
theorem change_origin (x : Option V) : (g.change s charge shares start).origin x = x := rfl

/-- The charge of the grouping is the supplied charge. -/
@[simp]
theorem change_charge : (g.change s charge shares start).charge = charge := rfl

/-- The shares of the grouping are the supplied shares. -/
@[simp]
theorem change_shares : (g.change s charge shares start).shares = shares := rfl

/-- The tree map of the grouping is `embed`. -/
@[simp]
theorem change_treeMap : (g.change s charge shares start).treeMap = g.embed := rfl

/-- The warm start of the grouping at an old rule is the old state's value at that rule. -/
@[simp]
theorem warmStart_change_some (x : V → ℝ) (R : V) :
    (g.change s charge shares start).warmStart x (some R) = x R := rfl

/-- The warm start of the grouping at the fresh rule is the supplied start value. -/
@[simp]
theorem warmStart_change_none (x : V → ℝ) :
    (g.change s charge shares start).warmStart x none = start := rfl

end Change

/-! ### The carried law -/

/-- The **grouped mass** of a production function `Q` of `G`: its total over the set `K` of grouped
productions of the grouped rule `R`, `Q(K | R)` when `Q` is a law. -/
noncomputable def groupedMass (Q : G.ProdFun) : ℝ := ∑ k ∈ g.members, Q g.rule k

/-- The **law carried along the tree map**, a target law on the grouped skeleton: at an old rule the
row of `Q` on the kept productions and, at the grouped rule `R`, the mass `Q(K | R)` of the grouped
set `K` on the production `R → ⟨X⟩` to the fresh rule `X`; at the fresh rule the row of `Q` on the
members divided by the grouped mass, `Q(x | R) / Q(K | R)`. It is named so that a statement can ask
at which share vector the grouped skeleton is priced to it; the object installed on the grouped
skeleton is that share vector, the chart's read-off of this law at the charge of the grouped
skeleton (`Skeleton.chartInv`), never these rows. JUNK VALUE: `0` at the fresh rule when the grouped
mass is `0`. -/
noncomputable def carriedLaw (Q : G.ProdFun) : g.graph.ProdFun
  | none, e => Q e.1.1 e.1.2 / g.groupedMass Q
  | some R, .inl q => Q R q.1
  | some _, .inr _ => g.groupedMass Q

/-- The carried law at a copy. -/
@[simp]
theorem carriedLaw_copy (Q : G.ProdFun) (e : g.graph.Production none) :
    g.carriedLaw Q none e = Q e.1.1 e.1.2 / g.groupedMass Q := rfl

/-- The carried law at a kept production. -/
@[simp]
theorem carriedLaw_kept (Q : G.ProdFun) {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    g.carriedLaw Q (some R) (g.keptProduction q h) = Q R q := rfl

/-- The carried law at the production `R → ⟨X⟩` of the grouped rule `R` to the fresh rule `X` is the
grouped mass. -/
@[simp]
theorem carriedLaw_groupProductionOf (Q : G.ProdFun) {R : V} (h : R = g.rule) :
    g.carriedLaw Q (some R) (g.groupProductionOf h) = g.groupedMass Q := rfl

open Classical in
/-- The grouped mass is the total of `Q` over the grouped productions of the grouped rule. -/
theorem groupedMass_eq_sum_filter (Q : G.ProdFun) :
    g.groupedMass Q = ∑ q ∈ Finset.univ.filter (fun q => g.IsGrouped g.rule q), Q g.rule q := by
  unfold groupedMass
  congr 1
  ext q
  simp [g.isGrouped_rule_iff]

/-- **The carried row at an old rule has the total of the old row.** -/
theorem sum_carriedLaw_some (Q : G.ProdFun) (R : V) :
    ∑ p : g.graph.Production (some R), g.carriedLaw Q (some R) p = ∑ q : G.Production R, Q R q := by
  classical
  rw [show ∑ p : g.graph.Production (some R), g.carriedLaw Q (some R) p =
      ∑ q : {q : G.Production R // ¬ g.IsGrouped R q}, g.carriedLaw Q (some R) (Sum.inl q) +
        ∑ u : {_u : Unit // R = g.rule}, g.carriedLaw Q (some R) (Sum.inr u) from
    Fintype.sum_sum_type _]
  have hkept : ∑ q : {q : G.Production R // ¬ g.IsGrouped R q}, g.carriedLaw Q (some R) (Sum.inl q)
      =
      ∑ q ∈ Finset.univ.filter (fun q => ¬ g.IsGrouped R q), Q R q :=
    (Finset.sum_subtype _ (fun q => by simp) (fun q => Q R q)).symm
  rw [hkept, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => g.IsGrouped R q)
    (fun q => Q R q), add_comm]
  congr 1
  by_cases hR : R = g.rule
  · subst hR
    rw [← g.groupedMass_eq_sum_filter Q]
    have : Fintype.card {_u : Unit // g.rule = g.rule} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨(), rfl⟩, fun _ => rfl⟩
    change ∑ _u : {_u : Unit // g.rule = g.rule}, g.groupedMass Q = _
    rw [Finset.sum_const, Finset.card_univ, this, one_smul]
  · have h1 : ∑ u : {_u : Unit // R = g.rule}, g.carriedLaw Q (some R) (Sum.inr u) = 0 :=
      Finset.sum_eq_zero fun u _ => absurd u.2 hR
    rw [h1, eq_comm]
    exact Finset.sum_eq_zero fun q hq => absurd (g.rule_eq_of_mem (Finset.mem_filter.1 hq).2) hR

/-- **The carried row at the fresh rule sums to one** when the grouped mass is nonzero. -/
theorem sum_carriedLaw_none (Q : G.ProdFun) (h : g.groupedMass Q ≠ 0) :
    ∑ e : g.graph.Production none, g.carriedLaw Q none e = 1 := by
  change ∑ e : {e : Σ R, G.Production R // e ∈ g.memberSet}, Q e.1.1 e.1.2 / g.groupedMass Q = 1
  rw [← Finset.sum_div, div_eq_one_iff_eq h,
    Finset.sum_coe_sort g.memberSet (fun e : Σ R, G.Production R => Q e.1 e.2), memberSet,
    Finset.sum_map]
  rfl

/-- The carried law is nonnegative when `Q` is nonnegative everywhere. -/
theorem carriedLaw_nonneg (Q : G.ProdFun) (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    ∀ x (p : g.graph.Production x), 0 ≤ g.carriedLaw Q x p
  | none, _ => div_nonneg (hQ _ _) (Finset.sum_nonneg fun k _ => hQ _ k)
  | some R, .inl q => hQ R q.1
  | some _, .inr _ => Finset.sum_nonneg fun k _ => hQ _ k

/-- **The carried law of a proper law is a proper law** on the grouped skeleton, when the grouped
mass is nonzero. -/
theorem isProperLaw_carriedLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (h : g.groupedMass Q ≠ 0) :
    g.graph.IsProperLaw (g.carriedLaw Q) := by
  refine ⟨g.carriedLaw_nonneg Q hQ.1, fun x => ?_⟩
  cases x with
  | none => exact g.sum_carriedLaw_none Q h
  | some R =>
    rw [g.sum_carriedLaw_some]
    exact hQ.2 R

end Grouping

end Skeleton

/-- At a rule other than the grouped rule every production is kept: the productions of `R` and
those of `some R` in the grouped skeleton correspond. -/
def Skeleton.Grouping.keptEquiv {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} (g : G.Grouping) (R : V) (hR : R ≠ g.rule) :
    G.Production R ≃ g.graph.Production (Option.some R) where
  toFun q := g.keptProduction q fun h => hR (g.rule_eq_of_mem h)
  invFun
    | .inl q => q.1
    | .inr ⟨_, h⟩ => (hR h).elim
  left_inv _ := rfl
  right_inv := by
    rintro (⟨q, hq⟩ | ⟨_, h⟩)
    · rfl
    · exact (hR h).elim

end PricedGrammars
