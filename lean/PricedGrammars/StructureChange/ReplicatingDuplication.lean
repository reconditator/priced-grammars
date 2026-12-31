/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.SplitGrammar

/-!
# Replicating duplication of rules by value sets

Each rule `R` of a grammar is given a finite nonempty set of values `Φ R`. The
*replicating duplication* has one rule `⟨R, j⟩` for every rule `R` and value `j : Φ R`,
and every such copy carries the same production list: a pair `(p, c)` of a production
`p` of `R` and a *value tuple* `c` assigning to every child occurrence `⟨S, i⟩` of `p`
a value `c ⟨S, i⟩ : Φ S`. The production `(p, c)` has, at the copy `⟨S, k⟩`, the
multiplicity of the occurrences of `S` in `p` that `c` sends to `k`, and costs what `p`
costs.

So a production of the base grammar is *replicated* once for every value tuple on its child
occurrences, at every copy of its rule. This differs from the tied duplication of
`SplitGrammar.refineGraph` (and its derivation-level counterpart `Annotation.annotate`), where every
occurrence is sent to one prescribed copy and production counts are unchanged: here a production
that references a rule with two or more values has several replicas (`replicateGraph_n`).

## Main definitions

* `ReplicatingDuplication.ValueTuple G Φ p` — the value tuples on the child occurrences
  of a production `p`.
* `ReplicatingDuplication.replicateGraph G Φ` — the replicating duplication, a
  `Skeleton (Σ R, Φ R)`.
* `ReplicatingDuplication.replicateCoarsening G Φ` — the forgetful coarsening back onto
  `G`: a copy goes to its rule, a production `(p, c)` to `p`.
* `ReplicatingDuplication.ProductionFiber`, `ReplicatingDuplication.productionFiberEquiv` — the
  productions of a copy lying over a base production, and their identification with the
  value tuples on it.

## Main results

* `replicateGraph_production`, `replicateGraph_mult`, `replicateGraph_cost` — the defining
  equations; the production list of a copy does not depend on the value.
* `sum_replicateGraph_mult` — multiplicities sum back, over the values of the child rule,
  to the base multiplicity; `prod_pow_replicateGraph_mult_real` — the same in product form, for
  a real vector read at the rules.
* `replicateGraph_mult_ne_zero_iff` — a replicated production references a copy exactly when one
  of its child occurrences carries it.
* `ReplicatingDuplication.reach_fst`, `ReplicatingDuplication.exists_replicateGraph_mult_ne_zero`,
  `ReplicatingDuplication.exists_reach_of_reach`,
  `ReplicatingDuplication.reach_of_reach_of_mult_ne_zero` — paths through the copies: a path
  between copies projects to a path between their rules, and (all value sets nonempty) a reference
  or a path of the base grammar lifts from every copy of its source, to every copy of the target
  for a reference.
* `card_valueTuple`, `card_productionFiber` — the productions of a copy lying over `p` number
  `∏ S, |Φ S| ^ mult R p S`; `replicateGraph_n` — the production count of a copy is
  `Σ p, ∏ S, |Φ S| ^ mult R p S`.
* `replicateGraph_prod_nonempty` — on a grammar every copy keeps a production.

## Modeling decisions

* **Values live on the rules, tuples on the productions.** A production of a copy is a
  dependent pair `⟨p, c⟩` with `c : ∀ x : Σ S, Fin (G.mult R p S), Φ x.1`, a function on
  the child occurrences of `p`. The production type of `⟨R, j⟩` is literally the same type
  for every `j` (`replicateGraph_production` is `rfl`).
* **Multiplicity as a filtered count.** `mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩` is the cardinality of
  `{i : Fin (G.mult R p S) | c ⟨S, i⟩ = k}`. The forgetful coarsening's reference bijection is
  obtained from `GrammarCoarsening.fiberFinEquiv` after identifying this count with the
  fiber count of the labelling `x ↦ ⟨x.1, c x⟩` (`card_labelFiber`).
* **Rules in `Type`.** The rule type is `V : Type`, not universe-polymorphic: a production
  of a copy contains a function out of the child occurrences `Σ S : V, Fin _`, and the
  production types of a `Skeleton` live in `Type`.
* **Hypotheses.** `[DecidableEq V]` makes the tuple type finite; `[∀ R, DecidableEq (Φ R)]`
  makes the filtered count computable in the statement. The duplication is formed when every
  rule has a value, `[∀ R, Nonempty (Φ R)]`: a rule with productions whose children carry an
  empty value set would have no replicated productions, so with it every copy of a rule
  keeps a production (`replicateGraph_prod_nonempty`).
* **The start rule.** Nothing forces a singleton value set at a distinguished rule; a user
  who needs one adds `[Unique (Φ s)]` (or `Subsingleton`) at the point of use.
* **Counting fibers with `Nat.card`.** The productions over `p` form a subtype of the
  production type whose decidability would need decidable equality of base productions;
  `Nat.card` avoids that hypothesis.
* **The forgetful coarsening.** Every field of `GrammarCoarsening.Coarsening` is satisfied.
  Its derivation map is the `Coarsening.forget`, so no new tree recursion is written here.

## Scope

This file builds the object, its counting API and the paths through its copies. It does not
construct the map from base derivations to replicated derivations, does not discuss its injectivity
or image, treats the duplication of one rule only in the count of references
`Skeleton.sum_duplicate_mult`, does not compare duplications in different orders, and proves no
statement about solved charges, fixed points or gains. Every statement about the replicating
duplication assumes every value set nonempty (the duplication is not formed otherwise);
`DivergenceRigidity.exists_replica_mult_ne_zero` also assumes the base production references the
child rule (`G.mult R p S ≠ 0`).

## Tags

grammar, duplication, replication, value tuple, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingDuplication

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening PricedGrammars.ResidualLedger

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The replicating duplication -/

/-- The **value tuples** on the child occurrences of a production `p` of `R`: a value in
`Φ S` for every occurrence `⟨S, i⟩` of `S` among the children of `p`. -/
abbrev ValueTuple (G : Skeleton V) (Φ : V → Type) {R : V} (p : G.Production R) : Type :=
  ∀ x : Σ S : V, Fin (G.mult R p S), Φ x.1

variable (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]

/-- The number of value tuples on a production `p` of `R` is `∏ S, |Φ S| ^ mult R p S`. -/
theorem card_valueTuple {R : V} (p : G.Production R) :
    Fintype.card (ValueTuple G Φ p) = ∏ S : V, Fintype.card (Φ S) ^ G.mult R p S := by
  rw [Fintype.card_pi, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ => ?_
  exact (Finset.prod_const (Fintype.card (Φ S))).trans (by rw [Finset.card_univ, Fintype.card_fin])

variable [∀ R, DecidableEq (Φ R)]

/-- **The replicating duplication** of `G` by the value family `Φ`. The rules are the pairs
`⟨R, j⟩` with `j : Φ R`; every copy of `R` has as productions the pairs `⟨p, c⟩` of a
production `p` of `R` and a value tuple `c` on its child occurrences; the multiplicity of
`⟨p, c⟩` at `⟨S, k⟩` counts the occurrences of `S` in `p` that `c` sends to `k`; the cost
of `⟨p, c⟩` is the cost of `p`. It is formed when every rule has a value
(`[∀ R, Nonempty (Φ R)]`). -/
def replicateGraph [∀ R, Nonempty (Φ R)] : Skeleton (Σ R : V, Φ R) where
  Production := fun x => Σ p : G.Production x.1, ValueTuple G Φ p
  eFin := fun _ => inferInstance
  nonempty := fun _ => ⟨⟨Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩
  mult := fun x e y =>
    (Finset.univ.filter fun i : Fin (G.mult x.1 e.1 y.1) => e.2 ⟨y.1, i⟩ = y.2).card
  cost := fun x e => G.cost x.1 e.1
  cost_nonneg := fun x e => G.cost_nonneg x.1 e.1

section Formed

variable [∀ R, Nonempty (Φ R)]

/-- **Every copy keeps a production**: a production of the rule
with any value at each child occurrence. -/
theorem replicateGraph_prod_nonempty (x : Σ R : V, Φ R) :
    Nonempty ((replicateGraph G Φ).Production x) := by
  obtain ⟨p⟩ := G.nonempty x.1
  exact ⟨⟨p, fun y => Classical.arbitrary (Φ y.1)⟩⟩

/-- The productions of a copy `⟨R, j⟩` are the productions of `R` paired with value tuples;
the type does not depend on `j`. -/
theorem replicateGraph_production (R : V) (j : Φ R) :
    (replicateGraph G Φ).Production ⟨R, j⟩ = Σ p : G.Production R, ValueTuple G Φ p := rfl

/-- The multiplicity of the replica `⟨p, c⟩` of a production `p`, `c` a value tuple on it, at the
copy `⟨S, k⟩` counts the occurrences of `S` in `p` carrying the value `k`. -/
@[simp] theorem replicateGraph_mult (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p)
    (S : V) (k : Φ S) :
    (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩
      = (Finset.univ.filter fun i : Fin (G.mult R p S) => c ⟨S, i⟩ = k).card := rfl

/-- A replicated production costs what its base production costs. -/
@[simp] theorem replicateGraph_cost (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p) :
    (replicateGraph G Φ).cost ⟨R, j⟩ ⟨p, c⟩ = G.cost R p := rfl

/-- **Multiplicities sum back**: summed over the values of the child rule, the multiplicities
of a replicated production are the multiplicity of its base production. -/
theorem sum_replicateGraph_mult (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p)
    (S : V) :
    ∑ k : Φ S, (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩ = G.mult R p S := by
  refine (Finset.card_eq_sum_card_fiberwise (M := Φ S)
    (f := fun i : Fin (G.mult R p S) => c ⟨S, i⟩) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]

variable {Φ} in
/-- A product over the copies of a vector read at the rules, with the multiplicities of a
replicated production as exponents, is the product over the rules with the base multiplicities. -/
theorem prod_pow_replicateGraph_mult_real {Φ : V → Type} [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] {R : V} (j : Φ R)
    (e : (replicateGraph G Φ).Production ⟨R, j⟩) (b : V → ℝ) :
    ∏ y : Σ S, Φ S, b y.1 ^ (replicateGraph G Φ).mult ⟨R, j⟩ e y =
      ∏ S, b S ^ G.mult R e.1 S := by
  obtain ⟨p, c⟩ := e
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ => ?_
  change ∏ k : Φ S, b S ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩ = b S ^ G.mult R p S
  rw [Finset.prod_pow_eq_pow_sum, sum_replicateGraph_mult]

/-- **A replicated production references a copy exactly when a child occurrence carries it**:
the production `⟨p, c⟩` of a copy references `⟨S, k⟩` exactly when some occurrence of `S` in `p`
carries the value `k`. -/
theorem replicateGraph_mult_ne_zero_iff {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Φ : V → Type} [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
    [∀ R, Nonempty (Φ R)]
    (x : Σ R : V, Φ R) (e : (replicateGraph G Φ).Production x) (y : Σ R : V, Φ R) :
    (replicateGraph G Φ).mult x e y ≠ 0 ↔ ∃ o : Σ S, Fin (G.mult x.1 e.1 S), y = ⟨o.1, e.2 o⟩ := by
  obtain ⟨R, q⟩ := x
  obtain ⟨p, c⟩ := e
  obtain ⟨S, k⟩ := y
  rw [replicateGraph_mult, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact ⟨⟨S, i⟩, by simp only [← hi.2]⟩
  · rintro ⟨⟨S', i⟩, h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (eq_of_heq h2).symm⟩⟩

/-- The productions of a copy lying over a base production `p`. -/
abbrev ProductionFiber {R : V} (j : Φ R) (p : G.Production R) : Type :=
  {e : (replicateGraph G Φ).Production ⟨R, j⟩ // e.1 = p}

/-- The productions of a copy lying over a base production `p` are the value tuples on `p`. -/
def productionFiberEquiv {R : V} (j : Φ R) (p : G.Production R) : ProductionFiber G Φ j p ≃
    ValueTuple G Φ p where
  toFun e := e.2 ▸ e.1.2
  invFun c := ⟨⟨p, c⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨q, c⟩, rfl⟩
    rfl
  right_inv _ := rfl

/-- **Replicated production count over one base production**: at every copy of `R`, the productions
lying over a production `p` of `R` number `∏ S, |Φ S| ^ mult R p S`. -/
theorem card_productionFiber {R : V} (j : Φ R) (p : G.Production R) :
    Nat.card (ProductionFiber G Φ j p) = ∏ S : V, Fintype.card (Φ S) ^ G.mult R p S := by
  rw [Nat.card_congr (productionFiberEquiv G Φ j p), Nat.card_eq_fintype_card, card_valueTuple]

/-- **The production count of a copy** `⟨R, j⟩` of a rule `R` is `Σ p, ∏ S, |Φ S| ^ mult R p S`, the
sum over the productions `p` of `R`. -/
theorem replicateGraph_n (R : V) (j : Φ R) :
    (replicateGraph G Φ).n ⟨R, j⟩
      = ∑ p : G.Production R, ∏ S : V, Fintype.card (Φ S) ^ G.mult R p S := by
  change Fintype.card (Σ p : G.Production R, ValueTuple G Φ p) = _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => card_valueTuple G Φ p

end Formed

/-! ### Paths through the copies -/

section Paths

variable {G Φ}

/-- A reference of the base grammar lifts, from every copy of its rule, to a reference into every
copy of its target. -/
theorem exists_replicateGraph_mult_ne_zero [∀ R, Nonempty (Φ R)] {T R : V}
    {q : G.Production T} (h : G.mult T q R ≠ 0) (l : Φ T) (j : Φ R) :
    ∃ e : (replicateGraph G Φ).Production ⟨T, l⟩,
      (replicateGraph G Φ).mult ⟨T, l⟩ e ⟨R, j⟩ ≠ 0 := by
  classical
  let o : Σ S : V, Fin (G.mult T q S) := ⟨R, ⟨0, Nat.pos_of_ne_zero h⟩⟩
  let c : ValueTuple G Φ q :=
    Function.update (fun x : Σ S : V, Fin (G.mult T q S) => Classical.arbitrary (Φ x.1)) o j
  refine ⟨⟨q, c⟩, (replicateGraph_mult_ne_zero_iff _ _ _).2 ⟨o, ?_⟩⟩
  simp only [c, Function.update_self]
  rfl

/-- A path between copies projects to a path between their rules. -/
theorem reach_fst [∀ R, Nonempty (Φ R)] {x y : Σ R : V, Φ R} (h : (replicateGraph G Φ).Reach x y) :
    G.Reach x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | step _ q _ hq ih =>
    obtain ⟨o, rfl⟩ := (replicateGraph_mult_ne_zero_iff _ _ _).1 hq
    exact ih.step q.1 trivial (Nat.pos_iff_ne_zero.mp (Fin.pos o.2))

/-- A path of the base grammar lifts from every copy of its source to some copy of its target. -/
theorem exists_reach_of_reach [∀ R, Nonempty (Φ R)] {S T : V} (h : G.Reach S T) (k : Φ S) :
    ∃ l : Φ T, (replicateGraph G Φ).Reach ⟨S, k⟩ ⟨T, l⟩ := by
  induction h with
  | refl => exact ⟨k, .refl⟩
  | step _ q _ hq ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨e, he⟩ := exists_replicateGraph_mult_ne_zero hq l (Classical.arbitrary _)
    exact ⟨_, hl.step e trivial he⟩

/-- A path to a copy of a rule extends along any reference of that rule to every copy of the
target. -/
theorem reach_of_reach_of_mult_ne_zero [∀ R, Nonempty (Φ R)] {x : Σ R : V, Φ R} {T R : V}
    {l : Φ T} (h : (replicateGraph G Φ).Reach x ⟨T, l⟩) {q : G.Production T}
    (hq : G.mult T q R ≠ 0) (j : Φ R) : (replicateGraph G Φ).Reach x ⟨R, j⟩ :=
  let ⟨_, he⟩ := exists_replicateGraph_mult_ne_zero hq l j
  h.step _ trivial he

end Paths

/-! ### Forgetting the values -/

/-- The labelling of the child occurrences of `p` by the copies a value tuple sends them to. -/
def refLabel {R : V} (p : G.Production R) (c : ValueTuple G Φ p) :
    (Σ S : V, Fin (G.mult R p S)) → Σ S : V, Φ S :=
  fun x => ⟨x.1, c x⟩

omit [∀ R, Fintype (Φ R)] in
/-- The fiber of the labelling `refLabel` over a copy `⟨S, k⟩` has as many elements as there are
occurrences of `S` that the value tuple sends to `k`. -/
theorem card_labelFiber {R : V} (p : G.Production R) (c : ValueTuple G Φ p) (S : V) (k : Φ S) :
    Fintype.card {x // refLabel G Φ p c x = ⟨S, k⟩}
      = (Finset.univ.filter fun i : Fin (G.mult R p S) => c ⟨S, i⟩ = k).card := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_of_bijective (f := fun i : {i : Fin (G.mult R p S) // c ⟨S, i⟩ = k} =>
    (⟨⟨S, i.1⟩, by simp [refLabel, i.2]⟩ : {x // refLabel G Φ p c x = ⟨S, k⟩})) ?_).symm
  constructor
  · rintro ⟨i, hi⟩ ⟨i', hi'⟩ h
    simp only [Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact Subtype.ext h
  · rintro ⟨⟨S', i⟩, h⟩
    simp only [refLabel, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hk⟩ := h
    exact ⟨⟨i, eq_of_heq hk⟩, rfl⟩

/-- **The forgetful coarsening**: a copy `⟨R, j⟩` goes to `R`, a replicated production
`⟨p, c⟩` goes to `p`, and the child occurrences of `p` are matched with those of `⟨p, c⟩`
through the labelling by `c`. -/
noncomputable def replicateCoarsening [∀ R, Nonempty (Φ R)] :
    Coarsening (replicateGraph G Φ) G where
  vmap := Sigma.fst
  emap := fun _ e => e.1
  ref := fun _ e =>
    (fiberFinEquiv (refLabel G Φ e.1 e.2)).trans
      (Equiv.sigmaCongrRight fun y => finCongr (card_labelFiber G Φ e.1 e.2 y.1 y.2))
  ref_fst := fun _ _ _ => rfl

variable [∀ R, Nonempty (Φ R)]

/-- The forgetful coarsening sends a copy to its rule. -/
@[simp] theorem replicateCoarsening_vmap (x : Σ R : V, Φ R) :
    (replicateCoarsening G Φ).vmap x = x.1 := rfl

/-- The forgetful coarsening sends a replicated production to its base production. -/
@[simp] theorem replicateCoarsening_emap (x : Σ R : V, Φ R)
    (e : (replicateGraph G Φ).Production x) : (replicateCoarsening G Φ).emap x e = e.1 := rfl

end ReplicatingDuplication

open MeasureTheory Filter Topology PricedGrammars.Skeleton
  PricedGrammars.ReplicatingDuplication PricedGrammars.GrammarCoarsening
  PricedGrammars.DerivationLaw Matrix in
open scoped ENNReal in
/-- A multiplicity-weighted sum over the copies of a pulled-back function is the base sum. -/
theorem ReplicatingLaw.sum_replicateGraph_mult_mul {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Φ : V → Type} [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] {R : V} (j : Φ R) (p : G.Production R)
    (c : PricedGrammars.ReplicatingDuplication.ValueTuple G Φ p) (x : V → ℝ) : ∑ y,
    (↑((PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).mult (Sigma.mk R j)
    (Sigma.mk p c) y) : ℝ) * x y.fst = ∑ S, (↑(G.mult R p S) : ℝ) * x S := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  change ∑ k : Φ S, ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩ : ℝ) * x S = _
  rw [← Finset.sum_mul, ← sum_replicateGraph_mult G Φ R j p c S, Nat.cast_sum]

open MeasureTheory Filter Topology PricedGrammars.Skeleton
  PricedGrammars.ReplicatingDuplication PricedGrammars.GrammarCoarsening
  PricedGrammars.DerivationLaw Matrix in
open scoped ENNReal in
/-- The multiplicity-weighted sum over the copies of a function of the base rule is the sum over the
base rules, in `ℝ≥0∞`. -/
theorem ReplicatingLaw.sum_replicateGraph_mult_mul_ennreal {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Φ : V → Type} [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] {R : V} (j : Φ R) (p : G.Production R)
    (c : PricedGrammars.ReplicatingDuplication.ValueTuple G Φ p) (x : V → ENNReal) : ∑ y,
    (↑((PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).mult (Sigma.mk R j)
    (Sigma.mk p c) y) : ENNReal) * x y.fst = ∑ S, (↑(G.mult R p S) : ENNReal) * x S := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  change ∑ k : Φ S, ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩ : ℝ≥0∞) * x S = _
  rw [← Finset.sum_mul, ← sum_replicateGraph_mult G Φ R j p c S, Nat.cast_sum]

section

open PricedGrammars.Skeleton PricedGrammars.ReplicatingDuplication
variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A reference reaches every copy.** If a production `p` of `R` references `S`, then for
every value `k` of `S` some replica of `p` references the copy `⟨S, k⟩`. -/
theorem DivergenceRigidity.exists_replica_mult_ne_zero (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    {R S : V} (jj : Φ R) (p : G.Production R) (hm : G.mult R p S ≠ 0) (k : Φ S) :
    ∃ c : ValueTuple G Φ p, (replicateGraph G Φ).mult ⟨R, jj⟩ ⟨p, c⟩ ⟨S, k⟩ ≠ 0 := by
  classical
  let c : ValueTuple G Φ p := fun y =>
    if h : y.1 = S then h ▸ k else Classical.arbitrary (Φ y.1)
  refine ⟨c, ?_⟩
  rw [replicateGraph_mult, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩, by simp [c]⟩

open PricedGrammars.SplitGrammar in
/-- **A duplicated production has as many references as the production it copies**: the
relabelling redistributes the references among the rules of the duplicated alphabet. -/
theorem Skeleton.sum_duplicate_mult {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {F : Type*} [Fintype F] [DecidableEq F] (A : V)
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F)
    (R' : PricedGrammars.SplitGrammar.SplitRule V A F)
    (p : G.Production (PricedGrammars.Skeleton.forgetCopies A F R')) : ∑ Y,
    (G.duplicate A F featOut featSelf).mult R' p Y = ∑ T, G.mult
    (PricedGrammars.Skeleton.forgetCopies A F R') p T := by
  have h1 : ∑ Y, (duplicate G A F featOut featSelf).mult R' p Y =
      Fintype.card (Σ Y, {x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S) //
        dupLab G A featOut featSelf R' p x = Y}) := by
    rw [Fintype.card_sigma]
    rfl
  rw [h1, Fintype.card_congr (Equiv.sigmaFiberEquiv _), Fintype.card_sigma]
  simp

end

end PricedGrammars
