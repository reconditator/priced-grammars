/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Derivations built one reference at a time, and grammars with one derivation per size

On a grammar whose productions carry at most one reference, a complete derivation is a chain:
each node either ends it (a production with no reference) or hands over to one rule. This file
names the two node shapes, reads their sizes and likelihoods, and shows that every node of those
shapes is one of them. It also records two consequences of a start having at most one derivation
of each size: any two row assignments, the first strictly positive, agree within every size from
the start, and the exact count of each size is `0` or `1`.

## Main definitions

* `Skeleton.childlessDeriv` — the derivation made of one production with no reference.
* `Skeleton.singleChildDeriv` — a production referencing one rule only, with a complete derivation
  of that rule hung at each of its references to it.

## Main results

* `Skeleton.nodeCount_childlessDeriv`, `Skeleton.prob_childlessDeriv`,
  `Skeleton.nodeCount_singleChildDeriv`, `Skeleton.prob_singleChildDeriv` — sizes and
  likelihoods of the two shapes.
* `Skeleton.node_eq_childlessDeriv`, `Skeleton.node_eq_singleChildDeriv` — every node of
  those productions is of that shape.
* `Skeleton.one_le_nodeCount` — every derivation has a node.
* `Skeleton.agreeWithinSizes_of_injective` — with at most one derivation per size, every
  row assignment agrees within every size with a strictly positive one.
* `Skeleton.exactCount_eq_one_of_injective`, `Skeleton.exactCount_eq_zero_of_forall_ne`
  — the exact counts with at most one derivation per size.

## Modeling decisions

* **Shapes, not grammars.** Nothing here asks the whole grammar to be linear; the statements are
  about single productions with no reference, or with exactly one reference, and the hypotheses
  are the multiplicities of that production.
* **Laws are read, not formed.** Likelihoods are products of fixed row entries; no row is formed
  or edited.

## Scope

Only the two node shapes are treated; productions with two or more references are not. Nothing
here enumerates the derivations of a particular grammar.

## Tags

derivation, chain, single reference, size, likelihood, exact count
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The two node shapes -/

/-- **The derivation of a production with no reference**: the production applied once, nothing
hung below it. -/
def childlessDeriv {R : V} (p : G.Production R) (h : ∀ U, G.mult R p U = 0) : G.Derivation R :=
  .node p fun U i => Fin.elim0 (Fin.cast (h U) i)

/-- **A production referencing one rule only, with a derivation of that rule hung there.** The
reference is at the rule `S`; every other rule has multiplicity `0` in the production, and the
derivation `σ` of `S` is hung at every reference to `S`. -/
def singleChildDeriv [DecidableEq V] {R S : V} (p : G.Production R)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (σ : G.Derivation S) : G.Derivation R :=
  .node p fun U i => if hU : U = S then hU ▸ σ else Fin.elim0 (Fin.cast (h U hU) i)

/-- Every node of a production with no reference is the childless derivation. -/
theorem node_eq_childlessDeriv {R : V} (p : G.Production R) (h : ∀ U, G.mult R p U = 0)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    Derivation.node p ch = childlessDeriv p h :=
  congrArg (Derivation.node p) (funext fun U => funext fun i => Fin.elim0 (Fin.cast (h U) i))

/-- Every node of a production referencing the rule `S` once and no other rule is the
single-child derivation of its child at `S`. -/
theorem node_eq_singleChildDeriv [DecidableEq V] {R S : V} (p : G.Production R)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    Derivation.node p ch = singleChildDeriv p h (ch S ⟨0, by omega⟩) := by
  refine congrArg (Derivation.node p) (funext fun U => funext fun i => ?_)
  by_cases hU : U = S
  · subst hU
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    simp
  · exact Fin.elim0 (Fin.cast (h U hU) i)

/-- The childless derivation has size `1`. -/
theorem nodeCount_childlessDeriv {R : V} (p : G.Production R) (h : ∀ U, G.mult R p U = 0) :
    nodeCount (childlessDeriv p h) = 1 :=
  Skeleton.nodeCount_node_of_forall_mult_eq_zero G p _ h

/-- The likelihood of the childless derivation is its production's row entry. -/
theorem prob_childlessDeriv (Q : G.ProdFun) {R : V} (p : G.Production R) (h : ∀ U, G.mult R p U = 0)
    :
    (childlessDeriv p h).prob Q = Q R p := by
  have : IsEmpty (Σ U, Fin (G.mult R p U)) := ⟨fun c => Fin.elim0 (Fin.cast (h c.1) c.2)⟩
  rw [childlessDeriv, Derivation.prob_node, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- The only child occurrence of a production referencing one rule once. -/
lemma eq_single_occurrence {R S : V} {p : G.Production R} (h : ∀ U, U ≠ S → G.mult R p U = 0)
    (hS : G.mult R p S = 1) (c : Σ U, Fin (G.mult R p U)) :
    c = ⟨S, ⟨0, by omega⟩⟩ := by
  obtain ⟨U, i⟩ := c
  by_cases hU : U = S
  · subst hU
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    rfl
  · exact Fin.elim0 (Fin.cast (h U hU) i)

/-- The single-child derivation is one node longer than its child. -/
theorem nodeCount_singleChildDeriv [DecidableEq V] {R S : V} (p : G.Production R)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1) (σ : G.Derivation S) :
    nodeCount (singleChildDeriv p h σ) = 1 + nodeCount σ := by
  rw [singleChildDeriv, nodeCount_node, Fintype.sum_eq_single ⟨S, ⟨0, by omega⟩⟩
    fun c hc => absurd (eq_single_occurrence h hS c) hc]
  simp

/-- The likelihood of the single-child derivation is its production's row entry times the
child's likelihood. -/
theorem prob_singleChildDeriv [DecidableEq V] (Q : G.ProdFun) {R S : V} (p : G.Production R)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1) (σ : G.Derivation S) :
    (singleChildDeriv p h σ).prob Q = Q R p * σ.prob Q := by
  rw [singleChildDeriv, Derivation.prob_node, Fintype.prod_eq_single ⟨S, ⟨0, by omega⟩⟩
    fun c hc => absurd (eq_single_occurrence h hS c) hc]
  simp

/-- **Every complete derivation has at least one node.** -/
theorem one_le_nodeCount {R : V} (σ : G.Derivation R) :
    1 ≤ nodeCount σ := by
  cases σ with
  | node p ch =>
    rw [nodeCount_node]
    exact Nat.le_add_right 1 _

/-! ### One derivation per size -/

/-- **With at most one derivation of each size from `s`, every row assignment agrees within every
size with a strictly positive one**: the factor at a size is the ratio at its one derivation. -/
theorem agreeWithinSizes_of_injective {s : V}
    (hinj : Function.Injective (nodeCount : G.Derivation s → ℕ)) {P : G.ProdFun}
    (hP : ∀ τ : G.Derivation s, τ.prob P ≠ 0) (Q : G.ProdFun) : G.AgreeWithinSizes P Q s := by
  classical
  refine ⟨fun n => if h : ∃ τ : G.Derivation s, nodeCount τ = n then
    h.choose.prob Q / h.choose.prob P else 0, fun τ => ?_⟩
  have h : ∃ σ : G.Derivation s, nodeCount σ = nodeCount τ := ⟨τ, rfl⟩
  dsimp only
  rw [dif_pos h, hinj h.choose_spec, div_mul_cancel₀ _ (hP τ)]

/-- With at most one derivation of each size, the exact count at the size of a derivation is
`1`. -/
theorem exactCount_eq_one_of_injective {s : V}
    (hinj : Function.Injective (nodeCount : G.Derivation s → ℕ)) (τ : G.Derivation s) :
    DerivationSizeCount.exactCount G s (nodeCount τ) = 1 := by
  rw [DerivationSizeCount.exactCount, Nat.card_eq_one_iff_exists]
  exact ⟨⟨τ, rfl⟩, fun σ => Subtype.ext (hinj σ.2)⟩

/-- The exact count at a size no derivation has is `0`. -/
theorem exactCount_eq_zero_of_forall_ne {s : V} {n : ℕ}
    (h : ∀ τ : G.Derivation s, nodeCount τ ≠ n) : DerivationSizeCount.exactCount G s n = 0 := by
  rw [DerivationSizeCount.exactCount]
  have : IsEmpty {τ : G.Derivation s // nodeCount τ = n} := ⟨fun σ => h σ.1 σ.2⟩
  exact Nat.card_of_isEmpty

end Skeleton

end PricedGrammars
