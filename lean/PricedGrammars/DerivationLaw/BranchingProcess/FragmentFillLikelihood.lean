/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.BlockLift

/-!
# Filling a fragment: finished fragments, the size and the likelihood of a filled fragment

A fragment is a partial derivation: productions applied at its nodes, some child occurrences left
as holes. Filling every hole with a complete derivation gives a complete derivation. This module
reads two things off that derivation. Its size is the fragment's number of production nodes plus the
sizes of the derivations filled in. Its likelihood under a fixed family of rows is the product, over
the fragment's own production nodes, of the row entries the fragment applies, times the likelihoods
of the derivations filled in; this multiplicative factorisation is what a census — which weighs
derivations by a power of their likelihood — splits with. A fragment is **finished** when it has no
hole, and a complete derivation read as a fragment is finished.

## Main definitions

* `BlockLift.Fragment.IsFinished` — the fragment has no hole.
* `BlockLift.Fragment.ofDeriv` — a complete derivation read as a fragment: every application becomes
  a production node.
* `BlockLift.Fragment.nodeProd` — the **fragment's own factor**: the product of the row entries
  over the fragment's production nodes, multiplicity counted, a hole contributing `1`.

## Main results

### Finished fragments and the size of a fill

* `BlockLift.Fragment.isFinished_ofDeriv` — the fragment of a complete derivation is finished.
* `BlockLift.Fragment.nodeCount_fill` — the size of a fragment filled with complete derivations is
  the fragment's number of production nodes plus the sizes of the derivations filled in.

### The likelihood of a fill

* `BlockLift.Fragment.prob_fill` — **the likelihood of a filled fragment factorises**: the
  fragment's own factor times the likelihoods of the derivations filled in, for an arbitrary
  family of rows.
* `BlockLift.Fragment.nodeProd_graft` — the own factor of a graft is the own factor of the outer
  fragment times those of the fragments grafted at its holes.
* `BlockLift.Fragment.nodeProd_nonneg`, `BlockLift.Fragment.nodeProd_pos` — the own factor is
  nonnegative, resp. positive, when the rows are.

## Modeling decisions

* **Pricing coordinates.** The rows `Q` are read, never formed, tilted, floored or smoothed: every
  likelihood statement is universally quantified over the family of row entries and no law is
  constructed here. `nodeProd` is a product of entries the fragment names, nothing else; the size
  statements read no charge, share or probability at all.
* **No hypothesis on the rows.** `prob_fill` is an identity of real numbers and holds for an
  arbitrary family `Q`, proper or not, signed or not; positivity enters only in the two
  positivity lemmas, which carry it as a hypothesis.
* **One size for derivations.** The size of a derivation is the total progeny
  `DerivationLaw.nodeCount`, the one the graded sums are indexed by, and the size of a fragment
  is its number of production nodes
  `BlockLift.Fragment.order`.
* **The own factor mirrors the node sum.** `nodeProd` is `Fragment.nodeSum` with the sum
  replaced by a product and `0` by `1`, recursed the same way (`∑ S, ∑ i` becoming `∏ S, ∏ i`),
  so the two read the same nodes with the same multiplicities.
* **Finished means no hole.** Every node of a derivation applies a production, so a complete
  derivation read as a fragment has none, and `IsFinished` asks exactly that.
* **Universes.** Everything is stated for rules in an arbitrary universe, `{V : Type*}`: a
  fragment quantifies over rules and lives in their universe, and the likelihood of a derivation
  is already stated there.
* **Decidable equality of the rules** is asked wherever the holes are enumerated,
  because the finiteness instance on the holes of a fragment at a rule carries it. It is a
  property of the index type of the rules, not of the grammar, and narrows no grammar class.

## Scope

Only the size and likelihood of a fill and their immediate corollaries. Not proved here: that
reading a derivation as a fragment is injective, or that it is a bijection onto the finished
fragments (only the forward map and its finishedness); cutting a derivation into a fragment and
its hanging pieces; summing the factorisation over a set of fragments; the charge accumulated by a
fill; anything about returns, spans, a census, a stratum, a growth rate or a pressure. Nothing
relates the own factor to the charge node sum `Fragment.nodeSum` beyond the shared recursion
shape.

## Implementation notes

Another map from complete derivations to fragments exists in the library, in a module whose
imports carry the digraph-period layer; `ofDeriv` is the same construction stated with a lighter
import closure.

## Tags

derivation fragment, complete derivation, hole, production nodes, size, likelihood,
product over production nodes, filling, factorisation

-/

@[expose] public section
section FragmentSize

namespace PricedGrammars

namespace BlockLift

namespace Fragment

section Finished

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A fragment is **finished** when it has no hole. -/
def IsFinished {R : V} (β : Fragment G R) : Prop := ∀ S : V, β.Hole S → False

/-- **A complete derivation read as a fragment**: every application becomes a production node. -/
def ofDeriv : ∀ {R : V}, G.Derivation R → Fragment G R
  | _, .node p ch => Fragment.node p fun S i => ofDeriv (ch S i)

/-- An application becomes a production node with the children read the same way. -/
@[simp]
theorem ofDeriv_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    ofDeriv (.node p ch) = Fragment.node p fun S i => ofDeriv (ch S i) := rfl

/-- **The fragment of a complete derivation is finished.** -/
theorem isFinished_ofDeriv : ∀ {R : V} (τ : G.Derivation R), IsFinished (ofDeriv τ)
  | _, .node _ ch => fun _ s => isFinished_ofDeriv (ch s.1 s.2.1) _ s.2.2

end Finished

end Fragment

namespace Fragment

/-! ### The size of a fragment filled with complete derivations -/

section FillSize

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size of a filled fragment**: filling every hole of `β` with a complete
derivation gives a derivation whose production nodes are those of `β` together with those of the
derivations filled in. -/
theorem nodeCount_fill :
    ∀ {R : V} (β : Fragment G R) (g : ∀ S, β.Hole S → G.Derivation S),
      DerivationLaw.nodeCount (β.fill g) =
        β.order + ∑ S, ∑ s : β.Hole S, DerivationLaw.nodeCount (g S s) := by
  intro R β
  induction β with
  | hole R =>
    intro g
    rw [Fragment.fill_hole, Fragment.order_hole, zero_add,
      Finset.sum_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.sum_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.sum_of_isEmpty _
  | node p ch ih =>
    intro g
    rw [Fragment.fill_node, DerivationLaw.nodeCount_node, Fragment.order_node,
      add_assoc, Fintype.sum_sigma]
    congr 1
    have key : ∀ S, ∑ s : (Fragment.node p ch).Hole S,
        DerivationLaw.nodeCount (g S s) =
          ∑ T, ∑ i, ∑ s : (ch T i).Hole S,
            DerivationLaw.nodeCount (g S ⟨T, i, s⟩) := fun S =>
      (Fintype.sum_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        DerivationLaw.nodeCount (g S x))).trans
        (Finset.sum_congr rfl fun T _ => Fintype.sum_sigma _)
    calc ∑ T, ∑ i, DerivationLaw.nodeCount
            ((ch T i).fill fun S s => g S ⟨T, i, s⟩)
        = ∑ T, ∑ i, ((ch T i).order +
            ∑ S, ∑ s : (ch T i).Hole S,
              DerivationLaw.nodeCount (g S ⟨T, i, s⟩)) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i _
      _ = ∑ T, ∑ i, (ch T i).order +
            ∑ T, ∑ i, ∑ S, ∑ s : (ch T i).Hole S,
              DerivationLaw.nodeCount (g S ⟨T, i, s⟩) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_add_distrib
      _ = ∑ T, ∑ i, (ch T i).order +
            ∑ S, ∑ s : (Fragment.node p ch).Hole S,
              DerivationLaw.nodeCount (g S s) := by
          congr 1
          simp_rw [key]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_comm

end FillSize

end Fragment

end BlockLift

end PricedGrammars

end FragmentSize

section FragmentLikelihood

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The fragment's own factor** under a family of rows `Q`: the product of the entries `Q R p`
over the fragment's production nodes, multiplicity counted. A hole applies no production and
contributes the empty product `1`. -/
def nodeProd (Q : G.ProdFun) : ∀ {R : V}, Fragment G R → ℝ
  | _, .hole _ => 1
  | _, .node p ch => Q _ p * ∏ S, ∏ i, (ch S i).nodeProd Q

/-- A hole has own factor `1`. -/
@[simp]
theorem nodeProd_hole (Q : G.ProdFun) (R : V) :
    (Fragment.hole R : Fragment G R).nodeProd Q = 1 := rfl

/-- The own factor at a production node is its row entry times the children's own factors. -/
@[simp]
theorem nodeProd_node (Q : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → Fragment G S) :
    (Fragment.node p ch).nodeProd Q = Q R p * ∏ S, ∏ i, (ch S i).nodeProd Q := rfl

/-- The own factor of a fragment is nonnegative when the rows are. -/
theorem nodeProd_nonneg {Q : G.ProdFun} (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) :
    ∀ {R : V} (β : Fragment G R), 0 ≤ β.nodeProd Q := by
  intro R β
  induction β with
  | hole R => exact zero_le_one
  | node p ch ih =>
    rw [nodeProd_node]
    exact mul_nonneg (hQ _ p)
      (Finset.prod_nonneg fun S _ => Finset.prod_nonneg fun i _ => ih S i)

/-- The own factor of a fragment is positive when the rows are. -/
theorem nodeProd_pos {Q : G.ProdFun} (hQ : ∀ (R : V) (p : G.Production R), 0 < Q R p) :
    ∀ {R : V} (β : Fragment G R), 0 < β.nodeProd Q := by
  intro R β
  induction β with
  | hole R => exact zero_lt_one
  | node p ch ih =>
    rw [nodeProd_node]
    exact mul_pos (hQ _ p)
      (Finset.prod_pos fun S _ => Finset.prod_pos fun i _ => ih S i)

variable [DecidableEq V]

/-- **The likelihood of a filled fragment factorises.** Filling every hole of a
fragment with a complete derivation gives a derivation whose likelihood is the fragment's own
factor times the likelihoods of the derivations filled in. -/
theorem prob_fill (Q : G.ProdFun) :
    ∀ {R : V} (β : Fragment G R) (g : ∀ S, β.Hole S → G.Derivation S),
      (β.fill g).prob Q = β.nodeProd Q * ∏ S, ∏ s : β.Hole S, (g S s).prob Q := by
  intro R β
  induction β with
  | hole R =>
    intro g
    rw [Fragment.fill_hole, nodeProd_hole, one_mul,
      Finset.prod_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.prod_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.prod_of_isEmpty _
  | node p ch ih =>
    intro g
    rw [Fragment.fill_node, Derivation.prob_node, nodeProd_node, mul_assoc, Fintype.prod_sigma]
    congr 1
    have key : ∀ S, ∏ s : (Fragment.node p ch).Hole S, (g S s).prob Q =
        ∏ T, ∏ i, ∏ s : (ch T i).Hole S, (g S ⟨T, i, s⟩).prob Q := fun S =>
      (Fintype.prod_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        (g S x).prob Q)).trans (Finset.prod_congr rfl fun T _ => Fintype.prod_sigma _)
    calc ∏ T, ∏ i, (((ch T i).fill fun S s => g S ⟨T, i, s⟩).prob Q)
        = ∏ T, ∏ i, ((ch T i).nodeProd Q *
            ∏ S, ∏ s : (ch T i).Hole S, (g S ⟨T, i, s⟩).prob Q) :=
          Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun i _ => ih T i _
      _ = (∏ T, ∏ i, (ch T i).nodeProd Q) *
            ∏ T, ∏ i, ∏ S, ∏ s : (ch T i).Hole S, (g S ⟨T, i, s⟩).prob Q := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun T _ => Finset.prod_mul_distrib
      _ = (∏ T, ∏ i, (ch T i).nodeProd Q) *
            ∏ S, ∏ s : (Fragment.node p ch).Hole S, (g S s).prob Q := by
          congr 1
          simp_rw [key]
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun T _ => Finset.prod_comm

/-- **The own factor of a graft**: the own factor of the outer fragment times the own factors of
the fragments grafted at its holes. -/
theorem nodeProd_graft (Q : G.ProdFun) :
    ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S),
      (β.graft f).nodeProd Q = β.nodeProd Q * ∏ S, ∏ s : β.Hole S, (f S s).nodeProd Q := by
  intro R β
  induction β with
  | hole R =>
    intro f
    rw [Fragment.graft_hole, nodeProd_hole, one_mul,
      Finset.prod_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.prod_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.prod_of_isEmpty _
  | node p ch ih =>
    intro f
    rw [Fragment.graft_node, nodeProd_node, nodeProd_node, mul_assoc]
    congr 1
    have key : ∀ S, ∏ s : (Fragment.node p ch).Hole S, (f S s).nodeProd Q =
        ∏ T, ∏ i, ∏ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeProd Q := fun S =>
      (Fintype.prod_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        (f S x).nodeProd Q)).trans (Finset.prod_congr rfl fun T _ => Fintype.prod_sigma _)
    calc ∏ T, ∏ i, (((ch T i).graft fun S s => f S ⟨T, i, s⟩).nodeProd Q)
        = ∏ T, ∏ i, ((ch T i).nodeProd Q *
            ∏ S, ∏ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeProd Q) :=
          Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun i _ => ih T i _
      _ = (∏ T, ∏ i, (ch T i).nodeProd Q) *
            ∏ T, ∏ i, ∏ S, ∏ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).nodeProd Q := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun T _ => Finset.prod_mul_distrib
      _ = (∏ T, ∏ i, (ch T i).nodeProd Q) *
            ∏ S, ∏ s : (Fragment.node p ch).Hole S, (f S s).nodeProd Q := by
          congr 1
          simp_rw [key]
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun T _ => Finset.prod_comm

end Fragment

end BlockLift

end PricedGrammars

end FragmentLikelihood
