/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Lattice.Nat
public import PricedGrammars.Countable.Skeleton
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finite.Sigma

/-!
# Derivations of a countable skeleton: size, height, countability

A derivation from a rule `R` of a countable skeleton is a finite rooted tree: its root applies a
production `p` of `R` and carries, for every rule `S`, exactly `c_p(S)` sub-derivations from `S`.
This module defines derivations, their size (number of nodes) and height, and proves that the
derivations from a rule form a countable type and exist exactly at the productive rules.

## Main definitions

* `CountableSkeleton.Derivation` — a derivation from a rule.
* `CountableSkeleton.Derivation.nodeCount`, `CountableSkeleton.Derivation.height` — the number of
  nodes and the number of levels.
* `CountableSkeleton.Derivation.accumulatedCharge` — the charge summed over the nodes.

## Main results

* `CountableSkeleton.Derivation.instCountable` — the derivations from a rule form a countable
  type, with no countability of the rule type `V`.
* `CountableSkeleton.Derivation.height_child_lt` — a sub-derivation is strictly lower than the
  derivation it hangs from.
* `CountableSkeleton.nonempty_derivation_iff` — a derivation from `R` exists iff `R` is
  productive.
* `CountableSkeleton.Derivation.accumulatedCharge_ne_top` — the accumulated charge of a derivation
  is finite; no hypothesis on the charge.
* `CountableSkeleton.sum_children_of_mult_eq_single`,
  `CountableSkeleton.prod_children_of_mult_eq_single`,
  `CountableSkeleton.sum_children_of_mult_eq_zero`,
  `CountableSkeleton.prod_children_of_mult_eq_zero` — a sum or product over the references of a
  production with one reference is the term at that reference, and with no reference it is empty.

## Modeling decisions

* **Children counted by the references.** A node applying `p` has children
  `∀ S, Fin (c_p(S)) → Derivation S`: the number of children from `S` is `c_p(S)` by definition,
  and children are told apart by their reference, not ordered across rules, as in
  `PricedGrammars.Skeleton.Derivation`.
* **No leaf constructor.** A node applying a terminal production has no child and is a leaf of
  the tree.
* **Height counts levels.** A single node has height `1`; `Derivation.height` is `1` plus the
  largest height of a child.
* **Size counts nodes.** The size of a derivation is `Derivation.nodeCount`, the stem of the
  finite node count.
* **Countability without a countable rule type.** Each node has finitely many references (the
  reference multiset is finitely supported) and each rule has countably many productions, so the
  derivations of height at most `n` are countable by induction on `n`, and all derivations are their
  countable union.

## Scope

Only finite derivations are defined: infinite derivations are not built. No law or share is read,
and a charge only through the accumulated charge. Beyond countability, nothing is said about the
number of derivations of a given size or height.

## Tags

countable skeleton, derivation, height, size, countable, productive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A **derivation** from `R`: a production `p` of `R` with, for every rule `S`, one
sub-derivation from `S` at each of the `c_p(S)` references. -/
inductive Derivation : V → Type _
  | node {R : V} (p : G.Production R) (children : ∀ S, Fin (G.mult R p S) → Derivation S) :
      Derivation R

namespace Derivation

variable {G}

/-- The **size** of a derivation: its number of nodes. -/
def nodeCount : ∀ {R : V}, G.Derivation R → ℕ
  | _, node p ch => 1 + ∑ S ∈ (G.mult _ p).support, ∑ i, nodeCount (ch S i)

/-- The **height** of a derivation: its number of levels (a single node has height one). -/
def height : ∀ {R : V}, G.Derivation R → ℕ
  | _, node p ch => ((G.mult _ p).support.sup fun S => Finset.univ.sup fun i => height (ch S i)) + 1

/-- The **accumulated charge** of a derivation at a charge `γ`: the sum of the charges of the
productions applied at its nodes, multiplicity counted, in `[0, ∞]`. -/
def accumulatedCharge (γ : ∀ R, G.Production R → ℝ≥0) : ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | _, node p ch => γ _ p + ∑ S ∈ (G.mult _ p).support, ∑ i, accumulatedCharge γ (ch S i)

/-- Unfolding the accumulated charge at a node. -/
theorem accumulatedCharge_node (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (node p ch).accumulatedCharge γ =
      γ R p + ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).accumulatedCharge γ := rfl

/-- **The accumulated charge of a derivation is finite.** -/
theorem accumulatedCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (τ : G.Derivation R) :
    τ.accumulatedCharge γ ≠ ⊤ := by
  induction τ with
  | node p ch ih =>
    rw [accumulatedCharge_node]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.sum_ne_top.mpr fun i _ => ih S i⟩

/-- Unfolding the size at a node. -/
theorem nodeCount_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (node p ch).nodeCount = 1 + ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeCount := rfl

/-- Unfolding the height at a node. -/
theorem height_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (node p ch).height =
      ((G.mult R p).support.sup fun S => Finset.univ.sup fun i => (ch S i).height) + 1 := rfl

/-- A derivation has at least one node. -/
theorem one_le_nodeCount {R : V} (τ : G.Derivation R) : 1 ≤ τ.nodeCount := by
  cases τ with
  | node p ch => rw [nodeCount_node]; exact Nat.le_add_right 1 _

/-- A derivation has height at least one. -/
theorem one_le_height {R : V} (τ : G.Derivation R) : 1 ≤ τ.height := by
  cases τ with
  | node p ch => rw [height_node]; exact Nat.le_add_left 1 _

/-- **A child is strictly lower** than the derivation it hangs from. -/
theorem height_child_lt {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (S : V) (i : Fin (G.mult R p S)) :
    (ch S i).height < (node p ch).height := by
  rw [height_node, Nat.lt_succ_iff]
  have hS : S ∈ (G.mult R p).support :=
    Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
  exact (Finset.le_sup (f := fun i => (ch S i).height) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun S => Finset.univ.sup fun i => (ch S i).height) hS)

/-- The references of a production form a finite type. -/
instance instFiniteRef {R : V} (p : G.Production R) : Finite (Σ S, Fin (G.mult R p S)) := by
  have : Finite (Σ S : (G.mult R p).support, Fin (G.mult R p S.1)) := inferInstance
  refine Finite.of_injective
    (fun x : Σ S, Fin (G.mult R p S) =>
      (⟨⟨x.1, Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt x.2.2))⟩,
        x.2⟩ : Σ S : (G.mult R p).support, Fin (G.mult R p S.1))) ?_
  rintro ⟨S, i⟩ ⟨S', i'⟩ h
  simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq] at h2
  rw [h2]

/-- The derivations from `R` of height at most `n` form a countable set. -/
theorem countable_setOf_height_le (n : ℕ) :
    ∀ R : V, {τ : G.Derivation R | τ.height ≤ n}.Countable := by
  induction n with
  | zero =>
    intro R
    convert Set.countable_empty
    ext τ
    simp only [Set.mem_ofPred_eq, Nat.le_zero, Set.mem_empty_iff_false, iff_false]
    exact Nat.one_le_iff_ne_zero.mp τ.one_le_height
  | succ n ih =>
    intro R
    have hc : ∀ S, Countable {τ : G.Derivation S | τ.height ≤ n} := fun S => (ih S).to_subtype
    refine (Set.countable_iUnion fun p : G.Production R =>
      Set.countable_range fun c : (∀ x : Σ S, Fin (G.mult R p S),
          {τ : G.Derivation x.1 | τ.height ≤ n}) =>
        (node p fun S i => (c ⟨S, i⟩).1 : G.Derivation R)).mono ?_
    intro τ hτ
    cases τ with
    | node p ch =>
      refine Set.mem_iUnion.mpr ⟨p, fun x => ⟨ch x.1 x.2, ?_⟩, rfl⟩
      exact Nat.lt_succ_iff.mp ((height_child_lt p ch x.1 x.2).trans_le hτ)

/-- **The derivations from a rule form a countable type**: finitely many references at each node
and countably many productions at each rule. -/
instance instCountable (R : V) : Countable (G.Derivation R) := by
  have h : (Set.univ : Set (G.Derivation R)) = ⋃ n : ℕ, {τ | τ.height ≤ n} := by
    ext τ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨τ.height, le_rfl⟩
  exact Set.countable_univ_iff.mp (h ▸ Set.countable_iUnion fun n => countable_setOf_height_le n R)

end Derivation

/-- Every derivation witnesses productivity of its root rule. -/
theorem isProductive_of_derivation : ∀ {R : V}, G.Derivation R → G.IsProductive R
  | _, .node p ch =>
      .step p fun S hS =>
        isProductive_of_derivation (ch S ⟨0, Nat.pos_of_ne_zero hS⟩)

/-- Every productive rule has a derivation. -/
theorem nonempty_derivation_of_isProductive {R : V} (h : G.IsProductive R) :
    Nonempty (G.Derivation R) := by
  induction h with
  | @step R p _ ih =>
    refine ⟨.node p fun S i => Classical.choice (ih S ?_)⟩
    exact Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2)

/-- **A derivation from `R` exists iff `R` is productive.** -/
theorem nonempty_derivation_iff (R : V) : Nonempty (G.Derivation R) ↔ G.IsProductive R :=
  ⟨fun ⟨τ⟩ => G.isProductive_of_derivation τ, G.nonempty_derivation_of_isProductive⟩

section Children

variable {X : Type*} {K : CountableSkeleton X} {x : X} (p : K.Production x)

/-- **A sum over the references of a production with one reference is the term at that reference**:
if the reference multiset of the production `p` of the rule `x` is the rule `b` once, the sum of `g`
over the references of `p` is `g` at that one reference to `b`. -/
theorem sum_children_of_mult_eq_single {M : Type*} [AddCommMonoid M] {b : X}
    (h : K.mult x p = Finsupp.single b 1) (g : ∀ T, Fin (K.mult x p T) → M) :
    ∑ T ∈ (K.mult x p).support, ∑ i, g T i = g b ⟨0, by rw [h]; simp⟩ := by
  have hb : K.mult x p b = 1 := by rw [h]; simp
  rw [Finset.sum_eq_single b]
  · exact Fintype.sum_eq_single _ fun i hi => absurd (Fin.ext (by omega)) hi
  · intro T hT hTb
    have : K.mult x p T = 0 := by rw [h]; simp [Ne.symm hTb]
    exact absurd this (Finsupp.mem_support_iff.1 hT)
  · intro hb'
    exact absurd (Finsupp.mem_support_iff.2 (by rw [hb]; exact one_ne_zero)) hb'

/-- **A product over the references of a production with one reference is the term at that
reference**: if the reference multiset of the production `p` of the rule `x` is the rule `b` once,
the product of `g` over the references of `p` is `g` at that one reference to `b`. -/
theorem prod_children_of_mult_eq_single {M : Type*} [CommMonoid M] {b : X}
    (h : K.mult x p = Finsupp.single b 1) (g : ∀ T, Fin (K.mult x p T) → M) :
    ∏ T ∈ (K.mult x p).support, ∏ i, g T i = g b ⟨0, by rw [h]; simp⟩ := by
  have hb : K.mult x p b = 1 := by rw [h]; simp
  rw [Finset.prod_eq_single b]
  · exact Fintype.prod_eq_single _ fun i hi => absurd (Fin.ext (by omega)) hi
  · intro T hT hTb
    have : K.mult x p T = 0 := by rw [h]; simp [Ne.symm hTb]
    exact absurd this (Finsupp.mem_support_iff.1 hT)
  · intro hb'
    exact absurd (Finsupp.mem_support_iff.2 (by rw [hb]; exact one_ne_zero)) hb'

/-- **A sum over the references of a production with no reference is zero.** -/
theorem sum_children_of_mult_eq_zero {M : Type*} [AddCommMonoid M] (h : K.mult x p = 0)
    (g : ∀ T, Fin (K.mult x p T) → M) : ∑ T ∈ (K.mult x p).support, ∑ i, g T i = 0 :=
  Finset.sum_eq_zero fun T hT =>
    absurd (by rw [h]; rfl) (Finsupp.mem_support_iff.1 hT)

/-- **A product over the references of a production with no reference is one.** -/
theorem prod_children_of_mult_eq_zero {M : Type*} [CommMonoid M] (h : K.mult x p = 0)
    (g : ∀ T, Fin (K.mult x p T) → M) : ∏ T ∈ (K.mult x p).support, ∏ i, g T i = 1 :=
  Finset.prod_eq_one fun T hT =>
    absurd (by rw [h]; rfl) (Finsupp.mem_support_iff.1 hT)

end Children

end CountableSkeleton

end PricedGrammars

end
