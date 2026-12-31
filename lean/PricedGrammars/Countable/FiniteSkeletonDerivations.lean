/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.Derivations
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Moments.Variance
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds

/-!
# A finite skeleton as a countable skeleton: derivations

The derivations of a finite skeleton are the derivations of its countable skeleton
(`Skeleton.toCountableSkeleton`): the same production at every node and the same children at
every reference. The passage keeps the number of nodes, the height and the accumulated
charge.

## Main definitions

* `Skeleton.Derivation.toCountable`, `Skeleton.Derivation.ofCountable` — the passage of a
  derivation to the countable skeleton and back.
* `Skeleton.toCountableDerivation` — the equivalence of the two derivation types at a rule.
* `Skeleton.toCountableMeasurableEquiv` — the equivalence as a measurable equivalence of the two
  discrete σ-algebras.
* `Skeleton.toCountableRefEquiv` — the occurrences `⟨S, i⟩`, `i < c_p(S)`, of a production
  against its references on the countable skeleton.

## Main results

* `Skeleton.nodeCount_toCountable` — the number of nodes is carried
  (`DerivationLaw.nodeCount`).
* `Skeleton.height_toCountable` — the height is carried (`DerivationLaw.height`).
* `Skeleton.accumulatedCharge_toCountable` — the accumulated charge at any real charge is carried
  (`Skeleton.accumulatedCharge`, at the countable charge).
* `Skeleton.tsum_toCountable` — a series over the finite derivations of a function of their
  passage is the series over the countable derivations; any summand.
* `Skeleton.sum_support_toCountableSkeleton`, `Skeleton.prod_support_toCountableSkeleton` — a sum
  or product over the references, rule by rule over the support of the reference multiset, is the
  one over every rule; `Skeleton.coe_fst_toCountableRefEquiv` — the reference matched with an
  occurrence is at its rule.

## Modeling decisions

* **No leaves.** Every finite derivation is built from nodes, as every countable one is.
* **References.** The references of a node are `Fin (c_p(S))` on both sides: the countable
  reference multiset at the image reads the finite multiplicities.

## Scope

* A law on derivations and the mass of a derivation are not compared here. The finishing
  probabilities are compared in `PricedGrammars/Countable/FiniteSkeleton.lean`.

## Tags

countable skeleton, finite skeleton, derivation, node count, height
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace Derivation

/-- **A derivation of a finite skeleton as a derivation of its countable
skeleton**: the same production at every node, the same children at every reference. -/
def toCountable :
    ∀ {R : V}, G.Derivation R → (G.toCountableSkeleton).Derivation R
  | _, .node p ch => .node p fun S i => toCountable (ch S i)

/-- **A derivation of the countable skeleton as a derivation of the finite skeleton**: the same
production at every node, the same children at every reference. -/
def ofCountable :
    ∀ {R : V}, (G.toCountableSkeleton).Derivation R → G.Derivation R
  | _, .node p ch => .node p fun S i => ofCountable (ch S i)

/-- Unfolding the passage to the countable skeleton at a node. -/
@[simp]
theorem toCountable_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).toCountable = .node p fun S i => (ch S i).toCountable := rfl

/-- Unfolding the passage from the countable skeleton at a node. -/
@[simp]
theorem ofCountable_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.toCountableSkeleton).mult R p S) →
      (G.toCountableSkeleton).Derivation S) :
    ofCountable (.node p ch) = .node p fun S i => ofCountable (ch S i) := rfl

end Derivation

/-- **The derivations of a finite skeleton are the derivations of its countable
skeleton.** -/
def toCountableDerivation (R : V) :
    G.Derivation R ≃ (G.toCountableSkeleton).Derivation R where
  toFun τ := τ.toCountable
  invFun τ := Derivation.ofCountable τ
  left_inv τ := by
    induction τ with
    | node p ch ih =>
      simp only [Derivation.toCountable_node, Derivation.ofCountable_node, ih]
  right_inv τ := by
    induction τ with
    | node p ch ih =>
      simp only [Derivation.toCountable_node, Derivation.ofCountable_node, ih]

/-- The equivalence reads the passage to the countable skeleton. -/
@[simp]
theorem toCountableDerivation_apply {R : V} (τ : G.Derivation R) :
    G.toCountableDerivation R τ = τ.toCountable := rfl

/-- The inverse equivalence reads the passage from the countable skeleton. -/
@[simp]
theorem toCountableDerivation_symm_apply {R : V}
    (τ : (G.toCountableSkeleton).Derivation R) :
    (G.toCountableDerivation R).symm τ = Derivation.ofCountable τ := rfl

/-- **The size is carried**: the passage to the countable skeleton keeps the number of nodes. -/
theorem nodeCount_toCountable {R : V} (τ : G.Derivation R) :
    (τ.toCountable).nodeCount = DerivationLaw.nodeCount τ := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.Derivation.nodeCount_node,
      DerivationLaw.nodeCount_node, Fintype.sum_sigma]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).trans
      (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)
    have : IsEmpty (Fin ((G.toCountableSkeleton).mult _ p S)) := by
      rw [Finsupp.notMem_support_iff.mp hS]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]

/-- **The height is carried**: the passage to the countable skeleton keeps the height. -/
theorem height_toCountable {R : V} (τ : G.Derivation R) :
    (τ.toCountable).height = DerivationLaw.height τ := by
  classical
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.Derivation.height_node,
      DerivationLaw.height_node, add_comm, ← Finset.univ_sigma_univ, Finset.sup_sigma]
    congr 1
    refine (Finset.sup_congr rfl fun S _ => Finset.sup_congr rfl fun i _ => ih S i).trans ?_
    refine le_antisymm (Finset.sup_mono (Finset.subset_univ _)) (Finset.sup_le fun S _ => ?_)
    by_cases hS : S ∈ ((G.toCountableSkeleton).mult _ p).support
    · exact Finset.le_sup (f := fun S => Finset.univ.sup fun i => DerivationLaw.height (ch S i)) hS
    · have : IsEmpty (Fin (G.mult _ p S)) := by
        rw [show G.mult _ p S = 0 from Finsupp.notMem_support_iff.mp hS]; infer_instance
      rw [Finset.univ_eq_empty, Finset.sup_empty]
      exact bot_le


/-- **The accumulated charge is carried**: the countable accumulated charge of the passage of a
derivation, at the countable charge, is the finite accumulated charge of the derivation (both read
a negative charge as `0`). -/
theorem accumulatedCharge_toCountable (γ : G.ProdFun) {R : V}
    (τ : G.Derivation R) :
    (τ.toCountable).accumulatedCharge (G.toCountableCharge γ) =
      G.accumulatedCharge γ R τ := by
  rw [accumulatedCharge_eq_derivAccum]
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.Derivation.accumulatedCharge_node]
    simp only [DerivationLaw.derivAccum]
    rw [Fintype.sum_sigma]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).trans
      (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)
    have : IsEmpty (Fin ((G.toCountableSkeleton).mult _ p S)) := by
      rw [Finsupp.notMem_support_iff.mp hS]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]

end Skeleton

namespace Skeleton

section

open MeasureTheory

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A series over the derivations is a series over the countable derivations**: summing a
function of the passage over the derivations from a rule is summing it over the derivations of
the countable skeleton. -/
theorem tsum_toCountable {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {R : V} (F : (G.toCountableSkeleton).Derivation R → α) :
    ∑' τ : G.Derivation R, F τ.toCountable = ∑' τ, F τ :=
  (G.toCountableDerivation R).tsum_eq F

/-- A sum over the references of a production of the countable skeleton, rule by rule over the
support of its reference multiset, is the sum over every rule. -/
theorem sum_support_toCountableSkeleton {M : Type*} [AddCommMonoid M] {R : V}
    (p : G.Production R) (f : ∀ S, Fin (G.mult R p S) → M) :
    ∑ S ∈ ((G.toCountableSkeleton).mult R p).support, ∑ i, f S i = ∑ S, ∑ i, f S i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  have : IsEmpty (Fin (G.mult R p S)) := by
    rw [show G.mult R p S = 0 from Finsupp.notMem_support_iff.mp hS]; infer_instance
  exact Finset.sum_of_isEmpty _

/-- A product over the references of a production of the countable skeleton, rule by rule over
the support of its reference multiset, is the product over every rule. -/
theorem prod_support_toCountableSkeleton {M : Type*} [CommMonoid M] {R : V}
    (p : G.Production R) (f : ∀ S, Fin (G.mult R p S) → M) :
    ∏ S ∈ ((G.toCountableSkeleton).mult R p).support, ∏ i, f S i = ∏ S, ∏ i, f S i := by
  refine Finset.prod_subset (Finset.subset_univ _) fun S _ hS => ?_
  have : IsEmpty (Fin (G.mult R p S)) := by
    rw [show G.mult R p S = 0 from Finsupp.notMem_support_iff.mp hS]; infer_instance
  exact Finset.prod_of_isEmpty _

/-- **The passage of derivations as a measurable equivalence**: both derivation types carry the
discrete σ-algebra, and the equivalence `Skeleton.toCountableDerivation` is measurable both
ways. -/
def toCountableMeasurableEquiv (R : V) :
    G.Derivation R ≃ᵐ (G.toCountableSkeleton).Derivation R where
  toEquiv := G.toCountableDerivation R
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- The measurable equivalence reads the passage to the countable skeleton. -/
@[simp]
theorem toCountableMeasurableEquiv_apply {R : V} (τ : G.Derivation R) :
    G.toCountableMeasurableEquiv R τ = τ.toCountable := rfl

end

section

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- **The references of a production on the countable skeleton**: the occurrences `⟨S, i⟩`,
`i < c_p(S)`, of the finite skeleton are the references of the countable skeleton, whose rule index
ranges over the support of the reference multiset. -/
def toCountableRefEquiv {R : V} (p : G.Production R) :
    (Σ S : V, Fin (G.mult R p S)) ≃
      Σ S : ((G.toCountableSkeleton).mult R p).support,
        Fin ((G.toCountableSkeleton).mult R p S) where
  toFun x := ⟨⟨x.1, Finsupp.mem_support_iff.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt x.2.2))⟩, x.2⟩
  invFun z := ⟨z.1.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rule of the reference matched with an occurrence is the rule of the occurrence. -/
theorem coe_fst_toCountableRefEquiv {R : V} {p : G.Production R}
    (o : Σ S : V, Fin (G.mult R p S)) : ((G.toCountableRefEquiv p o).1 : V) = o.1 :=
  rfl

end

end Skeleton

end PricedGrammars

end
