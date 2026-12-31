/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TableConditionedLaw
import PricedGrammars.Countable.Finishing

/-!
# Weighted sums over the derivations of the system where a tree total is positive

Let `ω` be a weight table on a countable skeleton (any value in `[0, ∞]` on every production) and
`A = {R | Z_ω(R) > 0}` the rules of positive tree total. A finished derivation of the whole
skeleton whose weight product `Π_{u∈τ} ω(p_u)` is nonzero has every node at a rule of `A` (its
weight product is at most the tree total at each of its nodes), so it is a derivation of the
system on `A` (`CountableSkeleton.componentSkeleton`), with the same weight product under the cut
table, the same size and the same accumulated charge. Hence a weighted sum over the derivations of
the system on `A` under the cut table is the weighted sum over ALL derivations of the skeleton
from the same rule: a derivation through a zero weight, or through a rule of zero tree total,
contributes nothing.

## Main definitions

* `CountableSkeleton.Derivation.StaysIn` — every node of the derivation is at a rule of `A`.
* `CountableSkeleton.Derivation.toComponentSkeleton` — a derivation that stays in `A`, read as a
  derivation of the system on `A`.

## Main results

* `CountableSkeleton.Derivation.toComponentSkeleton_injective`,
  `CountableSkeleton.Derivation.exists_toComponentSkeleton_eq` — the reading is injective, and
  every derivation of the system on `A` of nonzero cut-table weight is one.
* `CountableSkeleton.Derivation.derivMass_cutTable_toComponentSkeleton`,
  `CountableSkeleton.Derivation.nodeCount_toComponentSkeleton`,
  `CountableSkeleton.Derivation.accumulatedCharge_toComponentSkeleton` — the reading keeps the
  weight product (cut table against table), the size and the accumulated charge.
* `CountableSkeleton.Derivation.staysIn_of_derivMass_ne_zero` — a derivation of nonzero weight
  product stays in the rules of positive tree total.
* `CountableSkeleton.tsum_derivMass_cutTable_mul_eq` — any weighted sum read the same on both
  sides is the same over the derivations of the system on `A` and over all derivations;
  `CountableSkeleton.tsum_derivMass_cutTable_mul_accumulatedCharge`,
  `CountableSkeleton.tsum_derivMass_cutTable_mul_nodeCount` — its instances at an accumulated
  charge and at the size. Any table, any charge, any countable skeleton.
* `CountableSkeleton.meanMatrix_tableConditionedLawOn_smul` — the mean matrix of the conditioned
  law of a table at a finite fixed point, acting on a vector read on the system, is the mean
  matrix of the conditioned rows on the whole skeleton.

## Modeling decisions

* **The system on `A`** has the productions of `G` at the rules of `A` and keeps only the
  references into `A`; the cut table is the table on a production all of whose references lie in
  `A` and zero on one that leaves it (`CountableSkeleton.cutTable`).
* **The charge read on the system** is `fun R p => γ R.1 p`: a production keeps its charge.
* Sums are in `[0, ∞]`, finite or not.

## Scope

Stated at `A = {R | Z_ω(R) > 0}`; for a smaller set the derivations leaving it would be lost. No
law is formed: these are identities between weighted sums of a table.

## Tags

countable skeleton, derivation, weight table, cut table, tree total, accumulated charge, size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- On a reference multiset all of whose references lie in `A`, a product over the references kept
by the system on `A` is the product over all references. -/
theorem prod_support_subtypeDomain {M : Type*} [CommMonoid M] {A : Set V} (b : V →₀ ℕ)
    (hA : ∀ S, b S ≠ 0 → S ∈ A) (g : V → M) :
    ∏ S ∈ (b.subtypeDomain (· ∈ A)).support, g S.1 = ∏ S ∈ b.support, g S := by
  classical
  rw [Finsupp.support_subtypeDomain, Finset.prod_subtype_eq_prod_filter,
    Finset.filter_true_of_mem fun S hS => hA S (Finsupp.mem_support_iff.mp hS)]

/-- On a reference multiset all of whose references lie in `A`, a sum over the references kept by
the system on `A` is the sum over all references. -/
theorem sum_support_subtypeDomain {M : Type*} [AddCommMonoid M] {A : Set V} (b : V →₀ ℕ)
    (hA : ∀ S, b S ≠ 0 → S ∈ A) (g : V → M) :
    ∑ S ∈ (b.subtypeDomain (· ∈ A)).support, g S.1 = ∑ S ∈ b.support, g S := by
  classical
  rw [Finsupp.support_subtypeDomain, Finset.sum_subtype_eq_sum_filter,
    Finset.filter_true_of_mem fun S hS => hA S (Finsupp.mem_support_iff.mp hS)]

namespace Derivation

/-- A derivation **stays in** `A` when the rule at every one of its nodes lies in `A`. -/
def StaysIn (A : Set V) : ∀ {R : V}, G.Derivation R → Prop
  | R, node _ ch => R ∈ A ∧ ∀ S i, StaysIn A (ch S i)

theorem staysIn_node {A : Set V} {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (node p ch).StaysIn A ↔ R ∈ A ∧ ∀ S i, (ch S i).StaysIn A := Iff.rfl

/-- The root of a derivation that stays in `A` lies in `A`. -/
theorem StaysIn.mem {A : Set V} {R : V} {τ : G.Derivation R} (h : τ.StaysIn A) : R ∈ A := by
  cases τ with
  | node p ch => exact h.1

/-- The references of the production at the root of a derivation that stays in `A` lie in `A`. -/
theorem StaysIn.mult_mem {A : Set V} {R : V} {p : G.Production R}
    {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S} (h : (node p ch).StaysIn A) (S : V)
    (hS : G.mult R p S ≠ 0) : S ∈ A :=
  (h.2 S ⟨0, Nat.pos_of_ne_zero hS⟩).mem

/-- **A derivation that stays in `A`, read on the system on `A`**: the same productions at the same
nodes. -/
def toComponentSkeleton (A : Set V) :
    ∀ {R : V} (τ : G.Derivation R) (h : τ.StaysIn A),
      (G.componentSkeleton A).Derivation ⟨R, h.mem⟩
  | _, node p ch, h => node p fun S i => toComponentSkeleton A (ch S.1 i) (h.2 S.1 i)

theorem toComponentSkeleton_node {A : Set V} {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (h : (node p ch).StaysIn A) :
    (node p ch).toComponentSkeleton A h =
      node (G := G.componentSkeleton A) (R := ⟨R, h.1⟩) p
        fun S i => (ch S.1 i).toComponentSkeleton A (h.2 S.1 i) := rfl

/-- **The reading on the system is injective.** -/
theorem toComponentSkeleton_injective {A : Set V} :
    ∀ {R : V} (τ₁ τ₂ : G.Derivation R) (h₁ : τ₁.StaysIn A) (h₂ : τ₂.StaysIn A),
      τ₁.toComponentSkeleton A h₁ = τ₂.toComponentSkeleton A h₂ → τ₁ = τ₂
  | _, node p₁ ch₁, node p₂ ch₂, h₁, h₂, heq => by
    rw [toComponentSkeleton_node, toComponentSkeleton_node, node.injEq] at heq
    obtain ⟨rfl, hch⟩ := heq
    have hch := eq_of_heq hch
    congr 1
    funext S i
    exact toComponentSkeleton_injective _ _ _ _
      (congrFun (congrFun hch ⟨S, h₁.mult_mem S (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩)
        i)

/-- **The reading keeps the weight product**: under the cut table on the system it is the weight
product of the table. -/
theorem derivMass_cutTable_toComponentSkeleton {A : Set V} (ω : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ {R : V} (τ : G.Derivation R) (h : τ.StaysIn A),
      (G.componentSkeleton A).derivMass (G.cutTable ω A) (τ.toComponentSkeleton A h) =
        G.derivMass ω τ
  | R, node p ch, h => by
    rw [toComponentSkeleton_node, derivMass_node, derivMass_node,
      cutTable_of_forall (R := ⟨R, h.1⟩) (h.mult_mem)]
    congr 1
    have hc : ∀ (S : A) (i : Fin (G.mult R p S.1)),
        (G.componentSkeleton A).derivMass (G.cutTable ω A)
          ((ch S.1 i).toComponentSkeleton A (h.2 S.1 i)) = G.derivMass ω (ch S.1 i) :=
      fun S i => derivMass_cutTable_toComponentSkeleton ω (ch S.1 i) (h.2 S.1 i)
    refine (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => hc S i).trans ?_
    exact prod_support_subtypeDomain (G.mult R p) h.mult_mem fun S => ∏ i, G.derivMass ω (ch S i)

/-- **The reading keeps the size.** -/
theorem nodeCount_toComponentSkeleton {A : Set V} :
    ∀ {R : V} (τ : G.Derivation R) (h : τ.StaysIn A),
      (τ.toComponentSkeleton A h).nodeCount = τ.nodeCount
  | R, node p ch, h => by
    rw [toComponentSkeleton_node, nodeCount_node, nodeCount_node]
    congr 1
    have hc : ∀ (S : A) (i : Fin (G.mult R p S.1)),
        ((ch S.1 i).toComponentSkeleton A (h.2 S.1 i)).nodeCount = (ch S.1 i).nodeCount :=
      fun S i => nodeCount_toComponentSkeleton (ch S.1 i) (h.2 S.1 i)
    refine (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => hc S i).trans ?_
    exact sum_support_subtypeDomain (G.mult R p) h.mult_mem fun S => ∑ i, (ch S i).nodeCount

/-- **The reading keeps the accumulated charge**, each production at its own charge. -/
theorem accumulatedCharge_toComponentSkeleton {A : Set V} (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : V} (τ : G.Derivation R) (h : τ.StaysIn A),
      (τ.toComponentSkeleton A h).accumulatedCharge (fun R p => γ R.1 p) =
        τ.accumulatedCharge γ
  | R, node p ch, h => by
    rw [toComponentSkeleton_node, accumulatedCharge_node, accumulatedCharge_node]
    congr 1
    have hc : ∀ (S : A) (i : Fin (G.mult R p S.1)),
        ((ch S.1 i).toComponentSkeleton A (h.2 S.1 i)).accumulatedCharge (fun R p => γ R.1 p) =
          (ch S.1 i).accumulatedCharge γ :=
      fun S i => accumulatedCharge_toComponentSkeleton γ (ch S.1 i) (h.2 S.1 i)
    refine (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => hc S i).trans ?_
    exact sum_support_subtypeDomain (G.mult R p) h.mult_mem
      fun S => ∑ i, (ch S i).accumulatedCharge γ

/-- **Every derivation of the system of nonzero cut-table weight is the reading of one** that
stays in `A`. -/
theorem exists_toComponentSkeleton_eq {A : Set V} (ω : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ {R : A} (τ' : (G.componentSkeleton A).Derivation R),
      (G.componentSkeleton A).derivMass (G.cutTable ω A) τ' ≠ 0 →
        ∃ (τ : G.Derivation R.1) (h : τ.StaysIn A), τ.toComponentSkeleton A h = τ'
  | R, node p ch', hτ' => by
    classical
    rw [derivMass_node] at hτ'
    have hcut := left_ne_zero_of_mul hτ'
    have hprod := right_ne_zero_of_mul hτ'
    have hmem : ∀ S, G.mult R.1 p S ≠ 0 → S ∈ A := by
      by_contra hn
      push Not at hn
      obtain ⟨S, hS, hSA⟩ := hn
      exact hcut (cutTable_of_exists hS hSA)
    have hpos : ∀ (S : A) (i : Fin (G.mult R.1 p S.1)),
        (G.componentSkeleton A).derivMass (G.cutTable ω A) (ch' S i) ≠ 0 := by
      intro S i
      have hS : S ∈ ((G.componentSkeleton A).mult R p).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
      exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod S hS) i
        (Finset.mem_univ i)
    choose τc hc heq using fun (S : A) (i : Fin (G.mult R.1 p S.1)) =>
      exists_toComponentSkeleton_eq ω (ch' S i) (hpos S i)
    have hm : ∀ S, Fin (G.mult R.1 p S) → S ∈ A := fun S i =>
      hmem S (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
    refine ⟨node p fun S i => τc ⟨S, hm S i⟩ i, ⟨R.2, fun S i => hc ⟨S, hm S i⟩ i⟩, ?_⟩
    exact congrArg (node (G := G.componentSkeleton A) (R := R) p)
      (funext fun S => funext fun i => heq S i)

/-- **A derivation of nonzero weight product stays in the rules of positive tree total**: its
weight product is at most the tree total at each of its nodes. -/
theorem staysIn_of_derivMass_ne_zero (ω : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ {R : V} (τ : G.Derivation R), G.derivMass ω τ ≠ 0 →
      τ.StaysIn {R | 0 < G.extinctionVector ω R}
  | R, node p ch, hτ => by
    refine ⟨?_, fun S i => ?_⟩
    · refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hτ) ?_
      rw [← tsum_derivMass ω R]
      exact ENNReal.le_tsum (node p ch)
    · rw [derivMass_node] at hτ
      have hprod := right_ne_zero_of_mul hτ
      have hS : S ∈ (G.mult R p).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
      exact staysIn_of_derivMass_ne_zero ω (ch S i)
        (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod S hS) i
          (Finset.mem_univ i))

end Derivation

/-- **A weighted sum over the system of positive tree total is the sum over all derivations.** Let
`A = {R | Z_ω(R) > 0}`. For values `f'` on the derivations of the system on `A` and `f` on those of
the skeleton that agree along the reading, the sum over the derivations of the system from `R` of
the cut-table weight product times `f'` is the sum over all derivations of the skeleton from `R` of
the weight product times `f`. -/
theorem tsum_derivMass_cutTable_mul_eq (ω : ∀ R, G.Production R → ℝ≥0∞)
    (f' : ∀ R, (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R → ℝ≥0∞)
    (f : ∀ R, G.Derivation R → ℝ≥0∞)
    (hf : ∀ (R : V) (τ : G.Derivation R) (h : τ.StaysIn {R | 0 < G.extinctionVector ω R}),
      f' ⟨R, h.mem⟩ (τ.toComponentSkeleton _ h) = f R τ)
    (R : {R | 0 < G.extinctionVector ω R}) :
    ∑' τ' : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R,
        (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) τ' * f' R τ' =
      ∑' τ : G.Derivation R.1, G.derivMass ω τ * f R.1 τ := by
  have hval : ∀ (τ : G.Derivation R.1) (h : τ.StaysIn {R | 0 < G.extinctionVector ω R}),
      (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) (τ.toComponentSkeleton _ h) *
        f' R (τ.toComponentSkeleton _ h) = G.derivMass ω τ * f R.1 τ := fun τ h => by
    rw [Derivation.derivMass_cutTable_toComponentSkeleton, hf R.1 τ h]
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun x => x.1.toComponentSkeleton _
      (Derivation.staysIn_of_derivMass_ne_zero ω x.1 (left_ne_zero_of_mul x.2)))
    (fun x y hxy => Subtype.ext (Derivation.toComponentSkeleton_injective _ _ _ _ hxy))
    (fun τ' hτ' => ?_) (fun x => hval x.1 _)
  obtain ⟨τ, h, rfl⟩ := Derivation.exists_toComponentSkeleton_eq ω τ'
    (left_ne_zero_of_mul hτ')
  refine ⟨⟨τ, ?_⟩, rfl⟩
  change G.derivMass ω τ * f R.1 τ ≠ 0
  rw [← hval τ h]
  exact hτ'

/-- **The weighted accumulated charge over the system of positive tree total is the one over all
derivations**: each production at its own charge. -/
theorem tsum_derivMass_cutTable_mul_accumulatedCharge (ω : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (R : {R | 0 < G.extinctionVector ω R}) :
    ∑' τ' : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R,
        (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) τ' *
          τ'.accumulatedCharge (fun R p => γ R.1 p) =
      ∑' τ : G.Derivation R.1, G.derivMass ω τ * τ.accumulatedCharge γ :=
  tsum_derivMass_cutTable_mul_eq ω (fun _ τ' => τ'.accumulatedCharge (fun R p => γ R.1 p))
    (fun _ τ => τ.accumulatedCharge γ)
    (fun _ τ h => Derivation.accumulatedCharge_toComponentSkeleton γ τ h) R

/-- **The size-weighted total over the system of positive tree total is the one over all
derivations.** -/
theorem tsum_derivMass_cutTable_mul_nodeCount (ω : ∀ R, G.Production R → ℝ≥0∞)
    (R : {R | 0 < G.extinctionVector ω R}) :
    ∑' τ' : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R,
        (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) τ' * (τ'.nodeCount : ℝ≥0∞) =
      ∑' τ : G.Derivation R.1, G.derivMass ω τ * (τ.nodeCount : ℝ≥0∞) :=
  tsum_derivMass_cutTable_mul_eq ω (fun _ τ' => (τ'.nodeCount : ℝ≥0∞))
    (fun _ τ => (τ.nodeCount : ℝ≥0∞))
    (fun _ τ h => by rw [Derivation.nodeCount_toComponentSkeleton]) R

/-- **The mean matrix of a conditioned law read on the whole skeleton**: for a finite fixed point
`fx` of the tree system of `ω`, at a rule of `{fx > 0}`, the mean matrix of the conditioned law of
`ω` at `fx` acting on a vector read on the system is the mean matrix of the conditioned rows on the
whole skeleton acting on that vector (a production that leaves the system has conditioned weight
zero). -/
theorem meanMatrix_tableConditionedLawOn_smul {ω : ∀ R, G.Production R → ℝ≥0∞} {fx : V → ℝ≥0∞}
    (hfix : G.generatingMap ω fx = fx) (hfin : ∀ R, fx R ≠ ⊤) (Y : V → ℝ≥0∞)
    (R : {R | 0 < fx R}) :
    ((G.componentSkeleton {R | 0 < fx R}).meanMatrix (G.tableConditionedLawOn ω fx hfix hfin).rows •
        fun S => Y S.1) R =
      (G.meanMatrix (G.fixedPointDualRows ω fx) • Y) R.1 := by
  rw [meanMatrix_smul_apply, meanMatrix_smul_apply]
  refine tsum_congr fun p => ?_
  by_cases h : ∀ S, G.mult R.1 p S ≠ 0 → S ∈ {R | 0 < fx R}
  · rw [tableConditionedLawOn_rows]
    congr 1
    exact sum_support_subtypeDomain (G.mult R.1 p) h fun S => ((G.mult R.1 p S : ℕ) : ℝ≥0∞) * Y S
  · push Not at h
    obtain ⟨S, hS, hSA⟩ := h
    have hS0 : fx S = 0 := by simpa [pos_iff_ne_zero] using hSA
    have h0 := tableConditionedLawOn_rows_eq_zero hfix hfin R p hS hS0
    rw [h0, zero_mul]
    rw [tableConditionedLawOn_rows] at h0
    rw [h0, zero_mul]

end CountableSkeleton

end PricedGrammars
