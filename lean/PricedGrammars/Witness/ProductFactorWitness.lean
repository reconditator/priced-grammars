/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.GrammarProduct

/-!
# Witness: a product's output determines neither factor

The product of two grammars along a synchronisation keeps only the synchronised pairs of
productions. On the one-rule grammars `s → a` and `s → a | b`, with the synchronisation that pairs
`a` with `a` and nothing else, the product of `s → a` with itself, of `s → a | b` with `s → a`, and
of `s → a` with `s → a | b` are one grammar up to renaming, start to start with every production's
data. So neither the first factor nor the second can be read off the product: the first factor is
recorded when a product is to be undone.

## Main definitions

* `ProductFactorWitness.terminals k` — the grammar with one rule and `k + 1` terminal productions.
* `ProductFactorWitness.firstOnly` — the synchronisation pairing the first production of each.

## Main results

* `ProductFactorWitness.product_determines_neither_factor` — the two one-rule grammars are not
  isomorphic, and the products above are.

## Modeling decisions

* Every surcharge is zero, so a pair production of any of the products carries the surcharge
  `1 + 0 + 0` of the product's convention.
* "Not isomorphic" is: no isomorphism of skeletons start to start.

## Scope

One pair of grammars and one synchronisation.

## Tags

witness, product, synchronisation, record, inverse
-/

@[expose] public section

namespace PricedGrammars

namespace ProductFactorWitness

open Skeleton

/-- **The grammar with one rule and `k + 1` terminal productions**, every surcharge zero. -/
abbrev terminals (k : ℕ) : Skeleton Unit where
  Production _ := Fin (k + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The synchronisation pairing the first productions** of `terminals j` and `terminals k`, and
nothing else. -/
def firstOnly (j k : ℕ) : Synchronization (terminals j) (terminals k) where
  refEquiv p₁ p₂ := if (p₁ : Fin (j + 1)) = 0 ∧ (p₂ : Fin (k + 1)) = 0 then
    some ⟨fun x => absurd x.2.isLt (Nat.not_lt_zero _),
      fun x => absurd x.2.isLt (Nat.not_lt_zero _),
      fun x => absurd x.2.isLt (Nat.not_lt_zero _),
      fun x => absurd x.2.isLt (Nat.not_lt_zero _)⟩
    else none

/-- In the pair graph of `firstOnly` no pair of productions references anything. -/
theorem mult_eq_zero {j k : ℕ} (R : Unit × Unit) (x : (firstOnly j k).pairGraph.Production R)
    (T : Unit × Unit) : (firstOnly j k).pairGraph.mult R x T = 0 := by
  have h := (firstOnly j k).sum_pairGraph_mult R x
  have h0 : ∑ S, (terminals j).mult R.1 x.1 S = 0 := by simp
  rw [h0, Finset.sum_eq_zero_iff] at h
  exact h T (Finset.mem_univ T)

/-- The paired family of `firstOnly` holds exactly the pair of first productions. -/
theorem mem_pairedKept_iff {j k : ℕ} (R : Unit × Unit)
    (x : (firstOnly j k).pairGraph.Production R) :
    x ∈ (firstOnly j k).pairedKept R ↔ (x.1 : Fin (j + 1)) = 0 ∧ (x.2 : Fin (k + 1)) = 0 := by
  rw [Synchronization.mem_pairedKept]
  by_cases h : (x.1 : Fin (j + 1)) = 0 ∧ (x.2 : Fin (k + 1)) = 0
  · exact iff_of_true (congrArg Option.isSome (if_pos h)) h
  · refine iff_of_false ?_ h
    rw [show (firstOnly j k).refEquiv x.1 x.2 = none from if_neg h]
    exact Bool.false_ne_true

/-- The product along `firstOnly` at the two start rules is formed. -/
theorem firstOnly_not_isProductRefused (j k : ℕ) : ¬ (firstOnly j k).IsProductRefused () () := by
  rw [Synchronization.not_isProductRefused_iff]
  exact .step ((0 : Fin (j + 1)), (0 : Fin (k + 1))) ((mem_pairedKept_iff _ _).2 ⟨rfl, rfl⟩)
    fun T hT => absurd (mult_eq_zero _ _ T) hT

/-- Each rule of the product along `firstOnly` has at most one production. -/
theorem product_production_subsingleton (j k : ℕ)
    (x : (firstOnly j k).ProductRule () () (firstOnly_not_isProductRefused j k)) :
    Subsingleton (((firstOnly j k).product () ()
      (firstOnly_not_isProductRefused j k)).Production x) := by
  refine ⟨fun e e' => Subtype.ext ?_⟩
  have h : ∀ e : ((firstOnly j k).product () () (firstOnly_not_isProductRefused j k)).Production x,
      (e.1.1 : Fin (j + 1)) = 0 ∧ (e.1.2 : Fin (k + 1)) = 0 := fun e =>
    (mem_pairedKept_iff _ e.1).1 (((firstOnly j k).pairGraph.mem_keptProductiveMask _).1 e.2).1
  exact Prod.ext ((h e).1.trans (h e').1.symm) ((h e).2.trans (h e').2.symm)

/-- **Any two of the products along `firstOnly` are one grammar up to renaming**, start to start
with every production's data. -/
theorem nonempty_skeletonIso (j k j' k' : ℕ) :
    Nonempty (((firstOnly j k).product () () (firstOnly_not_isProductRefused j k)).SkeletonIso
      ((firstOnly j' k').product () () (firstOnly_not_isProductRefused j' k'))
      ((firstOnly j k).productStart () () (firstOnly_not_isProductRefused j k))
      ((firstOnly j' k').productStart () () (firstOnly_not_isProductRefused j' k'))) := by
  have hV : ∀ j k, Subsingleton ((firstOnly j k).ProductRule () ()
      (firstOnly_not_isProductRefused j k)) := fun j k => ⟨fun x y =>
    Subtype.ext (Subsingleton.elim (α := Unit × Unit) x.1 y.1)⟩
  have hm : ∀ (j k : ℕ) x (e : ((firstOnly j k).product () ()
      (firstOnly_not_isProductRefused j k)).Production x) y,
      ((firstOnly j k).product () () (firstOnly_not_isProductRefused j k)).mult x e y = 0 :=
    fun j k x e y => mult_eq_zero x.1 e.1 y.1
  have h1 := hV j k
  have h2 := hV j' k'
  refine ⟨{
    ruleEquiv := ⟨fun _ => (firstOnly j' k').productStart () () _,
      fun _ => (firstOnly j k).productStart () () _, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩
    ruleEquiv_start := rfl
    productionEquiv := fun R =>
      ⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _,
        fun _ => (product_production_subsingleton j k R).elim _ _,
        fun _ => (product_production_subsingleton j' k' _).elim _ _⟩
    mult_eq := fun _ _ _ =>
      (hm j' k' _ _ _).trans (hm j k _ _ _).symm
    cost_eq := fun _ _ => rfl }⟩

/-- **A product's output determines neither factor.** The grammars `s → a | b` and `s → a` are not
isomorphic start to start; along the synchronisation that pairs `a` with `a` only, the product of
`s → a | b` with `s → a` and that of `s → a` with `s → a | b` are each the product of `s → a` with
itself up to renaming, start to start with every production's data. -/
theorem product_determines_neither_factor :
    IsEmpty ((terminals 1).SkeletonIso (terminals 0) () ()) ∧
    Nonempty (((firstOnly 1 0).product () () (firstOnly_not_isProductRefused 1 0)).SkeletonIso
      ((firstOnly 0 0).product () () (firstOnly_not_isProductRefused 0 0))
      ((firstOnly 1 0).productStart () () (firstOnly_not_isProductRefused 1 0))
      ((firstOnly 0 0).productStart () () (firstOnly_not_isProductRefused 0 0))) ∧
    Nonempty (((firstOnly 0 1).product () () (firstOnly_not_isProductRefused 0 1)).SkeletonIso
      ((firstOnly 0 0).product () () (firstOnly_not_isProductRefused 0 0))
      ((firstOnly 0 1).productStart () () (firstOnly_not_isProductRefused 0 1))
      ((firstOnly 0 0).productStart () () (firstOnly_not_isProductRefused 0 0))) :=
  ⟨⟨fun e => absurd (Fintype.card_congr (e.productionEquiv ())) (by simp)⟩,
    nonempty_skeletonIso 1 0 0 0, nonempty_skeletonIso 0 1 0 0⟩

end ProductFactorWitness

end PricedGrammars
