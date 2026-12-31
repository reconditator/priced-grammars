/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Classical.Combinatorics.FinCardSum
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.UnionMixtureLaw

/-!
# The derivations of a union from its fresh start

The union of grammars `G i` (starts `s i`) puts a fresh start rule above their disjoint sum; its
production `i` references the start of `G i` once. A derivation of `G i` is read in the union by
putting the start production `i` above it (`unionEmbed`). This file proves that this reading is
a bijection from the tagged pairs `(i, τ)` onto the derivations of the union from the fresh start,
and that it adds exactly one production node and
the charge of the start production to the accumulated charge.

## Main results

* `Skeleton.nodeCount_addStartEmbed`, `Skeleton.derivCharge_addStartEmbed` — reading a
  derivation under a fresh start keeps its number of production nodes and its accumulated charge.
* `Skeleton.addStartEmbed_bijective` — from an old rule, embedding the derivations of a
  grammar into its skeleton with a fresh start is a bijection (no hypothesis on the grammar).
* `Skeleton.nodeCount_sigmaEmbed`, `Skeleton.derivCharge_sigmaEmbed` — the same for
  reading a derivation of a summand in the disjoint sum.
* `Skeleton.exists_sigmaEmbed_eq` — every derivation of the disjoint sum from a rule of the
  summand `i` is the reading of a derivation of `G i`.
* `Skeleton.nodeCount_unionEmbed`, `Skeleton.derivCharge_unionEmbed` — the reading in
  the union has one more production node, and its accumulated charge gains the charge of the
  start production.
* `Skeleton.unionEmbed_bijective` — the tagged pairs are in bijection with the derivations
  of the union from the fresh start.

## Modeling decisions

* **Charges as production functions.** The accumulated charge is the `derivCharge`; a
  production function of the union is compared with those of the components only through its
  values, so the statements hold for every production function agreeing on the components'
  productions, and in particular for `unionProdFun`.
* **The root step through the fresh-start inverse.** Surjectivity reads the root step of
  a derivation from the fresh start with the `addStartRoot`; only the disjoint-sum half is
  proved here, by induction on the derivation.

## Scope

Of the skeleton with a fresh start, only the reading of an old rule's derivations is described;
of the union, only the derivations from the fresh start.

## Tags

union, disjoint sum, fresh start, derivation, bijection, accumulated charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

/-! ### A fresh start -/

section FreshStart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {ι : Type} [Fintype ι]
  [Nonempty ι] (target : ι → V)

/-- Reading a derivation under a fresh start keeps its number of production nodes. -/
theorem nodeCount_addStartEmbed {R : V} (τ : G.Derivation R) :
    DerivationLaw.nodeCount (G.addStartEmbed target τ) = DerivationLaw.nodeCount τ := by
  induction τ with
  | @node R p ch ih =>
    rw [addStartEmbed, DerivationLaw.nodeCount_node_sum (G := G.addStart target) (R := some R) p,
      DerivationLaw.nodeCount_node_sum, Fintype.sum_option,
      Finset.sum_of_card_zero (addStart_mult_some_none G target R p), zero_add]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ =>
      ih S k)

/-- Reading a derivation under a fresh start keeps its accumulated charge, at a production
function agreeing on the old productions. -/
theorem derivCharge_addStartEmbed {Q : G.ProdFun} {Q' : (G.addStart target).ProdFun}
    (hQ : ∀ R (p : G.Production R), Q' (some R) p = Q R p) {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge Q' (G.addStartEmbed target τ) = BlockLift.derivCharge Q τ := by
  induction τ with
  | @node R p ch ih =>
    rw [addStartEmbed, BlockLift.derivCharge_node (G := G.addStart target) Q' (R := some R) p,
      BlockLift.derivCharge_node, Fintype.sum_option,
      Finset.sum_of_card_zero (addStart_mult_some_none G target R p), zero_add, hQ]
    exact congrArg (Q R p + ·) (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ =>
      ih S k)

end FreshStart

/-! ### The disjoint sum -/

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  (G : ∀ i, Skeleton (V i))

/-- Reading a derivation of `G i` in the disjoint sum keeps its number of production nodes. -/
theorem nodeCount_sigmaEmbed (i : ι) {R : V i} (τ : (G i).Derivation R) :
    DerivationLaw.nodeCount (sigmaEmbed G i τ) = DerivationLaw.nodeCount τ := by
  induction τ with
  | @node R p ch ih =>
    rw [sigmaEmbed, DerivationLaw.nodeCount_node_sum (G := sigmaGraph G) (R := ⟨i, R⟩) p,
      DerivationLaw.nodeCount_node_sum, Fintype.sum_sigma]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun S _ =>
      Finset.sum_of_card_zero (sigmaGraph_mult_of_ne G hj R p S) _)
      (fun h => absurd (Finset.mem_univ i) h)]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine (Fin.sum_congr' _ (sigmaGraph_mult_self G i R p S).symm).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dif_pos, Coarsening.nodeCount_relabel]
    exact (ih _ _).trans (congrArg (fun k => DerivationLaw.nodeCount (ch S k)) (Fin.ext rfl))

/-- Reading a derivation of `G i` in the disjoint sum keeps its accumulated charge, at a
production function agreeing on the productions of `G i`. -/
theorem derivCharge_sigmaEmbed (i : ι) {Q : (G i).ProdFun} {Q' : (sigmaGraph G).ProdFun}
    (hQ : ∀ R (p : (G i).Production R), Q' ⟨i, R⟩ p = Q R p) {R : V i} (τ : (G i).Derivation R) :
    BlockLift.derivCharge Q' (sigmaEmbed G i τ) = BlockLift.derivCharge Q τ := by
  induction τ with
  | @node R p ch ih =>
    rw [sigmaEmbed, BlockLift.derivCharge_node (G := sigmaGraph G) Q' (R := ⟨i, R⟩) p,
      BlockLift.derivCharge_node, Fintype.sum_sigma, hQ]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun S _ =>
      Finset.sum_of_card_zero (sigmaGraph_mult_of_ne G hj R p S) _)
      (fun h => absurd (Finset.mem_univ i) h)]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine (Fin.sum_congr' _ (sigmaGraph_mult_self G i R p S).symm).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dif_pos, Coarsening.derivCharge_relabel]
    exact (ih _ _).trans (congrArg (fun k => BlockLift.derivCharge Q (ch S k)) (Fin.ext rfl))

/-- **Every derivation of the disjoint sum is read from a summand**: a derivation from the rule
`⟨i, R⟩` is the reading of a derivation of `G i` from `R`. -/
theorem exists_sigmaEmbed_eq {y : Σ i, V i} (t : (sigmaGraph G).Derivation y) :
    ∃ τ : (G y.1).Derivation y.2, sigmaEmbed G y.1 τ = t := by
  induction t with
  | @node y p ch ih =>
    choose τ hτ using ih
    obtain ⟨i, R⟩ := y
    refine ⟨.node p fun S k => τ ⟨i, S⟩ (Fin.cast (sigmaGraph_mult_self G i R p S).symm k), ?_⟩
    simp only [sigmaEmbed]
    congr 1
    funext y k
    obtain ⟨j, S⟩ := y
    by_cases h : j = i
    · subst h
      simp only [dif_pos]
      exact hτ ⟨j, S⟩ k
    · exact (Fin.cast (sigmaGraph_mult_of_ne G h R p S) k).elim0

end Sigma

/-! ### The union -/

section Union

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- **The reading in the union has one more production node**: the start production. -/
theorem nodeCount_unionEmbed (i : ι) (τ : (G i).Derivation (s i)) :
    DerivationLaw.nodeCount (unionEmbed G s i τ) = DerivationLaw.nodeCount τ + 1 := by
  have h1 : (unionGraph G s).mult none i none = 0 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i none).trans
      (if_neg (Option.some_ne_none _).symm)
  have h2 : ∀ y : Σ j, V j, y ≠ unionTarget s i → (unionGraph G s).mult none i (some y) = 0 :=
    fun y hy => (addStart_mult_none (sigmaGraph G) (unionTarget s) i (some y)).trans
      (if_neg fun h => hy (Option.some_injective _ h))
  have hone : (unionGraph G s).mult none i (some (unionTarget s i)) = 1 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i _).trans (if_pos rfl)
  rw [unionEmbed, DerivationLaw.nodeCount_node_sum (G := unionGraph G s) (R := none) i,
    Fintype.sum_option, Finset.sum_of_card_zero h1, zero_add,
    Finset.sum_eq_single (unionTarget s i) (fun y _ hy => Finset.sum_of_card_zero (h2 y hy) _)
      (fun h => absurd (Finset.mem_univ _) h),
    (Fin.sum_congr' _ hone.symm).symm, Fin.sum_univ_one]
  simp only [dif_pos]
  exact (congrArg (1 + ·) ((Coarsening.nodeCount_relabel _ _).trans
    ((nodeCount_addStartEmbed _ _ _).trans (nodeCount_sigmaEmbed G i τ)))).trans (add_comm _ _)

/-- **The reading in the union gains the charge of its start production**: at a production
function of the union agreeing with one of `G i` on the productions of `G i`, the accumulated
charge of the reading is the charge of the start production `i` plus the accumulated charge of
the derivation. -/
theorem derivCharge_unionEmbed (i : ι) {Q : (G i).ProdFun} {Q' : (unionGraph G s).ProdFun}
    (hQ : ∀ R (p : (G i).Production R), Q' (some ⟨i, R⟩) p = Q R p) (τ : (G i).Derivation (s i)) :
    BlockLift.derivCharge Q' (unionEmbed G s i τ) = Q' none i + BlockLift.derivCharge Q τ := by
  have h1 : (unionGraph G s).mult none i none = 0 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i none).trans
      (if_neg (Option.some_ne_none _).symm)
  have h2 : ∀ y : Σ j, V j, y ≠ unionTarget s i → (unionGraph G s).mult none i (some y) = 0 :=
    fun y hy => (addStart_mult_none (sigmaGraph G) (unionTarget s) i (some y)).trans
      (if_neg fun h => hy (Option.some_injective _ h))
  have hone : (unionGraph G s).mult none i (some (unionTarget s i)) = 1 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i _).trans (if_pos rfl)
  rw [unionEmbed, BlockLift.derivCharge_node (G := unionGraph G s) Q' (R := none) i,
    Fintype.sum_option, Finset.sum_of_card_zero h1, zero_add,
    Finset.sum_eq_single (unionTarget s i) (fun y _ hy => Finset.sum_of_card_zero (h2 y hy) _)
      (fun h => absurd (Finset.mem_univ _) h),
    (Fin.sum_congr' _ hone.symm).symm, Fin.sum_univ_one]
  simp only [dif_pos]
  exact congrArg (Q' none i + ·) ((Coarsening.derivCharge_relabel _ _ _).trans
    ((derivCharge_addStartEmbed (sigmaGraph G) (unionTarget s) (Q := fun x p => Q' (some x) p)
      (fun _ _ => rfl) _).trans (derivCharge_sigmaEmbed G i hQ τ)))

/-- **The reading in the union at the union's production function**: the accumulated charge at
`unionProdFun G s f f₀` of the reading of `τ` is the start charge `f₀ i` plus the accumulated
charge of `τ` at `f i`. -/
theorem derivCharge_unionEmbed_unionProdFun (f : ∀ i, (G i).ProdFun) (f₀ : ι → ℝ) (i : ι)
    (τ : (G i).Derivation (s i)) :
    BlockLift.derivCharge (unionProdFun G s f f₀) (unionEmbed G s i τ) =
      f₀ i + BlockLift.derivCharge (f i) τ :=
  derivCharge_unionEmbed G s i (fun _ _ => rfl) τ

/-- **The tagged pairs are the derivations of the union from its fresh start**: reading `(i, τ)` as
`unionEmbed G s i τ` is a bijection from the tagged pairs of an index and a derivation of `G i`
from its start onto the derivations of the union from the fresh start. -/
theorem unionEmbed_bijective :
    Function.Bijective (fun x : Σ i, (G i).Derivation (s i) => unionEmbed G s x.1 x.2) := by
  refine ⟨fun x y h => ?_, fun t => ?_⟩
  · obtain ⟨i, σ⟩ := x
    obtain ⟨j, τ⟩ := y
    by_cases hij : i = j
    · subst hij
      exact congrArg (Sigma.mk i) (unionEmbed_injective G s i h)
    · exact absurd h (unionEmbed_ne_of_ne G s hij σ τ)
  · obtain ⟨⟨i, σ⟩, hσ⟩ :=
      exists_addStartRoot_eq_some (G := sigmaGraph G) (unionTarget s) t
    obtain ⟨τ, hτ⟩ : ∃ τ : (G i).Derivation (s i), sigmaEmbed G i τ = σ :=
      exists_sigmaEmbed_eq G σ
    refine ⟨⟨i, τ⟩, ?_⟩
    change addStartNode (G := sigmaGraph G) (unionTarget s) i (sigmaEmbed G i τ) = t
    refine (congrArg (addStartNode (G := sigmaGraph G) (unionTarget s) i) hτ).trans ?_
    exact addStartRoot_injective (G := sigmaGraph G) (unionTarget s) _ t
      (addStartRoot_addStartNode (unionTarget s) i σ) hσ

section

open scoped ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {ι : Type} [Fintype ι]
  [Nonempty ι] (target : ι → V)

/-- **The derivations below a fresh start are the old derivations**: from an old rule, embedding
the derivations of `G` into the skeleton with a fresh start is a bijection. -/
theorem addStartEmbed_bijective (R : V) :
    Function.Bijective (G.addStartEmbed target (R := R)) := by
  refine ⟨G.addStartEmbed_injective target, fun τ => ⟨G.addStartForget target τ R rfl, ?_⟩⟩
  exact G.addStartForget_injective target _ τ R rfl
    (G.addStartForget_addStartEmbed target (G.addStartForget target τ R rfl))

end

end Union

end Skeleton

end PricedGrammars
