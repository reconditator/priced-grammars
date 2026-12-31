/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Countable.FragmentSkeleton
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.Skeleton.FragmentHoleGraft
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.StructureChange.LiftLaw

/-!
# A finite skeleton as a countable skeleton: fragments and block lifts

On a finite skeleton, a fragment (`BlockLift.Fragment`) is a fragment of the countable
skeleton (`CountableSkeleton.Fragment`): the same tree of productions and holes. The passage is a
bijection, its hole positions at a rule are the countable hole positions at that rule, and it
carries the size, the frontier, the node sum of a nonnegative function `γ` in place of the charge,
the product of nonnegative rows and filling. Through it the lifted skeleton of a block set
(`BlockLift.liftGraph`) is the fragment skeleton of the one-node system of the countable skeleton
with the blocks added, and the unfold of the lift is the expansion of that system.

## Main definitions

* `BlockLift.Fragment.toCountable`, `BlockLift.Fragment.ofCountable`,
  `Skeleton.toCountableFragment` — the passage of fragments to the countable skeleton, back, and
  the bijection.
* `BlockLift.Fragment.toCountableHole`, `BlockLift.Fragment.ofCountableHole`,
  `BlockLift.Fragment.holeFiberEquiv`, `BlockLift.Fragment.holeIndexEquiv` — hole positions read
  across, and the enumeration of the holes at a rule read across.
* `BlockLift.productionFragment`, `BlockLift.productionFragmentHoleEquiv` — the fragment a
  production of the lifted skeleton stands for, and its holes as the child occurrences.
* `BlockLift.toCountableBlocks`, `BlockLift.liftSystem` — the blocks as countable fragments, and
  the one-node system with the blocks added.
* `BlockLift.liftProductionEquiv`, `BlockLift.liftGraphSystemIso` — the productions of the lifted
  skeleton as the fragments of the lift system, and the isomorphism of skeletons.

## Main results

All on a finite skeleton.
* `BlockLift.Fragment.holes_toCountable`, `BlockLift.Fragment.nodeCount_toCountable` — the hole
  count is the frontier multiplicity and the size is the order.
* `BlockLift.Fragment.charge_toCountable`, `BlockLift.Fragment.mass_toCountable` — the accumulated
  charge is the node sum (`γ` nonnegative) and the mass is the product of the rows over the
  nodes (nonnegative rows), read in `[0, ∞]`.
* `BlockLift.Fragment.fill_toCountable` — filling is carried.
* `BlockLift.liftGraphSystemIso` — the lifted skeleton of any block set is, as a countable
  skeleton, the fragment skeleton of the lift system.
* `BlockLift.fragmentCharge_liftGraphSystemIso`, `BlockLift.fragmentCharge_cost_liftGraphSystemIso`
  — the accumulated charge of the system is the lifted-block charge (`γ` nonnegative) and the summed
  surcharge is the lifted surcharge field.
* `BlockLift.fragmentRows_liftGraphSystemIso` — the carried rows of the system are the products of
  nonnegative rows over the fragments.
* `BlockLift.fragmentExpand_liftGraphSystemIso` — the unfold of the lift is the expansion of the
  system, read through the isomorphism.

## Modeling decisions

* **The rules of a system are `Set.univ`.** The lifted skeleton's rules `V` are matched with the
  subtype `Set.univ` by `Equiv.Set.univ`.
* **One production, one fragment.** A base production stands for its one-node fragment, a block
  for itself; members of the block set of order below two are dropped on both sides
  (`BlockLift.blocksAt`), so no block coincides with a one-node fragment and the production
  bijection is total.
* **The holes follow both enumerations.** The finite side numbers the holes of a block by
  `BlockLift.Fragment.holeEquiv`, the countable side by `CountableSkeleton.Fragment.holeEquiv`, two
  independent fixed choices. The isomorphism matches a child occurrence with the hole the two
  enumerations assign to the same hole position, which is what makes the unfold the expansion.
* **Real data read in `[0, ∞]`.** The countable charge reads a real charge in `ℝ≥0`; a node sum of
  truncated values is the truncated node sum only for a nonnegative function in place of the charge,
  so the charge statements carry `0 ≤ γ` (the surcharge field satisfies it). Rows likewise carry
  `0 ≤ Q`.

## Scope

* Matching, occurrence, grafting, the base fragment of a lift of a lift and the chain base are not
  bridged; nor are the finite lift laws, budgets or fiber bounds.
* No finite theorem of the block lift is re-derived here from the countable side; both proofs
  stand.
* Nothing here says whether the countable lift system is a tiling (it holds the one-node
  fragments and the blocks).

## Tags

countable skeleton, finite skeleton, fragment, block lift, fragment system, isomorphism, unfold
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A fragment of a finite skeleton as a fragment of its countable skeleton**: the
same production at every node, a hole at every hole. -/
def toCountable :
    ∀ {R : V}, Fragment G R → (G.toCountableSkeleton).Fragment R
  | _, .hole R => .hole R
  | _, .node p ch => .node p fun S i => toCountable (ch S i)

/-- **A fragment of the countable skeleton as a fragment of the finite skeleton**: the same
production at every node, a hole at every hole. -/
def ofCountable :
    ∀ {R : V}, (G.toCountableSkeleton).Fragment R → Fragment G R
  | _, .hole R => .hole R
  | _, .node p ch => .node p fun S i => ofCountable (ch S i)

@[simp]
theorem toCountable_hole (R : V) :
    (Fragment.hole R : Fragment G R).toCountable = .hole R := rfl

@[simp]
theorem toCountable_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → Fragment G S) :
    (Fragment.node p ch).toCountable = .node p fun S i => (ch S i).toCountable := rfl

theorem ofCountable_toCountable :
    ∀ {R : V} (β : Fragment G R), ofCountable (β.toCountable) = β
  | _, .hole _ => rfl
  | _, .node p ch => by
      simp only [toCountable_node, ofCountable]
      congr 1
      funext S i
      exact ofCountable_toCountable (ch S i)

theorem toCountable_ofCountable :
    ∀ {R : V} (F : (G.toCountableSkeleton).Fragment R), (ofCountable F).toCountable = F
  | _, .hole _ => rfl
  | _, .node p ch => by
      simp only [ofCountable, toCountable_node]
      congr 1
      funext S i
      exact toCountable_ofCountable (ch S i)

/-! ### Hole positions -/

/-- **A hole position of a finite fragment at `S` as a hole position of its countable
fragment.** -/
def toCountableHole :
    ∀ {R : V} (β : Fragment G R) {S : V}, β.Hole S → (β.toCountable).Hole
  | _, .hole _, _, _ => PUnit.unit
  | _, .node p ch, S, s =>
      let s' : Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S := s
      (⟨⟨⟨s'.1, CountableSkeleton.Fragment.mem_support_of_fin s'.2.1⟩, s'.2.1⟩,
        toCountableHole (ch s'.1 s'.2.1) s'.2.2⟩ :
        Σ x : (G.toCountableSkeleton).ChildRef p, ((ch x.1.1 x.2).toCountable).Hole)

/-- The countable hole position of a hole position at `S` is at `S`. -/
@[simp]
theorem holeRule_toCountableHole :
    ∀ {R : V} (β : Fragment G R) {S : V} (s : β.Hole S),
      (β.toCountable).holeRule (β.toCountableHole s) = S
  | _, .hole R, S, s => (s : {_u : PUnit // R = S}).2
  | _, .node p ch, S, s =>
      holeRule_toCountableHole (ch (s : Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S).1
        (s : Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S).2.1)
        (s : Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S).2.2

/-- **A hole position of the countable fragment as a hole position of the finite fragment**, at
its rule. -/
def ofCountableHole :
    ∀ {R : V} (β : Fragment G R) (t : (β.toCountable).Hole),
      β.Hole ((β.toCountable).holeRule t)
  | _, .hole _, _ => ⟨PUnit.unit, rfl⟩
  | _, .node p ch, t =>
      let t' : Σ x : (G.toCountableSkeleton).ChildRef p, ((ch x.1.1 x.2).toCountable).Hole :=
        t
      (⟨t'.1.1.1, t'.1.2, ofCountableHole (ch t'.1.1.1 t'.1.2) t'.2⟩ :
        Σ T, Σ i : Fin (G.mult _ p T),
          (ch T i).Hole (((ch t'.1.1.1 t'.1.2).toCountable).holeRule t'.2))

theorem toCountableHole_ofCountableHole :
    ∀ {R : V} (β : Fragment G R) (t : (β.toCountable).Hole),
      β.toCountableHole (β.ofCountableHole t) = t
  | _, .hole _, _ => rfl
  | _, .node p ch, t => by
      obtain ⟨x, t⟩ := t
      change (⟨x, (ch x.1.1 x.2).toCountableHole ((ch x.1.1 x.2).ofCountableHole t)⟩ :
        Σ x : (G.toCountableSkeleton).ChildRef p, ((ch x.1.1 x.2).toCountable).Hole) =
        ⟨x, t⟩
      rw [toCountableHole_ofCountableHole (ch x.1.1 x.2) t]

theorem ofCountableHole_toCountableHole :
    ∀ {R : V} (β : Fragment G R) {S : V} (s : β.Hole S),
      (⟨_, β.ofCountableHole (β.toCountableHole s)⟩ : Σ S, β.Hole S) = ⟨S, s⟩
  | _, .hole _, _, s => by
      obtain ⟨u, h⟩ := s
      subst h
      rfl
  | _, .node p ch, S, s => by
      obtain ⟨T, i, s⟩ := s
      have key : ∀ (S' : V) (u : (ch T i).Hole S'), (⟨S', u⟩ : Σ S, (ch T i).Hole S) = ⟨S, s⟩ →
          (⟨S', (⟨T, i, u⟩ : Σ T', Σ j : Fin (G.mult _ p T'), (ch T' j).Hole S')⟩ :
            Σ S, (Fragment.node p ch).Hole S) = ⟨S, ⟨T, i, s⟩⟩ := by
        rintro S' u h
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
        obtain rfl := eq_of_heq h
        rfl
      exact key _ _ (ofCountableHole_toCountableHole (ch T i) s)

/-- **The hole positions at a rule correspond**: the hole positions of a finite fragment at `S`
are the hole positions of its countable fragment whose rule is `S`. -/
def holeFiberEquiv {R : V} (β : Fragment G R) (S : V) :
    β.Hole S ≃ {t : (β.toCountable).Hole // (β.toCountable).holeRule t = S} :=
  Equiv.ofBijective (fun s => ⟨β.toCountableHole s, β.holeRule_toCountableHole s⟩)
    ⟨fun s₁ s₂ h => by
      have h1 := congrArg (fun t => (⟨_, β.ofCountableHole t⟩ : Σ S, β.Hole S))
        (congrArg Subtype.val h)
      simp only [ofCountableHole_toCountableHole] at h1
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2,
    fun ⟨t, ht⟩ => by
      subst ht
      exact ⟨β.ofCountableHole t, Subtype.ext (β.toCountableHole_ofCountableHole t)⟩⟩

@[simp]
theorem holeFiberEquiv_apply_coe {R : V} (β : Fragment G R) {S : V}
    (s : β.Hole S) : (β.holeFiberEquiv S s).1 = β.toCountableHole s := rfl

theorem holeFiberEquiv_symm_apply {R : V} (β : Fragment G R)
    (t : (β.toCountable).Hole) :
    (β.holeFiberEquiv _).symm ⟨t, rfl⟩ = β.ofCountableHole t := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (β.toCountableHole_ofCountableHole t).symm

/-- **The enumeration of the holes at a rule, read across**: a hole position of a finite fragment
at `S` goes to the index, among the holes at `S` of its countable fragment, of its countable
hole position (`CountableSkeleton.Fragment.holeEquiv`). -/
def holeIndexEquiv {R : V} (β : Fragment G R) (S : V) :
    β.Hole S ≃ Fin ((β.toCountable).holes S) :=
  (β.holeFiberEquiv S).trans ((β.toCountable).holeEquiv S)

theorem holeIndexEquiv_symm_holeIndex {R : V} (β : Fragment G R)
    (t : (β.toCountable).Hole) :
    (β.holeIndexEquiv _).symm ((β.toCountable).holeIndex t) = β.ofCountableHole t := by
  rw [holeIndexEquiv, Equiv.symm_trans_apply, CountableSkeleton.Fragment.holeIndex,
    Equiv.symm_apply_apply, holeFiberEquiv_symm_apply]

/-! ### Counts, charges and masses -/

/-- **The holes are the frontier**: the hole count of the countable fragment at a rule is the
frontier multiplicity of the finite fragment there. -/
@[simp]
theorem holes_toCountable [DecidableEq V] {R : V} (β : Fragment G R) (S : V) :
    (β.toCountable).holes S = β.frontierMult S := by
  rw [← card_hole, Fintype.card_congr (β.holeIndexEquiv S), Fintype.card_fin]

/-- **The size is the order**: the countable fragment has as many production nodes as the finite
one. -/
@[simp]
theorem nodeCount_toCountable :
    ∀ {R : V} (β : Fragment G R), (β.toCountable).nodeCount = β.order
  | _, .hole _ => rfl
  | _, .node p ch => by
      rw [toCountable_node, CountableSkeleton.Fragment.nodeCount, order_node,
        ← sum_support_toCountableSkeleton p]
      exact congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
        nodeCount_toCountable (ch S i))

/-- **The accumulated charge is the node sum**: at a nonnegative function in place of the charge,
the summed countable charge of the countable fragment is the finite node sum read in `[0, ∞]`. -/
theorem charge_toCountable {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) :
    ∀ {R : V} (β : Fragment G R),
      (β.toCountable).charge (G.toCountableCharge γ) = ENNReal.ofReal (β.nodeSum γ)
  | _, .hole _ => by simp [toCountable_hole]
  | _, .node p ch => by
      rw [toCountable_node, CountableSkeleton.Fragment.charge, nodeSum_node,
        ENNReal.ofReal_add (hγ _ p) (Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun i _ =>
          nodeSum_nonneg hγ (ch S i)), coe_toCountableCharge]
      congr 1
      refine (sum_support_toCountableSkeleton p fun S i =>
        ((ch S i).toCountable).charge (G.toCountableCharge γ)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun S _ => Finset.sum_nonneg fun i _ =>
        nodeSum_nonneg hγ (ch S i)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nodeSum_nonneg hγ (ch S i)]
      exact Finset.sum_congr rfl fun i _ => charge_toCountable hγ (ch S i)

/-- **The mass is the own factor**: at nonnegative rows read in `[0, ∞]`, the mass of the
countable fragment is the finite product of the rows over the nodes. -/
theorem mass_toCountable {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    ∀ {R : V} (β : Fragment G R),
      (β.toCountable).mass (fun R p => ENNReal.ofReal (Q R p)) =
        ENNReal.ofReal (β.nodeProd Q)
  | _, .hole _ => by simp [toCountable_hole]
  | _, .node p ch => by
      rw [toCountable_node, CountableSkeleton.Fragment.mass, nodeProd_node,
        ENNReal.ofReal_mul (hQ _ p)]
      congr 1
      refine (prod_support_toCountableSkeleton p fun S i =>
        ((ch S i).toCountable).mass fun R p => ENNReal.ofReal (Q R p)).trans ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun S _ => Finset.prod_nonneg fun i _ =>
        nodeProd_nonneg hQ (ch S i)]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => nodeProd_nonneg hQ (ch S i)]
      exact Finset.prod_congr rfl fun i _ => mass_toCountable hQ (ch S i)

/-- A countable fragment is a node exactly when the finite fragment has a production node. -/
theorem isNode_toCountable_iff {R : V} (β : Fragment G R) :
    (β.toCountable).IsNode ↔ 1 ≤ β.order := by
  cases β with
  | hole => exact ⟨False.elim, fun h => absurd h (by simp)⟩
  | node p ch => exact ⟨fun _ => by rw [order_node]; omega, fun _ => trivial⟩

/-! ### Filling -/

/-- **Filling is carried**: the countable derivation of a filled finite fragment is the countable
fragment filled, at every countable hole position, with the countable derivation placed at the
corresponding finite hole position. -/
theorem fill_toCountable :
    ∀ {R : V} (β : Fragment G R) (g : ∀ S, β.Hole S → G.Derivation S),
      (β.fill g).toCountable =
        (β.toCountable).fill fun t => (g _ (β.ofCountableHole t)).toCountable
  | _, .hole _, _ => rfl
  | _, .node p ch, g => by
      change CountableSkeleton.Derivation.node (G := G.toCountableSkeleton) p
          (fun T (i : Fin (G.mult _ p T)) => ((ch T i).fill fun S s =>
            g S (⟨T, i, s⟩ : Σ T', Σ j : Fin (G.mult _ p T'), (ch T' j).Hole S)).toCountable) =
        CountableSkeleton.Derivation.node (G := G.toCountableSkeleton) p
          (fun T (i : Fin (G.mult _ p T)) => ((ch T i).toCountable).fill fun t =>
          (g _ (⟨T, i, (ch T i).ofCountableHole t⟩ : Σ T', Σ j : Fin (G.mult _ p T'),
            (ch T' j).Hole (((ch T i).toCountable).holeRule t))).toCountable)
      congr 1
      funext T i
      exact fill_toCountable (ch T i) _

end Fragment

end BlockLift

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The fragments of a finite skeleton are the fragments of its countable
skeleton.** -/
def toCountableFragment (R : V) :
    BlockLift.Fragment G R ≃ (G.toCountableSkeleton).Fragment R where
  toFun β := β.toCountable
  invFun F := BlockLift.Fragment.ofCountable F
  left_inv := BlockLift.Fragment.ofCountable_toCountable
  right_inv := BlockLift.Fragment.toCountable_ofCountable

@[simp]
theorem toCountableFragment_apply {R : V} (β : BlockLift.Fragment G R) :
    G.toCountableFragment R β = β.toCountable := rfl

/-- The passage of fragments to the countable skeleton is injective. -/
theorem _root_.PricedGrammars.BlockLift.Fragment.toCountable_injective (R : V) :
    Function.Injective (BlockLift.Fragment.toCountable (G := G) (R := R)) :=
  (G.toCountableFragment R).injective

end Skeleton

namespace BlockLift

open Skeleton CountableSkeleton CountableSkeleton.FragmentSystem

/-! ### One-node fragments -/

section OneNode

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The one-node fragment of a production is the one-node fragment of the countable skeleton. -/
@[simp]
theorem Fragment.toCountable_ofProduction {R : V} (p : G.Production R) :
    (Fragment.ofProduction p).toCountable = CountableSkeleton.Fragment.ofProduction p := rfl

end OneNode

/-! ### The lifted skeleton as a fragment skeleton -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

variable (G) in
/-- **The fragment a production of the lifted skeleton stands for**: the one-node fragment of a
base production, the block itself for the production of a block. -/
def productionFragment (ℬ : BlockSet G) {R : V} : (liftGraph G ℬ).Production R → Fragment G R
  | .inl p => Fragment.ofProduction p
  | .inr β => β.1

variable (G) in
/-- The child occurrences of a production of the lifted skeleton are the holes of its fragment:
the occurrences of a base production in their place, the holes of a block through its fixed
enumeration `Fragment.holeEquiv`. -/
def productionFragmentHoleEquiv (ℬ : BlockSet G) {R : V} :
    ∀ (e : (liftGraph G ℬ).Production R) (S : V),
      (productionFragment G ℬ e).Hole S ≃ Fin ((liftGraph G ℬ).mult R e S)
  | .inl p, S => (Fragment.productionHoleEquiv p S).symm
  | .inr β, S => β.1.holeEquiv S

/-- **The unfold reads every production as its fragment**: a node of the lifted skeleton unfolds
to its fragment filled with the unfolds of its children. -/
theorem unfold_node_eq_fill (ℬ : BlockSet G) {R : V} (e : (liftGraph G ℬ).Production R)
    (ch : ∀ S, Fin ((liftGraph G ℬ).mult R e S) → (liftGraph G ℬ).Derivation S) :
    unfold G ℬ (.node e ch) = (productionFragment G ℬ e).fill fun S s =>
      unfold G ℬ (ch S (productionFragmentHoleEquiv G ℬ e S s)) := by
  cases e with
  | inl p =>
    exact congrArg (Skeleton.Derivation.node (G := G) p) (funext fun S => funext fun i =>
      congrArg (fun j => unfold G ℬ (ch S j))
        ((Fragment.productionHoleEquiv p S).symm_apply_apply i).symm)
  | inr β => rfl

/-- **Distinct productions of the lifted skeleton stand for distinct fragments.** -/
theorem productionFragment_injective (ℬ : BlockSet G) (R : V) :
    Function.Injective (productionFragment G ℬ (R := R)) := by
  rintro (p | β) (q | β') h
  · simp only [productionFragment, Fragment.ofProduction] at h
    injection h with h1 h2
    subst h2
    rfl
  · have h1 := congrArg Fragment.order h
    have h2 := ((mem_blocksAt G).1 β'.2).2
    change (Fragment.ofProduction p).order = β'.1.order at h1
    rw [Fragment.order_ofProduction] at h1
    unfold Fragment.IsBlock at h2
    omega
  · have h1 := congrArg Fragment.order h
    have h2 := ((mem_blocksAt G).1 β.2).2
    change β.1.order = (Fragment.ofProduction q).order at h1
    rw [Fragment.order_ofProduction] at h1
    unfold Fragment.IsBlock at h2
    omega
  · exact congrArg Sum.inr (Subtype.ext h)

/-- **The blocks of a block set as fragments of the countable skeleton**, each at its root: the
images of the members of order at least two. -/
def toCountableBlocks (ℬ : BlockSet G) :
    Set (Σ R : V, (G.toCountableSkeleton).Fragment R) :=
  {x | ∃ β ∈ blocksAt G ℬ x.1, x.2 = β.toCountable}

omit [DecidableEq V] in
theorem toCountableBlocks_isNode (ℬ : BlockSet G) :
    ∀ x ∈ toCountableBlocks ℬ, x.2.IsNode := by
  rintro ⟨R, F⟩ ⟨β, hβ, h⟩
  have := ((mem_blocksAt G).1 hβ).2
  change F = β.toCountable at h
  rw [h]
  exact (β.isNode_toCountable_iff).2 (le_trans (by norm_num) this)

/-- **The lift as a fragment system**: the one-node system of the countable skeleton with the
blocks added. Its fragment skeleton is the lifted skeleton (`liftGraphSystemIso`). -/
def liftSystem (ℬ : BlockSet G) :
    (G.toCountableSkeleton).FragmentSystem Set.univ :=
  (oneNode (G.toCountableSkeleton)).lift (toCountableBlocks ℬ)
    (toCountableBlocks_isNode ℬ) fun _ _ _ _ => Set.mem_univ _

theorem mem_liftSystem (ℬ : BlockSet G) {R : V}
    (e : (liftGraph G ℬ).Production R) :
    (⟨R, (productionFragment G ℬ e).toCountable⟩ :
      Σ S : V, (G.toCountableSkeleton).Fragment S) ∈ (liftSystem ℬ).frags := by
  cases e with
  | inl p => exact Or.inl ⟨p, rfl⟩
  | inr β => exact Or.inr ⟨β.1, β.2, rfl⟩

/-- **The productions of the lifted skeleton are the fragments of the lift system**, rule by
rule: a production goes to the countable fragment it stands for. -/
def liftProductionEquiv (ℬ : BlockSet G) (R : V) :
    (liftGraph G ℬ).Production R ≃ (liftSystem ℬ).FragmentSet ⟨R, Set.mem_univ R⟩ :=
  Equiv.ofBijective (fun e => ⟨(productionFragment G ℬ e).toCountable, mem_liftSystem ℬ e⟩)
    ⟨fun e₁ e₂ h => productionFragment_injective ℬ R
      (Fragment.toCountable_injective R (congrArg Subtype.val h)),
    fun ⟨F, hF⟩ => by
      rcases hF with ⟨p, hp⟩ | ⟨β, hβ, hF⟩
      · exact ⟨.inl p, Subtype.ext hp.symm⟩
      · exact ⟨.inr ⟨β, hβ⟩, Subtype.ext hF.symm⟩⟩

theorem liftProductionEquiv_apply_coe (ℬ : BlockSet G) {R : V}
    (e : (liftGraph G ℬ).Production R) :
    (liftProductionEquiv ℬ R e).1 = (productionFragment G ℬ e).toCountable := rfl

/-- **The lifted skeleton is the fragment skeleton of the lift system**: the rules of `G` are the
rules of `Set.univ`, a production is the countable fragment it stands for, and the child
occurrences at `S` are matched with the holes at `S` through the fixed enumerations of the two
sides (`Fragment.holeEquiv` and `CountableSkeleton.Fragment.holeEquiv`), so that the unfold is
the expansion (`fragmentExpand_liftGraphSystemIso`). -/
def liftGraphSystemIso (ℬ : BlockSet G) :
    CountableSkeleton.SkeletonRuleIso ((liftGraph G ℬ).toCountableSkeleton)
      (fragmentSkeleton (liftSystem ℬ)) where
  ruleEquiv := (Equiv.Set.univ V).symm
  productionEquiv := liftProductionEquiv ℬ
  refEquiv _ e S :=
    (productionFragmentHoleEquiv G ℬ e S).symm.trans
      ((productionFragment G ℬ e).holeIndexEquiv S)

/-- **The accumulated charge is the lifted-block charge**: at a nonnegative function in place of the
charge, the countable accumulated charge of the fragment of every production is the lifted-block
charge read through the embedding. -/
theorem fragmentCharge_liftGraphSystemIso (ℬ : BlockSet G) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (R : V) (e : (liftGraph G ℬ).Production R) :
    fragmentCharge (G.toCountableCharge γ) (liftSystem ℬ)
        ((liftGraphSystemIso ℬ).ruleEquiv R) ((liftGraphSystemIso ℬ).productionEquiv R e) =
      (liftGraph G ℬ).toCountableCharge (liftCharge G ℬ γ) R e := by
  change (((productionFragment G ℬ e).toCountable).charge
    (G.toCountableCharge γ)).toNNReal = _
  rw [Fragment.charge_toCountable hγ]
  cases e with
  | inl p =>
    simp [productionFragment, Fragment.ofProduction, toCountableCharge, liftCharge]
    rfl
  | inr β => rfl

/-- The surcharge field of the lifted skeleton is the summed surcharge of the fragments. -/
theorem fragmentCharge_cost_liftGraphSystemIso (ℬ : BlockSet G) (R : V)
    (e : (liftGraph G ℬ).Production R) :
    fragmentCharge (G.toCountableCharge G.cost) (liftSystem ℬ)
        ((liftGraphSystemIso ℬ).ruleEquiv R) ((liftGraphSystemIso ℬ).productionEquiv R e) =
      (liftGraph G ℬ).toCountableCharge (liftGraph G ℬ).cost R e := by
  rw [fragmentCharge_liftGraphSystemIso ℬ G.cost_nonneg, liftCharge_cost]

/-- **The carried rows are the products of the rows**: at nonnegative rows read in `[0, ∞]`, the
carried row of the fragment of every production is the product of the rows over that fragment. -/
theorem fragmentRows_liftGraphSystemIso (ℬ : BlockSet G) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (R : V) (e : (liftGraph G ℬ).Production R) :
    fragmentRows (fun R p => ENNReal.ofReal (Q R p)) (liftSystem ℬ)
        ((liftGraphSystemIso ℬ).ruleEquiv R) ((liftGraphSystemIso ℬ).productionEquiv R e) =
      ENNReal.ofReal ((productionFragment G ℬ e).nodeProd Q) :=
  Fragment.mass_toCountable hQ _

/-- **The unfold is the expansion**: a derivation of the lifted skeleton, read in the fragment
skeleton of the lift system and expanded there, is the unfold read in the countable skeleton. -/
theorem fragmentExpand_liftGraphSystemIso (ℬ : BlockSet G) {R : V}
    (τ : (liftGraph G ℬ).Derivation R) :
    (fragmentExpand (liftSystem ℬ) (R := ⟨R, Set.mem_univ R⟩)
        ((liftGraphSystemIso ℬ).mapDerivation τ.toCountable) :
        (G.toCountableSkeleton).Derivation R) =
      (unfold G ℬ τ).toCountable := by
  induction τ with
  | @node R e ch ih =>
    rw [unfold_node_eq_fill, Fragment.fill_toCountable,
      Derivation.toCountable_node,
      SkeletonRuleIso.mapDerivation_node]
    refine (fragmentExpand_node _ _ _).trans ?_
    refine congrArg (CountableSkeleton.Fragment.fill _) (funext fun t => ?_)
    rw [← ih]
    refine congrArg (fragmentExpand (liftSystem ℬ)) ?_
    refine (congrFun ((liftGraphSystemIso ℬ).piCongrLeft_apply_ruleEquiv e _
      (((productionFragment G ℬ e).toCountable).holeRule t)) _).trans ?_
    congr 3
    change (productionFragmentHoleEquiv G ℬ e _)
      (((productionFragment G ℬ e).holeIndexEquiv _).symm
        (((productionFragment G ℬ e).toCountable).holeIndex t)) = _
    exact congrArg _ (Fragment.holeIndexEquiv_symm_holeIndex _ t)

end BlockLift

end PricedGrammars

end
