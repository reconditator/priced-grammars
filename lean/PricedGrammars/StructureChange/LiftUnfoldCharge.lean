/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.StructureChange.BlockLift

/-!
# Accumulated charge under the unfold of a block lift

The unfold `U` reads a derivation of the lifted skeleton `G[ℬ]` as a derivation of `G`, expanding
every node of a block's production into the block. This file compares the accumulated charge of a
lifted derivation under a charge `γ'` of `G[ℬ]` with the accumulated charge of its unfold under a
charge `γ` of `G`, when `γ'` agrees with `γ` on the inherited productions: equal when `γ'` charges
every block's production by the block's node sum, at most when `γ'` is at most the node sum, and
strictly less (for a derivation using a lifted production) when `γ'` is strictly below it. At
the step charge `1 + cost` on both sides the strict case always applies: a block has at least two
production nodes, so its summed step charge exceeds the one unit plus summed surcharge it costs as
a lifted production.

## Main results

* `BlockLift.derivCharge_fill` — the accumulated charge of a filled fragment is the fragment's node
  sum plus the accumulated charges placed at its holes.
* `BlockLift.derivCharge_unfold_eq`, `BlockLift.derivCharge_unfold_le`,
  `BlockLift.derivCharge_unfold_lt` — the three comparisons, and
  `BlockLift.derivCharge_unfold_comparison`, the three packaged.
* `BlockLift.Fragment.nodeSum_one_add` — the node sum of `1 + γ` over a fragment is its order
  plus the node sum of `γ`, for every production function `γ`.
* `BlockLift.derivCharge_stepCharge_unfold_lt` — for every skeleton `G` and every block set `ℬ`, a
  derivation of `G[ℬ]` using a lifted production has accumulated step charge (of `G[ℬ]`)
  strictly below the accumulated step charge (of `G`) of its unfold.

## Modeling decisions

* The comparisons are stated for arbitrary production functions `γ` of `G` and `γ'` of `G[ℬ]`; no
  sign is assumed.
* **The step charge on each side.** In `derivCharge_stepCharge_unfold_lt` the lifted derivation is
  read at the step charge of the lifted skeleton, `(liftGraph G ℬ).stepCharge`, whose surcharge
  on a block's production is the block's summed surcharge; its unfold is read at `G.stepCharge`.
  Both are `Skeleton.stepCharge`, `1 + cost`. Only the members of `ℬ` of order at least two
  become lifted productions (`BlockLift.blocksAt`), which is what makes that inequality strict.

## Scope

Only accumulated charge is compared. The strict comparison needs a derivation using a lifted
production; at the step charge it is stated for `1 + cost` only. Nothing here is said about the
surjectivity, injectivity or fibres of the unfold, nor about solved charges or shares of the lifted
skeleton. Nothing here reads the accumulated charge of a lifted derivation at the family's
expansion-neutral emphasis (`BlockLift.familyLiftNeutralDegree`) against the accumulated charge of
its unfold.

## Tags

lift, unfold, accumulated charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

/-- The node sum of `1 + γ` over a fragment is the fragment's order plus the node sum of `γ`. -/
theorem Fragment.nodeSum_one_add {V : Type*} [Fintype V] {G : Skeleton V}
    (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V} (β : Fragment G R),
      β.nodeSum (fun R p => 1 + γ R p) = (β.order : ℝ) + β.nodeSum γ := by
  intro R β
  induction β with
  | hole T => simp [Fragment.nodeSum_hole, Fragment.order_hole]
  | node p ch ih =>
    simp only [Fragment.nodeSum_node, Fragment.order_node, ih, Finset.sum_add_distrib,
      Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The accumulated charge of a filled fragment** is the node sum of the fragment plus the
accumulated charges of the derivations placed at its holes. -/
theorem derivCharge_fill (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V} (β : Fragment G R) (g : ∀ S, β.Hole S → G.Derivation S),
      derivCharge γ (β.fill g) = β.nodeSum γ + ∑ S, ∑ s : β.Hole S, derivCharge γ (g S s) := by
  intro R β
  induction β with
  | hole R =>
    intro g
    rw [Fragment.fill_hole, Fragment.nodeSum_hole, zero_add,
      Finset.sum_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.sum_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.sum_of_isEmpty _
  | node p ch ih =>
    intro g
    rw [Fragment.fill_node, derivCharge_node, Fragment.nodeSum_node, add_assoc]
    congr 1
    have key : ∀ S, ∑ s : (Fragment.node p ch).Hole S, derivCharge γ (g S s) =
        ∑ T, ∑ i, ∑ s : (ch T i).Hole S, derivCharge γ (g S ⟨T, i, s⟩) := fun S =>
      (Fintype.sum_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        derivCharge γ (g S x))).trans (Finset.sum_congr rfl fun T _ => Fintype.sum_sigma _)
    calc ∑ T, ∑ i, derivCharge γ ((ch T i).fill fun S s => g S ⟨T, i, s⟩)
        = ∑ T, ∑ i, ((ch T i).nodeSum γ +
            ∑ S, ∑ s : (ch T i).Hole S, derivCharge γ (g S ⟨T, i, s⟩)) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i _
      _ = ∑ T, ∑ i, (ch T i).nodeSum γ +
            ∑ T, ∑ i, ∑ S, ∑ s : (ch T i).Hole S, derivCharge γ (g S ⟨T, i, s⟩) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_add_distrib
      _ = ∑ T, ∑ i, (ch T i).nodeSum γ + ∑ S, ∑ s : (Fragment.node p ch).Hole S,
            derivCharge γ (g S s) := by
          congr 1
          simp_rw [key]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_comm

variable (ℬ : BlockSet G)

/-- The accumulated charge of the unfold of a node of a block's production: the block's node sum
plus the accumulated charges of the unfolds of the node's children. -/
theorem derivCharge_unfold_inr (γ : ∀ R : V, G.Production R → ℝ) {R : V} (β : blocksAt G ℬ R)
    (ch : ∀ S, Fin (β.1.frontierMult S) → (liftGraph G ℬ).Derivation S) :
    derivCharge γ (unfold G ℬ (.node (.inr β) ch)) =
      β.1.nodeSum γ + ∑ S, ∑ i, derivCharge γ (unfold G ℬ (ch S i)) := by
  rw [unfold_inr, derivCharge_fill]
  congr 1
  exact Finset.sum_congr rfl fun S _ =>
    Fintype.sum_equiv (β.1.holeEquiv S) _ _ fun _ => rfl

/-- **Accumulated charge is preserved by the unfold** when `γ'` agrees with `γ` on the inherited
productions and charges every block's production by the block's node sum under `γ`. -/
theorem derivCharge_unfold_eq (γ : G.ProdFun) (γ' : (liftGraph G ℬ).ProdFun)
    (hinl : ∀ R (p : G.Production R), γ' R (Sum.inl p) = γ R p)
    (hinr : ∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) = β.1.nodeSum γ) :
    ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R),
      derivCharge γ' τ' = derivCharge γ (unfold G ℬ τ') := by
  intro R τ'
  induction τ' with
  | node e ch ih =>
    cases e with
    | inl p =>
      exact congrArg₂ (· + ·) (hinl _ p)
        (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)
    | inr β =>
      refine Eq.trans ?_ (derivCharge_unfold_inr G ℬ γ β ch).symm
      exact congrArg₂ (· + ·) (hinr _ β)
        (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)

/-- **A lifted derivation is at most as expensive as its unfold** when `γ'` agrees with `γ` on the
inherited productions and charges every block's production at most the block's node sum. -/
theorem derivCharge_unfold_le (γ : G.ProdFun) (γ' : (liftGraph G ℬ).ProdFun)
    (hinl : ∀ R (p : G.Production R), γ' R (Sum.inl p) = γ R p)
    (hinr : ∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) ≤ β.1.nodeSum γ) :
    ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R),
      derivCharge γ' τ' ≤ derivCharge γ (unfold G ℬ τ') := by
  intro R τ'
  induction τ' with
  | node e ch ih =>
    cases e with
    | inl p =>
      exact add_le_add (hinl _ p).le
        (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i)
    | inr β =>
      refine le_of_le_of_eq ?_ (derivCharge_unfold_inr G ℬ γ β ch).symm
      exact add_le_add (hinr _ β)
        (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i)

/-- **A lifted derivation using a lifted production is strictly cheaper than its unfold** when
`γ'` agrees with `γ` on the inherited productions and charges every block's production strictly
below the block's node sum. -/
theorem derivCharge_unfold_lt (γ : G.ProdFun) (γ' : (liftGraph G ℬ).ProdFun)
    (hinl : ∀ R (p : G.Production R), γ' R (Sum.inl p) = γ R p)
    (hinr : ∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) < β.1.nodeSum γ) :
    ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R), ¬ IsBlockFree G ℬ τ' →
      derivCharge γ' τ' < derivCharge γ (unfold G ℬ τ') := by
  have hle := derivCharge_unfold_le G ℬ γ γ' hinl fun R β => (hinr R β).le
  intro R τ'
  induction τ' with
  | node e ch ih =>
    cases e with
    | inl p =>
      intro hb
      have hb' : ¬ ∀ S i, IsBlockFree G ℬ (ch S i) := hb
      obtain ⟨S, hS⟩ := not_forall.1 hb'
      obtain ⟨i, hSi⟩ := not_forall.1 hS
      refine add_lt_add_of_le_of_lt (hinl _ p).le (Finset.sum_lt_sum
        (fun T _ => Finset.sum_le_sum fun j _ => hle T (ch T j))
        ⟨S, Finset.mem_univ S, Finset.sum_lt_sum (fun j _ => hle S (ch S j))
          ⟨i, Finset.mem_univ i, ih S i hSi⟩⟩)
    | inr β =>
      intro _
      refine lt_of_lt_of_eq ?_ (derivCharge_unfold_inr G ℬ γ β ch).symm
      exact add_lt_add_of_lt_of_le (hinr _ β)
        (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => hle S (ch S i))

/-- **The three comparisons of accumulated charge under the unfold**, for a charge `γ'` of `G[ℬ]`
agreeing with `γ` on the inherited productions: preserved when `γ'` charges every block's production
by the block's node sum under `γ`, not increased when it charges each at most that, and strictly
decreased, for a derivation using a lifted production, when it charges each strictly below that. -/
theorem derivCharge_unfold_comparison :
    ∀ (γ : G.ProdFun) (γ' : (liftGraph G ℬ).ProdFun),
      (∀ R (p : G.Production R), γ' R (Sum.inl p) = γ R p) →
      ((∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) = β.1.nodeSum γ) →
        ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R),
          derivCharge γ' τ' = derivCharge γ (unfold G ℬ τ')) ∧
      ((∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) ≤ β.1.nodeSum γ) →
        ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R),
          derivCharge γ' τ' ≤ derivCharge γ (unfold G ℬ τ')) ∧
      ((∀ R (β : blocksAt G ℬ R), γ' R (Sum.inr β) < β.1.nodeSum γ) →
        ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R),
          ¬ IsBlockFree G ℬ τ' → derivCharge γ' τ' < derivCharge γ (unfold G ℬ τ')) :=
  fun γ γ' hinl => ⟨derivCharge_unfold_eq G ℬ γ γ' hinl, derivCharge_unfold_le G ℬ γ γ' hinl,
    derivCharge_unfold_lt G ℬ γ γ' hinl⟩

/-- **A lifted derivation using a lifted production is strictly cheaper than its unfold at the
step charge**: read at `1 + cost` on `G[ℬ]` and on `G`, every block saves at least one unit per
production node beyond the first. -/
theorem derivCharge_stepCharge_unfold_lt :
    ∀ (R : V) (τ' : (liftGraph G ℬ).Derivation R), ¬ IsBlockFree G ℬ τ' →
      derivCharge (liftGraph G ℬ).stepCharge τ' < derivCharge G.stepCharge (unfold G ℬ τ') := by
  refine derivCharge_unfold_lt G ℬ G.stepCharge (liftGraph G ℬ).stepCharge
    (fun R p => rfl) fun R β => ?_
  have h2 : (2 : ℝ) ≤ β.1.order := by
    exact_mod_cast ((mem_blocksAt G).mp β.2).2
  change 1 + β.1.nodeSum G.cost < β.1.nodeSum (fun R p => 1 + G.cost R p)
  rw [Fragment.nodeSum_one_add]
  linarith

end BlockLift

end PricedGrammars
