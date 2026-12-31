/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import PricedGrammars.Countable.FragmentSkeleton

/-!
# A lift at countably many blocks: at most `2^{|σ|−1}` expansions over a derivation

Lifting any set of fragments, finite or countable, keeps the bound on the number of derivations
of the lifted skeleton over one derivation `σ` of `G`: a derivation of a fragment skeleton is
fixed by `σ` together with which of `σ`'s `|σ| − 1` edges lie inside fragments. So the
expansion of every fragment system has fibres of at most `2^{|σ|−1}` elements, whatever the number
of fragments.

The edges are recorded on the *edge-marked skeleton*: the productions of `G` with one bit per
reference. The expansion of a fragment-skeleton derivation, with each reference marked by whether
its child starts a new fragment, is an injective map into the marked derivations over `σ`, and there
are at most as many of those as bit patterns on the `|σ| − 1` edges.

## Main definitions

* `CountableSkeleton.edgeMarked` — the edge-marked skeleton: a production of `G` with a bit on
  each reference.
* `CountableSkeleton.Derivation.forgetMarks` — the derivation of `G` under a marked derivation.
* `CountableSkeleton.Fragment.markFill` — a fill with each reference of a fragment node marked
  by whether the child is a hole.
* `CountableSkeleton.fragmentExpandMarked` — the expansion of a fragment-skeleton derivation with
  its fragment boundaries marked.

## Main results

* `CountableSkeleton.fragmentExpandMarked_injective` — the marked expansion is injective; any
  system.
* `CountableSkeleton.card_forgetMarks_fiber_le` — the marked derivations over `σ` are finitely
  many, at most `2^{|σ|−1}`.
* `CountableSkeleton.card_fragmentExpand_fiber_le` — **the derivations of a fragment skeleton
  over `σ` are finitely many, at most `2^{|σ|−1}`**; any system, any number of fragments.

## Modeling decisions

* **A lift is a system.** `G[ℬ]` is the fragment system of the one-node fragments and `ℬ`
  (`CountableSkeleton.FragmentSystem.lift`); the bound is stated for every fragment system.
* **Counts in `ℕ`.** The fibre is a subtype; its finiteness is part of the statement and its size
  is `Nat.card`.

## Scope

The bound on the number of expansions only. The divergence statements of a lift (the right end
of the sandwich, the visit-weighted sum) are not treated here.

## Tags

countable skeleton, lift, fragment, expansion, segmentation, count
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} (G : CountableSkeleton.{u, v} V)

/-- **The edge-marked skeleton**: at `R`, a production `p` of `G` with one bit on each reference
of `p`; the reference multiset is `p`'s. -/
abbrev edgeMarked : CountableSkeleton V where
  Production R := Σ p : G.Production R, (G.ChildRef p → Bool)
  countable _ := inferInstance
  nonempty R := ⟨⟨(G.nonempty R).some, fun _ => false⟩⟩
  mult R p := G.mult R p.1

variable {G}

/-- The derivation of `G` under a marked derivation: the marks forgotten. -/
def Derivation.forgetMarks : ∀ {R : V}, G.edgeMarked.Derivation R → G.Derivation R
  | _, .node p ch => .node p.1 fun T i => forgetMarks (ch T i)

namespace Fragment

/-- Whether a fragment is a hole. -/
def isHole : ∀ {R : V}, G.Fragment R → Bool
  | _, .hole _ => true
  | _, .node _ _ => false

theorem isHole_eq_true_iff {R : V} (F : G.Fragment R) : F.isHole = true ↔ F = .hole R := by
  cases F with
  | hole => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node p ch => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

theorem isNode_of_not_isHole {R : V} {F : G.Fragment R} (h : ¬ F.isHole = true) : F.IsNode := by
  cases F with
  | hole => exact h rfl
  | node p ch => trivial

/-- **A marked fill**: the marked derivations given at the holes, and at every node of the
fragment each reference marked by whether the fragment's child there is a hole. -/
def markFill : ∀ {R : V} (F : G.Fragment R),
    (∀ s : F.Hole, G.edgeMarked.Derivation (F.holeRule s)) → G.edgeMarked.Derivation R
  | _, .hole _, g => g PUnit.unit
  | _, .node p ch, g => .node ⟨p, fun x => (ch x.1.1 x.2).isHole⟩ fun T i =>
      (ch T i).markFill fun s => g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩

/-- Forgetting the marks of a marked fill gives the fill. -/
theorem forgetMarks_markFill :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.edgeMarked.Derivation (F.holeRule s)),
      (F.markFill g).forgetMarks = F.fill fun s => (g s).forgetMarks
  | _, .hole _, _ => rfl
  | _, .node p ch, g => by
      change Derivation.node p (fun T i => ((ch T i).markFill _).forgetMarks) = Derivation.node p _
      congr 1
      funext T i
      exact forgetMarks_markFill (ch T i) _

/-- A marked fill determines the marked derivations at the holes. -/
theorem markFill_injective : ∀ {R : V} (F : G.Fragment R), Function.Injective F.markFill
  | _, .hole _, f, g, h => funext fun s => by cases s; exact h
  | _, .node p ch, f, g, h => by
      have h' := Derivation.children_eq_of_node_eq (G := G.edgeMarked) _ h
      funext s
      exact congrFun (markFill_injective (ch s.1.1.1 s.1.2)
        (congrFun (congrFun h' s.1.1.1) s.1.2)) s.2

end Fragment

open Classical in
/-- The fragment at the root of a marked derivation: read down until the marked references. -/
def Derivation.topFragment : ∀ {R : V}, G.edgeMarked.Derivation R → G.Fragment R
  | _, .node p ch => .node p.1 fun T i =>
      if p.2 ⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩ then .hole T else topFragment (ch T i)

/-- **The root fragment of a marked fill of a node fragment is the fragment.** -/
theorem Fragment.topFragment_markFill {R : V} (F : G.Fragment R) (hF : F.IsNode)
    (g : ∀ s : F.Hole, G.edgeMarked.Derivation (F.holeRule s)) :
    (F.markFill g).topFragment = F := by
  induction F with
  | hole => exact hF.elim
  | node p ch ih =>
    change Fragment.node p (fun T i => if (ch T i).isHole then .hole T else
      ((ch T i).markFill _).topFragment) = Fragment.node p ch
    congr 1
    funext T i
    by_cases hh : (ch T i).isHole = true
    · rw [if_pos hh]
      exact ((Fragment.isHole_eq_true_iff _).mp hh).symm
    · rw [if_neg hh]
      exact ih T i (Fragment.isNode_of_not_isHole hh) _

variable {W : Set V}

/-- **The marked expansion** of a fragment-skeleton derivation: the expansion, with each reference
marked by whether its child starts a new fragment. -/
def fragmentExpandMarked (K : G.FragmentSystem W) :
    ∀ {R : W}, (fragmentSkeleton K).Derivation R → G.edgeMarked.Derivation R
  | _, .node F ch => F.1.markFill fun s =>
      fragmentExpandMarked K (ch ⟨F.1.holeRule s, F.holeRule_mem s⟩
        (FragmentSystem.childIndex F s))

/-- Forgetting the marks of the marked expansion gives the expansion. -/
theorem forgetMarks_fragmentExpandMarked (K : G.FragmentSystem W) {R : W}
    (d : (fragmentSkeleton K).Derivation R) :
    (fragmentExpandMarked K d).forgetMarks = fragmentExpand K d := by
  induction d with
  | node F ch ih =>
    change (F.1.markFill _).forgetMarks = F.1.fill _
    rw [Fragment.forgetMarks_markFill]
    congr 1
    funext s
    exact ih _ _

/-- **The marked expansion is injective**, for every fragment system. -/
theorem fragmentExpandMarked_injective (K : G.FragmentSystem W) (R : W) :
    Function.Injective (fragmentExpandMarked K (R := R)) := by
  intro d₁
  induction d₁ with
  | node F₁ ch₁ ih =>
    intro d₂ he
    cases d₂ with
    | node F₂ ch₂ =>
      change F₁.1.markFill _ = F₂.1.markFill _ at he
      have h1 := congrArg Derivation.topFragment he
      rw [Fragment.topFragment_markFill _ F₁.isNode, Fragment.topFragment_markFill _ F₂.isNode]
        at h1
      obtain rfl : F₁ = F₂ := Subtype.ext h1
      have hg := Fragment.markFill_injective _ he
      congr 1
      refine ((fragmentSkeleton K).childrenEquiv F₁).injective (funext fun x => ?_)
      obtain ⟨s, rfl⟩ := (FragmentSystem.holeChildEquiv F₁).surjective x
      exact ih _ _ (congrFun hg s)

/-- **The marked derivations over `σ`** are finitely many, at most `2^{|σ|−1}`: one bit per
edge. -/
theorem card_forgetMarks_fiber_le :
    ∀ {R : V} (τ : G.Derivation R),
      Finite {m : G.edgeMarked.Derivation R // m.forgetMarks = τ} ∧
        Nat.card {m : G.edgeMarked.Derivation R // m.forgetMarks = τ} ≤ 2 ^ (τ.nodeCount - 1)
  | _, .node p ch => by
      have ih := fun x : G.ChildRef p => card_forgetMarks_fiber_le (ch x.1.1 x.2)
      have hfin : ∀ x : G.ChildRef p,
          Finite {m : G.edgeMarked.Derivation x.1.1 // m.forgetMarks = ch x.1.1 x.2} :=
        fun x => (ih x).1
      let f : (G.ChildRef p → Bool) × (∀ x : G.ChildRef p,
          {m : G.edgeMarked.Derivation x.1.1 // m.forgetMarks = ch x.1.1 x.2}) →
          {m : G.edgeMarked.Derivation _ // m.forgetMarks = .node p ch} := fun q =>
        ⟨.node ⟨p, q.1⟩ fun T i => (q.2 ⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩).1, by
          change Derivation.node p _ = _
          congr 1
          funext T i
          exact (q.2 ⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩).2⟩
      have hsurj : Function.Surjective f := by
        rintro ⟨m, hm⟩
        cases m with
        | node pb mc =>
          obtain ⟨p', b⟩ := pb
          change Derivation.node p' _ = _ at hm
          injection hm with _ hp
          subst hp
          have hc := Derivation.children_eq_of_node_eq _ hm
          exact ⟨⟨b, fun x => ⟨mc x.1.1 x.2, congrFun (congrFun hc x.1.1) x.2⟩⟩, rfl⟩
      refine ⟨Finite.of_surjective f hsurj, (Nat.card_le_card_of_surjective f hsurj).trans ?_⟩
      rw [Nat.card_prod, Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool, Nat.card_eq_fintype_card (α := G.ChildRef p)]
      have hle : ∏ x : G.ChildRef p,
          Nat.card {m : G.edgeMarked.Derivation x.1.1 // m.forgetMarks = ch x.1.1 x.2} ≤
            ∏ x : G.ChildRef p, 2 ^ ((ch x.1.1 x.2).nodeCount - 1) :=
        Finset.prod_le_prod' fun x _ => (ih x).2
      refine (Nat.mul_le_mul_left _ hle).trans (le_of_eq ?_)
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun x _ => (show 2 * 2 ^ ((ch x.1.1 x.2).nodeCount - 1) =
          2 ^ (ch x.1.1 x.2).nodeCount by
            rw [← pow_succ', Nat.sub_add_cancel (ch x.1.1 x.2).one_le_nodeCount]),
        Finset.prod_pow_eq_pow_sum, Derivation.nodeCount_node,
        Fragment.sum_ref_node p (fun T i => (ch T i).nodeCount), Nat.add_sub_cancel_left]

/-- **At most `2^{|σ|−1}` expansions over `σ`.** For every fragment system — in particular a lift
of `G` at any set of fragments, finite or countable — the derivations of the fragment skeleton
expanding to a derivation `σ` of `G` are finitely many, at most `2^{|σ|−1}`. -/
theorem card_fragmentExpand_fiber_le (K : G.FragmentSystem W) {R : W} (τ : G.Derivation R) :
    Finite {d : (fragmentSkeleton K).Derivation R // fragmentExpand K d = τ} ∧
      Nat.card {d : (fragmentSkeleton K).Derivation R // fragmentExpand K d = τ} ≤
        2 ^ (τ.nodeCount - 1) := by
  obtain ⟨hfin, hcard⟩ := card_forgetMarks_fiber_le τ
  let f : {d : (fragmentSkeleton K).Derivation R // fragmentExpand K d = τ} →
      {m : G.edgeMarked.Derivation R // m.forgetMarks = τ} := fun d =>
    ⟨fragmentExpandMarked K d.1, (forgetMarks_fragmentExpandMarked K d.1).trans d.2⟩
  have hinj : Function.Injective f := fun d₁ d₂ h =>
    Subtype.ext (fragmentExpandMarked_injective K R (congrArg Subtype.val h))
  exact ⟨Finite.of_injective f hinj, (Nat.card_le_card_of_injective f hinj).trans hcard⟩

end CountableSkeleton

end PricedGrammars

end
