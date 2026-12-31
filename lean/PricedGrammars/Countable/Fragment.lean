/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.ThinnedSkeleton

/-!
# Fragments of a countable skeleton: holes, fills and grafts

A *fragment* of a countable skeleton `G` at a rule `R` is a finite derivation from `R` in which any
reference may be left open, a *hole*. Its holes are the references it leaves open: the fragment
applied as one production references the rules of its holes. Plugging a derivation into every hole
(*filling*) gives a derivation of `G`; plugging a fragment into every hole (*grafting*) gives a
fragment. A fragment is the labelled fragment of a block lift, here at rules with countably many
productions, on any set of rules.

## Main definitions

* `CountableSkeleton.Fragment` — fragments at a rule: a hole, or a production with a fragment at
  every reference.
* `CountableSkeleton.Fragment.Hole`, `CountableSkeleton.Fragment.holeRule`,
  `CountableSkeleton.Fragment.holes` — the holes as a finite type, the rule of each hole, and the
  hole count `c_F(S)` as a finitely supported multiset.
* `CountableSkeleton.Fragment.holeEquiv`, `CountableSkeleton.Fragment.holeIndex` — one fixed
  enumeration of the holes at each rule by `Fin (c_F(S))`.
* `CountableSkeleton.Fragment.nodeCount`, `CountableSkeleton.Fragment.charge`,
  `CountableSkeleton.Fragment.mass` — the number of production nodes, the accumulated charge
  `Σ_u γ(p_u)` and the product `Π_u Q(p_u|R_u)` of a row function over the nodes.
* `CountableSkeleton.Fragment.fill`, `CountableSkeleton.Fragment.Matches` — plugging derivations
  into the holes, and the fragments that a derivation extends.
* `CountableSkeleton.Fragment.graft`, `CountableSkeleton.Fragment.graftAt` — plugging fragments
  into the holes, and into one hole.
* `CountableSkeleton.Fragment.ofProduction`, `CountableSkeleton.Fragment.IsNode` — the one-node
  fragment of a production, and the fragments whose root is a node.

## Main results

* `CountableSkeleton.Fragment.instCountable` — the fragments at a rule form a countable type; no
  countability of the rule type.
* `CountableSkeleton.Fragment.fill_injective` — a derivation extending a fragment determines the
  derivations at its holes.
* `CountableSkeleton.Fragment.derivMass_fill`, `CountableSkeleton.Fragment.accumulatedCharge_fill`,
  `CountableSkeleton.Fragment.nodeCount_fill` — the mass, the accumulated charge and the size of a
  fill are the fragment's times (plus) those of the derivations at its holes.
* `CountableSkeleton.Fragment.height_fill_lt` — below a node fragment every filled derivation is
  strictly lower than the fill.
* `CountableSkeleton.Fragment.matches_graft_iff` — a derivation extends a graft exactly when it
  extends the fragment with each grafted fragment extended by the derivation at its hole.
* `CountableSkeleton.Fragment.mass_graft`, `CountableSkeleton.Fragment.charge_graft`,
  `CountableSkeleton.Fragment.nodeCount_graft`, `CountableSkeleton.Fragment.holes_graft` — mass,
  charge, size and holes are multiplicative (additive) under grafting.
* `CountableSkeleton.Fragment.holes_graftAt` — grafting `H` into one hole at `X` takes that hole
  away and adds the holes of `H`.

## Modeling decisions

* **The holes as a type.** `F.Hole` is the finite type of hole positions (a path of references),
  and `F.holeRule s` the rule of the hole; at a node the references are indexed by
  `CountableSkeleton.ChildRef`, as in `CountableSkeleton.childrenEquiv`. Fills and grafts
  are functions on `F.Hole`, so no arithmetic on hole indices enters a definition.
* **Hole counts as references.** `F.holes : V →₀ ℕ` counts the holes at each rule; it is the
  reference multiset of the fragment read as one production. Holes at one rule carry no order, so
  `holeEquiv` fixes one enumeration by `Fin (F.holes S)`, chosen once per fragment and rule.
* **Masses and charges in `[0, ∞]`.** `mass` and `charge` take a row function and a charge as
  arguments; a hole contributes `1` to the mass and `0` to the charge and to the size.
* **Matching is extension.** `F.Matches τ` holds when `τ` is a fill of `F`; a hole matches every
  derivation.

## Scope

Fragments, their holes and the two pluggings only: no set of fragments, no skeleton built from
fragments and no law are treated here. Infinite derivations are not built.

## Tags

countable skeleton, fragment, hole, fill, graft, block, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} (G : CountableSkeleton.{u, v} V)

/-- A **fragment** at `R`: a hole (the bare fragment at `R`), or a production `p` of `R` with a
fragment at each of its references. -/
inductive Fragment : V → Type (max u v)
  /-- The hole at `R`. -/
  | hole (R : V) : Fragment R
  /-- A production node with a fragment at every reference. -/
  | node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment S) : Fragment R

namespace Fragment

variable {G}

theorem mem_support_of_fin {R : V} {p : G.Production R} {T : V} (i : Fin (G.mult R p T)) :
    T ∈ (G.mult R p).support :=
  Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))

/-- The **hole positions** of a fragment, a finite type: one position at a hole; at a node, a
reference with a hole position of the child there. -/
def Hole : ∀ {R : V}, G.Fragment R → Type u
  | _, .hole _ => PUnit.{u + 1}
  | _, .node p ch => Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole

/-- The **rule of a hole position**. -/
def holeRule : ∀ {R : V} (F : G.Fragment R), F.Hole → V
  | _, .hole R, _ => R
  | _, .node _ ch, s => (ch s.1.1.1 s.1.2).holeRule s.2

/-- The hole positions of a fragment form a finite type. -/
instance instFintypeHole : ∀ {R : V} (F : G.Fragment R), Fintype F.Hole
  | _, .hole _ => inferInstanceAs (Fintype PUnit)
  | _, .node p ch =>
      have := fun x : G.ChildRef p =>
        instFintypeHole (ch x.1.1 x.2)
      inferInstanceAs (Fintype (Σ x : G.ChildRef p,
        (ch x.1.1 x.2).Hole))

/-- The hole positions of a hole: exactly one. -/
instance instUniqueBareHole (R : V) : Unique (hole R : G.Fragment R).Hole :=
  inferInstanceAs (Unique PUnit)

/-- The **hole count** `c_F(S)`: the number of holes of `F` at each rule, a finitely supported
multiset of rules. -/
def holes {R : V} (F : G.Fragment R) : V →₀ ℕ :=
  ∑ s : F.Hole, Finsupp.single (F.holeRule s) 1

open Classical in
/-- The hole count at a rule is the number of hole positions at that rule. -/
theorem holes_apply {R : V} (F : G.Fragment R) (S : V) :
    F.holes S = Fintype.card {s : F.Hole // F.holeRule s = S} := by
  rw [holes, Finsupp.finsetSum_apply, Fintype.card_subtype]
  simp only [Finsupp.single_apply]
  rw [Finset.card_filter]

/-- A rule carries a hole of `F` exactly when some hole position has that rule. -/
theorem holes_ne_zero_iff {R : V} (F : G.Fragment R) (S : V) :
    F.holes S ≠ 0 ↔ ∃ s, F.holeRule s = S := by
  classical
  rw [holes_apply, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.1, s.2⟩, fun ⟨s, hs⟩ => ⟨⟨s, hs⟩⟩⟩

/-- The rule of a hole position carries a hole. -/
theorem holes_holeRule_ne_zero {R : V} (F : G.Fragment R) (s : F.Hole) :
    F.holes (F.holeRule s) ≠ 0 :=
  (F.holes_ne_zero_iff _).mpr ⟨s, rfl⟩

open Classical in
/-- The **enumeration of the holes** of `F` at `S` by `Fin (c_F(S))`: one fixed bijection, chosen
once per fragment and rule. -/
def holeEquiv {R : V} (F : G.Fragment R) (S : V) :
    {s : F.Hole // F.holeRule s = S} ≃ Fin (F.holes S) :=
  Fintype.equivFinOfCardEq (F.holes_apply S).symm

/-- The **index of a hole position** among the holes at its rule. -/
def holeIndex {R : V} (F : G.Fragment R) (s : F.Hole) : Fin (F.holes (F.holeRule s)) :=
  F.holeEquiv (F.holeRule s) ⟨s, rfl⟩

/-- The **number of production nodes** of a fragment (holes count `0`). -/
def nodeCount : ∀ {R : V}, G.Fragment R → ℕ
  | _, .hole _ => 0
  | _, .node p ch => 1 + ∑ S ∈ (G.mult _ p).support, ∑ i, nodeCount (ch S i)

/-- The **accumulated charge** `Σ_u γ(p_u)` of a fragment over its production nodes, in `[0, ∞]`. -/
def charge (γ : ∀ R, G.Production R → ℝ≥0) : ∀ {R : V}, G.Fragment R → ℝ≥0∞
  | _, .hole _ => 0
  | _, .node p ch => γ _ p + ∑ S ∈ (G.mult _ p).support, ∑ i, charge γ (ch S i)

/-- The **mass** `Π_u Q(p_u|R_u)` of a fragment under a row function: the product of the rows over
its production nodes (a hole contributes `1`). -/
def mass (Q : ∀ R, G.Production R → ℝ≥0∞) : ∀ {R : V}, G.Fragment R → ℝ≥0∞
  | _, .hole _ => 1
  | _, .node p ch => Q _ p * ∏ S ∈ (G.mult _ p).support, ∏ i, mass Q (ch S i)

/-- The **height** of a fragment: its number of levels of production nodes. -/
def height : ∀ {R : V}, G.Fragment R → ℕ
  | _, .hole _ => 0
  | _, .node p ch =>
      ((G.mult _ p).support.sup fun S => Finset.univ.sup fun i => height (ch S i)) + 1

/-- A fragment **is a node** when its root carries a production. -/
def IsNode : ∀ {R : V}, G.Fragment R → Prop
  | _, .hole _ => False
  | _, .node _ _ => True

/-- The **one-node fragment** of a production: the production with a hole at every reference. -/
def ofProduction {R : V} (p : G.Production R) : G.Fragment R := .node p fun S _ => .hole S

/-! ### Products and sums over the references of a node -/

theorem prod_ref_node {M : Type*} [CommMonoid M] {R : V} (p : G.Production R)
    (g : ∀ T, Fin (G.mult R p T) → M) :
    ∏ x : G.ChildRef p, g x.1.1 x.2 =
      ∏ S ∈ (G.mult R p).support, ∏ i, g S i := by
  rw [Fintype.prod_sigma]
  exact Finset.prod_coe_sort (G.mult R p).support fun S => ∏ i, g S i

theorem sum_ref_node {M : Type*} [AddCommMonoid M] {R : V} (p : G.Production R)
    (g : ∀ T, Fin (G.mult R p T) → M) :
    ∑ x : G.ChildRef p, g x.1.1 x.2 =
      ∑ S ∈ (G.mult R p).support, ∑ i, g S i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_coe_sort (G.mult R p).support fun S => ∑ i, g S i

/-! ### Countability -/

theorem height_child_lt {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Fragment S)
    (S : V) (i : Fin (G.mult R p S)) : (ch S i).height < (node p ch).height := by
  rw [height, Nat.lt_succ_iff]
  exact (Finset.le_sup (f := fun i => (ch S i).height) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun S => Finset.univ.sup fun i => (ch S i).height) (mem_support_of_fin i))

/-- The fragments at `R` of height at most `n` form a countable set. -/
theorem countable_setOf_height_le (n : ℕ) :
    ∀ R : V, {F : G.Fragment R | F.height ≤ n}.Countable := by
  induction n with
  | zero =>
    intro R
    refine (Set.countable_singleton (hole R)).mono ?_
    intro F hF
    cases F with
    | hole => rfl
    | node p ch => exact absurd hF (by simp [height])
  | succ n ih =>
    intro R
    have hc : ∀ S, Countable {F : G.Fragment S | F.height ≤ n} := fun S => (ih S).to_subtype
    refine ((Set.countable_singleton (hole R)).union (Set.countable_iUnion fun p : G.Production R =>
      Set.countable_range fun c : (∀ x : Σ S, Fin (G.mult R p S),
          {F : G.Fragment x.1 | F.height ≤ n}) =>
        (node p fun S i => (c ⟨S, i⟩).1 : G.Fragment R))).mono ?_
    intro F hF
    cases F with
    | hole => exact Or.inl rfl
    | node p ch =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨p, fun x => ⟨ch x.1 x.2, ?_⟩, rfl⟩)
      exact Nat.lt_succ_iff.mp ((height_child_lt p ch x.1 x.2).trans_le hF)

/-- **The fragments at a rule form a countable type.** -/
instance instCountable (R : V) : Countable (G.Fragment R) := by
  have h : (Set.univ : Set (G.Fragment R)) = ⋃ n : ℕ, {F | F.height ≤ n} := by
    ext F
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨F.height, le_rfl⟩
  exact Set.countable_univ_iff.mp
    (h ▸ Set.countable_iUnion fun n => countable_setOf_height_le n R)

/-! ### Filling -/

/-- **Plugging derivations into the holes**: the derivation that applies the fragment's
productions at its nodes and the given derivation at each hole. -/
def fill : ∀ {R : V} (F : G.Fragment R), (∀ s : F.Hole, G.Derivation (F.holeRule s)) →
    G.Derivation R
  | _, .hole _, f => f PUnit.unit
  | _, .node p ch, f => .node p fun T i =>
      (ch T i).fill fun s => f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩

/-- A fragment **matches** a derivation when the derivation is a fill of it: the derivation
extends the fragment. -/
def Matches {R : V} (F : G.Fragment R) (τ : G.Derivation R) : Prop :=
  ∃ f : ∀ s : F.Hole, G.Derivation (F.holeRule s), F.fill f = τ

/-- Two nodes applying the same production are equal only with equal children. -/
theorem _root_.PricedGrammars.CountableSkeleton.Derivation.children_eq_of_node_eq {R : V}
    (p : G.Production R)
    {a b : ∀ S, Fin (G.mult R p S) → G.Derivation S} (h : Derivation.node p a = .node p b) :
    a = b := by
  injection h

/-- **A fill determines the derivations at the holes.** -/
theorem fill_injective : ∀ {R : V} (F : G.Fragment R), Function.Injective F.fill
  | _, .hole _, f, g, h => funext fun s => by cases s; exact h
  | _, .node p ch, f, g, h => by
      have h' := Derivation.children_eq_of_node_eq p h
      funext s
      obtain ⟨⟨⟨T, hT⟩, i⟩, s⟩ := s
      have := fill_injective (ch T i) (congrFun (congrFun h' T) i)
      exact congrFun this s

theorem matches_node_iff {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Fragment S)
    (τ : G.Derivation R) :
    (node p ch).Matches τ ↔ ∃ c : ∀ S, Fin (G.mult R p S) → G.Derivation S,
      τ = .node p c ∧ ∀ S i, (ch S i).Matches (c S i) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, rfl, fun S i => ⟨_, rfl⟩⟩
  · rintro ⟨c, rfl, hc⟩
    choose f hf using hc
    refine ⟨fun s => f s.1.1.1 s.1.2 s.2, ?_⟩
    simp only [fill]
    congr 1
    funext T i
    exact hf T i

/-- A derivation is matched by the hole. -/
theorem matches_hole (R : V) (τ : G.Derivation R) : (hole R : G.Fragment R).Matches τ :=
  ⟨fun _ => τ, rfl⟩

/-- **The mass of a fill** is the fragment's mass times the masses at the holes. -/
theorem derivMass_fill (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ {R : V} (F : G.Fragment R) (f : ∀ s : F.Hole, G.Derivation (F.holeRule s)),
      G.derivMass Q (F.fill f) = F.mass Q * ∏ s, G.derivMass Q (f s)
  | _, .hole _, f => by
      rw [Fintype.prod_unique]
      exact (one_mul _).symm
  | _, .node p ch, f => by
      calc G.derivMass Q ((node p ch).fill f)
          = Q _ p * ∏ x : G.ChildRef p,
              G.derivMass Q ((ch x.1.1 x.2).fill fun t => f ⟨x, t⟩) := by
            rw [prod_ref_node p (fun T i => G.derivMass Q ((ch T i).fill fun t =>
              f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩))]
            rfl
        _ = Q _ p * ∏ x : G.ChildRef p,
              ((ch x.1.1 x.2).mass Q * ∏ t, G.derivMass Q (f ⟨x, t⟩)) := by
            congr 1
            exact Finset.prod_congr rfl fun x _ => derivMass_fill Q _ _
        _ = (node p ch).mass Q * ∏ s, G.derivMass Q (f s) := by
            rw [Finset.prod_mul_distrib, ← mul_assoc,
              prod_ref_node p (fun T i => (ch T i).mass Q)]
            congr 1
            exact (Fintype.prod_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              G.derivMass Q (f s))).symm

/-- **The accumulated charge of a fill** is the fragment's accumulated charge plus the accumulated
charges at the holes. -/
theorem accumulatedCharge_fill (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : V} (F : G.Fragment R) (f : ∀ s : F.Hole, G.Derivation (F.holeRule s)),
      (F.fill f).accumulatedCharge γ = F.charge γ + ∑ s, (f s).accumulatedCharge γ
  | _, .hole _, f => by
      rw [Fintype.sum_unique]
      exact (zero_add _).symm
  | _, .node p ch, f => by
      calc ((node p ch).fill f).accumulatedCharge γ
          = γ _ p + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).fill fun t => f ⟨x, t⟩).accumulatedCharge γ := by
            rw [sum_ref_node p (fun T i => ((ch T i).fill fun t =>
              f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩).accumulatedCharge γ)]
            rfl
        _ = γ _ p + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).charge γ + ∑ t, (f ⟨x, t⟩).accumulatedCharge γ) := by
            congr 1
            exact Finset.sum_congr rfl fun x _ => accumulatedCharge_fill γ _ _
        _ = (node p ch).charge γ + ∑ s, (f s).accumulatedCharge γ := by
            rw [Finset.sum_add_distrib, ← add_assoc,
              sum_ref_node p (fun T i => (ch T i).charge γ)]
            congr 1
            exact (Fintype.sum_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (f s).accumulatedCharge γ)).symm

/-- **The size of a fill** is the fragment's number of nodes plus the sizes at the holes. -/
theorem nodeCount_fill :
    ∀ {R : V} (F : G.Fragment R) (f : ∀ s : F.Hole, G.Derivation (F.holeRule s)),
      (F.fill f).nodeCount = F.nodeCount + ∑ s, (f s).nodeCount
  | _, .hole _, f => by
      rw [Fintype.sum_unique]
      exact (zero_add _).symm
  | _, .node p ch, f => by
      calc ((node p ch).fill f).nodeCount
          = 1 + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).fill fun t => f ⟨x, t⟩).nodeCount := by
            rw [sum_ref_node p (fun T i => ((ch T i).fill fun t =>
              f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩).nodeCount)]
            rfl
        _ = 1 + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).nodeCount + ∑ t, (f ⟨x, t⟩).nodeCount) := by
            congr 1
            exact Finset.sum_congr rfl fun x _ => nodeCount_fill _ _
        _ = (node p ch).nodeCount + ∑ s, (f s).nodeCount := by
            rw [Finset.sum_add_distrib, ← add_assoc,
              sum_ref_node p (fun T i => (ch T i).nodeCount)]
            congr 1
            exact (Fintype.sum_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (f s).nodeCount)).symm

/-- A filled derivation is no higher than the fill. -/
theorem height_fill_le :
    ∀ {R : V} (F : G.Fragment R) (f : ∀ s : F.Hole, G.Derivation (F.holeRule s)) (s : F.Hole),
      (f s).height ≤ (F.fill f).height
  | _, .hole _, _, _ => le_rfl
  | _, .node p ch, f, s =>
      (height_fill_le (ch s.1.1.1 s.1.2) (fun t => f ⟨s.1, t⟩) s.2).trans
        (Derivation.height_child_lt p (fun T i => (ch T i).fill fun t =>
          f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩) s.1.1.1 s.1.2).le

/-- **Below a node fragment every filled derivation is strictly lower than the fill.** -/
theorem height_fill_lt {R : V} (F : G.Fragment R) (hF : F.IsNode)
    (f : ∀ s : F.Hole, G.Derivation (F.holeRule s)) (s : F.Hole) :
    (f s).height < (F.fill f).height := by
  cases F with
  | hole => exact hF.elim
  | node p ch =>
    exact (height_fill_le (ch s.1.1.1 s.1.2) (fun t => f ⟨s.1, t⟩) s.2).trans_lt
      (Derivation.height_child_lt p (fun T i => (ch T i).fill fun t =>
          f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩) s.1.1.1 s.1.2)

/-! ### Grafting -/

/-- **Plugging fragments into the holes**: the fragment that keeps `F`'s production nodes and
places the given fragment at each hole. -/
def graft : ∀ {R : V} (F : G.Fragment R), (∀ s : F.Hole, G.Fragment (F.holeRule s)) →
    G.Fragment R
  | _, .hole _, f => f PUnit.unit
  | _, .node p ch, f => .node p fun T i =>
      (ch T i).graft fun s => f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩

/-- **A derivation extends a graft** exactly when it extends the fragment and each grafted fragment
is extended by the derivation filled at its hole. -/
theorem matches_graft_iff :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.Fragment (F.holeRule s))
      (τ : G.Derivation R),
      (F.graft g).Matches τ ↔ ∃ f, F.fill f = τ ∧ ∀ s, (g s).Matches (f s)
  | _, .hole _, g, τ => by
      constructor
      · intro h
        exact ⟨fun _ => τ, rfl, fun s => by cases s; exact h⟩
      · rintro ⟨f, rfl, hf⟩
        exact hf PUnit.unit
  | _, .node p ch, g, τ => by
      change (node p _).Matches τ ↔ _
      rw [matches_node_iff]
      constructor
      · rintro ⟨c, rfl, hc⟩
        have := fun T (i : Fin (G.mult _ p T)) => (matches_graft_iff (ch T i)
          (fun s => g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩) (c T i)).mp (hc T i)
        choose f hf hg using this
        refine ⟨fun s => f s.1.1.1 s.1.2 s.2, ?_, fun s => hg _ _ s.2⟩
        simp only [fill]
        congr 1
        funext T i
        exact hf T i
      · rintro ⟨f, rfl, hf⟩
        refine ⟨_, rfl, fun T i => ?_⟩
        exact (matches_graft_iff (ch T i) _ _).mpr ⟨_, rfl, fun s => hf _⟩

/-- **The mass of a graft** is the fragment's mass times the masses of the grafted fragments. -/
theorem mass_graft (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.Fragment (F.holeRule s)),
      (F.graft g).mass Q = F.mass Q * ∏ s, (g s).mass Q
  | _, .hole _, g => by
      rw [Fintype.prod_unique]
      exact (one_mul _).symm
  | _, .node p ch, g => by
      calc ((node p ch).graft g).mass Q
          = Q _ p * ∏ x : G.ChildRef p,
              ((ch x.1.1 x.2).graft fun t => g ⟨x, t⟩).mass Q := by
            rw [prod_ref_node p (fun T i => ((ch T i).graft fun t =>
              g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩).mass Q)]
            rfl
        _ = Q _ p * ∏ x : G.ChildRef p,
              ((ch x.1.1 x.2).mass Q * ∏ t, (g ⟨x, t⟩).mass Q) := by
            congr 1
            exact Finset.prod_congr rfl fun x _ => mass_graft Q _ _
        _ = (node p ch).mass Q * ∏ s, (g s).mass Q := by
            rw [Finset.prod_mul_distrib, ← mul_assoc,
              prod_ref_node p (fun T i => (ch T i).mass Q)]
            congr 1
            exact (Fintype.prod_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (g s).mass Q)).symm

/-- **The accumulated charge of a graft** is the fragment's plus those of the grafted fragments. -/
theorem charge_graft (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.Fragment (F.holeRule s)),
      (F.graft g).charge γ = F.charge γ + ∑ s, (g s).charge γ
  | _, .hole _, g => by
      rw [Fintype.sum_unique]
      exact (zero_add _).symm
  | _, .node p ch, g => by
      calc ((node p ch).graft g).charge γ
          = γ _ p + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).graft fun t => g ⟨x, t⟩).charge γ := by
            rw [sum_ref_node p (fun T i => ((ch T i).graft fun t =>
              g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩).charge γ)]
            rfl
        _ = γ _ p + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).charge γ + ∑ t, (g ⟨x, t⟩).charge γ) := by
            congr 1
            exact Finset.sum_congr rfl fun x _ => charge_graft γ _ _
        _ = (node p ch).charge γ + ∑ s, (g s).charge γ := by
            rw [Finset.sum_add_distrib, ← add_assoc,
              sum_ref_node p (fun T i => (ch T i).charge γ)]
            congr 1
            exact (Fintype.sum_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (g s).charge γ)).symm

/-- **The size of a graft** is the fragment's number of nodes plus those of the grafted
fragments. -/
theorem nodeCount_graft :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.Fragment (F.holeRule s)),
      (F.graft g).nodeCount = F.nodeCount + ∑ s, (g s).nodeCount
  | _, .hole _, g => by
      rw [Fintype.sum_unique]
      exact (zero_add _).symm
  | _, .node p ch, g => by
      calc ((node p ch).graft g).nodeCount
          = 1 + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).graft fun t => g ⟨x, t⟩).nodeCount := by
            rw [sum_ref_node p (fun T i => ((ch T i).graft fun t =>
              g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, t⟩).nodeCount)]
            rfl
        _ = 1 + ∑ x : G.ChildRef p,
              ((ch x.1.1 x.2).nodeCount + ∑ t, (g ⟨x, t⟩).nodeCount) := by
            congr 1
            exact Finset.sum_congr rfl fun x _ => nodeCount_graft _ _
        _ = (node p ch).nodeCount + ∑ s, (g s).nodeCount := by
            rw [Finset.sum_add_distrib, ← add_assoc,
              sum_ref_node p (fun T i => (ch T i).nodeCount)]
            congr 1
            exact (Fintype.sum_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (g s).nodeCount)).symm

/-- The holes of a node fragment are the holes of its children. -/
theorem holes_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Fragment S) :
    (node p ch).holes = ∑ x : G.ChildRef p,
      (ch x.1.1 x.2).holes := by
  change ∑ s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole),
    Finsupp.single ((node p ch).holeRule s) 1 = _
  rw [Fintype.sum_sigma]
  rfl

/-- **The holes of a graft** are the holes of the grafted fragments. -/
theorem holes_graft :
    ∀ {R : V} (F : G.Fragment R) (g : ∀ s : F.Hole, G.Fragment (F.holeRule s)),
      (F.graft g).holes = ∑ s, (g s).holes
  | _, .hole _, g => by
      rw [Fintype.sum_unique]
      rfl
  | _, .node p ch, g => by
      calc ((node p ch).graft g).holes
          = ∑ x : G.ChildRef p, ((ch x.1.1 x.2).graft fun t => g ⟨x, t⟩).holes :=
            holes_node p _
        _ = ∑ x : G.ChildRef p, ∑ t, (g ⟨x, t⟩).holes :=
            Finset.sum_congr rfl fun x _ => holes_graft _ _
        _ = ∑ s, (g s).holes := (Fintype.sum_sigma 
              (fun s : (Σ x : G.ChildRef p, (ch x.1.1 x.2).Hole) =>
              (g s).holes)).symm

/-- A hole has one hole, at its rule. -/
theorem holes_hole (R : V) : (hole R : G.Fragment R).holes = Finsupp.single R 1 := by
  rw [holes, Fintype.sum_unique]
  rfl

/-- The mass of a hole is `1`. -/
@[simp] theorem mass_hole (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    (hole R : G.Fragment R).mass Q = 1 := rfl

/-- The charge of a hole is `0`. -/
@[simp] theorem charge_hole (γ : ∀ R, G.Production R → ℝ≥0) (R : V) :
    (hole R : G.Fragment R).charge γ = 0 := rfl

/-- A hole has no node. -/
@[simp] theorem nodeCount_hole (R : V) : (hole R : G.Fragment R).nodeCount = 0 := rfl

/-! ### Grafting into one hole -/

/-- The fragments placed by a graft into one hole: `H` at the position `i`, a hole elsewhere. -/
def graftAtFun {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i)) :
    ∀ s : F.Hole, G.Fragment (F.holeRule s) := by
  classical
  exact fun s => if h : s = i then h ▸ H else hole _

/-- **Grafting into one hole**: `F` with the fragment `H` at the hole position `i`. -/
def graftAt {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i)) :
    G.Fragment R :=
  F.graft (F.graftAtFun i H)

theorem graftAtFun_self {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i)) :
    F.graftAtFun i H i = H := by
  simp [graftAtFun]

theorem graftAtFun_ne {R : V} (F : G.Fragment R) {i s : F.Hole} (h : s ≠ i)
    (H : G.Fragment (F.holeRule i)) : F.graftAtFun i H s = hole _ := by
  simp [graftAtFun, h]

/-- **A derivation extends a one-hole graft** exactly when it extends the fragment with `H`
extended by the derivation at the hole. -/
theorem matches_graftAt_iff {R : V} (F : G.Fragment R) (i : F.Hole)
    (H : G.Fragment (F.holeRule i)) (τ : G.Derivation R) :
    (F.graftAt i H).Matches τ ↔ ∃ f, F.fill f = τ ∧ H.Matches (f i) := by
  rw [graftAt, matches_graft_iff]
  refine exists_congr fun f => and_congr_right fun _ => ⟨fun h => ?_, fun h s => ?_⟩
  · simpa [graftAtFun_self] using h i
  · by_cases hs : s = i
    · subst hs
      rwa [graftAtFun_self]
    · rw [graftAtFun_ne F hs]
      exact matches_hole _ _

/-- The mass of a one-hole graft is the product of the two masses. -/
theorem mass_graftAt (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (F : G.Fragment R)
    (i : F.Hole)
    (H : G.Fragment (F.holeRule i)) : (F.graftAt i H).mass Q = F.mass Q * H.mass Q := by
  classical
  rw [graftAt, mass_graft, Fintype.prod_eq_single i fun s hs => by rw [graftAtFun_ne F hs]; rfl,
    graftAtFun_self]

/-- The accumulated charge of a one-hole graft is the sum of the two accumulated charges. -/
theorem charge_graftAt (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (F : G.Fragment R)
    (i : F.Hole)
    (H : G.Fragment (F.holeRule i)) : (F.graftAt i H).charge γ = F.charge γ + H.charge γ := by
  classical
  rw [graftAt, charge_graft, Fintype.sum_eq_single i fun s hs => by rw [graftAtFun_ne F hs]; rfl,
    graftAtFun_self]

/-- The size of a one-hole graft is the sum of the two sizes. -/
theorem nodeCount_graftAt {R : V} (F : G.Fragment R) (i : F.Hole)
    (H : G.Fragment (F.holeRule i)) : (F.graftAt i H).nodeCount = F.nodeCount + H.nodeCount := by
  classical
  rw [graftAt, nodeCount_graft, Fintype.sum_eq_single i fun s hs => by rw [graftAtFun_ne F hs]; rfl,
    graftAtFun_self]

/-- **The holes of a one-hole graft**: the hole at `i` is replaced by the holes of `H`. -/
theorem holes_graftAt {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i)) :
    (F.graftAt i H).holes + Finsupp.single (F.holeRule i) 1 = F.holes + H.holes := by
  classical
  rw [graftAt, holes_graft, holes, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), graftAtFun_self]
  rw [Finset.sum_congr rfl fun s hs => by
    rw [graftAtFun_ne F (Finset.ne_of_mem_erase hs), holes_hole]]
  abel

/-- A node fragment stays a node after any graft. -/
theorem IsNode.graft {R : V} {F : G.Fragment R} (hF : F.IsNode)
    (g : ∀ s : F.Hole, G.Fragment (F.holeRule s)) : (F.graft g).IsNode := by
  cases F with
  | hole => exact hF.elim
  | node p ch => trivial

/-- A one-node fragment is a node. -/
theorem isNode_ofProduction {R : V} (p : G.Production R) : (ofProduction p).IsNode := trivial

end Fragment

end CountableSkeleton

end PricedGrammars

end
