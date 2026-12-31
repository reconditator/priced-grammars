/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan

/-!
# The holes of a graft, and plugging one fragment at one hole

Grafting a fragment at every hole of another fragment (`BlockLift.Fragment.graft`, in `BlockLift`)
comes with the additivity of the number of production nodes and of the hole counts. What a count
does not give is the correspondence between the holes of the graft and those of its parts: a count
cannot *name* a hole, and naming one is what building a pointed fragment out of two pointed
fragments needs. This file adds the map carrying a hole of a grafted part to the corresponding
hole of the graft, the fact that every hole of the graft arises that way, and the concatenation of
the root-to-hole rule paths. On top of that it defines the substitution of one fragment at one
named hole, with the other holes filled by a family indexed by the rules, and reads off its number
of production nodes and its rule paths.

## Main definitions

* `BlockLift.Fragment.graftHole` — the hole of a graft that comes from a named hole of one of
  the grafted fragments.
* `BlockLift.Fragment.graftHoleEq` — the same map read through an equation naming the grafted
  fragment.
* `BlockLift.Fragment.plugFun`, `BlockLift.Fragment.plugAt` — the family that puts one fragment at
  one named hole and a rule-indexed family at every other, and the fragment it
  grafts.
* `BlockLift.Fragment.plugHole` — the hole of `plugAt` that comes from a named hole of the
  substituted fragment.
* `BlockLift.Fragment.ofProduction`, `BlockLift.Fragment.productionHole` — one production applied
  with a hole at every reference, and the hole at a named reference of it.
* `BlockLift.Fragment.bareHole` — the one hole of the bare fragment.
* `BlockLift.Fragment.productionHoleEquiv` — the references of a production as the holes of its
  one-node fragment.

## Main results

* `BlockLift.Fragment.exists_graftHole`, `BlockLift.Fragment.exists_graftHoleEq` — every hole of
  a graft is the image of a hole of one of the grafted fragments, named by the hole it was grafted
  at.
* `BlockLift.Fragment.graftHole_hole`, `BlockLift.Fragment.graftHole_node` — the two unfolding
  equations of the hole map.
* `BlockLift.Fragment.plugFun_self`, `BlockLift.Fragment.plugFun_of_ne`,
  `BlockLift.Fragment.sum_order_plugFun` — the substituting family at the named hole, at every other
  hole, and the production nodes it contributes in total when the other holes stay open.
* `BlockLift.Fragment.pathRules_graft`, `BlockLift.Fragment.pathRules_graftHoleEq` — the rules from
  the root of a graft to such a hole are the rules from the root of the outer fragment to the
  hole grafted at, followed by the rules of the grafted fragment past its own root.
* `BlockLift.Fragment.pathRules_eq_cons` — a root-to-hole rule path starts with the rule of
  the root.
* `BlockLift.Fragment.order_plugAt` — substituting one fragment at one hole and leaving every
  other hole open adds the two production-node counts.
* `BlockLift.Fragment.le_order_plugAt` — a substitution never loses production nodes.
* `BlockLift.Fragment.pathRules_plugHole` — the rule path of a substitution, concatenated.
* `BlockLift.Fragment.plugAt_hole_cases` — every hole of a substitution either comes from the
  substituted fragment or sits at a rule carrying a hole of one of the filling fragments, at some
  other hole of the outer fragment.
* `BlockLift.Fragment.order_ofProduction`, `BlockLift.Fragment.pathRules_productionHole` — the
  one-production
  fragment has one production node, and its rule paths have length two.
* `BlockLift.Fragment.eq_bareHole` — a bare fragment carries only one hole at its own rule.

## Modeling decisions

* **Pricing coordinates.** Nothing here reads a charge, a solved charge, a share or a
  probability: the file is pure combinatorics of fragments. No law is formed and no row is touched.
* **The hole map goes from the parts to the graft.** A grafted fragment's holes are holes of the
  graft, so the map has that direction; the opposite direction is the decomposition
  `exists_graftHole`, an existence statement rather than a map, because the rule at which a hole
  of the graft was grafted is not a function of the hole's own rule.
* **Equations instead of transports.** `graftHoleEq` takes an equation naming the grafted fragment
  rather than asking the caller to transport a hole along it; every lemma about it is proved
  by substituting that equation, so no transport survives in a statement.
* **The substitution compares holes classically.** `plugFun` decides whether a hole is the named
  one; the types of holes carry no decidable equality instance, so the comparison is made with the
  classical one and the definition is noncomputable; it is never used to compute a fragment.
* **The other holes are filled by a rule-indexed family.** `plugAt` takes a fragment for every
  rule and puts it at every hole other than the named one. Taking the family to be the bare
  fragments leaves those holes open, which is the case `order_plugAt` reads; taking it to be
  complete fragments completes them.

## Scope

Not proved here: that the hole map is injective (this file proves only that it is onto, which is
what naming a composite hole needs; injectivity is `BlockLift.Fragment.graftHole_injective`, in
`FragmentCut`); any statement about the hole counts of a substitution, which the additivity of the
hole counts under grafting already gives; the number of production nodes of a substitution with a
general filling family (only the lower bound `le_order_plugAt` and the exact count when the filling
family is the bare fragments); nothing about derivations, laws, sizes of
strata or spans — those are separate files.

## Tags

derivation fragment, graft, hole, substitution, rule path
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

namespace Fragment

/-! ### The holes of a graft -/

section Occurrences

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The hole of a graft named by a hole of a grafted fragment**: a hole of the fragment grafted
at the hole `t` of `β` is a hole of `β.graft f`. -/
def graftHole : ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) {T : V}
    (t : β.Hole T) {S : V}, (f T t).Hole S → (β.graft f).Hole S
  | _, .hole R, _, _, ⟨_, rfl⟩, _, x => x
  | _, .node _p ch, f, _, t, _, x =>
      Sigma.mk t.1 (Sigma.mk t.2.1
        ((ch t.1 t.2.1).graftHole
          (fun S s => f S (Sigma.mk t.1 (Sigma.mk t.2.1 s))) t.2.2 x))

/-- Grafting at the one hole of a bare fragment keeps the hole. -/
@[simp]
theorem graftHole_hole {R : V} (f : ∀ S, (Fragment.hole R : Fragment G R).Hole S → Fragment G S)
    {S : V} (x : (f R ⟨PUnit.unit, rfl⟩).Hole S) :
    (Fragment.hole R : Fragment G R).graftHole f ⟨PUnit.unit, rfl⟩ x = x := rfl

/-- Grafting below a production node prefixes the reference the graft happened under. -/
@[simp]
theorem graftHole_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S)
    (f : ∀ S, (Fragment.node p ch).Hole S → Fragment G S) {T : V}
    (t : (Fragment.node p ch).Hole T) {S : V} (x : (f T t).Hole S) :
    (Fragment.node p ch).graftHole f t x =
      ⟨t.1, t.2.1, (ch t.1 t.2.1).graftHole (fun S s => f S ⟨t.1, t.2.1, s⟩) t.2.2 x⟩ := rfl

/-- **Every hole of a graft comes from a grafted fragment**: it is the image under `graftHole` of
a hole of the fragment grafted at some hole of `β`. -/
theorem exists_graftHole : ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) {S : V}
    (y : (β.graft f).Hole S),
    ∃ (T : V) (t : β.Hole T) (x : (f T t).Hole S), β.graftHole f t x = y
  | _, .hole R, f, _, y => ⟨R, ⟨PUnit.unit, rfl⟩, y, rfl⟩
  | _, .node p ch, f, _, y => by
      obtain ⟨U, i, y'⟩ := y
      obtain ⟨T, t, x, hx⟩ := exists_graftHole (ch U i) (fun S s => f S ⟨U, i, s⟩) y'
      subst hx
      exact ⟨T, ⟨U, i, t⟩, x, rfl⟩

/-- **A root-to-hole rule path starts at the root's rule.** -/
theorem pathRules_eq_cons : ∀ {R : V} (β : Fragment G R) {S : V} (s : β.Hole S),
    ∃ l : List V, β.pathRules s = R :: l
  | _, .hole _, _, _ => ⟨[], rfl⟩
  | _, .node _ ch, _, s => ⟨(ch s.1 s.2.1).pathRules s.2.2, rfl⟩

/-- **The rule path of a graft, concatenated**: from the root of `β.graft f` down to the hole
named by a hole `x` of the fragment grafted at `t`, the rules are those from the root of `β`
down to `t`, followed by the rules of the grafted fragment past its own root. -/
theorem pathRules_graft : ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) {T : V}
    (t : β.Hole T) {S : V} (x : (f T t).Hole S),
    (β.graft f).pathRules (β.graftHole f t x) =
      β.pathRules t ++ ((f T t).pathRules x).tail
  | _, .hole R, f, _, ⟨_, rfl⟩, _, x => by
      obtain ⟨l, hl⟩ := pathRules_eq_cons (f R ⟨PUnit.unit, rfl⟩) x
      change (f R ⟨PUnit.unit, rfl⟩).pathRules x =
        [R] ++ ((f R ⟨PUnit.unit, rfl⟩).pathRules x).tail
      rw [hl]
      rfl
  | R, .node p ch, f, _, t, _, x =>
      congrArg (fun l : List V => R :: l)
        (pathRules_graft (ch t.1 t.2.1)
          (fun S s => f S (Sigma.mk t.1 (Sigma.mk t.2.1 s))) t.2.2 x)

/-- **The hole map of a graft, read through an equation** naming the fragment grafted at the
hole `t`. -/
def graftHoleEq {R T : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) (t : β.Hole T)
    {α : Fragment G T} (h : α = f T t) {S : V} (x : α.Hole S) : (β.graft f).Hole S :=
  β.graftHole f t (h ▸ x)

/-- The rule path of a graft at a named hole, read through the equation. -/
theorem pathRules_graftHoleEq {R T : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    (t : β.Hole T) {α : Fragment G T} (h : α = f T t) {S : V} (x : α.Hole S) :
    (β.graft f).pathRules (β.graftHoleEq f t h x) = β.pathRules t ++ (α.pathRules x).tail := by
  subst h
  exact pathRules_graft β f t x

/-- **The equation-carrying map `graftHoleEq` reaches every hole that `graftHole` does** from the
fragment grafted at the hole `t`. -/
theorem exists_graftHoleEq {R T : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    (t : β.Hole T) {α : Fragment G T} (h : α = f T t) {S : V} (x : (f T t).Hole S) :
    ∃ a : α.Hole S, β.graftHoleEq f t h a = β.graftHole f t x := by
  subst h
  exact ⟨x, rfl⟩

end Occurrences

/-! ### The fragment of a single production -/

section OneProduction

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The one hole of the bare fragment**, at its own rule. -/
def bareHole (R : V) : (Fragment.hole R : Fragment G R).Hole R := ⟨PUnit.unit, rfl⟩

/-- A bare fragment carries only that one hole at its own rule. -/
theorem eq_bareHole {R : V} (s : (Fragment.hole R : Fragment G R).Hole R) : s = bareHole R :=
  Subtype.ext rfl

/-- **The one-production fragment**: the production `p` applied at its own rule, with a hole at
every reference. -/
def ofProduction {R : V} (p : G.Production R) : Fragment G R := Fragment.node p fun S _
    => Fragment.hole S

/-- The one-production fragment has exactly one production node. -/
@[simp]
theorem order_ofProduction {R : V} (p : G.Production R) : (ofProduction p).order = 1 := by
  rw [ofProduction, order_node,
    Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun i _ => order_hole S, Nat.add_zero]

/-- **The hole of the one-production fragment at a named reference** of the production. -/
def productionHole {R S : V} (p : G.Production R) (i : Fin (G.mult R p S)) : (ofProduction p).Hole S
    :=
  Sigma.mk S (Sigma.mk i (bareHole S))

/-- The rule path to such a hole is the production's rule and then the child's. -/
@[simp]
theorem pathRules_productionHole {R S : V} (p : G.Production R) (i : Fin (G.mult R p S)) :
    (ofProduction p).pathRules (productionHole p i) = [R, S] := rfl

end OneProduction

/-! ### Substituting one fragment at one hole -/

section Plug

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The family that substitutes at one hole**: `α` at the named hole `t` of `β`, and `g U` at
every other hole, read at the hole's own rule. The types of holes carry no decidable equality, so
the comparison is the classical one. -/
noncomputable def plugFun {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) (U : V) (u : β.Hole U) : Fragment G U :=
  @ite _ ((⟨U, u⟩ : Σ S, β.Hole S) = ⟨T, t⟩) (Classical.propDecidable _)
    (Function.update g T α U) (g U)

/-- At the named hole the substituting family gives the substituted fragment. -/
theorem plugFun_self {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) : β.plugFun t α g T t = α := by
  rw [plugFun, if_pos rfl, Function.update_self]

/-- At every other hole the substituting family gives the value of `g` at that rule. -/
theorem plugFun_of_ne {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) {U : V} {u : β.Hole U}
    (h : (⟨U, u⟩ : Σ S, β.Hole S) ≠ ⟨T, t⟩) : β.plugFun t α g U u = g U := by
  rw [plugFun, if_neg h]

/-- **Substituting one fragment at one hole**: the fragment obtained from `β` by grafting `α` at
the named hole `t` and `g U` at every other hole. -/
noncomputable def plugAt {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) : Fragment G R :=
  β.graft (β.plugFun t α g)

/-- **The hole of a substitution named by a hole of the substituted fragment.** -/
noncomputable def plugHole {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) {S : V} (a : α.Hole S) : (β.plugAt t α g).Hole S :=
  β.graftHoleEq (β.plugFun t α g) t (plugFun_self β t α g).symm a

/-- **A substitution never loses production nodes.** -/
theorem le_order_plugAt {R T : V} (β : Fragment G R) (t : β.Hole T)
    (α : Fragment G T) (g : ∀ S : V, Fragment G S) : β.order ≤ (β.plugAt t α g).order := by
  rw [plugAt, order_graft]
  exact Nat.le_add_right _ _

/-- The production nodes of the fragments substituted by the family that leaves every other hole
open: only the named hole contributes. -/
theorem sum_order_plugFun {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T) :
    ∑ U, ∑ u : β.Hole U, (β.plugFun t α (fun S => Fragment.hole S) U u).order = α.order := by
  have hzero : ∀ (U : V) (u : β.Hole U), (⟨U, u⟩ : Σ S, β.Hole S) ≠ ⟨T, t⟩ →
      (β.plugFun t α (fun S => Fragment.hole S) U u).order = 0 := fun U u h => by
    rw [plugFun_of_ne β t α _ h, order_hole]
  have hne : ∀ u : β.Hole T, u ≠ t →
      (β.plugFun t α (fun S => Fragment.hole S) T u).order = 0 :=
    fun u hu => hzero T u fun hEq => hu (eq_of_heq (Sigma.mk.inj hEq).2)
  have hother : ∀ U : V, U ≠ T →
      ∑ u : β.Hole U, (β.plugFun t α (fun S => Fragment.hole S) U u).order = 0 :=
    fun U hU => Finset.sum_eq_zero fun u _ => hzero U u fun hEq => hU (Sigma.mk.inj hEq).1
  rw [Finset.sum_eq_single T (fun U _ hU => hother U hU)
      (fun h => absurd (Finset.mem_univ T) h), Fintype.sum_eq_single t hne, plugFun_self]

/-- **The production nodes of a substitution that leaves the other holes open**: the production
nodes of `β` and those of the substituted fragment, added. -/
theorem order_plugAt {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T) :
    (β.plugAt t α fun S => Fragment.hole S).order = β.order + α.order := by
  rw [plugAt, order_graft, sum_order_plugFun]

/-- **The rule path of a substitution, concatenated**: the rules from the root of `β` to the named
hole, then the rules of the substituted fragment past its own root. -/
theorem pathRules_plugHole {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) {S : V} (a : α.Hole S) :
    (β.plugAt t α g).pathRules (β.plugHole t α g a) =
      β.pathRules t ++ (α.pathRules a).tail :=
  pathRules_graftHoleEq β (β.plugFun t α g) t (plugFun_self β t α g).symm a

/-- **Where a hole of a substitution comes from**: either from the substituted fragment, or from
one of the filling fragments placed at some other hole of `β`. -/
theorem plugAt_hole_cases {R T : V} (β : Fragment G R) (t : β.Hole T) (α : Fragment G T)
    (g : ∀ S : V, Fragment G S) {S : V} (y : (β.plugAt t α g).Hole S) :
    (∃ a : α.Hole S, β.plugHole t α g a = y) ∨
      ∃ (U : V) (u : β.Hole U), (⟨U, u⟩ : Σ S, β.Hole S) ≠ ⟨T, t⟩ ∧ Nonempty ((g U).Hole S) := by
  obtain ⟨U, u, x, hx⟩ := exists_graftHole β (β.plugFun t α g) y
  by_cases h : (⟨U, u⟩ : Σ S, β.Hole S) = ⟨T, t⟩
  · refine Or.inl ?_
    obtain ⟨hU, hu⟩ := Sigma.mk.inj h
    subst hU
    cases eq_of_heq hu
    obtain ⟨a, ha⟩ := exists_graftHoleEq β (β.plugFun u α g) u (plugFun_self β u α g).symm x
    exact ⟨a, by rw [plugHole, ha, hx]⟩
  · exact Or.inr ⟨U, u, h, ⟨(plugFun_of_ne β t α g h) ▸ x⟩⟩

end Plug

noncomputable section ProductionHoles

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The references of a production are the holes of its one-node fragment.** -/
def productionHoleEquiv {R : V} (p : G.Production R) (S : V) :
    Fin (G.mult R p S) ≃ (Fragment.ofProduction p).Hole S :=
  Equiv.ofBijective (Fragment.productionHole p)
    ⟨fun i j h => by
      have h' := congrArg (fun s : Σ T, Σ k : Fin (G.mult R p T), (Fragment.hole T).Hole S =>
        (⟨s.1, s.2.1⟩ : Σ T, Fin (G.mult R p T))) h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2,
    fun s => by
      obtain ⟨T, i, u, h⟩ := s
      subst h
      exact ⟨i, rfl⟩⟩

@[simp]
theorem productionHoleEquiv_apply {R : V} (p : G.Production R) {S : V}
    (i : Fin (G.mult R p S)) :
    productionHoleEquiv p S i = productionHole p i := rfl

end ProductionHoles

end Fragment

end BlockLift

end PricedGrammars
