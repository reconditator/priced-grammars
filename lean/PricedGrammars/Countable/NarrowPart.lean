/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.WeightTable

/-!
# The narrowed live part of a weight table on a countable skeleton

A rule *can finish* under a weight table `ω` when its tree total is nonzero: exactly when some
finite derivation from it applies a production of positive weight at every node. The *productive
table* of `ω` keeps `ω` on the productions every child of which can finish and puts `0` on the
others; it has the derivation masses, the tree totals and the named-law rows of `ω`. A rule is
*kept* from a start `s` when `s` reaches it through productions of positive weight whose every child
can finish, that is, through the productions of positive weight of the productive table. The
*narrowed live part* is the live part of the productive table: it is formed as soon as the start can
finish, with no hypothesis on any other rule, and from a start whose tree total is also finite the
named law on it is strictly positive and finishes, and, at every charge with a floor under which it
has finite expected charge, exactly one exact share profile prices to it
(`CountableSkeleton.door_narrowLaw`).

## Main definitions

* `CountableSkeleton.WithinSupport` — a derivation applying a production of positive weight at
  every node.
* `CountableSkeleton.ChildrenFinish` — every rule a production refers to can finish.
* `CountableSkeleton.productiveTable` — the productive table of a weight table.
* `CountableSkeleton.IsKept` — the rules kept from a start.
* `CountableSkeleton.narrowPart`, `CountableSkeleton.narrowTable`, `CountableSkeleton.narrowLaw` —
  the narrowed live part, the table read on it, and the named law on it.

## Main results

* `CountableSkeleton.canFinish_iff_exists_withinSupport` — a rule has nonzero tree total exactly
  when some derivation from it stays within the support; any table.
* `CountableSkeleton.derivMass_productiveTable`,
  `CountableSkeleton.extinctionVector_productiveTable`,
  `CountableSkeleton.extinctionDualRows_productiveTable` — the productive table has the masses,
  tree totals and named-law rows of the table; any table.
* `CountableSkeleton.canFinish_iff_exists_kept`, `CountableSkeleton.refused_iff` — a rule can
  finish exactly when the productive table is nonzero on one of its productions; the narrowed part
  is not formed exactly when the start's tree total is zero.
* `CountableSkeleton.isKept_iff` — the kept rules are those reached through productions of
  positive weight whose every child can finish.
* `CountableSkeleton.IsKept.canFinish`, `CountableSkeleton.IsKept.ne_top` — from a start of nonzero
  (finite) tree total, every kept rule has nonzero (finite) tree total.
* `CountableSkeleton.h0_iff` — every live rule can finish exactly when the start can finish and
  every live rule is kept: the live part's hypothesis is "formed and drops nothing".
* `CountableSkeleton.extinctionVector_narrowTable`, `CountableSkeleton.narrowLaw_rows_apply` — the
  narrowed part carries the tree totals and the named-law rows of `ω` at every kept rule.
* `CountableSkeleton.door_narrowLaw` — the door on the narrowed part: of the tree totals only the
  start's is asked to be nonzero and finite; the profile is given at every charge with a floor and
  finite expected charge.

## Modeling decisions

* **The narrowed part is the live part of the productive table.** It is built by the live-part
  constructor `CountableSkeleton.livePart` at the productive table, whose hypothesis (every live
  rule has nonzero tree total) holds there from the start alone
  (`CountableSkeleton.extinctionVector_ne_zero_of_isLive_productiveTable`).
* **The productive table** puts the weight `0` on a production with a child of zero tree total; no
  derivation mass, tree total or named-law row changes, so nothing the table measures is edited.
* **Weights in `[0, ∞]`.** Every table is a row function in `[0, ∞]`; the named law of a table is a
  reading where its tree totals are finite and nonzero.

## Scope

* The narrowed part is formed from a start of nonzero tree total; at a start of zero tree total it
  is not formed (`CountableSkeleton.refused_iff` says when that happens).
* The named law and the door are stated where the start's tree total is also finite; a start of
  infinite tree total is not treated here.
* Sums over the derivations of the narrowed part are not stated here.

## Tags

live part, productive table, kept rule, can finish, tree total, named law, door
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The productive table -/

section ProductiveTable

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
open Classical in
/-- **The productive table** of a weight table `ω`: the weight `ω(p)` on a production all of whose
children have nonzero tree total, and `0` on a production with a child of zero tree total. -/
def productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => if (G.mult R p).prod (fun S k => G.extinctionVector ω S ^ k) = 0 then 0 else ω R p

theorem derivMass_eq_zero_of_extinctionVector_eq_zero {ω : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hR : G.extinctionVector ω R = 0) (τ : G.Derivation R) : G.derivMass ω τ = 0 :=
  le_antisymm (le_trans (ENNReal.le_tsum (f := fun τ => G.derivMass ω τ) τ)
    ((tsum_derivMass ω R).trans hR).le) zero_le

/-- **The productive table has the derivation masses of the table**; any table. -/
theorem derivMass_productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) : G.derivMass (G.productiveTable ω) τ = G.derivMass ω τ := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node, derivMass_node]
    simp_rw [ih]
    unfold productiveTable
    split_ifs with h
    · rw [Finsupp.prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨S, hS, hS0⟩ := h
      have hZ : G.extinctionVector ω S = 0 :=
        pow_eq_zero_iff (Finsupp.mem_support_iff.mp hS) |>.mp hS0
      have hpos : 0 < G.mult R p S := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hS)
      have hi : (⟨0, hpos⟩ : Fin (G.mult R p S)) ∈ Finset.univ := Finset.mem_univ _
      rw [zero_mul, Finset.prod_eq_zero hS (Finset.prod_eq_zero hi
        (derivMass_eq_zero_of_extinctionVector_eq_zero hZ _)), mul_zero]
    · rfl

/-- **The productive table has the tree totals of the table**; any table. -/
theorem extinctionVector_productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) :
    G.extinctionVector (G.productiveTable ω) = G.extinctionVector ω := by
  funext R
  rw [← tsum_derivMass, ← tsum_derivMass]
  exact tsum_congr fun τ => derivMass_productiveTable ω τ

/-- **The productive table has the named-law rows of the table**; any table. -/
theorem extinctionDualRows_productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) :
    G.extinctionDualRows (G.productiveTable ω) = G.extinctionDualRows ω := by
  funext R p
  rw [extinctionDualRows_apply, extinctionDualRows_apply, extinctionVector_productiveTable]
  unfold productiveTable
  split_ifs with h
  · simp [h]
  · rfl

/-- **Every live rule of the productive table has nonzero tree total** when the start has. -/
theorem extinctionVector_ne_zero_of_isLive_productiveTable {ω : ∀ R, G.Production R → ℝ≥0∞}
    {s : V} (hs : G.extinctionVector ω s ≠ 0) :
    ∀ R, G.IsLive (G.productiveTable ω) s R → G.extinctionVector (G.productiveTable ω) R ≠ 0 := by
  intro R hR
  rw [extinctionVector_productiveTable]
  induction hR with
  | refl => exact hs
  | @tail b c _ hbc _ =>
    obtain ⟨p, hp, hc⟩ := hbc
    have hprod : (G.mult b p).prod (fun S k => G.extinctionVector ω S ^ k) ≠ 0 := by
      intro h
      exact hp (if_pos h)
    rw [Finsupp.prod] at hprod
    exact fun h => Finset.prod_ne_zero_iff.mp hprod c (Finsupp.mem_support_iff.mpr hc)
      (by rw [h, zero_pow hc])

end ProductiveTable

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Can finish -/

/-- A derivation stays **within the support** of `ω` when every node applies a production of
positive weight. -/
def WithinSupport (ω : ∀ R, G.Production R → ℝ≥0∞) : ∀ {R : V}, G.Derivation R → Prop
  | _, .node p ch => ω _ p ≠ 0 ∧ ∀ S i, WithinSupport ω (ch S i)

/-- A derivation has nonzero weight exactly when it stays within the support. -/
theorem derivMass_ne_zero_iff (ω : ∀ R, G.Production R → ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    G.derivMass ω τ ≠ 0 ↔ WithinSupport ω τ := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node, WithinSupport, mul_ne_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun S i => (ih S i).1 ?_⟩
      have hS : S ∈ (G.mult _ p).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos i))
      exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h2 S hS) i
        (Finset.mem_univ _)
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Finset.prod_ne_zero_iff.mpr fun S _ =>
        Finset.prod_ne_zero_iff.mpr fun i _ => (ih S i).2 (h2 S i)⟩

/-- **The two readings of "can finish" agree**: a rule has nonzero tree total exactly when some
finite derivation from it stays within the support. -/
theorem canFinish_iff_exists_withinSupport (ω : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.extinctionVector ω R ≠ 0 ↔ ∃ τ : G.Derivation R, WithinSupport ω τ := by
  rw [← tsum_derivMass, Ne, ENNReal.tsum_eq_zero]
  push Not
  exact exists_congr fun τ => derivMass_ne_zero_iff ω τ

/-! ### The productive table, production by production -/

/-- Every rule a production refers to **can finish**: it has nonzero tree total. -/
def ChildrenFinish (ω : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) : Prop :=
  ∀ T, G.mult R p T ≠ 0 → G.extinctionVector ω T ≠ 0

/-- The product of the powers of `g` over a production's references is nonzero exactly when `g` is
nonzero at every rule the production refers to. -/
theorem prod_ne_zero_iff (g : V → ℝ≥0∞) (R : V) (p : G.Production R) :
    (G.mult R p).prod (fun S k => g S ^ k) ≠ 0 ↔ ∀ T, G.mult R p T ≠ 0 → g T ≠ 0 := by
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  refine forall_congr' fun T => ?_
  rw [Finsupp.mem_support_iff]
  exact imp_congr_right fun hT => pow_ne_zero_iff hT

/-- The productive table is nonzero on a production exactly when the production has positive
weight and every child of it can finish. -/
theorem productiveTable_ne_zero_iff (ω : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.productiveTable ω R p ≠ 0 ↔ ω R p ≠ 0 ∧ ChildrenFinish ω R p := by
  unfold productiveTable
  split_ifs with h
  · exact ⟨fun h' => absurd rfl h', fun ⟨_, hc⟩ => absurd h ((prod_ne_zero_iff _ R p).mpr hc)⟩
  · exact ⟨fun h1 => ⟨h1, (prod_ne_zero_iff _ R p).mp h⟩, And.left⟩

/-- Below the tree total of `ω`, a term of the tree system reads the same in the productive
table. -/
theorem term_productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) {z : V → ℝ≥0∞}
    (hz : z ≤ G.extinctionVector ω) (R : V) (p : G.Production R) :
    G.productiveTable ω R p * (G.mult R p).prod (fun S k => z S ^ k) =
      ω R p * (G.mult R p).prod (fun S k => z S ^ k) := by
  unfold productiveTable
  split_ifs with h
  · have : (G.mult R p).prod (fun S k => z S ^ k) = 0 := by
      by_contra hne
      refine (prod_ne_zero_iff _ R p).mpr (fun T hT hZ => ?_) h
      exact (prod_ne_zero_iff z R p).mp hne T hT
        (nonpos_iff_eq_zero.mp ((hz T).trans hZ.le))
    rw [this, mul_zero, mul_zero]
  · rfl

/-- Below the tree total of `ω`, the generating map of the productive table is that of `ω`. -/
theorem generatingMap_productiveTable (ω : ∀ R, G.Production R → ℝ≥0∞) {z : V → ℝ≥0∞}
    (hz : z ≤ G.extinctionVector ω) :
    G.generatingMap (G.productiveTable ω) z = G.generatingMap ω z :=
  funext fun R => by
    rw [generatingMap_apply, generatingMap_apply]
    exact tsum_congr fun p => term_productiveTable ω hz R p

/-- **A rule can finish exactly when the productive table is nonzero on one of its
productions.** -/
theorem canFinish_iff_exists_kept (ω : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.extinctionVector ω R ≠ 0 ↔ ∃ p, G.productiveTable ω R p ≠ 0 := by
  constructor
  · intro h
    rw [← extinctionVector_productiveTable] at h
    exact exists_ne_zero_of_extinctionVector_ne_zero h
  · rintro ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := (productiveTable_ne_zero_iff ω R p).mp hp
    intro hZ
    have hterm : ω R p * (G.mult R p).prod (fun S k => G.extinctionVector ω S ^ k) ≠ 0 :=
      mul_ne_zero h1 ((prod_ne_zero_iff _ R p).mpr h2)
    refine hterm (nonpos_iff_eq_zero.mp ?_)
    calc _ ≤ ∑' q, ω R q * (G.mult R q).prod (fun S k => G.extinctionVector ω S ^ k) :=
          ENNReal.le_tsum p
      _ = G.extinctionVector ω R := by
          rw [← generatingMap_apply, generatingMap_extinctionVector]
      _ = 0 := hZ

/-- **The refusal**: the productive table is zero on every production of the start exactly when
the start's tree total is zero; the narrowed part is not formed then. -/
theorem refused_iff (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    (∀ p, G.productiveTable ω s p = 0) ↔ G.extinctionVector ω s = 0 := by
  have := (canFinish_iff_exists_kept ω s).not
  push Not at this
  exact this.symm

/-! ### The kept rules -/

/-- A rule is **kept** from `s` when `s` reaches it through the productions of positive weight of
the productive table. -/
def IsKept (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) : V → Prop :=
  G.IsLive (G.productiveTable ω) s

/-- **What is kept**: the rules reached through productions of positive weight whose every child
can finish. -/
theorem isKept_iff (ω : ∀ R, G.Production R → ℝ≥0∞) (s R : V) :
    IsKept ω s R ↔ Relation.ReflTransGen
      (fun R S => ∃ p : G.Production R, ω R p ≠ 0 ∧ ChildrenFinish ω R p ∧ G.mult R p S ≠ 0)
      s R := by
  have : (fun R S => ∃ p : G.Production R, G.productiveTable ω R p ≠ 0 ∧ G.mult R p S ≠ 0) =
      (fun R S => ∃ p : G.Production R, ω R p ≠ 0 ∧ ChildrenFinish ω R p ∧ G.mult R p S ≠ 0) := by
    funext R S
    simp only [productiveTable_ne_zero_iff, and_assoc]
  unfold IsKept IsLive
  rw [this]

/-- A kept rule is live. -/
theorem IsKept.isLive {ω : ∀ R, G.Production R → ℝ≥0∞} {s R : V} (h : IsKept ω s R) :
    G.IsLive ω s R := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨p, hp, hS⟩ := hbc
    exact ih.tail ⟨p, ((productiveTable_ne_zero_iff ω _ p).mp hp).1, hS⟩

/-- Where the start can finish, **every kept rule can finish**. -/
theorem IsKept.canFinish {ω : ∀ R, G.Production R → ℝ≥0∞} {s R : V}
    (hs : G.extinctionVector ω s ≠ 0) (h : IsKept ω s R) : G.extinctionVector ω R ≠ 0 := by
  induction h with
  | refl => exact hs
  | tail _ hbc _ =>
    obtain ⟨p, hp, hc⟩ := hbc
    exact ((productiveTable_ne_zero_iff ω _ p).mp hp).2 _ hc

/-- A production on which the productive table is nonzero and which refers to a rule of infinite
tree total gives its own rule infinite tree total. -/
theorem extinctionVector_eq_top_of_step {ω : ∀ R, G.Production R → ℝ≥0∞} {R S : V}
    (p : G.Production R) (hp : G.productiveTable ω R p ≠ 0) (hS : G.mult R p S ≠ 0)
    (htop : G.extinctionVector ω S = ⊤) : G.extinctionVector ω R = ⊤ := by
  classical
  obtain ⟨h1, h2⟩ := (productiveTable_ne_zero_iff ω R p).mp hp
  have hmem : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hS
  have hprod : (G.mult R p).prod (fun T k => G.extinctionVector ω T ^ k) = ⊤ := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, htop, ENNReal.top_pow hS]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun T hT => ?_)
    exact pow_ne_zero _ (h2 T (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hT)))
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ω R p * (G.mult R p).prod (fun T k => G.extinctionVector ω T ^ k) := by
        rw [hprod, ENNReal.mul_top h1]
    _ ≤ ∑' q, ω R q * (G.mult R q).prod (fun T k => G.extinctionVector ω T ^ k) :=
        ENNReal.le_tsum p
    _ = G.extinctionVector ω R := by
        rw [← generatingMap_apply, generatingMap_extinctionVector]

/-- Where the start has finite tree total, **every kept rule has finite tree total**. -/
theorem IsKept.ne_top {ω : ∀ R, G.Production R → ℝ≥0∞} {s R : V}
    (hs : G.extinctionVector ω s ≠ ⊤) (h : IsKept ω s R) : G.extinctionVector ω R ≠ ⊤ := by
  intro hR
  have key : ∀ a, Relation.ReflTransGen
      (fun R S => ∃ p : G.Production R, G.productiveTable ω R p ≠ 0 ∧ G.mult R p S ≠ 0) a R →
      G.extinctionVector ω a = ⊤ := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact hR
    | head hab _ ih =>
      obtain ⟨p, hp, hS⟩ := hab
      exact extinctionVector_eq_top_of_step p hp hS ih
  exact hs (key s h)

/-- Where the start has finite tree total, every live rule of the productive table has finite
tree total. -/
theorem productiveTable_htop {ω : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    (hs : G.extinctionVector ω s ≠ ⊤) :
    ∀ R, G.IsLive (G.productiveTable ω) s R → G.extinctionVector (G.productiveTable ω) R ≠ ⊤ :=
  fun R hR => by
    rw [extinctionVector_productiveTable]
    exact IsKept.ne_top hs hR

/-- **Every live rule can finish exactly when the start can finish and every live rule is kept**:
the live part's hypothesis is "formed and drops nothing". -/
theorem h0_iff (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    (∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0) ↔
      G.extinctionVector ω s ≠ 0 ∧ ∀ R, G.IsLive ω s R → IsKept ω s R := by
  constructor
  · intro h0
    refine ⟨h0 s (isLive_self ω s), fun R hR => ?_⟩
    induction hR with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      obtain ⟨p, hp, hc⟩ := hbc
      exact ih.tail ⟨p, (productiveTable_ne_zero_iff ω b p).mpr
        ⟨hp, fun T hT => h0 T (IsLive.of_mult (ω := ω) hb hp hT)⟩, hc⟩
  · rintro ⟨hs, h⟩ R hR
    exact IsKept.canFinish hs (h R hR)

/-! ### The narrowed live part -/

variable (G) in
/-- **The narrowed live part** of a weight table `ω` from a start `s` of nonzero tree total: the
kept rules, each with the productions of positive weight whose every child can finish. -/
def narrowPart (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) (hs : G.extinctionVector ω s ≠ 0) :
    CountableSkeleton {R // IsKept ω s R} :=
  G.livePart (G.productiveTable ω) s (extinctionVector_ne_zero_of_isLive_productiveTable hs)

variable (G) in
/-- **The weight table read on the narrowed live part.** Here the start's tree total is nonzero. -/
def narrowTable (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) (hs : G.extinctionVector ω s ≠ 0) :
    ∀ R, (narrowPart G ω s hs).Production R → ℝ≥0∞ :=
  G.liveTable (G.productiveTable ω) s (extinctionVector_ne_zero_of_isLive_productiveTable hs)

variable (G) in
/-- **The named law on the narrowed live part**, where the start's tree total is nonzero and
finite. -/
def narrowLaw (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) (hs : G.extinctionVector ω s ≠ 0)
    (hs' : G.extinctionVector ω s ≠ ⊤) : (narrowPart G ω s hs).ProperLaw :=
  G.liveLaw (G.productiveTable ω) s (extinctionVector_ne_zero_of_isLive_productiveTable hs)
    (productiveTable_htop hs')

/-- The table read on the narrowed part is `ω` on every production it keeps. Here the start's tree
total is nonzero. -/
theorem narrowTable_apply (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (R : {R // IsKept ω s R})
    (p : (narrowPart G ω s hs).Production R) : narrowTable G ω s hs R p = ω R.1 p.1 := by
  have h := ((productiveTable_ne_zero_iff ω R.1 p.1).mp p.2).2
  change G.productiveTable ω R.1 p.1 = _
  unfold productiveTable
  rw [if_neg ((prod_ne_zero_iff _ R.1 p.1).mpr h)]

/-- **The tree total on the narrowed part is the tree total of `ω`** at every kept rule. Here the
start's tree total is nonzero. -/
theorem extinctionVector_narrowTable (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (R : {R // IsKept ω s R}) :
    (narrowPart G ω s hs).extinctionVector (narrowTable G ω s hs) R =
      G.extinctionVector ω R.1 :=
  (extinctionVector_liveTable (G.productiveTable ω) s
    (extinctionVector_ne_zero_of_isLive_productiveTable hs) R).trans
    (congrFun (extinctionVector_productiveTable ω) R.1)

/-- **The named law on the narrowed part reads the named-law rows of `ω`** at every kept rule. Here
the start's tree total is nonzero and finite. -/
theorem narrowLaw_rows_apply (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (hs' : G.extinctionVector ω s ≠ ⊤)
    (R : {R // IsKept ω s R}) (p : (narrowPart G ω s hs).Production R) :
    (narrowLaw G ω s hs hs').rows R p = G.extinctionDualRows ω R.1 p.1 :=
  (liveLaw_rows_apply (G.productiveTable ω) s
    (extinctionVector_ne_zero_of_isLive_productiveTable hs) (productiveTable_htop hs') R p).trans
    (congrFun (congrFun (extinctionDualRows_productiveTable ω) R.1) p.1)

/-- **The door on the narrowed part**: where the start's tree total is nonzero and finite — no
hypothesis on any other rule — the narrowed part is productive and preconditioned at the start,
the named law on it is strictly positive and finishes, and at every charge with a charge floor
under which the named law has finite expected charge, exactly one exact share profile prices to
it. -/
theorem door_narrowLaw (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (hs' : G.extinctionVector ω s ≠ ⊤) :
    (narrowPart G ω s hs).Productive ∧
      (narrowPart G ω s hs).IsPreconditioned (G.liveStart (G.productiveTable ω) s) ∧
      IsPositiveLaw (narrowLaw G ω s hs hs') ∧
      (narrowPart G ω s hs).IsFinishing (narrowLaw G ω s hs hs').rows ∧
      ∀ γL : ∀ R, (narrowPart G ω s hs).Production R → ℝ≥0,
        (narrowPart G ω s hs).HasChargeFloor γL →
        (narrowPart G ω s hs).HasFiniteExpectedCharge γL (narrowLaw G ω s hs hs').rows →
        ∀ m, ((narrowPart G ω s hs).IsShareProfile m ∧
            (narrowPart G ω s hs).IsExactProfile γL m ∧
            (narrowPart G ω s hs).chart γL m = (narrowLaw G ω s hs hs').rows) ↔
          m = (narrowPart G ω s hs).chartInv γL (narrowLaw G ω s hs hs') :=
  door_liveLaw (G.productiveTable ω) s (extinctionVector_ne_zero_of_isLive_productiveTable hs)
    (productiveTable_htop hs')

end CountableSkeleton

end PricedGrammars
