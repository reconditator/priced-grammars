/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Fragment
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Countable.Finishing

/-!
# The fragment skeleton: a set of fragments read as productions

A *fragment system* on a set `W` of rules of a countable skeleton `G` is a set of node-rooted
fragments with, at every rule of `W`, at least one fragment rooted there, and the holes of every
fragment rooted in `W` lying in `W`. Its *fragment skeleton* has the rules `W` and, at `R`, one
production per fragment rooted at `R`, whose reference multiset is the fragment's hole count. A
derivation of the fragment skeleton *expands* into a derivation of `G` by plugging each fragment
into its place. The fragment skeleton carries a charge of `G` as the accumulated charge of each
fragment (the expansion-neutral emphasis) and a row function of `G` as the product of the rows over
each fragment. The system *tiles* `G` when the expansion is a bijection at every rule of `W`.

`G` itself is the system of one-node fragments; adding fragments is a lift and removing them a
mask; the grammar inlined onto a core rule set and every step of INLINE are fragment skeletons
(`PricedGrammars/Countable/FragmentInlining.lean`, `PricedGrammars/Countable/FragmentDepth.lean`).

## Main definitions

* `CountableSkeleton.FragmentSystem` — a set of node fragments, nonempty at every rule of `W`,
  with the holes of the fragments rooted in `W` in `W`.
* `CountableSkeleton.fragmentSkeleton`, `CountableSkeleton.fragmentCharge`,
  `CountableSkeleton.fragmentRows` — the fragment skeleton on `W`, its accumulated charge and its
  carried rows.
* `CountableSkeleton.fragmentExpand` — the expansion of a derivation of the fragment skeleton.
* `CountableSkeleton.FragmentSystem.IsTiling` — the expansion is a bijection at every rule of `W`.
* `CountableSkeleton.FragmentSystem.oneNode`, `CountableSkeleton.FragmentSystem.lift`,
  `CountableSkeleton.FragmentSystem.mask` — the one-node system (`G` itself), adding a set of
  fragments and removing one.

## Main results

* `CountableSkeleton.derivMass_fragmentExpand` — the expansion carries the mass: the mass under
  any row function `Q` of the expansion is the mass under the carried rows; any system.
* `CountableSkeleton.accumulatedCharge_fragmentExpand` — the expansion carries the accumulated
  charge under the accumulated charge; any system and any charge.
* `CountableSkeleton.nodeCount_fragmentExpand` — the size of the expansion is the sum of the sizes
  of the fragments.
* `CountableSkeleton.accumulatedCharge_stepCharge_fragmentExpand` — under the step charge `1 + c`
  each fragment applied as one production is cheaper than its expansion by its size less one.
* `CountableSkeleton.FragmentSystem.isTiling_iff` — a system tiles `G` exactly when every
  derivation from a rule of `W` extends exactly one fragment of its row.
* `CountableSkeleton.FragmentSystem.isTiling_oneNode`,
  `CountableSkeleton.FragmentSystem.holes_ofProduction` — `G` is the one-node system: it tiles,
  and the one-node fragment of `p` has the references of `p`.
* `CountableSkeleton.FragmentSystem.transGen_refs_of_refs` — a reference of the fragment skeleton
  is a path of references of `G`; `CountableSkeleton.FragmentSystem.refs_of_mem_oneNode` — a
  system holding the one-node fragments has every reference of `G` between rules of `W`; so a lift
  of `G` keeps the reach and the condensation
  (`CountableSkeleton.FragmentSystem.transGen_refs_lift_oneNode_iff`), and
  `CountableSkeleton.FragmentSystem.refs_mask` — a mask only removes references.

## Modeling decisions

* **A system is a set of rooted fragments.** `frags : Set (Σ R, G.Fragment R)`; the row of `R` is
  the set of fragments rooted at `R`. Adding and removing fragments are union and difference, so
  a lift depends only on the set of fragments it adds.
* **Rules `W`.** The fragment skeleton's rules are the subtype `W`; the members rooted outside `W`
  are ignored. A node root makes every expansion strictly larger than the fragments below it.
* **Reference multisets are hole counts.** The children of a fragment-skeleton node are indexed by
  `Fin (c_F(S))`; `Fragment.holeIndex` matches them with the hole positions once and for all.
* **Charges.** `fragmentCharge γ` is the accumulated charge `Σ_u γ(p_u)` of the fragment, the charge
  a data-charge family gives a lifted production. The step charge of a lifted production is
  `1 + Σ_u c(p_u)` for a data cost `c`; the statements compare it with the summed step charge.
* **Rows.** `fragmentRows Q` is `Π_u Q(p_u|R_u)` at every fragment: KEEP's product of shares for a
  profile, the carried law for a law. Nothing here normalises a row.

## Scope

The fragment skeleton is not claimed admissible beyond what is stated: nonempty rows hold by the
system's definition, productivity is not discussed. No law on infinite derivations is read. The
shape of a component (acyclic, linear, branching) is not stated; only the reference relation and
its transitive closure (reach and condensation) are compared.

## Tags

countable skeleton, fragment, lift, mask, inlining, expansion, tiling
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- A **fragment system** on a set `W` of rules: a set of node-rooted fragments, with at least one
fragment rooted at every rule of `W`, and the holes of every fragment rooted in `W` lying in
`W`. -/
structure FragmentSystem (G : CountableSkeleton.{u, v} V) (W : Set V) where
  /-- The fragments, each with its root rule. -/
  frags : Set (Σ R : V, G.Fragment R)
  /-- Every fragment has a production at its root. -/
  isNode : ∀ x ∈ frags, x.2.IsNode
  /-- The holes of a fragment rooted in `W` lie in `W`. -/
  holeRule_mem : ∀ x ∈ frags, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W
  /-- Every rule of `W` has a fragment. -/
  nonempty : ∀ R ∈ W, ∃ F : G.Fragment R, ⟨R, F⟩ ∈ frags

namespace FragmentSystem

variable {W : Set V} (K : G.FragmentSystem W)

/-- The **fragment set** of a rule of `W`: the fragments of the system rooted there. -/
abbrev FragmentSet (R : W) : Type (max u v) :=
  {F : G.Fragment R // (⟨R, F⟩ : Σ R : V, G.Fragment R) ∈ K.frags}

theorem FragmentSet.isNode {K : G.FragmentSystem W} {R : W} (F : K.FragmentSet R) : F.1.IsNode :=
  K.isNode _ F.2

theorem FragmentSet.holeRule_mem {K : G.FragmentSystem W} {R : W} (F : K.FragmentSet R) (s :
    F.1.Hole) :
    F.1.holeRule s ∈ W :=
  K.holeRule_mem _ F.2 R.2 s

end FragmentSystem

open FragmentSystem

variable {W : Set V}

/-- **The fragment skeleton** of a system on `W`: the rules `W`, at `R` one production per
fragment of the system rooted at `R`, whose reference multiset is the fragment's hole count. -/
abbrev fragmentSkeleton (K : G.FragmentSystem W) : CountableSkeleton W where
  Production R := K.FragmentSet R
  countable _ := Subtype.countable
  nonempty R := by
    obtain ⟨F, hF⟩ := K.nonempty R.1 R.2
    exact ⟨⟨F, hF⟩⟩
  mult _ F := F.1.holes.subtypeDomain (· ∈ W)

/-- The reference multisets of the fragment skeleton are the hole counts. -/
@[simp]
theorem fragmentSkeleton_mult_apply (K : G.FragmentSystem W) (R : W)
    (F : (fragmentSkeleton K).Production R) (S : W) :
    (fragmentSkeleton K).mult R F S = F.1.holes S := rfl

/-- **The accumulated charge** of a fragment, as the charge of the fragment skeleton: a data-charge
family charges a lifted production with the sum of the charges of its nodes. -/
def fragmentCharge (γ : ∀ R, G.Production R → ℝ≥0) (K : G.FragmentSystem W) :
    ∀ R, (fragmentSkeleton K).Production R → ℝ≥0 :=
  fun _ F => (F.1.charge γ).toNNReal

/-- **The carried rows**: a fragment of the system gets the product `Π_u Q(p_u|R_u)` of the row
function over its nodes. -/
def fragmentRows (Q : ∀ R, G.Production R → ℝ≥0∞) (K : G.FragmentSystem W) :
    ∀ R, (fragmentSkeleton K).Production R → ℝ≥0∞ :=
  fun _ F => F.1.mass Q

namespace Fragment

/-- The accumulated charge of a fragment is finite. -/
theorem charge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : V} (F : G.Fragment R), F.charge γ ≠ ⊤
  | _, .hole _ => ENNReal.zero_ne_top
  | _, .node _ ch => ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
      ENNReal.sum_ne_top.mpr fun S _ => ENNReal.sum_ne_top.mpr fun i _ => charge_ne_top γ (ch S i)⟩

/-- The accumulated charge is additive in the charge. -/
theorem charge_add (γ₁ γ₂ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : V} (F : G.Fragment R), F.charge (γ₁ + γ₂) = F.charge γ₁ + F.charge γ₂
  | _, .hole _ => (add_zero 0).symm
  | _, .node p ch => by
      simp only [Fragment.charge, Pi.add_apply, ENNReal.coe_add]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun S _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => charge_add γ₁ γ₂ (ch S i)

/-- At the unit charge the accumulated charge of a fragment is its number of nodes. -/
theorem charge_one :
    ∀ {R : V} (F : G.Fragment R), F.charge (fun _ _ => 1) = F.nodeCount
  | _, .hole _ => by simp [Fragment.charge, Fragment.nodeCount]
  | _, .node p ch => by
      simp only [Fragment.charge, Fragment.nodeCount, ENNReal.coe_one, Nat.cast_add,
        Nat.cast_one, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => charge_one (ch S i)

end Fragment

/-- The accumulated charge of a fragment of the system, as an extended real. -/
@[simp]
theorem coe_fragmentCharge (γ : ∀ R, G.Production R → ℝ≥0) (K : G.FragmentSystem W) (R : W)
    (F : (fragmentSkeleton K).Production R) : (fragmentCharge γ K R F : ℝ≥0∞) = F.1.charge γ :=
  ENNReal.coe_toNNReal (Fragment.charge_ne_top γ F.1)

/-! ### Hole positions and references -/

namespace FragmentSystem

variable {K : G.FragmentSystem W}

/-- The hole positions of a fragment of the system and the references of its production in the
fragment skeleton are in bijection: a hole position goes to its rule and its index there. -/
def holeChildEquiv {R : W} (F : K.FragmentSet R) :
    F.1.Hole ≃ (fragmentSkeleton K).ChildRef (R := R) F :=
  ((Equiv.sigmaFiberEquiv F.1.holeRule).symm.trans
    (Equiv.sigmaCongrRight fun S => F.1.holeEquiv S)).trans
  { toFun := fun x => ⟨⟨⟨x.1, by
          obtain ⟨s, hs⟩ := (F.1.holes_ne_zero_iff x.1).mp (Nat.pos_iff_ne_zero.mp
            (Nat.zero_lt_of_lt x.2.2))
          exact hs ▸ F.holeRule_mem s⟩,
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt x.2.2))⟩, x.2⟩
    invFun := fun y => ⟨y.1.1.1, y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The **index of a hole position** among the children at its rule of the fragment's production
in the fragment skeleton. -/
def childIndex {R : W} (F : K.FragmentSet R) (s : F.1.Hole) :
    Fin ((fragmentSkeleton K).mult R F ⟨F.1.holeRule s, F.holeRule_mem s⟩) :=
  F.1.holeIndex s

theorem holeChildEquiv_apply {R : W} (F : K.FragmentSet R) (s : F.1.Hole) :
    holeChildEquiv F s = ⟨⟨⟨F.1.holeRule s, F.holeRule_mem s⟩,
      Finsupp.mem_support_iff.mpr (F.1.holes_holeRule_ne_zero s)⟩, childIndex F s⟩ := rfl

/-- A product over the references of a fragment-skeleton production is a product over the hole
positions of the fragment. -/
theorem prod_childRef {M : Type*} [CommMonoid M] {R : W} (F : K.FragmentSet R)
    (φ : ∀ S : W, Fin ((fragmentSkeleton K).mult R F S) → M) :
    ∏ x : (fragmentSkeleton K).ChildRef (R := R) F, φ x.1.1 x.2 =
      ∏ s : F.1.Hole, φ ⟨F.1.holeRule s, F.holeRule_mem s⟩ (childIndex F s) :=
  (Fintype.prod_equiv (holeChildEquiv F) _ _ fun _ => rfl).symm

/-- A sum over the references of a fragment-skeleton production is a sum over the hole positions
of the fragment. -/
theorem sum_childRef {M : Type*} [AddCommMonoid M] {R : W} (F : K.FragmentSet R)
    (φ : ∀ S : W, Fin ((fragmentSkeleton K).mult R F S) → M) :
    ∑ x : (fragmentSkeleton K).ChildRef (R := R) F, φ x.1.1 x.2 =
      ∑ s : F.1.Hole, φ ⟨F.1.holeRule s, F.holeRule_mem s⟩ (childIndex F s) :=
  (Fintype.sum_equiv (holeChildEquiv F) _ _ fun _ => rfl).symm

/-- **Reindexing a family over the hole positions** by the rules of `W` and the indices there. -/
theorem exists_reindex {R : W} (F : K.FragmentSet R) {T : W → Sort*}
    (g : ∀ s : F.1.Hole, T ⟨F.1.holeRule s, F.holeRule_mem s⟩) :
    ∃ g' : ∀ S : W, Fin ((fragmentSkeleton K).mult R F S) → T S,
      ∀ s, g' _ (childIndex F s) = g s := by
  refine ⟨fun S i => (Subtype.ext ((F.1.holeEquiv S).symm i).2 :
      (⟨F.1.holeRule ((F.1.holeEquiv S).symm i).1, F.holeRule_mem _⟩ : W) = S) ▸
      g ((F.1.holeEquiv S).symm i).1, fun s => ?_⟩
  dsimp only
  rw [show (F.1.holeEquiv (F.1.holeRule s)).symm (childIndex F s) = ⟨s, rfl⟩ from
    Equiv.symm_apply_apply _ _]

end FragmentSystem

/-! ### The expansion -/

/-- **The expansion** of a derivation of the fragment skeleton: every fragment is plugged into its
place, giving a derivation of `G`. -/
def fragmentExpand (K : G.FragmentSystem W) :
    ∀ {R : W}, (fragmentSkeleton K).Derivation R → G.Derivation R
  | _, .node F ch => F.1.fill fun s =>
      fragmentExpand K (ch ⟨F.1.holeRule s, F.holeRule_mem s⟩ (childIndex F s))

theorem fragmentExpand_node (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R)
    (ch : ∀ S, Fin ((fragmentSkeleton K).mult R F S) → (fragmentSkeleton K).Derivation S) :
    fragmentExpand K (.node F ch) = F.1.fill fun s =>
      fragmentExpand K (ch ⟨F.1.holeRule s, F.holeRule_mem s⟩ (childIndex F s)) := rfl

/-- **The expansion carries the mass**: the mass of the expansion under a row function `Q` is the
mass of the derivation under the carried rows. -/
theorem derivMass_fragmentExpand (Q : ∀ R, G.Production R → ℝ≥0∞) (K : G.FragmentSystem W)
    {R : W} (d : (fragmentSkeleton K).Derivation R) :
    G.derivMass Q (fragmentExpand K d) = (fragmentSkeleton K).derivMass (fragmentRows Q K) d := by
  induction d with
  | node F ch ih =>
    rw [fragmentExpand_node, Fragment.derivMass_fill, derivMass_node_eq_prod_ref]
    congr 1
    refine Eq.trans ?_ (FragmentSystem.prod_childRef F (fun S i =>
      (fragmentSkeleton K).derivMass (fragmentRows Q K) (ch S i))).symm
    exact Finset.prod_congr rfl fun s _ => ih _ _

/-- **The expansion carries the accumulated charge** under the accumulated charge. -/
theorem accumulatedCharge_fragmentExpand (γ : ∀ R, G.Production R → ℝ≥0)
    (K : G.FragmentSystem W) {R : W} (d : (fragmentSkeleton K).Derivation R) :
    (fragmentExpand K d).accumulatedCharge γ = d.accumulatedCharge (fragmentCharge γ K) := by
  induction d with
  | node F ch ih =>
    rw [fragmentExpand_node, Fragment.accumulatedCharge_fill, Derivation.accumulatedCharge_node,
      coe_fragmentCharge]
    congr 1
    rw [← Fragment.sum_ref_node (G := fragmentSkeleton K) F
        (fun S i => (ch S i).accumulatedCharge (fragmentCharge γ K)),
      FragmentSystem.sum_childRef F (fun S i => (ch S i).accumulatedCharge (fragmentCharge γ K))]
    exact Finset.sum_congr rfl fun s _ => ih _ _

/-- **The size of the expansion** is the sum of the sizes of the fragments of the derivation. -/
theorem nodeCount_fragmentExpand (K : G.FragmentSystem W) {R : W}
    (d : (fragmentSkeleton K).Derivation R) :
    ((fragmentExpand K d).nodeCount : ℝ≥0∞) =
      d.accumulatedCharge (fun R (F : (fragmentSkeleton K).Production R) =>
        (F.1.nodeCount : ℝ≥0)) := by
  rw [← Derivation.accumulatedCharge_unitCharge, accumulatedCharge_fragmentExpand]
  congr 1
  funext R F
  rw [← ENNReal.coe_inj, coe_fragmentCharge, ENNReal.coe_natCast]
  exact Fragment.charge_one F.1

/-- The accumulated charge is additive in the charge. -/
theorem Derivation.accumulatedCharge_add {V' : Type*} {G' : CountableSkeleton V'}
    (γ₁ γ₂ : ∀ R, G'.Production R → ℝ≥0) {R : V'} (τ : G'.Derivation R) :
    τ.accumulatedCharge (γ₁ + γ₂) = τ.accumulatedCharge γ₁ + τ.accumulatedCharge γ₂ := by
  induction τ with
  | node p ch ih =>
    simp only [Derivation.accumulatedCharge_node, Pi.add_apply, ENNReal.coe_add, ih]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun S _ => Finset.sum_add_distrib

/-- **The step charge of a lifted production.** Under the step charge `1 + c` of a data cost
`c`, a fragment applied as one production pays `1 + Σ_u c(p_u)`; its expansion pays the step charge
summed over its nodes. Over a derivation of the fragment skeleton, the expansion pays the summed
step charge of the fragments' productions plus one per node of the expansion, less one per
fragment: each fragment is cheaper than its expansion by its size less one. -/
theorem accumulatedCharge_stepCharge_fragmentExpand (c : ∀ R, G.Production R → ℝ≥0)
    (K : G.FragmentSystem W) {R : W} (d : (fragmentSkeleton K).Derivation R) :
    (fragmentExpand K d).accumulatedCharge (fun R p => 1 + c R p) + d.nodeCount =
      d.accumulatedCharge (fun R F => 1 + fragmentCharge c K R F) +
        (fragmentExpand K d).nodeCount := by
  have h1 : (fun R p => 1 + c R p) = (G.unitCharge + c) := rfl
  have h2 : (fun R F => 1 + fragmentCharge c K R F) =
      ((fragmentSkeleton K).unitCharge + fragmentCharge c K) := rfl
  rw [h1, h2, Derivation.accumulatedCharge_add, Derivation.accumulatedCharge_add,
    Derivation.accumulatedCharge_unitCharge, Derivation.accumulatedCharge_unitCharge,
    accumulatedCharge_fragmentExpand]
  ring

/-! ### Tiling -/

namespace FragmentSystem

/-- A system **tiles** `G` when the expansion is a bijection from the derivations of the fragment
skeleton onto the derivations of `G`, at every rule of `W`. -/
def IsTiling (K : G.FragmentSystem W) : Prop :=
  ∀ R : W, Function.Bijective (fragmentExpand K (R := R))

variable {K : G.FragmentSystem W}

theorem fragmentExpand_surjective_of {K : G.FragmentSystem W}
    (h : ∀ (R : W) (τ : G.Derivation R), ∃ F : K.FragmentSet R, F.1.Matches τ) (n : ℕ) :
    ∀ (R : W) (τ : G.Derivation R), τ.height ≤ n → ∃ d, fragmentExpand K d = τ := by
  induction n with
  | zero => intro R τ hτ; exact absurd hτ (by have := τ.one_le_height; omega)
  | succ n ih =>
    intro R τ hτ
    obtain ⟨F, f, rfl⟩ := h R τ
    have hd : ∀ s, ∃ d : (fragmentSkeleton K).Derivation ⟨F.1.holeRule s, F.holeRule_mem s⟩,
        fragmentExpand K d = f s := fun s =>
      ih ⟨F.1.holeRule s, F.holeRule_mem s⟩ (f s)
        (Nat.lt_succ_iff.mp ((F.1.height_fill_lt F.isNode f s).trans_le hτ))
    choose d hd using hd
    obtain ⟨ch, hch⟩ := exists_reindex F d
    refine ⟨.node F ch, ?_⟩
    rw [fragmentExpand_node]
    congr 1
    funext s
    rw [hch, hd]

theorem fragmentExpand_injective_of {K : G.FragmentSystem W}
    (h : ∀ (R : W) (τ : G.Derivation R) (F₁ F₂ : K.FragmentSet R), F₁.1.Matches τ → F₂.1.Matches τ →
      F₁ = F₂) (R : W) : Function.Injective (fragmentExpand K (R := R)) := by
  intro d₁
  induction d₁ with
  | node F₁ ch₁ ih =>
    intro d₂ he
    cases d₂ with
    | node F₂ ch₂ =>
      rw [fragmentExpand_node, fragmentExpand_node] at he
      obtain rfl : F₁ = F₂ := h _ _ F₁ F₂ ⟨_, he⟩ ⟨_, rfl⟩
      have hf := Fragment.fill_injective _ he
      congr 1
      refine ((fragmentSkeleton K).childrenEquiv F₁).injective (funext fun x => ?_)
      obtain ⟨s, rfl⟩ := (holeChildEquiv F₁).surjective x
      exact ih _ _ (congrFun hf s)

/-- **A system tiles `G` exactly when every derivation from a rule of `W` extends exactly one
fragment of its row.** -/
theorem isTiling_iff :
    K.IsTiling ↔ ∀ (R : W) (τ : G.Derivation R),
      (∃ F : K.FragmentSet R, F.1.Matches τ) ∧
        ∀ F₁ F₂ : K.FragmentSet R, F₁.1.Matches τ → F₂.1.Matches τ → F₁ = F₂ := by
  constructor
  · intro hK R τ
    have hsurj : ∀ (S : W) (σ : G.Derivation S), ∃ d, fragmentExpand K d = σ :=
      fun S => (hK S).2
    have hlift : ∀ F : K.FragmentSet R, F.1.Matches τ →
        ∃ ch, fragmentExpand K (.node F ch) = τ := by
      rintro F ⟨f, rfl⟩
      choose d hd using fun s => hsurj ⟨F.1.holeRule s, F.holeRule_mem s⟩ (f s)
      obtain ⟨ch, hch⟩ := exists_reindex F d
      refine ⟨ch, ?_⟩
      rw [fragmentExpand_node]
      congr 1
      funext s
      rw [hch, hd]
    refine ⟨?_, fun F₁ F₂ h₁ h₂ => ?_⟩
    · obtain ⟨d, hd⟩ := hsurj R τ
      cases d with
      | node F ch => exact ⟨F, _, hd⟩
    · obtain ⟨ch₁, h₁⟩ := hlift F₁ h₁
      obtain ⟨ch₂, h₂⟩ := hlift F₂ h₂
      have := (hK R).1 (h₁.trans h₂.symm)
      injection this
  · intro h R
    exact ⟨fragmentExpand_injective_of (fun R τ => (h R τ).2) R,
      fun τ => fragmentExpand_surjective_of (fun R τ => (h R τ).1) τ.height R τ le_rfl⟩

/-! ### The one-node system, lifts and masks -/

/-- **The one-node system** on `Set.univ`: every production as a one-node fragment. Its fragment
skeleton is `G` (`isTiling_oneNode`, `holes_ofProduction`). -/
def oneNode (G : CountableSkeleton.{u, v} V) : G.FragmentSystem Set.univ where
  frags := {x | ∃ p : G.Production x.1, x.2 = Fragment.ofProduction p}
  isNode := by
    rintro ⟨R, F⟩ ⟨p, hp⟩
    exact hp ▸ Fragment.isNode_ofProduction p
  holeRule_mem _ _ _ _ := Set.mem_univ _
  nonempty R _ := ⟨Fragment.ofProduction (G.nonempty R).some, (G.nonempty R).some, rfl⟩

/-- **The one-node fragment of a production has the production's reference multiset.** -/
theorem holes_ofProduction {R : V} (p : G.Production R) :
    (Fragment.ofProduction p).holes = G.mult R p := by
  classical
  rw [Fragment.ofProduction, Fragment.holes_node]
  simp only [Fragment.holes_hole]
  rw [Fragment.sum_ref_node p (fun T _ => Finsupp.single T 1)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  exact Finsupp.sum_single (G.mult R p)

/-- A derivation extends the one-node fragment of `p` exactly when its root applies `p`. -/
theorem matches_ofProduction_iff {R : V} (p : G.Production R) (τ : G.Derivation R) :
    (Fragment.ofProduction p).Matches τ ↔ ∃ c, τ = .node p c := by
  rw [Fragment.ofProduction, Fragment.matches_node_iff]
  exact exists_congr fun c => ⟨fun h => h.1, fun h => ⟨h, fun S i => Fragment.matches_hole _ _⟩⟩

/-- **`G` tiles itself by its one-node fragments.** -/
theorem isTiling_oneNode : (oneNode G).IsTiling := by
  rw [isTiling_iff]
  intro R τ
  cases τ with
  | node p c =>
    refine ⟨⟨⟨Fragment.ofProduction p, p, rfl⟩, (matches_ofProduction_iff p _).mpr ⟨c, rfl⟩⟩,
      fun F₁ F₂ h₁ h₂ => ?_⟩
    have key : ∀ (F : G.Fragment R) (q : G.Production R), F = Fragment.ofProduction q →
        F.Matches (.node p c) → F = Fragment.ofProduction p := by
      intro F q hq hm
      rw [hq] at hm ⊢
      obtain ⟨c', hc'⟩ := (matches_ofProduction_iff q _).mp hm
      injection hc' with _ e
      rw [e]
    obtain ⟨F₁, p₁, hp₁⟩ := F₁
    obtain ⟨F₂, p₂, hp₂⟩ := F₂
    exact Subtype.ext ((key F₁ p₁ hp₁ h₁).trans (key F₂ p₂ hp₂ h₂).symm)

/-- **A lift**: the system with a set of fragments added (each a node rooted anywhere, with its
holes in `W` when rooted in `W`). The lift depends only on the set added. -/
def lift (K : G.FragmentSystem W) (B : Set (Σ R : V, G.Fragment R)) (hB : ∀ x ∈ B, x.2.IsNode)
    (hBW : ∀ x ∈ B, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W) : G.FragmentSystem W where
  frags := K.frags ∪ B
  isNode x hx := hx.elim (K.isNode x) (hB x)
  holeRule_mem x hx := hx.elim (K.holeRule_mem x) (hBW x)
  nonempty R hR := (K.nonempty R hR).imp fun _ h => Or.inl h

/-- **A mask**: the system with a set of fragments removed, where every rule of `W` keeps a
fragment. -/
def mask (K : G.FragmentSystem W) (M : Set (Σ R : V, G.Fragment R))
    (hM : ∀ R ∈ W, ∃ F : G.Fragment R, ⟨R, F⟩ ∈ K.frags \ M) : G.FragmentSystem W where
  frags := K.frags \ M
  isNode x hx := K.isNode x hx.1
  holeRule_mem x hx := K.holeRule_mem x hx.1
  nonempty := hM

/-- Two lifts in either order are one lift by the union: a lift depends only on the set of
fragments added. -/
theorem lift_lift (K : G.FragmentSystem W) (B₁ B₂ : Set (Σ R : V, G.Fragment R))
    (h₁ : ∀ x ∈ B₁, x.2.IsNode) (h₁W : ∀ x ∈ B₁, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W)
    (h₂ : ∀ x ∈ B₂, x.2.IsNode) (h₂W : ∀ x ∈ B₂, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W) :
    ((K.lift B₁ h₁ h₁W).lift B₂ h₂ h₂W).frags = ((K.lift B₂ h₂ h₂W).lift B₁ h₁ h₁W).frags := by
  simp only [lift, Set.union_assoc, Set.union_comm B₁ B₂]

/-! ### References: the lift half and the mask half -/

/-- The references of the fragment skeleton: `R` references `S` when a fragment of `R`'s row has
a hole at `S`. -/
theorem refs_fragmentSkeleton_iff (K : G.FragmentSystem W) (R S : W) :
    (fragmentSkeleton K).Refs R S ↔ ∃ F : K.FragmentSet R, ∃ s, F.1.holeRule s = S := by
  simp only [Refs]
  exact exists_congr fun F => F.1.holes_ne_zero_iff S

end FragmentSystem

/-- Every hole of a fragment is reached from its root through references of `G`. -/
theorem Fragment.reflTransGen_refs_holeRule :
    ∀ {R : V} (F : G.Fragment R) (s : F.Hole), Relation.ReflTransGen G.Refs R (F.holeRule s)
  | _, .hole _, _ => .refl
  | _, .node p ch, s =>
      Relation.ReflTransGen.head ⟨p, Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt s.1.2.2)⟩
        (Fragment.reflTransGen_refs_holeRule (ch s.1.1.1 s.1.2) s.2)

/-- Every hole of a node fragment is reached from its root by a nonempty path of references. -/
theorem Fragment.transGen_refs_holeRule {R : V} (F : G.Fragment R) (hF : F.IsNode)
    (s : F.Hole) : Relation.TransGen G.Refs R (F.holeRule s) := by
  cases F with
  | hole => exact hF.elim
  | node p ch =>
    exact Relation.TransGen.head' ⟨p, Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt s.1.2.2)⟩
      (Fragment.reflTransGen_refs_holeRule (ch s.1.1.1 s.1.2) s.2)

namespace FragmentSystem

/-- **The lift half: a reference of the fragment skeleton is a path of references of `G`.** -/
theorem transGen_refs_of_refs (K : G.FragmentSystem W) {R S : W}
    (h : (fragmentSkeleton K).Refs R S) : Relation.TransGen G.Refs R S := by
  obtain ⟨F, s, hs⟩ := (refs_fragmentSkeleton_iff K R S).mp h
  exact hs ▸ Fragment.transGen_refs_holeRule F.1 F.isNode s

/-- A system holding every one-node fragment of the rules of `W` has every reference of `G`
between rules of `W`. -/
theorem refs_of_mem_oneNode (K : G.FragmentSystem W)
    (hK : ∀ R ∈ W, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags) {R S : W}
    (h : G.Refs R S) : (fragmentSkeleton K).Refs R S := by
  obtain ⟨p, hp⟩ := h
  rw [refs_fragmentSkeleton_iff]
  refine ⟨⟨_, hK R R.2 p⟩, ?_⟩
  have : (Fragment.ofProduction p).holes S ≠ 0 := by rwa [holes_ofProduction]
  exact (Fragment.holes_ne_zero_iff _ _).mp this

/-- **A lift of `G` keeps the reach and the condensation**: on `Set.univ`, a system holding every
one-node fragment has the transitive closure of references of `G`. -/
theorem transGen_refs_lift_oneNode_iff (K : G.FragmentSystem Set.univ)
    (hK : ∀ R, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags)
    (R S : (Set.univ : Set V)) :
    Relation.TransGen (fragmentSkeleton K).Refs R S ↔ Relation.TransGen G.Refs R S := by
  have key : ∀ a b : V, Relation.TransGen G.Refs a b →
      Relation.TransGen (fragmentSkeleton K).Refs ⟨a, trivial⟩ ⟨b, trivial⟩ := by
    intro a b h
    induction h with
    | single h => exact .single (refs_of_mem_oneNode K (fun R _ => hK R)
        (R := ⟨_, trivial⟩) (S := ⟨_, trivial⟩) h)
    | tail _ h ih => exact ih.tail (refs_of_mem_oneNode K (fun R _ => hK R)
        (R := ⟨_, trivial⟩) (S := ⟨_, trivial⟩) h)
  constructor
  · intro h
    induction h with
    | single h => exact transGen_refs_of_refs K h
    | tail _ h ih => exact ih.trans (transGen_refs_of_refs K h)
  · exact key R S

/-- **The mask half: a mask only removes references.** -/
theorem refs_mask (K : G.FragmentSystem W) (M : Set (Σ R : V, G.Fragment R))
    (hM : ∀ R ∈ W, ∃ F : G.Fragment R, ⟨R, F⟩ ∈ K.frags \ M) {R S : W}
    (h : (fragmentSkeleton (K.mask M hM)).Refs R S) : (fragmentSkeleton K).Refs R S := by
  obtain ⟨F, s, hs⟩ := (refs_fragmentSkeleton_iff _ R S).mp h
  exact (refs_fragmentSkeleton_iff K R S).mpr ⟨⟨F.1, F.2.1⟩, s, hs⟩

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
