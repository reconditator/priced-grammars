/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentSkeleton

/-!
# INLINE on a fragment system: one step, KEEP's row, and the unit cycle

Inlining a reference of a production is one step on a fragment system: the fragment `F` at `R`
with a hole `i` at `X` is replaced by its grafts `F[i := H]`, one for each fragment `H` of `X`'s
row. As a word it is a lift (the grafts are added) and then a mask (`F` is removed). The step keeps
tiling: the derivations of the new fragment skeleton are in bijection with those of `G`, and every
carried quantity of the fragment skeleton is carried. KEEP's row of a graft is the product of the
two rows, so the grafts of `F` share out `F`'s row exactly where `X`'s row has total one. A unit
cycle, a cycle of one-hole fragments made of marked productions, survives every finite word of
inlinings at such fragments, at rules with countably many productions.

## Main definitions

* `CountableSkeleton.FragmentSystem.inlineAt` — the step at a fragment and one of its holes.
* `CountableSkeleton.Fragment.AllMarked`, `CountableSkeleton.FragmentSystem.unitRel` — fragments
  whose nodes all apply marked productions, and the unit relation `R ▷ X` of a system: a fragment
  of `R`'s row with all nodes marked and exactly one hole, at `X`.
* `CountableSkeleton.FragmentSystem.IsMarkedInlineWord` — systems reached by a finite word of steps
  at one-hole marked fragments.

## Main results

* `CountableSkeleton.FragmentSystem.inlineAt_eq_mask_lift` — a step is a lift and then a mask.
* `CountableSkeleton.FragmentSystem.IsTiling.inlineAt` — a step keeps tiling; no hypothesis.
* `CountableSkeleton.FragmentSystem.tsum_mass_graftAt` — KEEP's row of the grafts of `F` at a hole
  at `X` sums to `F`'s row times the total of `X`'s row; any row function.
* `CountableSkeleton.FragmentSystem.tsum_mass_inlineAt` — on a tiling system of a skeleton whose
  rules of `W` are productive, the step changes the total of `R`'s row by `F`'s row times (the total
  of `X`'s row less one): the total is unchanged when `X`'s row has total one.
* `CountableSkeleton.FragmentSystem.unitRel_oneNode_iff` — on the one-node system the unit relation
  is the relation of marked productions with one reference.
* `CountableSkeleton.FragmentSystem.IsMarkedInlineWord.exists_unit_cycle` — **a unit cycle
  survives every finite word**: if the unit relation has a cycle through a rule reached from `s`,
  so does the unit relation after any finite word of steps at one-hole marked fragments; no
  finiteness of rows.

## Modeling decisions

* **A step on the set of fragments.** The step removes `⟨R, F⟩` and adds `⟨R, F[i := H]⟩` for every
  `⟨X, H⟩` of the system; the rule set `W` is unchanged (no preconditioning). When `X = R` the
  grafts read `R`'s row before the step, as a lift reads the blocks before its mask.
* **Marks.** A set `U` of marked productions is given; a fragment is marked when all its nodes are.
  The unit relation reads only fragments with exactly one hole, so the statements need no
  hypothesis that marked productions have one reference (unit-production elimination marks only
  such productions; on them the marked fragments of the one-node system are exactly the marked
  productions).
* **KEEP's row** at a fragment is the product of the shares over its nodes, `Fragment.mass`; it is
  `fragmentRows` of the fragment skeleton. No row is rescaled here.

## Scope

The reach statement is about references of the fragment skeletons on the unpruned rule set `W`.
The argument from finitely many productions at every rule (finitely many derivations of a given
size) is not used; the survival is proved step by step. A step at a hole whose fragment is not
marked is not claimed to keep a unit cycle.

## Tags

countable skeleton, inlining, fragment, graft, KEEP, unit production, unit cycle
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace Fragment

/-- A node fragment has at least one node. -/
theorem IsNode.one_le_nodeCount {R : V} {F : G.Fragment R} (hF : F.IsNode) : 1 ≤ F.nodeCount := by
  cases F with
  | hole => exact hF.elim
  | node p ch => exact Nat.le_add_right 1 _

/-- **Grafting is injective in the grafted fragments.** -/
theorem graft_injective : ∀ {R : V} (F : G.Fragment R), Function.Injective F.graft
  | _, .hole _, f, g, h => funext fun s => by cases s; exact h
  | _, .node p ch, f, g, h => by
      have h' : (fun T (i : Fin (G.mult _ p T)) => (ch T i).graft fun s =>
          f ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩) =
          fun T i => (ch T i).graft fun s => g ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩ := by
        injection h
      funext s
      exact congrFun (graft_injective (ch s.1.1.1 s.1.2) (congrFun (congrFun h' s.1.1.1) s.1.2))
        s.2

/-- Grafting into one hole is injective in the grafted fragment. -/
theorem graftAt_injective {R : V} (F : G.Fragment R) (i : F.Hole) :
    Function.Injective (F.graftAt i) := by
  intro H₁ H₂ h
  have := congrFun (graft_injective F h) i
  rwa [graftAtFun_self, graftAtFun_self] at this

/-- The rules of the holes of a one-hole graft are those of `F` or of `H`. -/
theorem holeRule_graftAt {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i))
    (t : (F.graftAt i H).Hole) :
    (∃ s, F.holeRule s = (F.graftAt i H).holeRule t) ∨
      ∃ s, H.holeRule s = (F.graftAt i H).holeRule t := by
  have h1 := (F.graftAt i H).holes_holeRule_ne_zero t
  have h2 := congrArg (· ((F.graftAt i H).holeRule t)) (holes_graftAt F i H)
  simp only [Finsupp.add_apply] at h2
  by_cases hF : F.holes ((F.graftAt i H).holeRule t) = 0
  · right
    refine (H.holes_ne_zero_iff _).mp ?_
    omega
  · exact Or.inl ((F.holes_ne_zero_iff _).mp hF)

end Fragment

namespace FragmentSystem

variable {W : Set V} (K : G.FragmentSystem W)

/-- The grafts of `F` at its hole `i`: `F[i := H]` for every fragment `H` of the rule of the hole,
rooted at `R`. -/
def graftsAt {R : W} (F : K.FragmentSet R) (i : F.1.Hole) : Set (Σ R : V, G.Fragment R) :=
  {x | ∃ H : G.Fragment (F.1.holeRule i), ⟨F.1.holeRule i, H⟩ ∈ K.frags ∧
    x = ⟨R, F.1.graftAt i H⟩}

theorem graftsAt_isNode {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    ∀ x ∈ K.graftsAt F i, x.2.IsNode := by
  rintro _ ⟨H, -, rfl⟩
  exact F.isNode.graft _

theorem graftsAt_holeRule_mem {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    ∀ x ∈ K.graftsAt F i, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W := by
  rintro _ ⟨H, hH, rfl⟩ - t
  rcases Fragment.holeRule_graftAt F.1 i H t with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ F.holeRule_mem s
  · exact hs ▸ K.holeRule_mem _ hH (F.holeRule_mem i) s

/-- **INLINE at a hole**: the fragment `F` at `R` is replaced by its grafts `F[i := H]`, one for
each fragment `H` of the rule `X` of the hole `i`. -/
def inlineAt {R : W} (F : K.FragmentSet R) (i : F.1.Hole) : G.FragmentSystem W where
  frags := (K.frags \ {⟨R, F.1⟩}) ∪ K.graftsAt F i
  isNode x hx := hx.elim (fun h => K.isNode x h.1) (K.graftsAt_isNode F i x)
  holeRule_mem x hx := hx.elim (fun h => K.holeRule_mem x h.1) (K.graftsAt_holeRule_mem F i x)
  nonempty S hS := by
    by_cases h : S = R.1
    · subst h
      obtain ⟨H, hH⟩ := K.nonempty _ (F.holeRule_mem i)
      exact ⟨_, Or.inr ⟨H, hH, rfl⟩⟩
    · obtain ⟨F', hF'⟩ := K.nonempty S hS
      exact ⟨F', Or.inl ⟨hF', fun he => h (congrArg Sigma.fst he)⟩⟩

/-- **A step is a lift and then a mask**: the grafts are added, then `F` is removed (no graft is
`F`, since a graft has more nodes). -/
theorem inlineAt_eq_mask_lift {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    (K.inlineAt F i).frags =
      ((K.lift (K.graftsAt F i) (K.graftsAt_isNode F i) (K.graftsAt_holeRule_mem F i)).frags \
        {⟨R, F.1⟩}) := by
  ext x
  simp only [inlineAt, lift, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨Or.inl h1, h2⟩
    · refine ⟨Or.inr h, ?_⟩
      obtain ⟨H, hH, rfl⟩ := h
      intro he
      have h2 := congrArg (fun y : Σ R : V, G.Fragment R => y.2.nodeCount) he
      have h3 : 1 ≤ H.nodeCount := (K.isNode _ hH).one_le_nodeCount
      dsimp only at h2
      rw [Fragment.nodeCount_graftAt] at h2
      omega
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1

variable {K}

/-- **A step keeps tiling.** -/
theorem IsTiling.inlineAt (hK : K.IsTiling) {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    (K.inlineAt F i).IsTiling := by
  rw [isTiling_iff] at hK ⊢
  set X : W := ⟨F.1.holeRule i, F.holeRule_mem i⟩
  intro R' τ
  refine ⟨?_, fun F₁ F₂ h₁ h₂ => ?_⟩
  · obtain ⟨G0, hG0⟩ := (hK R' τ).1
    by_cases h : (⟨R'.1, G0.1⟩ : Σ R : V, G.Fragment R) = ⟨R.1, F.1⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl : R' = R := Subtype.ext h1
      have h2 := eq_of_heq h2
      obtain ⟨f, hf⟩ := h2 ▸ hG0
      obtain ⟨H, hH⟩ := (hK X (f i)).1
      exact ⟨⟨_, Or.inr ⟨H.1, H.2, rfl⟩⟩, (Fragment.matches_graftAt_iff _ _ _ _).mpr ⟨f, hf, hH⟩⟩
    · exact ⟨⟨G0.1, Or.inl ⟨G0.2, h⟩⟩, hG0⟩
  · obtain ⟨F₁, hF₁⟩ := F₁
    obtain ⟨F₂, hF₂⟩ := F₂
    apply Subtype.ext
    change F₁ = F₂
    rcases hF₁ with ⟨hF₁, hne₁⟩ | ⟨H₁, hH₁, he₁⟩ <;> rcases hF₂ with ⟨hF₂, hne₂⟩ | ⟨H₂, hH₂, he₂⟩
    · exact congrArg Subtype.val ((hK R' τ).2 ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ h₁ h₂)
    · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp he₂
      obtain rfl : R' = R := Subtype.ext e1
      obtain rfl := eq_of_heq e2
      obtain ⟨f, hf, -⟩ := (Fragment.matches_graftAt_iff _ _ _ _).mp h₂
      have := congrArg Subtype.val ((hK _ τ).2 ⟨F₁, hF₁⟩ F h₁ ⟨f, hf⟩)
      dsimp only at this
      exact (hne₁ (by rw [this]; exact Set.mem_singleton _)).elim
    · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp he₁
      obtain rfl : R' = R := Subtype.ext e1
      obtain rfl := eq_of_heq e2
      obtain ⟨f, hf, -⟩ := (Fragment.matches_graftAt_iff _ _ _ _).mp h₁
      have := congrArg Subtype.val ((hK _ τ).2 ⟨F₂, hF₂⟩ F h₂ ⟨f, hf⟩)
      dsimp only at this
      exact (hne₂ (by rw [this]; exact Set.mem_singleton _)).elim
    · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp he₁
      obtain rfl : R' = R := Subtype.ext e1
      obtain rfl := eq_of_heq e2
      obtain ⟨-, e2'⟩ := Sigma.mk.inj_iff.mp he₂
      obtain rfl := eq_of_heq e2'
      obtain ⟨f₁, hf₁, hm₁⟩ := (Fragment.matches_graftAt_iff _ _ _ _).mp h₁
      obtain ⟨f₂, hf₂, hm₂⟩ := (Fragment.matches_graftAt_iff _ _ _ _).mp h₂
      obtain rfl := Fragment.fill_injective _ (hf₁.trans hf₂.symm)
      have := (hK X (f₁ i)).2 ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ hm₁ hm₂
      rw [show H₁ = H₂ from congrArg Subtype.val this]

/-! ### KEEP's row -/

/-- **KEEP's row of the grafts**: summed over the fragments `H` of the rule of the hole, the rows
`Π sp` of the grafts `F[i := H]` give `F`'s row times the total of the hole's row. -/
theorem tsum_mass_graftAt (Q : ∀ R, G.Production R → ℝ≥0∞) {R : W} (F : K.FragmentSet R)
    (i : F.1.Hole) :
    ∑' H : {H : G.Fragment (F.1.holeRule i) | ⟨F.1.holeRule i, H⟩ ∈ K.frags},
        (F.1.graftAt i H.1).mass Q =
      F.1.mass Q * ∑' H : {H : G.Fragment (F.1.holeRule i) | ⟨F.1.holeRule i, H⟩ ∈ K.frags},
        H.1.mass Q := by
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun H => Fragment.mass_graftAt Q F.1 i H.1

/-- On a tiling system whose rules are productive, no graft of a fragment of the system is
already a fragment of the system. -/
theorem IsTiling.graftAt_notMem (hK : K.IsTiling) (hW : ∀ S ∈ W, G.IsProductive S) {R : W}
    (F : K.FragmentSet R) (i : F.1.Hole) {H : G.Fragment (F.1.holeRule i)}
    (hH : ⟨F.1.holeRule i, H⟩ ∈ K.frags) :
    (⟨R.1, F.1.graftAt i H⟩ : Σ R : V, G.Fragment R) ∉ K.frags := by
  intro hg
  have hfill : ∀ s : (F.1.graftAt i H).Hole,
      Nonempty (G.Derivation ((F.1.graftAt i H).holeRule s)) := fun s =>
    G.nonempty_derivation_of_isProductive (hW _ (K.holeRule_mem _ hg R.2 s))
  set τ := (F.1.graftAt i H).fill fun s => (hfill s).some
  obtain ⟨f, hf, -⟩ := (Fragment.matches_graftAt_iff _ _ _ τ).mp ⟨_, rfl⟩
  have := (isTiling_iff.mp hK R τ).2 ⟨_, hg⟩ F ⟨_, rfl⟩ ⟨f, hf⟩
  have h2 := congrArg (fun y : K.FragmentSet R => y.1.nodeCount) this
  have h3 : 1 ≤ H.nodeCount := (K.isNode _ hH).one_le_nodeCount
  dsimp only at h2
  rw [Fragment.nodeCount_graftAt] at h2
  omega

/-- **The step keeps KEEP's row total up to the hole's row.** On a tiling system whose rules are
productive, the total of `R`'s row after the step plus `F`'s row is the total before the step plus
`F`'s row times the total of the hole's row; where the hole's row has total one, `R`'s total is
unchanged. -/
theorem tsum_mass_inlineAt (Q : ∀ R, G.Production R → ℝ≥0∞) (hK : K.IsTiling)
    (hW : ∀ S ∈ W, G.IsProductive S) {R : W} (F : K.FragmentSet R) (i : F.1.Hole) :
    ∑' F' : {F' : G.Fragment R | ⟨R.1, F'⟩ ∈ (K.inlineAt F i).frags}, F'.1.mass Q + F.1.mass Q =
      ∑' F' : {F' : G.Fragment R | ⟨R.1, F'⟩ ∈ K.frags}, F'.1.mass Q +
        F.1.mass Q * ∑' H : {H : G.Fragment (F.1.holeRule i) | ⟨F.1.holeRule i, H⟩ ∈ K.frags},
          H.1.mass Q := by
  classical
  set A : Set (G.Fragment R) := {F' | ⟨R.1, F'⟩ ∈ K.frags}
  set B : Set (G.Fragment (F.1.holeRule i)) := {H | ⟨F.1.holeRule i, H⟩ ∈ K.frags}
  have hA' : {F' : G.Fragment R | ⟨R.1, F'⟩ ∈ (K.inlineAt F i).frags} =
      (A \ {F.1}) ∪ F.1.graftAt i '' B := by
    ext F'
    simp only [inlineAt, graftsAt, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_image, A, B]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨H, hH, he⟩)
      · exact Or.inl ⟨h1, fun h => h2 (by rw [h])⟩
      · exact Or.inr ⟨H, hH, (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm⟩
    · rintro (⟨h1, h2⟩ | ⟨H, hH, rfl⟩)
      · exact Or.inl ⟨h1, fun h => h2 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
      · exact Or.inr ⟨H, hH, rfl⟩
  have hdisj : Disjoint (A \ {F.1}) (F.1.graftAt i '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨h1, -⟩ ⟨H, hH, rfl⟩
    exact hK.graftAt_notMem hW F i hH h1
  have hAF : A = (A \ {F.1}) ∪ {F.1} := by
    rw [Set.sdiff_union_self, Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr (show F.1 ∈ A from F.2))]
  rw [hA', Summable.tsum_union_disjoint hdisj ENNReal.summable ENNReal.summable,
    tsum_image _ ((Fragment.graftAt_injective F.1 i).injOn), ← tsum_mass_graftAt]
  conv_rhs => rw [hAF, Summable.tsum_union_disjoint Set.disjoint_sdiff_left ENNReal.summable
    ENNReal.summable, tsum_singleton]
  ring

/-! ### The unit relation and the unit cycle -/

end FragmentSystem

namespace Fragment

/-- A fragment is **marked** when every node of it applies a marked production. -/
def AllMarked (U : ∀ R, Set (G.Production R)) : ∀ {R : V}, G.Fragment R → Prop
  | _, .hole _ => True
  | _, .node p ch => p ∈ U _ ∧ ∀ S i, AllMarked U (ch S i)

theorem AllMarked.graft {U : ∀ R, Set (G.Production R)} :
    ∀ {R : V} {F : G.Fragment R} (_ : F.AllMarked U) {g : ∀ s : F.Hole, G.Fragment (F.holeRule s)}
      (_ : ∀ s, (g s).AllMarked U), (F.graft g).AllMarked U
  | _, .hole _, _, _, hg => hg PUnit.unit
  | _, .node _ _, hF, _, hg => ⟨hF.1, fun S i => AllMarked.graft (hF.2 S i) fun _ => hg _⟩

theorem AllMarked.graftAt {U : ∀ R, Set (G.Production R)} {R : V} {F : G.Fragment R}
    (hF : F.AllMarked U) (i : F.Hole) {H : G.Fragment (F.holeRule i)} (hH : H.AllMarked U) :
    (F.graftAt i H).AllMarked U := by
  refine hF.graft fun s => ?_
  by_cases hs : s = i
  · subst hs
    rwa [graftAtFun_self]
  · rw [graftAtFun_ne F hs]
    trivial

end Fragment

namespace FragmentSystem

variable {W : Set V}

/-- **The unit relation** `R ▷ X` of a system at a set `U` of marked productions: some fragment
of `R`'s row has all its nodes marked and exactly one hole, at `X`. -/
def unitRel (U : ∀ R, Set (G.Production R)) (K : G.FragmentSystem W) (R X : W) : Prop :=
  ∃ F : K.FragmentSet R, F.1.AllMarked U ∧ F.1.holes = Finsupp.single X.1 1

/-- **On the one-node system the unit relation is the marked unit relation**: a marked
production of `R` whose reference multiset is one reference to `X`. -/
theorem unitRel_oneNode_iff (U : ∀ R, Set (G.Production R)) (R X : (Set.univ : Set V)) :
    unitRel U (oneNode G) R X ↔ ∃ p ∈ U R, G.mult R p = Finsupp.single X.1 1 := by
  constructor
  · rintro ⟨⟨F, p, hp⟩, hm, hh⟩
    change F = Fragment.ofProduction p at hp
    have hm' : F.AllMarked U := hm
    have hh' : F.holes = Finsupp.single X.1 1 := hh
    rw [hp] at hm' hh'
    exact ⟨p, hm'.1, (holes_ofProduction p).symm.trans hh'⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨⟨Fragment.ofProduction p, p, rfl⟩,
      (⟨hp, fun _ _ => trivial⟩ : (Fragment.ofProduction p).AllMarked U),
      (holes_ofProduction p).trans hb⟩

/-- A fragment of a row before a step, other than the replaced fragment `F` at `R`, is a fragment of
that row after the step. -/
theorem mem_inlineAt_of_mem (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R) (i : F.1.Hole)
    {R' : V} {F' : G.Fragment R'} (h : ⟨R', F'⟩ ∈ K.frags) (hne : (⟨R', F'⟩ : Σ R : V,
      G.Fragment R) ≠ ⟨R.1, F.1⟩) : ⟨R', F'⟩ ∈ (K.inlineAt F i).frags :=
  Or.inl ⟨h, hne⟩

/-- **A cycle survives the contraction of one edge.** Let a relation `r` lose at most the edge
`R → X` in `r'`, with every edge `X → b` of `r` becoming `R → b` in `r'`, and the same for a second
pair `q`, `q'` (references) containing `r`, `r'`. Then a cycle of `r` through a point `q`-reached
from `s` gives a cycle of `r'` through a point `q'`-reached from `s`. -/
theorem exists_cycle_of_contract {α : Type*} {r r' q q' : α → α → Prop} {R X s c : α}
    (hr : ∀ a b, r a b → r' a b ∨ (a = R ∧ b = X)) (hr2 : ∀ b, r X b → r' R b)
    (hq : ∀ a b, q a b → q' a b ∨ (a = R ∧ b = X)) (hq2 : ∀ b, q X b → q' R b)
    (hrq : ∀ a b, r a b → q a b) (hrq' : ∀ a b, r' a b → q' a b)
    (hs : Relation.ReflTransGen q s c) (hc : Relation.TransGen r c c) :
    ∃ c', Relation.ReflTransGen q' s c' ∧ Relation.TransGen r' c' c' := by
  -- reach
  have hreach : ∀ a, Relation.ReflTransGen q s a →
      Relation.ReflTransGen q' s a ∨ (a = X ∧ Relation.ReflTransGen q' s R) := by
    intro a ha
    induction ha with
    | refl => exact Or.inl .refl
    | @tail b a' _ hab ih =>
      rcases hq b a' hab with h | ⟨rfl, rfl⟩
      · rcases ih with ih | ⟨rfl, ih⟩
        · exact Or.inl (ih.tail h)
        · exact Or.inl (ih.tail (hq2 a' hab))
      · rcases ih with ih | ⟨rfl, ih⟩
        · exact Or.inr ⟨rfl, ih⟩
        · exact Or.inr ⟨rfl, ih⟩
  set rn : α → α → Prop := fun x y => x ≠ R ∧ r x y
  have hrn : ∀ a b, Relation.ReflTransGen rn a b → Relation.ReflTransGen r' a b := by
    intro a b h
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h
    rcases hr x y hxy.2 with h | ⟨h, -⟩
    · exact h
    · exact absurd h hxy.1
  have hrn_r : ∀ a b, Relation.ReflTransGen rn a b → Relation.ReflTransGen r a b :=
    fun a b h => Relation.ReflTransGen.mono (fun x y (hxy : rn x y) => hxy.2) _ _ h
  -- the last visit to `R`
  have hlast : ∀ b, Relation.TransGen r R b → ∃ a, r R a ∧ Relation.ReflTransGen rn a b := by
    intro b h
    induction h with
    | single h => exact ⟨_, h, .refl⟩
    | @tail b d _ hbd ih =>
      obtain ⟨a, ha, hab⟩ := ih
      by_cases hb : b = R
      · subst hb
        exact ⟨d, hbd, .refl⟩
      · exact ⟨a, ha, hab.tail ⟨hb, hbd⟩⟩
  -- a cycle through `R` survives
  have hR : Relation.TransGen r R R → Relation.TransGen r' R R := by
    intro h
    obtain ⟨a, ha, haR⟩ := hlast R h
    rcases hr R a ha with h' | ⟨-, rfl⟩
    · exact Relation.TransGen.head' h' (hrn _ _ haR)
    · rcases Relation.ReflTransGen.cases_head haR with hXR | ⟨y, hXy, hyR⟩
      · subst hXR
        exact .single (hr2 _ ha)
      · exact Relation.TransGen.head' (hr2 y hXy.2) (hrn _ _ hyR)
  -- split a cycle by whether it passes through `R`
  have hsplit : ∀ a b, Relation.TransGen r a b →
      Relation.TransGen rn a b ∨ (Relation.ReflTransGen r a R ∧ Relation.TransGen r R b) := by
    intro a b h
    induction h with
    | @single b h =>
      by_cases ha : a = R
      · subst ha
        exact Or.inr ⟨.refl, .single h⟩
      · exact Or.inl (.single ⟨ha, h⟩)
    | @tail b d hab hbd ih =>
      rcases ih with ih | ⟨h1, h2⟩
      · by_cases hb : b = R
        · subst hb
          exact Or.inr ⟨(Relation.ReflTransGen.mono (fun x y (hxy : rn x y) => hxy.2) _ _
            ih.to_reflTransGen),
            .single hbd⟩
        · exact Or.inl (ih.tail ⟨hb, hbd⟩)
      · exact Or.inr ⟨h1, h2.tail hbd⟩
  have hrq_r : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen q a b :=
    fun a b h => Relation.ReflTransGen.mono hrq _ _ h
  rcases hsplit c c hc with hcyc | ⟨hcR, hRc⟩
  · -- the cycle avoids `R` as a source: it survives
    have hcyc' : Relation.TransGen r' c c := by
      refine Relation.TransGen.mono (fun x y (hxy : rn x y) => ?_) _ _ hcyc
      rcases hr x y hxy.2 with h | ⟨h, -⟩
      · exact h
      · exact absurd h hxy.1
    rcases hreach c hs with h | ⟨rfl, hR'⟩
    · exact ⟨c, h, hcyc'⟩
    · obtain ⟨y, hXy, hyX⟩ := Relation.TransGen.head'_iff.mp hcyc
      refine ⟨_, ?_, hcyc'⟩
      exact (hR'.tail (hrq' _ _ (hr2 y hXy.2))).trans
        (Relation.ReflTransGen.mono hrq' _ _ (hrn _ _ hyX))
  · -- the cycle passes through `R`
    have hRR : Relation.TransGen r R R := Relation.TransGen.trans_left hRc hcR
    refine ⟨R, ?_, hR hRR⟩
    rcases hreach R (hs.trans (hrq_r _ _ hcR)) with h | ⟨-, h⟩
    · exact h
    · exact h

/-- **Systems reached by a finite word of marked inlinings**: each step is INLINE at the hole of a
fragment with all nodes marked and exactly one hole. -/
inductive IsMarkedInlineWord (U : ∀ R, Set (G.Production R)) :
    G.FragmentSystem W → G.FragmentSystem W → Prop
  /-- The empty word. -/
  | refl (K : G.FragmentSystem W) : IsMarkedInlineWord U K K
  /-- One more step, at a one-hole marked fragment. -/
  | step {K₁ K₂ : G.FragmentSystem W} (h : IsMarkedInlineWord U K₁ K₂) {R : W} (F : K₂.FragmentSet
      R)
      (hF : F.1.AllMarked U) {X : V} (hX : F.1.holes = Finsupp.single X 1) (i : F.1.Hole) :
      IsMarkedInlineWord U K₁ (K₂.inlineAt F i)

/-- A unit edge is a reference. -/
theorem unitRel.refs {U : ∀ R, Set (G.Production R)} {K : G.FragmentSystem W} {a b : W}
    (h : unitRel U K a b) : (fragmentSkeleton K).Refs a b := by
  obtain ⟨F', -, hh⟩ := h
  refine (refs_fragmentSkeleton_iff K a b).mpr ⟨F', (F'.1.holes_ne_zero_iff _).mp ?_⟩
  rw [hh, Finsupp.single_eq_same]
  exact one_ne_zero

/-- **A unit cycle survives one step at a one-hole marked fragment**: if the unit relation has a
cycle through a rule reached from `s`, so does the unit relation after the step, through a rule
reached from `s` there. -/
theorem exists_unit_cycle_inlineAt (U : ∀ R, Set (G.Production R)) (K : G.FragmentSystem W)
    {R : W} (F : K.FragmentSet R) (hF : F.1.AllMarked U) {X : V} (hX : F.1.holes = Finsupp.single X
        1)
    (i : F.1.Hole) {s c : W} (hs : Relation.ReflTransGen (fragmentSkeleton K).Refs s c)
    (hc : Relation.TransGen (unitRel U K) c c) :
    ∃ c', Relation.ReflTransGen (fragmentSkeleton (K.inlineAt F i)).Refs s c' ∧
      Relation.TransGen (unitRel U (K.inlineAt F i)) c' c' := by
  classical
  have hXi : F.1.holeRule i = X := by
    have := F.1.holes_holeRule_ne_zero i
    rw [hX, Finsupp.single_apply] at this
    by_contra h
    exact this (if_neg (Ne.symm h))
  set X' : W := ⟨F.1.holeRule i, F.holeRule_mem i⟩
  -- the graft of `H` has the holes of `H`
  have hgraft : ∀ H : G.Fragment (F.1.holeRule i), (F.1.graftAt i H).holes = H.holes := by
    intro H
    have := Fragment.holes_graftAt F.1 i H
    have e : Finsupp.single (F.1.holeRule i) 1 = Finsupp.single X 1 := by rw [hXi]
    rw [hX, e, add_comm] at this
    exact add_left_cancel this
  -- the fragment `F` itself
  have hisF : ∀ {a : W} (F' : K.FragmentSet a), (⟨a.1, F'.1⟩ : Σ R : V, G.Fragment R) = ⟨R.1, F.1⟩ →
      a = R ∧ F'.1.holes = Finsupp.single X 1 := by
    intro a F' he
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp he
    obtain rfl : a = R := Subtype.ext e1
    exact ⟨rfl, (eq_of_heq e2).symm ▸ hX⟩
  refine exists_cycle_of_contract (R := R) (X := X') ?_ ?_ ?_ ?_ ?_ ?_ hs hc
  · rintro a b ⟨F', hm, hh⟩
    by_cases he : (⟨a.1, F'.1⟩ : Σ R : V, G.Fragment R) = ⟨R.1, F.1⟩
    · obtain ⟨rfl, h2⟩ := hisF F' he
      refine Or.inr ⟨rfl, Subtype.ext ?_⟩
      rw [hh] at h2
      change b.1 = F.1.holeRule i
      rw [hXi]
      exact (Finsupp.single_left_injective one_ne_zero h2)
    · exact Or.inl ⟨⟨F'.1, Or.inl ⟨F'.2, he⟩⟩, hm, hh⟩
  · rintro b ⟨H, hm, hh⟩
    refine ⟨⟨F.1.graftAt i H.1, Or.inr ⟨H.1, H.2, rfl⟩⟩, hF.graftAt i hm, ?_⟩
    exact (hgraft H.1).trans hh
  · intro a b hab
    obtain ⟨F', t, ht⟩ := (refs_fragmentSkeleton_iff K a b).mp hab
    by_cases he : (⟨a.1, F'.1⟩ : Σ R : V, G.Fragment R) = ⟨R.1, F.1⟩
    · obtain ⟨rfl, h2⟩ := hisF F' he
      refine Or.inr ⟨rfl, Subtype.ext ?_⟩
      have := F'.1.holes_holeRule_ne_zero t
      rw [h2, ht, Finsupp.single_apply] at this
      change b.1 = F.1.holeRule i
      rw [hXi]
      by_contra hb
      exact this (if_neg fun h => hb h.symm)
    · exact Or.inl ((refs_fragmentSkeleton_iff _ a b).mpr ⟨⟨F'.1, Or.inl ⟨F'.2, he⟩⟩, t, ht⟩)
  · intro b hb
    obtain ⟨H, t, ht⟩ := (refs_fragmentSkeleton_iff K X' b).mp hb
    refine (refs_fragmentSkeleton_iff _ R b).mpr ⟨⟨F.1.graftAt i H.1, Or.inr ⟨H.1, H.2, rfl⟩⟩,
      ?_⟩
    have h1 := H.1.holes_holeRule_ne_zero t
    rw [← hgraft H.1, ht] at h1
    exact (Fragment.holes_ne_zero_iff _ _).mp h1
  · exact fun a b h => h.refs
  · exact fun a b h => h.refs

/-- **A unit cycle survives every finite word of marked inlinings**: if the unit relation of `K₁`
has a cycle through a rule reached from `s`, so does the unit relation of every system reached
from `K₁` by inlinings at one-hole marked fragments, through a rule reached from `s` there. -/
theorem IsMarkedInlineWord.exists_unit_cycle {U : ∀ R, Set (G.Production R)}
    {K₁ K₂ : G.FragmentSystem W} (h : IsMarkedInlineWord U K₁ K₂) {s c : W}
    (hs : Relation.ReflTransGen (fragmentSkeleton K₁).Refs s c)
    (hc : Relation.TransGen (unitRel U K₁) c c) :
    ∃ c', Relation.ReflTransGen (fragmentSkeleton K₂).Refs s c' ∧
      Relation.TransGen (unitRel U K₂) c' c' := by
  induction h with
  | refl => exact ⟨c, hs, hc⟩
  | step _ F hF hX i ih =>
    obtain ⟨c', hs', hc'⟩ := ih
    exact exists_unit_cycle_inlineAt U _ F hF hX i hs' hc'

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
