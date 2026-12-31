/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentInlining

/-!
# INLINE to depth `h`

Fix a set `V₀` of rules. Inlining every reference to a rule outside `V₀`, to depth `h`, gives the
*depth-`h` system*: at every rule `R`, the fragments whose root applies a production of `R`, whose
references into `V₀` are holes, and whose references outside `V₀` are expanded to depth `h` and left
as holes below. Each depth system tiles `G`. A fragment of the depth-`h` system with no hole outside
`V₀` is *stable*: it stays in every later depth system; every other fragment lies in no two
consecutive ones. The liminf of the depth systems is the set of stable fragments (identified with
the blocks at `V₀` in `PricedGrammars/Countable/FragmentLimit.lean`). A unit production `T → ⟨T⟩`
outside `V₀` gives a unit cycle in every depth system.

## Main definitions

* `CountableSkeleton.Fragment.IsDepthFragment`, `CountableSkeleton.Fragment.IsClosed`,
  `CountableSkeleton.Fragment.IsBlockFragment` — the fragments of the depth-`h` system, the
  fragments with all holes in `V₀`, and the stable fragments (closed fragments of some depth).
* `CountableSkeleton.Derivation.depthTruncate` — a derivation cut at depth `h` outside `V₀` and at
  every reference into `V₀`.
* `CountableSkeleton.FragmentSystem.depthSystem` — the depth-`h` system on `Set.univ`.
* `CountableSkeleton.FragmentSystem.liminf` — the fragments that lie in every system of a
  sequence from some index on.

## Main results

* `CountableSkeleton.FragmentSystem.isTiling_depthSystem` — every depth system tiles `G`; any
  `V₀`, no hypothesis.
* `CountableSkeleton.FragmentSystem.depthSystem_zero` — the depth-`0` system is `G`'s one-node
  system.
* `CountableSkeleton.Fragment.IsDepthFragment.of_le_of_closed`,
  `CountableSkeleton.Fragment.IsDepthFragment.closed_of_succ` — a fragment with all its holes in
  `V₀` stays from its depth on, and only such a fragment lies in two consecutive depth systems.
* `CountableSkeleton.FragmentSystem.depthSystem_succ_frags` — each depth is one lift and one mask
  of the previous one.
* `CountableSkeleton.FragmentSystem.liminf_depthSystem` — the liminf of the depth systems is the
  set of stable fragments.
* `CountableSkeleton.FragmentSystem.unitRel_depthSystem` — a marked unit production `T → ⟨T⟩` with
  `T ∉ V₀` gives a unit cycle at `T` in every depth system: no finite depth removes it.

## Modeling decisions

* **Depth.** The root is level one; a reference into `V₀` below the root is always a hole; a
  reference outside `V₀` at level `k` is expanded when `k ≤ h` and is a hole at level `h + 1`. The
  depth-`0` system is the one-node system.
* **Every rule is a rule of the depth systems.** They live on `Set.univ`: the rules outside `V₀`
  keep their own depth-`h` fragments, so that the system tiles `G` at every rule; the limit is
  read on `V₀`.
* **The liminf is a set, not a system.** At a rule without a stable fragment the liminf has no
  fragment there.
* **One simultaneous step per depth.** The depth-`(h+1)` system is one lift of the fragments of
  depth `h + 1` and one mask of the fragments of depth `h` with a hole outside `V₀` (a countable
  set of each; `depthSystem_succ_frags`). It is not written as a word of single steps.

## Scope

The depth systems' rows are not shown to carry a law (their totals under a law are not computed
here), and the convergence of KEEP's row masses of the stable fragments to the row mass is not
stated. The order of single steps is not treated: order-freedom is the statement that the limit is
the set of stable fragments, which names no order. That each depth is a finite word of single
INLINE steps where rows are finite is not proved.

## Tags

countable skeleton, inlining, core rule set, block, depth, liminf, fragment
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace Fragment

/-- A fragment **of the depth-`h` system** at `V₀`: its root is a node; below it a reference into
`V₀` is a hole, and a reference outside `V₀` is expanded down to depth `h` and is a hole below. -/
def IsDepthFragment (V₀ : Set V) : ℕ → ∀ {R : V}, G.Fragment R → Prop
  | _, _, .hole _ => False
  | 0, _, .node _ ch => ∀ T i, ch T i = .hole T
  | h + 1, _, .node _ ch => ∀ T i,
      (T ∈ V₀ ∧ ch T i = .hole T) ∨ (T ∉ V₀ ∧ IsDepthFragment V₀ h (ch T i))

/-- A fragment is **closed** at `V₀` when all its holes lie in `V₀`. -/
def IsClosed (V₀ : Set V) {R : V} (F : G.Fragment R) : Prop := ∀ s, F.holeRule s ∈ V₀

/-- A **stable fragment** at `V₀`: a closed fragment of some depth system. -/
def IsBlockFragment (V₀ : Set V) {R : V} (F : G.Fragment R) : Prop :=
  ∃ h, IsDepthFragment V₀ h F ∧ IsClosed V₀ F

/-- A hole is in no depth system. -/
theorem not_isDepthFragment_hole {V₀ : Set V} (h : ℕ) (R : V) :
    ¬ IsDepthFragment V₀ h (hole R : G.Fragment R) := by
  cases h <;> exact id

theorem IsDepthFragment.isNode {V₀ : Set V} :
    ∀ {h : ℕ} {R : V} {F : G.Fragment R}, IsDepthFragment V₀ h F → F.IsNode
  | _, _, .hole _, hF => (not_isDepthFragment_hole _ _ hF).elim
  | _, _, .node _ _, _ => trivial

theorem isClosed_node_iff {V₀ : Set V} {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Fragment S) :
    IsClosed V₀ (node p ch) ↔ ∀ T i, IsClosed V₀ (ch T i) := by
  constructor
  · intro h T i s
    exact h ⟨⟨⟨T, mem_support_of_fin i⟩, i⟩, s⟩
  · intro h s
    exact h _ _ s.2

theorem isClosed_hole_iff {V₀ : Set V} (T : V) : IsClosed V₀ (hole T : G.Fragment T) ↔ T ∈ V₀ :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- **A closed fragment of the depth-`h` system lies in the depth-`(h+1)` system.** -/
theorem IsDepthFragment.succ_of_closed {V₀ : Set V} :
    ∀ {h : ℕ} {R : V} {F : G.Fragment R}, IsDepthFragment V₀ h F → IsClosed V₀ F →
      IsDepthFragment V₀ (h + 1) F
  | _, _, .hole _, hF, _ => (Fragment.not_isDepthFragment_hole _ _ hF).elim
  | 0, _, .node p ch, hF, hc => fun T i => by
      have hT := (isClosed_node_iff p ch).mp hc T i
      rw [hF T i] at hT ⊢
      exact Or.inl ⟨(isClosed_hole_iff T).mp hT, rfl⟩
  | h + 1, _, .node p ch, hF, hc => fun T i => by
      rcases hF T i with ⟨hT, he⟩ | ⟨hT, hd⟩
      · exact Or.inl ⟨hT, he⟩
      · exact Or.inr ⟨hT, IsDepthFragment.succ_of_closed hd ((isClosed_node_iff p ch).mp hc T i)⟩

/-- A closed fragment of the depth-`h` system lies in every later one. -/
theorem IsDepthFragment.of_le_of_closed {V₀ : Set V} {h h' : ℕ} (hh : h ≤ h') {R : V}
    {F : G.Fragment R} (hF : IsDepthFragment V₀ h F) (hc : IsClosed V₀ F) :
    IsDepthFragment V₀ h' F := by
  induction hh with
  | refl => exact hF
  | step _ ih => exact ih.succ_of_closed hc

/-- **Only a closed fragment lies in two consecutive depth systems.** -/
theorem IsDepthFragment.closed_of_succ {V₀ : Set V} :
    ∀ {h : ℕ} {R : V} {F : G.Fragment R}, IsDepthFragment V₀ h F → IsDepthFragment V₀ (h + 1) F →
      IsClosed V₀ F
  | _, _, .hole _, hF, _ => (Fragment.not_isDepthFragment_hole _ _ hF).elim
  | 0, _, .node p ch, hF, hF' => (isClosed_node_iff p ch).mpr fun T i => by
      rcases hF' T i with ⟨hT, he⟩ | ⟨-, hd⟩
      · rw [he]
        exact (isClosed_hole_iff T).mpr hT
      · rw [hF T i] at hd
        exact hd.elim
  | h + 1, _, .node p ch, hF, hF' => (isClosed_node_iff p ch).mpr fun T i => by
      rcases hF T i with ⟨hT, he⟩ | ⟨hT, hd⟩
      · rw [he]
        exact (isClosed_hole_iff T).mpr hT
      · rcases hF' T i with ⟨hT', -⟩ | ⟨-, hd'⟩
        · exact absurd hT' hT
        · exact IsDepthFragment.closed_of_succ hd hd'

end Fragment

namespace Derivation

open Classical in
/-- **The depth-`h` truncation** of a derivation at `V₀`: its root's production, every reference
into `V₀` below the root cut to a hole, every reference outside `V₀` expanded down to depth `h`
and cut below. -/
def depthTruncate (V₀ : Set V) : ℕ → ∀ {R : V}, G.Derivation R → G.Fragment R
  | 0, _, .node p _ => .node p fun T _ => .hole T
  | h + 1, _, .node p ch => .node p fun T i =>
      if T ∈ V₀ then .hole T else depthTruncate V₀ h (ch T i)

theorem isDepthFragment_depthTruncate (V₀ : Set V) :
    ∀ (h : ℕ) {R : V} (τ : G.Derivation R),
      Fragment.IsDepthFragment V₀ h (depthTruncate V₀ h τ)
  | 0, _, .node _ _ => fun _ _ => rfl
  | h + 1, _, .node p ch => fun T i => by
      classical
      by_cases hT : T ∈ V₀
      · refine Or.inl ⟨hT, ?_⟩
        simp only [if_pos hT]
      · refine Or.inr ⟨hT, ?_⟩
        simp only [if_neg hT]
        exact isDepthFragment_depthTruncate V₀ h (ch T i)

/-- **A derivation extends its truncation.** -/
theorem matches_depthTruncate (V₀ : Set V) :
    ∀ (h : ℕ) {R : V} (τ : G.Derivation R), (depthTruncate V₀ h τ).Matches τ
  | 0, _, .node p ch => (Fragment.matches_node_iff p _ _).mpr
      ⟨ch, rfl, fun _ _ => Fragment.matches_hole _ _⟩
  | h + 1, _, .node p ch => by
      classical
      refine (Fragment.matches_node_iff p _ _).mpr ⟨ch, rfl, fun T i => ?_⟩
      by_cases hT : T ∈ V₀
      · simp only [if_pos hT]
        exact Fragment.matches_hole _ _
      · simp only [if_neg hT]
        exact matches_depthTruncate V₀ h (ch T i)

/-- **A fragment of the depth-`h` system extended by a derivation is its truncation.** -/
theorem eq_depthTruncate (V₀ : Set V) :
    ∀ (h : ℕ) {R : V} (F : G.Fragment R) (τ : G.Derivation R),
      Fragment.IsDepthFragment V₀ h F → F.Matches τ → F = depthTruncate V₀ h τ
  | _, _, .hole _, _, hF, _ => (Fragment.not_isDepthFragment_hole _ _ hF).elim
  | 0, _, .node p ch, τ, hF, hm => by
      obtain ⟨c, rfl, -⟩ := (Fragment.matches_node_iff p ch τ).mp hm
      simp only [depthTruncate]
      congr 1
      funext T i
      exact hF T i
  | h + 1, _, .node p ch, τ, hF, hm => by
      classical
      obtain ⟨c, rfl, hc⟩ := (Fragment.matches_node_iff p ch τ).mp hm
      simp only [depthTruncate]
      congr 1
      funext T i
      rcases hF T i with ⟨hT, he⟩ | ⟨hT, hd⟩
      · rw [if_pos hT, he]
      · rw [if_neg hT]
        exact eq_depthTruncate V₀ h (ch T i) (c T i) hd (hc T i)

/-- A derivation of height at most `h + 1` is cut by its depth-`h` truncation only at `V₀`. -/
theorem isClosed_depthTruncate (V₀ : Set V) :
    ∀ (h : ℕ) {R : V} (τ : G.Derivation R), τ.height ≤ h + 1 →
      Fragment.IsClosed V₀ (depthTruncate V₀ h τ)
  | 0, _, .node p ch, hτ => (Fragment.isClosed_node_iff p _).mpr fun T i => by
      refine (Fragment.isClosed_hole_iff T).mpr ?_
      by_contra hT
      have := (Derivation.height_child_lt p ch T i).trans_le hτ
      have := (ch T i).one_le_height
      omega
  | h + 1, _, .node p ch, hτ => by
      classical
      refine (Fragment.isClosed_node_iff p _).mpr fun T i => ?_
      by_cases hT : T ∈ V₀
      · simp only [if_pos hT]
        exact (Fragment.isClosed_hole_iff T).mpr hT
      · simp only [if_neg hT]
        exact isClosed_depthTruncate V₀ h (ch T i)
          (Nat.lt_succ_iff.mp ((Derivation.height_child_lt p ch T i).trans_le hτ))

end Derivation

namespace FragmentSystem

open Classical in
/-- Some fragment of the depth-`h` system at every rule. -/
def anyDepthFragment (V₀ : Set V) : ℕ → ∀ R : V, G.Fragment R
  | 0, R => Fragment.ofProduction (G.nonempty R).some
  | h + 1, R => .node (G.nonempty R).some fun T _ =>
      if T ∈ V₀ then .hole T else anyDepthFragment V₀ h T

theorem isDepthFragment_anyDepthFragment (V₀ : Set V) :
    ∀ (h : ℕ) (R : V), Fragment.IsDepthFragment V₀ h (anyDepthFragment (G := G) V₀ h R)
  | 0, _ => fun _ _ => rfl
  | h + 1, _ => fun T _ => by
      classical
      by_cases hT : T ∈ V₀
      · exact Or.inl ⟨hT, by simp only [if_pos hT]⟩
      · refine Or.inr ⟨hT, ?_⟩
        simp only [if_neg hT]
        exact isDepthFragment_anyDepthFragment V₀ h T

/-- **The depth-`h` system** at `V₀`, on every rule: the fragments of depth `h`. -/
def depthSystem (V₀ : Set V) (h : ℕ) : G.FragmentSystem Set.univ where
  frags := {x | Fragment.IsDepthFragment V₀ h x.2}
  isNode _ hx := Fragment.IsDepthFragment.isNode hx
  holeRule_mem _ _ _ _ := Set.mem_univ _
  nonempty R _ := ⟨_, isDepthFragment_anyDepthFragment V₀ h R⟩

theorem mem_depthSystem_frags {V₀ : Set V} {h : ℕ} {x : Σ R : V, G.Fragment R} :
    x ∈ (depthSystem V₀ h).frags ↔ Fragment.IsDepthFragment V₀ h x.2 := Iff.rfl

/-- **The depth-`0` system is the one-node system.** -/
theorem depthSystem_zero (V₀ : Set V) : (depthSystem V₀ 0).frags = (oneNode G).frags := by
  ext ⟨R, F⟩
  rw [mem_depthSystem_frags]
  constructor
  · intro hF
    cases F with
    | hole => exact (Fragment.not_isDepthFragment_hole _ _ hF).elim
    | node p ch =>
      refine ⟨p, ?_⟩
      change Fragment.node p ch = Fragment.node p _
      congr 1
      funext T i
      exact hF T i
  · rintro ⟨p, hp⟩
    change F = Fragment.ofProduction p at hp
    dsimp only
    rw [hp]
    exact fun _ _ => rfl

/-- **Every depth system tiles `G`.** -/
theorem isTiling_depthSystem (V₀ : Set V) (h : ℕ) : (depthSystem (G := G) V₀ h).IsTiling := by
  rw [isTiling_iff]
  intro R τ
  refine ⟨⟨⟨_, mem_depthSystem_frags.mpr (Derivation.isDepthFragment_depthTruncate V₀ h τ)⟩,
    Derivation.matches_depthTruncate V₀ h τ⟩, fun F₁ F₂ h₁ h₂ => Subtype.ext ?_⟩
  exact (Derivation.eq_depthTruncate V₀ h _ τ (mem_depthSystem_frags.mp F₁.2) h₁).trans
    (Derivation.eq_depthTruncate V₀ h _ τ (mem_depthSystem_frags.mp F₂.2) h₂).symm

/-- **The liminf** of a sequence of systems: the fragments that lie in every system of the
sequence from some index on. -/
def liminf {W : Set V} (K : ℕ → G.FragmentSystem W) : Set (Σ R : V, G.Fragment R) :=
  ⋃ n, ⋂ h ≥ n, (K h).frags

/-- **The liminf of the depth systems is the set of stable fragments.** -/
theorem liminf_depthSystem (V₀ : Set V) :
    liminf (depthSystem (G := G) V₀) = {x | Fragment.IsBlockFragment V₀ x.2} := by
  ext x
  simp only [liminf, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, mem_depthSystem_frags]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn n le_rfl, (hn n le_rfl).closed_of_succ (hn (n + 1) (Nat.le_succ n))⟩
  · rintro ⟨n, hd, hc⟩
    exact ⟨n, fun h hh => hd.of_le_of_closed hh hc⟩

/-- **Each depth is one lift and one mask**: the depth-`(h+1)` system is the depth-`h` system with
the fragments of depth `h + 1` added (a lift) and the fragments of depth `h` with a hole outside
`V₀` removed (a mask); the closed fragments of depth `h` stay. -/
theorem depthSystem_succ_frags (V₀ : Set V) (h : ℕ) :
    (depthSystem (G := G) V₀ (h + 1)).frags =
      ((depthSystem V₀ h).frags ∪ (depthSystem V₀ (h + 1)).frags) \
        {x | x ∈ (depthSystem V₀ h).frags ∧ ¬ Fragment.IsClosed V₀ x.2} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, mem_depthSystem_frags, not_and,
    not_not]
  constructor
  · intro hx
    exact ⟨Or.inr hx, fun hx' => hx'.closed_of_succ hx⟩
  · rintro ⟨hx | hx, hc⟩
    · exact hx.succ_of_closed (hc hx)
    · exact hx

/-- **A unit production outside `V₀` gives a unit cycle in every depth system**: a marked
production `p` of `T ∉ V₀` with reference multiset `⟨T⟩` gives the chain of `h + 1` copies of `p`
ending in a hole at `T`, in the depth-`h` system. -/
theorem unitRel_depthSystem (U : ∀ R, Set (G.Production R)) (V₀ : Set V) {T : V} (hT : T ∉ V₀)
    {p : G.Production T} (hp : p ∈ U T) (hb : G.mult T p = Finsupp.single T 1) (h : ℕ) :
    unitRel U (depthSystem V₀ h) ⟨T, trivial⟩ ⟨T, trivial⟩ := by
  classical
  -- the chain `p^{n+1}(hole)`
  let chain : ℕ → G.Fragment T := fun n => Nat.rec (Fragment.ofProduction p)
    (fun _ F => Fragment.node p fun S _ => if hS : S = T then hS ▸ F else .hole S) n
  have hdepth : ∀ n, Fragment.IsDepthFragment V₀ n (chain n) ∧ (chain n).AllMarked U ∧
      (chain n).holes = Finsupp.single T 1 := by
    have hS : ∀ S, G.mult T p S ≠ 0 → S = T := fun S hS => by
      rw [hb, Finsupp.single_apply] at hS
      by_contra h'
      exact hS (if_neg (Ne.symm h'))
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ => rfl, ⟨hp, fun _ _ => trivial⟩, ?_⟩
      exact (holes_ofProduction p).trans hb
    | succ n ih =>
      refine ⟨fun S i => ?_, ⟨hp, fun S i => ?_⟩, ?_⟩
      · obtain rfl := hS S (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
        refine Or.inr ⟨hT, ?_⟩
        simp only
        exact ih.1
      · obtain rfl := hS S (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
        simp only
        exact ih.2.1
      · change (Fragment.node p fun S _ => if hS : S = T then hS ▸ chain n else .hole S).holes = _
        rw [Fragment.holes_node]
        have hmem : T ∈ (G.mult T p).support := by rw [hb]; simp
        have h1 : (0 : ℕ) < G.mult T p T := by rw [hb]; simp
        rw [Fintype.sum_eq_single (⟨⟨T, hmem⟩, ⟨0, h1⟩⟩ : G.ChildRef p) ?_]
        · simpa using ih.2.2
        · rintro ⟨⟨S, hS'⟩, j⟩ hne
          exfalso
          apply hne
          obtain rfl := hS S (Finsupp.mem_support_iff.mp hS')
          have hj : j.1 = 0 := by
            have : j.1 < G.mult S p S := j.2
            have h2 : G.mult S p S = 1 := by rw [hb]; simp
            omega
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  exact ⟨⟨chain h, mem_depthSystem_frags.mpr (hdepth h).1⟩, (hdepth h).2⟩

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
