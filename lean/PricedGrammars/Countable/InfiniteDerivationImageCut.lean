/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.InfiniteDerivationImage
public import PricedGrammars.Countable.InliningDerivations
import PricedGrammars.Countable.CoreRuleSetEvents

/-!
# The image of a derivation is the cut at the core-rule nodes

Let `G` be a countable skeleton with countably many rules, `V₀` a set of rules, `s ∈ V₀` and `Q` a
proper law. `PricedGrammars/Countable/InfiniteDerivationImage.lean` builds the image of a
derivation, finite or not, on the grammar inlined onto `V₀` (`pieceImage`, read as a tree of the
inlined grammar by `inlineOntoTree`). This module proves that it is the same cut as the finite one:
on a finished derivation the image is the bijection `inlineOntoDerivationEquiv` of finite
derivations, up to the order of siblings, and keeps the mass; and the image of a derivation all of
whose pieces are finite is finite iff the derivation is. It then states the whole reading of the
image in one theorem.

## Main definitions

* `PricedGrammars.CountableSkeleton.Derivation.SiblingEquiv` — two derivations equal up to the
  order of siblings (at every node the same production and the same multiset of child subtrees).
* `PricedGrammars.CountableSkeleton.leafAddress` — the address of the `k`-th core-rule leaf of a
  block, in the order the finite cut gives the leaves.

## Main results

* `PricedGrammars.CountableSkeleton.exists_inlineOntoTree_eq_toTree` — where the derivation from
  `s` is a finished derivation `τ` (and a block exists at every rule of `V₀`), the image is the
  tree of a derivation of the inlined grammar equal to `inlineOntoDerivationEquiv τ` up to the
  order of siblings, with the same mass under the block rows as `τ` under any rows;
  `PricedGrammars.CountableSkeleton.exists_siblingEquiv_of_tree_eq_inlineOntoExpand` — its form at
  every core rule.
* `PricedGrammars.CountableSkeleton.finite_inlineOntoTree_iff` — where every piece is finite, the
  image is finite iff the derivation is;
  `PricedGrammars.CountableSkeleton.finite_inlineOntoTree_of_mem_extinct` — the image of a finite
  derivation is finite, with no hypothesis.
* `PricedGrammars.CountableSkeleton.pieceImage_snd_eq_none_iff` — a node of the tree of pieces
  carries the infinite-piece mark exactly when its piece is infinite.
* `PricedGrammars.CountableSkeleton.inlineOntoTree_image` — **the image in one statement**: the
  infinite-piece mark sits exactly at the infinite pieces; the image is a tree of the inlined
  grammar exactly on the event that every piece is finite, and there it is finite iff the
  derivation is; on finished derivations it is the finite cut up to the order of siblings, mass
  kept; the piece at the root is infinite with probability the unfinished mass `em_{V₀}(s)`; where
  the row mass is one at every rule of `V₀`, the image has the tree law of the inlined law and
  every piece is finite almost surely. Countably many rules; the finished-derivation and law
  clauses need a block at every rule of `V₀`, the law clause row mass one.
* `PricedGrammars.CountableSkeleton.Derivation.derivMass_eq_of_siblingEquiv` — reordering
  siblings keeps the derivation mass;
  `PricedGrammars.CountableSkeleton.Derivation.finite_setOf_toTree_isSome` — a finished derivation
  has finitely many nodes.
* `PricedGrammars.CountableSkeleton.tree_shift_leafAddress`,
  `PricedGrammars.CountableSkeleton.tree_killedChildren_eq_toTree`,
  `PricedGrammars.CountableSkeleton.exists_leafAddress_eq`,
  `PricedGrammars.CountableSkeleton.leafAddress_injective` — a block with derivations plugged into
  its leaves: its piece is the block, the subtree at the `k`-th leaf is the `k`-th derivation, and
  the leaves in the finite cut's order are exactly the holes of the block.

## Modeling decisions

* The order of siblings differs between the two cuts and is not chosen to agree: the finite cut
  orders the leaves of a block through `leafSplitEquiv`, an equivalence of finite types chosen by
  cardinality, while the image orders the holes of a piece by a fixed enumeration of the
  addresses (`MarkedGaltonWatson.holeSlot`), which is defined on infinite trees as well. The
  relation proved is `Derivation.SiblingEquiv`: at every node the same production and the same
  multiset of child subtrees, each up to the order of siblings; it keeps the derivation mass
  (`Derivation.derivMass_eq_of_siblingEquiv`).
* Off the event that every piece is finite, `inlineOntoTree` is a truncated tree, not an image;
  every statement about it as an image is made on that event or on finished derivations.

## Scope

* The image and the finite cut are not proved equal as trees; only up to the order of siblings.
* Only the derivation mass is stated to be kept by `Derivation.SiblingEquiv`; no other functional
  is treated here.

## Tags

inlining, core rule set, block, derivation tree, sibling order, finite cut
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace BlockSpace

/-! ### Derivations equal up to the order of siblings -/

namespace Derivation

variable {W : Type*} {H : CountableSkeleton W}

/-- **Two derivations equal up to the order of siblings**: the same production at the root, and,
for every rule, a reordering of the root's children of that rule after which the children are
pairwise equal up to the order of their own siblings. Equivalently, at every node the two trees
have the same production and the same multiset of child subtrees, each read up to the order of
siblings. -/
inductive SiblingEquiv : ∀ {R : W}, H.Derivation R → H.Derivation R → Prop
  | node {R : W} (p : H.Production R) (ch ch' : ∀ S, Fin (H.mult R p S) → H.Derivation S)
      (e : ∀ S, Fin (H.mult R p S) ≃ Fin (H.mult R p S))
      (h : ∀ S k, SiblingEquiv (ch S (e S k)) (ch' S k)) :
      SiblingEquiv (.node p ch) (.node p ch')

/-- **Reordering siblings keeps the derivation mass.** -/
theorem derivMass_eq_of_siblingEquiv (Q : ∀ R, H.Production R → ℝ≥0∞) {R : W}
    {σ σ' : H.Derivation R} (h : SiblingEquiv σ σ') : H.derivMass Q σ = H.derivMass Q σ' := by
  induction h with
  | node p ch ch' e _ ih =>
    rw [derivMass_node, derivMass_node]
    congr 1
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [← (e S).prod_comp (fun k => H.derivMass Q (ch S k))]
    exact Finset.prod_congr rfl fun k _ => ih S k

/-- A finished derivation has finitely many nodes, read as a tree on addresses. -/
theorem finite_setOf_toTree_isSome {R : W} (τ : H.Derivation R) :
    {a : Address W | (τ.toTree a).isSome}.Finite := by
  induction τ with
  | @node R p ch ih =>
    refine ((Set.finite_singleton []).union (Set.Finite.biUnion
      (s := (slots (H.mult R p) : Set (W × ℕ))) (slots _).finite_toSet
      (t := fun x => if h : x.2 < H.mult R p x.1 then
        (x :: ·) '' {a | ((ch x.1 ⟨x.2, h⟩).toTree a).isSome} else ∅) fun x _ => ?_)).subset ?_
    · split_ifs with h
      · exact (ih x.1 ⟨x.2, h⟩).image _
      · exact Set.finite_empty
    rintro (_ | ⟨⟨S, i⟩, a⟩) ha
    · exact Or.inl rfl
    · rw [Set.mem_ofPred_eq, toTree_cons] at ha
      split_ifs at ha with hi
      · refine Or.inr (Set.mem_biUnion (x := (S, i)) (Finset.mem_coe.2 (mem_slots.2 hi)) ?_)
        rw [dif_pos hi]
        exact ⟨a, ha, rfl⟩
      · simp at ha

end Derivation

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The core-rule leaves of a block in the order of the finite cut -/

open Classical in
/-- **The address of a core-rule leaf of a block**, in the order the finite cut
(`inlineOntoDerivationEquiv`) gives the leaves: the `k`-th leaf at `S`, read through
`leafSplitEquiv`, is a reference of the root's production or a leaf of a killed child. -/
def leafAddress (V₀ : Set V) : ∀ {R : V} (b : G.Block V₀ R) (S : V),
    Fin (G.blockMult V₀ b S) → Address V
  | _, .node p ch, S, k =>
    match (G.leafSplitEquiv V₀ p ch S).symm k with
    | .inl i => [(S, i.1)]
    | .inr y => (y.1.1.1, y.1.2.1) :: leafAddress V₀ (ch y.1.1.1 y.1.2) S y.2

theorem leafAddress_inl (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T) (S : V) (i) :
    leafAddress V₀ (.node p ch) S (G.leafSplitEquiv V₀ p ch S (.inl i)) = [(S, i.1)] := by
  simp only [leafAddress, Equiv.symm_apply_apply]

theorem leafAddress_inr (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T) (S : V)
    (y : Σ x : G.KilledRef V₀ p, Fin (G.blockMult V₀ (ch x.1 x.2) S)) :
    leafAddress V₀ (.node p ch) S (G.leafSplitEquiv V₀ p ch S (.inr y)) =
      (y.1.1.1, y.1.2.1) :: leafAddress V₀ (ch y.1.1.1 y.1.2) S y.2 := by
  simp only [leafAddress, Equiv.symm_apply_apply]

/-- **The subtree at the `k`-th leaf of a block is the `k`-th plugged derivation**: where the tree
from `R` is the block `b` with the derivations `fl` plugged into its core-rule leaves, the tree at
`leafAddress b S k` is `fl S k`. -/
theorem tree_shift_leafAddress (V₀ : Set V) {R : V} (b : G.Block V₀ R) (fl : G.BlockFill V₀ b)
    {ω : Sample G.Production} (h : tree G.mult R ω = (G.plugAtCore V₀ b fl).toTree) (S : V)
    (k : Fin (G.blockMult V₀ b S)) :
    tree G.mult S (shift (leafAddress V₀ b S k) ω) = (fl S k).toTree := by
  classical
  induction b generalizing ω with
  | @node R p ch ih =>
    obtain ⟨-, hch⟩ := (tree_eq_toTree_node_iff _ _).1 h
    have hk' := (Equiv.symm_apply_eq _).1 (rfl : (G.leafSplitEquiv V₀ p ch S).symm k = _)
    rcases hk : (G.leafSplitEquiv V₀ p ch S).symm k with i | y
    · have hkey : leafAddress V₀ (.node p ch) S k = [(S, i.1)] := by simp only [leafAddress, hk]
      rw [hkey]
      have hS : S ∈ V₀ := G.mem_of_coreRef V₀ i
      rw [hch S ⟨i.1, lt_of_lt_of_le i.2 (G.coreRef_le V₀ p S)⟩, dif_pos hS]
      rw [hk] at hk'
      rw [hk']
    · have hkey : leafAddress V₀ (.node p ch) S k =
          (y.1.1.1, y.1.2.1) :: leafAddress V₀ (ch y.1.1.1 y.1.2) S y.2 := by
        simp only [leafAddress, hk]
      rw [hkey, show (y.1.1.1, y.1.2.1) :: leafAddress V₀ (ch y.1.1.1 y.1.2) S y.2 =
        [(y.1.1.1, y.1.2.1)] ++ leafAddress V₀ (ch y.1.1.1 y.1.2) S y.2 from rfl, ← shift_shift]
      have hT : y.1.1.1 ∉ V₀ := G.notMem_of_killedRef V₀ y.1.2
      have h1 := hch y.1.1.1 ⟨y.1.2.1, lt_of_lt_of_le y.1.2.2 (G.killedRegion_mult_le V₀ p _)⟩
      rw [dif_neg hT] at h1
      rw [ih y.1.1.1 y.1.2 _ h1 y.2]
      rw [hk] at hk'
      rw [hk']

/-- **The piece of a plugged block is the block**: where the tree from `R` is the block `b` with
derivations plugged into its core-rule leaves, the tree killed at `V₀` from `R` is `b`. -/
theorem tree_killedChildren_eq_toTree (V₀ : Set V) {R : V} (b : G.Block V₀ R)
    (fl : G.BlockFill V₀ b) {ω : Sample G.Production}
    (h : tree G.mult R ω = (G.plugAtCore V₀ b fl).toTree) :
    tree (killedChildren V₀ G.mult) R ω = Derivation.toTree (G := G.killedRegion V₀) b := by
  classical
  induction b generalizing ω with
  | @node R p ch ih =>
    obtain ⟨hp, hch⟩ := (tree_eq_toTree_node_iff _ _).1 h
    funext u
    rcases u with _ | ⟨⟨T, i⟩, u⟩
    · rw [tree_nil, Derivation.toTree_nil, hp]
    · rw [tree_cons, Derivation.toTree_cons, hp]
      by_cases hi : i < (G.killedRegion V₀).mult R p T
      · rw [if_pos (show i < killedChildren V₀ G.mult R p T from hi), dif_pos hi]
        have hT : T ∉ V₀ := G.notMem_of_killedRef V₀ ⟨i, hi⟩
        have h1 := hch T ⟨i, lt_of_lt_of_le hi (G.killedRegion_mult_le V₀ p T)⟩
        rw [dif_neg hT] at h1
        exact congrFun (ih T ⟨i, hi⟩ _ h1) u
      · rw [if_neg (show ¬ i < killedChildren V₀ G.mult R p T from hi), dif_neg hi]

/-- **Every core-rule leaf of a block has an index in the order of the finite cut.** -/
theorem exists_leafAddress_eq (V₀ : Set V) {R : V} (b : G.Block V₀ R) {u : Address V}
    (hu : u ∈ blockHoles V₀ b) (S : V) (hS : typeAt R u = S) :
    ∃ k : Fin (G.blockMult V₀ b S), leafAddress V₀ b S k = u := by
  classical
  subst hS
  induction b generalizing u with
  | @node R p ch ih =>
    rw [mem_blockHoles_node] at hu
    rcases hu with ⟨S, hS, i, hi, rfl⟩ | ⟨T, i, u', hu', rfl⟩
    · exact ⟨G.leafSplitEquiv V₀ p ch S (.inl ⟨i, by rw [if_pos hS]; exact hi⟩),
        leafAddress_inl (G := G) V₀ p ch S _⟩
    · obtain ⟨q, hq⟩ := ih T i hu'
      refine ⟨G.leafSplitEquiv V₀ p ch (typeAt T u')
        (.inr ⟨⟨⟨T, Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt i.2))⟩,
          i⟩, q⟩), ?_⟩
      exact (leafAddress_inr (G := G) V₀ p ch (typeAt T u') _).trans (congrArg _ hq)

/-- **Distinct leaves of a block have distinct addresses.** -/
theorem leafAddress_injective (V₀ : Set V) {R : V} (b : G.Block V₀ R) (S : V) :
    Function.Injective (leafAddress V₀ b S) := by
  classical
  induction b with
  | @node R p ch ih =>
    intro k k' h
    apply (G.leafSplitEquiv V₀ p ch S).symm.injective
    rcases hk : (G.leafSplitEquiv V₀ p ch S).symm k with i | y <;>
      rcases hk' : (G.leafSplitEquiv V₀ p ch S).symm k' with i' | y' <;>
      simp only [leafAddress, hk, hk'] at h
    · simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
      rw [Fin.ext h]
    · simp only [List.cons.injEq, Prod.mk.injEq] at h
      exact absurd (h.1.1 ▸ G.mem_of_coreRef V₀ i) (G.notMem_of_killedRef V₀ y'.1.2)
    · simp only [List.cons.injEq, Prod.mk.injEq] at h
      have hm := G.mem_of_coreRef V₀ i'
      rw [← h.1.1] at hm
      exact absurd hm (G.notMem_of_killedRef V₀ y.1.2)
    · simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hy : y = y' := by
        obtain ⟨⟨⟨T, hT⟩, j⟩, q⟩ := y
        obtain ⟨⟨⟨T', hT'⟩, j'⟩, q'⟩ := y'
        simp only at h1 h2 h3
        subst h1
        obtain rfl : j = j' := Fin.ext h2
        rw [ih T j h3]
      rw [hy]

/-- The core rule of a hole is the rule of the hole. -/
theorem coe_coreLabel_of_mem_holes {V₀ : Set V} (s : V₀) {c : ∀ R, G.Production R → V →₀ ℕ}
    {t : LabeledTree V G.Production} {u : Address V} (hu : u ∈ holes V₀ c t) (R : V) :
    (coreLabel s u).1 = typeAt R u := by
  obtain ⟨v, S, i, rfl, hS, -⟩ := hu
  rw [coreLabel_append_singleton s v hS i, typeAt_append]
  rfl

/-! ### On a finished derivation the image is the finite cut, up to the order of siblings -/

/-- **On a finished derivation the image is the finite cut up to the order of siblings**: where the
tree from a core rule `w` is the expansion of a derivation `σ` of the inlined grammar, the image
from `w` (the piece tree read through `pieceBlock`, its block part) is the tree of a derivation of
the inlined grammar equal to `σ` up to the order of siblings. Here every rule of `V₀` has a block.
-/
theorem exists_siblingEquiv_of_tree_eq_inlineOntoExpand [Countable V] (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (s : V₀) {w : V₀}
    (σ : (G.inlineOnto V₀ hne).Derivation w) {ω : Sample G.Production}
    (h : tree G.mult w.1 ω = (G.inlineOntoExpand V₀ hne σ).toTree) :
    ∃ σ' : (G.inlineOnto V₀ hne).Derivation w,
      G.blockPart V₀ (tree (fun R : V₀ => G.pieceBlockMult V₀ R.1) w
        (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
          (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω))) = Derivation.toTree σ' ∧
      Derivation.SiblingEquiv σ' σ := by
  classical
  induction σ generalizing ω with
  | @node w b ch ih =>
    set fl : G.BlockFill V₀ b := fun S k => if hS : S ∈ V₀ then
      G.inlineOntoExpand V₀ hne (ch ⟨S, hS⟩ k)
      else Fin.elim0 (Fin.cast (G.blockMult_apply_of_notMem V₀ hS b) k) with hfl
    have h' : tree G.mult w.1 ω = (G.plugAtCore V₀ b fl).toTree := h
    have hK := tree_killedChildren_eq_toTree V₀ b fl h'
    have href : ∀ (S' : V₀) (j : Fin ((G.inlineOnto V₀ hne).mult w b S')),
        ∃ u ∈ holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω),
          holeSlot (coreLabel s) (holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω))
            u = (S', j.1) := by
      intro S' j
      have hmem : (S', j.1) ∈ slots (pieceChildren V₀ G.mult (coreLabel s) w
          (tree (killedChildren V₀ G.mult) w.1 ω)) := by
        rw [mem_slots, hK, pieceChildren_toTree s w b]
        exact j.2
      rw [slots_pieceChildren, Finset.mem_image] at hmem
      exact hmem
    choose u hu hus using href
    have hk : ∀ S' j, ∃ k : Fin ((G.inlineOnto V₀ hne).mult w b S'),
        leafAddress V₀ b S'.1 k = u S' j := by
      intro S' j
      have hb : u S' j ∈ blockHoles V₀ b := by
        rw [← holeFinset_toTree, ← hK]
        exact hu S' j
      have hl : coreLabel s (u S' j) = S' := congrArg Prod.fst (hus S' j)
      have ht : typeAt w.1 (u S' j) = S'.1 := by
        rw [← coe_coreLabel_of_mem_holes s (mem_holeFinset.1 (hu S' j)).2 w.1, hl]
      exact exists_leafAddress_eq V₀ b hb S'.1 ht
    choose k hkk using hk
    have hrec : ∀ S' j, ∃ σ'' : (G.inlineOnto V₀ hne).Derivation S',
        G.blockPart V₀ (tree (fun R : V₀ => G.pieceBlockMult V₀ R.1) S'
          (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
            (pieceSample V₀ G.mult Subtype.val (coreLabel s) S' (shift (u S' j) ω)))) =
          Derivation.toTree σ'' ∧ Derivation.SiblingEquiv σ'' (ch S' (k S' j)) := by
      intro S' j
      refine ih S' (k S' j) ?_
      rw [← hkk, tree_shift_leafAddress V₀ b fl h' S'.1 (k S' j), hfl]
      simp only [dif_pos S'.2]
    choose σ'' hσ1 hσ2 using hrec
    have hc : G.pieceBlockMult V₀ w.1 (G.pieceBlock V₀ w.1
        (tree (killedChildren V₀ G.mult) w.1 ω)) = (G.inlineOnto V₀ hne).mult w b := by
      rw [hK, pieceBlock_eq_some_iff.2 rfl]
      rfl
    have hinj : ∀ S', Function.Injective (k S') := by
      intro S' j j' hjj
      have h1 := congrArg (leafAddress V₀ b S'.1) hjj
      rw [hkk, hkk] at h1
      have h2 := (hus S' j).symm.trans ((congrArg _ h1).trans (hus S' j'))
      exact Fin.ext (Prod.mk.inj h2).2
    refine ⟨.node b σ'', ?_, ?_⟩
    · funext a
      rcases a with _ | ⟨⟨S', j⟩, a⟩
      · unfold blockPart
        rw [tree_nil]
        change ((G.pieceBlock V₀ w.1 (tree (killedChildren V₀ G.mult) w.1 ω)).map
          fun blk => (⟨w, blk⟩ : Σ R : V₀, G.Block V₀ R)) = _
        rw [hK, pieceBlock_eq_some_iff.2 rfl]
        rfl
      · rw [Derivation.toTree_cons]
        change (tree (fun R : V₀ => G.pieceBlockMult V₀ R.1) w
          (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
            (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) ((S', j) :: a)).bind
          (fun y => y.2.map fun blk => (⟨y.1, blk⟩ : Σ R : V₀, G.Block V₀ R)) = _
        rw [tree_cons]
        change (if j < G.pieceBlockMult V₀ w.1 (G.pieceBlock V₀ w.1
          (tree (killedChildren V₀ G.mult) w.1 ω)) S' then _ else none).bind _ = _
        rw [hc]
        by_cases hj : j < (G.inlineOnto V₀ hne).mult w b S'
        · rw [if_pos hj, dif_pos hj, shift_mapSample]
          have hsh := shift_pieceSample (κ := Subtype.val)
            (holeAt_holeSlot (ℓ := coreLabel s) (hu S' ⟨j, hj⟩))
          rw [hus S' ⟨j, hj⟩] at hsh
          rw [hsh]
          exact congrFun (hσ1 S' ⟨j, hj⟩) a
        · rw [if_neg hj, dif_neg hj]
          rfl
    · refine .node b σ'' ch (fun S' => (Equiv.ofBijective (k S')
        ((Finite.injective_iff_bijective).1 (hinj S'))).symm) fun S' k₀ => ?_
      have := hσ2 S' ((Equiv.ofBijective (k S')
        ((Finite.injective_iff_bijective).1 (hinj S'))).symm k₀)
      rwa [Equiv.ofBijective_apply_symm_apply (k S')
        ((Finite.injective_iff_bijective).1 (hinj S')) k₀] at this

/-- **On a finished derivation the image is the finite cut, up to the order of siblings**: where the
tree from `s ∈ V₀` is the finished derivation `τ`, the image `inlineOntoTree V₀ s` is the tree of a
derivation of the inlined grammar equal to `inlineOntoDerivationEquiv τ` up to the order of
siblings; so its mass under the block rows of any rows `Q` is the mass of `τ`. Here every rule of
`V₀` has a block. -/
theorem exists_inlineOntoTree_eq_toTree [Countable V] (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (s : V₀) (τ : G.Derivation s)
    {ω : Sample G.Production} (h : tree G.mult s.1 ω = τ.toTree) :
    ∃ σ' : (G.inlineOnto V₀ hne).Derivation s,
      G.inlineOntoTree V₀ s ω = Derivation.toTree σ' ∧
      Derivation.SiblingEquiv σ' (G.inlineOntoDerivationEquiv V₀ hne s τ) ∧
      ∀ Q : ∀ R, G.Production R → ℝ≥0∞,
        (G.inlineOnto V₀ hne).derivMass (fun R blk => G.blockLaw Q V₀ R blk) σ' =
          G.derivMass Q τ := by
  obtain ⟨σ', h1, h2⟩ := exists_siblingEquiv_of_tree_eq_inlineOntoExpand V₀ hne s
    (G.inlineOntoDerivationEquiv V₀ hne s τ)
    (h.trans (by rw [inlineOntoExpand_inlineOntoDerivationEquiv]))
  exact ⟨σ', h1, h2, fun Q => (Derivation.derivMass_eq_of_siblingEquiv _ h2).trans
    (derivMass_inlineOntoDerivationEquiv V₀ hne Q τ)⟩

/-! ### The image is finite exactly when the derivation is -/

/-- Every node of the image tree from `s` lies at most as deep as a node of the derivation. -/
theorem exists_isNode_le_length_of_isNode_pieceImage [Countable V] {V₀ : Set V} (s : V₀)
    {ω : Sample G.Production} {a : Address V₀}
    (h : IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) s
      (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
        (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω)) a) :
    ∃ u, IsNode G.mult s.1 ω u ∧ a.length ≤ u.length := by
  obtain ⟨u, hu, -, -, hl⟩ := exists_piece_of_isNode_pieceSample s a s ω
    (isNode_of_isNode_mapSample (fun R t => pieceBlockMult_pieceBlock_le s R t) h)
  exact ⟨u, hu, hl⟩

/-- **The image of a finite derivation is finite.** -/
theorem finite_inlineOntoTree_of_mem_extinct [Countable V] {V₀ : Set V} (s : V₀)
    {ω : Sample G.Production} (hω : ω ∈ Extinct G.mult s.1) :
    {a | (G.inlineOntoTree V₀ s ω a).isSome}.Finite := by
  obtain ⟨N, hN⟩ := hω
  have hext : mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
      (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω) ∈
        Extinct (fun R : V₀ => G.pieceBlockMult V₀ R.1) s := by
    refine ⟨N, Finset.eq_empty_of_forall_notMem fun a ha => ?_⟩
    obtain ⟨hl, hn⟩ := mem_generation.1 ha
    obtain ⟨u, hu, hle⟩ := exists_isNode_le_length_of_isNode_pieceImage s hn
    have := take_mem_generation hu (hl ▸ hle)
    rw [hN] at this
    simp at this
  refine (mem_extinct_iff_finite_tree.1 hext).subset fun a ha => ?_
  simp only [Set.mem_ofPred_eq, inlineOntoTree, blockPart] at ha ⊢
  change (G.pieceImage V₀ s ω a).isSome
  cases h : G.pieceImage V₀ s ω a with
  | none => rw [h] at ha; simp at ha
  | some y => rfl

/-- Below a derivation all of whose pieces are finite but which is itself infinite, the image
tree has a node at every depth. -/
theorem exists_isNode_pieceImage_length [Countable V] {V₀ : Set V} (s : V₀) (n : ℕ) :
    ∀ (w : V₀) (ω : Sample G.Production), ω ∈ G.AllPiecesFinite V₀ w.1 →
      ω ∉ Extinct G.mult w.1 →
      ∃ a : Address V₀, a.length = n ∧ IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) w
        (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
          (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) a := by
  classical
  induction n with
  | zero => exact fun _ _ _ _ => ⟨[], rfl, trivial⟩
  | succ n ih =>
    intro w ω hE hinf
    have hr : ω ∈ Extinct (G.killedRegion V₀).mult w.1 := by
      simpa using hE [] trivial w.2
    have hex : ∃ u, EntersAt V₀ u ∧ IsNode G.mult w.1 ω u ∧
        shift u ω ∉ Extinct G.mult (typeAt w.1 u) := by
      by_contra hall
      push Not at hall
      exact hinf (mem_extinct_iff_killedChildren.2 ⟨hr, fun u he hn => hall u he hn⟩)
    obtain ⟨u, he, hn, hu⟩ := hex
    have hfin : (holes V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω)).Finite := by
      rw [holes_tree_killedChildren]
      exact finite_entersAt_of_finite_coreLeaves
        ((mem_extinct_iff_finite.1 hr).subset fun v hv => hv.1)
    have hu₁ : u ∈ holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω) := by
      rw [mem_holeFinset, holes_tree_killedChildren]
      exact ⟨by rwa [← holes_tree_killedChildren], he, hn⟩
    have htype : (coreLabel s u).1 = typeAt w.1 u :=
      coe_coreLabel_of_mem_holes s (mem_holeFinset.1 hu₁).2 w.1
    have hE' : shift u ω ∈ G.AllPiecesFinite V₀ (coreLabel s u).1 := by
      intro v hv hT
      rw [htype] at hv hT ⊢
      rw [shift_shift, ← typeAt_append]
      exact hE (u ++ v) ((isNode_append _ _ _ _).2 ⟨hn, hv⟩) (by rwa [typeAt_append])
    obtain ⟨a', hl', ha'⟩ := ih (coreLabel s u) (shift u ω) hE' (by rw [htype]; exact hu)
    have hsh := shift_pieceSample (κ := Subtype.val) (holeAt_holeSlot (ℓ := coreLabel s) hu₁)
    simp only [holeSlot] at hsh
    obtain ⟨blk, hblk⟩ := Option.ne_none_iff_exists'.1 (mem_extinct_iff_pieceBlock_ne_none.1 hr)
    have hxs := mem_slots.1 (holeSlot_mem_slots (ℓ := coreLabel s) hu₁)
    refine ⟨holeSlot (coreLabel s) (holeFinset V₀ G.mult
      (tree (killedChildren V₀ G.mult) w.1 ω)) u :: a', by simp [hl'], ⟨?_, ?_⟩⟩
    · have ht : tree (killedChildren V₀ G.mult) w.1 ω =
          Derivation.toTree (G := G.killedRegion V₀) blk := (pieceBlock_eq_some_iff.1 hblk).symm
      change _ < G.pieceBlockMult V₀ w.1 (G.pieceBlock V₀ w.1
        (tree (killedChildren V₀ G.mult) w.1 ω)) _
      rw [ht, pieceBlock_eq_some_iff.2 rfl]
      change _ < ((G.blockMult V₀ blk).subtypeDomain (· ∈ V₀)) _
      rw [← pieceChildren_toTree s w blk, ← ht]
      exact hxs
    · rw [shift_mapSample, hsh]
      exact ha'

/-- **The image is finite exactly when the derivation is**: where every piece is finite, the
image `inlineOntoTree V₀ s` of the derivation from `s ∈ V₀` has finitely many nodes iff the
derivation is finite (an infinite derivation of finite pieces has core-rule nodes at every depth
of its image). -/
theorem finite_inlineOntoTree_iff [Countable V] {V₀ : Set V} (s : V₀) {ω : Sample G.Production}
    (hω : ω ∈ G.AllPiecesFinite V₀ s.1) :
    {a | (G.inlineOntoTree V₀ s ω a).isSome}.Finite ↔ ω ∈ Extinct G.mult s.1 := by
  refine ⟨fun hfin => ?_, finite_inlineOntoTree_of_mem_extinct s⟩
  by_contra hinf
  obtain ⟨a, hl, ha⟩ := exists_isNode_pieceImage_length s (hfin.toFinset.sup List.length + 1)
    s ω hω hinf
  have hy := pieceImage_snd_ne_none hω (tree_of_isNode ha)
  have hmem : a ∈ {a | (G.inlineOntoTree V₀ s ω a).isSome} := by
    simp only [Set.mem_ofPred_eq, inlineOntoTree, blockPart]
    change ((tree (fun R : V₀ => G.pieceBlockMult V₀ R.1) s
      (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
        (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω)) a).bind _).isSome
    rw [tree_of_isNode ha]
    exact Option.isSome_map.trans (Option.isSome_iff_ne_none.2 hy)
  have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 hmem)
  omega

/-! ### The statement whole -/

/-- **The infinite-piece mark sits exactly at the infinite pieces**: every node of the tree of
pieces `pieceImage` from `s` reads the piece below a node `u` of the derivation of the node's
rule, and it carries `none` iff that piece is infinite. -/
theorem pieceImage_snd_eq_none_iff [Countable V] {V₀ : Set V} {s : V₀} {ω : Sample G.Production}
    {a : Address V₀} {y : Σ R : V₀, Option (G.Block V₀ R)}
    (h : G.pieceImage V₀ s ω a = some y) :
    ∃ u, IsNode G.mult s.1 ω u ∧ typeAt s.1 u = y.1.1 ∧
      (y.2 = none ↔ shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt s.1 u)) := by
  have hn : IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) s
      (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
        (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω)) a := by
    rw [← isSome_tree]
    unfold pieceImage at h
    rw [h]
    rfl
  rw [pieceImage, tree_of_isNode hn, Option.some.injEq] at h
  subst h
  obtain ⟨u, hu, ht, hp, -⟩ := exists_piece_of_isNode_pieceSample s a s ω
    (isNode_of_isNode_mapSample (fun R t => pieceBlockMult_pieceBlock_le s R t) hn)
  refine ⟨u, hu, ht, ?_⟩
  change G.pieceBlock V₀ (typeAt s a).1
    (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω a (typeAt s a)) = none ↔ _
  rw [hp, ← ht, mem_extinct_iff_pieceBlock_ne_none, not_not]
  exact Iff.rfl

/-- **The image of a derivation on the grammar inlined onto `V₀`**, from `s ∈ V₀`, under the tree
law of a proper law `Q`, for every set `V₀`: (1) the tree of pieces `pieceImage` carries the
infinite-piece mark `none` at a node exactly when the piece there is infinite, and (2) it carries
none at all exactly on the event that every piece is finite — there `inlineOntoTree` is the image as
a tree of the inlined grammar (off that event it is a truncation, and nothing below is stated off
it); (3) on that event the image is finite iff the derivation is; (4) on a finished derivation,
where every rule of `V₀` has a block, the image is the finite cut `inlineOntoDerivationEquiv` up to
the order of siblings, with the same mass under the block rows; (5) the piece at the root is
infinite with probability the unfinished mass `em_{V₀}(s)`; (6) where the row mass is one at every
rule of `V₀`, the image has the tree law of the inlined law and almost surely every piece is finite.
-/
theorem inlineOntoTree_image [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (s : V₀) :
    (∀ ω a y, G.pieceImage V₀ s ω a = some y → ∃ u, IsNode G.mult s.1 ω u ∧
      typeAt s.1 u = y.1.1 ∧
      (y.2 = none ↔ shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt s.1 u))) ∧
    (∀ ω, ω ∈ G.AllPiecesFinite V₀ s.1 ↔
      ∀ a y, G.pieceImage V₀ s ω a = some y → y.2 ≠ none) ∧
    (∀ ω ∈ G.AllPiecesFinite V₀ s.1,
      {a | (G.inlineOntoTree V₀ s ω a).isSome}.Finite ↔ ω ∈ Extinct G.mult s.1) ∧
    (∀ (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (τ : G.Derivation s) ω,
      tree G.mult s.1 ω = τ.toTree → ∃ σ' : (G.inlineOnto V₀ hne).Derivation s,
        G.inlineOntoTree V₀ s ω = Derivation.toTree σ' ∧
        Derivation.SiblingEquiv σ' (G.inlineOntoDerivationEquiv V₀ hne s τ) ∧
        (G.inlineOnto V₀ hne).derivMass (fun R blk => G.blockLaw Q.rows V₀ R blk) σ' =
          G.derivMass Q.rows τ) ∧
    Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult s.1)ᶜ =
      G.unfinishedMass Q.rows V₀ s.1 ∧
    ∀ (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1),
      Q.productionArrayLaw.map (G.inlineOntoTree V₀ s) = (G.inlinedLaw Q V₀ hne hrm).treeLaw s ∧
        ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ G.AllPiecesFinite V₀ s.1 :=
  ⟨fun _ _ _ h => pieceImage_snd_eq_none_iff h, fun _ => mem_allPiecesFinite_iff,
    fun _ hω => finite_inlineOntoTree_iff s hω,
    fun hne τ _ h => (exists_inlineOntoTree_eq_toTree V₀ hne s τ h).imp
      fun _ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2 Q.rows⟩,
    productionArrayLaw_compl_extinct_killedRegion Q V₀ s.1,
    fun hne hrm => ⟨map_inlineOntoTree Q V₀ hne hrm s,
      ae_mem_allPiecesFinite Q V₀ (fun R hR => hrm ⟨R, hR⟩) s.1⟩⟩

end CountableSkeleton

end PricedGrammars
