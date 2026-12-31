/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.MarkMap
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.PieceTree
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable
import PricedGrammars.Countable.CoreRuleSetEvents

/-!
# The image of an infinite derivation on the grammar inlined onto a rule set

Let `G` be a countable skeleton with countably many rules, `V₀` any set of rules, `s ∈ V₀` a
start and `Q` a proper law, read through its tree law (`ProperLaw.productionArrayLaw`), under
which the derivation from `s` is a tree, finite or not. Cutting the derivation at its nodes of
rules of `V₀` gives pieces: the piece below a node is the tree of the killed region from it. A
finite piece is a block; its holes are the block's core-rule leaves. This module builds the image
of every derivation, finite or not, on the grammar inlined onto `V₀` (`inlineOnto V₀`, whose
productions at `R` are the blocks at `R`): the tree of the root and of the core-rule nodes below
finite pieces, each carrying its block, and a node marked `none` where a piece is infinite. It
proves that the image is a tree of the inlined grammar exactly when every piece is finite (there
its block part is that tree; elsewhere the block part drops the subtrees below the infinite
pieces and is no image), and identifies its law: a marked branching process on `V₀`
whose mark at `R` is a block drawn with its block row `Q^{V₀}(blk|R)`, or the mark `none` of an
infinite piece with the unfinished mass `em_{V₀}(R)`, with no children; where the row mass is one
at every rule of `V₀`, it is the tree law of the inlined law `inlinedLaw Q V₀`.

## Main definitions

* `PricedGrammars.CountableSkeleton.coreLabel` — the rule of `V₀` a hole enters.
* `PricedGrammars.CountableSkeleton.blockHoles` — the core-rule leaves of a block, as addresses.
* `PricedGrammars.CountableSkeleton.pieceBlock` — the block a finite piece is (`none` for an
  infinite piece); `PricedGrammars.CountableSkeleton.pieceBlockMult` — its reference multiset on
  `V₀`.
* `PricedGrammars.CountableSkeleton.pieceBlockLaw` — the law of the block of the piece below an
  `R`-node: the law of the piece read through `pieceBlock`.
* `PricedGrammars.CountableSkeleton.pieceImage` — the image of a derivation, a node carrying the
  block of its piece or `none`.
* `PricedGrammars.CountableSkeleton.blockPart`, `PricedGrammars.CountableSkeleton.inlineOntoTree`
  — the block part of the image (a `none` node read as no node): the image as a tree of the
  inlined grammar on `AllPiecesFinite`, a truncated tree and no image elsewhere.
* `PricedGrammars.CountableSkeleton.AllPiecesFinite` — the event that every piece below the root
  and below every node of a rule of `V₀` is finite.
* `PricedGrammars.CountableSkeleton.BlockSpace` — the discrete σ-algebra on the blocks (scoped).

## Main results

Throughout: countably many rules, any set `V₀`, any start `s ∈ V₀`, any proper law `Q`.

* `PricedGrammars.CountableSkeleton.mem_allPiecesFinite_iff` — **an infinite derivation has an
  image iff every piece is finite**: no node of `pieceImage` carries `none` exactly on
  `AllPiecesFinite V₀ s`.
* `PricedGrammars.CountableSkeleton.map_pieceImage` — **the law of the image**: the image of the
  tree law under `pieceImage` is the tree law of the marked branching process on `V₀` with mark
  laws `pieceBlockLaw Q V₀ R` and children the blocks' reference multisets.
* `PricedGrammars.CountableSkeleton.pieceBlockLaw_some`,
  `PricedGrammars.CountableSkeleton.pieceBlockLaw_none` — the mark law gives a block its block row
  `Q^{V₀}(blk|R)` and `none` the unfinished mass `em_{V₀}(R)`.
* `PricedGrammars.CountableSkeleton.productionArrayLaw_allPiecesFinite_inter` — on the event that
  every piece is finite, the image lies in an event `B` of trees of the inlined grammar with the
  mass the image process gives to its trees with no `none` mark whose block part lies in `B`.
* `PricedGrammars.CountableSkeleton.map_inlineOntoTree` — **where the row mass is one at every
  rule of `V₀`** (and a block exists at every rule of `V₀`), the image has the tree law of the
  inlined law `inlinedLaw Q V₀`;
  `PricedGrammars.CountableSkeleton.ae_mem_allPiecesFinite` — then almost surely every piece is
  finite, from every start.
* `PricedGrammars.CountableSkeleton.inlineOntoTree_readings` — the six statements together.
* `PricedGrammars.CountableSkeleton.holes_toTree`,
  `PricedGrammars.CountableSkeleton.sum_blockHoles`,
  `PricedGrammars.CountableSkeleton.pieceChildren_toTree` — the holes of a block's tree are its
  core-rule leaves, and counted by rule they are its reference multiset on `V₀`.
* `PricedGrammars.CountableSkeleton.exists_piece_of_isNode_pieceSample` — every node of the piece
  tree carries the piece of the derivation below a node of a rule of `V₀`.

## Modeling decisions

* The image is built from the piece tree of the classical layer
  (`MarkedGaltonWatson.pieceTree`, cut at `V₀`, labels in `V₀`, the label of a hole its rule) read
  through the mark map `pieceBlock` (`MarkedGaltonWatson.mapTree`); its law is
  `MarkedGaltonWatson.treeLaw_pieceChildren` pushed through `MarkedGaltonWatson.treeLaw_map`.
* An infinite piece is kept as a node with the mark `none` and no children, so that the image is
  defined on every derivation and its law is a law of a marked branching process; the tree of the
  inlined grammar is the block part. The mark law `pieceBlockLaw` is the image of the given law of
  the piece: on blocks it is the block rows, of total mass `rm_{V₀}(R) ≤ 1`, and the rest of the
  mass sits on `none`. No law is formed from the block rows where their mass is below one; the
  inlined law is read only where the row mass is one, where it is given (`inlinedLaw`).
* The children of a node of the image are ordered by the piece tree's fixed enumeration of the
  addresses of the holes, not by the order of the leaves in a block; the law of a marked branching
  process does not depend on that order.
* The blocks carry the discrete σ-algebra (`BlockSpace`), as the productions do
  (`ProductionSpace`).

## Scope

* The cut is at a set of rules; general fragment systems (cuts that are not first entrances into
  a rule set) are not treated.
* That on a finished derivation the image is the finite cut `inlineOntoDerivationEquiv` up to the
  order of siblings, and that where every piece is finite the image is finite exactly when the
  derivation is, are proved in `PricedGrammars/Countable/InfiniteDerivationImageCut.lean`, not here.
* Where the row mass is below one at some rule of `V₀`, only the law of the image process and its
  restriction to the event that every piece is finite are identified; no law of the inlined
  grammar is stated there.

## Tags

inlining, core rule set, block, piece, derivation tree, marked branching process
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

namespace BlockSpace

/-- The **discrete σ-algebra on the blocks** at a rule: every set of blocks is an event. -/
scoped instance instMeasurableSpaceBlock {V : Type*} (G : CountableSkeleton V) (V₀ : Set V)
    (R : V) : MeasurableSpace (G.Block V₀ R) := ⊤

/-- The blocks at a rule carry the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceBlock {V : Type*} (G : CountableSkeleton V)
    (V₀ : Set V) (R : V) : DiscreteMeasurableSpace (G.Block V₀ R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end BlockSpace

open scoped BlockSpace

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The holes of a block -/

open Classical in
/-- The **core rule of a hole**: the rule of the last slot of an address when it lies in `V₀`, and
the rule `s` otherwise; at the root it is `s`. -/
def coreLabel {V₀ : Set V} (s : V₀) (u : Address V) : V₀ :=
  if h : typeAt s.1 u ∈ V₀ then ⟨_, h⟩ else s

theorem coreLabel_append_singleton {V₀ : Set V} (s : V₀) (v : Address V) {S : V} (hS : S ∈ V₀)
    (i : ℕ) : coreLabel s (v ++ [(S, i)]) = ⟨S, hS⟩ := by
  have h : typeAt s.1 (v ++ [(S, i)]) = S := by rw [typeAt_append]; rfl
  unfold coreLabel
  rw [dif_pos (by rw [h]; exact hS)]
  exact Subtype.ext h

open Classical in
/-- **The core-rule leaves of a block, as addresses**: the addresses `[(S, i)]` of the references
`(S, i)`, `S ∈ V₀`, of the root's production, and, below the root, at each reference to a rule
outside `V₀`, the core-rule leaves of the child block. -/
def blockHoles (V₀ : Set V) : ∀ {R : V}, G.Block V₀ R → Finset (Address V)
  | R, .node p ch =>
    (((G.mult R p).filter (· ∈ V₀)).support.biUnion fun S =>
        (Finset.range (G.mult R p S)).image fun i => [(S, i)]) ∪
      ((G.killedRegion V₀).mult R p).support.biUnion fun T =>
        Finset.univ.biUnion fun i => (blockHoles V₀ (ch T i)).image ((T, i.1) :: ·)

theorem mem_blockHoles_node (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) {u : Address V} :
    u ∈ blockHoles V₀ (.node p ch) ↔ (∃ S ∈ V₀, ∃ i < G.mult R p S, u = [(S, i)]) ∨
      ∃ T, ∃ i : Fin ((G.killedRegion V₀).mult R p T), ∃ u' ∈ blockHoles V₀ (ch T i),
        u = (T, i.1) :: u' := by
  classical
  simp only [blockHoles, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range, Finsupp.mem_support_iff, Finset.mem_univ, true_and]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨S, hS, i, hi, rfl⟩
    rw [Finsupp.filter_apply] at hS
    by_cases h : S ∈ V₀
    · exact ⟨S, h, i, hi, rfl⟩
    · simp [h] at hS
  · rintro ⟨S, hS, i, hi, rfl⟩
    refine ⟨S, ?_, i, hi, rfl⟩
    rw [Finsupp.filter_apply, if_pos hS]
    omega
  · rintro ⟨T, -, i, u', hu', rfl⟩
    exact ⟨T, i, u', hu', rfl⟩
  · rintro ⟨T, i, u', hu', rfl⟩
    exact ⟨T, by have := i.2; omega, i, u', hu', rfl⟩

open Classical in
/-- A sum over the core-rule leaves of a block, split at the root. -/
theorem sum_blockHoles_node {M : Type*} [AddCommMonoid M] (V₀ : Set V) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S)
    (g : Address V → M) :
    ∑ u ∈ blockHoles V₀ (.node p ch), g u =
      ∑ S ∈ ((G.mult R p).filter (· ∈ V₀)).support, ∑ i ∈ Finset.range (G.mult R p S),
          g [(S, i)] +
        ∑ T ∈ ((G.killedRegion V₀).mult R p).support, ∑ i,
          ∑ u ∈ blockHoles V₀ (ch T i), g ((T, i.1) :: u) := by
  classical
  rw [blockHoles, Finset.sum_union, Finset.sum_biUnion, Finset.sum_biUnion]
  · congr 1
    · refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.sum_image fun i _ j _ h => by simpa using h
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_image fun u _ w _ h => List.cons_injective h
      · intro i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu hu'
        simp only [Finset.mem_image] at hu hu'
        obtain ⟨a, -, rfl⟩ := hu
        obtain ⟨b, -, h⟩ := hu'
        simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
        exact hij (Fin.ext h.1.symm)
  · intro T _ T' _ hT
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨i, a, -, rfl⟩ := hu
    obtain ⟨j, b, -, h⟩ := hu'
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    exact hT h.1.1.symm
  · intro S _ S' _ hS
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_image] at hu hu'
    obtain ⟨i, -, rfl⟩ := hu
    obtain ⟨j, -, h⟩ := hu'
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    exact hS h.1.symm
  · rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      Finsupp.mem_support_iff, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨S, hS, i, -, rfl⟩ := hu
    obtain ⟨T, hT, j, b, -, h⟩ := hu'
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    rw [Finsupp.filter_apply] at hS
    rw [killedRegion_mult_apply] at hT
    split_ifs at hS hT <;> simp_all

/-- **The holes of a block's tree are its core-rule leaves**: the holes at `V₀` of the tree of a
block are the addresses of `blockHoles`. -/
theorem holes_toTree (V₀ : Set V) {R : V} (blk : G.Block V₀ R) :
    holes V₀ G.mult (Derivation.toTree (G := G.killedRegion V₀) blk) = ↑(blockHoles V₀ blk) := by
  induction blk with
  | @node R p ch ih =>
    ext u
    rw [Finset.mem_coe, mem_blockHoles_node]
    constructor
    · rintro ⟨v, S, i, rfl, hS, hi⟩
      rcases v with _ | ⟨⟨T, j⟩, v⟩
      · refine Or.inl ⟨S, hS, i, ?_, rfl⟩
        simpa using hi
      · rw [Derivation.toTree_cons] at hi
        split_ifs at hi with hj
        · refine Or.inr ⟨T, ⟨j, hj⟩, v ++ [(S, i)], ?_, rfl⟩
          rw [← Finset.mem_coe, ← ih]
          exact ⟨v, S, i, rfl, hS, hi⟩
        · simp at hi
    · rintro (⟨S, hS, i, hi, rfl⟩ | ⟨T, j, u', hu', rfl⟩)
      · exact ⟨[], S, i, rfl, hS, by simpa using hi⟩
      · rw [← Finset.mem_coe, ← ih] at hu'
        obtain ⟨v, S, i, rfl, hS, hi⟩ := hu'
        refine ⟨(T, j.1) :: v, S, i, rfl, hS, ?_⟩
        rw [Derivation.toTree_cons, dif_pos j.2]
        exact hi

/-- **A block's core-rule leaves, counted by rule, are its reference multiset**: for labels `ℓ` that
read the rule of the last slot of a hole, summing a unit at the label of every core-rule leaf of a
block gives the block's reference multiset on `V₀`. -/
theorem sum_blockHoles (V₀ : Set V) {ℓ : Address V → V₀}
    (hℓ : ∀ v S i (hS : S ∈ V₀), ℓ (v ++ [(S, i)]) = ⟨S, hS⟩) {R : V} (blk : G.Block V₀ R) :
    ∑ u ∈ blockHoles V₀ blk, Finsupp.single (ℓ u) 1 =
      (G.blockMult V₀ blk).subtypeDomain (· ∈ V₀) := by
  classical
  induction blk generalizing ℓ with
  | @node R p ch ih =>
    rw [sum_blockHoles_node, blockMult_node, Finsupp.subtypeDomain_add]
    congr 1
    · ext S'
      rw [Finsupp.finsetSum_apply, Finsupp.subtypeDomain_apply, Finsupp.filter_apply,
        if_pos S'.2]
      rw [Finset.sum_eq_single S'.1]
      · have hl : ∀ i, ℓ [(S'.1, i)] = S' := fun i => by
          simpa using hℓ [] S'.1 i S'.2
        rw [Finsupp.finsetSum_apply]
        simp only [hl, Finsupp.single_eq_same, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      · intro S hS hne
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hS
        have hSV : S ∈ V₀ := by by_contra h; simp [h] at hS
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← List.nil_append [(S, i)], hℓ [] S i hSV, Finsupp.single_apply, if_neg]
        exact fun h => hne (congrArg Subtype.val h)
      · intro h
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply, if_pos S'.2, not_not] at h
        rw [Finsupp.finsetSum_apply, h, Finset.range_zero, Finset.sum_empty]
    · rw [Finsupp.subtypeDomain_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finsupp.subtypeDomain_sum]
      refine Finset.sum_congr rfl fun i _ => ih T i fun v S j hS => ?_
      exact hℓ ((T, i.1) :: v) S j hS

/-- The holes of a block's tree, as a finite set, are its core-rule leaves. -/
theorem holeFinset_toTree (V₀ : Set V) {R : V} (blk : G.Block V₀ R) :
    holeFinset V₀ G.mult (Derivation.toTree (G := G.killedRegion V₀) blk) =
      blockHoles V₀ blk := by
  have hf : (holes V₀ G.mult (Derivation.toTree (G := G.killedRegion V₀) blk)).Finite := by
    rw [holes_toTree]
    exact Finset.finite_toSet _
  unfold holeFinset
  rw [dif_pos hf]
  ext u
  rw [Set.Finite.mem_toFinset, holes_toTree, Finset.mem_coe]

/-- **The children of a finite piece are its block's reference multiset**: the holes of the tree of
a block, counted by core rule, are the block's reference multiset on `V₀`. -/
theorem pieceChildren_toTree {V₀ : Set V} (s : V₀) (w : V₀) {R : V}
    (blk : G.Block V₀ R) :
    pieceChildren V₀ G.mult (coreLabel s) w (Derivation.toTree (G := G.killedRegion V₀) blk) =
      (G.blockMult V₀ blk).subtypeDomain (· ∈ V₀) := by
  change ∑ u ∈ holeFinset V₀ G.mult (Derivation.toTree (G := G.killedRegion V₀) blk),
    Finsupp.single (coreLabel s u) 1 = _
  rw [holeFinset_toTree]
  exact sum_blockHoles V₀ (fun v S i hS => coreLabel_append_singleton s v hS i) blk

/-! ### The block of a finite piece -/

variable (G) in
open Classical in
/-- **The block a piece is**: the block whose tree is the piece when the piece is finite, and
`none` when no block has it as its tree (the piece is infinite). -/
def pieceBlock (V₀ : Set V) (R : V) (t : LabeledTree V G.Production) : Option (G.Block V₀ R) :=
  if h : ∃ blk : G.Block V₀ R, Derivation.toTree (G := G.killedRegion V₀) blk = t then
    some h.choose
  else none

theorem pieceBlock_eq_some_iff {V₀ : Set V} {R : V} {t : LabeledTree V G.Production}
    {blk : G.Block V₀ R} :
    G.pieceBlock V₀ R t = some blk ↔ Derivation.toTree (G := G.killedRegion V₀) blk = t := by
  unfold pieceBlock
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro h'
      exact Derivation.toTree_injective (h.choose_spec.trans h'.symm)
  · exact ⟨fun h' => by simp at h', fun h' => absurd ⟨blk, h'⟩ h⟩

theorem pieceBlock_eq_none_iff {V₀ : Set V} {R : V} {t : LabeledTree V G.Production} :
    G.pieceBlock V₀ R t = none ↔
      ∀ blk : G.Block V₀ R, Derivation.toTree (G := G.killedRegion V₀) blk ≠ t := by
  constructor
  · intro h blk hb
    rw [pieceBlock_eq_some_iff.2 hb] at h
    exact Option.some_ne_none _ h
  · intro h
    cases hp : G.pieceBlock V₀ R t with
    | none => rfl
    | some blk => exact absurd (pieceBlock_eq_some_iff.1 hp) (h blk)

variable (G) in
/-- **The reference multiset of the image process at a mark**: the reference multiset of the block
on `V₀`, and no child at `none` (a node whose piece is infinite is not followed). -/
def pieceBlockMult (V₀ : Set V) (R : V) : Option (G.Block V₀ R) → V₀ →₀ ℕ :=
  fun o => o.elim 0 fun blk => (G.blockMult V₀ blk).subtypeDomain (· ∈ V₀)

/-- The image process never has a child its piece lacks: the reference multiset of the block of a
piece is at most the piece's holes counted by core rule (equal for the tree of a block,
`pieceChildren_toTree`). -/
theorem pieceBlockMult_pieceBlock_le {V₀ : Set V} (s : V₀) (R : V₀)
    (t : LabeledTree V G.Production) :
    G.pieceBlockMult V₀ R.1 (G.pieceBlock V₀ R.1 t) ≤
      pieceChildren V₀ G.mult (coreLabel s) R t := by
  cases h : G.pieceBlock V₀ R.1 t with
  | none => exact zero_le
  | some blk =>
    rw [← pieceBlock_eq_some_iff.1 h, pieceChildren_toTree]
    exact le_rfl

/-- Every function of an optional block is measurable (the blocks carry the discrete
σ-algebra). -/
theorem measurable_of_optionBlock {V₀ : Set V} {R : V} {β : Type*} [MeasurableSpace β]
    (g : Option (G.Block V₀ R) → β) : Measurable g :=
  fun _ _ => MeasurableSpace.measurableSet_top

theorem measurableChildren_pieceBlockMult (V₀ : Set V) :
    MeasurableChildren fun R : V₀ => G.pieceBlockMult V₀ R.1 :=
  fun _ _ => measurable_of_optionBlock _

theorem measurable_pieceBlock [Countable V] (V₀ : Set V) (R : V) :
    Measurable (G.pieceBlock V₀ R) := by
  refine measurable_to_countable' fun x => ?_
  cases x with
  | some blk =>
    have h : G.pieceBlock V₀ R ⁻¹' {some blk} =
        {Derivation.toTree (G := G.killedRegion V₀) blk} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, pieceBlock_eq_some_iff, eq_comm]
    rw [h]
    exact measurableSet_singleton_toTree (G := G.killedRegion V₀) blk
  | none =>
    have h : G.pieceBlock V₀ R ⁻¹' {none} =
        (⋃ blk : G.Block V₀ R, {Derivation.toTree (G := G.killedRegion V₀) blk})ᶜ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, pieceBlock_eq_none_iff,
        Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact forall_congr' fun blk => ne_comm
    rw [h]
    exact (MeasurableSet.iUnion fun blk =>
      measurableSet_singleton_toTree (G := G.killedRegion V₀) blk).compl

/-- **The law of the block of the piece below an `R`-node**: the law of the piece (the tree of
the killed region from `R`) read through `pieceBlock`. -/
def pieceBlockLaw (Q : G.ProperLaw) (V₀ : Set V) (R : V) : Measure (Option (G.Block V₀ R)) :=
  (MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure R).map
    (G.pieceBlock V₀ R)

/-- For a law `Q` and a set `V₀` of rules, the law `pieceBlockLaw Q V₀ R` of the block of the piece
below an `R`-node is a probability measure. -/
instance isProbabilityMeasure_pieceBlockLaw [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (R : V) : IsProbabilityMeasure (pieceBlockLaw Q V₀ R) :=
  have := isProbabilityMeasure_treeLaw (measurableChildren_mult.killedChildren V₀)
    Q.productionMeasure R
  Measure.isProbabilityMeasure_map (measurable_pieceBlock V₀ R).aemeasurable

/-- **A block is drawn with its block row**: the law of the block of the piece gives a block its
block row `Q^{V₀}(blk|R)`. -/
theorem pieceBlockLaw_some [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (R : V)
    (blk : G.Block V₀ R) : pieceBlockLaw Q V₀ R {some blk} = G.blockLaw Q.rows V₀ R blk := by
  have h : G.pieceBlock V₀ R ⁻¹' {some blk} =
      {Derivation.toTree (G := G.killedRegion V₀) blk} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pieceBlock_eq_some_iff, eq_comm]
  rw [pieceBlockLaw,
    Measure.map_apply (measurable_pieceBlock V₀ R) MeasurableSpace.measurableSet_top, h]
  exact ProperLaw.treeLaw_singleton_toTree (Q.toKilledRegion V₀) blk

/-- **An infinite piece carries the unfinished mass**: the law of the block of the piece gives
`none` the unfinished mass `em_{V₀}(R)`. -/
theorem pieceBlockLaw_none [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    pieceBlockLaw Q V₀ R {none} = G.unfinishedMass Q.rows V₀ R := by
  have h : G.pieceBlock V₀ R ⁻¹' {none} =
      (⋃ blk : G.Block V₀ R, {Derivation.toTree (G := G.killedRegion V₀) blk})ᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pieceBlock_eq_none_iff,
      Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact forall_congr' fun blk => ne_comm
  have hm : MeasurableSet (⋃ blk : G.Block V₀ R,
      {Derivation.toTree (G := G.killedRegion V₀) blk}) :=
    MeasurableSet.iUnion fun blk => measurableSet_singleton_toTree (G := G.killedRegion V₀) blk
  rw [pieceBlockLaw,
    Measure.map_apply (measurable_pieceBlock V₀ R) MeasurableSpace.measurableSet_top, h,
    MarkedGaltonWatson.treeLaw, Measure.map_apply
      (measurable_tree ((measurableChildren_mult (G := G)).killedChildren V₀) R) hm.compl,
    ← productionArrayLaw_compl_extinct_killedRegion Q V₀ R,
    extinct_eq_iUnion_tree_eq_toTree (G := G.killedRegion V₀) R, Set.preimage_compl,
    Set.preimage_iUnion]
  rfl

/-! ### The image of a derivation -/

variable (G) in
/-- **The image of a derivation on the grammar inlined onto `V₀`**, from a start `s ∈ V₀`: the
tree whose nodes are the root and the core-rule nodes below finite pieces, each carrying the block
its piece is, or `none` where the piece is infinite (such a node is not followed). It is the piece
tree of the derivation cut at `V₀` read through `pieceBlock`. -/
def pieceImage [Countable V] (V₀ : Set V) (s : V₀) (ω : Sample G.Production) :
    Address V₀ → Option (Σ R : V₀, Option (G.Block V₀ R)) :=
  tree (fun R : V₀ => G.pieceBlockMult V₀ R.1) s
    (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
      (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω))

/-- The image is the piece tree read through `pieceBlock`. -/
theorem pieceImage_eq_mapTree [Countable V] (V₀ : Set V) (s : V₀) (ω : Sample G.Production) :
    G.pieceImage V₀ s ω = mapTree (fun R : V₀ => G.pieceBlockMult V₀ R.1)
      (fun R : V₀ => G.pieceBlock V₀ R.1) (pieceTree V₀ G.mult Subtype.val (coreLabel s) s ω) :=
  tree_mapSample (fun R t => pieceBlockMult_pieceBlock_le s R t) s _

/-- **The law of the image**: under the tree law of a proper law `Q`, the image of the derivation
from `s ∈ V₀` on the grammar inlined onto `V₀` is the marked branching process on `V₀` whose mark
at `R` is drawn from `pieceBlockLaw Q V₀ R` (a block with its block row, `none` with the
unfinished mass) and whose children are the block's reference multiset. -/
theorem map_pieceImage [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (s : V₀) :
    Q.productionArrayLaw.map (G.pieceImage V₀ s) =
      MarkedGaltonWatson.treeLaw (fun R : V₀ => G.pieceBlockMult V₀ R.1)
        (fun R : V₀ => pieceBlockLaw Q V₀ R.1) s := by
  have hc := measurableChildren_pieceChildren (P := G.Production) (A := V₀)
    measurableChildren_mult (coreLabel s)
  have hf : ∀ R : V₀, Measurable (G.pieceBlock V₀ R.1) := fun R => measurable_pieceBlock V₀ R.1
  have : ∀ R : V₀, IsProbabilityMeasure
      (MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure R.1) :=
    fun R => isProbabilityMeasure_treeLaw (measurableChildren_mult.killedChildren V₀) _ _
  rw [show G.pieceImage V₀ s = mapTree (fun R : V₀ => G.pieceBlockMult V₀ R.1)
      (fun R : V₀ => G.pieceBlock V₀ R.1) ∘ pieceTree V₀ G.mult Subtype.val (coreLabel s) s from
    funext fun ω => pieceImage_eq_mapTree V₀ s ω,
    ← Measure.map_map (measurable_mapTree (measurableChildren_pieceBlockMult V₀) hf)
      (measurable_pieceTree measurableChildren_mult s),
    ← treeLaw_pieceChildren Q.productionMeasure measurableChildren_mult s]
  exact (treeLaw_map hc (measurableChildren_pieceBlockMult V₀) hf
    (fun R t => pieceBlockMult_pieceBlock_le s R t) _ s).symm

/-! ### The event that every piece is finite -/

/-- **A piece is finite exactly when it is a block**: the tree of the killed region from `R` is
finite iff `pieceBlock` reads a block from it. -/
theorem mem_extinct_iff_pieceBlock_ne_none {V₀ : Set V} {R : V} {ω : Sample G.Production} :
    ω ∈ Extinct (G.killedRegion V₀).mult R ↔
      G.pieceBlock V₀ R (tree (G.killedRegion V₀).mult R ω) ≠ none := by
  rw [extinct_eq_iUnion_tree_eq_toTree (G := G.killedRegion V₀) R, ne_eq, pieceBlock_eq_none_iff]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_not]
  exact exists_congr fun blk => eq_comm

variable (G) in
/-- **Every piece is finite**: the event that, in the derivation from `s`, the piece below every
node of a rule of `V₀` (the root included when `s ∈ V₀`) is finite. -/
def AllPiecesFinite (V₀ : Set V) (s : V) : Set (Sample G.Production) :=
  {ω | ∀ u, IsNode G.mult s ω u → typeAt s u ∈ V₀ →
    shift u ω ∈ Extinct (G.killedRegion V₀).mult (typeAt s u)}

/-- **The piece at a node of the piece tree**: every node of the piece tree from `w` carries the
piece of the derivation below a node `u` of a rule of `V₀` (the root at the root), `u` of the
rule the node's label names and at least as deep as the node. -/
theorem exists_piece_of_isNode_pieceSample [Countable V] {V₀ : Set V} (s : V₀)
    (a : Address V₀) : ∀ (w : V₀) (ω : Sample G.Production),
      IsNode (pieceChildren V₀ G.mult (coreLabel s)) w
        (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω) a →
      ∃ u, IsNode G.mult w.1 ω u ∧ typeAt w.1 u = (typeAt w a).1 ∧
        pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω a (typeAt w a) =
          tree (killedChildren V₀ G.mult) (typeAt w.1 u) (shift u ω) ∧
        a.length ≤ u.length := by
  classical
  induction a with
  | nil => exact fun w ω _ => ⟨[], trivial, rfl, rfl, le_rfl⟩
  | cons x a ih =>
    intro w ω h
    obtain ⟨S', i⟩ := x
    obtain ⟨hx, ha⟩ := (isNode_cons _ _ _ _ _).1 h
    have hmem : (S', i) ∈ slots (pieceChildren V₀ G.mult (coreLabel s) w
        (tree (killedChildren V₀ G.mult) w.1 ω)) := mem_slots.2 hx
    rw [slots_pieceChildren, Finset.mem_image] at hmem
    obtain ⟨u₁, hu₁, href⟩ := hmem
    have hS' : coreLabel s u₁ = S' := congrArg Prod.fst href
    have hsh : shift [(S', i)] (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω) =
        pieceSample V₀ G.mult Subtype.val (coreLabel s) S' (shift u₁ ω) := by
      have := shift_pieceSample (κ := Subtype.val) (holeAt_holeSlot (ℓ := coreLabel s) hu₁)
      rw [href] at this
      exact this
    have hhole := (mem_holeFinset.1 hu₁).2
    rw [holes_tree_killedChildren] at hhole
    have htype : typeAt w.1 u₁ = S'.1 := by
      rw [← hS']
      obtain ⟨v, T, j, rfl, hT, -⟩ := (mem_holeFinset.1 hu₁).2
      rw [coreLabel_append_singleton s v hT j, typeAt_append]
      rfl
    rw [hsh] at ha
    obtain ⟨u₂, hn₂, ht₂, hp₂, hl₂⟩ := ih S' (shift u₁ ω) ha
    have hl₁ : 1 ≤ u₁.length := by
      obtain ⟨v, T, j, rfl, -⟩ := (mem_holeFinset.1 hu₁).2
      simp
    refine ⟨u₁ ++ u₂, (isNode_append _ _ _ _).2 ⟨hhole.2, by rw [htype]; exact hn₂⟩, ?_, ?_,
      by simp only [List.length_cons, List.length_append]; omega⟩
    · rw [typeAt_append, htype, ht₂]
      rfl
    · change (shift [(S', i)] (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) a
        (typeAt S' a) = _
      rw [hsh, hp₂, typeAt_append, htype, shift_shift]

/-- **Where every piece is finite, every node of the image carries a block.** -/
theorem pieceImage_snd_ne_none [Countable V] {V₀ : Set V} {s : V₀} {ω : Sample G.Production}
    (hω : ω ∈ G.AllPiecesFinite V₀ s.1) {a : Address V₀}
    {y : Σ R : V₀, Option (G.Block V₀ R)} (h : G.pieceImage V₀ s ω a = some y) :
    y.2 ≠ none := by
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
  change G.pieceBlock V₀ (typeAt s a).1
    (pieceSample V₀ G.mult Subtype.val (coreLabel s) s ω a (typeAt s a)) ≠ none
  rw [hp, ← ht]
  exact mem_extinct_iff_pieceBlock_ne_none.1 (hω u hu (ht ▸ (typeAt s a).2))

theorem exists_pieceImage_snd_eq_none_aux [Countable V] {V₀ : Set V} (s : V₀) (n : ℕ) :
    ∀ (w : V₀) (ω : Sample G.Production) (u : Address V), u.length ≤ n →
      IsNode G.mult w.1 ω u → typeAt w.1 u ∈ V₀ →
      shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt w.1 u) →
      ∃ a, IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) w
          (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
            (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) a ∧
        G.pieceBlock V₀ (typeAt w a).1
          (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω a (typeAt w a)) = none := by
  classical
  have hroot : ∀ (w : V₀) (ω : Sample G.Production),
      ω ∉ Extinct (G.killedRegion V₀).mult w.1 →
      ∃ a, IsNode (fun R : V₀ => G.pieceBlockMult V₀ R.1) w
          (mapSample (fun R : V₀ => G.pieceBlock V₀ R.1)
            (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) a ∧
        G.pieceBlock V₀ (typeAt w a).1
          (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω a (typeAt w a)) = none :=
    fun w ω h => ⟨[], trivial, not_not.1 (mt mem_extinct_iff_pieceBlock_ne_none.2 h)⟩
  induction n with
  | zero =>
    intro w ω u hl _ _ hu
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    exact hroot w ω hu
  | succ n ih =>
    intro w ω u hl hn hT hu
    by_cases hr : ω ∈ Extinct (G.killedRegion V₀).mult w.1
    swap
    · exact hroot w ω hr
    rcases forall_notMem_or_exists_entersAt V₀ u with hno | ⟨u₁, r, he, rfl⟩
    · exfalso
      rcases eq_or_ne u [] with rfl | hne
      · exact hu hr
      · rw [typeAt_eq_getLast w.1 hne] at hT
        exact hno _ (List.getLast_mem hne) hT
    · have hn₁ := (isNode_append _ _ _ _).1 hn
      have hfin : (holes V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω)).Finite := by
        rw [holes_tree_killedChildren]
        exact finite_entersAt_of_finite_coreLeaves
          ((mem_extinct_iff_finite.1 hr).subset fun v hv => hv.1)
      have hu₁ : u₁ ∈ holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) w.1 ω) := by
        rw [mem_holeFinset, holes_tree_killedChildren]
        exact ⟨by rwa [← holes_tree_killedChildren], he, hn₁.1⟩
      obtain ⟨v, ⟨T, j⟩, rfl, hTV, -⟩ := he
      have htype : (coreLabel s (v ++ [(T, j)])).1 = typeAt w.1 (v ++ [(T, j)]) := by
        rw [coreLabel_append_singleton s v hTV j, typeAt_append]
        rfl
      obtain ⟨a', ha', hm'⟩ := ih (coreLabel s (v ++ [(T, j)])) (shift (v ++ [(T, j)]) ω) r
        (by simp only [List.length_append, List.length_singleton] at hl; omega)
        (by rw [htype]; exact hn₁.2) (by rw [htype, ← typeAt_append]; exact hT)
        (by rw [htype, ← typeAt_append, shift_shift]; exact hu)
      have hsh := shift_pieceSample (κ := Subtype.val) (holeAt_holeSlot (ℓ := coreLabel s) hu₁)
      simp only [holeSlot] at hsh
      obtain ⟨blk, hblk⟩ := Option.ne_none_iff_exists'.1 (mem_extinct_iff_pieceBlock_ne_none.1 hr)
      have hxs := mem_slots.1 (holeSlot_mem_slots (ℓ := coreLabel s) hu₁)
      refine ⟨holeSlot (coreLabel s) (holeFinset V₀ G.mult
        (tree (killedChildren V₀ G.mult) w.1 ω)) (v ++ [(T, j)]) :: a', ⟨?_, ?_⟩, ?_⟩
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
      · change G.pieceBlock V₀ (typeAt (coreLabel s (v ++ [(T, j)])) a').1
          ((shift [(coreLabel s (v ++ [(T, j)]), holeRank (coreLabel s) (holeFinset V₀ G.mult
            (tree (killedChildren V₀ G.mult) w.1 ω)) (v ++ [(T, j)]))]
            (pieceSample V₀ G.mult Subtype.val (coreLabel s) w ω)) a'
            (typeAt (coreLabel s (v ++ [(T, j)])) a')) = none
        rw [hsh]
        exact hm'

/-- **Where some piece is infinite, some node of the image carries `none`.** -/
theorem exists_pieceImage_snd_eq_none [Countable V] {V₀ : Set V} {s : V₀}
    {ω : Sample G.Production} (hω : ω ∉ G.AllPiecesFinite V₀ s.1) :
    ∃ a y, G.pieceImage V₀ s ω a = some y ∧ y.2 = none := by
  simp only [AllPiecesFinite, Set.mem_ofPred_eq, not_forall] at hω
  obtain ⟨u, hn, hT, hu⟩ := hω
  obtain ⟨a, ha, hm⟩ := exists_pieceImage_snd_eq_none_aux s u.length s ω u le_rfl hn hT hu
  exact ⟨a, _, tree_of_isNode ha, hm⟩

/-- **The image is a tree of the inlined grammar exactly when every piece is finite**: every
piece of the derivation from `s ∈ V₀` below the root and below its core-rule nodes is finite iff
no node of the image carries `none`. -/
theorem mem_allPiecesFinite_iff [Countable V] {V₀ : Set V} {s : V₀} {ω : Sample G.Production} :
    ω ∈ G.AllPiecesFinite V₀ s.1 ↔ ∀ a y, G.pieceImage V₀ s ω a = some y → y.2 ≠ none := by
  refine ⟨fun hω a y h => pieceImage_snd_ne_none hω h, fun h => ?_⟩
  by_contra hω
  obtain ⟨a, y, hy, hn⟩ := exists_pieceImage_snd_eq_none hω
  exact h a y hy hn

/-! ### The image as a tree of the inlined grammar, and its law -/

/-- Every set of pairs of a core rule and an optional block is an event. -/
theorem measurableSet_sigmaOptionBlock {V₀ : Set V}
    (S : Set (Σ R : V₀, Option (G.Block V₀ R))) : MeasurableSet S :=
  MeasurableSpace.measurableSet_iInf.2 fun _ => MeasurableSpace.measurableSet_top

variable (G) in
/-- **The block part of a tree with optional blocks**: the tree of blocks obtained by reading a
node that carries `none` (an infinite piece) as no node. -/
def blockPart (V₀ : Set V) (t : Address V₀ → Option (Σ R : V₀, Option (G.Block V₀ R))) :
    Address V₀ → Option (Σ R : V₀, G.Block V₀ R) :=
  fun a => (t a).bind fun y => y.2.map fun blk => ⟨y.1, blk⟩

theorem measurable_blockPart (V₀ : Set V) : Measurable (G.blockPart V₀) := by
  refine measurable_pi_lambda _ fun a => ?_
  have hg : Measurable fun y : (Σ R : V₀, Option (G.Block V₀ R)) =>
      (y.2.map fun blk => (⟨y.1, blk⟩ : Σ R : V₀, G.Block V₀ R)) :=
    measurable_sigma fun _ => measurable_of_optionBlock _
  exact (show Measurable fun o : Option (Σ R : V₀, Option (G.Block V₀ R)) =>
    o.bind fun y => y.2.map fun blk => (⟨y.1, blk⟩ : Σ R : V₀, G.Block V₀ R) from
      fun _ hB => hg hB).comp (measurable_pi_apply a)

variable (G) in
/-- **The image of a derivation as a tree of the grammar inlined onto `V₀`**, on the event that
every piece is finite: the block part of `pieceImage`. On `AllPiecesFinite` no node is dropped and
it is the cut of the derivation at its core-rule nodes. Off that event it is a junk value: a node
whose piece is infinite is read as no node, so the tree is truncated there and is no image of the
derivation (the derivation has none). -/
def inlineOntoTree [Countable V] (V₀ : Set V) (s : V₀) (ω : Sample G.Production) :
    Address V₀ → Option (Σ R : V₀, G.Block V₀ R) :=
  G.blockPart V₀ (G.pieceImage V₀ s ω)

theorem measurable_pieceImage [Countable V] (V₀ : Set V) (s : V₀) :
    Measurable (G.pieceImage V₀ s) := by
  rw [show G.pieceImage V₀ s = mapTree (fun R : V₀ => G.pieceBlockMult V₀ R.1)
      (fun R : V₀ => G.pieceBlock V₀ R.1) ∘ pieceTree V₀ G.mult Subtype.val (coreLabel s) s from
    funext fun ω => pieceImage_eq_mapTree V₀ s ω]
  exact (measurable_mapTree (measurableChildren_pieceBlockMult V₀)
    fun R => measurable_pieceBlock V₀ R.1).comp (measurable_pieceTree measurableChildren_mult s)

theorem measurable_inlineOntoTree [Countable V] (V₀ : Set V) (s : V₀) :
    Measurable (G.inlineOntoTree V₀ s) :=
  (measurable_blockPart V₀).comp (measurable_pieceImage V₀ s)

/-- **The law of the image on the event that every piece is finite**: for every event `B` of
trees of the inlined grammar, the probability that every piece is finite and the image lies in
`B` is the mass, under the marked branching process of `map_pieceImage`, of the trees with no
`none` mark whose block part lies in `B`. Where the block rows have mass below one this is the
whole statement: the image process reads the block rows as marks beside the unfinished mass, and
no law of the inlined grammar is formed. -/
theorem productionArrayLaw_allPiecesFinite_inter [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (s : V₀) {B : Set (Address V₀ → Option (Σ R : V₀, G.Block V₀ R))} (hB : MeasurableSet B) :
    Q.productionArrayLaw (G.AllPiecesFinite V₀ s.1 ∩ G.inlineOntoTree V₀ s ⁻¹' B) =
      MarkedGaltonWatson.treeLaw (fun R : V₀ => G.pieceBlockMult V₀ R.1)
        (fun R : V₀ => pieceBlockLaw Q V₀ R.1) s
        ({t | ∀ a y, t a = some y → y.2 ≠ none} ∩ G.blockPart V₀ ⁻¹' B) := by
  have hN : MeasurableSet {t : Address V₀ → Option (Σ R : V₀, Option (G.Block V₀ R)) |
      ∀ a y, t a = some y → y.2 ≠ none} := by
    have h : {t : Address V₀ → Option (Σ R : V₀, Option (G.Block V₀ R)) |
        ∀ a y, t a = some y → y.2 ≠ none} =
          ⋂ a, (fun t => t a) ⁻¹' {o | ∀ y, o = some y → y.2 ≠ none} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [h]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a)
      (measurableSet_sigmaOptionBlock (some ⁻¹' {o | ∀ y, o = some y → y.2 ≠ none}))
  rw [← map_pieceImage, Measure.map_apply (measurable_pieceImage V₀ s)
    (hN.inter ((measurable_blockPart V₀) hB))]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, mem_allPiecesFinite_iff]
  rfl

/-- **The block law of a piece is the block row read as a law** where the row mass is one at every
rule of `V₀`: then `pieceBlockLaw` is the row of the inlined law at `R`, read on the optional
blocks. -/
theorem pieceBlockLaw_eq_map_some [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (R : V₀) : pieceBlockLaw Q V₀ R.1 =
      ((G.inlinedLaw Q V₀ hne hrm).productionMeasure R).map some := by
  have : MeasurableSingletonClass (Option (G.Block V₀ R.1)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  refine Measure.ext_of_singleton fun o => ?_
  rw [Measure.map_apply MarkedGaltonWatson.measurable_some MeasurableSpace.measurableSet_top]
  cases o with
  | none =>
    rw [pieceBlockLaw_none, unfinishedMass, hrm R, tsub_self,
      show (some ⁻¹' {none} : Set (G.Block V₀ R.1)) = ∅ by ext; simp, measure_empty]
  | some blk =>
    rw [pieceBlockLaw_some, show (some ⁻¹' {some blk} : Set (G.Block V₀ R.1)) = {blk} by
      ext; simp, ProperLaw.productionMeasure_singleton, inlinedLaw_rows]

/-- **Where the row mass is one at every core rule, the image has the tree law of the inlined
law**: under the tree law of `Q`, the image of the derivation from `s ∈ V₀` on the grammar inlined
onto `V₀` has the law of the derivation tree of `inlinedLaw Q V₀` from `s`. -/
theorem map_inlineOntoTree [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (s : V₀) : Q.productionArrayLaw.map (G.inlineOntoTree V₀ s) =
      (G.inlinedLaw Q V₀ hne hrm).treeLaw s := by
  have hμ : (fun R : V₀ => pieceBlockLaw Q V₀ R.1) =
      fun R => ((G.inlinedLaw Q V₀ hne hrm).productionMeasure R).map some :=
    funext fun R => pieceBlockLaw_eq_map_some Q V₀ hne hrm R
  have hsome : ∀ R : V₀, Measurable (some : (G.inlineOnto V₀ hne).Production R → _) :=
    fun _ => MarkedGaltonWatson.measurable_some
  have hc' := measurableChildren_pieceBlockMult (G := G) V₀
  have : ∀ R : V₀, IsProbabilityMeasure ((G.inlinedLaw Q V₀ hne hrm).productionMeasure R) :=
    fun R => ProperLaw.isProbabilityMeasure_productionMeasure _ R
  rw [show G.inlineOntoTree V₀ s = G.blockPart V₀ ∘ G.pieceImage V₀ s from rfl,
    ← Measure.map_map (measurable_blockPart V₀) (measurable_pieceImage V₀ s), map_pieceImage, hμ,
    MarkedGaltonWatson.treeLaw, ← markArrayLaw_map _ hsome,
    Measure.map_map (measurable_tree hc' s) (measurable_mapSample hsome),
    Measure.map_map (measurable_blockPart V₀)
      ((measurable_tree hc' s).comp (measurable_mapSample hsome)),
    ProperLaw.treeLaw, MarkedGaltonWatson.treeLaw]
  congr 1
  funext ω
  have h := tree_mapSample_of_eq (c := (G.inlineOnto V₀ hne).mult)
    (c' := fun R : V₀ => G.pieceBlockMult V₀ R.1) (f := fun _ => some) (fun _ _ => rfl) s ω
  simp only [Function.comp_apply]
  rw [h]
  funext a
  simp only [blockPart]
  cases tree (G.inlineOnto V₀ hne).mult s ω a <;> rfl

/-- **Where the row mass is one at every core rule, almost surely every piece is finite**: under
the tree law of `Q`, from every start the piece below every core-rule node is finite with
probability one. -/
theorem ae_mem_allPiecesFinite [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (hrm : ∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) (s : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ G.AllPiecesFinite V₀ s := by
  have h0 : ∀ u : Address V, Q.productionArrayLaw {ω | typeAt s u ∈ V₀ ∧
      shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt s u)} = 0 := by
    intro u
    by_cases hu : typeAt s u ∈ V₀
    · have hE := measurableSet_extinct (measurableChildren_mult (G := G.killedRegion V₀))
        (typeAt s u)
      simp only [hu, true_and]
      rw [show {ω : Sample G.Production | shift u ω ∉
          Extinct (G.killedRegion V₀).mult (typeAt s u)} =
          shift u ⁻¹' (Extinct (G.killedRegion V₀).mult (typeAt s u))ᶜ from rfl,
        (measurePreserving_shift _ u).measure_preimage hE.compl.nullMeasurableSet,
        productionArrayLaw_compl_extinct_killedRegion, unfinishedMass, hrm _ hu, tsub_self]
    · simp [hu]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null h0)
  simp only [AllPiecesFinite, Set.mem_ofPred_eq, not_forall] at hω
  obtain ⟨u, -, hT, hu⟩ := hω
  exact Set.mem_iUnion.2 ⟨u, hT, hu⟩

/-- **The image of a derivation, finite or not, on the grammar inlined onto `V₀`**, from a start
`s ∈ V₀`, under the tree law of a proper law `Q`, for every set `V₀`:
(1) no node of the tree of pieces `pieceImage` carries `none` exactly when every piece below the
root and below the core-rule nodes is finite (there `inlineOntoTree` is the image as a tree of the
inlined grammar); (2) the image is the marked branching
process whose mark at `R` is the block of the piece below an `R`-node, (3) a block with its block
row `Q^{V₀}(blk|R)` and (4) `none`, an infinite piece, with the unfinished mass `em_{V₀}(R)`;
(5) on the event that every piece is finite, the image lies in an event `B` with the mass the
image process gives its trees with no `none` mark whose block part lies in `B`; (6) where the row
mass is one at every core rule, the image has the tree law of the inlined law, and almost surely
every piece is finite. -/
theorem inlineOntoTree_readings [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (s : V₀) :
    (∀ ω, ω ∈ G.AllPiecesFinite V₀ s.1 ↔
      ∀ a y, G.pieceImage V₀ s ω a = some y → y.2 ≠ none) ∧
    Q.productionArrayLaw.map (G.pieceImage V₀ s) =
      MarkedGaltonWatson.treeLaw (fun R : V₀ => G.pieceBlockMult V₀ R.1)
        (fun R : V₀ => pieceBlockLaw Q V₀ R.1) s ∧
    (∀ R (blk : G.Block V₀ R), pieceBlockLaw Q V₀ R {some blk} = G.blockLaw Q.rows V₀ R blk) ∧
    (∀ R, pieceBlockLaw Q V₀ R {none} = G.unfinishedMass Q.rows V₀ R) ∧
    (∀ B : Set (Address V₀ → Option (Σ R : V₀, G.Block V₀ R)), MeasurableSet B →
      Q.productionArrayLaw (G.AllPiecesFinite V₀ s.1 ∩ G.inlineOntoTree V₀ s ⁻¹' B) =
        MarkedGaltonWatson.treeLaw (fun R : V₀ => G.pieceBlockMult V₀ R.1)
          (fun R : V₀ => pieceBlockLaw Q V₀ R.1) s
          ({t | ∀ a y, t a = some y → y.2 ≠ none} ∩ G.blockPart V₀ ⁻¹' B)) ∧
    ∀ (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1),
      Q.productionArrayLaw.map (G.inlineOntoTree V₀ s) = (G.inlinedLaw Q V₀ hne hrm).treeLaw s ∧
        ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ G.AllPiecesFinite V₀ s.1 :=
  ⟨fun _ => mem_allPiecesFinite_iff, map_pieceImage Q V₀ s, pieceBlockLaw_some Q V₀,
    pieceBlockLaw_none Q V₀, fun _ hB => productionArrayLaw_allPiecesFinite_inter Q V₀ s hB,
    fun hne hrm => ⟨map_inlineOntoTree Q V₀ hne hrm s,
      ae_mem_allPiecesFinite Q V₀ (fun R hR => hrm ⟨R, hR⟩) s.1⟩⟩

end CountableSkeleton

end PricedGrammars
