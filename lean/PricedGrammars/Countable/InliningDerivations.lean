/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Combinatorics.FinsetSumFin
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# Inlining onto a core rule set: derivations

Cutting a finite derivation of `G` at the nodes of the rules of a set `V₀` below its root gives a
block (its root block) and the derivations below the block's core-rule leaves; plugging inverts
it. Iterating the cut at every core-rule node, the finite derivations of `G` from a rule of `V₀`
are in bijection with the finite derivations of the grammar inlined onto `V₀`, and the bijection
carries the mass under any row function (the block law on the inlined side), the accumulated
charge (the accumulated charge of the blocks), the size (the sum of the blocks' sizes) and the
core-rule nodes (the nodes of the image). The tree total at a core rule is therefore the
inlined grammar's at the block law.

## Main definitions

* `CountableSkeleton.Derivation.nodeLabels` — the productions applied at the nodes, as a multiset.
* `CountableSkeleton.BlockFill`, `CountableSkeleton.KilledRef`, `CountableSkeleton.leafSplitEquiv`,
  `CountableSkeleton.packAtCore` — the derivations below a block's core-rule leaves, and the
  bookkeeping of the leaves at a node.
* `CountableSkeleton.cutAtCore`, `CountableSkeleton.plugAtCore` — cutting a derivation at the
  core-rule nodes below its root, and plugging derivations into a block.
* `CountableSkeleton.inlineOntoExpand`, `CountableSkeleton.inlineOntoDerivationEquiv` — the
  expansion of a derivation of the inlined grammar, and its inverse bijection.

## Main results

* `CountableSkeleton.plugAtCore_cutAtCore`, `CountableSkeleton.cutAtCore_plugAtCore` — cutting and
  plugging are inverse; no hypothesis.
* `CountableSkeleton.inlineOntoExpand_injective`, `CountableSkeleton.inlineOntoExpand_surjective`
  — expansion is a bijection onto the derivations from a core rule; any set `V₀` with a block at
  each of its rules.
* `CountableSkeleton.derivMass_inlineOntoDerivationEquiv` — the mass under any row function `Q` is
  the inlined grammar's mass under the block law `Q^{V₀}`.
* `CountableSkeleton.accumulatedCharge_inlineOntoDerivationEquiv`,
  `CountableSkeleton.nodeCount_eq_accumulatedCharge_inlineOntoDerivationEquiv`,
  `CountableSkeleton.countP_nodeLabels_eq_nodeCount_inlineOntoDerivationEquiv` — the accumulated
  charge, the size and the core-rule nodes are carried.
* `CountableSkeleton.extinctionVector_inlineOnto` — the tree total at a core rule is the
  inlined grammar's at the block law; any row function.

## Modeling decisions

* **Fills indexed like the inlined grammar's children.** The derivations below a block are indexed
  by `Fin (c_blk(S))` at each rule `S`, as the children of a node of the inlined grammar are; the
  leaves of a node are split by a fixed equivalence `leafSplitEquiv` into the node's own core-rule
  references and its killed children's leaves.
* **Carried quantities through node labels.** Mass, accumulated charge and size are read off the
  multiset of node labels, and the labels of an expansion are those of its blocks.
* **Any set and any row function.** No finiteness of `V₀` and no property of the row function is
  used; the inlined grammar needs a block at every rule of `V₀` (`Productive.nonempty_block`).

## Scope

Only finite derivations are treated: the reading of an infinite derivation (it has an image iff
every piece of it is finite) is not stated here (`CountableSkeleton.mem_allPiecesFinite_iff`, on
countably many rules). The inlining to a finite depth and the order of elimination are not treated.

## Tags

countable skeleton, core rule set, inlining, block, derivation, bijection, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Node labels -/

namespace Derivation

/-- The **node labels** of a derivation: the multiset of the productions applied at its nodes,
each with its rule. -/
def nodeLabels : ∀ {R : V}, G.Derivation R → Multiset (Σ R, G.Production R)
  | _, node p ch => ⟨_, p⟩ ::ₘ ∑ S ∈ (G.mult _ p).support, ∑ i, nodeLabels (ch S i)

theorem nodeLabels_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (node p ch).nodeLabels = ⟨R, p⟩ ::ₘ ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeLabels :=
  rfl

/-- The mass of a derivation is the product of its rows over its node labels. -/
theorem derivMass_eq_prod_nodeLabels (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) : G.derivMass Q τ = (τ.nodeLabels.map fun x => Q x.1 x.2).prod := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node, nodeLabels_node, Multiset.map_cons, Multiset.prod_cons,
      Skeleton.multiset_map_finsetSum, Multiset.prod_sum]
    congr 1
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [Skeleton.multiset_map_finsetSum, Multiset.prod_sum]
    exact Finset.prod_congr rfl fun i _ => ih S i

/-- The accumulated charge of a derivation is the sum of the charge over its node labels. -/
theorem accumulatedCharge_eq_sum_nodeLabels (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (τ : G.Derivation R) :
    τ.accumulatedCharge γ = (τ.nodeLabels.map fun x => (γ x.1 x.2 : ℝ≥0∞)).sum := by
  induction τ with
  | node p ch ih =>
    rw [accumulatedCharge_node, nodeLabels_node, Multiset.map_cons, Multiset.sum_cons,
      Skeleton.multiset_map_finsetSum, Multiset.sum_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Skeleton.multiset_map_finsetSum, Multiset.sum_sum]
    exact Finset.sum_congr rfl fun i _ => ih S i

/-- The node count of a derivation is the number of its node labels. -/
theorem nodeCount_eq_card_nodeLabels {R : V} (τ : G.Derivation R) :
    τ.nodeCount = Multiset.card τ.nodeLabels := by
  induction τ with
  | node p ch ih =>
    rw [nodeCount_node, nodeLabels_node, Multiset.card_cons, Multiset.card_sum]
    simp_rw [Multiset.card_sum, ← ih]
    ring

end Derivation

/-! ### Cutting a derivation at the core-rule nodes below its root -/

variable (V₀ : Set V)

/-- The **fill** of a block: a derivation from each of its core-rule leaves. -/
abbrev BlockFill {R : V} (b : G.Block V₀ R) : Type _ :=
  ∀ S, Fin (G.blockMult V₀ b S) → G.Derivation S

/-- The killed references of a production: its references outside `V₀`, as pairs `(S, i)`. -/
abbrev KilledRef {R : V} (p : G.Production R) : Type _ :=
  Σ T : ((G.killedRegion V₀).mult R p).support, Fin ((G.killedRegion V₀).mult R p T)

open Classical in
/-- The leaves of a block at a node, split into the node's own core-rule references and the
leaves of its killed children. -/
def leafSplitEquiv {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T) (S : V) :
    (Fin (if S ∈ V₀ then G.mult R p S else 0) ⊕
      Σ x : G.KilledRef V₀ p, Fin (G.blockMult V₀ (ch x.1 x.2) S)) ≃
      Fin (G.blockMult V₀ (.node p ch) S) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, blockMult_node_apply,
      Fintype.sum_sigma]
    simp only [Fintype.card_fin]
    congr 1
    exact Finset.sum_coe_sort _ fun T => ∑ i, G.blockMult V₀ (ch T i) S)

open Classical in
/-- Assembling a block and its fill from a production, the blocks and fills of its killed
children, and the derivations at its own core-rule references. -/
def packAtCore {R : V} (p : G.Production R)
    (F : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → Σ b : G.Block V₀ T, G.BlockFill V₀ b)
    (d : ∀ S, Fin (if S ∈ V₀ then G.mult R p S else 0) → G.Derivation S) :
    Σ b : G.Block V₀ R, G.BlockFill V₀ b :=
  ⟨.node p fun T i => (F T i).1, fun S k =>
    Sum.elim (d S) (fun y => (F y.1.1 y.1.2).2 S y.2)
      ((G.leafSplitEquiv V₀ p (fun T i => (F T i).1) S).symm k)⟩

theorem killedRegion_mult_le {R : V} (p : G.Production R) (T : V) :
    (G.killedRegion V₀).mult R p T ≤ G.mult R p T := by
  classical
  rw [killedRegion_mult_apply]
  split_ifs <;> omega

open Classical in
theorem coreRef_le {R : V} (p : G.Production R) (T : V) :
    (if T ∈ V₀ then G.mult R p T else 0) ≤ G.mult R p T := by
  split_ifs <;> omega

/-- **Cutting a derivation at the core-rule nodes below its root**: its root block and the
derivations below the block's core-rule leaves. -/
def cutAtCore : ∀ {R : V}, G.Derivation R → Σ b : G.Block V₀ R, G.BlockFill V₀ b
  | _, .node p ch => G.packAtCore V₀ p
      (fun T i => cutAtCore (ch T (Fin.castLE (G.killedRegion_mult_le V₀ p T) i)))
      (fun S j => ch S (Fin.castLE (G.coreRef_le V₀ p S) j))

theorem notMem_of_killedRef {R : V} {p : G.Production R} {T : V}
    (i : Fin ((G.killedRegion V₀).mult R p T)) : T ∉ V₀ := by
  classical
  intro hT
  have h1 := i.2
  have h2 := G.killedRegion_mult_apply V₀ R p T
  rw [if_pos hT] at h2
  omega

theorem mem_of_coreRef {R : V} {p : G.Production R} {T : V}
    (i : Fin (@ite _ (T ∈ V₀) (Classical.propDecidable _) (G.mult R p T) 0)) : T ∈ V₀ := by
  by_contra hT
  have h1 := i.2
  have h2 : @ite _ (T ∈ V₀) (Classical.propDecidable _) (G.mult R p T) 0 = 0 := if_neg hT
  omega

theorem lt_killedRegion_mult {R : V} {p : G.Production R} {T : V} (hT : T ∉ V₀)
    (i : Fin (G.mult R p T)) : i.1 < (G.killedRegion V₀).mult R p T := by
  classical
  rw [killedRegion_mult_apply, if_neg hT]
  exact i.2

theorem lt_coreRef {R : V} {p : G.Production R} {T : V} (hT : T ∈ V₀)
    (i : Fin (G.mult R p T)) :
    i.1 < @ite _ (T ∈ V₀) (Classical.propDecidable _) (G.mult R p T) 0 := by
  rw [if_pos hT]
  exact i.2

theorem mem_killedRegion_support {R : V} {p : G.Production R} {T : V} (hT : T ∉ V₀)
    (i : Fin (G.mult R p T)) : T ∈ ((G.killedRegion V₀).mult R p).support :=
  Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.zero_lt_of_lt (G.lt_killedRegion_mult V₀ hT i)))

open Classical in
/-- **Plugging derivations into the core-rule leaves of a block.** -/
def plugAtCore : ∀ {R : V} (b : G.Block V₀ R), G.BlockFill V₀ b → G.Derivation R
  | _, .node p ch, fl => .node p fun T i =>
      if hT : T ∈ V₀ then fl T (G.leafSplitEquiv V₀ p ch T (.inl ⟨i.1, G.lt_coreRef V₀ hT i⟩))
      else plugAtCore (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩) fun S q =>
        fl S (G.leafSplitEquiv V₀ p ch S
          (.inr ⟨⟨⟨T, G.mem_killedRegion_support V₀ hT i⟩,
            ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩⟩, q⟩))

/-- Plugging the cut pieces of a derivation back gives the derivation. -/
theorem plugAtCore_cutAtCore {R : V} (τ : G.Derivation R) :
    G.plugAtCore V₀ (G.cutAtCore V₀ τ).1 (G.cutAtCore V₀ τ).2 = τ := by
  induction τ with
  | node p ch ih =>
    simp only [cutAtCore, packAtCore, plugAtCore]
    congr 1
    funext T i
    split_ifs with hT
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      rfl
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact ih T _

open Classical in
/-- Cutting a plugged block gives back the block and its fill. -/
theorem cutAtCore_plugAtCore {R : V} (b : G.Block V₀ R) (fl : G.BlockFill V₀ b) :
    G.cutAtCore V₀ (G.plugAtCore V₀ b fl) = ⟨b, fl⟩ := by
  induction b with
  | node p ch ih =>
    simp only [plugAtCore, cutAtCore]
    have hF : (fun T (i : Fin ((G.killedRegion V₀).mult _ p T)) =>
        G.cutAtCore V₀ ((fun T (i : Fin (G.mult _ p T)) =>
          if hT : T ∈ V₀ then fl T (G.leafSplitEquiv V₀ p ch T (.inl ⟨i.1, G.lt_coreRef V₀ hT i⟩))
          else G.plugAtCore V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩) fun S q =>
            fl S (G.leafSplitEquiv V₀ p ch S
              (.inr ⟨⟨⟨T, G.mem_killedRegion_support V₀ hT i⟩,
                ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩⟩, q⟩))) T
          (Fin.castLE (G.killedRegion_mult_le V₀ p T) i))) =
        fun T i => ⟨ch T i, fun S q => fl S (G.leafSplitEquiv V₀ p ch S (.inr ⟨⟨⟨T, by
          exact Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩,
            i⟩, q⟩))⟩ := by
      funext T i
      have hT := G.notMem_of_killedRef V₀ i
      simp only
      rw [dif_neg hT]
      exact ih T i _
    rw [hF]
    simp only [packAtCore]
    refine Sigma.ext rfl (heq_of_eq (funext fun S => funext fun k => ?_))
    obtain ⟨y, rfl⟩ := (G.leafSplitEquiv V₀ p ch S).surjective k
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases y with j | y
    · simp only [Sum.elim_inl]
      rw [dif_pos (G.mem_of_coreRef V₀ j)]
      rfl
    · rfl

/-- A derivation below a core-rule leaf of the cut is strictly lower than the derivation. -/
theorem height_cutAtCore_snd_lt {R : V} (τ : G.Derivation R) (S : V)
    (k : Fin (G.blockMult V₀ (G.cutAtCore V₀ τ).1 S)) :
    ((G.cutAtCore V₀ τ).2 S k).height < τ.height := by
  induction τ with
  | node p ch ih =>
    simp only [cutAtCore, packAtCore]
    rcases h : (G.leafSplitEquiv V₀ p _ S).symm k with j | y
    · simp only [Sum.elim_inl]
      exact Derivation.height_child_lt p ch S _
    · simp only [Sum.elim_inr]
      exact (ih _ _ y.2).trans (Derivation.height_child_lt p ch _ _)

/-- A child block's leaves at a rule are at most the block's. -/
theorem blockMult_child_le {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T) (T : V)
    (i : Fin ((G.killedRegion V₀).mult R p T)) (S : V) :
    G.blockMult V₀ (ch T i) S ≤ G.blockMult V₀ (.node p ch) S := by
  classical
  rw [blockMult_node_apply]
  have hT : T ∈ ((G.killedRegion V₀).mult R p).support :=
    Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
  refine le_add_left ((Finset.single_le_sum (f := fun i => G.blockMult V₀ (ch T i) S)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ?_)
  exact Finset.single_le_sum (f := fun T => ∑ i, G.blockMult V₀ (ch T i) S)
    (fun _ _ => Nat.zero_le _) hT

open Classical in
/-- **The node labels of a plugged block**: those of the block and of the plugged derivations. -/
theorem nodeLabels_plugAtCore {R : V} (b : G.Block V₀ R) (fl : G.BlockFill V₀ b) :
    (G.plugAtCore V₀ b fl).nodeLabels = (b.nodeLabels : Multiset (Σ R, G.Production R)) +
      ∑ S ∈ (G.blockMult V₀ b).support, ∑ k, (fl S k).nodeLabels := by
  induction b with
  | node p ch ih =>
    set e := G.leafSplitEquiv V₀ p ch
    set U := (G.blockMult V₀ (.node p ch)).support
    simp only [plugAtCore]
    rw [Derivation.nodeLabels_node, Derivation.nodeLabels_node, Multiset.cons_add]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (G.mult _ p).support (· ∈ V₀)]
    have hA : ∑ T ∈ (G.mult _ p).support.filter (· ∈ V₀), ∑ i : Fin (G.mult _ p T),
        (if hT : T ∈ V₀ then fl T (e T (.inl ⟨i.1, G.lt_coreRef V₀ hT i⟩))
          else G.plugAtCore V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩) fun S q =>
            fl S (e S (.inr ⟨⟨⟨T, G.mem_killedRegion_support V₀ hT i⟩,
              ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩⟩, q⟩))).nodeLabels =
        ∑ S ∈ U, ∑ j, (fl S (e S (.inl j))).nodeLabels := by
      rw [← Finset.sum_fin_eq_of_subset (fun S => if S ∈ V₀ then G.mult _ p S else 0)
        (fun S j => (fl S (e S (.inl j))).nodeLabels) (s := (G.mult _ p).support.filter (· ∈ V₀))]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hV := (Finset.mem_filter.mp hT).2
        rw [← Fin.sum_congr' _ (if_pos hV).symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos hV]
        rfl
      · intro T hT
        have hT' := Finset.mem_filter.mp hT
        rw [Finsupp.mem_support_iff, blockMult_node_apply, if_pos hT'.2]
        have := Finsupp.mem_support_iff.mp hT'.1
        omega
      · intro S _ hS
        split_ifs with hV
        · by_contra h
          exact hS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hV⟩)
        · rfl
    have hB : ∑ T ∈ (G.mult _ p).support.filter (· ∉ V₀), ∑ i : Fin (G.mult _ p T),
        (if hT : T ∈ V₀ then fl T (e T (.inl ⟨i.1, G.lt_coreRef V₀ hT i⟩))
          else G.plugAtCore V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩) fun S q =>
            fl S (e S (.inr ⟨⟨⟨T, G.mem_killedRegion_support V₀ hT i⟩,
              ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩⟩, q⟩))).nodeLabels =
        ∑ T ∈ ((G.killedRegion V₀).mult _ p).support, ∑ i,
          ((ch T i).nodeLabels : Multiset (Σ R, G.Production R)) +
        ∑ S ∈ U, ∑ x : G.KilledRef V₀ p, ∑ q, (fl S (e S (.inr ⟨x, q⟩))).nodeLabels := by
      have hsupp : ((G.killedRegion V₀).mult _ p).support =
          (G.mult _ p).support.filter (· ∉ V₀) := Finsupp.support_filter _ _
      rw [Finset.sum_comm, Fintype.sum_sigma, ← hsupp,
        ← Finset.sum_coe_sort ((G.killedRegion V₀).mult _ p).support (fun T =>
          ∑ i : Fin (G.mult _ p T),
            (if hT : T ∈ V₀ then fl T (e T (.inl ⟨i.1, G.lt_coreRef V₀ hT i⟩))
              else G.plugAtCore V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩) fun S q =>
                fl S (e S (.inr ⟨⟨⟨T, G.mem_killedRegion_support V₀ hT i⟩,
                  ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩⟩, q⟩))).nodeLabels),
        ← Finset.sum_coe_sort ((G.killedRegion V₀).mult _ p).support (fun T =>
          ∑ i, ((ch T i).nodeLabels : Multiset (Σ R, G.Production R))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : (x : V) ∉ V₀ := G.notMem_of_killedRef V₀
        (⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp x.2)⟩ :
          Fin ((G.killedRegion V₀).mult _ p x))
      have hn : G.mult _ p x = (G.killedRegion V₀).mult _ p x := by
        rw [killedRegion_mult_apply, if_neg hx]
      rw [← Fin.sum_congr' _ hn, ← Fin.sum_congr' _ hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_neg hx, ih]
      congr 1
      refine Finset.sum_fin_eq_of_subset _ _ (fun S hS => ?_) (fun S _ hS => ?_)
      · rw [Finsupp.mem_support_iff] at hS ⊢
        intro h0
        have := G.blockMult_child_le V₀ p ch x (Fin.cast hn i) S
        rw [h0] at this
        exact hS (Nat.eq_zero_of_le_zero this)
      · exact Finsupp.notMem_support_iff.mp hS
    rw [hA, hB]
    have hU : ∑ S ∈ U, ∑ k, (fl S k).nodeLabels =
        ∑ S ∈ U, ∑ j, (fl S (e S (.inl j))).nodeLabels +
          ∑ S ∈ U, ∑ x : G.KilledRef V₀ p, ∑ q, (fl S (e S (.inr ⟨x, q⟩))).nodeLabels := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← (e S).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [hU]
    abel

/-! ### The derivations of the inlined grammar -/

variable (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))

open Classical in
/-- **Expanding a derivation of the inlined grammar**: every node, a block, is replaced by the
block itself, with the expanded derivations plugged into its core-rule leaves. -/
def inlineOntoExpand : ∀ {R : V₀}, (G.inlineOnto V₀ hne).Derivation R → G.Derivation R
  | _, .node b ch => G.plugAtCore V₀ b fun S k =>
      if hS : S ∈ V₀ then inlineOntoExpand (ch ⟨S, hS⟩ k)
      else Fin.elim0 (Fin.cast (G.blockMult_apply_of_notMem V₀ hS b) k)

open Classical in
theorem inlineOntoExpand_node {R : V₀} (b : G.Block V₀ R)
    (ch : ∀ S : V₀, Fin ((G.inlineOnto V₀ hne).mult R b S) → (G.inlineOnto V₀ hne).Derivation S) :
    G.inlineOntoExpand V₀ hne (.node b ch) = G.plugAtCore V₀ b fun S k =>
      if hS : S ∈ V₀ then G.inlineOntoExpand V₀ hne (ch ⟨S, hS⟩ k)
      else Fin.elim0 (Fin.cast (G.blockMult_apply_of_notMem V₀ hS b) k) := rfl

/-- Expansion is injective. Here every rule of `V₀` has a block. -/
theorem inlineOntoExpand_injective {R : V₀} :
    Function.Injective (G.inlineOntoExpand V₀ hne (R := R)) := by
  intro σ σ' h
  induction σ with
  | node b ch ih =>
    cases σ' with
    | node b' ch' =>
      have hc := congrArg (G.cutAtCore V₀) h
      rw [inlineOntoExpand_node, inlineOntoExpand_node, cutAtCore_plugAtCore,
        cutAtCore_plugAtCore] at hc
      obtain ⟨rfl, hfl⟩ := Sigma.mk.inj_iff.mp hc
      have hfl' := eq_of_heq hfl
      have hch : ch = ch' := by
        funext S k
        have := congrFun (congrFun hfl' S) k
        simp only [dif_pos S.2] at this
        exact ih S k this
      rw [hch]

/-- Expansion is surjective: every derivation from a core rule is the expansion of a derivation of
the inlined grammar. Here every rule of `V₀` has a block. -/
theorem inlineOntoExpand_surjective {R : V₀} :
    Function.Surjective (G.inlineOntoExpand V₀ hne (R := R)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (R : V₀) (τ : G.Derivation R), τ.height ≤ n →
      ∃ σ, G.inlineOntoExpand V₀ hne σ = τ from fun τ => h _ R τ le_rfl
  intro n
  induction n with
  | zero =>
    intro R τ hτ
    exact absurd hτ (Nat.not_le.mpr τ.one_le_height)
  | succ n ihn =>
    intro R τ hτ
    have hex : ∀ (S : V₀) (k : Fin (G.blockMult V₀ (G.cutAtCore V₀ τ).1 S)),
        ∃ σ, G.inlineOntoExpand V₀ hne σ = (G.cutAtCore V₀ τ).2 S k := fun S k =>
      ihn S _ (Nat.lt_succ_iff.mp ((G.height_cutAtCore_snd_lt V₀ τ S k).trans_le hτ))
    choose σf hσf using hex
    refine ⟨.node (G.cutAtCore V₀ τ).1 σf, ?_⟩
    erw [inlineOntoExpand_node]
    conv_rhs => rw [← G.plugAtCore_cutAtCore V₀ τ]
    congr 1
    funext S k
    split_ifs with hS
    · exact hσf ⟨S, hS⟩ k
    · exact Fin.elim0 (Fin.cast (G.blockMult_apply_of_notMem V₀ hS _) k)

/-- **Cutting at the core-rule nodes below the root**: the bijection from the finite derivations
of `G` from a core rule onto the finite derivations of the grammar inlined onto `V₀`, inverse to
the expansion. -/
def inlineOntoDerivationEquiv (R : V₀) :
    G.Derivation R ≃ (G.inlineOnto V₀ hne).Derivation R :=
  (Equiv.ofBijective _ ⟨G.inlineOntoExpand_injective V₀ hne,
    G.inlineOntoExpand_surjective V₀ hne⟩).symm

theorem inlineOntoExpand_inlineOntoDerivationEquiv {R : V₀} (τ : G.Derivation R) :
    G.inlineOntoExpand V₀ hne (G.inlineOntoDerivationEquiv V₀ hne R τ) = τ :=
  (Equiv.ofBijective _ ⟨G.inlineOntoExpand_injective V₀ hne,
    G.inlineOntoExpand_surjective V₀ hne⟩).apply_symm_apply τ

/-- **The node labels of an expanded derivation** are those of its blocks. Here every rule of `V₀`
has a block. -/
theorem nodeLabels_inlineOntoExpand {R : V₀} (σ : (G.inlineOnto V₀ hne).Derivation R) :
    (G.inlineOntoExpand V₀ hne σ).nodeLabels = σ.nodeLabels.bind fun x =>
      (Derivation.nodeLabels (G := G.killedRegion V₀) x.2 : Multiset (Σ R, G.Production R)) := by
  classical
  induction σ with
  | node b ch ih =>
    erw [inlineOntoExpand_node]
    rw [nodeLabels_plugAtCore, Derivation.nodeLabels_node, Multiset.cons_bind,
      Multiset.finsetSum_bind]
    congr 1
    rw [Finsupp.support_subtypeDomain]
    simp_rw [Multiset.finsetSum_bind]
    have hmem : ∀ T ∈ (G.blockMult V₀ b).support, T ∈ V₀ := fun T hT => by
      by_contra hV
      exact Finsupp.mem_support_iff.mp hT (G.blockMult_apply_of_notMem V₀ hV b)
    let f : V → Multiset (Σ R, G.Production R) := fun T => if hT : T ∈ V₀ then
      ∑ i : Fin ((G.inlineOnto V₀ hne).mult _ b ⟨T, hT⟩), (ch ⟨T, hT⟩ i).nodeLabels.bind fun x =>
        (Derivation.nodeLabels (G := G.killedRegion V₀) x.2 : Multiset (Σ R, G.Production R))
      else 0
    calc _ = ∑ S ∈ (G.blockMult V₀ b).support, f S :=
          Finset.sum_congr rfl fun S hS => by
            simp only [f, dif_pos (hmem S hS)]
            exact Finset.sum_congr rfl fun k _ => ih ⟨S, hmem S hS⟩ k
      _ = ∑ x ∈ Finset.subtype (· ∈ V₀) (G.blockMult V₀ b).support, f x :=
          (Finset.sum_subtype_of_mem f hmem).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by simp only [f, dif_pos x.2]

open Classical in
/-- Within a block, only the root can be a node of a rule of `V₀`. -/
theorem countP_nodeLabels_block {R : V} (b : G.Block V₀ R) :
    (Derivation.nodeLabels (G := G.killedRegion V₀) b).countP (fun x => x.1 ∈ V₀) =
      if R ∈ V₀ then 1 else 0 := by
  classical
  induction b with
  | node p ch ih =>
    rw [Derivation.nodeLabels_node, Multiset.countP_cons]
    have h0 : Multiset.countP (fun x : Σ R, G.Production R => x.1 ∈ V₀)
        (∑ T ∈ ((G.killedRegion V₀).mult _ p).support, ∑ i, (ch T i).nodeLabels) = 0 := by
      refine (map_sum (Multiset.countPAddMonoidHom (fun x : Σ R, G.Production R => x.1 ∈ V₀))
        _ _).trans (Finset.sum_eq_zero fun T _ => ?_)
      refine (map_sum (Multiset.countPAddMonoidHom _) _ _).trans
        (Finset.sum_eq_zero fun i _ => ?_)
      change Multiset.countP _ (ch T i).nodeLabels = 0
      rw [ih, if_neg (G.notMem_of_killedRef V₀ i)]
    rw [h0, zero_add]

/-- **Cutting carries the mass**: the mass of a derivation from a core rule is the mass of its image
under the block law. Here every rule of `V₀` has a block. -/
theorem derivMass_inlineOntoDerivationEquiv (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V₀}
    (τ : G.Derivation R) :
    (G.inlineOnto V₀ hne).derivMass (fun R blk => G.blockLaw Q V₀ R blk)
      (G.inlineOntoDerivationEquiv V₀ hne R τ) = G.derivMass Q τ := by
  conv_rhs => rw [← G.inlineOntoExpand_inlineOntoDerivationEquiv V₀ hne τ]
  rw [Derivation.derivMass_eq_prod_nodeLabels (G := G), nodeLabels_inlineOntoExpand,
    Multiset.map_bind, Multiset.prod_bind,
    Derivation.derivMass_eq_prod_nodeLabels (G := G.inlineOnto V₀ hne)]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  exact Derivation.derivMass_eq_prod_nodeLabels (G := G.killedRegion V₀) Q x.2

/-- **Cutting carries the accumulated charge**: the accumulated charge of a derivation from a core
rule is the accumulated charge of its image at the accumulated charges of the blocks. Here every
rule of `V₀` has a block. -/
theorem accumulatedCharge_inlineOntoDerivationEquiv (γ : ∀ R, G.Production R → ℝ≥0) {R : V₀}
    (τ : G.Derivation R) :
    Derivation.accumulatedCharge (G := G.inlineOnto V₀ hne) (G.inlineOntoCharge γ V₀)
      (G.inlineOntoDerivationEquiv V₀ hne R τ) = τ.accumulatedCharge γ := by
  conv_rhs => rw [← G.inlineOntoExpand_inlineOntoDerivationEquiv V₀ hne τ]
  rw [Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G), nodeLabels_inlineOntoExpand,
    Multiset.map_bind, Multiset.sum_bind,
    Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G.inlineOnto V₀ hne)]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [coe_inlineOntoCharge]
  exact Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G.killedRegion V₀) γ x.2

/-- **Cutting carries the size**: the node count of a derivation from a core rule is the sum of the
node counts of the blocks of its image. Here every rule of `V₀` has a block. -/
theorem nodeCount_eq_accumulatedCharge_inlineOntoDerivationEquiv {R : V₀} (τ : G.Derivation R) :
    (τ.nodeCount : ℝ≥0∞) = Derivation.accumulatedCharge (G := G.inlineOnto V₀ hne)
      (fun _ blk => (Derivation.nodeCount blk : ℝ≥0)) (G.inlineOntoDerivationEquiv V₀ hne R τ) := by
  conv_lhs => rw [← G.inlineOntoExpand_inlineOntoDerivationEquiv V₀ hne τ]
  rw [Derivation.nodeCount_eq_card_nodeLabels (G := G), nodeLabels_inlineOntoExpand,
    Multiset.card_bind, Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G.inlineOnto V₀ hne),
    Nat.cast_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [Derivation.nodeCount_eq_card_nodeLabels]

open Classical in
/-- **The core-rule nodes of a derivation are the nodes of its image.** Here every rule of `V₀` has
a block. -/
theorem countP_nodeLabels_eq_nodeCount_inlineOntoDerivationEquiv {R : V₀} (τ : G.Derivation R) :
    τ.nodeLabels.countP (fun x => x.1 ∈ V₀) =
      (G.inlineOntoDerivationEquiv V₀ hne R τ).nodeCount := by
  classical
  conv_lhs => rw [← G.inlineOntoExpand_inlineOntoDerivationEquiv V₀ hne τ]
  have hcount : ∀ m : Multiset (Σ R : V₀, G.Block V₀ R),
      Multiset.countP (fun x : Σ R, G.Production R => x.1 ∈ V₀)
        (m.bind fun x => Derivation.nodeLabels (G := G.killedRegion V₀) x.2) = Multiset.card m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.cons_bind, Multiset.countP_add, ih, countP_nodeLabels_block, if_pos a.1.2,
        Multiset.card_cons, add_comm]
  rw [nodeLabels_inlineOntoExpand, Derivation.nodeCount_eq_card_nodeLabels]
  exact hcount _

/-- **The tree total is carried**: at a core rule, the tree total of the inlined grammar at the
block law is the tree total of `G`; for every row function. Here every rule of `V₀` has a block. -/
theorem extinctionVector_inlineOnto (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V₀) :
    (G.inlineOnto V₀ hne).extinctionVector (fun R blk => G.blockLaw Q V₀ R blk) R =
      G.extinctionVector Q R := by
  rw [← tsum_derivMass, ← tsum_derivMass, ← (G.inlineOntoDerivationEquiv V₀ hne R).tsum_eq]
  exact tsum_congr fun τ => G.derivMass_inlineOntoDerivationEquiv V₀ hne Q τ

end CountableSkeleton

end PricedGrammars

end
