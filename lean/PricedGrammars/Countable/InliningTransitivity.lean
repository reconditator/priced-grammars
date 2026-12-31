/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.InliningDerivations
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# Inlining twice is inlining once

For sets of rules `V₀ ⊆ V₀'` of a countable skeleton `G` with a block at every rule of `V₀'`, read
the grammar `G_{V₀'}` inlined onto `V₀'` at the set `V₀'' = {k ∈ V₀' | k ∈ V₀}` of its rules. A
block of `G_{V₀'}` at `V₀''` is a finite tree of blocks of `G` at `V₀'`, cut where a leaf lies in
`V₀`; plugging each node block into its place gives a block of `G` at `V₀`, and every block of `G`
at `V₀` arises from exactly one such tree. The correspondence keeps the block law of every row
function, the accumulated charge, the size and the reference multiset, so, where `G` also has a
block at every rule of `V₀`, the grammar inlined onto `V₀'` and then onto `V₀''` corresponds, block
for block, to the grammar inlined onto `V₀`, with the same charges, reference multisets, block law,
row mass, unfinished mass, mean matrix and (at a positive charge and a vector finite and nonzero on
`V₀'`) the same reduced profile and core rule's share scale.

## Main definitions

* `CountableSkeleton.Derivation.mapProduction`, `CountableSkeleton.Derivation.derivationCongr` —
  a derivation read in a second skeleton along a production map that keeps the reference multisets,
  and the equivalence of derivations along a production equivalence that keeps the reference
  multisets.
* `CountableSkeleton.killedRegionBlockEquiv` — the blocks at `V₀'` of the killed region at
  `V₀ ⊆ V₀'` are the blocks of `G` at `V₀'`.
* `CountableSkeleton.inlineOntoBlockEquiv` — the blocks at `V₀''` of the grammar inlined onto
  `V₀'` are the blocks of `G` at `V₀`, at every rule of `V₀'`.

## Main results

All results take `V₀ ⊆ V₀'` and a block at every rule of `V₀'`; no finiteness, no law and no
positivity unless listed.
* `CountableSkeleton.blockLaw_inlineOntoBlockEquiv` — the block law at `V₀''` of the block law
  `Q^{V₀'}` is the block law `Q^{V₀}`; any row function `Q`.
* `CountableSkeleton.inlineOntoCharge_inlineOntoBlockEquiv` — the accumulated charge under the
  inlined charge of the inlined charge is the accumulated charge at `V₀`; any charge.
* `CountableSkeleton.blockMult_inlineOntoBlockEquiv`,
  `CountableSkeleton.inlineOnto_inlineOnto_mult_apply` — the reference multisets agree (the second
  with a block at every rule of `V₀` too).
* `CountableSkeleton.nodeCount_inlineOntoBlockEquiv` — the size of the expansion is the sum of the
  sizes of its node blocks.
* `CountableSkeleton.rowMass_inlineOnto_blockLaw`,
  `CountableSkeleton.unfinishedMass_inlineOnto_blockLaw` — the row mass and the unfinished mass
  at `V₀''` of `G_{V₀'}` at `Q^{V₀'}` are those of `G` at `V₀`, at every rule of `V₀'`; any row
  function.
* `CountableSkeleton.meanMatrix_inlineOnto_inlineOnto` — the mean matrices agree (a block at every
  rule of `V₀` too); any row function.
* `CountableSkeleton.inlinedLaw_rows_inlineOntoBlockEquiv` — the inlined law of the inlined law is
  the inlined law; a law with row mass one at `V₀'`, `V₀` and `V₀''`.
* `CountableSkeleton.pricingOutput_inlineOnto_reducedProfile` — the reduced profile `sp_{V₀'}`
  prices, on `G_{V₀'}`, to the block law of the pricing output; a positive charge and a vector
  finite and nonzero on `V₀'`, any shares.
* `CountableSkeleton.reducedProfile_inlineOnto_reducedProfile`,
  `CountableSkeleton.coreShareScale_inlineOnto_reducedProfile` — under the same hypotheses, the
  reduced profile and the core rule's share scale at `V₀''` of `G_{V₀'}` at the shares `sp_{V₀'}`
  are those of `G` at `V₀`.

## Modeling decisions

* **The rules of the twice-inlined grammar are `V₀''`**, a set of rules of `G_{V₀'}` (whose rules
  are `V₀'`); a rule `k ∈ V₀''` is the rule `↑↑k ∈ V₀`, and statements about `G` at `V₀` read
  it as `⟨↑↑k, _⟩`.
* **Through the killed region.** A block of `G` at `V₀` is a derivation of the killed region `K` at
  `V₀`; cutting it at `V₀'` is the cut `inlineOntoDerivationEquiv` of `K`. The productions
  and reference multisets of `K` inlined onto `V₀'` and of `G_{V₀'}` killed at `V₀''` agree only up
  to a production equivalence that keeps the reference multisets, so derivations are carried along
  such an equivalence (`Derivation.derivationCongr`) rather than along an equality of skeletons.
* **Carried quantities through node labels.** Mass, accumulated charge, size and reference multiset
  are read off the multiset of node labels; the labels of an expanded block of blocks are the labels
  of its node blocks (`nodeLabels_inlineOntoBlockEquiv`).
* **At every rule of `V₀'`.** The equivalence holds at every `k ∈ V₀'`; outside `V₀` it relates the
  pieces below a node, and the row mass statement holds there too.
* **The shares of the once-inlined grammar** in the reduced-profile statements are the reduced
  profile `sp_{V₀'}`: the shares whose pricing output on `G_{V₀'}` is the block law of the pricing
  output (`pricingOutput_inlineOnto_reducedProfile`).

## Scope

Only finite blocks are treated. The twice-inlined grammar and the grammar inlined onto `V₀` live on
the rule types `V₀''` and `V₀`; their identity is stated through the block equivalence and the
carried quantities, not as an equality or isomorphism of skeletons. The reduced profile and the
core rule's share scale are carried only at a positive charge and a vector finite and nonzero on
`V₀'`; at a vector that vanishes or is infinite on `V₀'` nothing is claimed. The order of
elimination through finite-depth inlining steps is not treated.

## Tags

countable skeleton, core rule set, inlining, block, transitivity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-! ### Derivations along a production map that keeps the reference multisets -/

namespace Derivation

variable {G₁ G₂ G₃ : CountableSkeleton V}

/-- The derivation with every production `p` replaced by `f p`, for a production map `f` that
keeps the reference multisets: the same tree, read in a second skeleton. -/
def mapProduction (f : ∀ R, G₁.Production R → G₂.Production R)
    (hf : ∀ R p, G₂.mult R (f R p) = G₁.mult R p) : ∀ {R : V}, G₁.Derivation R → G₂.Derivation R
  | _, .node p ch => .node (f _ p) fun S i =>
      mapProduction f hf (ch S (Fin.cast (congrArg (· S) (hf _ p)) i))

theorem mapProduction_mapProduction (f : ∀ R, G₁.Production R → G₂.Production R)
    (hf : ∀ R p, G₂.mult R (f R p) = G₁.mult R p) (g : ∀ R, G₂.Production R → G₃.Production R)
    (hg : ∀ R p, G₃.mult R (g R p) = G₂.mult R p) {R : V} (τ : G₁.Derivation R) :
    mapProduction g hg (mapProduction f hf τ) =
      mapProduction (fun R p => g R (f R p)) (fun R p => (hg R (f R p)).trans (hf R p)) τ := by
  induction τ with
  | node p ch ih => simp only [mapProduction, ih, Fin.cast_cast]

theorem mapProduction_eq_self {G : CountableSkeleton V} (f : ∀ R, G.Production R → G.Production R)
    (hf : ∀ R p, G.mult R (f R p) = G.mult R p) (hid : ∀ R p, f R p = p) {R : V}
    (τ : G.Derivation R) : mapProduction f hf τ = τ := by
  obtain rfl : f = fun _ p => p := funext fun R => funext (hid R)
  induction τ with
  | node p ch ih => simp only [mapProduction, ih, Fin.cast_eq_self]

/-- **Derivations along a production equivalence that keeps the reference multisets**: two skeletons
on the same rules whose productions correspond with equal reference multisets, have the same
derivations. -/
def derivationCongr (e : ∀ R, G₁.Production R ≃ G₂.Production R)
    (he : ∀ R p, G₂.mult R (e R p) = G₁.mult R p) (R : V) : G₁.Derivation R ≃ G₂.Derivation R where
  toFun := mapProduction (fun R => e R) he
  invFun := mapProduction (fun R => (e R).symm) fun R p => by
    rw [← he R ((e R).symm p), Equiv.apply_symm_apply]
  left_inv τ := by
    rw [mapProduction_mapProduction]
    exact mapProduction_eq_self _ _ (fun R p => (e R).symm_apply_apply p) τ
  right_inv τ := by
    rw [mapProduction_mapProduction]
    exact mapProduction_eq_self _ _ (fun R p => (e R).apply_symm_apply p) τ

/-- The node labels of a mapped derivation are the mapped node labels. -/
theorem nodeLabels_mapProduction (f : ∀ R, G₁.Production R → G₂.Production R)
    (hf : ∀ R p, G₂.mult R (f R p) = G₁.mult R p) {R : V} (τ : G₁.Derivation R) :
    (mapProduction f hf τ).nodeLabels = τ.nodeLabels.map fun x => ⟨x.1, f x.1 x.2⟩ := by
  induction τ with
  | node p ch ih =>
    rw [mapProduction, nodeLabels_node, nodeLabels_node, Multiset.map_cons,
      Skeleton.multiset_map_finsetSum]
    congr 1
    refine Finset.sum_congr (congrArg Finsupp.support (hf _ p)) fun S _ => ?_
    rw [Skeleton.multiset_map_finsetSum]
    simp only [ih]
    exact Fin.sum_congr' (fun i => ((ch S i).nodeLabels.map
      fun x => (⟨x.1, f x.1 x.2⟩ : Σ R, G₂.Production R))) _

end Derivation

/-! ### The reference multiset of a block through its node labels -/

variable (G : CountableSkeleton V)

open Classical in
/-- The reference multiset of a block is the sum, over its nodes, of the node's own core-rule
references. -/
theorem blockMult_eq_sum_nodeLabels (V₀ : Set V) {R : V} (b : G.Block V₀ R) :
    G.blockMult V₀ b = ((Derivation.nodeLabels (G := G.killedRegion V₀) b).map
      fun x => (G.mult x.1 x.2).filter (· ∈ V₀)).sum := by
  induction b with
  | node p ch ih =>
    rw [blockMult_node, Derivation.nodeLabels_node, Multiset.map_cons, Multiset.sum_cons,
      Skeleton.multiset_map_finsetSum, Multiset.sum_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Skeleton.multiset_map_finsetSum, Multiset.sum_sum]
    exact Finset.sum_congr rfl fun i _ => ih T i

/-! ### Killing twice -/

variable {V₀ V₀' : Set V}

/-- Killing the references into `V₀` and then into `V₀' ⊇ V₀` kills the references into `V₀'`. -/
theorem killedRegion_killedRegion_mult (h : V₀ ⊆ V₀') (R : V) (p : G.Production R) :
    ((G.killedRegion V₀).killedRegion V₀').mult R p = (G.killedRegion V₀').mult R p := by
  classical
  ext S
  rw [killedRegion_mult_apply, killedRegion_mult_apply, killedRegion_mult_apply]
  by_cases h' : S ∈ V₀'
  · rw [if_pos h', if_pos h']
  · rw [if_neg h', if_neg h', if_neg fun hS => h' (h hS)]

/-- **The blocks at `V₀'` of the killed region at `V₀ ⊆ V₀'` are the blocks of `G` at `V₀'`**:
the same productions at the same nodes. -/
def killedRegionBlockEquiv (h : V₀ ⊆ V₀') (R : V) :
    (G.killedRegion V₀).Block V₀' R ≃ G.Block V₀' R :=
  Derivation.derivationCongr (G₁ := (G.killedRegion V₀).killedRegion V₀')
    (G₂ := G.killedRegion V₀') (fun _ => Equiv.refl _)
    (fun R p => (G.killedRegion_killedRegion_mult h R p).symm) R

theorem nodeLabels_killedRegionBlockEquiv_symm (h : V₀ ⊆ V₀') {R : V} (b : G.Block V₀' R) :
    (Derivation.nodeLabels (G := (G.killedRegion V₀).killedRegion V₀')
        ((G.killedRegionBlockEquiv h R).symm b) : Multiset (Σ R, G.Production R)) =
      Derivation.nodeLabels (G := G.killedRegion V₀') b := by
  exact (Derivation.nodeLabels_mapProduction _ _ b).trans (Multiset.map_id' _)

theorem nodeLabels_killedRegionBlockEquiv (h : V₀ ⊆ V₀') {R : V}
    (b : (G.killedRegion V₀).Block V₀' R) :
    (Derivation.nodeLabels (G := G.killedRegion V₀') (G.killedRegionBlockEquiv h R b) :
        Multiset (Σ R, G.Production R)) =
      Derivation.nodeLabels (G := (G.killedRegion V₀).killedRegion V₀') b := by
  exact (Derivation.nodeLabels_mapProduction _ _ b).trans (Multiset.map_id' _)

open Classical in
/-- A block at `V₀'` of the killed region at `V₀ ⊆ V₀'` has the leaves of the block of `G` outside
`V₀`, and none in `V₀`. -/
theorem blockMult_killedRegion_apply (h : V₀ ⊆ V₀') {R : V} (b : (G.killedRegion V₀).Block V₀' R)
    (S : V) : (G.killedRegion V₀).blockMult V₀' b S =
      if S ∈ V₀ then 0 else G.blockMult V₀' (G.killedRegionBlockEquiv h R b) S := by
  have hev : ∀ (m : Multiset (Σ R, G.Production R)) (f : (Σ R, G.Production R) → V →₀ ℕ),
      (m.map f).sum S = (m.map fun a => f a S).sum := fun m f => by
    rw [← Finsupp.applyAddHom_apply, map_multiset_sum, Multiset.map_map]
    rfl
  rw [blockMult_eq_sum_nodeLabels, blockMult_eq_sum_nodeLabels,
    nodeLabels_killedRegionBlockEquiv, hev, hev]
  split_ifs with hS
  · refine Multiset.sum_eq_zero fun n hn => ?_
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hn
    simp [Finsupp.filter_apply, hS]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
    simp [Finsupp.filter_apply, hS]

/-! ### The equivalence -/

/-- The killed region at `V₀ ⊆ V₀'` has a block at every rule of `V₀'` where `G` has one. -/
theorem nonempty_killedRegion_block (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (R : V₀') :
    Nonempty ((G.killedRegion V₀).Block V₀' R) :=
  (hne' R).map (G.killedRegionBlockEquiv h R).symm

open Classical in
/-- The grammar inlined onto `V₀'` with its references into `V₀` cut has the reference multisets of
the killed region at `V₀` inlined onto `V₀'`. Here `V₀ ⊆ V₀'` and `G` has a block at every rule of
`V₀'`. -/
theorem inlineOnto_killedRegion_mult (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (R : V₀')
    (b : (G.killedRegion V₀).Block V₀' R) :
    ((G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀}).mult R
        (G.killedRegionBlockEquiv h R b) =
      ((G.killedRegion V₀).inlineOnto V₀' (G.nonempty_killedRegion_block h hne')).mult R b := by
  ext S
  rw [killedRegion_mult_apply, inlineOnto_mult_apply, inlineOnto_mult_apply,
    blockMult_killedRegion_apply G h]
  rfl

/-- **Inlining twice is inlining once, on blocks**: for `V₀ ⊆ V₀'`, the blocks at `k ∈ V₀'` of the
grammar inlined onto `V₀'`, cut at `V₀'' = {k ∈ V₀' | k ∈ V₀}`, are the blocks of `G` at `V₀`: a
block of blocks is expanded by plugging each node's block into its place. At a rule of `V₀'`
outside `V₀` the same map relates the pieces below a node. -/
def inlineOntoBlockEquiv (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (k : V₀') :
    (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k ≃ G.Block V₀ k :=
  (Derivation.derivationCongr
    (G₁ := (G.killedRegion V₀).inlineOnto V₀' (G.nonempty_killedRegion_block h hne'))
    (G₂ := (G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀})
    (fun R => G.killedRegionBlockEquiv h R) (G.inlineOnto_killedRegion_mult h hne') k).symm.trans
    ((G.killedRegion V₀).inlineOntoDerivationEquiv V₀'
      (G.nonempty_killedRegion_block h hne') k).symm

/-- The node labels of an expanded block of blocks are those of its node blocks. Here `V₀ ⊆ V₀'` and
`G` has a block at every rule of `V₀'`. -/
theorem nodeLabels_inlineOntoBlockEquiv (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) {k : V₀'}
    (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    (Derivation.nodeLabels (G := G.killedRegion V₀) (G.inlineOntoBlockEquiv h hne' k σ) :
        Multiset (Σ R, G.Production R)) =
      (Derivation.nodeLabels (G := (G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀})
        σ).bind fun x =>
          (Derivation.nodeLabels (G := G.killedRegion V₀') x.2 :
            Multiset (Σ R, G.Production R)) := by
  have hx : ∀ τ, ((G.killedRegion V₀).inlineOntoDerivationEquiv V₀'
      (G.nonempty_killedRegion_block h hne') k).symm τ =
        (G.killedRegion V₀).inlineOntoExpand V₀' (G.nonempty_killedRegion_block h hne') τ :=
    fun τ => by
      conv_rhs => rw [← Equiv.apply_symm_apply ((G.killedRegion V₀).inlineOntoDerivationEquiv V₀'
        (G.nonempty_killedRegion_block h hne') k) τ]
      exact (inlineOntoExpand_inlineOntoDerivationEquiv _ _ _).symm
  rw [inlineOntoBlockEquiv, Equiv.trans_apply, hx, nodeLabels_inlineOntoExpand]
  erw [Derivation.nodeLabels_mapProduction]
  rw [Multiset.bind_map]
  exact congrArg _ (funext fun x => G.nodeLabels_killedRegionBlockEquiv_symm h x.2)

/-! ### The carried quantities -/

/-- **The block law is carried**: under every row function `Q`, the block law at `V₀` of an expanded
block of blocks is the block law at `V₀''` of the grammar inlined onto `V₀'`, at the block law
`Q^{V₀'}`. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`, and `G` has a block at
every rule of `V₀'`. -/
theorem blockLaw_inlineOntoBlockEquiv (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (Q : ∀ R, G.Production R → ℝ≥0∞) {k : V₀'}
    (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    G.blockLaw Q V₀ k (G.inlineOntoBlockEquiv h hne' k σ) =
      (G.inlineOnto V₀' hne').blockLaw (fun R b => G.blockLaw Q V₀' R b) {k : V₀' | ↑k ∈ V₀} k
        σ := by
  simp only [blockLaw]
  rw [Derivation.derivMass_eq_prod_nodeLabels (G := G.killedRegion V₀),
    nodeLabels_inlineOntoBlockEquiv, Multiset.map_bind, Multiset.prod_bind,
    Derivation.derivMass_eq_prod_nodeLabels
      (G := (G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀})]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  exact (Derivation.derivMass_eq_prod_nodeLabels (G := G.killedRegion V₀') Q x.2).symm

/-- **The accumulated charge is carried**: at a rule of `V₀`, the accumulated charge of an expanded
block of blocks is the accumulated charge, under the inlined charge `Γ` of `G` at `V₀'`, of the
block of blocks. Here `V₀ ⊆ V₀'` and `G` has a block at every rule of `V₀'`. -/
theorem inlineOntoCharge_inlineOntoBlockEquiv (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (γ : ∀ R, G.Production R → ℝ≥0)
    (k : {k : V₀' | ↑k ∈ V₀}) (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    G.inlineOntoCharge γ V₀ ⟨k.1.1, by exact k.2⟩ (G.inlineOntoBlockEquiv h hne' k σ) =
      (G.inlineOnto V₀' hne').inlineOntoCharge (G.inlineOntoCharge γ V₀') {k : V₀' | ↑k ∈ V₀} k
        σ := by
  rw [← ENNReal.coe_inj, coe_inlineOntoCharge, coe_inlineOntoCharge,
    Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G.killedRegion V₀),
    nodeLabels_inlineOntoBlockEquiv, Multiset.map_bind, Multiset.sum_bind,
    Derivation.accumulatedCharge_eq_sum_nodeLabels
      (G := (G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀})]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [coe_inlineOntoCharge]
  exact (Derivation.accumulatedCharge_eq_sum_nodeLabels (G := G.killedRegion V₀') γ x.2).symm

/-- **The size is carried**: the number of nodes of an expanded block of blocks is the sum of the
sizes of its node blocks. Here `V₀ ⊆ V₀'` and `G` has a block at every rule of `V₀'`. -/
theorem nodeCount_inlineOntoBlockEquiv (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) {k : V₀'}
    (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    (Derivation.nodeCount (G.inlineOntoBlockEquiv h hne' k σ) : ℝ≥0∞) =
      Derivation.accumulatedCharge (G := (G.inlineOnto V₀' hne').killedRegion {k : V₀' | ↑k ∈ V₀})
        (fun _ b => (Derivation.nodeCount b : ℝ≥0)) σ := by
  rw [Derivation.nodeCount_eq_card_nodeLabels (G := G.killedRegion V₀),
    nodeLabels_inlineOntoBlockEquiv, Multiset.card_bind,
    Derivation.accumulatedCharge_eq_sum_nodeLabels, Nat.cast_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  simp [Derivation.nodeCount_eq_card_nodeLabels]

open Classical in
/-- **The reference multiset is carried**: the core-rule leaves at `V₀''` of a block of blocks are
the core-rule leaves at `V₀` of its expansion, rule by rule. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀`
among the rules of `V₀'`, and `G` has a block at every rule of `V₀'`. -/
theorem blockMult_inlineOntoBlockEquiv (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) {k : V₀'}
    (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    (G.inlineOnto V₀' hne').blockMult {k : V₀' | ↑k ∈ V₀} σ =
      (G.blockMult V₀ (G.inlineOntoBlockEquiv h hne' k σ)).subtypeDomain (· ∈ V₀') := by
  ext S
  have hev : ∀ {α : Type _} (m : Multiset α) (f : α → V →₀ ℕ) (T : V),
      (m.map f).sum T = (m.map fun a => f a T).sum := fun m f T => by
    rw [← Finsupp.applyAddHom_apply, map_multiset_sum, Multiset.map_map]
    rfl
  have hev' : ∀ {α : Type _} (m : Multiset α) (f : α → V₀' →₀ ℕ) (T : V₀'),
      (m.map f).sum T = (m.map fun a => f a T).sum := fun m f T => by
    rw [← Finsupp.applyAddHom_apply, map_multiset_sum, Multiset.map_map]
    rfl
  rw [Finsupp.subtypeDomain_apply, blockMult_eq_sum_nodeLabels, blockMult_eq_sum_nodeLabels,
    nodeLabels_inlineOntoBlockEquiv, Multiset.map_bind, Multiset.sum_bind, hev, hev']
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [Finsupp.filter_apply, inlineOnto_mult_apply, blockMult_eq_sum_nodeLabels, hev, hev]
  split_ifs with hS
  · refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
    simp only [Finsupp.filter_apply, if_pos S.2, if_pos (show (S : V) ∈ V₀ from hS)]
  · refine (Multiset.sum_eq_zero fun n hn => ?_).symm
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hn
    simp only [Finsupp.filter_apply, if_neg (show (S : V) ∉ V₀ from hS)]

/-! ### Consequences -/

/-- The grammar inlined onto `V₀'` has a block at every rule of `V₀''` where `G` has one at every
rule of `V₀`. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`, and `G` has a block
at every rule of `V₀'`. -/
theorem nonempty_inlineOnto_block (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (k : {k : V₀' | ↑k ∈ V₀}) :
    Nonempty ((G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :=
  (hne ⟨k.1.1, by exact k.2⟩).map (G.inlineOntoBlockEquiv h hne' k).symm

/-- **The twice-inlined grammar has the reference multisets of the once-inlined one.** Here
`V₀ ⊆ V₀'` and `G` has a block at every rule of `V₀'` and at every rule of `V₀`. -/
theorem inlineOnto_inlineOnto_mult_apply (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (k : {k : V₀' | ↑k ∈ V₀}) (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k)
    (S : {k : V₀' | ↑k ∈ V₀}) :
    ((G.inlineOnto V₀' hne').inlineOnto {k : V₀' | ↑k ∈ V₀}
        (G.nonempty_inlineOnto_block h hne' hne)).mult k σ S =
      (G.inlineOnto V₀ hne).mult ⟨k.1.1, by exact k.2⟩ (G.inlineOntoBlockEquiv h hne' k σ)
        ⟨S.1.1, by exact S.2⟩ := by
  rw [inlineOnto_mult_apply, inlineOnto_mult_apply, G.blockMult_inlineOntoBlockEquiv h hne',
    Finsupp.subtypeDomain_apply]

/-- **The row mass is carried**: at every rule of `V₀'`, the row mass at `V₀''` of the grammar
inlined onto `V₀'`, at the block law `Q^{V₀'}`, is the row mass of `G` at `V₀`; for every row
function `Q`. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`, and `G` has a block
at every rule of `V₀'`. -/
theorem rowMass_inlineOnto_blockLaw (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (Q : ∀ R, G.Production R → ℝ≥0∞) (k : V₀') :
    (G.inlineOnto V₀' hne').rowMass (fun R b => G.blockLaw Q V₀' R b) {k : V₀' | ↑k ∈ V₀} k =
      G.rowMass Q V₀ k := by
  rw [rowMass, rowMass, ← (G.inlineOntoBlockEquiv h hne' k).tsum_eq]
  exact tsum_congr fun σ => (G.blockLaw_inlineOntoBlockEquiv h hne' Q σ).symm

/-- **The unfinished mass is carried**: at every rule of `V₀'`, the unfinished mass at `V₀''` of the
grammar inlined onto `V₀'`, at the block law `Q^{V₀'}`, is the unfinished mass of `G` at `V₀`. Here
`V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`, and `G` has a block at every rule of
`V₀'`. -/
theorem unfinishedMass_inlineOnto_blockLaw (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (Q : ∀ R, G.Production R → ℝ≥0∞) (k : V₀') :
    (G.inlineOnto V₀' hne').unfinishedMass (fun R b => G.blockLaw Q V₀' R b) {k : V₀' | ↑k ∈ V₀}
      k = G.unfinishedMass Q V₀ k := by
  rw [unfinishedMass, unfinishedMass, G.rowMass_inlineOnto_blockLaw h hne']

/-- **The inlined law is carried**: where the row masses are one, the inlined law at `V₀''` of the
inlined law at `V₀'` gives a block of blocks the probability that the inlined law at `V₀` gives its
expansion. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`, and the row masses that
are one are those of a law at `V₀'` and at `V₀` and that of its inlined law at `V₀'`, read at
`V₀''`. -/
theorem inlinedLaw_rows_inlineOntoBlockEquiv (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (Q : G.ProperLaw) (hrm' : ∀ R : V₀', G.rowMass Q.rows V₀' R = 1)
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (hrm'' : ∀ R : {k : V₀' | ↑k ∈ V₀}, (G.inlineOnto V₀' hne').rowMass
      (G.inlinedLaw Q V₀' hne' hrm').rows {k : V₀' | ↑k ∈ V₀} R = 1)
    (k : {k : V₀' | ↑k ∈ V₀}) (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    ((G.inlineOnto V₀' hne').inlinedLaw (G.inlinedLaw Q V₀' hne' hrm') {k : V₀' | ↑k ∈ V₀}
        (G.nonempty_inlineOnto_block h hne' hne) hrm'').rows k σ =
      (G.inlinedLaw Q V₀ hne hrm).rows ⟨k.1.1, by exact k.2⟩ (G.inlineOntoBlockEquiv h hne' k σ) :=
  (G.blockLaw_inlineOntoBlockEquiv h hne' Q.rows σ).symm

/-- **The mean matrix is carried**: for every row function `Q`, and `V₀ ⊆ V₀′`, the mean matrix of
the grammar inlined onto `V₀′` and then onto `V₀`, at the twice-taken block law, is the mean matrix
of the grammar inlined onto `V₀` at the block law `Q^{V₀}`, rule for rule. -/
theorem meanMatrix_inlineOnto_inlineOnto (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (Q : ∀ R, G.Production R → ℝ≥0∞) (i j : {k : V₀' | ↑k ∈ V₀}) :
    ((G.inlineOnto V₀' hne').inlineOnto {k : V₀' | ↑k ∈ V₀}
        (G.nonempty_inlineOnto_block h hne' hne)).meanMatrix
        (fun R σ => (G.inlineOnto V₀' hne').blockLaw (fun R b => G.blockLaw Q V₀' R b)
          {k : V₀' | ↑k ∈ V₀} R σ) i j =
      (G.inlineOnto V₀ hne).meanMatrix (fun R b => G.blockLaw Q V₀ R b) ⟨i.1.1, by exact i.2⟩
        ⟨j.1.1, by exact j.2⟩ := by
  rw [meanMatrix_apply, meanMatrix_apply, ← (G.inlineOntoBlockEquiv h hne' i).tsum_eq]
  refine tsum_congr fun σ => ?_
  rw [G.inlineOnto_inlineOnto_mult_apply h hne' hne, G.blockLaw_inlineOntoBlockEquiv h hne']

/-! ### The reduced profile and the core rule's share scale -/

/-- **The reduced profile prices to the block law**: on the grammar inlined onto `V₀'`, at the
inlined charge and the vector `x` restricted to `V₀'`, the pricing output of the reduced profile
`sp_{V₀'}` is the block law of the pricing output `P_x`; at a positive charge and a vector finite
and nonzero on `V₀'`, for any shares `m`. -/
theorem pricingOutput_inlineOnto_reducedProfile (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) (m : ∀ R, G.Production R → ℝ≥0∞)
    {x : V → ℝ≥0∞} (hx0 : ∀ R ∈ V₀', x R ≠ 0) (hxt : ∀ R ∈ V₀', x R ≠ ⊤) (R : V₀')
    (b : G.Block V₀' R) :
    (G.inlineOnto V₀' hne').pricingOutput (G.inlineOntoCharge γ V₀') (G.reducedProfile γ m x V₀')
      (fun S => x S) R b = G.blockLaw (G.pricingOutput γ m x) V₀' R b := by
  have hc0 : (G.inlineOnto V₀' hne').prodCharge (G.inlineOntoCharge γ V₀') (fun S => x S) b ≠ 0 :=
    ne_of_gt ((ENNReal.coe_pos.mpr (hγ.inlineOntoCharge V₀' hne' R b)).trans_le le_self_add)
  have hct : (G.inlineOnto V₀' hne').prodCharge (G.inlineOntoCharge γ V₀') (fun S => x S) b ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hxt S S.2)⟩
  rw [pricingOutput, reducedProfile_eq_inlineOnto γ m x V₀' hne']
  rw [ENNReal.div_mul_cancel (hx0 R R.2) (hxt R R.2), ENNReal.mul_div_cancel_right hc0 hct]

/-- **The reduced profile is carried**: at a positive charge and a vector finite and nonzero on
`V₀'`, the reduced profile at `V₀''` of the grammar inlined onto `V₀'`, at the inlined charge, the
reduced profile `sp_{V₀'}` as its shares and the vector restricted to `V₀'`, is the reduced profile
of `G` at `V₀`, block for block. Here `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'`,
and `G` has a block at every rule of `V₀'`. -/
theorem reducedProfile_inlineOnto_reducedProfile (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞}
    (hx0 : ∀ R ∈ V₀', x R ≠ 0) (hxt : ∀ R ∈ V₀', x R ≠ ⊤) (k : {k : V₀' | ↑k ∈ V₀})
    (σ : (G.inlineOnto V₀' hne').Block {k : V₀' | ↑k ∈ V₀} k) :
    (G.inlineOnto V₀' hne').reducedProfile (G.inlineOntoCharge γ V₀')
        (G.reducedProfile γ m x V₀') (fun S => x S) {k : V₀' | ↑k ∈ V₀} k σ =
      G.reducedProfile γ m x V₀ ⟨k.1.1, by exact k.2⟩ (G.inlineOntoBlockEquiv h hne' k σ) := by
  have hP : (G.inlineOnto V₀' hne').pricingOutput (G.inlineOntoCharge γ V₀')
      (G.reducedProfile γ m x V₀') (fun S => x S) =
        fun (R : V₀') b => G.blockLaw (G.pricingOutput γ m x) V₀' R b :=
    funext fun R => funext fun b =>
      G.pricingOutput_inlineOnto_reducedProfile hne' hγ m hx0 hxt R b
  rw [reducedProfile, reducedProfile, hP, ← G.blockLaw_inlineOntoBlockEquiv h hne',
    ← G.inlineOntoCharge_inlineOntoBlockEquiv h hne', G.blockMult_inlineOntoBlockEquiv h hne']
  simp only [Finsupp.subtypeDomain_apply]
  congr 3
  refine tsum_subtype_eq_of_support_subset (s := V₀') (f := fun T =>
    (G.blockMult V₀ (G.inlineOntoBlockEquiv h hne' k σ) T : ℝ≥0∞) * x T) fun T hT => ?_
  by_contra hV
  exact hT (by
    beta_reduce
    rw [blockMult_apply_of_notMem V₀ (fun hT0 => hV (h hT0)), Nat.cast_zero, zero_mul])

/-- **The core rule's share scale is carried**: at a positive charge and a vector finite and nonzero
on `V₀'`, where `V₀ ⊆ V₀'`, `V₀''` is the set `V₀` among the rules of `V₀'` and `G` has a block at
every rule of `V₀'`, the core rule's share scale at `V₀''` of the grammar inlined onto `V₀'`, at the
inlined charge, the reduced profile `sp_{V₀'}` as its shares and the vector restricted to `V₀'`, is
that of `G` at `V₀`. -/
theorem coreShareScale_inlineOnto_reducedProfile (h : V₀ ⊆ V₀')
    (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R)) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞}
    (hx0 : ∀ R ∈ V₀', x R ≠ 0) (hxt : ∀ R ∈ V₀', x R ≠ ⊤) (k : {k : V₀' | ↑k ∈ V₀}) :
    (G.inlineOnto V₀' hne').coreShareScale (G.inlineOntoCharge γ V₀')
        (G.reducedProfile γ m x V₀') (fun S => x S) {k : V₀' | ↑k ∈ V₀} k =
      G.coreShareScale γ m x V₀ ⟨k.1.1, by exact k.2⟩ := by
  rw [coreShareScale, coreShareScale, ← (G.inlineOntoBlockEquiv h hne' k).tsum_eq]
  exact tsum_congr fun σ =>
    G.reducedProfile_inlineOnto_reducedProfile h hne' hγ m hx0 hxt k σ

end CountableSkeleton

end PricedGrammars

end
