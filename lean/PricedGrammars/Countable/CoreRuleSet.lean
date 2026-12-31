/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw

/-!
# The core rule set: the killed region, blocks, the grammar inlined onto a core rule set

A countable grammar is read at a finite set `V₀` of its rules, its *core rule set*, by cutting every
derivation at the nodes of those rules. The *killed region* is the skeleton with every reference
into `V₀` cut. A *block* at `R ∈ V₀` is a finite derivation of the killed region from `R`: the
root's production and, below it, every node of a rule outside `V₀` with its production; its
*core-rule leaves* are the cut references, counted by its reference multiset `c_blk(S)`. The
*grammar inlined onto `V₀`* has the rules `V₀` and, at `R`, one production per block at `R`, with
that reference multiset and the accumulated charge of the block as its charge. A law `Q` gives each
block the product of its rows over the block's nodes, `Q^{V₀}(blk|R)`; their total is the *row
mass*, and its complement the *unfinished mass*. Counting every core-rule reference by a factor
`s < 1` splits the unfinished mass into two parts, `em^fin` and `em^∞` (the block split).

## Main definitions

* `CountableSkeleton.IsCoreRuleSet` — a finite nonempty set of rules.
* `CountableSkeleton.killedRegion`, `CountableSkeleton.ProperLaw.toKilledRegion` — the skeleton
  with every reference into `V₀` cut, and a law read on it.
* `CountableSkeleton.Block`, `CountableSkeleton.blockMult` — blocks and their reference multisets.
* `CountableSkeleton.inlineOnto`, `CountableSkeleton.inlineOntoCharge` — the grammar inlined
  onto `V₀` and its charge, the accumulated charge of a block.
* `CountableSkeleton.blockLaw`, `CountableSkeleton.rowMass`, `CountableSkeleton.unfinishedMass`,
  `CountableSkeleton.inlinedLaw` — the block law `Q^{V₀}`, the row mass `rm_{V₀}`, the
  unfinished mass `em_{V₀} = 1 − rm_{V₀}`, and the inlined law: the block law as a law of the
  inlined grammar where the row mass is one.
* `CountableSkeleton.finiteLeafMass`, `CountableSkeleton.finiteLeafUnfinishedMass`,
  `CountableSkeleton.infiniteLeafUnfinishedMass`, `CountableSkeleton.HasOpenBlock` — the block
  split `em^fin`, `em^∞` and the open-block bit, through the tree system of the killed region.

## Main results

* `CountableSkeleton.rowMass_eq_extinctionVector` — the row mass is the tree total of the
  killed region at the same rows; no hypothesis.
* `CountableSkeleton.rowMass_le_one`, `CountableSkeleton.rowMass_add_unfinishedMass` — for a law,
  `rm_{V₀} ≤ 1` and `rm_{V₀} + em_{V₀} = 1` at every rule.
* `CountableSkeleton.IsProductive.killedRegion`, `CountableSkeleton.nonempty_block_of_isProductive`,
  `CountableSkeleton.Productive.nonempty_block` — a productive rule stays productive in the killed
  region and has a block; on a productive skeleton every rule has one (the hypothesis of
  `inlineOnto`).
* `CountableSkeleton.IsCoreRuleSet.finite` — a core rule set is a finite type, so the grammar
  inlined onto it has finitely many rules (each with countably many productions by construction).
* `CountableSkeleton.coe_inlineOntoCharge` — the charge of a block is its accumulated charge
  `Σ_u γ(p_u)`.
* `CountableSkeleton.inlinedLaw_rows` — the rows of the inlined law are `Q^{V₀}`.
* `CountableSkeleton.IsPositiveCharge.inlineOntoCharge` — at a positive charge the inlined
  grammar's charge is positive.
* `CountableSkeleton.rowMass_le_finiteLeafMass`, `CountableSkeleton.finiteLeafMass_le_one`,
  `CountableSkeleton.rowMass_add_finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass`,
  `CountableSkeleton.finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass` — for a law,
  `rm ≤ finiteLeafMass ≤ 1`, `rm + em^fin + em^∞ = 1` and `em^fin + em^∞ = em`.

## Modeling decisions

* **Blocks are derivations of the killed region.** `Block V₀ R` is
  `(G.killedRegion V₀).Derivation R`: a node at a rule outside `V₀` is expanded, a reference into
  `V₀` below the root is a cut leaf. So blocks are countable, their mass is `derivMass` of the
  killed region, and their accumulated charge and size are `Derivation.accumulatedCharge` and
  `Derivation.nodeCount` of the killed region. The one-node case (a production whose references
  all lie in `V₀`) is the derivation with one node. At a rule outside `V₀` the same type holds the
  finite pieces of the killed region below a node.
* **Cut references are counted, not stored.** `blockMult` counts the `S`-leaves (`S ∈ V₀`) over
  the block's nodes, multiplicity counted; the order of the leaves is not recorded, as the reference
  multisets of a countable skeleton record none.
* **The inlined grammar needs a block at every core rule.** Every rule of a countable
  skeleton has a production, so `inlineOnto` takes that hypothesis; a productive rule has a block
  (`nonempty_block_of_isProductive`).
* **Any set of rules.** The objects are defined at every set `V₀`; finiteness and nonemptiness
  (`IsCoreRuleSet`) enter only where a statement reads them (`IsCoreRuleSet.finite`).
* **Masses in `[0, ∞]`.** The block law is defined at every row function; the unfinished mass is
  the truncated complement `1 − rm`, and `rm + em = 1` is a lemma for a law (where `rm ≤ 1`).
* **The block split without infinite trees.** `finiteLeafMass Q V₀ R` is the supremum over
  `s < 1` of the decreasing limit `⨅ n` of the iterates from `1` of the killed region's tree
  system at the table `Q(p|T)·s^{c_p(V₀)}` (a factor `s` per core-rule reference). What is
  proved is `rm ≤ finiteLeafMass ≤ 1` for a law; its reading as the mass of the pieces with
  finitely many core-rule leaves (an event of an infinite piece) is not a declaration. Then
  `em^fin := finiteLeafMass − rm` and `em^∞ := 1 − finiteLeafMass`, truncated, with the sums as
  lemmas for a law.
* **The accumulated charge in `ℝ≥0`.** A block is finite, so its accumulated charge is finite and is
  the charge `inlineOntoCharge` of the inlined grammar (`coe_inlineOntoCharge`).

## Scope

Only finite blocks are built; no law on infinite derivations is read. The unfinished mass and the
block split are defined through sums over finite derivations and the tree system, not as events of
infinite pieces, and nothing identifies them with such events. The
correspondence between derivations and derivations of the inlined grammar is not proved here, and
no mean or charge of the inlined grammar is related to those of the skeleton.

## Tags

countable skeleton, core rule set, block, killed region, inlining, row mass, unfinished mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A **core rule set**: a finite nonempty set of rules. -/
def IsCoreRuleSet (V₀ : Set V) : Prop := V₀.Finite ∧ V₀.Nonempty

open Classical in
/-- **The killed region** at a set `V₀` of rules: the same rules and productions, with every
reference into `V₀` cut from every production. The rules of `V₀` stay as rules (their productions
with the references into `V₀` cut), so that a block is rooted at one. -/
abbrev killedRegion (V₀ : Set V) : CountableSkeleton V where
  Production := G.Production
  countable := G.countable
  nonempty := G.nonempty
  mult R p := (G.mult R p).filter (· ∉ V₀)

/-- A **block** at `R` for the set `V₀`: a finite derivation of the killed region from `R`. In a
block the root carries a production of `R`; every reference of a node to a rule outside `V₀` is
expanded into a node of that rule with its production; every reference into `V₀` is cut and is a
core-rule leaf; there are finitely many nodes. A production of `R` whose references all lie in `V₀`
is the one-node block. At a rule outside `V₀` the same type holds the finite pieces of the killed
region below a node. -/
abbrev Block (V₀ : Set V) (R : V) : Type _ := (G.killedRegion V₀).Derivation R

open Classical in
/-- **The reference multiset of a block** `c_blk(S)`: the number of its core-rule leaves at `S ∈
V₀`, over all its nodes, multiplicity counted. -/
def blockMult (V₀ : Set V) : ∀ {R : V}, G.Block V₀ R → V →₀ ℕ
  | _, .node p ch => (G.mult _ p).filter (· ∈ V₀) +
      ∑ S ∈ ((G.killedRegion V₀).mult _ p).support, ∑ i, blockMult V₀ (ch S i)

/-- **The grammar inlined onto `V₀`**: the rules `V₀`, at `R` one production per block at `R`,
with the block's reference multiset. It needs a block at every rule of `V₀`. -/
abbrev inlineOnto (V₀ : Set V) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) :
    CountableSkeleton V₀ where
  Production R := G.Block V₀ R
  countable _ := inferInstance
  nonempty := hne
  mult _ blk := (G.blockMult V₀ blk).subtypeDomain (· ∈ V₀)

/-- **The charge of the inlined grammar**: a block's accumulated charge `Γ(blk) = Σ_u γ(p_u)` over
its nodes. -/
def inlineOntoCharge (γ : ∀ R, G.Production R → ℝ≥0) (V₀ : Set V) :
    ∀ R : V₀, G.Block V₀ R → ℝ≥0 :=
  fun _ blk => (Derivation.accumulatedCharge (G := G.killedRegion V₀) γ blk).toNNReal

/-- **The block law** `Q^{V₀}(blk|R) = Π_{u ∈ blk} Q(p_u|R_u)` of a row function `Q`: the mass of
the block as a derivation of the killed region. -/
def blockLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) : ∀ R, G.Block V₀ R → ℝ≥0∞ :=
  fun _ blk => (G.killedRegion V₀).derivMass Q blk

/-- **The row mass** `rm_{V₀}(R) = Σ_blk Q^{V₀}(blk|R)` of a row function at `V₀`. -/
def rowMass (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) : ℝ≥0∞ :=
  ∑' blk : G.Block V₀ R, G.blockLaw Q V₀ R blk

/-- **The unfinished mass** `em_{V₀}(R) = 1 − rm_{V₀}(R)`: for a law, the mass not carried by the
finite blocks at `R`. The difference is truncated: it is `0` where `rm_{V₀}(R) ≥ 1`. -/
def unfinishedMass (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) : ℝ≥0∞ :=
  1 - G.rowMass Q V₀ R

variable {G}

/-- A law read on the killed region: the same rows. -/
def ProperLaw.toKilledRegion (Q : G.ProperLaw) (V₀ : Set V) : (G.killedRegion V₀).ProperLaw :=
  ⟨Q.productionLaw⟩

/-- The rows of a law read on the killed region are its rows. -/
@[simp]
theorem ProperLaw.toKilledRegion_rows (Q : G.ProperLaw) (V₀ : Set V) :
    (Q.toKilledRegion V₀).rows = Q.rows := rfl

open Classical in
/-- The reference multisets of the killed region are the reference multisets with the references
into `V₀` cut. -/
theorem killedRegion_mult_apply (V₀ : Set V) (R : V) (p : G.Production R) (S : V) :
    (G.killedRegion V₀).mult R p S = if S ∈ V₀ then 0 else G.mult R p S := by
  by_cases hS : S ∈ V₀
  · rw [if_pos hS]
    exact Finsupp.filter_apply_neg _ _ (not_not.mpr hS)
  · rw [if_neg hS]
    exact Finsupp.filter_apply_pos _ _ hS

open Classical in
/-- Unfolding the reference multiset of a block at its root. -/
theorem blockMult_node (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) :
    G.blockMult V₀ (.node p ch) = (G.mult R p).filter (· ∈ V₀) +
      ∑ T ∈ ((G.killedRegion V₀).mult R p).support, ∑ i, G.blockMult V₀ (ch T i) := rfl

open Classical in
/-- Unfolding the reference multiset of a block at its root, at one rule. -/
theorem blockMult_node_apply (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) (S : V) :
    G.blockMult V₀ (.node p ch) S = (if S ∈ V₀ then G.mult R p S else 0) +
      ∑ T ∈ ((G.killedRegion V₀).mult R p).support, ∑ i, G.blockMult V₀ (ch T i) S := by
  rw [blockMult_node, Finsupp.add_apply, Finsupp.filter_apply]
  simp only [Finsupp.finsetSum_apply]

/-- Unfolding the inlined grammar's reference multisets. -/
@[simp]
theorem inlineOnto_mult_apply (V₀ : Set V) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀)
    (blk : G.Block V₀ R) (S : V₀) : (G.inlineOnto V₀ hne).mult R blk S = G.blockMult V₀ blk S :=
  rfl

/-- **The charge of a block is its accumulated charge** `Σ_u γ(p_u)`. -/
@[simp]
theorem coe_inlineOntoCharge (γ : ∀ R, G.Production R → ℝ≥0) (V₀ : Set V) (R : V₀)
    (blk : G.Block V₀ R) :
    (G.inlineOntoCharge γ V₀ R blk : ℝ≥0∞) =
      Derivation.accumulatedCharge (G := G.killedRegion V₀) γ blk :=
  ENNReal.coe_toNNReal (Derivation.accumulatedCharge_ne_top _ blk)

/-- **The row mass is the tree total of the killed region** at the same rows. -/
theorem rowMass_eq_extinctionVector (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) :
    G.rowMass Q V₀ = (G.killedRegion V₀).extinctionVector Q :=
  funext fun R => tsum_derivMass (G := G.killedRegion V₀) Q R

/-- **For a law the row mass is at most one.** -/
theorem rowMass_le_one (Q : G.ProperLaw) (V₀ : Set V) (R : V) : G.rowMass Q.rows V₀ R ≤ 1 :=
  tsum_derivMass_le_one (Q.toKilledRegion V₀) R

/-- **For a law, row mass and unfinished mass add to one.** -/
theorem rowMass_add_unfinishedMass (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    G.rowMass Q.rows V₀ R + G.unfinishedMass Q.rows V₀ R = 1 :=
  add_tsub_cancel_of_le (rowMass_le_one Q V₀ R)

/-- **The inlined law**: the block law read as a law of the inlined grammar, where the row mass is
one at every core rule; its row at `R` is `Q^{V₀}(·|R)`. -/
def inlinedLaw (Q : G.ProperLaw) (V₀ : Set V) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1) : (G.inlineOnto V₀ hne).ProperLaw :=
  ⟨fun R => (G.killedRegion V₀).derivPMF Q.rows
    ((congrFun (rowMass_eq_extinctionVector Q.rows V₀) R).symm.trans (hrm R))⟩

/-- The rows of the inlined law are the block law. -/
theorem inlinedLaw_rows (Q : G.ProperLaw) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (R : V₀) (blk : G.Block V₀ R) :
    (G.inlinedLaw Q V₀ hne hrm).rows R blk = G.blockLaw Q.rows V₀ R blk := rfl

/-- **A productive rule stays productive in the killed region**: cutting references only removes
requirements. -/
theorem IsProductive.killedRegion (V₀ : Set V) {R : V} (h : G.IsProductive R) :
    (G.killedRegion V₀).IsProductive R := by
  induction h with
  | @step R p _ ih =>
    refine .step (G := G.killedRegion V₀) p fun S hS => ih S ?_
    classical
    rw [killedRegion_mult_apply] at hS
    by_cases hV : S ∈ V₀
    · exact absurd (if_pos hV) hS
    · rwa [if_neg hV] at hS

/-- **A productive rule has a block.** -/
theorem nonempty_block_of_isProductive (V₀ : Set V) {R : V} (h : G.IsProductive R) :
    Nonempty (G.Block V₀ R) :=
  (G.killedRegion V₀).nonempty_derivation_of_isProductive (h.killedRegion V₀)

/-- On a productive skeleton every rule of every set `V₀` has a block. -/
theorem Productive.nonempty_block (hG : G.Productive) (V₀ : Set V) (R : V₀) :
    Nonempty (G.Block V₀ R) :=
  nonempty_block_of_isProductive V₀ (hG R)

/-- **A core rule set is finite**: the grammar inlined onto it therefore has finitely many rules,
each with countably many productions. -/
theorem IsCoreRuleSet.finite {V₀ : Set V} (h : IsCoreRuleSet V₀) : Finite V₀ :=
  h.1.to_subtype

/-- A core rule set is nonempty. -/
theorem IsCoreRuleSet.nonempty {V₀ : Set V} (h : IsCoreRuleSet V₀) : Nonempty V₀ :=
  h.2.to_subtype

/-- A block has no core-rule leaf at a rule outside `V₀`. -/
theorem blockMult_apply_of_notMem (V₀ : Set V) {S : V} (hS : S ∉ V₀) {R : V}
    (blk : G.Block V₀ R) : G.blockMult V₀ blk S = 0 := by
  classical
  induction blk with
  | node p ch ih =>
    rw [blockMult_node_apply, if_neg hS]
    simp [ih]

/-- **The accumulated charge of a block is at least its root production's charge.** -/
theorem le_inlineOntoCharge (γ : ∀ R, G.Production R → ℝ≥0) (V₀ : Set V) (R : V₀)
    (p : G.Production R) (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) :
    γ R p ≤ G.inlineOntoCharge γ V₀ R (.node p ch) := by
  rw [← ENNReal.coe_le_coe, coe_inlineOntoCharge, Derivation.accumulatedCharge_node]
  exact le_self_add

/-- **At a positive charge the inlined grammar's charge is positive.** -/
theorem IsPositiveCharge.inlineOntoCharge {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (V₀ : Set V) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) :
    (G.inlineOnto V₀ hne).IsPositiveCharge (G.inlineOntoCharge γ V₀) := by
  intro R blk
  cases blk with
  | node p ch => exact (hγ R p).trans_le (le_inlineOntoCharge γ V₀ R p ch)

/-! ### The block split -/

variable (G) in
open Classical in
/-- **The finite-leaf mass** at `R`: the supremum over `s < 1` of the decreasing limit of the
iterates from `1` of the killed region's tree system at the table `Q(p|T)·s^{c_p(V₀)}`, a factor
`s` per core-rule reference. For a law it lies between the row mass and one
(`rowMass_le_finiteLeafMass`, `finiteLeafMass_le_one`). -/
def finiteLeafMass (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) : ℝ≥0∞ :=
  ⨆ s : Set.Iio (1 : ℝ≥0∞), ⨅ n : ℕ,
    ((G.killedRegion V₀).generatingMap
      (fun T p => Q T p * (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 R

variable (G) in
/-- **The finite-leaf unfinished mass** `em^fin_{V₀}(R) := finiteLeafMass − rm_{V₀}(R)`
(truncated). -/
def finiteLeafUnfinishedMass (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) : ℝ≥0∞ :=
  G.finiteLeafMass Q V₀ R - G.rowMass Q V₀ R

variable (G) in
/-- **The infinite-leaf unfinished mass** `em^∞_{V₀}(R) := 1 − finiteLeafMass` (truncated). -/
def infiniteLeafUnfinishedMass (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) :
    ℝ≥0∞ :=
  1 - G.finiteLeafMass Q V₀ R

variable (G) in
/-- **The open-block bit**: some rule of `V₀` has a nonzero finite-leaf unfinished mass. -/
def HasOpenBlock (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) : Prop :=
  ∃ R ∈ V₀, G.finiteLeafUnfinishedMass Q V₀ R ≠ 0

/-- The finite-leaf mass is at most one, for every row function. -/
theorem finiteLeafMass_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V) :
    G.finiteLeafMass Q V₀ R ≤ 1 :=
  iSup_le fun _ => (iInf_le _ 0).trans_eq rfl

open Classical in
/-- A factor `s` per core-rule reference gives a block the factor `s` to the number of its
core-rule leaves. -/
theorem blockLaw_mul_pow (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (s : ℝ≥0∞) {R : V}
    (blk : G.Block V₀ R) :
    G.blockLaw (fun T p => Q T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) V₀ R blk =
      G.blockLaw Q V₀ R blk * s ^ (G.blockMult V₀ blk).degree := by
  induction blk with
  | node p ch ih =>
    simp only [blockLaw] at ih ⊢
    rw [derivMass_node, derivMass_node, blockMult_node, map_add, map_sum]
    simp_rw [map_sum, ih, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
    ring

open Classical in
/-- For a law and `s ≤ 1`, the tree total of the table with a factor `s` per core-rule
reference lies below every iterate from `1` of its tree system. -/
theorem extinctionVector_le_iterate_one (Q : G.ProperLaw) (V₀ : Set V) {s : ℝ≥0∞} (hs : s ≤ 1)
    (n : ℕ) :
    (G.killedRegion V₀).extinctionVector
        (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) ≤
      ((G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 := by
  set f := (G.killedRegion V₀).generatingMap
    (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree)
  have h1 : f 1 ≤ 1 := fun R => by
    simp only [f, generatingMap_apply, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one,
      mul_one]
    exact (ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (pow_le_one₀ zero_le hs)).trans
      (Q.tsum_rows R).le
  have hle : (G.killedRegion V₀).extinctionVector _ ≤ 1 :=
    extinctionVector_le_of_generatingMap_le h1
  rw [← Function.iterate_fixed (generatingMap_extinctionVector _) n]
  exact f.monotone.iterate n hle

/-- **For a law the row mass is at most the finite-leaf mass.** -/
theorem rowMass_le_finiteLeafMass (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    G.rowMass Q.rows V₀ R ≤ G.finiteLeafMass Q.rows V₀ R := by
  classical
  rw [rowMass, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set M := F.sup fun blk => (G.blockMult V₀ blk).degree
  have : Nonempty (Set.Iio (1 : ℝ≥0∞)) := ⟨⟨0, Set.mem_Iio.mpr zero_lt_one⟩⟩
  have hIio : ⨆ s : Set.Iio (1 : ℝ≥0∞), (s : ℝ≥0∞) = 1 :=
    le_antisymm (iSup_le fun s => s.2.le) (le_of_forall_lt fun a ha => by
      obtain ⟨b, hab, hb⟩ := exists_between ha
      exact hab.trans_le (le_iSup (fun s : Set.Iio (1 : ℝ≥0∞) => (s : ℝ≥0∞)) ⟨b, hb⟩))
  have hsup : (⨆ s : Set.Iio (1 : ℝ≥0∞), (s : ℝ≥0∞) ^ M) = 1 := by
    rw [← ENNReal.iSup_pow, hIio, one_pow]
  calc ∑ blk ∈ F, G.blockLaw Q.rows V₀ R blk
      = (⨆ s : Set.Iio (1 : ℝ≥0∞), (s : ℝ≥0∞) ^ M) * ∑ blk ∈ F, G.blockLaw Q.rows V₀ R blk := by
        rw [hsup, one_mul]
    _ = ⨆ s : Set.Iio (1 : ℝ≥0∞), (s : ℝ≥0∞) ^ M * ∑ blk ∈ F, G.blockLaw Q.rows V₀ R blk :=
        ENNReal.iSup_mul _ _
    _ ≤ G.finiteLeafMass Q.rows V₀ R := iSup_mono fun s => le_iInf fun n => by
        have hs : (s : ℝ≥0∞) ≤ 1 := s.2.le
        calc (s : ℝ≥0∞) ^ M * ∑ blk ∈ F, G.blockLaw Q.rows V₀ R blk
            ≤ ∑ blk ∈ F, G.blockLaw Q.rows V₀ R blk * (s : ℝ≥0∞) ^ (G.blockMult V₀ blk).degree := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun blk hblk => ?_
              rw [mul_comm]
              exact mul_le_mul_right (pow_le_pow_of_le_one zero_le hs
                (Finset.le_sup (f := fun blk => (G.blockMult V₀ blk).degree) hblk)) _
          _ = ∑ blk ∈ F, G.blockLaw (fun T p => Q.rows T p *
                (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree) V₀ R blk := by
              simp_rw [blockLaw_mul_pow]
          _ ≤ G.rowMass (fun T p => Q.rows T p *
                (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree) V₀ R :=
              ENNReal.sum_le_tsum F
          _ ≤ _ := by
              rw [rowMass_eq_extinctionVector]
              exact extinctionVector_le_iterate_one Q V₀ hs n R

/-- **For a law, the row mass and the two unfinished masses add to one.** -/
theorem rowMass_add_finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass (Q : G.ProperLaw)
    (V₀ : Set V) (R : V) :
    G.rowMass Q.rows V₀ R + G.finiteLeafUnfinishedMass Q.rows V₀ R +
      G.infiniteLeafUnfinishedMass Q.rows V₀ R = 1 := by
  rw [finiteLeafUnfinishedMass, infiniteLeafUnfinishedMass,
    add_tsub_cancel_of_le (rowMass_le_finiteLeafMass Q V₀ R),
    add_tsub_cancel_of_le (finiteLeafMass_le_one _ V₀ R)]

/-- **For a law, the two unfinished masses add to the unfinished mass.** -/
theorem finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass (Q : G.ProperLaw) (V₀ : Set V)
    (R : V) :
    G.finiteLeafUnfinishedMass Q.rows V₀ R + G.infiniteLeafUnfinishedMass Q.rows V₀ R =
      G.unfinishedMass Q.rows V₀ R := by
  rw [finiteLeafUnfinishedMass, infiniteLeafUnfinishedMass, unfinishedMass, add_comm]
  exact tsub_add_tsub_cancel (finiteLeafMass_le_one _ V₀ R) (rowMass_le_finiteLeafMass Q V₀ R)

end CountableSkeleton

end PricedGrammars

end
