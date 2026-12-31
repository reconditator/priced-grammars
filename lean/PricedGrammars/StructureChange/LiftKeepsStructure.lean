/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.StructureChange.LiftCharge

/-!
# What a block lift keeps: shape and the unfold

Lifting a finite set `ℬ` of blocks of a skeleton `G` adds, at the root rule of every block, one
production referencing the block's holes. This file proves what the lifted skeleton `G[ℬ]` keeps.

* **Shape.** Every component keeps its kind: acyclic stays acyclic, linear stays linear,
  branching stays branching. The linear case is the one with content: in a component where every
  production keeps at most one occurrence inside the component, a fragment rooted in the component
  has at most one hole inside the component (its in-component nodes form a path), so the production
  of a block keeps at most one occurrence too.
* **The unfold.** The block-free embedding is a section of the unfold, and a block-free
  derivation is the embedding of its unfold. Hence the unfold is onto, restricts to a bijection
  from the block-free derivations onto all derivations of `G`, and identifies every derivation
  using a lifted production with another derivation (the embedding of their common unfold).

Two witness skeletons (`R → ⟨R⟩ | a` and `R → ⟨R⟩⟨R⟩ | a`) show that a lift can change the
in-component shape: a second stay, and a stay of multiplicity four.

## Main definitions

* `BlockLift.stayWitness`, `BlockLift.branchWitness` — the skeletons `R → ⟨R⟩ | a` and
  `R → ⟨R⟩⟨R⟩ | a`; `BlockLift.stayBlock`, `BlockLift.branchBlock` — a block of order two, resp.
  three, of each; `BlockLift.stayDeriv`, `BlockLift.branchDeriv` — a derivation it occurs in.

## Main results

* `BlockLift.sum_frontierMult_component_le_one` — a fragment rooted in a component of stay
  multiplicity at
  most one has at most one hole in the component.
* `BlockLift.isAcyclicComponent_liftGraph_iff`, `BlockLift.isLinearComponent_liftGraph_iff`,
  `BlockLift.isBranchingComponent_liftGraph_iff` — the lift keeps the shape of every component.
* `BlockLift.embed_unfold_of_isBlockFree`, `BlockLift.unfold_surjective`,
  `BlockLift.unfold_bijOn_blockFree`, `BlockLift.exists_ne_unfold_eq` — the unfold and its
  block-free section.
* `BlockLift.stayWitness_theory`, `BlockLift.branchWitness_theory` — the two witnesses.

## Modeling decisions

* Components, reach and shape are those of `Condensation` (`component`, `ReachByStep`,
  `IsAcyclicComponent`,
  `IsLinearComponent`, `IsBranchingComponent`).
* No charge, share vector or probability is read or edited by the statements listed above.

## Scope

The shape statements need no admissibility and no occurrence of the blocks in derivations.
Nothing here is stated about chain coarsenings or about the charge of a lifted production. The
witnesses are single-rule skeletons and prove nothing beyond the two shapes they exhibit.

## Tags

witness, lift, block, shape, linear component, unfold, section
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-! ### Stay multiplicities in the lift -/

/-- An inherited production keeps its stay multiplicity in the lifted skeleton. -/
theorem stayMult_liftGraph_inl {R : V} (p : G.Production R) :
    Condensation.stayMult (liftGraph G ℬ) R (.inl p) = Condensation.stayMult G R p := by
  unfold Condensation.stayMult
  rw [component_liftGraph]
  rfl

/-- The stay multiplicity of the production of a block is the number of the block's holes in the
component of its root rule. -/
theorem stayMult_liftGraph_inr {R : V} (β : blocksAt G ℬ R) :
    Condensation.stayMult (liftGraph G ℬ) R (.inr β) =
      ∑ T ∈ Condensation.component G R, β.1.frontierMult T := by
  unfold Condensation.stayMult
  rw [component_liftGraph]
  rfl

/-- **A fragment rooted in a component of stay multiplicity at most one has at most one hole in the
component**: when every production of every rule of the component of `C` keeps at most one
occurrence in the component, the in-component nodes of a fragment rooted in the component form a
path, ending in at most one in-component hole. -/
theorem sum_frontierMult_component_le_one {C : V}
    (hlin : ∀ S ∈ Condensation.component G C, ∀ p : G.Production S, Condensation.stayMult G S p ≤ 1)
        :
    ∀ {R : V} (β : Fragment G R), R ∈ Condensation.component G C →
      ∑ T ∈ Condensation.component G C, β.frontierMult T ≤ 1 := by
  intro R β
  induction β with
  | hole R =>
    intro hR
    simp only [Fragment.frontierMult_hole]
    rw [Finset.sum_ite_eq]
    simp [hR]
  | node p ch ih =>
    rename_i R
    intro hR
    simp only [Fragment.frontierMult_node]
    rw [Finset.sum_comm]
    have hswap : ∀ U, ∑ T ∈ Condensation.component G C, ∑ i, (ch U i).frontierMult T =
        ∑ i, ∑ T ∈ Condensation.component G C, (ch U i).frontierMult T := fun U => Finset.sum_comm
    simp_rw [hswap]
    have hout : ∀ U, U ∉ Condensation.component G C → ∀ i : Fin (G.mult R p U),
        ∑ T ∈ Condensation.component G C, (ch U i).frontierMult T = 0 := by
      intro U hU i
      refine Finset.sum_eq_zero fun T hT => ?_
      by_contra hne
      have hrefs : Condensation.Refs G R U := ⟨p, i.pos.ne'⟩
      rcases reach_of_frontierMult G (ch U i) hne with ⟨-, rfl⟩ | hreach
      · exact hU hT
      · exact hU (Condensation.mem_component_of_reach_of_reach G hR hT
          (Relation.TransGen.single hrefs) hreach)
    have hle : ∀ U, ∑ i, ∑ T ∈ Condensation.component G C, (ch U i).frontierMult T ≤
        if U ∈ Condensation.component G C then G.mult R p U else 0 := by
      intro U
      split_ifs with hU
      · calc ∑ i, ∑ T ∈ Condensation.component G C, (ch U i).frontierMult T
            ≤ ∑ _i : Fin (G.mult R p U), 1 := Finset.sum_le_sum fun i _ => ih U i hU
          _ = G.mult R p U := by simp
      · exact le_of_eq (Finset.sum_eq_zero fun i _ => hout U hU i)
    calc ∑ U, ∑ i, ∑ T ∈ Condensation.component G C, (ch U i).frontierMult T
        ≤ ∑ U, if U ∈ Condensation.component G C then G.mult R p U else 0 := Finset.sum_le_sum
          fun U _ => hle U
      _ = Condensation.stayMult G R p := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Condensation.stayMult,
            Condensation.component_eq_of_mem G hR]
      _ ≤ 1 := hlin R hR p

/-! ### The lift keeps the shape of every component -/

/-- **The lift keeps acyclic components acyclic** (and adds no acyclic component): a component is
acyclic exactly when its rule does not reach itself, and the lift adds no reachability. -/
theorem isAcyclicComponent_liftGraph_iff (R : V) :
    Condensation.IsAcyclicComponent (liftGraph G ℬ) R ↔ Condensation.IsAcyclicComponent G R := by
  have h1 := Condensation.isAcyclicComponent_iff_not_reach_self (liftGraph G ℬ) R
  have h2 := Condensation.isAcyclicComponent_iff_not_reach_self G R
  rw [h1, h2, reach_liftGraph_iff]

/-- **The lift keeps linear components linear** (and adds no linear component): an inherited
production keeps its stay multiplicity, and the production of a block rooted in a linear component
keeps at most one occurrence in the component. -/
theorem isLinearComponent_liftGraph_iff (R : V) :
    Condensation.IsLinearComponent (liftGraph G ℬ) R ↔ Condensation.IsLinearComponent G R := by
  unfold Condensation.IsLinearComponent
  rw [isAcyclicComponent_liftGraph_iff, component_liftGraph]
  refine and_congr_right fun _ => ⟨fun h S hS p => ?_, fun h S hS e => ?_⟩
  · rw [← stayMult_liftGraph_inl G ℬ p]
    exact h S hS (.inl p)
  · cases e with
    | inl p =>
      rw [stayMult_liftGraph_inl]
      exact h S hS p
    | inr β =>
      rw [stayMult_liftGraph_inr, Condensation.component_eq_of_mem G hS]
      exact sum_frontierMult_component_le_one G h β.1 hS

/-- **The lift keeps branching components branching** (and adds no branching component): a
production of a block keeping two occurrences in a component forces an inherited production doing
so. -/
theorem isBranchingComponent_liftGraph_iff (R : V) :
    Condensation.IsBranchingComponent (liftGraph G ℬ) R ↔ Condensation.IsBranchingComponent G R
        := by
  unfold Condensation.IsBranchingComponent
  rw [component_liftGraph]
  constructor
  · rintro ⟨S, hS, e, he⟩
    cases e with
    | inl p =>
      rw [stayMult_liftGraph_inl] at he
      exact ⟨S, hS, p, he⟩
    | inr β =>
      by_contra hG
      simp only [not_exists, not_and, not_le] at hG
      have hlin : ∀ S ∈ Condensation.component G R, ∀ p : G.Production S, Condensation.stayMult G S
          p ≤ 1
          :=
        fun S hS p => Nat.le_of_lt_succ (hG S hS p)
      rw [stayMult_liftGraph_inr, Condensation.component_eq_of_mem G hS] at he
      have := sum_frontierMult_component_le_one G hlin β.1 hS
      omega
  · rintro ⟨S, hS, p, hp⟩
    exact ⟨S, hS, .inl p, by rw [stayMult_liftGraph_inl]; exact hp⟩

/-! ### The unfold and its block-free section -/

/-- The embedding of a derivation is block-free. -/
theorem isBlockFree_embed : ∀ {R : V} (τ : G.Derivation R), IsBlockFree G ℬ (embed G ℬ τ) := by
  intro R τ
  induction τ with
  | node p ch ih =>
    exact ih

/-- **A block-free derivation is the embedding of its unfold.** -/
theorem embed_unfold_of_isBlockFree :
    ∀ {R : V} (τ' : (liftGraph G ℬ).Derivation R), IsBlockFree G ℬ τ' →
      embed G ℬ (unfold G ℬ τ') = τ' := by
  intro R τ'
  induction τ' with
  | node e ch ih =>
    cases e with
    | inl p =>
      intro hb
      exact congrArg (Derivation.node (Sum.inl p))
        (funext fun S => funext fun i => ih S i (hb S i))
    | inr β => exact fun hb => absurd hb (not_isBlockFree_inr G ℬ β ch)

/-- **The unfold is onto** the derivations of `G`, at every rule. -/
theorem unfold_surjective (R : V) :
    Function.Surjective fun τ' : (liftGraph G ℬ).Derivation R => unfold G ℬ τ' :=
  fun τ => ⟨embed G ℬ τ, unfold_embed G ℬ τ⟩

/-- **The unfold is a bijection from the block-free derivations onto all derivations of `G`.** -/
theorem unfold_bijOn_blockFree (R : V) :
    Set.BijOn (fun τ' : (liftGraph G ℬ).Derivation R => unfold G ℬ τ')
      {τ' | IsBlockFree G ℬ τ'} Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, fun a ha b hb hab => ?_, fun τ _ =>
    ⟨embed G ℬ τ, isBlockFree_embed G ℬ τ, unfold_embed G ℬ τ⟩⟩
  rw [← embed_unfold_of_isBlockFree G ℬ a ha, ← embed_unfold_of_isBlockFree G ℬ b hb]
  exact congrArg (embed G ℬ) hab

/-- **The unfold is many-to-one on derivations using a lifted production**: such a derivation
shares its unfold with another derivation, the block-free embedding of that unfold. -/
theorem exists_ne_unfold_eq {R : V} (τ' : (liftGraph G ℬ).Derivation R)
    (hτ' : ¬ IsBlockFree G ℬ τ') : ∃ τ'', τ'' ≠ τ' ∧ unfold G ℬ τ'' = unfold G ℬ τ' :=
  ⟨embed G ℬ (unfold G ℬ τ'), fun h => hτ' (h ▸ isBlockFree_embed G ℬ _),
    unfold_embed G ℬ _⟩

/-! ### Chains: the chain coarsening and the charge it pulls back -/

/-! ### The Diversity charge of a lifted production -/

end BlockLift

namespace BlockLift

open Skeleton

/-! ### Two witnesses: a lift changes the in-component shape -/

/-- **The one-rule linear witness** `R → ⟨R⟩ | a`: the production `true` references the rule once,
the production `false` references nothing. -/
def stayWitness : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The one-rule branching witness** `R → ⟨R⟩⟨R⟩ | a`: the production `true` references the rule
twice, the production `false` references nothing. -/
def branchWitness : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The block of order two of the linear witness: two stacked self-references, one hole. -/
def stayBlock : Fragment stayWitness () :=
  .node true fun _ _ => .node true fun _ _ => .hole ()

/-- The block of order three of the branching witness: a self-reference twice, each child a
self-reference twice, four holes. -/
def branchBlock : Fragment branchWitness () :=
  .node true fun _ _ => .node true fun _ _ => .hole ()

/-- The derivation `true (true false)` of the linear witness. -/
def stayDeriv : stayWitness.Derivation () :=
  .node true fun _ _ => .node true fun _ _ => .node false fun _ i => i.elim0

/-- The derivation `true (true false, true false) …` of the branching witness: the root and its
two children apply `true`, the four grandchildren apply `false`. -/
def branchDeriv : branchWitness.Derivation () :=
  .node true fun _ _ => .node true fun _ _ => .node false fun _ i => i.elim0

/-- The component of the one rule of the linear witness is the rule itself. -/
theorem component_stayWitness : Condensation.component stayWitness () = {()} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun _ _ => rfl⟩

/-- The component of the one rule of the branching witness is the rule itself. -/
theorem component_branchWitness : Condensation.component branchWitness () = {()} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun _ _ => rfl⟩

/-- **The linear witness and its lift**: some lift of the linear witness by blocks of its
derivations turns the single stay of its rigid component into two stays, so the component of the
lift is not rigid. -/
theorem stayWitness_theory :
    ∃ ℬ : BlockSet stayWitness,
      IsBlocksOf stayWitness ℬ (Set.univ : Set (stayWitness.Derivation ())) ∧
      (Condensation.stayFace stayWitness ()).card = 1 ∧
      (Condensation.stayFace (liftGraph stayWitness ℬ) ()).card = 2 ∧
      Condensation.IsRigid stayWitness {()} ∧
      ¬ Condensation.IsRigid (liftGraph stayWitness ℬ) {()} := by
  classical
  have hfr : stayBlock.frontierMult () = 1 := by simp [stayBlock, stayWitness]
  have hblk : stayBlock.IsBlock := by
    unfold Fragment.IsBlock
    simp [stayBlock, stayWitness]
  have hmem : stayBlock ∈ blocksAt stayWitness {⟨(), stayBlock⟩} () :=
    (mem_blocksAt _).2 ⟨Finset.mem_singleton_self _, hblk⟩
  have hB : ∀ b : blocksAt stayWitness {⟨(), stayBlock⟩} (), b.1 = stayBlock := by
    rintro ⟨b, hb⟩
    have h := ((mem_blocksAt _).1 hb).1
    rw [Finset.mem_singleton] at h
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hstay : ∀ p, Condensation.IsStay stayWitness () p ↔ p = true := by
    intro p
    unfold Condensation.IsStay
    rw [component_stayWitness]
    cases p <;> simp [stayWitness]
  have hstayL : ∀ e, Condensation.IsStay (liftGraph stayWitness {⟨(), stayBlock⟩}) () e ↔
      e = Sum.inl true ∨ e = Sum.inr (Subtype.mk stayBlock hmem) := by
    intro e
    unfold Condensation.IsStay
    rw [component_liftGraph, component_stayWitness]
    rcases e with p | b
    · change (∃ S ∈ ({()} : Finset Unit), stayWitness.mult () p S ≠ 0) ↔ _
      cases p <;> simp [stayWitness]
    · change (∃ S ∈ ({()} : Finset Unit), b.1.frontierMult S ≠ 0) ↔ _
      rw [hB b]
      exact iff_of_true ⟨(), Finset.mem_singleton_self _, by rw [hfr]; exact one_ne_zero⟩
        (Or.inr (congrArg Sum.inr (Subtype.ext (hB b))))
  have hnac : ¬ Condensation.IsAcyclicComponent stayWitness () :=
    fun h => h.2 ⟨true, by simp [stayWitness]⟩
  have hA : IsBlocksOf stayWitness {⟨(), stayBlock⟩}
      (Set.univ : Set (stayWitness.Derivation ())) := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨hblk, stayDeriv, Set.mem_univ _, .here ?_⟩
    unfold stayBlock stayDeriv
    apply Fragment.Matches.node
    intro _ _
    apply Fragment.Matches.node
    intro _ _
    exact Fragment.Matches.hole _
  have hC1 : (Condensation.stayFace stayWitness ()).card = 1 := by
    exact Finset.card_eq_one.2 ⟨true, Finset.ext fun p =>
      ((Condensation.mem_stayFace _ _ p).trans (hstay p)).trans Finset.mem_singleton.symm⟩
  have hC2 : (Condensation.stayFace (liftGraph stayWitness {⟨(), stayBlock⟩}) ()).card = 2 := by
    refine Finset.card_eq_two.2 ⟨Sum.inl true, Sum.inr (Subtype.mk stayBlock hmem),
      Sum.inl_ne_inr, Finset.ext fun e => ?_⟩
    exact ((Condensation.mem_stayFace _ _ e).trans (hstayL e)).trans
      ((or_congr Iff.rfl Finset.mem_singleton.symm).trans
        (@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)) _ _ _).symm)
  have hR1 : Condensation.IsRigid stayWitness {()} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Condensation.cycComponents
      exact Finset.mem_image.2 ⟨(), Finset.mem_filter.2 ⟨Finset.mem_univ _, hnac⟩,
        component_stayWitness⟩
    · rintro ⟨⟩ _
      refine ⟨hnac, ?_⟩
      rintro ⟨⟩ _ p
      unfold Condensation.stayMult
      rw [component_stayWitness, Finset.sum_singleton]
      cases p <;> simp [stayWitness]
    · rintro ⟨⟩ _
      exact ⟨true, (hstay true).2 rfl, fun p hp => (hstay p).1 hp⟩
    · rintro ⟨⟩ _ p _ ⟨⟩ hS
      exact absurd (Finset.mem_singleton_self ()) hS
  have hR2 : ¬ Condensation.IsRigid (liftGraph stayWitness {⟨(), stayBlock⟩}) {()} := by
    intro h
    obtain ⟨p, -, huniq⟩ := h.2.2.1 () (Finset.mem_singleton_self _)
    have h1 := huniq (Sum.inl true) ((hstayL _).2 (Or.inl rfl))
    have h2 := huniq (Sum.inr (Subtype.mk stayBlock hmem)) ((hstayL _).2 (Or.inr rfl))
    exact Sum.inl_ne_inr (h1.trans h2.symm)
  exact ⟨_, hA, hC1, hC2, hR1, hR2⟩

/-- **The branching witness and its lift**: lifting some block of order three of the branching
witness, which occurs in a derivation, adds a production of stay multiplicity four. -/
theorem branchWitness_theory :
    ∃ (β : Fragment branchWitness ()) (ℬ : BlockSet branchWitness),
      ℬ = {⟨(), β⟩} ∧ β.order = 3 ∧
      IsBlocksOf branchWitness ℬ (Set.univ : Set (branchWitness.Derivation ())) ∧
      ∃ e : (liftGraph branchWitness ℬ).Production (),
        e.isRight = true ∧ Condensation.stayMult (liftGraph branchWitness ℬ) () e = 4 := by
  have hord : branchBlock.order = 3 := by simp [branchBlock, branchWitness]
  have hfr : branchBlock.frontierMult () = 4 := by simp [branchBlock, branchWitness]
  have hblk : branchBlock.IsBlock := by
    unfold Fragment.IsBlock
    omega
  have hmem : branchBlock ∈ blocksAt branchWitness {⟨(), branchBlock⟩} () :=
    (mem_blocksAt _).2 ⟨Finset.mem_singleton_self _, hblk⟩
  refine ⟨branchBlock, {⟨(), branchBlock⟩}, rfl, hord, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨hblk, branchDeriv, Set.mem_univ _, .here ?_⟩
    unfold branchBlock branchDeriv
    apply Fragment.Matches.node
    intro _ _
    apply Fragment.Matches.node
    intro _ _
    exact Fragment.Matches.hole _
  · refine ⟨Sum.inr ⟨branchBlock, hmem⟩, rfl, ?_⟩
    rw [stayMult_liftGraph_inr, component_branchWitness, Finset.sum_singleton]
    exact hfr

open PricedGrammars.GrammarCoarsening in
/-- **The block-free reading keeps the probability**: rows of the lift agreeing with rows `B` of
`G` on the inherited productions give the block-free reading of a derivation the probability of
the derivation under `B`. -/
theorem prob_embed_of_inl {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) (B : G.ProdFun)
    (Q : (PricedGrammars.BlockLift.liftGraph G ℬ).ProdFun)
    (hQ : ∀ (R : V) (p : G.Production R), Q R (Sum.inl p) = B R p) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.prob Q
    (PricedGrammars.BlockLift.embed G ℬ τ) =
    PricedGrammars.Skeleton.Derivation.prob B τ := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.prob_node B]
    refine (Derivation.prob_node (G := liftGraph G ℬ) Q (Sum.inl p)
      fun S i => embed G ℬ (ch S i)).trans ?_
    exact congrArg₂ (· * ·) (hQ _ p) (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

open PricedGrammars.GrammarCoarsening in
/-- **A derivation applying a lifted production has probability zero** under rows of the lift
vanishing on the lifted productions. -/
theorem prob_eq_zero_of_not_isBlockFree {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G)
    (Q : (PricedGrammars.BlockLift.liftGraph G ℬ).ProdFun)
    (hQ : ∀ (R : V) (β : ↥(PricedGrammars.BlockLift.blocksAt G ℬ R)),
      Q R (Sum.inr β) = (0 : ℝ))
    {R : V} (t : (PricedGrammars.BlockLift.liftGraph G ℬ).Derivation R)
    (ht : ¬PricedGrammars.BlockLift.IsBlockFree G ℬ t) :
    PricedGrammars.Skeleton.Derivation.prob Q t = (0 : ℝ) := by
  induction t with
  | node e ch ih =>
    rw [Derivation.prob_node]
    cases e with
    | inl p =>
      have ht' : ¬ ∀ S i, IsBlockFree G ℬ (ch S i) := ht
      push Not at ht'
      obtain ⟨S, i, hSi⟩ := ht'
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨S, i⟩) (ih S i hSi), mul_zero]
    | inr β => rw [hQ, zero_mul]

end BlockLift

end PricedGrammars
