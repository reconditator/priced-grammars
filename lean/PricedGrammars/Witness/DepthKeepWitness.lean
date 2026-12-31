/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.DepthLimitDerivations -- shake: keep (name)
public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.KeptRestrictionRecord

/-!
# Witness: the depth limit's keep vector does not sum back over the replicas

On the one-rule skeleton `s → ⟨s⟩ | a` at the bound `2` and the shares `(3/2, 1/2)`, both copies
`(s, 0)` and `(s, 1)` survive the depth limit, and its keep vector gives `(s, 0)` the row
`(3/2, 1/2)` and `(s, 1)` the row `(1)`. Undoing the depth limit by reinstating, from a share
record, what the restriction of the depth replication along the depth mask deleted, and forgetting
the depths at the keep vector, does not hand `s` its row back: at `(s, 0)` the reinstated replica
of `s → ⟨s⟩` with its child at depth `0` adds to the fiber of the self-reference, so whenever the
copies agree on their fiber totals the terminal production receives less than `1/2`, and when
they disagree the forgotten row is `(1, 1)`.

## Main definitions

* `DepthKeepWitness.graph` — the skeleton `s → ⟨s⟩ | a`.
* `DepthKeepWitness.shares` — the shares `(3/2, 1/2)`.
* `DepthKeepWitness.leafCopy`, `DepthKeepWitness.leafProduction`, `DepthKeepWitness.stayCopy` — the
  terminal production at depth `0` (kept) and the self-reference with its child at depth `0`
  (deleted by the depth mask).

## Main results

* `DepthKeepWitness.graph_not_isGrowRefused` — the grow skeleton is formed at the bound `2`;
  `DepthKeepWitness.mem_reachSet` — both copies survive its restriction.
* `DepthKeepWitness.depthKeepShares_rows` — at any charges, the depth limit's keep vector gives
  `(s, 0)` the shares of `s` and `(s, 1)` the share `1`.
* `DepthKeepWitness.forgetKeepShares_unmask_ne` — for every share vector of the grow skeleton
  whose row at `(s, 0)` is `(3/2, 1/2)` and every share record of the restriction along the depth
  mask with positive recorded shares and positive survivors' totals, reinstating the restriction
  from its record (`ChangeRecord.keptRestrictionRecord`), reading the result on the depth
  replication and forgetting the depths hands `s` a row other than `(3/2, 1/2)`.
* `DepthKeepWitness.depth_keep_witness` — the whole witness: the shares are a share vector, both
  copies survive, the keep rows above, and the row that does not return.

## Modeling decisions

* **A labelled witness.** The skeleton and the shares are concrete; the clauses are finite
  computations on them.
* **Any share record, any shares of the grow skeleton.** The share record of the restriction
  along the depth mask and the shares of the grow skeleton are universally quantified (positive
  recorded shares and totals, the row at `(s, 0)` fixed); the row at `(s, 1)` is not read.
* **Forgetting is the forget row at the keep vector**,
  `GrammarCoarsening.Coarsening.forgetKeepShares`, along the composite of the round trip of the
  restriction (`ChangeRecord.reinstateKeptRestrictionIso`, the reinstated skeleton read as the
  depth replication) with `ReplicatingAnnotation.eraseCoarsening`.

## Scope

This module is a witness: a hand-built grammar on which undoing the depth limit by forgetting its
keep vector does not hand back the row; nothing here is a result about every admissible grammar. One
skeleton, one bound and one share vector. The negative clause needs every recorded share of a
deleted production positive and the survivors' totals positive; a record with a zero recorded share
is not covered. It says nothing about other share records, about the law vector of the depth limit,
or about the general depth limit, whose recorded inverse hands back the rows themselves
(`Skeleton.depth_undo_keep`).

## Tags

witness, depth limit, keep vector, unmask, forget, share record
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DepthKeepWitness

open Skeleton GrammarCoarsening DerivationLaw ChangeRecord

/-- **The witness skeleton** `s → ⟨s⟩ | a`: one rule, the production `0` referencing the rule
once and the terminal production `1`; every surcharge zero. -/
def graph : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness shares**: `3/2` on `s → ⟨s⟩`, `1/2` on `s → a`. -/
noncomputable def shares : graph.ProdFun := fun _ p => if p.val = 0 then 3 / 2 else 1 / 2

/-- The witness shares are a share vector of `s → ⟨s⟩ | a`. -/
theorem isShareVector_shares : graph.IsShareVector shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold shares
    split_ifs <;> norm_num
  · change ∑ p : Fin 2, shares R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    simp [shares, Fin.sum_univ_two]
    norm_num

/-- The derivation `a` of `s → ⟨s⟩ | a`. -/
def leafDeriv : graph.Derivation () :=
  .node (1 : Fin 2) fun _ i => absurd i.isLt (by simp [graph])

/-- **The grow skeleton of `s → ⟨s⟩ | a` is formed** at the bound `2`: the start rule at depth `0`
derives the terminal production within the bound. -/
theorem graph_not_isGrowRefused : ¬ graph.IsGrowRefused () 2 :=
  (graph.not_isGrowRefused_iff () 2).2
    (isMaskProductive_depthMask_of_height leafDeriv 0
      ((height_node_le_succ _ _ 1).2 fun c => absurd c.2.isLt (by simp [graph])))

/-- The recursive production at the start of the grow skeleton of `s → ⟨s⟩ | a` at the bound `2`
(the copy at depth `0`): the derivation `⟨s⟩ a` has height two and fits below the start at depth
`0`. -/
noncomputable def stepProduction :
    (graph.growGrammar () 2 graph_not_isGrowRefused).Production
      (graph.growStart () 2 graph_not_isGrowRefused) :=
  have h : height (Derivation.node (0 : Fin 2) fun _ _ => leafDeriv : graph.Derivation ()) +
      ((0 : Fin 2) : ℕ) ≤ 2 :=
    (height_node_le_succ _ _ 1).2 fun _ =>
      (height_node_le_succ _ _ 0).2 fun c => absurd c.2.isLt (by simp [graph])
  ⟨graph.depthCopy (0 : Fin 2) 0
      (succ_lt_of_height_node_add_le (G := graph) (0 : Fin 2) (fun _ _ => leafDeriv) h),
    depthCopy_mem_keptProductiveMask (G := graph) (K := 2) (0 : Fin 2) _ 0 h⟩

/-- **Both copies survive** the restriction of the depth replication of `s → ⟨s⟩ | a` along the
depth mask at the bound `2`. -/
theorem mem_reachSet (d : Fin 2) : (⟨(), d⟩ : Σ _ : Unit, Fin 2) ∈
    graph.growReachSet () 2 graph_not_isGrowRefused := by
  fin_cases d
  · exact ((graph.depthReplicate 2).mem_keptReachSet _ _).2 .refl
  · refine ((graph.depthReplicate 2).mem_keptReachSet _ _).2 (CountFlow.UsedReaches.step
      CountFlow.UsedReaches.refl stepProduction.1 stepProduction.2 ?_)
    have h := graph.depthReplicate_mult_succ (K := 2) (R := ()) (d := 0) (by norm_num)
      (((graph.depthReplicate 2).mem_keptProductiveMask _).1 stepProduction.2).1 ()
    change (graph.depthReplicate 2).mult ⟨(), 0⟩ stepProduction.1
      ⟨(), ⟨((0 : Fin 2) : ℕ) + 1, by decide⟩⟩ ≠ 0
    rw [h]
    exact one_ne_zero

/-- The copy at depth `1` of `s → ⟨s⟩ | a` derives within the depth mask at the bound `2`. -/
theorem isMaskProductive_one :
    (graph.depthReplicate 2).IsMaskProductive (graph.depthMask 2) ⟨(), ⟨0 + 1, by norm_num⟩⟩ :=
  isMaskProductive_depthMask_of_height leafDeriv ⟨0 + 1, by norm_num⟩
    (by
      have : height leafDeriv ≤ 0 + 1 :=
        (height_node_le_succ _ _ 0).2 fun c => absurd c.2.isLt (by simp [graph])
      simp only
      omega)

/-- **The rows the depth limit's keep vector hands the copies**: `(s, 0)` carries the shares of `s`,
read through forgetting the depth, and `(s, 1)` carries `1` on its one production. Here the grammar
is `s → ⟨s⟩ | a`, the bound is `2` and the shares are the witness shares `(3/2, 1/2)`. -/
theorem depthKeepShares_rows (γ : graph.ProdFun)
    (γ' : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun) :
    ∃ m₀ : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun,
      handOn (graph.depthShareRules () 2 graph_not_isGrowRefused γ' γ shares) .keep = some m₀ ∧
      ∀ (d : Fin 2) (h : (⟨(), d⟩ : Σ _ : Unit, Fin 2) ∈
          graph.growReachSet () 2 graph_not_isGrowRefused)
        (e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production ⟨⟨(), d⟩, h⟩),
        m₀ ⟨⟨(), d⟩, h⟩ e = if d = 0 then shares () (graph.depthForgetProduction e.1) else 1 := by
  refine ⟨_, handOn_keep_some _ rfl, fun d h e => ?_⟩
  have hr : ¬ graph.IsGrowRefused () 2 := graph_not_isGrowRefused
  fin_cases d
  · set x : graph.GrowRule () 2 hr := ⟨⟨(), 0⟩, h⟩
    let eq := growProductionEquivOfLt (G := graph) () hr x (by decide : (0 : ℕ) + 1 < 2)
      fun _ S _ => isMaskProductive_one
    have hn : (graph.growGrammar () 2 hr).n x = 2 :=
      (Fintype.card_congr eq).trans (Fintype.card_fin 2)
    have hsum : ∑ q, graph.growCharge () shares 2 hr x q =
        ((graph.growGrammar () 2 hr).n x : ℝ) := by
      rw [hn]
      have := Equiv.sum_comp eq (fun p => shares () p)
      refine this.trans ?_
      change ∑ i : Fin 2, (if i.val = 0 then (3 / 2 : ℝ) else 1 / 2) = ((2 : ℕ) : ℝ)
      rw [Fin.sum_univ_two]
      norm_num
    exact rescaleRows_of_sum_eq hsum e
  · set x : graph.GrowRule () 2 hr := ⟨⟨(), 1⟩, h⟩
    let eq := growProductionEquivOfLast (G := graph) () hr x (by decide : (1 : ℕ) + 1 = 2)
    have hn : (graph.growGrammar () 2 hr).n x = 1 :=
      (Fintype.card_congr eq).trans (Fintype.card_eq_one_iff.mpr
        ⟨⟨(1 : Fin 2), fun _ => rfl⟩, fun y => Subtype.ext (by
          have hy : graph.mult () y.1 () = 0 := y.2 ()
          change (if y.1.val = 0 then 1 else 0) = 0 at hy
          split_ifs at hy with h0
          exact Fin.ext (by have := y.1.isLt; change y.1.val = 1; omega))⟩)
    have hsub : ∀ b : (graph.growGrammar () 2 hr).Production x, b = e := fun b =>
      Fintype.card_le_one_iff.mp hn.le b e
    have hpos : 0 < graph.growCharge () shares 2 hr x e :=
      isShareVector_shares.1 _ _
    change ((graph.growGrammar () 2 hr).n x : ℝ) * graph.growCharge () shares 2 hr x e /
      ∑ q, graph.growCharge () shares 2 hr x q = 1
    have hs : ∑ q, graph.growCharge () shares 2 hr x q =
        graph.growCharge () shares 2 hr x e :=
      Fintype.sum_eq_single e fun b hb => absurd (hsub b) hb
    rw [hs, hn, Nat.cast_one, one_mul, div_self hpos.ne']

/-- The terminal production of `s → ⟨s⟩ | a` at depth `0` and the bound `2`, a replicated production
kept by the depth mask. -/
def leafCopy : (graph.depthReplicate 2).Production ⟨(), 0⟩ :=
  graph.depthCopy (1 : Fin 2) 0 fun y => absurd y.2.isLt (by simp [graph])

/-- The terminal production at depth `0` as a production of the grow skeleton of `s → ⟨s⟩ | a` at
the bound `2`, at its start. -/
noncomputable def leafProduction :
    (graph.growGrammar () 2 graph_not_isGrowRefused).Production
      (graph.growStart () 2 graph_not_isGrowRefused) :=
  ⟨leafCopy, depthCopy_mem_keptProductiveMask (G := graph) (K := 2) (1 : Fin 2)
    (fun _ i => absurd i.isLt (by simp [graph])) 0
    ((height_node_le_succ _ _ 1).2 fun c => absurd c.2.isLt (by simp [graph]))⟩

/-- The self-reference at depth `0` with its child at depth `0`, deleted by the depth mask of
`s → ⟨s⟩ | a` at the bound `2`. -/
def stayCopy : (graph.depthReplicate 2).Production ⟨(), 0⟩ := ⟨(0 : Fin 2), fun _ => 0⟩

/-- The self-reference with its child at depth `0` is deleted by the depth mask of `s → ⟨s⟩ | a` at
the bound `2`. -/
theorem stayCopy_not_mem : stayCopy ∉ graph.depthMask 2 ⟨(), 0⟩ := by
  rw [mem_depthMask]
  intro h
  have := h ⟨(), ⟨0, by simp [graph, stayCopy]⟩⟩
  simp [stayCopy] at this

/-- Every replicated production of `s → ⟨s⟩ | a` at the bound `2` and depth `0` coming from the
terminal production is `leafCopy`. -/
theorem eq_leafCopy (q : (graph.depthReplicate 2).Production ⟨(), 0⟩) (hq : q.1 = leafCopy.1) :
    q = leafCopy := by
  obtain ⟨p, c⟩ := q
  change p = (1 : Fin 2) at hq
  subst hq
  have hc : ∀ y : (Σ S : Unit, Fin (graph.mult () (1 : Fin 2) S)), False :=
    fun y => absurd y.2.isLt (by simp [graph])
  exact Sigma.ext rfl (heq_of_eq (funext fun y => (hc y).elim))

/-- **The forgotten row does not return.** On `s → ⟨s⟩ | a` at the bound `2`, for shares of the grow
skeleton whose row at the start copy `(s, 0)` is `(3/2, 1/2)` and a share record of the restriction
along the depth mask with positive recorded shares and positive survivors' totals, reinstating the
restriction from its record, reading the result on the depth replication and forgetting the depths
gives `s` a row other than `(3/2, 1/2)`. -/
theorem forgetKeepShares_unmask_ne
    (m_g : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun)
    (h0 : ∀ e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production
        (graph.growStart () 2 graph_not_isGrowRefused),
      m_g (graph.growStart () 2 graph_not_isGrowRefused) e =
        shares () (graph.depthForgetProduction e.1))
    (ρ : RestrictionShareRecord (keptRestrictionRecord (graph.depthReplicate 2) (graph.depthMask 2)
      (depthStart () 2) (isMaskProductive_of_not_isGrowRefused graph_not_isGrowRefused)))
    (hδ : ∀ x d, 0 < ρ.prods.deleted x d) (ht : ∀ x, 0 < ρ.prods.survivorTotal x) :
    ((reinstateKeptRestrictionIso (graph.depthReplicate 2) (graph.depthMask 2) (depthStart () 2)
        (isMaskProductive_of_not_isGrowRefused graph_not_isGrowRefused)).coarsening.comp
        (ReplicatingAnnotation.eraseCoarsening graph fun _ => Fin 2)).forgetKeepShares
      (reinstateKeepShares (graph.growGrammar () 2 graph_not_isGrowRefused)
        (keptRestrictionRecord (graph.depthReplicate 2) (graph.depthMask 2) (depthStart () 2)
          (isMaskProductive_of_not_isGrowRefused graph_not_isGrowRefused)) ρ m_g) () ≠
      shares () := by
  have hr : ¬ graph.IsGrowRefused () 2 := graph_not_isGrowRefused
  let hk := isMaskProductive_of_not_isGrowRefused hr
  let H := graph.growGrammar () 2 hr
  let r := keptRestrictionRecord (graph.depthReplicate 2) (graph.depthMask 2) (depthStart () 2) hk
  set c := (reinstateKeptRestrictionIso (graph.depthReplicate 2) (graph.depthMask 2)
    (depthStart () 2) hk).coarsening.comp (ReplicatingAnnotation.eraseCoarsening graph
      fun _ => Fin 2)
  let x0 := graph.growStart () 2 hr
  let R0 : {R // R ∈ (graph.depthReplicate 2).keptReachSet (graph.depthMask 2) (depthStart () 2)
    hk} ⊕ {R // R ∉ (graph.depthReplicate 2).keptReachSet (graph.depthMask 2) (depthStart () 2)
      hk} := Sum.inl x0
  set t0 := ρ.prods.survivorTotal R0
  let _ := r.prods.delFin R0
  set D := ∑ d : r.prods.Del R0, ρ.prods.deleted R0 d
  -- the deleted self-reference at the start copy
  let stayDel : r.prods.Del R0 := ⟨stayCopy, fun h =>
    stayCopy_not_mem (((graph.depthReplicate 2).mem_keptProductiveMask _).1 h).1⟩
  -- the survivors' shares at the start copy sum to `2`
  have hmu : ∑ q : H.Production x0, m_g x0 q = 2 := by
    let eq := growProductionEquivOfLt (G := graph) () hr x0 (by decide : (0 : ℕ) + 1 < 2)
      fun _ S _ => isMaskProductive_one
    refine (Finset.sum_congr rfl fun q _ => h0 q).trans
      ((Equiv.sum_comp eq (fun p => shares () p)).trans ?_)
    change ∑ i : Fin 2, (if i.val = 0 then (3 / 2 : ℝ) else 1 / 2) = 2
    rw [Fin.sum_univ_two]
    norm_num
  have hD : 0 < D := Finset.sum_pos (fun d _ => hδ _ d) ⟨stayDel, Finset.mem_univ _⟩
  -- the reinstated row at the start copy, before its rescaling
  set F : (reinstate H r).Production R0 → ℝ :=
    Sum.elim (fun q => m_g x0 q * t0 / ∑ q', m_g x0 q') (ρ.prods.deleted R0)
  have hF : ∑ e, F e = t0 + D := by
    have hsplit : ∑ e, F e = ∑ q : H.Production x0, F (Sum.inl q) +
        ∑ d : r.prods.Del R0, F (Sum.inr d) := Fintype.sum_sum_type _
    rw [hsplit]
    change ∑ q : H.Production x0, m_g x0 q * t0 / ∑ q', m_g x0 q' + D = t0 + D
    rw [← Finset.sum_div, ← Finset.sum_mul, hmu, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  set P := reinstateKeepShares H r ρ m_g
  let lp : (reinstate H r).Production R0 := Sum.inl leafProduction
  have hU : ∀ e, P R0 e = ((reinstate H r).n R0 : ℝ) * F e / (t0 + D) := by
    intro e
    rw [← hF]
    rfl
  have hn' : (0 : ℝ) < (reinstate H r).n R0 := by
    have : Nonempty ((reinstate H r).Production R0) := ⟨Sum.inr stayDel⟩
    exact_mod_cast Fintype.card_pos
  have htD : 0 < t0 + D := add_pos (ht _) hD
  have hPsum : ∑ q, P R0 q = (reinstate H r).n R0 := by
    refine (Finset.sum_congr rfl fun e _ => hU e).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, hF]
    field_simp
  have hPleaf : P R0 (lp) =
      (reinstate H r).n R0 * (1 / 2 * t0 / 2) / (t0 + D) := by
    have hFleaf : F lp = 1 / 2 * t0 / 2 := by
      change m_g x0 leafProduction * t0 / ∑ q', m_g x0 q' = _
      rw [hmu, h0]
      rfl
    rw [hU, hFleaf]
  -- the fiber of the terminal production at the start copy is the kept terminal production
  have hleafq : ∀ q : (reinstate H r).Production R0, c.emap R0 q = leafCopy.1 →
      q = lp := by
    intro q hq
    rcases q with q | d
    · exact congrArg Sum.inl (Subtype.ext (eq_leafCopy q.1 hq))
    · exact absurd ((eq_leafCopy d.1 hq) ▸ leafProduction.2) d.2
  have hsurj : ∀ p : graph.Production (), ∃ p', c.emap R0 p' = p := by
    intro p
    fin_cases p
    · exact ⟨Sum.inr stayDel, rfl⟩
    · exact ⟨lp, rfl⟩
  intro h
  have h1 := congrFun h leafCopy.1
  rw [GrammarCoarsening.Coarsening.forgetKeepShares_apply, rescaleRows_apply] at h1
  generalize P = P' at h1 hPsum hPleaf
  split_ifs at h1 with hag
  · have hN : ∀ q, (reinstate H r).normalizeRows P' R0 q = P' R0 q / ∑ q', P' R0 q' :=
      fun q => rfl
    generalize (reinstate H r).normalizeRows P' = N at h1 hag hN
    have hrow : ∀ p, c.forgetRows N () p = c.fiberCount N R0 p := by
      intro p
      obtain ⟨p', rfl⟩ := hsurj p
      exact c.forgetRows_apply_of_agreesAt hag.2 p'
    simp only [hrow] at h1
    have hsum : ∑ p, c.fiberCount N R0 p = ∑ q, N R0 q := by
      classical
      unfold Coarsening.fiberCount
      convert Finset.sum_fiberwise Finset.univ (fun q => c.emap R0 q) (N R0)
    have hleaf : c.fiberCount N R0 leafCopy.1 = N R0 (lp) := by
      classical
      unfold Coarsening.fiberCount
      exact Finset.sum_eq_single_of_mem (lp)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        fun q hq hne => absurd (hleafq q (Finset.mem_filter.1 hq).2) hne
    rw [hsum, hleaf, show graph.n () = 2 from Fintype.card_fin 2] at h1
    simp only [hN] at h1
    rw [← Finset.sum_div, hPsum, hPleaf, div_self hn'.ne'] at h1
    change _ = (1 / 2 : ℝ) at h1
    field_simp at h1
    push_cast at h1
    linarith
  · change ((2 : ℕ) : ℝ) * 1 / ∑ _x : Fin 2, (1 : ℝ) = 1 / 2 at h1
    norm_num at h1

/-- **The depth limit's keep vector does not sum back.** On `s → ⟨s⟩ | a` at the bound `2` and the
shares `(3/2, 1/2)`: the shares are a share vector; both copies `(s, 0)` and `(s, 1)` survive the
restriction; the depth limit's keep vector gives `(s, 0)` the shares of `s` and `(s, 1)` the share
`1`; and for every share vector of the grow skeleton with those rows, and every share record of the
restriction along the depth mask with positive recorded shares and positive survivors' totals,
reinstating the restriction from its record, reading the result on the depth replication and
forgetting the depths hands `s` a row other than `(3/2, 1/2)`.

Kept, though the proof does not read it: the values of the shares at the second depth. The witness
takes the shares that KEEP offers, and they are given at both depths. -/
theorem depth_keep_witness :
    graph.IsShareVector shares ∧
    (∀ d : Fin 2, (⟨(), d⟩ : Σ _ : Unit, Fin 2) ∈
      graph.growReachSet () 2 graph_not_isGrowRefused) ∧
    (∀ (γ : graph.ProdFun) (γ' : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun),
      ∃ m₀ : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun,
        handOn (graph.depthShareRules () 2 graph_not_isGrowRefused γ' γ shares) .keep = some m₀ ∧
        ∀ (d : Fin 2) (h : (⟨(), d⟩ : Σ _ : Unit, Fin 2) ∈
            graph.growReachSet () 2 graph_not_isGrowRefused)
          (e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production ⟨⟨(), d⟩, h⟩),
          m₀ ⟨⟨(), d⟩, h⟩ e = if d = 0 then shares () (graph.depthForgetProduction e.1) else 1) ∧
    ∀ (m_g : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun),
      (∀ e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production
          (graph.growStart () 2 graph_not_isGrowRefused),
        m_g (graph.growStart () 2 graph_not_isGrowRefused) e =
          shares () (graph.depthForgetProduction e.1)) →
      (∀ e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production
          ⟨⟨(), 1⟩, mem_reachSet 1⟩, m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ e = 1) →
      ∀ ρ : RestrictionShareRecord (keptRestrictionRecord (graph.depthReplicate 2)
          (graph.depthMask 2) (depthStart () 2)
          (isMaskProductive_of_not_isGrowRefused graph_not_isGrowRefused)),
        (∀ x d, 0 < ρ.prods.deleted x d) → (∀ x, 0 < ρ.prods.survivorTotal x) →
        ((reinstateKeptRestrictionIso (graph.depthReplicate 2) (graph.depthMask 2)
            (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
              graph_not_isGrowRefused)).coarsening.comp
            (ReplicatingAnnotation.eraseCoarsening graph fun _ => Fin 2)).forgetKeepShares
          (reinstateKeepShares (graph.growGrammar () 2 graph_not_isGrowRefused)
            (keptRestrictionRecord (graph.depthReplicate 2) (graph.depthMask 2) (depthStart () 2)
              (isMaskProductive_of_not_isGrowRefused graph_not_isGrowRefused)) ρ m_g) () ≠
          shares () :=
  ⟨isShareVector_shares, mem_reachSet, depthKeepShares_rows,
    fun m_g h0 _ ρ hδ ht => forgetKeepShares_unmask_ne m_g h0 ρ hδ ht⟩

end DepthKeepWitness

end PricedGrammars
