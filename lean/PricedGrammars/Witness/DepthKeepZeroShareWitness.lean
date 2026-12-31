/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.DepthKeepWitness

/-!
# Witness: with a zero recorded share the depth limit's keep rule can sum back

On `s → ⟨s⟩ | a` at the bound `2` and the shares `(3/2, 1/2)`, the record of the depth limit's
restriction with positive entries never returns the shares when the depths are forgotten
(`DepthKeepWitness.forgetKeepShares_unmask_ne`). The hypothesis that the entries are positive is
used: the record giving the share `0` to the one production deleted at the start copy, and the share
`3/k` to each of the `k` productions deleted at the other copy, returns `(3/2, 1/2)`. Such a record
is no share record of a share vector, whose entries are positive.

## Main results

* `DepthKeepWitness.exists_zero_share_forgetKeepShares_eq` — for all shares of the grow skeleton
  with the keep vector's rows, some nonnegative record, zero at a deleted production and with
  positive survivors' totals, makes reinstating and forgetting the depths return `(3/2, 1/2)`.

## Modeling decisions

* The record is `DepthKeepWitness.zeroRecord`. At the start copy the survivors keep the total `2`
  and the deleted production takes `0`, so the normalised row is `(3/4, 1/4)` over the two
  productions of `s`; at the other copy the survivor `s → a` keeps the total `1` and the deleted
  copies of `s → ⟨s⟩` take the total `3`, so the normalised row is `(3/4, 1/4)` again. The copies
  agree, and forgetting returns `(3/2, 1/2)`.

## Scope

One grammar, one bound, one share vector.

## Tags

witness, depth limit, keep rule, share record, zero share
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DepthKeepWitness

open Skeleton GrammarCoarsening DerivationLaw ChangeRecord

/-- The restriction's record of the grow skeleton of `s → ⟨s⟩ | a` at the bound `2`. -/
noncomputable abbrev growRecord := keptRestrictionRecord (graph.depthReplicate 2)
  (graph.depthMask 2) (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
    graph_not_isGrowRefused)

/-- The coarsening that reads the reinstated skeleton on the depth replication and forgets the
depths, for `s → ⟨s⟩ | a` at the bound `2`. -/
noncomputable abbrev undoCoarsening := (reinstateKeptRestrictionIso (graph.depthReplicate 2)
    (graph.depthMask 2) (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
      graph_not_isGrowRefused)).coarsening.comp
  (ReplicatingAnnotation.eraseCoarsening graph fun _ => Fin 2)

/-- The depth of a restored rule of `s → ⟨s⟩ | a` at the bound `2`. -/
noncomputable def restoredDepth (x : {R // R ∈ (graph.depthReplicate 2).keptReachSet
      (graph.depthMask 2) (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
        graph_not_isGrowRefused)} ⊕ {R // R ∉ (graph.depthReplicate 2).keptReachSet
      (graph.depthMask 2) (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
        graph_not_isGrowRefused)}) : Fin 2 :=
  (keptRestoredRule _ _ _ _ x).2

open Classical in
/-- **The record with a zero share** of `s → ⟨s⟩ | a` at the bound `2`: at the start copy the
deleted production takes `0` and the survivors the total `2`; at the other copy the deleted
productions share the total `3` equally and the survivor has the total `1`. The rows of the pruned
rules (there is none) are `1`. -/
noncomputable def zeroRecord : RestrictionShareRecord growRecord where
  rows _ _ := 1
  prods :=
    { deleted := fun x _ => if restoredDepth x = 0 then 0 else 3 / Nat.card (growRecord.prods.Del x)
      survivorTotal := fun x => if restoredDepth x = 0 then 2 else 1 }

/-- At each depth, the depth replication of `s → ⟨s⟩ | a` at the bound `2` has at most one
production over `s → a`. -/
theorem eq_of_fst_eq_one {d : Fin 2} (q q' : (graph.depthReplicate 2).Production ⟨(), d⟩)
    (hq : q.1 = (1 : Fin 2)) (hq' : q'.1 = (1 : Fin 2)) : q = q' := by
  obtain ⟨p, c⟩ := q
  obtain ⟨p', c'⟩ := q'
  change p = (1 : Fin 2) at hq
  change p' = (1 : Fin 2) at hq'
  subst hq
  subst hq'
  have hc : ∀ y : (Σ S : Unit, Fin (graph.mult () (1 : Fin 2) S)), False :=
    fun y => absurd y.2.isLt (by simp [graph])
  exact Sigma.ext rfl (heq_of_eq (funext fun y => (hc y).elim))

/-- **Rows whose terminal production has a quarter of the mass sum back.** Along a coarsening onto
`s → ⟨s⟩ | a`, if at every fine rule the productions have a positive total `T`, exactly one of them
lies over `s → a` and it has the value `T/4`, and at one fine rule some production lies over
`s → ⟨s⟩`, then forgetting the rescaled rows returns `(3/2, 1/2)`. -/
theorem forgetKeepShares_eq_of_quarter {V' : Type} [Fintype V'] {H : Skeleton V'}
    (c : Coarsening H graph) (F : H.ProdFun)
    (h : ∀ x, ∃ T : ℝ, 0 < T ∧ ∑ e, F x e = T ∧
      ∃ e, c.emap x e = (1 : Fin 2) ∧ (∀ e', c.emap x e' = (1 : Fin 2) → e' = e) ∧ F x e = T / 4)
    (h0 : ∃ x e, c.emap x e = (0 : Fin 2)) :
    c.forgetKeepShares (H.rescaleRows F) () = shares () := by
  classical
  have hN : ∀ x e, H.normalizeRows (H.rescaleRows F) x e = F x e / ∑ e, F x e := by
    intro x e
    obtain ⟨T, hT, hs, -⟩ := h x
    have hn : (H.n x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (H.n_ne_zero x)
    rw [normalizeRows_apply]
    simp only [rescaleRows_apply]
    rw [← Finset.sum_div, ← Finset.mul_sum, hs]
    field_simp
  have hf : ∀ x (e : H.Production x),
      c.fiberTotal (H.normalizeRows (H.rescaleRows F)) x e = shares () (c.emap x e) / 2 := by
    intro x e
    obtain ⟨T, hT, hs, ℓ, hℓ, huniq, hFℓ⟩ := h x
    have hfc : ∀ p, c.fiberCount (H.normalizeRows (H.rescaleRows F)) x p =
        ∑ q with c.emap x q = p, H.normalizeRows (H.rescaleRows F) x q := fun p => by
      unfold Coarsening.fiberCount
      exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
    have hone : ∑ e, H.normalizeRows (H.rescaleRows F) x e = 1 := by
      simp_rw [hN]
      rw [← Finset.sum_div, hs, div_self hT.ne']
    have hleaf : c.fiberCount (H.normalizeRows (H.rescaleRows F)) x (1 : Fin 2) = 1 / 4 := by
      refine (hfc _).trans ?_
      rw [Finset.sum_eq_single ℓ]
      · rw [hN, hs, hFℓ]
        field_simp
      · intro b hb hne
        exact absurd (huniq b (Finset.mem_filter.1 hb).2) hne
      · intro hn
        exact absurd (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hℓ⟩) hn
    have hsum : c.fiberCount (H.normalizeRows (H.rescaleRows F)) x (0 : Fin 2) +
        c.fiberCount (H.normalizeRows (H.rescaleRows F)) x (1 : Fin 2) = 1 := by
      rw [← hone, ← Finset.sum_fiberwise Finset.univ (fun q => c.emap x q)]
      refine (Fin.sum_univ_two (fun p : Fin 2 =>
        c.fiberCount (H.normalizeRows (H.rescaleRows F)) x p)).symm.trans ?_
      exact Finset.sum_congr rfl fun p _ => hfc p
    rw [Coarsening.fiberTotal_apply]
    generalize c.emap x e = p
    change Fin 2 at p
    fin_cases p
    · change c.fiberCount _ x (0 : Fin 2) = (3 / 2 : ℝ) / 2
      linarith
    · change c.fiberCount _ x (1 : Fin 2) = (1 / 2 : ℝ) / 2
      linarith
  have hag : c.AgreesAt (c.fiberTotal (H.normalizeRows (H.rescaleRows F))) () := by
    intro x y e e' _ he
    rw [hf, hf]
    exact congrArg (fun q : Prods graph => shares q.1 q.2 / 2) he
  obtain ⟨x0, e0, he0⟩ := h0
  have hrow : ∀ p : Fin 2, c.forgetRows (H.normalizeRows (H.rescaleRows F)) () p =
      shares () p / 2 := by
    intro p
    obtain ⟨e, he⟩ : ∃ e, c.emap x0 e = p := by
      fin_cases p
      · exact ⟨e0, he0⟩
      · obtain ⟨_, _, _, ℓ, hℓ, -⟩ := h x0
        exact ⟨ℓ, hℓ⟩
    have := c.forgetRows_apply_of_agreesAt (R' := x0) hag e
    rw [hf, he] at this
    exact this
  have hcond : (∃ R', c.vmap R' = ()) ∧
      c.AgreesAt (c.fiberTotal (H.normalizeRows (H.rescaleRows F))) () := ⟨⟨x0, rfl⟩, hag⟩
  have hval : ∀ p : graph.Production (), c.forgetKeepShares (H.rescaleRows F) () p =
      (graph.n () : ℝ) * (shares () p / 2) / ∑ q : graph.Production (), shares () q / 2 := by
    intro p
    rw [Coarsening.forgetKeepShares_apply, rescaleRows_apply]
    exact congrArg₂ (· / ·) (congrArg _ ((if_pos hcond).trans (hrow p)))
      (Finset.sum_congr rfl fun q _ => (if_pos hcond).trans (hrow q))
  funext p
  have hn : (graph.n () : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (graph.n_ne_zero ())
  rw [hval, ← Finset.sum_div, isShareVector_shares.2 ()]
  field_simp

/-- The terminal production at depth `1` as a production of the grow skeleton of `s → ⟨s⟩ | a` at
the bound `2`. -/
noncomputable def leafProductionOne (h : (⟨(), 1⟩ : Σ _ : Unit, Fin 2) ∈
    graph.growReachSet () 2 graph_not_isGrowRefused) :
    (graph.growGrammar () 2 graph_not_isGrowRefused).Production ⟨⟨(), 1⟩, h⟩ :=
  ⟨graph.depthCopy (1 : Fin 2) 1 fun y => absurd y.2.isLt (by simp [graph]),
    depthCopy_mem_keptProductiveMask (G := graph) (K := 2) (1 : Fin 2)
      (fun _ i => absurd i.isLt (by simp [graph])) 1
      (Nat.add_le_add_right ((height_node_le_succ _ _ 0).2 fun c =>
        absurd c.2.isLt (by simp [graph])) 1)⟩

/-- At the copy at depth `1` the grow skeleton of `s → ⟨s⟩ | a` at the bound `2` keeps one
production. -/
theorem eq_leafProductionOne (h : (⟨(), 1⟩ : Σ _ : Unit, Fin 2) ∈
    graph.growReachSet () 2 graph_not_isGrowRefused)
    (e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production ⟨⟨(), 1⟩, h⟩) :
    e = leafProductionOne h := by
  let eq := growProductionEquivOfLast (G := graph) () graph_not_isGrowRefused ⟨⟨(), 1⟩, h⟩
    (by decide : (1 : ℕ) + 1 = 2)
  refine eq.injective (Subtype.ext ?_)
  have hval : ∀ y : {p : graph.Production () // ∀ S, graph.mult () p S = 0}, y.1 = (1 : Fin 2) :=
    fun y => by
      have hy : graph.mult () y.1 () = 0 := y.2 ()
      change (if y.1.val = 0 then 1 else 0) = 0 at hy
      split_ifs at hy with h0
      exact Fin.ext (by have := y.1.isLt; change y.1.val = 1; omega)
  exact (hval (eq e)).trans (hval (eq _)).symm

/-- **With a zero recorded share the depth limit's keep rule can sum back.** On `s → ⟨s⟩ | a` at the
bound `2` and the shares `(3/2, 1/2)`: for all shares of the grow skeleton with the keep vector's
rows, `(3/2, 1/2)` at the copy `(s, 0)` and `1` at the copy `(s, 1)`, some share record of the
restriction along the depth mask has nonnegative shares, the share `0` at some deleted production
and positive survivors' totals, and with it reinstating the restriction and forgetting the depths
returns `(3/2, 1/2)`. -/
theorem exists_zero_share_forgetKeepShares_eq
    (m_g : (graph.growGrammar () 2 graph_not_isGrowRefused).ProdFun)
    (h0 : ∀ e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production
        (graph.growStart () 2 graph_not_isGrowRefused),
      m_g (graph.growStart () 2 graph_not_isGrowRefused) e =
        shares () (graph.depthForgetProduction e.1))
    (h1 : ∀ e : (graph.growGrammar () 2 graph_not_isGrowRefused).Production
          ⟨⟨(), 1⟩, mem_reachSet 1⟩, m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ e = 1) :
    ∃ ρ : RestrictionShareRecord growRecord,
      (∀ x d, 0 ≤ ρ.prods.deleted x d) ∧ (∃ x d, ρ.prods.deleted x d = 0) ∧
      (∀ x, 0 < ρ.prods.survivorTotal x) ∧
      undoCoarsening.forgetKeepShares (reinstateKeepShares
        (graph.growGrammar () 2 graph_not_isGrowRefused) growRecord ρ m_g) () = shares () := by
  classical
  let stay : ∀ d : Fin 2, (graph.depthReplicate 2).Production ⟨(), d⟩ := fun d =>
    ⟨(0 : Fin 2), fun _ => 0⟩
  have hstay : ∀ d, stay d ∉ graph.depthMask 2 ⟨(), d⟩ := by
    intro d
    rw [mem_depthMask]
    intro h
    have := h ⟨(), ⟨0, by simp [graph, stay]⟩⟩
    simp [stay] at this
  have hdel : ∀ (d : Fin 2) (h : (⟨(), d⟩ : Σ _ : Unit, Fin 2) ∈
      graph.growReachSet () 2 graph_not_isGrowRefused),
      Nonempty (growRecord.prods.Del (Sum.inl ⟨⟨(), d⟩, h⟩)) := fun d h =>
    ⟨⟨stay d, fun h' => hstay d (((graph.depthReplicate 2).mem_keptProductiveMask _).1 h').1⟩⟩
  refine ⟨zeroRecord, fun x d => ?_, ⟨Sum.inl ⟨⟨(), 0⟩, mem_reachSet 0⟩,
    (hdel 0 _).some, ?_⟩, fun x => ?_, ?_⟩
  · change 0 ≤ (if restoredDepth x = 0 then (0 : ℝ) else 3 / Nat.card (growRecord.prods.Del x))
    split_ifs <;> positivity
  · change (if restoredDepth (Sum.inl ⟨⟨(), 0⟩, mem_reachSet 0⟩) = 0 then (0 : ℝ)
      else 3 / Nat.card (growRecord.prods.Del (Sum.inl ⟨⟨(), 0⟩, mem_reachSet 0⟩))) = 0
    exact if_pos rfl
  · change 0 < (if restoredDepth x = 0 then (2 : ℝ) else 1)
    split_ifs <;> norm_num
  refine forgetKeepShares_eq_of_quarter undoCoarsening _ ?_ ?_
  · have huniq : ∀ x (e e' : (reinstate (graph.growGrammar () 2 graph_not_isGrowRefused)
        growRecord).Production x), undoCoarsening.emap x e = (1 : Fin 2) →
          undoCoarsening.emap x e' = (1 : Fin 2) → e = e' := fun x e e' he he' =>
      ((reinstateKeptRestrictionIso (graph.depthReplicate 2) (graph.depthMask 2)
        (depthStart () 2) (isMaskProductive_of_not_isGrowRefused
          graph_not_isGrowRefused)).emap x).injective (eq_of_fst_eq_one _ _ he he')
    rintro (⟨⟨⟨⟩, d⟩, h⟩ | ⟨⟨⟨⟩, d⟩, h⟩)
    swap
    · exact absurd (mem_reachSet d) h
    let _ := growRecord.prods.delFin (Sum.inl ⟨⟨(), d⟩, h⟩)
    fin_cases d
    · have hmu : ∑ q, m_g (graph.growStart () 2 graph_not_isGrowRefused) q = 2 := by
        let eq := growProductionEquivOfLt (G := graph) () graph_not_isGrowRefused
          (graph.growStart () 2 graph_not_isGrowRefused) (by decide : (0 : ℕ) + 1 < 2)
          fun _ S _ => isMaskProductive_one
        refine (Finset.sum_congr rfl fun q _ => h0 q).trans
          ((Equiv.sum_comp eq (fun p => shares () p)).trans ?_)
        change ∑ i : Fin 2, (if i.val = 0 then (3 / 2 : ℝ) else 1 / 2) = 2
        rw [Fin.sum_univ_two]
        norm_num
      refine ⟨2, two_pos, ?_, Sum.inl leafProduction, rfl, fun e' he' => huniq _ _ _ he' rfl, ?_⟩
      · refine (Fintype.sum_sum_type _).trans ?_
        change ∑ q, m_g (graph.growStart () 2 graph_not_isGrowRefused) q * 2 /
          ∑ q', m_g (graph.growStart () 2 graph_not_isGrowRefused) q' + ∑ _d, (0 : ℝ) = 2
        rw [Finset.sum_const_zero, ← Finset.sum_div, ← Finset.sum_mul, hmu]
        norm_num
      · change m_g (graph.growStart () 2 graph_not_isGrowRefused) leafProduction * 2 /
          ∑ q', m_g (graph.growStart () 2 graph_not_isGrowRefused) q' = 2 / 4
        rw [hmu, h0]
        change (1 / 2 : ℝ) * 2 / 2 = 2 / 4
        norm_num
    · have hmu : ∑ q, m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ q = 1 := by
        rw [Fintype.sum_eq_single (leafProductionOne (mem_reachSet 1)) fun b hb =>
          absurd (eq_leafProductionOne _ b) hb]
        exact h1 _
      refine ⟨4, by norm_num, ?_, Sum.inl (leafProductionOne (mem_reachSet 1)), rfl,
        fun e' he' => huniq _ _ _ he' rfl, ?_⟩
      · refine (Fintype.sum_sum_type _).trans ?_
        change ∑ q, m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ q * 1 /
          ∑ q', m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ q' +
            ∑ _d, (3 : ℝ) / Nat.card (growRecord.prods.Del (Sum.inl ⟨⟨(), 1⟩, mem_reachSet 1⟩)) = 4
        have hne := hdel 1 (mem_reachSet 1)
        have hc : (Nat.card (growRecord.prods.Del (Sum.inl ⟨⟨(), 1⟩, mem_reachSet 1⟩)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (@Nat.card_pos _ hne (@Finite.of_fintype _
            (growRecord.prods.delFin (Sum.inl ⟨⟨(), 1⟩, mem_reachSet 1⟩)))).ne'
        rw [← Finset.sum_div, ← Finset.sum_mul, hmu, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card]
        refine (congrArg (1 * 1 / 1 + ·) (mul_div_cancel₀ (3 : ℝ) hc)).trans ?_
        norm_num
      · change m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ (leafProductionOne (mem_reachSet 1)) * 1 /
          ∑ q', m_g ⟨⟨(), 1⟩, mem_reachSet 1⟩ q' = 4 / 4
        rw [hmu, h1]
        norm_num
  · exact ⟨Sum.inl ⟨⟨(), 0⟩, mem_reachSet 0⟩,
      Sum.inr ⟨stay 0, fun h' =>
        hstay 0 (((graph.depthReplicate 2).mem_keptProductiveMask _).1 h').1⟩, rfl⟩

end DepthKeepWitness

end PricedGrammars
