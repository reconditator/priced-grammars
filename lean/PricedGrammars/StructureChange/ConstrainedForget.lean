/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.BlockLift
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Forgetting the states of a derivation of the constrained grammar

A derivation of the grammar constrained by a tree automaton is read back in the input grammar by
`TreeAutomaton.constrainedForget` of `GrammarOps`: read it in the product skeleton with a fresh
start, drop the fresh root, read the rest in the replicating duplication, and send every copy
`⟨R, q⟩` to `R`. The constrained grammar is formed at a start `s` whose constraint is not refused
(its fresh start derives within the transitions), and every statement on it carries that proof.
This file
tracks what the forgetting does to the productions a derivation applies, and reads off the size,
the accumulated charge and the
probability of the forgotten derivation.

## Main definitions

* `TreeAutomaton.replicateCondRows` — the conditional rows read on the replicating duplication by
  the states at a vector `β`: `⟨p, c⟩` at `⟨R, q⟩` gets `P(p|R)·Π_i β(S_i, c_i) / β(R, q)`.

## Main results

* `Skeleton.uses_maskForget`, `uses_addStartForget`, `uses_of_addStartRoot_eq_some`,
  `GrammarCoarsening.Coarsening.uses_forget` — the productions applied by a derivation read in the
  grammar of a kept subgraph, below a fresh start, and along a coarsening.
* `GrammarCoarsening.Coarsening.prob_forget` — the probability of the image of a derivation along
  a coarsening is the probability of the derivation under the pulled-back rows.
* `TreeAutomaton.exists_of_constrainedForget_eq_some` — the stages of the forgetting: a
  derivation forgotten to `τ` applies the fresh production of an accepting state `q` above a
  derivation of the replicating duplication from `⟨s, q⟩` that applies only transitions and
  forgets to `τ`, at a start `s` whose constraint is not refused.
* `TreeAutomaton.nodeCount_constrainedForget`, `derivCharge_constrainedForget` — the fresh root
  adds
  one node and its start charge.
* `TreeAutomaton.prob_conditionalRows_of_constrainedForget` — for a proper, strictly positive,
  subcritical law, the conditional rows given acceptance give a derivation of the constrained
  grammar the probability of its forgotten derivation divided by the acceptance probability.
* `TreeAutomaton.prob_replicate_mul` — on a skeleton, along the forgetful coarsening
  of the replicating duplication, `replicateCondRows` give a derivation from `⟨R, q⟩` the
  probability of its forgotten derivation divided by `β(R, q)`, where `β` does not vanish at the
  rules of the applied productions.

## Modeling decisions

* **Everything through the applied productions.** Size, accumulated charge and probability are
  read off the multiset `uses`; each stage of the forgetting maps it production by production.
* **The law is read, never built.** The conditional rows are the measurement
  `conditionalRows`; the evaluation probabilities are the `evalProb`.

## Scope

Pointwise identities along the forgetting and along a coarsening only. That forgetting is a
bijection onto the accepted derivations is not proved here.

## Tags

tree automaton, constraint, derivation, forgetful map, conditional law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-- Mapping a finite sum of multisets. -/
theorem multiset_map_finsetSum {α β ι : Type*} (f : α → β) (s : Finset ι) (g : ι → Multiset α) :
    Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) :=
  map_sum (Multiset.mapAddMonoidHom f) g s

section Layers

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The accumulated charge is the statistic of the charge. -/
theorem derivCharge_eq_pathStat (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge γ τ = τ.pathStat γ := by
  classical
  induction τ with
  | node p ch ih =>
    rw [Derivation.pathStat_node, BlockLift.derivCharge_node, Fintype.sum_sigma]
    simp only [ih]

/-- Relabelling keeps the applied productions. -/
theorem uses_relabel {U S : V} (h : U = S) (t : G.Derivation U) :
    (GrammarCoarsening.relabel h t).uses = t.uses := by
  subst h; rfl

/-- **The productions applied by a derivation of a kept subgraph, read in the grammar.** -/
theorem uses_maskForget (A : G.KeptSet) :
    ∀ {R : V} (τ : (G.maskSub A).Derivation R) {σ : G.Derivation R},
      G.maskForget A τ = some σ → σ.uses = τ.uses.map fun u => ⟨u.1, u.2.1⟩ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro σ hσ
    simp only [maskForget] at hσ
    split_ifs at hσ with hs
    cases hσ
    simp only [Derivation.uses, Multiset.map_cons, multiset_map_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact ih c.1 c.2 (Option.some_get _).symm

variable [DecidableEq V] {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)

/-- **The productions applied below a fresh start, read in the grammar.** -/
theorem uses_addStartForget :
    ∀ {x : Option V} (τ : (G.addStart target).Derivation x) (R : V) (hx : x = some R),
      (τ.uses : Multiset (Σ T, (G.addStart target).Production T)) =
        (G.addStartForget target τ R hx).uses.map fun u => ⟨some u.1, u.2⟩ := by
  intro x τ
  induction τ with
  | @node x p ch ih =>
    intro R hx
    subst hx
    simp only [addStartForget, Derivation.uses, Multiset.map_cons, multiset_map_finsetSum]
    congr 1
    rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_sigma]
    have h0 : ∑ k : Fin ((G.addStart target).mult (some R) p none), (ch none k).uses = 0 :=
      Finset.sum_eq_zero fun k _ => k.elim0
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ => ?_
    exact ih (some S) k S rfl

/-- **The root step of a derivation from a fresh start**: its productions are the fresh one and
those of the derivation below it. -/
theorem uses_of_addStartRoot_eq_some {τ : (G.addStart target).Derivation none}
    {σ : Σ i : ι, G.Derivation (target i)} (h : G.addStartRoot target τ rfl = some σ) :
    τ.uses = ⟨none, σ.1⟩ ::ₘ σ.2.uses.map fun u => ⟨some u.1, u.2⟩ := by
  cases τ with
  | node i ch =>
    simp only [addStartRoot, Option.some.injEq] at h
    subst h
    simp only [Derivation.uses]
    congr 1
    rw [← uses_addStartForget]
    have hunique : ∀ c : Σ S, Fin ((G.addStart target).mult none i S),
        c = ⟨some (target i), Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩ := by
      rintro ⟨S, k⟩
      have hS : S = some (target i) := by
        by_contra hne
        have h0 : (G.addStart target).mult none i S = 0 := by
          change (if S = some (target (i : ι)) then 1 else 0) = 0
          exact if_neg hne
        exact (h0 ▸ k).elim0
      subst hS
      have hk : k = Fin.cast (if_pos rfl).symm (0 : Fin 1) := by
        refine Fin.ext ?_
        have := k.2
        change k.val < (if some (target (i : ι)) = some (target (i : ι)) then 1 else 0) at this
        rw [if_pos rfl] at this
        simp only [Fin.val_cast, Fin.val_zero]
        omega
      rw [hk]
      rfl
    rw [Finset.sum_eq_single_of_mem ⟨some (target i), Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩
      (Finset.mem_univ _) fun c _ hc => absurd (hunique c) hc]

end Layers

end Skeleton

namespace GrammarCoarsening.Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- **The productions applied by a forgotten derivation** are the images of those applied by the
derivation. -/
theorem uses_forget (c : GrammarCoarsening.Coarsening G' G) :
    ∀ (R' : V') (t' : G'.Derivation R'), (c.forget R' t').uses = t'.uses.map c.imgProd := by
  intro R' t'
  induction t' with
  | @node R' p' ch' ih =>
    rw [forget_node]
    simp only [Skeleton.Derivation.uses, Multiset.map_cons,
      Skeleton.multiset_map_finsetSum]
    congr 1
    simp only [Skeleton.uses_relabel]
    exact (Equiv.sum_comp (c.ref R' p') fun y => (c.forget y.1 (ch' y.1 y.2)).uses).trans
      (Finset.sum_congr rfl fun y _ => ih y.1 y.2)

end GrammarCoarsening.Coarsening

namespace Skeleton

/-- Relabelling keeps the state of a derivation. -/
theorem TreeAutomaton.evalState_relabel {V : Type} [Fintype V] {G : Skeleton V} {Q : Type}
    (𝒜 : G.TreeAutomaton Q) {U S : V} (h : U = S) (t : G.Derivation U) :
    𝒜.evalState (GrammarCoarsening.relabel h t) = 𝒜.evalState t := by
  subst h; rfl

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The stages of forgetting the states**: a derivation of the constrained grammar forgotten to
`τ` applies the fresh production of an accepting state `q` above a derivation `ρ` of the replicating
duplication from `⟨s, q⟩` that applies only transitions and forgets to `τ`. Here the constraint of
the tree automaton `𝒜` is not refused at the start `s`. -/
theorem exists_of_constrainedForget_eq_some (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ (q : {q : Q // q ∈ 𝒜.accepting})
      (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation ⟨s, q.1⟩),
      (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)) =
        ⟨none, q.1⟩ ::ₘ ρ.uses.map (fun u => ⟨some u.1, u.2⟩) ∧
      (∀ u ∈ ρ.uses, u.2 ∈ 𝒜.transitionMask u.1) ∧
      (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget ⟨s, q.1⟩ ρ = τ := by
  unfold constrainedForget at h
  obtain ⟨σ, h₂, h⟩ := Option.map_eq_some_iff.1 h
  have h₁ : (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)) =
      ⟨none, σ.1⟩ ::ₘ σ.2.uses.map (fun u => ⟨some u.1, u.2⟩) :=
    (GrammarCoarsening.Coarsening.uses_forget _ _ τ').symm.trans
      (uses_of_addStartRoot_eq_some _ h₂)
  have hkept : ∀ w ∈ τ'.uses.map fun u =>
      (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x), w.2 ∈ 𝒜.constraintKept s w.1 := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hw
    exact ((mem_keptProductiveMask _ _).1 v.2.2).1
  have hq : σ.1 ∈ 𝒜.accepting := by
    have hw : (⟨none, σ.1⟩ : Σ x, (productStart G Q s).Production x) ∈
        τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x) := by
      rw [h₁]
      exact Multiset.mem_cons_self _ _
    exact hkept _ hw
  refine ⟨⟨σ.1, hq⟩, σ.2, h₁, fun u hu => ?_, h⟩
  have hw : (⟨some u.1, u.2⟩ : Σ x, (productStart G Q s).Production x) ∈
      τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x) := by
    rw [h₁]
    exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)
  exact hkept _ hw

/-- A derivation of a skeleton is a node, so it applies a production at its root. -/
theorem exists_mem_uses {W : Type*} [Fintype W] {H : Skeleton W}
    {x : W} (ρ : H.Derivation x) : ∃ u ∈ ρ.uses, u.1 = x := by
  cases ρ with
  | node e ch => exact ⟨⟨x, e⟩, Multiset.mem_cons_self _ _, rfl⟩

/-- **The size of a forgotten derivation**: the fresh root adds one node, so a derivation of the
constrained grammar has one node more than the derivation it forgets to. Here the constraint of the
tree automaton `𝒜` is not refused at the start `s`. -/
theorem nodeCount_constrainedForget (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)}
    {τ : G.Derivation s} (h : 𝒜.constrainedForget s hs τ' = some τ) :
    DerivationLaw.nodeCount τ' = DerivationLaw.nodeCount τ + 1 := by
  obtain ⟨q, ρ, h₁, -, h₃⟩ := 𝒜.exists_of_constrainedForget_eq_some s hs h
  have hτ : τ.uses = ρ.uses.map (ReplicatingDuplication.replicateCoarsening G fun _ => Q).imgProd :=
    by subst h₃; exact GrammarCoarsening.Coarsening.uses_forget _ _ ρ
  rw [← Derivation.card_uses, ← Derivation.card_uses, hτ, Multiset.card_map,
    ← Multiset.card_map (fun u =>
      (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)) τ'.uses, h₁, Multiset.card_cons,
    Multiset.card_map]

/-- **The accumulated carried charge of a forgotten derivation**: the fresh root adds the start
charge of its accepting state. Here the constraint of the tree automaton `𝒜` is not refused at the
start `s`. -/
theorem derivCharge_constrainedForget (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : G.ProdFun) (γ₀ : Q → ℝ)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)}
    {τ : G.Derivation s} (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting},
      (∃ σ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation ⟨s, q.1⟩,
        (∀ u ∈ σ.uses, u.2 ∈ 𝒜.transitionMask u.1) ∧
        (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget ⟨s, q.1⟩ σ = τ) ∧
      BlockLift.derivCharge (𝒜.constrainedProdFun s hs γ γ₀) τ' =
        γ₀ q.1 + BlockLift.derivCharge γ τ := by
  obtain ⟨q, ρ, h₁, hT, h₃⟩ := 𝒜.exists_of_constrainedForget_eq_some s hs h
  have hτ : τ.uses = ρ.uses.map (ReplicatingDuplication.replicateCoarsening G fun _ => Q).imgProd :=
    by subst h₃; exact GrammarCoarsening.Coarsening.uses_forget _ _ ρ
  refine ⟨q, ⟨ρ, hT, h₃⟩, ?_⟩
  rw [derivCharge_eq_pathStat, derivCharge_eq_pathStat, Derivation.pathStat_eq,
    Derivation.pathStat_eq, hτ]
  have e₁ : (τ'.uses.map fun u => 𝒜.constrainedProdFun s hs γ γ₀ u.1 u.2) =
      (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)).map
        fun v => (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
          (stateTarget s) (fun x e => γ x.1 e.1) γ₀ v.1 v.2 := by
    rw [Multiset.map_map]
    rfl
  rw [e₁, h₁, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Multiset.map_map]
  rfl

/-- **The conditional rows read on the replicating duplication** by the states, for rows `P` and a
vector `β` on the rules and the states: `⟨p, c⟩` at `⟨R, q⟩` gets
`P(p|R)·Π_i β(S_i, c_i) / β(R, q)`. It names a target law; only the chart's read-off of it, a share
vector, is ever installed. JUNK VALUE: `0` where `β(R, q) = 0`. -/
noncomputable def replicateCondRows (P : G.ProdFun) (β : V → Q → ℝ) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun :=
  fun y e => P y.1 e.1 * (∏ z : Σ S, Fin (G.mult y.1 e.1 S), β z.1 (e.2 z)) / β y.1 y.2

/-- Unfolding the replicated conditional rows. -/
theorem replicateCondRows_apply (P : G.ProdFun) (β : V → Q → ℝ) (y : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y) :
    replicateCondRows P β y e =
      P y.1 e.1 * (∏ z : Σ S, Fin (G.mult y.1 e.1 S), β z.1 (e.2 z)) / β y.1 y.2 := rfl

/-- **The replicated rows of the conditional law telescope**: along the forgetful coarsening of the
replicating duplication by the states, the replicated conditional rows of `P` at a vector `β` give a
derivation from `⟨R, q⟩` the probability of its forgotten derivation under `P` divided by `β(R, q)`,
provided `β` does not vanish at the rules of the applied productions. -/
theorem prob_replicate_mul (P : G.ProdFun) (β : V → Q → ℝ) :
    ∀ (x : Σ _ : V, Q) (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x),
      (∀ u ∈ ρ.uses, β u.1.1 u.1.2 ≠ 0) →
      ρ.prob (replicateCondRows P β) * β x.1 x.2 =
        ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ).prob P := by
  intro x ρ
  induction ρ with
  | @node x e ch ih =>
    intro hβ
    have hx : β x.1 x.2 ≠ 0 := hβ ⟨x, e⟩ (Multiset.mem_cons_self _ _)
    have hsub : ∀ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
        ∀ u ∈ (ch y.1 y.2).uses, β u.1.1 u.1.2 ≠ 0 := fun y u hu =>
      hβ u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨y, Finset.mem_univ _, hu⟩))
    have hy : ∀ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
        β y.1.1 y.1.2 ≠ 0 := fun y => by
      obtain ⟨u, hu, hu1⟩ := exists_mem_uses
        (ch y.1 y.2)
      rw [← hu1]
      exact hsub y u hu
    rw [GrammarCoarsening.Coarsening.forget_node, Derivation.prob_node, Derivation.prob_node]
    simp only [Derivation.prob_eq, uses_relabel]
    simp only [← Derivation.prob_eq]
    have hch : ∀ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
        (ch y.1 y.2).prob (replicateCondRows P β) =
        ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget y.1 (ch y.1 y.2)).prob P /
          β y.1.1 y.1.2 := fun y => by
      rw [← ih y.1 y.2 (hsub y), mul_div_cancel_right₀ _ (hy y)]
    rw [Finset.prod_congr rfl fun y _ => hch y, Finset.prod_div_distrib]
    have hre : ∀ F : (Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S)) →
        ℝ,
        ∏ z : Σ S, Fin (G.mult x.1 e.1 S),
          F ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x e z) = ∏ y, F y :=
      fun F => Equiv.prod_comp _ F
    have hβz : ∏ z : Σ S, Fin (G.mult x.1 e.1 S), β z.1 (e.2 z) =
        ∏ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
          β y.1.1 y.1.2 :=
      hre fun y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S) =>
        β y.1.1 y.1.2
    rw [← hre fun y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S) =>
      ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget y.1 (ch y.1 y.2)).prob P]
    have hprod : ∏ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
        β y.1.1 y.1.2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => hy y
    rw [replicateCondRows_apply, hβz]
    field_simp
    rfl

/-- A derivation of the replicating duplication using only transition-consistent productions
forgets to a derivation evaluating to the state of its root copy. -/
theorem evalState_forget_replicate :
    ∀ (x : Σ _ : V, Q) (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x),
      (∀ u ∈ ρ.uses, u.2 ∈ 𝒜.transitionMask u.1) →
      𝒜.evalState ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ) =
        some x.2 := by
  intro x ρ
  induction ρ with
  | @node x e ch ih =>
    intro hT
    have hsub : ∀ y : Σ S, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e S),
        ∀ u ∈ (ch y.1 y.2).uses, u.2 ∈ 𝒜.transitionMask u.1 := fun y u hu =>
      hT u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨y, Finset.mem_univ _, hu⟩))
    have hroot : 𝒜.step x.1 e.1 e.2 = x.2 := by
      obtain ⟨R, q⟩ := x
      exact (𝒜.mem_transitionMask R q e.1 e.2).1 (hT _ (Multiset.mem_cons_self _ _))
    rw [GrammarCoarsening.Coarsening.forget_node]
    refine (𝒜.evalState_node_eq_some_iff e.1 (fun z =>
      GrammarCoarsening.relabel
        ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref_fst x e z)
        ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget
          ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x e z).1
          (ch ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x e z).1
            ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x e z).2))) x.2).2
      ⟨e.2, hroot, fun z => ?_⟩
    rw [𝒜.evalState_relabel]
    exact ih _ _ (hsub _)

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsubP : G.IsSubcriticalLaw P)
include hP hsubP

/-- **The conditional rows give a derivation of the constrained grammar the conditional probability
of its forgotten derivation**: `P(τ) / Σ_{q accepting} β(s, q)`. Here `P` is proper, strictly
positive and subcritical, and the constraint `𝒜` is not refused at the start `s`. -/
theorem prob_conditionalRows_of_constrainedForget (hpos : G.IsPositiveLaw P)
    (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    τ'.prob (𝒜.conditionalRows s hs P) =
      τ.prob P / ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q := by
  obtain ⟨q, ρ, h₁, -, h₃⟩ := 𝒜.exists_of_constrainedForget_eq_some s hs h
  have hgen : ∀ u ∈ ρ.uses, (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive
      𝒜.transitionMask u.1 := by
    intro u hu
    have hw : (⟨some u.1, u.2⟩ : Σ x, (productStart G Q s).Production x) ∈
        τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x) := by
      rw [h₁]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)
    obtain ⟨v, -, hvw⟩ := Multiset.mem_map.1 hw
    have hvg :=
      (productStart G Q s).isMaskProductive_of_mem_keptReachSet (𝒜.constraintKept s) _ v.1.2
    have hv1 : v.1.1 = some u.1 := congrArg Sigma.fst hvw
    rw [hv1] at hvg
    exact (𝒜.isMaskProductive_productStart_some_iff s).1 hvg
  have hβ : ∀ u ∈ ρ.uses, 𝒜.evalProb P u.1.1 u.1.2 ≠ 0 := fun u hu =>
    (𝒜.evalProb_pos_of_isMaskProductive hP hsubP hpos (hgen u hu)).ne'
  have hsq : 𝒜.evalProb P s q.1 ≠ 0 := by
    obtain ⟨u, hu, hu1⟩ := exists_mem_uses
      ρ
    have := hβ u hu
    rwa [hu1] at this
  have hT := prob_replicate_mul P (𝒜.evalProb P) ⟨s, q.1⟩ ρ hβ
  have key : τ.prob P = ρ.prob (replicateCondRows P (𝒜.evalProb P)) * 𝒜.evalProb P s q.1 := by
    subst h₃; exact hT.symm
  have e₁ : τ'.prob (𝒜.conditionalRows s hs P) =
      ((τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)).map
        fun v => 𝒜.conditionalRawRows s P v.1 v.2).prod := by
    rw [Derivation.prob_eq, Multiset.map_map]
    rfl
  have e₂ : ρ.prob (replicateCondRows P (𝒜.evalProb P)) =
      (ρ.uses.map fun u => 𝒜.conditionalRawRows s P (some u.1) u.2).prod := by
    rw [Derivation.prob_eq]
    rfl
  rw [e₁, h₁, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map, key]
  rw [show (ρ.uses.map ((fun v => 𝒜.conditionalRawRows s P v.1 v.2) ∘
      fun u => (⟨some u.1, u.2⟩ : Σ x, (productStart G Q s).Production x))).prod =
      (ρ.uses.map fun u => 𝒜.conditionalRawRows s P (some u.1) u.2).prod from rfl, ← e₂]
  change 𝒜.evalProb P s q.1 / _ * _ = _
  field_simp

end TreeAutomaton

end Skeleton

/-- **The probability of the image along a coarsening** is the probability of the derivation under
the pulled-back rows: each node of the image applies the image of the fine production. -/
theorem GrammarCoarsening.Coarsening.prob_forget {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) (Q : G.ProdFun) {R' : V'}
    (t' : G'.Derivation R') : PricedGrammars.Skeleton.Derivation.prob Q (c.forget
    R' t') = PricedGrammars.Skeleton.Derivation.prob (c.pullProdFun Q) t' := by
  rw [Skeleton.Derivation.prob_eq, Skeleton.Derivation.prob_eq, c.uses_forget,
    Multiset.map_map]
  rfl

end PricedGrammars
