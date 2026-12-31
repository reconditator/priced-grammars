/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Forgetting the states is a bijection onto the accepted derivations

For a grammar `G` and a tree automaton whose constraint is not refused at the start,
forgetting the states (`constrainedForget`) is defined on every
derivation of the constrained grammar from its start, is injective, and its image is exactly the
set of derivations of `G` from the start that the automaton accepts. With the counts, the fresh
root adds one node and its start charge.

## Main definitions

* `Skeleton.addStartNode` — the derivation from a fresh start with a given root step.

## Main results

* `TreeAutomaton.constrainedForget_eq_some_iff` — the stages of forgetting: read in the product
  skeleton with a fresh start, drop the fresh root, forget the states.
* `TreeAutomaton.not_isConstrainRefused_of_isAcceptedBy` — an accepted derivation makes the
  constraint formed: it is not refused at the start.
* `TreeAutomaton.constrainedForget_isSome` — forgetting is defined, onto an accepted derivation,
  with no hypothesis on `G`.
* `TreeAutomaton.constrainedForget_injective` — forgetting is injective.
* `TreeAutomaton.exists_constrainedForget_eq` — every accepted derivation is forgotten from one.
* Forgetting removes exactly the fresh root (`TreeAutomaton.nodeCount_constrainedForget`, proved
  in `PricedGrammars.StructureChange.ConstrainedForget`).
* `TreeAutomaton.exists_evalState_derivCharge_constrainedForget` — forgetting keeps the
  accumulated charge, up to the start charge at the accepting state of the image.
* `Skeleton.exists_maskForget_eq_of_uses` — on any grammar and any kept set, a derivation all of
  whose productions are kept is the reading of a derivation of the kept subgraph.

## Modeling decisions

* **Every node applies a production.** Dropping the fresh root always succeeds, since a derivation
  of the constrained grammar applies a production at every node.
* **States are determined bottom-up.** A derivation of the replicating duplication that follows the
  transitions is determined by the derivation it forgets to: the copy of every node is the state of
  the forgotten subtree.

## Scope

Formed constraints: the constrained grammar exists only when the constraint is not refused at the
start (`hs`), which an accepted derivation from the start guarantees. `constrainedForget_isSome`,
injectivity, surjectivity onto the accepted derivations and the charge statements hold on every
input grammar.

## Tags

tree automaton, constraint, derivation, bijection, forgetful map
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Layers

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A derivation of a kept subgraph is read in the grammar.** -/
theorem exists_maskForget_eq_some (A : G.KeptSet) :
    ∀ {R : V} (τ : (G.maskSub A).Derivation R), ∃ σ, G.maskForget A τ = some σ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    have hs : ∀ S (k : Fin (G.mult R p.1 S)), (G.maskForget A (ch S k)).isSome := fun S k => by
      obtain ⟨σ, hσ⟩ := ih S k
      rw [hσ]; rfl
    exact ⟨.node p.1 fun S k => (G.maskForget A (ch S k)).get (hs S k), by
      simp only [maskForget, dif_pos hs]⟩

/-- **Reading a derivation of a kept subgraph in the grammar is injective.** -/
theorem maskForget_injective (A : G.KeptSet) :
    ∀ {R : V} (τ₁ τ₂ : (G.maskSub A).Derivation R) {σ : G.Derivation R},
      G.maskForget A τ₁ = some σ → G.maskForget A τ₂ = some σ → τ₁ = τ₂ := by
  intro R τ₁
  induction τ₁ with
  | @node R p₁ ch₁ ih =>
    intro τ₂ σ h₁' h₂'
    cases τ₂ with
    | node p₂ ch₂ =>
      simp only [maskForget] at h₁' h₂'
      split_ifs at h₁' h₂' with hs₁ hs₂
      cases h₁'
      obtain ⟨hp, hch⟩ := Derivation.node.inj (Option.some_injective _ h₂')
      have hp' : p₁ = p₂ := Subtype.ext hp.symm
      subst hp'
      have hch' := eq_of_heq hch
      congr 1
      funext S k
      have hk := congrFun (congrFun hch' S) k
      exact ih S k (ch₂ S k) (Option.some_get _).symm
        ((Option.some_get (hs₂ S k)).symm.trans (congrArg some hk))

/-- Every production applied by a derivation lies in the productive kept set. -/
theorem Derivation.mem_productiveMask_of_mem_uses :
    ∀ {R : V} (τ : G.Derivation R), ∀ u ∈ τ.uses, u.2 ∈ G.productiveMask u.1 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro u hu
    rw [Derivation.uses, Multiset.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [mem_productiveMask]
      intro S hS
      obtain ⟨k⟩ : Nonempty (Fin (G.mult R p S)) :=
        Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hS)
      exact G.isProductive_of_derivation (ch S k)
    · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.1 hu
      exact ih c.1 c.2 u hc

/-- **A derivation using kept productions only is read from the kept subgraph**. -/
theorem exists_maskForget_eq_of_uses (A : G.KeptSet) :
    ∀ {R : V} (τ : G.Derivation R), (∀ u ∈ τ.uses, u.2 ∈ A u.1) →
      ∃ σ : (G.maskSub A).Derivation R, G.maskForget A σ = some τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hA
    have hp : p ∈ A R := hA ⟨R, p⟩ (Multiset.mem_cons_self _ _)
    have hsub : ∀ S k, ∀ u ∈ (ch S k).uses, u.2 ∈ A u.1 := fun S k u hu =>
      hA u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨⟨S, k⟩, Finset.mem_univ _, hu⟩))
    choose σ hσ using fun S k => ih S k (hsub S k)
    refine ⟨.node (⟨p, hp⟩ : (G.maskSub A).Production R) fun S k => σ S k, ?_⟩
    have hs : ∀ S (k : Fin (G.mult R p S)), (G.maskForget A (σ S k)).isSome :=
      fun S k => by rw [hσ]; rfl
    simp only [maskForget, dif_pos hs]
    congr 2
    funext S k
    simp only [hσ, Option.get_some]

variable [DecidableEq V] {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)


/-- **Reading below a fresh start and back is the identity.** -/
theorem addStartForget_addStartEmbed : ∀ {R : V} (σ : G.Derivation R),
    G.addStartForget target (G.addStartEmbed target σ) R rfl = σ := by
  intro R σ
  induction σ with
  | @node R p ch ih =>
    rw [addStartEmbed]
    simp only [addStartForget]
    congr 1
    funext S k
    exact ih S k

/-- **Reading below a fresh start is injective.** -/
theorem addStartForget_injective :
    ∀ {x : Option V} (τ₁ τ₂ : (G.addStart target).Derivation x) (R : V) (hx : x = some R),
      G.addStartForget target τ₁ R hx = G.addStartForget target τ₂ R hx → τ₁ = τ₂ := by
  intro x τ₁
  induction τ₁ with
  | @node x p₁ ch₁ ih =>
    intro τ₂ R hx h
    subst hx
    cases τ₂ with
    | node p₂ ch₂ =>
      simp only [addStartForget] at h
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      subst hp
      have hch' := eq_of_heq hch
      congr 1
      funext S k
      cases S with
      | none => exact k.elim0
      | some S =>
        exact ih (some S) k (ch₂ (some S) k) S rfl (congrFun (congrFun hch' S) k)

/-- The reference of a fresh start production. -/
theorem eq_addStart_ref (i : ι) (S : Option V) (k : Fin ((G.addStart target).mult none i S)) :
    (⟨S, k⟩ : Σ S, Fin ((G.addStart target).mult none i S)) =
      ⟨some (target i), Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩ := by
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

/-- **A derivation from a fresh start has a root step.** -/
theorem exists_addStartRoot_eq_some (τ : (G.addStart target).Derivation none) :
    ∃ σ, G.addStartRoot target τ rfl = some σ := by
  cases τ with
  | node i ch =>
    exact ⟨_, rfl⟩

/-- **The root step of a derivation from a fresh start determines the derivation.** -/
theorem addStartRoot_injective (τ₁ τ₂ : (G.addStart target).Derivation none)
    {σ : Σ i : ι, G.Derivation (target i)} (h₁ : G.addStartRoot target τ₁ rfl = some σ)
    (h₂ : G.addStartRoot target τ₂ rfl = some σ) : τ₁ = τ₂ := by
  cases τ₁ with
  | node i₁ ch₁ =>
    cases τ₂ with
    | node i₂ ch₂ =>
      simp only [addStartRoot, Option.some.injEq] at h₁ h₂
      subst h₁
      obtain ⟨hi, hch⟩ := Sigma.mk.inj h₂
      change i₂ = i₁ at hi
      subst hi
      have hch' := G.addStartForget_injective target _ _ _ rfl (eq_of_heq hch).symm
      congr 1
      funext S k
      have := G.eq_addStart_ref target i₂ S k
      rw [Sigma.mk.inj_iff] at this
      obtain ⟨rfl, hk⟩ := this
      rw [eq_of_heq hk]
      exact hch'

/-- **The derivation from a fresh start with a given root step.** -/
noncomputable def addStartNode (i : ι) (σ : G.Derivation (target i)) :
    (G.addStart target).Derivation none :=
  .node (i : (G.addStart target).Production none) fun S k =>
    if h : S = some (target i) then GrammarCoarsening.relabel h.symm (G.addStartEmbed target σ)
    else ((show (G.addStart target).mult none i S = 0 from if_neg h) ▸ k).elim0

/-- The root step of `addStartNode`. -/
theorem addStartRoot_addStartNode (i : ι) (σ : G.Derivation (target i)) :
    G.addStartRoot target (G.addStartNode target i σ) rfl = some ⟨i, σ⟩ := by
  simp only [addStartNode, addStartRoot]
  congr
  exact G.addStartForget_addStartEmbed target σ

end Layers

/-- Relabelling is heterogeneously the identity. -/
theorem heq_relabel {V : Type*} [Fintype V] {G : Skeleton V} {U S : V} (h : U = S)
    (t : G.Derivation U) : HEq (GrammarCoarsening.relabel h t) t := by
  subst h; rfl

/-- Forgetting along a coarsening respects heterogeneous equality of derivations. -/
theorem heq_forget {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V}
    {G' : Skeleton V'} (c : GrammarCoarsening.Coarsening G' G) {w₁ w₂ : V'} (h : w₁ = w₂)
    {a : G'.Derivation w₁} {b : G'.Derivation w₂} (hab : HEq a b) :
    HEq (c.forget w₁ a) (c.forget w₂ b) := by
  subst h
  cases hab
  rfl

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **A derivation of the replicating duplication following the transitions is determined by the
derivation it forgets to.** -/
theorem forget_replicate_injective :
    ∀ (x : Σ _ : V, Q)
      (ρ₁ ρ₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x),
      (∀ u ∈ ρ₁.uses, u.2 ∈ 𝒜.transitionMask u.1) →
      (∀ u ∈ ρ₂.uses, u.2 ∈ 𝒜.transitionMask u.1) →
      (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ₁ =
        (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ₂ → ρ₁ = ρ₂ := by
  intro x ρ₁
  induction ρ₁ with
  | @node x e₁ ch₁ ih =>
    intro ρ₂ hT₁ hT₂ h
    cases ρ₂ with
    | node e₂ ch₂ =>
      have hsub₁ : ∀ y : Σ S,
          Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e₁ S),
          ∀ u ∈ (ch₁ y.1 y.2).uses, u.2 ∈ 𝒜.transitionMask u.1 := fun y u hu =>
        hT₁ u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨y, Finset.mem_univ _, hu⟩))
      have hsub₂ : ∀ y : Σ S,
          Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e₂ S),
          ∀ u ∈ (ch₂ y.1 y.2).uses, u.2 ∈ 𝒜.transitionMask u.1 := fun y u hu =>
        hT₂ u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨y, Finset.mem_univ _, hu⟩))
      rw [GrammarCoarsening.Coarsening.forget_node, GrammarCoarsening.Coarsening.forget_node] at h
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      obtain ⟨p, c₁⟩ := e₁
      obtain ⟨p₂, c₂⟩ := e₂
      change p = p₂ at hp
      subst hp
      have hF := eq_of_heq hch
      have hc : c₁ = c₂ := by
        funext z
        have h1 := 𝒜.evalState_forget_replicate _ _
          (hsub₁ ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₁⟩ z))
        have h2 := 𝒜.evalState_forget_replicate _ _
          (hsub₂ ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₂⟩ z))
        have hz := congrArg 𝒜.evalState (congrFun (congrFun hF z.1) z.2)
        exact Option.some_injective _ (((𝒜.evalState_relabel _ _).trans h1).symm.trans
          (hz.trans ((𝒜.evalState_relabel _ _).trans h2)))
      subst hc
      congr 1
      have hall : ∀ z : Σ S, Fin (G.mult x.1 p S),
          ch₁ ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₁⟩ z).1
              ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₁⟩ z).2 =
            ch₂ ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₁⟩ z).1
              ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x ⟨p, c₁⟩ z).2 := by
        intro z
        have hz := congrFun (congrFun hF z.1) z.2
        exact ih _ _ _ (hsub₁ _) (hsub₂ _) (GrammarCoarsening.relabel_inj _ hz)
      funext w k
      have := hall (((ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref x
        ⟨p, c₁⟩).symm ⟨w, k⟩)
      rwa [Equiv.apply_symm_apply] at this

/-- **Every derivation from a rule `R` evaluating to a state `q` is forgotten from a derivation of
the replicating duplication at `⟨R, q⟩` following the transitions.** -/
theorem exists_forget_replicate_eq :
    ∀ {R : V} (τ : G.Derivation R) (q : Q), 𝒜.evalState τ = some q →
      ∃ ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation ⟨R, q⟩,
        (∀ u ∈ ρ.uses, u.2 ∈ 𝒜.transitionMask u.1) ∧
        (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget ⟨R, q⟩ ρ = τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q hq
    obtain ⟨c, hc, hch⟩ := (𝒜.evalState_node_eq_some_iff p (fun z => ch z.1 z.2) q).1 hq
    choose ρ hρT hρ using fun z : Σ S, Fin (G.mult R p S) => ih z.1 z.2 (c z) (hch z)
    let e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production ⟨R, q⟩ := ⟨p, c⟩
    let sl := (ReplicatingDuplication.replicateCoarsening G fun _ => Q).ref ⟨R, q⟩ e
    have hw : ∀ y : Σ w, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult ⟨R, q⟩
        e w), (⟨(sl.symm y).1, c (sl.symm y)⟩ : Σ _ : V, Q) = y.1 := fun y =>
      congrArg Sigma.fst (sl.apply_symm_apply y)
    refine ⟨.node e fun w k => GrammarCoarsening.relabel (hw ⟨w, k⟩) (ρ (sl.symm ⟨w, k⟩)),
      ?_, ?_⟩
    · intro u hu
      rw [Derivation.uses, Multiset.mem_cons] at hu
      rcases hu with rfl | hu
      · exact (𝒜.mem_transitionMask R q p c).2 hc
      · obtain ⟨y, -, hy⟩ := Multiset.mem_sum.1 hu
        rw [uses_relabel] at hy
        exact hρT _ u hy
    · rw [GrammarCoarsening.Coarsening.forget_node]
      change Derivation.node p _ = Derivation.node p ch
      congr 1
      funext S i
      refine eq_of_heq ((heq_relabel _ _).trans ?_)
      have hA : HEq (GrammarCoarsening.relabel (hw (sl ⟨S, i⟩)) (ρ (sl.symm (sl ⟨S, i⟩))))
          (ρ ⟨S, i⟩) := (heq_relabel _ _).trans (congr_arg_heq ρ (sl.symm_apply_apply _))
      exact (heq_forget _ rfl hA).trans (heq_of_eq (hρ ⟨S, i⟩))

/-- **An accepted derivation makes the constraint formed**: the constraint is not refused at the
start of an accepted derivation. -/
theorem not_isConstrainRefused_of_isAcceptedBy {s : V} {τ : G.Derivation s}
    (hτ : 𝒜.IsAcceptedBy τ) : ¬ 𝒜.IsConstrainRefused s :=
  fun h => (𝒜.isConstrainRefused_iff s).1 h ⟨τ, hτ⟩

/-- **The stages of forgetting the states**, as an equivalence: read in the product skeleton with a
fresh start, drop the fresh root, forget the states. Here the constraint of the tree automaton `𝒜`
is not refused at the start `s`. -/
theorem constrainedForget_eq_some_iff (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs))
    (τ : G.Derivation s) :
    𝒜.constrainedForget s hs τ' = some τ ↔
      ∃ σ, (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot (stateTarget s)
          (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget
            (𝒜.constrainedStart s hs) τ') rfl = some σ ∧
        (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget
          (stateTarget s σ.1) σ.2 = τ := by
  unfold constrainedForget
  exact Option.map_eq_some_iff

/-- The derivation below the fresh root of a derivation of the constrained grammar, read in the
product skeleton with a fresh start, applies only transitions, from an accepting state. Here the
constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
private theorem transitions_of_addStartRoot (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs))
    {σ : Σ i : Q,
      (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation (stateTarget s i)}
    (h : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot (stateTarget s)
      (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget
        (𝒜.constrainedStart s hs) τ') rfl = some σ) :
    σ.1 ∈ 𝒜.accepting ∧ ∀ u ∈ σ.2.uses, u.2 ∈ 𝒜.transitionMask u.1 := by
  have h₁ : (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)) =
      ⟨none, σ.1⟩ ::ₘ σ.2.uses.map (fun u => ⟨some u.1, u.2⟩) :=
    (GrammarCoarsening.Coarsening.uses_forget _ _ τ').symm.trans
      (uses_of_addStartRoot_eq_some _ h)
  have hkept : ∀ w ∈ τ'.uses.map fun u =>
      (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x), w.2 ∈ 𝒜.constraintKept s w.1 := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hw
    exact ((mem_keptProductiveMask _ _).1 v.2.2).1
  refine ⟨hkept ⟨none, σ.1⟩ (by rw [h₁]; exact Multiset.mem_cons_self _ _), fun u hu => ?_⟩
  refine hkept ⟨some u.1, u.2⟩ ?_
  rw [h₁]
  exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)

/-- **Forgetting is defined on every derivation of the constrained grammar from its start, onto an
accepted derivation**, when the constraint is not refused; no hypothesis on `G`. -/
theorem constrainedForget_isSome (s : V) (hrefuse : ¬ 𝒜.IsConstrainRefused s)
    (τ' : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse)) :
    ∃ τ, 𝒜.constrainedForget s hrefuse τ' = some τ ∧ 𝒜.IsAcceptedBy τ := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (𝒜.constrainedForget_isSome_formed s hrefuse τ')
  obtain ⟨σ, h, hστ⟩ := (𝒜.constrainedForget_eq_some_iff s hrefuse τ' τ).1 hτ
  obtain ⟨hacc, hT⟩ := 𝒜.transitions_of_addStartRoot s hrefuse τ' h
  refine ⟨τ, hτ, σ.1, hacc, ?_⟩
  rw [← hστ]
  exact 𝒜.evalState_forget_replicate _ σ.2 hT

/-- **Forgetting the states is injective.** Here the constraint of the tree automaton `𝒜` is not
refused at the start `s`. -/
theorem constrainedForget_injective (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ₁ τ₂ : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)}
    {τ : G.Derivation s} (h₁ : 𝒜.constrainedForget s hs τ₁ = some τ)
    (h₂ : 𝒜.constrainedForget s hs τ₂ = some τ) : τ₁ = τ₂ := by
  obtain ⟨σ, hσ, hτ⟩ := (𝒜.constrainedForget_eq_some_iff s hs τ₁ τ).1 h₁
  obtain ⟨σ', hσ', hτ'⟩ := (𝒜.constrainedForget_eq_some_iff s hs τ₂ τ).1 h₂
  have hT := (𝒜.transitions_of_addStartRoot s hs τ₁ hσ).2
  have hT' := (𝒜.transitions_of_addStartRoot s hs τ₂ hσ').2
  have e₁ := 𝒜.evalState_forget_replicate _ σ.2 hT
  have e₂ := 𝒜.evalState_forget_replicate _ σ'.2 hT'
  have hq : σ.1 = σ'.1 := by
    have := (e₁.symm.trans (congrArg 𝒜.evalState (hτ.trans hτ'.symm))).trans e₂
    exact Option.some_injective _ this
  obtain ⟨q, σ₂⟩ := σ
  obtain ⟨q', σ₂'⟩ := σ'
  change q = q' at hq
  subst hq
  have hσσ : σ₂ = σ₂' :=
    𝒜.forget_replicate_injective _ σ₂ σ₂' hT hT' (hτ.trans hτ'.symm)
  subst hσσ
  exact (productStart G Q s).injective_restrictToKeptCoarsening_forget (𝒜.constraintKept s) none
    _ _ ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot_injective
      (stateTarget s) _ _ hσ hσ')

/-- **Every accepted derivation is forgotten from a derivation of the constrained grammar**,
which is formed since the derivation is accepted. -/
theorem exists_constrainedForget_eq (s : V) (τ : G.Derivation s)
    (hτ : 𝒜.IsAcceptedBy τ) :
    ∃ τ' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_isAcceptedBy hτ)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_isAcceptedBy hτ)),
      𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_isAcceptedBy hτ) τ' = some τ := by
  have hs := 𝒜.not_isConstrainRefused_of_isAcceptedBy hτ
  obtain ⟨q, hq, he⟩ := id hτ
  obtain ⟨ρ, hρT, hρ⟩ := 𝒜.exists_forget_replicate_eq τ q he
  let σ₁ := (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartNode
    (stateTarget s) q ρ
  have hroot := (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot_addStartNode
    (stateTarget s) q ρ
  have hK : ∀ u ∈ σ₁.uses, u.2 ∈ 𝒜.constraintKept s u.1 := by
    rw [uses_of_addStartRoot_eq_some _ hroot]
    intro u hu
    rw [Multiset.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hq
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hu
      exact hρT w hw
  obtain ⟨τ', hτ'⟩ := (productStart G Q s).exists_restrictToKeptCoarsening_forget_eq
    (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs) σ₁
    (𝒜.constrainedStart s hs).2
    (isMaskProductive_and_uses_mem_keptProductiveMask (𝒜.constraintKept s) σ₁ hK).2
  refine ⟨τ', (𝒜.constrainedForget_eq_some_iff s hs τ' τ).2 ⟨⟨q, ρ⟩, ?_, hρ⟩⟩
  rw [show ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget (𝒜.constrainedStart s hs)
    τ' = σ₁ from hτ']
  exact hroot

/-- **Forgetting the states keeps the accumulated charge**: a derivation `τ'` of the constrained
grammar forgotten onto `τ` has, for every start charge `γ₀` on the accepting states, an accepting
state `q` that `τ` evaluates to, and its accumulated charge under the charge carried by copying is
`γ₀ q` plus that of `τ`. Here the constraint of the tree automaton `𝒜` is not refused at the start
`s`. -/
theorem exists_evalState_derivCharge_constrainedForget (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (γ : G.ProdFun)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) (γ₀ : Q → ℝ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting},
      𝒜.evalState τ = some q.1 ∧
      BlockLift.derivCharge (𝒜.constrainedCharge s hs γ γ₀) τ' =
        γ₀ q.1 + BlockLift.derivCharge γ τ := by
  obtain ⟨q, ⟨ρ, hρT, hρ⟩, hw⟩ := 𝒜.derivCharge_constrainedForget s hs γ γ₀ h
  refine ⟨q, ?_, hw⟩
  rw [← hρ]
  exact 𝒜.evalState_forget_replicate _ ρ hρT

end TreeAutomaton


section

open MeasureTheory
open scoped ENNReal
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A masked derivation keeps its probability when read back**: under the rows of `Q` read at the
kept productions, a derivation of the masked skeleton that reads back to `τ` in `G` has the
probability of `τ` under `Q`. -/
theorem prob_restrict_of_maskForget (Q : G.ProdFun) (A : G.KeptSet) {R : V}
    (t : (G.maskSub A).Derivation R) {τ : G.Derivation R} (h : G.maskForget A t = some τ) :
    t.prob (fun R (p : (G.maskSub A).Production R) => Q R p.1) = τ.prob Q := by
  rw [Derivation.prob_eq, Derivation.prob_eq, uses_maskForget A t h, Multiset.map_map]
  rfl

end

end Skeleton

end PricedGrammars
