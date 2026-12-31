/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ConstrainedForgetBijection

/-!
# The stages of forgetting the states of a constrained derivation

Constraining a grammar `G` by a deterministic bottom-up tree automaton `𝒜` builds the grammar
`G_𝒜`: the restriction of the product skeleton with a fresh start (`productStart`) along the
transitions (`constraintKept`), formed when the constraint is not refused at the start (`hs`).
Forgetting the states (`constrainedForget`) reads a derivation of `G_𝒜` back in `G`, in stages. This
file follows them, with no hypothesis on `G`: below the fresh root, where the stage sits at an
accepting state and follows the transitions, and below a surviving copy `⟨R, q⟩` of `G_𝒜`, where
they give a bijection onto the derivations of `G` from `R` evaluating to `q`.

## Main results

* `TreeAutomaton.constrainedForget_stages_of_not_refused` — with `[Nonempty Q]`: the stage of
  forgetting below the fresh root is defined, at an accepting state and follows the transitions
  (that forgetting is injective, that every accepted derivation is forgotten from one, and that
  forgetting is defined with an accepted image are `TreeAutomaton.constrainedForget_injective`,
  `TreeAutomaton.exists_constrainedForget_eq` and `TreeAutomaton.constrainedForget_isSome`, in
  `ConstrainedForgetBijection`).
* `TreeAutomaton.exists_copyChain_evalState`, `TreeAutomaton.evalState_copyChain`,
  `TreeAutomaton.exists_copyChain_eq`, `TreeAutomaton.copyChain_injective` — below a surviving copy
  `some x` of `G_𝒜`: the stages are defined on every derivation, its image evaluates to `x.2`,
  every derivation of `G` from `x.1` evaluating to `x.2` is reached, and the image determines the
  derivation.

## Modeling decisions

* **No hypothesis on `G`.** A derivation of the replicating duplication
  that follows the transitions is determined by the derivation it forgets to
  (`TreeAutomaton.forget_replicate_injective`), and forgets to one evaluating to its copy's state
  (`TreeAutomaton.evalState_forget_replicate`, in `ConstrainedForget`).
* **The copy stages are stated, not packaged.** Below a copy `some x` the forgetting is the chain
  of the restriction's coarsening onto the product skeleton with a fresh start, `addStartForget`
  at `x`, and the forgetful coarsening at `x`; each statement names the intermediate derivations
  `τ₁` and `ρ` of that chain, as `constrainedForget` does below its fresh root.
* **Nonempty states.** The forgetful coarsening of the replicating duplication needs
  `[Nonempty Q]`; the statements through it assume it.

## Scope

Derivation-level statements only: no charge, share vector or law appears. Every statement is about
the constrained grammar, formed under `hs`; below a copy it is stated at the copies that survive the
restriction. That the whole forgetting is injective, reaches every accepted derivation and keeps the
accumulated charge up to the start charge is proved in `ConstrainedForgetBijection`
(`constrainedForget_injective`, `exists_constrainedForget_eq` and
`exists_evalState_derivCharge_constrainedForget`).

## Tags

tree automaton, constraint, derivation, forgetful map
-/
@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-! ### Forgetting from the fresh start -/

/-- A derivation of the constrained grammar, read in the product skeleton with a fresh start,
applies only kept productions. Here the constraint of the tree automaton `𝒜` is not refused at the
start `s`. -/
private theorem uses_kept_forget (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {R : 𝒜.ConstrainedRule s hs} (τ' : (𝒜.constrainedGrammar s hs).Derivation R) :
    ∀ u ∈ (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget R τ').uses,
      u.2 ∈ 𝒜.constraintKept s u.1 := by
  intro u hu
  have h : (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget R τ').uses =
      τ'.uses.map fun v => (⟨v.1.1, v.2.1⟩ : Σ x, (productStart G Q s).Production x) :=
    GrammarCoarsening.Coarsening.uses_forget _ _ τ'
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 ((congrArg (fun m => u ∈ m) h).mp hu)
  exact ((mem_keptProductiveMask _ _).1 v.2.2).1

/-- The derivation below the fresh root of a derivation of the constrained grammar follows the
transitions. Here the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
private theorem transitions_of_addStartRoot (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs))
    {σ : Σ i : Q,
      (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation (stateTarget s i)}
    (h : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot (stateTarget s)
      (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget
        (𝒜.constrainedStart s hs) τ') rfl = some σ) :
    ∀ u ∈ σ.2.uses, u.2 ∈ 𝒜.transitionMask u.1 := by
  have hK := 𝒜.uses_kept_forget s hs τ'
  intro u hu
  have h₁ := uses_of_addStartRoot_eq_some _ h
  refine hK ⟨some u.1, u.2⟩ ((congrArg (fun m => _ ∈ m) h₁).mpr ?_)
  exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)

/-- The stage of forgetting a derivation of the grammar `G_𝒜` constrained by a tree automaton `𝒜`,
from its start, below the fresh root, when the constraint is not refused: it is defined, sits at an
accepting state and follows the transitions. -/
theorem constrainedForget_stages_of_not_refused (s : V) (hrefuse : ¬ 𝒜.IsConstrainRefused s)
    (τ' : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse)) :
    ∃ σ, (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot (stateTarget s)
        (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse)).forget
          (𝒜.constrainedStart s hrefuse) τ') rfl = some σ ∧
      σ.1 ∈ 𝒜.accepting ∧ ∀ u ∈ σ.2.uses, u.2 ∈ 𝒜.transitionMask u.1 := by
  have hK := 𝒜.uses_kept_forget s hrefuse τ'
  obtain ⟨σ, h⟩ := (ReplicatingDuplication.replicateGraph G fun _ => Q).exists_addStartRoot_eq_some
    (stateTarget s) _
  refine ⟨σ, h, hK ⟨none, σ.1⟩ ((congrArg (fun m => _ ∈ m) (uses_of_addStartRoot_eq_some _ h)).mpr
    (Multiset.mem_cons_self _ _)), 𝒜.transitions_of_addStartRoot s hrefuse τ' h⟩

/-! ### Forgetting below a copy -/

/-- Below a surviving copy of the constrained grammar, the derivation read below the fresh start
follows the transitions. Here the constraint of the tree automaton `𝒜` is not refused at the start
`s`. -/
private theorem transitions_copyChain (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (x : Σ _ : V, Q)
    {hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    (τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩) :
    ∀ u ∈ ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget (stateTarget s)
        (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ') x rfl).uses,
        u.2 ∈ 𝒜.transitionMask u.1 := by
  have hK := 𝒜.uses_kept_forget s hs τ'
  refine fun u hu => hK ⟨some u.1, u.2⟩ ?_
  have h₁ := uses_addStartForget (stateTarget s) (((productStart G Q s).restrictToKeptCoarsening
    (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ') x rfl
  refine (congrArg (fun m => _ ∈ m) h₁).mpr ?_
  exact Multiset.mem_map_of_mem _ hu

/-- **Below a surviving copy of the constrained grammar, the stages of forgetting are defined on
every derivation**, and the forgotten derivation evaluates to the copy's state. Here the constraint
of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem exists_copyChain_evalState (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (x : Σ _ : V, Q)
    (hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩) :
    ∃ (τ₁ : (productStart G Q s).Derivation (some x))
      (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x),
      ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ' = τ₁ ∧
      (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget (stateTarget s)
          τ₁ x rfl = ρ ∧
      𝒜.evalState ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ) =
        some x.2 := by
  have hT := 𝒜.transitions_copyChain s hs x τ'
  exact ⟨_, _, rfl, rfl, 𝒜.evalState_forget_replicate x _ hT⟩

/-- **Below a surviving copy of the constrained grammar, the forgotten derivation evaluates to the
copy's state.** Here the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem evalState_copyChain (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : Σ _ : V, Q}
    {hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩}
    {τ₁ : (productStart G Q s).Derivation (some x)}
    {ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x}
    (h₁ : ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ' = τ₁)
    (h₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
      (stateTarget s) τ₁ x rfl = ρ) :
    𝒜.evalState ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ) =
      some x.2 := by
  subst h₁ h₂
  exact 𝒜.evalState_forget_replicate x _ (𝒜.transitions_copyChain s hs x τ')

/-- **Below a surviving copy `some x`, every derivation of `G` from `x.1` evaluating to `x.2` is
forgotten from a derivation of `G_𝒜`.** Here `x` is the pair of a rule `x.1` and a state `x.2`, and
`G_𝒜` is the grammar constrained by the tree automaton `𝒜`, whose constraint is not refused at the
start `s`. -/
theorem exists_copyChain_eq (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (x : Σ _ : V, Q)
    (hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (τ : G.Derivation x.1) (hτ : 𝒜.evalState τ = some x.2) :
    ∃ (τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩)
      (τ₁ : (productStart G Q s).Derivation (some x))
      (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x),
      ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ' = τ₁ ∧
      (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget (stateTarget s)
          τ₁ x rfl = ρ ∧
      (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ = τ := by
  obtain ⟨R, q⟩ := x
  obtain ⟨ρ, hρT, hρ⟩ := 𝒜.exists_forget_replicate_eq τ q hτ
  let τ₁ : (productStart G Q s).Derivation (some ⟨R, q⟩) :=
    (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartEmbed (stateTarget s) ρ
  have hback : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
      (stateTarget s) τ₁ ⟨R, q⟩ rfl = ρ :=
    (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget_addStartEmbed
      (stateTarget s) ρ
  have hK : ∀ u ∈ τ₁.uses, u.2 ∈ 𝒜.constraintKept s u.1 := by
    rw [uses_addStartForget (stateTarget s) τ₁ ⟨R, q⟩ rfl, hback]
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hu
    exact hρT w hw
  obtain ⟨τ', hτ'⟩ := (productStart G Q s).exists_restrictToKeptCoarsening_forget_eq
    (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs) τ₁ hx
    (isMaskProductive_and_uses_mem_keptProductiveMask (𝒜.constraintKept s) τ₁ hK).2
  exact ⟨τ', τ₁, ρ, hτ', hback, hρ⟩

/-- **Below a surviving copy, the forgotten derivation determines the derivation of `G_𝒜`.** Here
`G_𝒜` is the grammar constrained by the tree automaton `𝒜`, whose constraint is not refused at the
start `s`. -/
theorem copyChain_injective (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : Σ _ : V, Q}
    {hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {τ'₁ τ'₂ : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩}
    {τ₁ τ₂ : (productStart G Q s).Derivation (some x)}
    {ρ₁ ρ₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x}
    (h₁ : ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ'₁ = τ₁)
    (h₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
      (stateTarget s) τ₁ x rfl = ρ₁)
    (h₁' : ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ'₂ = τ₂)
    (h₂' : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
      (stateTarget s) τ₂ x rfl = ρ₂)
    (h : (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ₁ =
      (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ₂) :
    τ'₁ = τ'₂ := by
  subst h₁ h₁' h₂ h₂'
  have hT₁ := 𝒜.transitions_copyChain s hs x τ'₁
  have hT₂ := 𝒜.transitions_copyChain s hs x τ'₂
  have hρρ := 𝒜.forget_replicate_injective x _ _ hT₁ hT₂ h
  have hττ := (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget_injective
    (stateTarget s) _ _ x rfl hρρ
  exact (productStart G Q s).injective_restrictToKeptCoarsening_forget (𝒜.constraintKept s) none
    _ _ hττ

end TreeAutomaton

end Skeleton

end PricedGrammars
