/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstraintProduct
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedForgetStages

/-!
# Constraining twice: the iterated constraint and the product constraint

Constraining a grammar `G` by an automaton `𝒜` gives `G_𝒜`; reading a second automaton `ℬ` on it
(`TreeAutomaton.readOn`) and constraining again gives the iterated constraint. This file relates it
to the constraint of `G` by the product `𝒜 × ℬ`: a copy of the iterated constraint is
mask-productive exactly when the corresponding copy of the product constraint is, exactly when some
derivation of `G` evaluates to both states; and the iterated constraint is refused exactly when the
product constraint is, exactly when no derivation of `G` from the start is accepted by both
automata. The results are stated for every grammar `G`, every pair of automata and every formed
constraint `G_𝒜` (it is not refused, `hs`), over automata with at least one state (`[Nonempty Q₁]`,
and `[Nonempty Q₂]` where the iterated constraint is formed).

## Main results

* `TreeAutomaton.evalState_readOn_some`, `isAcceptedBy_readOn_some_iff` — a derivation of `G_𝒜` from
  a surviving copy `some x` evaluates under `TreeAutomaton.readOn` as its forgotten derivation (the
  stages `restrictToKeptCoarsening … forget`, `addStartForget`, `forget` below the copy) evaluates
  under `ℬ`, and is accepted exactly when the forgotten derivation is.
* `TreeAutomaton.isMaskProductive_readOn_productStart_some_iff` — the copy of `q′` over the
  surviving copy `some ⟨R, q⟩` of `G_𝒜`, in the product skeleton with the fresh start of the
  iterated constraint, is mask-productive along its transition kept family iff some derivation
  of `G` from `R` evaluates to `q` under `𝒜` and to `q′` under `ℬ` (the single-automaton fact
  is
  `PricedGrammars.StructureChange.ConstrainRefusal`'s
  `TreeAutomaton.isMaskProductive_productStart_some_iff_exists`,
  the product's copy `PricedGrammars.StructureChange.ConstraintProduct`'s
  `TreeAutomaton.isMaskProductive_prod_productStart_some_iff`).
* `TreeAutomaton.exists_isAcceptedBy_readOn_iff` — some derivation of `G_𝒜` from its start
  `constrainedStart` is accepted by `TreeAutomaton.readOn` iff some derivation of `G` from `s`
  is accepted by both automata.
* `TreeAutomaton.isConstrainRefused_readOn_iff` — the iterated constraint is refused iff the
  product constraint is, which is refused iff no derivation is accepted by both
  (`PricedGrammars.StructureChange.ConstraintProduct`'s
  `TreeAutomaton.isConstrainRefused_prod_iff`).

## Modeling decisions

* **Refusal is read on the product skeleton with the fresh start.** `IsConstrainRefused` is
  non-generation of the fresh start of `productStart` along the transition kept family
  `constraintKept`; `G_𝒜` (`constrainedGrammar`, the restriction along that family) is formed
  only when it is not refused (`hs`), so every statement takes `hs`, and the iterated
  constraint is `TreeAutomaton.readOn` read at the start `constrainedStart` of `G_𝒜`. When `G_𝒜`
  is refused, `G_𝒜` is not formed and `ℬ` is not read on it; the product constraint is then
  refused too (`PricedGrammars.StructureChange.ConstraintProduct`'s
  `TreeAutomaton.isConstrainRefused_prod_of_isConstrainRefused`).
* **Automata have a state.** The product skeleton with a fresh start has one fresh production per
  state, so forming `G_𝒜` takes `[Nonempty Q₁]`, and constraining it again takes `[Nonempty Q₂]`;
  every statement carries the instances its constraints take.

## Scope

Generation, acceptance and refusal only. The isomorphism of the two state grammars and the
forgetting of states through the fresh layers (with the charge it adds) are proved in
`PricedGrammars.StructureChange.IteratedConstraintIso`; the two constrained grammars are
not isomorphic as wholes, since their fresh layers differ. No statement on share vectors or laws
of the iterated constraint is made here.

## Tags

tree automaton, product automaton, iterated constraint, refusal, productive rule
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

variable {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂)

/-- **Below a copy, `ℬ` read on `G_𝒜` evaluates a derivation as `ℬ` evaluates its forgotten
derivation.** Here `G_𝒜` is the grammar constrained by the automaton `𝒜`, and the constraint by `𝒜`
is not refused; `ℬ` is a second automaton on `G`. -/
theorem evalState_readOn_some (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) {x : Σ _ : V, Q₁}
    {hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩}
    {τ₁ : (productStart G Q₁ s).Derivation (some x)}
    {ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).Derivation x}
    (h₁ : ((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ' = τ₁)
    (h₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).addStartForget
      (stateTarget s) τ₁ x rfl = ρ) :
    (𝒜.readOn ℬ s hs).evalState τ' =
      ℬ.evalState ((ReplicatingDuplication.replicateCoarsening G fun _ => Q₁).forget x ρ) := by
  subst h₁ h₂
  exact (evalState_pullback _ _ τ').trans
    ((evalState_onAddStart_some _ _ _ x rfl).trans (ℬ.evalState_readOnState Q₁ _))

/-- **Below a copy, a derivation of `G_𝒜` is accepted by `ℬ` read on it iff its forgotten derivation
is accepted by `ℬ`.** Here `G_𝒜` is the grammar constrained by the automaton `𝒜`, and the constraint
by `𝒜` is not refused; `ℬ` is a second automaton on `G`. -/
theorem isAcceptedBy_readOn_some_iff (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) {x : Σ _ : V, Q₁}
    {hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {τ' : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, hx⟩}
    {τ₁ : (productStart G Q₁ s).Derivation (some x)}
    {ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).Derivation x}
    (h₁ : ((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ' = τ₁)
    (h₂ : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).addStartForget
      (stateTarget s) τ₁ x rfl = ρ) :
    (𝒜.readOn ℬ s hs).IsAcceptedBy τ' ↔
      ℬ.IsAcceptedBy ((ReplicatingDuplication.replicateCoarsening G fun _ => Q₁).forget x ρ) := by
  simp only [IsAcceptedBy, evalState_readOn_some _ _ _ hs h₁ h₂]
  rfl

/-- **Some derivation of `G_𝒜` from its start is accepted by `ℬ` read on it iff some derivation of
`G` from `s` is accepted by both automata.** Here `G_𝒜` is the grammar constrained by the automaton
`𝒜`, and the constraint by `𝒜` is not refused at the start `s`. -/
theorem exists_isAcceptedBy_readOn_iff (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    (∃ τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs),
        (𝒜.readOn ℬ s hs).IsAcceptedBy τ') ↔
      ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ ℬ.IsAcceptedBy τ := by
  constructor
  · rintro ⟨τ', hτ'⟩
    obtain ⟨q', hq'a, hq'⟩ := hτ'
    obtain ⟨τ, hτ, hacc⟩ := 𝒜.constrainedForget_isSome s hs τ'
    exact ⟨τ, hacc, (𝒜.isAcceptedBy_readOn_iff ℬ s hs hτ).1 ⟨q', hq'a, hq'⟩⟩
  · rintro ⟨τ, hA, hB⟩
    obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hA
    exact ⟨τ', (𝒜.isAcceptedBy_readOn_iff ℬ s hs hτ').2 hB⟩

variable [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]

/-- **The copy `⟨⟨some ⟨R, q⟩, _⟩, q′⟩` of the iterated constraint is mask-productive iff some
derivation of `G` from `R` evaluates to `q` under `𝒜` and to `q′` under `ℬ`.** Here the iterated
constraint reads the automaton `ℬ` on the grammar constrained by `𝒜`, the constraint by `𝒜` is not
refused, and `⟨R, q⟩` is a copy that survives in that grammar. -/
theorem isMaskProductive_readOn_productStart_some_iff (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂) :
    (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).IsMaskProductive
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
        (some ⟨⟨some x, hx⟩, q'⟩) ↔
      ∃ τ : G.Derivation x.1, 𝒜.evalState τ = some x.2 ∧ ℬ.evalState τ = some q' := by
  rw [isMaskProductive_productStart_some_iff_exists]
  constructor
  · rintro ⟨τ', hτ'⟩
    obtain ⟨τ₁, ρ, h₁, h₂, hA⟩ := 𝒜.exists_copyChain_evalState s hs x hx τ'
    exact ⟨_, hA, (𝒜.evalState_readOn_some ℬ s hs h₁ h₂).symm.trans hτ'⟩
  · rintro ⟨τ, hA, hB⟩
    obtain ⟨τ', τ₁, ρ, h₁, h₂, hρ⟩ := 𝒜.exists_copyChain_eq s hs x hx τ hA
    exact ⟨τ', (𝒜.evalState_readOn_some ℬ s hs h₁ h₂).trans (hρ ▸ hB)⟩

/-- **The iterated constraint is refused iff the product constraint is.** Here the iterated
constraint reads the automaton `ℬ` on the grammar constrained by `𝒜`, the constraint by `𝒜` is not
refused, and the product constraint is that by `𝒜 × ℬ`. -/
theorem isConstrainRefused_readOn_iff (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs) ↔
      (𝒜.prod ℬ).IsConstrainRefused s := by
  rw [isConstrainRefused_iff, isConstrainRefused_prod_iff, exists_isAcceptedBy_readOn_iff]

end TreeAutomaton

end Skeleton

end PricedGrammars
