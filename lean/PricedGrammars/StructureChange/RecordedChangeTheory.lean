/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.SynchronizedState

/-!
# Composite round trips return the pricing; runs and refusal of synchronised grammars

Two short consequences of the recorded-change contract and of the synchronisation construction,
each the combination of results proved separately.

For recorded changes `G ⇝ G'` and `G' ⇝ G₂`, the first keeping a preconditioned, productive grammar
preconditioned: when the first change returns the shares `m` in a round trip at KEEP and the second
returns the first change's keep vector in a round trip at KEEP, the composite change returns, along
the first change's isomorphism `G ≅ G''`, the shares `m`, the solved charges and the pricing output
at `m`, under every naming-invariant cost family on a `G` admissible at the family's charge.

For the state synchronizer of a grammar `G` (one copy of each rule per state): at the transition
kept set of a tree automaton and at the two depth kept sets, a derivation of `G` has at most one
run from each state, and the derivations that have one are described exactly. For every
synchronizer: the synchronised grammar at a start copy is refused exactly when no derivation of
`G` has a run from it, exactly when the start copy derives no derivation of the
synchronised skeleton applying only kept productions, and is otherwise preconditioned
and productive.

## Main results

- `Skeleton.RecordedChange.comp_roundTrip_keep_pricing`: for a naming-invariant family and a `G`
  admissible at the family's charge, KEEP–KEEP round trips of two recorded changes (the first
  returning `m`, the second returning the first's keep vector) make the composite return `m`, the
  solved charges and the pricing output along the first change's `G ≅ G''`, where the first change
  keeps a preconditioned, productive grammar preconditioned. The intermediate charges `γmid`,
  `γmid''`, `γ₂`, `γ''` are arbitrary.
- `Skeleton.run_transitionMask_theory`: on `G`, for a tree automaton, a run at the
  transition kept set is unique and exists iff the derivation evaluates to its state.
- `Skeleton.run_depthMask_theory`: on `G`, a run at the depth kept set of the bound `K` from depth
  `d` is unique and exists iff the height plus `d` is at most `K`.
- `Skeleton.run_fullMask_theory`: on `G`, a run at the full kept set of the bound `K` from depth `d`
  is unique and exists iff every terminal production of the derivation sits at the deepest level
  (`Derivation.LeafLevel K d`).
- `Skeleton.Synchronizer.atStart_refusal_kept`: on `G`, at every kept set and
  start copy, refusal is the absence of a derivation with a run and the absence of a
  derivation of the synchronised skeleton within the kept set; an unrefused synchronised grammar,
  formed at the proof that it is not refused, is preconditioned at its start and
  productive.

## Modeling decisions

- A recorded change, its round trip and its composite are `Skeleton.RecordedChange`,
  `RecordedChange.RoundTrip` and `RecordedChange.comp`; the composite's inverse is the first
  change's, so its return isomorphism is the first change's `undo`, and the pricing returned is read
  at the images of the rules and productions of `G` under it.
- The share record of the round trip is written at the family's charge on `G`; the charges on `G'`,
  `G₂` and `G''` are any production functions (the pricing returned does not read them).
- Runs are the dependent type `Synchronizer.Run` of state labellings agreeing with the kept set;
  "unique" is `Subsingleton` of that type and "exists" is `Nonempty`. The depths are `Fin K`.
- Refusal is the failure of `IsMaskProductive` of the synchronised skeleton along the kept set at
  the start copy (the start copy does not derive within the kept set); a derivation stays within
  the kept set when every production it applies (`Derivation.uses`) is kept. "Admissible" for the
  synchronised grammar is read on its skeleton:
  preconditioned at the start of the restriction along the kept set (`keptStart`),
  productive. The synchronised grammar exists only where it is not refused, so its
  clause is stated for every proof of non-refusal.

## Scope

- The composite result is claimed at KEEP for both changes only; a composite's round trip at LAW is
  not covered (the composite offers no law vector). The family must be naming-invariant, `G`
  admissible at its charge, and the first change must keep a preconditioned, productive grammar
  preconditioned; nothing is said for other charges.
- Positivity of a charge on the synchronised grammar is not addressed; admissibility is stated for
  the skeleton only.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

universe u v₁ v₂ w₁ w₂

namespace RecordedChange

variable {V V' V'' V₂ V₂'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [Fintype V₂]
  [Fintype V₂''] {G : Skeleton V} {s : V} {G' : Skeleton V'} {s' : V'}
  {G'' : Skeleton V''} {s'' : V''}

/-- **Composites at KEEP return the pricing.** Under a naming-invariant family, on a `G` admissible
at the family's charge: when the first change returns `m` in a KEEP–KEEP round trip (its share
record written at the family's charge, handing on `k`) and the second change returns `k` in a
KEEP–KEEP round trip, the composite hands on a vector at KEEP whose inverse hands back a `k''` that
reads `m` along the first change's `G ≅ G''`, with the solved charges and the pricing output of `G`
at `m`. Here the first change keeps a preconditioned, productive grammar preconditioned. -/
theorem comp_roundTrip_keep_pricing [DecidableEq V] [DecidableEq V''] {Rec₁ : Type v₁}
    {SRec₁ : Type w₁} (C₁ : RecordedChange G s G' s' G'' s'' Rec₁ SRec₁)
    {G₂ : Skeleton V₂} {s₂ : V₂} {G₂'' : Skeleton V₂''} {s₂'' : V₂''}
    {Rec₂ : Type v₂} {SRec₂ : Type w₂}
    (C₂ : RecordedChange G' s' G₂ s₂ G₂'' s₂'' Rec₂ SRec₂) (γmid : G'.ProdFun)
    (γmid'' : G₂''.ProdFun)
    (hpre : G.IsPreconditioned s → G.Productive → G'.IsPreconditioned s')
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) {m : G.ProdFun} {γ₂ : G₂.ProdFun}
    {γ'' : G''.ProdFun} {k : G'.ProdFun}
    (hk : handOn (C₁.offer γmid ((𝓕.family V).charge G) m) .keep = some k)
    (h₁ : C₁.RoundTrip .keep .keep ((𝓕.family V).charge G) m γmid γ'')
    (h₂ : C₂.RoundTrip .keep .keep γmid k γ₂ γmid'') :
    ∃ k'' : G''.ProdFun,
      (∃ k₂, handOn ((C₁.comp C₂ γmid γmid'' hpre).offer γ₂ ((𝓕.family V).charge G) m) .keep =
          some k₂ ∧
        handOn ((C₁.comp C₂ γmid γmid'' hpre).undoOffer
          ((C₁.comp C₂ γmid γmid'' hpre).shareRecord ((𝓕.family V).charge G) m) γ'' γ₂ k₂)
          .keep = some k'') ∧
      (∀ (R : V) (p : G.Production R), k'' (C₁.undo.ruleEquiv R) (C₁.undo.productionEquiv R p) = m R
          p) ∧
      (∀ R : V, G''.chargedLfp ((𝓕.family V'').charge G'') k'' (C₁.undo.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ∀ (R : V) (p : G.Production R),
        G''.chart ((𝓕.family V'').charge G'') k'' (C₁.undo.ruleEquiv R) (C₁.undo.productionEquiv R
            p) =
          G.chart ((𝓕.family V).charge G) m R p :=
  (C₁.comp C₂ γmid γmid'' hpre).roundTrip_pricing 𝓕 h𝓕 hadm
    (C₁.comp_roundTrip_keep C₂ γmid γmid'' hpre hk h₁ h₂).2.2

end RecordedChange

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **CONSTRAIN: runs.** On `G`, for a tree automaton `𝒜`, a derivation has at most
one run of the state synchronizer at the transition kept set from each state `q`, and has one iff
it evaluates to `q`. -/
theorem run_transitionMask_theory {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) :
    ∀ (R : V) (τ : G.Derivation R) (q : Q),
      Subsingleton ((G.stateSynchronizer Q).Run 𝒜.transitionMask R τ q) ∧
      (Nonempty ((G.stateSynchronizer Q).Run 𝒜.transitionMask R τ q) ↔
        𝒜.evalState τ = some q) :=
  fun R τ q =>
    ⟨run_transitionMask_subsingleton 𝒜 R τ q,
      run_transitionMask_nonempty_iff 𝒜 τ q⟩

/-- **The depth limit: runs.** On `G`, a derivation has at most one run of the state synchronizer at
the depth kept set of the bound `K` from each depth `d`, and has one iff its height plus `d` is at
most `K`. -/
theorem run_depthMask_theory (K : ℕ) [NeZero K] :
    ∀ (R : V) (τ : G.Derivation R) (d : Fin K),
      Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) R τ d) ∧
      (Nonempty ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) R τ d) ↔
        DerivationLaw.height τ + (d : ℕ) ≤ K) :=
  fun R τ d => ⟨run_depthMask_subsingleton K R τ d, run_depthMask_nonempty_iff K τ d⟩

/-- **The full depth limit: runs.** On `G`, a derivation has at most one run of the state
synchronizer at the full kept set of the bound `K` from each depth `d`, and has one iff every node
of it applying a terminal production lies `K - 1 - d` below its root. -/
theorem run_fullMask_theory (K : ℕ) [NeZero K] :
    ∀ (R : V) (τ : G.Derivation R) (d : Fin K),
      Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) R τ d) ∧
      (Nonempty ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) R τ d) ↔
        τ.LeafLevel K (d : ℕ)) :=
  fun R τ d => ⟨run_fullMask_subsingleton K R τ d, run_fullMask_nonempty_iff K τ d⟩

namespace Synchronizer

omit [DecidableEq V] in
/-- **Refusal of a synchronised grammar, three ways.** The synchronised grammar at the start copy
`x₀` is refused iff no derivation of `G` from the rule of `x₀` has a run from its state, iff `x₀`
has no derivation of the synchronised skeleton applying only productions of the kept family `κ`;
otherwise it is formed (at the proof that `x₀` derives within `κ`) and is preconditioned at its
start and productive. -/
theorem atStart_refusal_kept {Q : Type} [Fintype Q] [DecidableEq Q] (𝒮 : G.Synchronizer Q)
    (κ : ∀ x, Finset (𝒮.graph.Production x)) (x₀ : Σ _ : V, Q) :
    (¬ 𝒮.graph.IsMaskProductive κ x₀ ↔
      IsEmpty (Σ τ : G.Derivation x₀.1, 𝒮.Run κ x₀.1 τ x₀.2)) ∧
    (¬ 𝒮.graph.IsMaskProductive κ x₀ ↔
      ¬ ∃ σ : 𝒮.graph.Derivation x₀, ∀ u ∈ σ.uses, u.2 ∈ κ u.1) ∧
    (∀ hs : 𝒮.graph.IsMaskProductive κ x₀,
      (𝒮.atStart κ x₀ hs).IsPreconditioned (𝒮.graph.keptStart κ x₀
          hs) ∧
        (𝒮.atStart κ x₀ hs).Productive) := by
  have hto : ∀ {x} (σ : 𝒮.graph.Derivation x), (∀ u ∈ σ.uses, u.2 ∈ κ u.1) →
      𝒮.graph.IsMaskProductive κ x := by
    intro x σ
    induction σ with
    | @node x p ch ih =>
      intro hK
      refine .step p (hK ⟨x, p⟩ (Multiset.mem_cons_self _ _)) fun S hS => ?_
      obtain ⟨k⟩ : Nonempty (Fin (𝒮.graph.mult x p S)) :=
        Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hS)
      exact ih S k fun u hu =>
        hK u (Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨⟨S, k⟩, Finset.mem_univ _, hu⟩))
  have hof : ∀ {x}, 𝒮.graph.IsMaskProductive κ x →
      ∃ σ : 𝒮.graph.Derivation x, ∀ u ∈ σ.uses, u.2 ∈ κ u.1 := by
    intro x h
    induction h with
    | @step x p hp _ ih =>
      have hch : ∀ S (k : Fin (𝒮.graph.mult x p S)),
          ∃ σ : 𝒮.graph.Derivation S, ∀ u ∈ σ.uses, u.2 ∈ κ u.1 := fun S k =>
        ih S (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2))
      choose σ hu using hch
      refine ⟨.node p σ, fun u hu' => ?_⟩
      rw [Derivation.uses, Multiset.mem_cons] at hu'
      rcases hu' with rfl | hu'
      · exact hp
      · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.1 hu'
        exact hu c.1 c.2 u hc
  exact ⟨(𝒮.atStart_refusal κ x₀).1,
    not_congr ⟨hof, fun ⟨σ, hK⟩ => hto σ hK⟩, (𝒮.atStart_refusal κ x₀).2⟩

end Synchronizer

end Skeleton

end PricedGrammars
