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
# Products of constraint automata, and an automaton read on a constrained grammar

Two deterministic bottom-up tree automata `𝒜`, `ℬ` of one grammar `G` compose into their
*product* `𝒜 × ℬ`, which runs both side by side on the pair states and accepts when both accept.
An automaton `ℬ` of `G` is also *read* on the replicating duplication of `G` by the states of
`𝒜` (and on the grammar `G_𝒜` constrained by `𝒜`): a replicated production `⟨p, c⟩` steps by
`ℬ`'s transition at `p`, the states on its references carried to the child occurrences of `p`; a
fresh start production returns the state of its one child. The renaming identifies the copies and
productions of the replicating duplication by the states of `ℬ` of the replicating duplication by
the states of `𝒜` with those of the replicating duplication by the pair states, carrying the
transitions of `𝒜` and of `ℬ` read there to those of `𝒜 × ℬ`. The results are stated for every
grammar and every pair of automata with a state each: whatever forms a replicating duplication by
states or a skeleton with a fresh start assumes `[Nonempty Q₁]` (and `[Nonempty Q₂]` for the
product and the renaming). No charge, share vector or law appears.

## Main definitions

* `ReplicatingDuplication.refEquiv` — the reference correspondence of the replicating duplication.
* `Skeleton.TreeAutomaton.prod` — the product automaton.
* `TreeAutomaton.pullback` — an automaton pulled back along a coarsening.
* `TreeAutomaton.onMaskSub`, `TreeAutomaton.onAddStart` — an automaton read on a kept subgraph,
  and below a fresh start (a fresh production returns its child's state).
* `TreeAutomaton.readOnState`, `TreeAutomaton.readOn` — `ℬ` read on the replicating
  duplication of `G` by states `Q₁`, and on `G_𝒜`.
* `TreeAutomaton.iterRuleEquiv`, `TreeAutomaton.iterProductionEquiv`,
  `TreeAutomaton.iterConstrainedProductionRaw` — the renaming of copies and of productions, and the
  renaming of a production of the iterated constraint below its fresh roots.

## Main results

* `TreeAutomaton.evalState_prod` — a derivation evaluates under the product to the pair of its
  states (`Option.map₂ Prod.mk`); `evalState_prod_eq_some_iff`, `evalState_prod_eq_none_iff`;
  `isAcceptedBy_prod_iff` — accepted by the product iff accepted by both factors.
* `TreeAutomaton.evalState_pullback`, `isAcceptedBy_pullback_iff` — a fine derivation evaluates
  under the pullback as its image `Coarsening.forget` does under the automaton.
* `TreeAutomaton.evalState_onMaskSub`, `evalState_onAddStart_some`, `evalState_onAddStart_none`
  — evaluation across the kept-subgraph reading (`maskForget`) and across a fresh start
  (`addStartForget`, `addStartRoot`).
* `TreeAutomaton.evalState_readOnState` — with `[Nonempty Q₁]`, a derivation `ρ` of the
  replicating duplication evaluates under `readOnState` as the forgotten derivation of `ρ`
  evaluates under `ℬ`.
* `TreeAutomaton.iterProductionEquiv_mem_transitionMask_iff` — a renamed production is a
  transition of `𝒜 × ℬ` iff its source is a transition of `𝒜` and of `readOnState`.
* `TreeAutomaton.evalState_readOn`, `isAcceptedBy_readOn_iff` — with `[Nonempty Q₁]`, a
  derivation `τ'` of `G_𝒜` from its start with `constrainedForget s hs τ' = some τ` evaluates
  under `readOn` to the state of `τ` under `ℬ`, and is accepted iff `τ` is accepted by `ℬ`.
* `TreeAutomaton.readOn_step_none`, `readOn_step_some`, `readOn_accepting` — the rule of `readOn`:
  at a fresh start production the state of its one child occurrence (multiplicity one,
  `constrainedGrammar_mult_none_self`), at a copy the rule of `readOnState`;
  `constrainedGrammar_child_mem` — a child occurrence of a production of `G_𝒜` is a rule of it.
* `TreeAutomaton.isMaskProductive_prod_productStart_some_iff` — a copy `⟨R, (q, q′)⟩` of the
  product skeleton derives within the product's transitions iff some derivation from `R` evaluates
  to `q` under `𝒜` and to `q′` under `ℬ`.
* `TreeAutomaton.isConstrainRefused_prod_iff`, `isConstrainRefused_prod_of_isConstrainRefused` —
  the product constraint is refused iff no derivation from the start is accepted by both
  automata; so it is refused whenever the constraint by `𝒜` is.

## Modeling decisions

* **The reference correspondence.** `ReplicatingDuplication.refEquiv` is the reference field of the
  forgetful coarsening `ReplicatingDuplication.replicateCoarsening` (`replicateCoarsening_ref` is
  `rfl`); the replicating duplication is formed over
  nonempty value sets, so `readOnState`, `readOn`, the renaming and the evaluation lemmas stated
  through the forgetting all carry the nonemptiness of the state types.
* **`readOnState` is defined directly.** It reads `ℬ` on every replicated production, the
  transitions of `𝒜` being a kept family and not a removal; with nonempty states it equals the
  pullback along `replicateCoarsening` (`readOnState_eq_pullback`), which needs that instance.
* **`readOn` is assembled from the stages of `G_𝒜`.** `G_𝒜` is the restriction of the product
  skeleton with a fresh start along the transitions (`restrictToKept` at `constraintKept`),
  formed when the constraint is not refused (`hs`); `readOn` is `readOnState` read below the fresh
  start (`onAddStart`) and then pulled back along the restriction's coarsening
  (`restrictToKeptCoarsening`), so its rule is literally that of `readOnState` at a copy and the
  child's state at the fresh start. A child occurrence of a
  production of `G_𝒜` names a rule of `G_𝒜` (`constrainedGrammar_child_mem`).
* **The renaming.** `iterProductionEquiv` sends `⟨⟨p, c⟩, c′⟩` to `⟨p, (c, c′ ∘ refEquiv)⟩` and
  back, on all replicated productions; the transitions are a separate statement
  (`iterProductionEquiv_mem_transitionMask_iff`). `iterConstrainedProductionRaw`, stated when
  both constraints are formed, drops the restrictions along the transitions of both constrained
  grammars and lands in the product's kept family `constraintKept` on the product skeleton with a
  fresh start, where no productivity condition is needed.

## Scope

This module defines the objects and proves the acceptance statements: the product evaluates to
the pair of the factor states, and `ℬ` read on `G_𝒜` evaluates a derivation as `ℬ` evaluates
its forgotten derivation. The statements hold for automata with a state each (an automaton with no
state forms neither the replicating duplication by its states nor the skeleton with a fresh start).
Not proved here: that the iterated
constraint is refused exactly when the product constraint is; that
`iterConstrainedProductionRaw` is a bijection onto the productions surviving the restriction, or
that
the renaming preserves multiplicities and surcharges (a skeleton isomorphism); the bijection of
derivations through two fresh layers; and any statement about conditional laws or share vectors
of the iterated constraint.

## Tags

tree automaton, product automaton, constrained grammar, pullback, renaming
-/

@[expose] public section

namespace PricedGrammars

namespace ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The reference correspondence of the replicating duplication**: the child occurrences of a
production `p` correspond to the references of a replica `⟨p, c⟩` over it, an occurrence
`⟨S, i⟩` going to a reference to the copy `⟨S, c ⟨S, i⟩⟩`. It is the reference field of the
forgetful coarsening (`replicateCoarsening_ref`). -/
noncomputable def refEquiv (x : Σ R, Φ R) (e : (replicateGraph G Φ).Production x) :
    (Σ S : V, Fin (G.mult x.1 e.1 S)) ≃
      Σ y : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult x e y) :=
  (GrammarCoarsening.fiberFinEquiv (refLabel G Φ e.1 e.2)).trans
    (Equiv.sigmaCongrRight fun y => finCongr (card_labelFiber G Φ e.1 e.2 y.1 y.2))

/-- The forgetful coarsening matches references through `refEquiv`. -/
theorem replicateCoarsening_ref (x : Σ R, Φ R)
    (e : (replicateGraph G Φ).Production x) :
    (replicateCoarsening G Φ).ref x e = refEquiv G Φ x e := rfl

end ReplicatingDuplication

namespace Skeleton

namespace TreeAutomaton

section General

variable {V : Type} [Fintype V] {G : Skeleton V}

/-! ### The product automaton -/

variable {Q₁ Q₂ : Type} (𝒜 : G.TreeAutomaton Q₁) (ℬ : G.TreeAutomaton Q₂)

/-- **The product automaton** `𝒜 × ℬ`: states are pairs, a pair tuple on the references is read
as a pair of tuples, each factor steps on its own, and a pair is accepting when both
coordinates are. -/
def prod : G.TreeAutomaton (Q₁ × Q₂) where
  step R p t := (𝒜.step R p fun x => (t x).1, ℬ.step R p fun x => (t x).2)
  accepting := 𝒜.accepting ×ˢ ℬ.accepting

/-- **The product evaluates to the pair of the factor states**; it is `none` exactly when a
factor's state is. -/
theorem evalState_prod {R : V} (τ : G.Derivation R) :
    (𝒜.prod ℬ).evalState τ = Option.map₂ Prod.mk (𝒜.evalState τ) (ℬ.evalState τ) := by
  have key : ∀ (o₁ : Option Q₁) (o₂ : Option Q₂) (a : Q₁) (b : Q₂),
      Option.map₂ Prod.mk o₁ o₂ = some (a, b) ↔ o₁ = some a ∧ o₂ = some b := by
    rintro (_ | _) (_ | _) a b <;> simp
  induction τ with
  | @node R p ch ih =>
    refine Option.ext fun ab => ?_
    obtain ⟨a, b⟩ := ab
    change (𝒜.prod ℬ).evalState (assembleNode p fun x => ch x.1 x.2) = some (a, b) ↔
      Option.map₂ Prod.mk (𝒜.evalState (assembleNode p fun x => ch x.1 x.2))
        (ℬ.evalState (assembleNode p fun x => ch x.1 x.2)) = some (a, b)
    rw [key, evalState_node_eq_some_iff, evalState_node_eq_some_iff, evalState_node_eq_some_iff]
    constructor
    · rintro ⟨c, hc, hx⟩
      have hx' := fun x => (key _ _ _ _).1 ((ih x.1 x.2).symm.trans (hx x))
      exact ⟨⟨fun x => (c x).1, congrArg Prod.fst hc, fun x => (hx' x).1⟩,
        ⟨fun x => (c x).2, congrArg Prod.snd hc, fun x => (hx' x).2⟩⟩
    · rintro ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩
      refine ⟨fun x => (c₁ x, c₂ x), ?_, fun x => ?_⟩
      · change (𝒜.step R p c₁, ℬ.step R p c₂) = (a, b)
        rw [hc₁, hc₂]
      · rw [ih, key]
        exact ⟨hx₁ x, hx₂ x⟩

/-- The product `𝒜 × ℬ` of two tree automata reaches the pair `(a, b)` exactly when `𝒜` reaches `a`
and `ℬ` reaches `b`. -/
theorem evalState_prod_eq_some_iff {R : V} (τ : G.Derivation R) (a : Q₁) (b : Q₂) :
    (𝒜.prod ℬ).evalState τ = some (a, b) ↔ 𝒜.evalState τ = some a ∧ ℬ.evalState τ = some b := by
  rw [evalState_prod]
  rcases 𝒜.evalState τ with _ | _ <;> rcases ℬ.evalState τ with _ | _ <;> simp

/-- The product has no state exactly when one of the factors has none. -/
theorem evalState_prod_eq_none_iff {R : V} (τ : G.Derivation R) :
    (𝒜.prod ℬ).evalState τ = none ↔ 𝒜.evalState τ = none ∨ ℬ.evalState τ = none := by
  rw [evalState_prod]
  rcases 𝒜.evalState τ with _ | _ <;> rcases ℬ.evalState τ with _ | _ <;> simp

/-- **A derivation is accepted by the product exactly when it is accepted by both factors.** -/
theorem isAcceptedBy_prod_iff {R : V} (τ : G.Derivation R) :
    (𝒜.prod ℬ).IsAcceptedBy τ ↔ 𝒜.IsAcceptedBy τ ∧ ℬ.IsAcceptedBy τ := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨h₁, h₂⟩ := (𝒜.evalState_prod_eq_some_iff ℬ τ a b).1 h
    exact ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩
  · rintro ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩
    exact ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩,
      (𝒜.evalState_prod_eq_some_iff ℬ τ a b).2 ⟨h₁, h₂⟩⟩

end General

/-- The state of a node from the states of its children, with the children given reference by
reference (`evalState_node_eq_some_iff` with the children read on the sigma type of references). -/
theorem evalState_node_eq_some_iff_of_refs {V : Type} [Fintype V] {G : Skeleton V}
    {Q : Type} (𝒜 : G.TreeAutomaton Q) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (q : Q) :
    𝒜.evalState (.node p ch) = some q ↔
      ∃ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p, 𝒜.step R p c = q ∧
        ∀ x : Σ S, Fin (G.mult R p S), 𝒜.evalState (ch x.1 x.2) = some (c x) :=
  𝒜.evalState_node_eq_some_iff p (fun x => ch x.1 x.2) q

/-! ### Pulling an automaton back along a coarsening -/

section Pullback

variable {V V' : Type} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}
  {Q : Type}

/-- **The pullback of an automaton along a coarsening**: at a fine production `p'` the automaton
steps as at its image `emap p'`, reading the state tuple on the fine references at the coarse
references through the reference correspondence; the accepting states are unchanged. -/
def pullback (c : GrammarCoarsening.Coarsening G' G) (ℬ : G.TreeAutomaton Q) :
    G'.TreeAutomaton Q where
  step R' p' t' := ℬ.step (c.vmap R') (c.emap R' p') fun x => t' (c.ref R' p' x)
  accepting := ℬ.accepting

/-- **The pullback evaluates a fine derivation to the state of its image**. -/
theorem evalState_pullback (c : GrammarCoarsening.Coarsening G' G) (ℬ : G.TreeAutomaton Q)
    {R' : V'} (τ' : G'.Derivation R') :
    (ℬ.pullback c).evalState τ' = ℬ.evalState (c.forget R' τ') := by
  induction τ' with
  | @node R' p' ch' ih =>
    refine Option.ext fun q => ?_
    rw [GrammarCoarsening.Coarsening.forget_node, evalState_node_eq_some_iff_of_refs,
      evalState_node_eq_some_iff_of_refs]
    constructor
    · rintro ⟨t', ht', h⟩
      refine ⟨fun x => t' (c.ref R' p' x), ht', fun x => ?_⟩
      rw [evalState_relabel, ← ih]
      exact h _
    · rintro ⟨t, ht, h⟩
      refine ⟨fun y => t ((c.ref R' p').symm y), ?_, fun y => ?_⟩
      · refine Eq.trans ?_ ht
        exact congrArg _ (funext fun x => congrArg t ((c.ref R' p').symm_apply_apply x))
      · obtain ⟨x, rfl⟩ := (c.ref R' p').surjective y
        have hx := h x
        rw [evalState_relabel, ← ih] at hx
        exact hx.trans (congrArg (some ∘ t) ((c.ref R' p').symm_apply_apply x).symm)

/-- A fine derivation is accepted by the pullback exactly when its image is accepted. -/
theorem isAcceptedBy_pullback_iff (c : GrammarCoarsening.Coarsening G' G)
    (ℬ : G.TreeAutomaton Q) {R' : V'} (τ' : G'.Derivation R') :
    (ℬ.pullback c).IsAcceptedBy τ' ↔ ℬ.IsAcceptedBy (c.forget R' τ') := by
  simp only [IsAcceptedBy, evalState_pullback]
  rfl

end Pullback


/-! ### Reading an automaton on a kept subgraph and below a fresh start -/

section Restrict

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type}

/-- **An automaton read on a kept subgraph**: a kept production steps as the production it is. -/
def onMaskSub (𝒜 : G.TreeAutomaton Q) (A : G.KeptSet) :
    (G.maskSub A).TreeAutomaton Q where
  step R p t := 𝒜.step R p.1 t
  accepting := 𝒜.accepting

/-- A derivation of a kept subgraph evaluates as its reading in `G`. -/
theorem evalState_onMaskSub (𝒜 : G.TreeAutomaton Q) (A : G.KeptSet) {R : V}
    {τ : (G.maskSub A).Derivation R} {σ : G.Derivation R} (h : G.maskForget A τ = some σ) :
    (𝒜.onMaskSub A).evalState τ = 𝒜.evalState σ := by
  induction τ with
  | @node R p ch ih =>
    simp only [maskForget] at h
    split_ifs at h with hs
    cases h
    have hc : ∀ S k, (𝒜.onMaskSub A).evalState (ch S k) =
        𝒜.evalState ((G.maskForget A (ch S k)).get (hs S k)) :=
      fun S k => ih S k (Option.some_get _).symm
    refine Option.ext fun q => ?_
    rw [evalState_node_eq_some_iff_of_refs, evalState_node_eq_some_iff_of_refs]
    simp only [hc]
    rfl

variable [DecidableEq V] {ι : Type} [Fintype ι] [Nonempty ι]

/-- **An automaton read below a fresh start**: an old production steps as in `G`, and a fresh
production `i` returns the state of its one child, at `target i`. -/
def onAddStart (𝒜 : G.TreeAutomaton Q) (target : ι → V) : (G.addStart target).TreeAutomaton Q where
  step
    | none, i, t => t ⟨some (target i), Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩
    | some R, p, t => 𝒜.step R p fun x => t ⟨some x.1, x.2⟩
  accepting := 𝒜.accepting

/-- A derivation from an old rule evaluates as the same derivation read in `G`. -/
theorem evalState_onAddStart_some (𝒜 : G.TreeAutomaton Q) (target : ι → V) :
    ∀ {x : Option V} (τ : (G.addStart target).Derivation x) (R : V) (hx : x = some R),
      (𝒜.onAddStart target).evalState τ = 𝒜.evalState (G.addStartForget target τ R hx) := by
  intro x τ
  induction τ with
  | @node x p ch ih =>
    intro R hx
    subst hx
    refine Option.ext fun q => (evalState_node_eq_some_iff_of_refs _ p ch q).trans
      (Iff.trans ?_ (evalState_node_eq_some_iff_of_refs 𝒜 (R := R) p
        (fun S k => G.addStartForget target (ch (some S) k) S rfl) q).symm)
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨fun z => c ⟨some z.1, z.2⟩, hc, fun z =>
        (ih (some z.1) z.2 z.1 rfl).symm.trans (h ⟨some z.1, z.2⟩)⟩
    · rintro ⟨c₀, hc₀, h⟩
      refine ⟨fun y => match y with
        | ⟨none, k⟩ => absurd k.2 (Nat.not_lt_zero _)
        | ⟨some S, k⟩ => c₀ ⟨S, k⟩, hc₀, ?_⟩
      rintro ⟨_ | S, k⟩
      · exact absurd k.2 (Nat.not_lt_zero _)
      · rw [ih (some S) k S rfl]
        exact h ⟨S, k⟩

/-- A derivation from the fresh start evaluates as the derivation of `G` below its root. -/
theorem evalState_onAddStart_none (𝒜 : G.TreeAutomaton Q) (target : ι → V)
    {τ : (G.addStart target).Derivation none} {σ : Σ i : ι, G.Derivation (target i)}
    (h : G.addStartRoot target τ rfl = some σ) :
    (𝒜.onAddStart target).evalState τ = 𝒜.evalState σ.2 := by
  cases τ with
  | node i ch =>
    simp only [addStartRoot, Option.some.injEq] at h
    subst h
    rw [← evalState_onAddStart_some]
    refine Option.ext fun q => ?_
    rw [evalState_node_eq_some_iff_of_refs]
    constructor
    · rintro ⟨c, rfl, h⟩
      exact h ⟨_, _⟩
    · intro h
      refine ⟨fun _ => q, rfl, ?_⟩
      rintro ⟨S, k⟩
      have hS : S = some (target i) := by
        by_contra hne
        have hk : k.1 < if S = some (target i) then 1 else 0 := k.2
        rw [if_neg hne] at hk
        exact Nat.not_lt_zero _ hk
      subst hS
      obtain rfl : k = Fin.cast (if_pos rfl).symm (0 : Fin 1) := by
        have hk : k.1 < if some (target i) = some (target i) then 1 else 0 := k.2
        rw [if_pos rfl] at hk
        exact Fin.ext (by change k.1 = 0; omega)
      exact h

end Restrict

/-! ### An automaton read on the replicating duplication and on the constrained grammar -/

section ReadOnState

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q₂ : Type}
  (ℬ : G.TreeAutomaton Q₂)

/-- **A tree automaton `ℬ` read on the replicating duplication of `G` by the states `Q₁`**: at a
replicated production `⟨p, c⟩` of a copy `⟨R, q⟩` it takes `ℬ`'s transition at `p` on the state
tuple carried from the references of `⟨p, c⟩` to those of `p` (`ReplicatingDuplication.refEquiv`);
`ℬ`'s accepting states. -/
noncomputable def readOnState (Q₁ : Type) [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] :
    (ReplicatingDuplication.replicateGraph G fun _ => Q₁).TreeAutomaton Q₂ where
  step x e t := ℬ.step x.1 e.1 fun z => t (ReplicatingDuplication.refEquiv G _ x e z)
  accepting := ℬ.accepting

/-- With nonempty states, a tree automaton `ℬ` of `G` read on the replicating duplication of `G` is
`ℬ` pulled back along its forgetful coarsening. -/
theorem readOnState_eq_pullback (Q₁ : Type) [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] :
    ℬ.readOnState Q₁ = ℬ.pullback (ReplicatingDuplication.replicateCoarsening G fun _ => Q₁) :=
  rfl

/-- A derivation of the replicating duplication evaluates under a tree automaton `ℬ` read on it as
its forgotten derivation evaluates under `ℬ`. -/
theorem evalState_readOnState (Q₁ : Type) [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁]
    {x : Σ _ : V, Q₁} (ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).Derivation x) :
    (ℬ.readOnState Q₁).evalState ρ =
      ℬ.evalState ((ReplicatingDuplication.replicateCoarsening G fun _ => Q₁).forget x ρ) :=
  evalState_pullback (ReplicatingDuplication.replicateCoarsening G fun _ => Q₁) ℬ ρ

end ReadOnState

section ReadOn

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q₁ Q₂ : Type}
  [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] (𝒜 : G.TreeAutomaton Q₁) (ℬ : G.TreeAutomaton Q₂)

/-- **A tree automaton `ℬ` read on the grammar `G_𝒜` constrained by the tree automaton `𝒜`**, whose
constraint is not refused at the start: at every copy the rule of `readOnState`, and at a fresh
start production the state of its child; `ℬ`'s accepting states. -/
noncomputable def readOn (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    (𝒜.constrainedGrammar s hs).TreeAutomaton Q₂ :=
  ((ℬ.readOnState Q₁).onAddStart (stateTarget s)).pullback
    ((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))

/-- **A child occurrence of a production of `G_𝒜` is a rule of `G_𝒜`**: the copy it references lies
in the restriction along the transitions. Here `G_𝒜` is the grammar constrained by the tree
automaton `𝒜`, whose constraint is not refused at the start `s`. -/
theorem constrainedGrammar_child_mem (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs) (e : (𝒜.constrainedGrammar s hs).Production R)
    (y : Σ S : Option (Σ _ : V, Q₁), Fin ((productStart G Q₁ s).mult R.1 e.1 S)) :
    y.1 ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs) :=
  (((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).ref R e y).1.2

/-- A fresh start production `q` of `G_𝒜` has exactly one child occurrence at the copy `⟨s, q⟩`.
Here `G_𝒜` is the grammar constrained by the tree automaton `𝒜`, whose constraint is not refused at
the start `s`. -/
theorem constrainedGrammar_mult_none_self (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs)) :
    (𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i
      ⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
        ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩ = 1 :=
  if_pos rfl

/-- **At a fresh start production `q`, `ℬ` read on `G_𝒜` returns the state of the one child
occurrence `⟨some ⟨s, q⟩, 0⟩`.** Here `𝒜` and `ℬ` are tree automata of `G`, and `G_𝒜` is the grammar
constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
@[simp]
theorem readOn_step_none (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs))
    (t : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs) (fun _ => Q₂) i) :
    (𝒜.readOn ℬ s hs).step (𝒜.constrainedStart s hs) i t =
      t ⟨⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
        ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩,
        Fin.cast (𝒜.constrainedGrammar_mult_none_self s hs i).symm 0⟩ := rfl

/-- **At a copy `some x`, `ℬ` read on `G_𝒜` steps as `readOnState`** on the state tuple read on the
references of the replicating duplication. Here `𝒜` and `ℬ` are tree automata of `G`, and `G_𝒜` is
the grammar constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
@[simp]
theorem readOn_step_some (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩)
    (t : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs) (fun _ => Q₂) e) :
    (𝒜.readOn ℬ s hs).step ⟨some x, hx⟩ e t =
      (ℬ.readOnState Q₁).step x e.1 fun y =>
        t ⟨⟨some y.1, 𝒜.constrainedGrammar_child_mem s hs _ e ⟨some y.1, y.2⟩⟩, y.2⟩ := rfl

/-- `ℬ` read on `G_𝒜` accepts at `ℬ`'s accepting states. Here `𝒜` and `ℬ` are tree automata of `G`,
and `G_𝒜` is the grammar constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
@[simp]
theorem readOn_accepting (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    (𝒜.readOn ℬ s hs).accepting = ℬ.accepting := rfl

/-- **A derivation of `G_𝒜` evaluates under `ℬ` read on it to the state its forgotten derivation
takes under `ℬ`.** -/
theorem evalState_readOn (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)}
    {τ : G.Derivation s} (h : 𝒜.constrainedForget s hs τ' = some τ) :
    (𝒜.readOn ℬ s hs).evalState τ' = ℬ.evalState τ := by
  unfold constrainedForget at h
  obtain ⟨σ, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (evalState_pullback _ _ τ').trans
    ((evalState_onAddStart_none _ _ h₂).trans (ℬ.evalState_readOnState Q₁ σ.2))

/-- **A derivation of `G_𝒜` from its start is accepted by `ℬ` read on it exactly when its forgotten
derivation is accepted by `ℬ`.** Here `𝒜` and `ℬ` are tree automata of `G`, and `G_𝒜` is the grammar
constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
theorem isAcceptedBy_readOn_iff (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)} {τ : G.Derivation s}
    (h : 𝒜.constrainedForget s hs τ' = some τ) :
    (𝒜.readOn ℬ s hs).IsAcceptedBy τ' ↔ ℬ.IsAcceptedBy τ := by
  simp only [IsAcceptedBy, evalState_readOn _ _ _ _ h]
  rfl

/-! ### The renaming -/

/-- **The renaming of copies**: the copy `⟨⟨R, q⟩, q′⟩` of the copy `⟨R, q⟩` is the copy
`⟨R, (q, q′)⟩`. -/
def iterRuleEquiv : (Σ _ : (Σ _ : V, Q₁), Q₂) ≃ (Σ _ : V, Q₁ × Q₂) where
  toFun x := ⟨x.1.1, (x.1.2, x.2)⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]

variable (G) in
/-- **The renaming of productions**: a production `⟨⟨p, c⟩, c′⟩` at `x` of the replicating
duplication by `Q₂` of the replicating duplication of `G` by `Q₁` is the production `⟨p, (c, c′)⟩`
of the replicating duplication of `G` by `Q₁ × Q₂` at the renamed copy, `c′` carried to the
references of `p` through `ReplicatingDuplication.refEquiv`. The transitions correspond
(`iterProductionEquiv_mem_transitionMask_iff`). -/
noncomputable def iterProductionEquiv (x : Σ _ : (Σ _ : V, Q₁), Q₂) :
    (ReplicatingDuplication.replicateGraph (ReplicatingDuplication.replicateGraph G fun _ => Q₁)
        fun _ => Q₂).Production x ≃
      (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂).Production (iterRuleEquiv x) where
  toFun e := ⟨e.1.1, fun z => (e.1.2 z, e.2 (ReplicatingDuplication.refEquiv G _ x.1 e.1 z))⟩
  invFun f := ⟨⟨f.1, fun z => (f.2 z).1⟩,
    fun y => (f.2 ((ReplicatingDuplication.refEquiv G _ x.1 ⟨f.1, fun z => (f.2 z).1⟩).symm
      y)).2⟩
  left_inv e := by
    obtain ⟨⟨p, c⟩, c'⟩ := e
    refine Sigma.ext rfl (heq_of_eq (funext fun y => ?_))
    exact congrArg c' (Equiv.apply_symm_apply _ y)
  right_inv f := by
    obtain ⟨p, d⟩ := f
    refine Sigma.ext rfl (heq_of_eq (funext fun z => ?_))
    exact Prod.ext rfl (congrArg (fun w => (d w).2) (Equiv.symm_apply_apply _ z))

/-- **The renaming carries the transitions**: a renamed production is a transition of the product
`𝒜 × ℬ` of two tree automata exactly when the production it comes from is a transition of `𝒜` and of
`ℬ` read on the replicating duplication. -/
theorem iterProductionEquiv_mem_transitionMask_iff (x : Σ _ : (Σ _ : V, Q₁), Q₂)
    (e : (ReplicatingDuplication.replicateGraph (ReplicatingDuplication.replicateGraph G
      fun _ => Q₁) fun _ => Q₂).Production x) :
    iterProductionEquiv G x e ∈ (𝒜.prod ℬ).transitionMask (iterRuleEquiv x) ↔
      e.1 ∈ 𝒜.transitionMask x.1 ∧ e ∈ (ℬ.readOnState Q₁).transitionMask x := by
  simp only [transitionMask, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Prod.ext_iff

/-- **The renaming of a production of the iterated constraint below its fresh roots**: when both
constraints are formed (`hs`, `hs'`), a production of the grammar constrained by `readOn` at a copy
`⟨⟨some x, hx⟩, q′⟩` of a copy of the grammar `G_𝒜` constrained by the tree automaton `𝒜` is, with
the restrictions along the transitions dropped, the production of the replicating duplication at
`⟨x, q′⟩` renamed by `iterProductionEquiv` to a transition of the product at `⟨x.1, (x.2, q′)⟩` on
the product skeleton with a fresh start (the kept family `constraintKept` of the product). -/
noncomputable def iterConstrainedProductionRaw (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs')) :
    ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩ →
      {f : (productStart G (Q₁ × Q₂) s).Production (some ⟨x.1, (x.2, q')⟩) //
        f ∈ (𝒜.prod ℬ).constraintKept s (some ⟨x.1, (x.2, q')⟩)} :=
  fun e => ⟨iterProductionEquiv G ⟨x, q'⟩
    ⟨e.1.1.1, fun y =>
        e.1.2 ⟨⟨some y.1, 𝒜.constrainedGrammar_child_mem s hs _ e.1.1 ⟨some y.1, y.2⟩⟩, y.2⟩⟩,
    (𝒜.iterProductionEquiv_mem_transitionMask_iff ℬ ⟨x, q'⟩ _).2
      ⟨((mem_keptProductiveMask _ _).1 e.1.1.2).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 e.2).1).2⟩⟩⟩

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂)
variable [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]

/-- **The copy `⟨R, (q, q′)⟩` of the product skeleton derives within the product's transitions iff
some derivation from `R` evaluates to `q` under the first factor `𝒜` and to `q′` under the second
factor `ℬ`.** -/
theorem isMaskProductive_prod_productStart_some_iff (s R : V) (q : Q₁) (q' : Q₂) :
    (productStart G (Q₁ × Q₂) s).IsMaskProductive ((𝒜.prod ℬ).constraintKept s)
        (some ⟨R, (q, q')⟩) ↔
      ∃ τ : G.Derivation R, 𝒜.evalState τ = some q ∧ ℬ.evalState τ = some q' := by
  rw [isMaskProductive_productStart_some_iff_exists]
  exact exists_congr fun τ => 𝒜.evalState_prod_eq_some_iff ℬ τ q q'

/-- **The product constraint is refused iff no derivation from the start is accepted by both
automata.** -/
theorem isConstrainRefused_prod_iff (s : V) :
    (𝒜.prod ℬ).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ ℬ.IsAcceptedBy τ := by
  rw [isConstrainRefused_iff]
  exact not_congr (exists_congr fun τ => 𝒜.isAcceptedBy_prod_iff ℬ τ)

/-- **The product constraint is refused when the constraint by its first factor `𝒜` is.** -/
theorem isConstrainRefused_prod_of_isConstrainRefused {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁]
    (𝒜 : G.TreeAutomaton Q₁) (ℬ : G.TreeAutomaton Q₂) [Fintype Q₂] [DecidableEq Q₂]
    [Nonempty Q₂] (s : V)
    (h : 𝒜.IsConstrainRefused s) : (𝒜.prod ℬ).IsConstrainRefused s :=
  (𝒜.isConstrainRefused_prod_iff ℬ s).2 fun ⟨τ, hA, _⟩ => (𝒜.isConstrainRefused_iff s).1 h ⟨τ, hA⟩

end

end ReadOn


end TreeAutomaton

end Skeleton

end PricedGrammars
