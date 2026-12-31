/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.StructureChange.GrammarOps


/-!
# When constraining by a tree automaton is refused

Constraining a grammar `G` by a deterministic bottom-up tree automaton restricts the product
skeleton with a fresh start (every rule `R` copied as `⟨R, q⟩`, every production `p` replicated as
`⟨p, c⟩` per state tuple `c`, and a fresh start with one production to each copy of the start) along
the transitions: the kept family `constraintKept` keeps at a copy `⟨R, q⟩` the productions `⟨p, c⟩`
with `step R p c = q`, and at the fresh start those of the accepting states. This file
proves that a copy `⟨R, q⟩` derives within the transitions exactly when some derivation of `G` from
`R` evaluates to `q`, and hence that the constraint is refused exactly when no derivation of `G`
from the start is accepted.

## Main results

* `Skeleton.isProductive_addStart_some_iff`, `isProductive_addStart_none_iff` — productive
  rules under a fresh start rule.
* `TreeAutomaton.isMaskProductive_stateGraph_iff` — `⟨R, q⟩` derives within the transitions (the
  state grammar) iff some derivation from `R` evaluates to `q`.
* `TreeAutomaton.isMaskProductive_productStart_some_iff`,
  `isMaskProductive_productStart_none_iff` — deriving within the kept family of the constraint on
  the product skeleton with a fresh start, at a copy and at the fresh start.
* `TreeAutomaton.isMaskProductive_productStart_some_iff_exists` — a copy `⟨R, q⟩` derives
  within the kept family of the constraint iff some derivation from `R` evaluates to `q`.
* `TreeAutomaton.isConstrainRefused_iff` — the constraint is refused iff no derivation from the
  start is accepted.
* `TreeAutomaton.isMaskProductive_stateGraph_of_production` — a surviving copy carrying a production
  of the constrained grammar derives within the transitions.
* `Skeleton.mem_productiveMask_addStart_some_iff` — the productions whose references are all
  productive, at an old rule under a fresh start.

## Modeling decisions

* **The state grammar is a kept family.** "Productive in the state grammar" is read as deriving
  within the transitions `transitionMask` on the replicating duplication of `G` by the states
  (`IsMaskProductive`); the names `isMaskProductive_stateGraph_*` and
  `isMaskProductive_productStart_*` say this.

## Scope

Refusal only. Nothing here reads the pricing, the law or the derivations of the constrained grammar
itself.

## Tags

tree automaton, constraint, refusal, productive rule, state grammar
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

section FreshStart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
  {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)

/-- An old rule is productive under a fresh start rule iff it is productive. -/
theorem isProductive_addStart_some_iff {R : V} :
    (G.addStart target).IsProductive (some R) ↔ G.IsProductive R := by
  constructor
  · suffices h : ∀ y, (G.addStart target).IsProductive y → ∀ R, y = some R → G.IsProductive R from
      fun hR => h _ hR R rfl
    intro y hy
    induction hy with
    | @step y p _ ih =>
      rintro R rfl
      exact .step (R := R) p fun S hS => ih (some S) hS S rfl
  · intro h
    induction h with
    | @step R p _ ih =>
      refine .step (R := some R) (p : G.Production R) fun S hS => ?_
      cases S with
      | none => exact absurd rfl hS
      | some S => exact ih S hS

/-- The fresh start is productive iff some target is productive. -/
theorem isProductive_addStart_none_iff :
    (G.addStart target).IsProductive none ↔ ∃ i, G.IsProductive (target i) := by
  constructor
  · intro h
    cases h with
    | step i h =>
      refine ⟨i, (G.isProductive_addStart_some_iff target).1 (h _ ?_)⟩
      change (if some (target i) = some (target i) then 1 else 0) ≠ 0
      simp
  · rintro ⟨i, hi⟩
    refine .step (R := none) (i : ι) fun S hS => ?_
    have : S = some (target i) := by
      by_contra h
      exact hS (by simp [h])
    subst this
    exact (G.isProductive_addStart_some_iff target).2 hi

end FreshStart

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **A copy derives within the transitions iff some derivation evaluates to its state**: on the
replicating duplication of `G` by the states, `⟨R, q⟩` derives within the transitions
`transitionMask` exactly when some derivation of `G` from `R` evaluates to `q`. -/
theorem isMaskProductive_stateGraph_iff {R : V} {q : Q} :
    (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask
        ⟨R, q⟩ ↔ ∃ τ : G.Derivation R, 𝒜.evalState τ = some q := by
  constructor
  · suffices h : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive
        𝒜.transitionMask x → ∃ τ : G.Derivation x.1, 𝒜.evalState τ = some x.2 from
      fun hx => h _ hx
    intro x hx
    induction hx with
    | @step x e he _ ih =>
      obtain ⟨R, q⟩ := x
      obtain ⟨p, c⟩ := e
      have hstep : 𝒜.step R p c = q := (𝒜.mem_transitionMask R q p c).1 he
      have hne : ∀ y : Σ S, Fin (G.mult R p S),
          (ReplicatingDuplication.replicateGraph G fun _ => Q).mult ⟨R, q⟩ ⟨p, c⟩ ⟨y.1, c y⟩ ≠
            0 := by
        rintro ⟨S, i⟩
        change (Finset.univ.filter fun k : Fin (G.mult R p S) => c ⟨S, k⟩ = c ⟨S, i⟩).card ≠ 0
        exact Finset.card_ne_zero.2 ⟨i, by simp⟩
      choose τ hτ using fun y : Σ S, Fin (G.mult R p S) => ih ⟨y.1, c y⟩ (hne y)
      refine ⟨.node p fun S k => τ ⟨S, k⟩, ?_⟩
      have hs : ∀ y : Σ S, Fin (G.mult R p S), (𝒜.evalState (τ ⟨y.1, y.2⟩)).isSome := fun y => by
        rw [hτ]; rfl
      simp only [evalState, dif_pos hs]
      congr 1
      rw [← hstep]
      congr 1
      funext y
      simp [hτ]
  · rintro ⟨τ, hτ⟩
    induction τ generalizing q with
    | @node R p ch ih =>
      simp only [evalState] at hτ
      split_ifs at hτ with hs
      set c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p :=
        fun x => (𝒜.evalState (ch x.1 x.2)).get (hs x) with hc
      have hq : 𝒜.step R p c = q := Option.some_injective _ hτ
      refine .step (R := (⟨R, q⟩ : Σ _ : V, Q))
        (⟨p, c⟩ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production ⟨R, q⟩)
        ((𝒜.mem_transitionMask R q p c).2 hq) ?_
      rintro ⟨S, v⟩ hS
      change (Finset.univ.filter fun k : Fin (G.mult R p S) => c ⟨S, k⟩ = v).card ≠ 0 at hS
      obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ih S k ?_
      rw [← hk, hc]
      simp

/-- **A copy derives within the kept family of the constraint iff it derives within the
transitions**: on the product skeleton with a fresh start, the copy `some x` derives within
`constraintKept s` exactly when `x` derives within `transitionMask` on the replicating
duplication. -/
theorem isMaskProductive_productStart_some_iff (s : V) {x : Σ _ : V, Q} :
    (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) (some x) ↔
      (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask x := by
  constructor
  · suffices h : ∀ y, (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) y → ∀ x,
        y = some x → (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive
          𝒜.transitionMask x from fun hx => h _ hx x rfl
    intro y hy
    induction hy with
    | @step y p hp _ ih =>
      rintro x rfl
      exact .step (R := x) p hp fun S hS => ih (some S) hS S rfl
  · intro h
    induction h with
    | @step x p hp _ ih =>
      refine .step (R := some x) p hp fun S hS => ?_
      cases S with
      | none => exact absurd rfl hS
      | some S => exact ih S hS

/-- **The fresh start derives within the kept family of the constraint iff some accepting copy of
the start derives within the transitions.** -/
theorem isMaskProductive_productStart_none_iff (s : V) :
    (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) none ↔
      ∃ q, (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask
        (𝒜.acceptingTarget s q) := by
  constructor
  · intro h
    cases h with
    | step i hi h =>
      refine ⟨⟨i, hi⟩, (𝒜.isMaskProductive_productStart_some_iff s).1 (h _ ?_)⟩
      change (if some (𝒜.acceptingTarget s ⟨i, hi⟩) = some (𝒜.acceptingTarget s ⟨i, hi⟩)
        then 1 else 0) ≠ 0
      simp
  · rintro ⟨i, hi⟩
    refine .step (R := none) (i.1 : Q) i.2 fun S hS => ?_
    have : S = some (𝒜.acceptingTarget s i) := by
      by_contra h
      exact hS (if_neg h)
    subst this
    exact (𝒜.isMaskProductive_productStart_some_iff s).2 hi

/-- **The constraint is refused iff no derivation from the start is accepted.** -/
theorem isConstrainRefused_iff (s : V) :
    𝒜.IsConstrainRefused s ↔ ¬ ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ := by
  unfold IsConstrainRefused
  rw [isMaskProductive_productStart_none_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨τ, hτ⟩ := (𝒜.isMaskProductive_stateGraph_iff).1 hq
    exact ⟨τ, q.1, q.2, hτ⟩
  · rintro ⟨τ, q, hq, hτ⟩
    exact ⟨⟨q, hq⟩, (𝒜.isMaskProductive_stateGraph_iff).2 ⟨τ, hτ⟩⟩

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂)
variable [Fintype Q₂] [DecidableEq Q₂]
variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **A copy derives within the kept family of the constraint iff some derivation evaluates to
its state**: on the product skeleton with a fresh start, `some ⟨R, q⟩` derives within
`constraintKept s` exactly when some derivation of `G` from `R` evaluates to `q`. -/
theorem isMaskProductive_productStart_some_iff_exists (s R : V) (q : Q) :
    (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) (some ⟨R, q⟩) ↔
      ∃ τ : G.Derivation R, 𝒜.evalState τ = some q :=
  (𝒜.isMaskProductive_productStart_some_iff s).trans 𝒜.isMaskProductive_stateGraph_iff

end

end TreeAutomaton

/-- **A production of a rule of `G` is in the productive kept set iff it is in the productive kept
set of the copy of the rule under a fresh start.** -/
theorem mem_productiveMask_addStart_some_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V) (R : V)
    (p : G.Production R) :
    p ∈ (G.addStart target).productiveMask (Option.some R) ↔ p ∈ G.productiveMask R :=
    by
  refine ⟨fun h => (mem_productiveMask _).2 fun S hS => ?_, fun h => (mem_productiveMask _).2
    fun S hS => ?_⟩
  · exact (G.isProductive_addStart_some_iff target).1 ((mem_productiveMask _).1 h (some S) hS)
  · cases S with
    | none => exact absurd (G.addStart_mult_some_none target R p) hS
    | some S => exact (G.isProductive_addStart_some_iff target).2 ((mem_productiveMask _).1 h S hS)

open scoped BigOperators in
/-- A copy `x` surviving in the constrained grammar `G_𝒜` (formed: `hs`) and carrying a production
there derives within the transitions on the replicating duplication of `G` by the states. -/
theorem TreeAutomaton.isMaskProductive_stateGraph_of_production {V : Type} [Fintype V]
    [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q₁ : Type} [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁]
    (𝒜 : G.TreeAutomaton Q₁) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : (_ : V) × Q₁} (h : Option.some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s)
      none (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (f : (𝒜.constrainedGrammar s hs).Production ⟨Option.some x, h⟩) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive 𝒜.transitionMask x :=
  (𝒜.isMaskProductive_productStart_some_iff s).1
    (.step f.1 ((mem_keptProductiveMask _ _).1 f.2).1 ((mem_keptProductiveMask _ _).1 f.2).2)

end Skeleton

end PricedGrammars
