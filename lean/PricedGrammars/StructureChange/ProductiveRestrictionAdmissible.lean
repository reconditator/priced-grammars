/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.GrammarOps

/-!
# The restriction to the productive part is admissible

A rule is *productive* when it has a finite derivation. The
restriction to the productive part, formed only when the start is productive, keeps the productive
rules reachable from the start along the productions all of whose
references are productive, with those productions. This file proves that it is a
preconditioned, productive skeleton, hence an admissible grammar at every charge positive on its
active productions.

## Main results

The productive rules `Skeleton.IsProductive` and their basic facts are in
`PricedGrammars.Skeleton.Derivations`.

* `Skeleton.isProductive_restrictToProductive` — at a productive start every rule of the
  restriction is productive in it.
* `Skeleton.restrictToProductive_isPreconditioned_productive` — the charge-free
  admissibility clauses (preconditioned, productive) of the restriction at a productive start.
* `Skeleton.restrictToProductive_isAdmissibleGrammar`,
  `Skeleton.restrictToProductive_isAdmissibleGrammar_of_isActiveCharge` — admissibility, at a
  productive start, at the reading on the restriction of a charge of the skeleton positive on
  the productions the restriction keeps, or active on the skeleton.

## Modeling decisions

* **Productive rules are kept.** The restriction keeps the productive rules (`IsProductive`).
* **Charges are separate production functions** read on the restriction by
  `restrictToProductiveProdFun`; no probability is read or edited.
* **The restriction carries the proof that the start derives.** It is formed only at a productive
  start; the statements take `IsProductive s` and pass its proof.

## Scope

Skeleton facts and admissibility only; nothing about the pricing of the restriction. Nothing is
stated at a start that does not derive, where the restriction is not formed.

## Tags

productive part, productive rule, restriction, preconditioning, admissible grammar
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

section Leafless

variable {G}


end Leafless

/-- **Every rule of the restriction at a productive start is productive in the restriction.** -/
theorem isProductive_restrictToProductive {s : V} (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    (G.restrictToProductive s hs).IsProductive R := by
  have key : ∀ R : V, G.IsProductive R → ∀ hR : R ∈ G.productiveReachSet s hs,
      (G.restrictToProductive s hs).IsProductive ⟨R, hR⟩ := by
    intro R h
    induction h with
    | @step R p hp ih =>
      intro hR
      have hpm : p ∈ G.productiveMask R := (G.mem_productiveMask).2 hp
      exact .step (⟨p, hpm⟩ : (G.restrictToProductive s hs).Production ⟨R, hR⟩) fun S hm =>
        ih S.1 hm S.2
  exact key R.1 (G.isProductive_of_mem_productiveReachSet hs R.2) R.2

/-- **The restriction at a productive start is preconditioned and productive.** -/
theorem restrictToProductive_isPreconditioned_productive {s : V}
    (hs : G.IsProductive s) :
    (G.restrictToProductive s hs).IsPreconditioned
        (G.restrictStart s hs) ∧
      (G.restrictToProductive s hs).Productive := by
  have hgen := hs
  have key : ∀ R : V, CountFlow.UsedReaches G (fun T q => q ∈ G.productiveMask T) s R →
      ∀ hR : R ∈ G.productiveReachSet s hgen,
        (G.restrictToProductive s hgen).Reach (G.restrictStart s hgen) ⟨R, hR⟩ := by
    intro R h
    induction h with
    | refl => intro _; exact .refl
    | @step T S hT q hq hm ih =>
      intro _
      exact .step (ih ((G.mem_productiveReachSet hgen).2 hT)) ⟨q, hq⟩ trivial hm
  exact ⟨fun R => key R.1 ((G.mem_productiveReachSet hgen).1 R.2) R.2,
    fun R => G.isProductive_restrictToProductive hgen R⟩

/-- **The restriction at a productive start is an admissible grammar** at the reading on it of any
charge of the skeleton positive on every production the restriction keeps. -/
theorem restrictToProductive_isAdmissibleGrammar {s : V} (hs : G.IsProductive s)
    {γ : G.ProdFun}
    (hγ : ∀ R ∈ G.productiveReachSet s hs,
      ∀ p ∈ G.productiveMask R, 0 < γ R p) :
    (G.restrictToProductive s hs).IsAdmissibleGrammar
      (G.restrictStart s hs)
      (G.restrictToProductiveProdFun s hs γ) := by
  obtain ⟨h2, h3⟩ := G.restrictToProductive_isPreconditioned_productive hs
  exact ⟨h2, h3, fun R _ p => hγ R.1 R.2 p.1 p.2⟩

/-- **The restriction at a productive start is an admissible grammar** at the reading on it of
any charge active on the skeleton (in particular of any positive charge). -/
theorem restrictToProductive_isAdmissibleGrammar_of_isActiveCharge {s : V}
    (hs : G.IsProductive s) {γ : G.ProdFun} (hγ : G.IsActiveCharge s γ) :
    (G.restrictToProductive s hs).IsAdmissibleGrammar
      (G.restrictStart s hs)
      (G.restrictToProductiveProdFun s hs γ) :=
  G.restrictToProductive_isAdmissibleGrammar hs fun R hR p _ =>
    hγ R (((G.mem_productiveReachSet _).1 hR).mono fun _ _ _ => trivial) p

end Skeleton

end PricedGrammars
