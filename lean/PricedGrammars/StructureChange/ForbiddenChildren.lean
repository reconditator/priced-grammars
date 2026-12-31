/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.ImageLaw

/-!
# Forbidden children: one constraint automaton

Given, for productions `p` and references `x` of `p`, the productions forbidden at reference `x` of
`p` (a relation `F R p x q`), the tree automaton `Skeleton.TreeAutomaton.forbidChild F` has as
state at a node the production applied there, or a dead state once a forbidden pair occurs at or
below the node. On a skeleton it accepts exactly the derivations in which no forbidden
production sits at a forbidden reference; constraining the grammar by it is refused exactly when no
derivation from the start avoids every forbidden pair; otherwise the constrained grammar is
admissible at the charge of every cost family holding the skeleton ticket, and at every share
vector its from-zero solves are a fixed point and its pricing output is a proper,
strictly positive, subcritical law.

## Main definitions

* `Skeleton.Derivation.AvoidsChild F τ` — no node of `τ` at a rule `R` applying `p` has, at a
  reference `x`, a child applying `q` with `F R p x q`.
* `Skeleton.TreeAutomaton.forbidChild F` — the constraint automaton forbidding the pairs of `F`.

## Main results

* `Skeleton.TreeAutomaton.isAcceptedBy_forbidChild_iff` — a derivation is accepted
  exactly when it avoids every forbidden pair.
* `Skeleton.TreeAutomaton.forbidChild_isConstrainRefused_iff` — the constraint is
  refused exactly when no derivation from the start avoids every forbidden pair.
* `Skeleton.TreeAutomaton.forbidChild_not_isConstrainRefused`,
  `Skeleton.TreeAutomaton.forbidChild_isMaskProductive` — some derivation from the start
  avoiding every forbidden pair: the constraint is not refused, so the fresh start of the product
  skeleton derives along the kept transitions.
* `Skeleton.TreeAutomaton.forbidChild_admissible` — some derivation from the start
  avoiding every forbidden pair: the constraint is not refused, and the constrained grammar is
  admissible at the charge of every cost family holding the skeleton ticket.
* `Skeleton.TreeAutomaton.forbidChild_pricesSafely` — under the same hypotheses, at every share
  vector of the constrained grammar and the charge of every such family: the from-zero
  solves are a fixed point of the charged operator, and the pricing output is proper, strictly
  positive and subcritical.

## Modeling decisions

* **The states.** A state is `Option (Σ R, G.Production R)`: `some ⟨R, p⟩` at a node applying `p`
  whose subtree has no forbidden pair, `none` (dead) otherwise; the accepting states are the live
  ones. The relation `F` is any predicate, read with classical decidability in the transition;
  the statements on the constrained grammar take any decidable equality on the states' payload
  `Σ R, G.Production R`.
* **Derivations.** Every derivation is a tree of production nodes.
* **The constrained grammar** is `Skeleton.TreeAutomaton.constrainedGrammar` at its start
  `Skeleton.TreeAutomaton.constrainedStart`, with the family's charge on it
  (`Skeleton.TreeAutomaton.constrained_admissible`); copies left with no production are dropped.
  It is formed only when the constraint is not refused; the proof it takes is
  `Skeleton.TreeAutomaton.forbidChild_not_isConstrainRefused`, from a derivation avoiding every
  forbidden pair.

## Scope

* Only the forbidden-children constraint is treated; required substructures and other automata
  are not.
* Nothing is said about the language of the constrained grammar, its ambiguity, or the law it
  draws at the conditional share vector.

## Tags

tree automaton, constraint, forbidden child, admissible grammar
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace Derivation

/-- **A derivation avoids the forbidden children** of `F`: at no node of a rule `R` applying a
production `p` does a child at a reference `x` apply a production `q` with `F R p x q`. -/
inductive AvoidsChild
    (F : ∀ (R : V) (p : G.Production R) (x : Σ S, Fin (G.mult R p S)), G.Production x.1 → Prop) :
    ∀ {R : V}, G.Derivation R → Prop
  | node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
      (hch : ∀ S i, AvoidsChild F (ch S i))
      (hF : ∀ (x : Σ S, Fin (G.mult R p S)) (q : G.Production x.1)
        (chq : ∀ T, Fin (G.mult x.1 q T) → G.Derivation T),
        ch x.1 x.2 = .node q chq → ¬ F R p x q) :
      AvoidsChild F (.node p ch)

end Derivation

namespace TreeAutomaton

open Classical in
/-- **The forbidden-children automaton** of a relation `F` (production `q` forbidden at reference
`x` of production `p`): the state at a node applying `p` is `some ⟨R, p⟩` when every child is live
and applies a production not forbidden at its reference, and the dead state `none` otherwise; the
accepting states are the live ones. -/
noncomputable def forbidChild
    (F : ∀ (R : V) (p : G.Production R) (x : Σ S, Fin (G.mult R p S)), G.Production x.1 → Prop) :
    G.TreeAutomaton (Option (Σ R : V, G.Production R)) where
  step R p c :=
    if ∀ x, ∃ q : G.Production x.1, c x = some ⟨x.1, q⟩ ∧ ¬ F R p x q then some ⟨R, p⟩ else none
  accepting := Finset.univ.filter fun q => q.isSome

variable (F : ∀ (R : V) (p : G.Production R) (x : Σ S, Fin (G.mult R p S)), G.Production x.1 → Prop)

open Classical in
/-- The transition of the forbidden-children automaton, unfolded. -/
theorem forbidChild_step (R : V) (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => Option (Σ T : V, G.Production T)) p) :
    (forbidChild F).step R p c =
      if ∀ x, ∃ q : G.Production x.1, c x = some ⟨x.1, q⟩ ∧ ¬ F R p x q then some ⟨R, p⟩
      else none :=
  rfl

/-- The state of a derivation under the forbidden-children automaton, on a skeleton: a
derivation avoiding the forbidden pairs is a node whose state is its root production; any other
derivation has the dead state. -/
theorem evalState_forbidChild {R : V} (τ : G.Derivation R) :
    (τ.AvoidsChild F → ∃ p ch, τ = .node p ch ∧
      (forbidChild F).evalState τ = some (some ⟨R, p⟩)) ∧
    (¬ τ.AvoidsChild F → (forbidChild F).evalState τ = some none) := by
  induction τ with
  | @node R p ch ih =>
    have hsome : ∀ x : Σ S, Fin (G.mult R p S),
        ((forbidChild F).evalState (ch x.1 x.2)).isSome :=
      fun x => evalState_isSome _ _
    have hev : (forbidChild F).evalState (.node p ch) =
        some ((forbidChild F).step R p
          fun x => ((forbidChild F).evalState (ch x.1 x.2)).get (hsome x)) := by
      rw [evalState, dif_pos hsome]
    have hget : ∀ (x : Σ S, Fin (G.mult R p S)) (o : Option (Σ T : V, G.Production T)),
        (forbidChild F).evalState (ch x.1 x.2) = some o →
          ((forbidChild F).evalState (ch x.1 x.2)).get (hsome x) = o := by
      intro x o h
      simp [h]
    refine ⟨fun hav => ⟨p, ch, rfl, ?_⟩, fun hav => ?_⟩
    · rw [hev]
      cases hav with
      | node _ _ hch hF =>
        rw [forbidChild_step]
        rw [if_pos]
        intro x
        obtain ⟨q, chq, hq, hs⟩ := (ih x.1 x.2).1 (hch x.1 x.2)
        exact ⟨q, hget x _ hs, hF x q chq hq⟩
    · rw [hev]
      rw [forbidChild_step]
      rw [if_neg]
      intro hc
      have hchild : ∀ S i, (ch S i).AvoidsChild F := by
        intro S i
        by_contra hn
        obtain ⟨q, hq, -⟩ := hc ⟨S, i⟩
        rw [hget ⟨S, i⟩ none ((ih S i).2 hn)] at hq
        exact Option.some_ne_none _ hq.symm
      refine hav (.node p ch hchild fun x q chq hq => ?_)
      obtain ⟨q', chq', hq', hs⟩ := (ih x.1 x.2).1 (hchild x.1 x.2)
      rw [hq] at hq'
      obtain ⟨rfl, -⟩ := Derivation.node.inj hq'
      obtain ⟨q'', hc', hF⟩ := hc x
      rw [hget x _ hs] at hc'
      simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hc'
      rw [hc']
      exact hF

/-- **The forbidden-children automaton accepts exactly the derivations avoiding the forbidden
pairs**, on a skeleton. -/
theorem isAcceptedBy_forbidChild_iff {R : V} (τ : G.Derivation R) :
    (forbidChild F).IsAcceptedBy τ ↔ τ.AvoidsChild F := by
  constructor
  · rintro ⟨q, hq, he⟩
    by_contra h
    rw [(evalState_forbidChild F τ).2 h, Option.some.injEq] at he
    subst he
    simp [forbidChild] at hq
  · intro h
    obtain ⟨p, ch, -, he⟩ := (evalState_forbidChild F τ).1 h
    exact ⟨_, by simp [forbidChild], he⟩

variable [DecidableEq (Σ R : V, G.Production R)]

/-- **Refusal.** On a skeleton, constraining by the forbidden-children automaton is
refused exactly when no derivation from the start avoids every forbidden pair. -/
theorem forbidChild_isConstrainRefused_iff (s : V) :
    (forbidChild F).IsConstrainRefused s ↔ ¬ ∃ τ : G.Derivation s, τ.AvoidsChild F := by
  rw [(constrained_admissible (forbidChild F) s).1]
  simp_rw [isAcceptedBy_forbidChild_iff F]

/-- **The constraint is not refused.** On a skeleton with a derivation from the start
avoiding every forbidden pair, the constraint is not refused: the proof the constrained grammar
takes. -/
theorem forbidChild_not_isConstrainRefused (s : V)
    (h : ∃ τ : G.Derivation s, τ.AvoidsChild F) : ¬ (forbidChild F).IsConstrainRefused s :=
  fun hc => (forbidChild_isConstrainRefused_iff F s).1 hc h

/-- The fresh start of the product skeleton derives along the transitions kept by the constraint of
the forbidden-children automaton, when some derivation from the start avoids every forbidden pair.
-/
theorem forbidChild_isMaskProductive (s : V)
    (h : ∃ τ : G.Derivation s, τ.AvoidsChild F) :
    (TreeAutomaton.productStart G (Option (Σ R : V, G.Production R)) s).IsMaskProductive
      ((forbidChild F).constraintKept s) none :=
  (forbidChild F).isMaskProductive_of_not_isConstrainRefused
    (forbidChild_not_isConstrainRefused F s h)

/-- **Admissibility.** On a skeleton with a derivation from the start avoiding every
forbidden pair, the constraint is not refused, and the constrained grammar is admissible at its
start and the charge of every cost family holding the skeleton ticket. -/
theorem forbidChild_admissible (s : V)
    (h : ∃ τ : G.Derivation s, τ.AvoidsChild F) :
    ¬ (forbidChild F).IsConstrainRefused s ∧
      ∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
        ((forbidChild F).constrainedGrammar s
            (forbidChild_not_isConstrainRefused F s h)).IsAdmissibleGrammar
          ((forbidChild F).constrainedStart s (forbidChild_not_isConstrainRefused F s h))
          ((𝓕.family _).charge
            ((forbidChild F).constrainedGrammar s (forbidChild_not_isConstrainRefused F s h))) :=
  ⟨forbidChild_not_isConstrainRefused F s h,
    ((constrained_admissible (forbidChild F) s).2 (forbidChild_not_isConstrainRefused F s h)).2⟩

/-- **Safety at every share vector.** On a skeleton with a derivation from the start
avoiding every forbidden pair, at the charge of every cost family holding the skeleton ticket and
every share vector `m'` of the constrained grammar: the from-zero solves are a fixed
point of the charged operator, and the pricing output is proper, strictly positive and
subcritical. -/
theorem forbidChild_pricesSafely (s : V)
    (h : ∃ τ : G.Derivation s, τ.AvoidsChild F) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.HasSkeletonTickets)
    (m' : ((forbidChild F).constrainedGrammar s
        (forbidChild_not_isConstrainRefused F s h)).ProdFun)
    (hm' : ((forbidChild F).constrainedGrammar s
        (forbidChild_not_isConstrainRefused F s h)).IsShareVector m') :
    ((forbidChild F).constrainedGrammar s
        (forbidChild_not_isConstrainRefused F s h)).IsNonnegFixedPoint
        ((𝓕.family _).charge
          ((forbidChild F).constrainedGrammar s
              (forbidChild_not_isConstrainRefused F s h))) m'
        (((forbidChild F).constrainedGrammar s
            (forbidChild_not_isConstrainRefused F s h)).chargedLfp
          ((𝓕.family _).charge
            ((forbidChild F).constrainedGrammar s
                (forbidChild_not_isConstrainRefused F s h)))
          m') ∧
      ((forbidChild F).constrainedGrammar s
          (forbidChild_not_isConstrainRefused F s h)).IsProperLaw
        (((forbidChild F).constrainedGrammar s
              (forbidChild_not_isConstrainRefused F s h)).chart
          ((𝓕.family _).charge
            ((forbidChild F).constrainedGrammar s
                (forbidChild_not_isConstrainRefused F s h)))
          m') ∧
      ((forbidChild F).constrainedGrammar s
          (forbidChild_not_isConstrainRefused F s h)).IsPositiveLaw
        (((forbidChild F).constrainedGrammar s
              (forbidChild_not_isConstrainRefused F s h)).chart
          ((𝓕.family _).charge
            ((forbidChild F).constrainedGrammar s
                (forbidChild_not_isConstrainRefused F s h)))
          m') ∧
      ((forbidChild F).constrainedGrammar s
          (forbidChild_not_isConstrainRefused F s h)).IsSubcriticalLaw
        (((forbidChild F).constrainedGrammar s
              (forbidChild_not_isConstrainRefused F s h)).chart
          ((𝓕.family _).charge
            ((forbidChild F).constrainedGrammar s
                (forbidChild_not_isConstrainRefused F s h)))
          m') := by
  have hadm := (forbidChild_admissible F s h).2 𝓕 h𝓕
  exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos hm'.1 hadm.productive,
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm'⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
