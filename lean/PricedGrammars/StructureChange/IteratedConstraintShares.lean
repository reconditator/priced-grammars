/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.StructureChange.ConstraintProduct
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.IteratedConstraintIso
import PricedGrammars.StructureChange.IteratedConstraintLaw

/-!
# Share vectors and local charges of the iterated constraint

Constraining a grammar `G` by an automaton `𝒜` (formed when not refused, `hs`), then by a second
automaton `ℬ` read on `G_𝒜` (formed when not refused, `hs₁`), gives the iterated constraint;
constraining `G` once by the product `𝒜 × ℬ` (formed, `hs₂`) gives the product constraint. Below
corresponding reached copies the two constrained grammars agree. This file shows that two
quantities a pricing reads below such a copy agree on both: the chart's read-off of the
conditional rows (the conditional share vector) at any two charges that agree there, and the
charge of every local cost family.

## Main results

* `TreeAutomaton.iterated_chartInv_theory` — at the pricing output of an admissible `G` at a share
  vector, the chart's read-off of the iterated conditional rows at a kept production of a reached
  copy equals the chart's read-off of the conditional rows given acceptance by `𝒜 × ℬ` at the
  renamed production, at any two charges that agree on corresponding kept productions.
* `TreeAutomaton.iterated_charge_eq_of_isLocal` — every local uniform cost family charges
  corresponding kept productions of reached copies alike; no hypothesis on `G` beyond the three
  constrained grammars being formed.

## Modeling decisions

* **The agreement between the two constrained grammars.** From a reached copy `((R, q), q′)` of
  the iterated constraint, the renaming `((R, q), q′) ↦ (R, (q, q′))` of copies (reached by
  `TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn`) and the renaming
  `iterKeptProductionEquiv` of productions make the iterated constraint agree with the product
  constraint from `(R, (q, q′))` (`Skeleton.ReachAgreement`). The locality statement reads only
  the productions at that copy, through `TreeAutomaton.iterRestrictAgreement` and
  `iterRestrictAgreement_rootEquiv`; the share-vector statement reads the charges at every rule
  reached, so it uses the same agreement built here with its renaming of rules explicit.
* **Charges are arbitrary.** The chart's read-off is transported at any production functions `γ₁`,
  `γ₂` agreeing on corresponding kept productions; the expected charges are the series
  `expectedCharge`, transported term by term, so no positivity or summability is needed. The
  transport of the chart's read-off along an agreement is
  `PricedGrammars.Pricing.ReachAgreementSolve`'s `Skeleton.ReachAgreement.chartInv_eq`.

## Scope

The agreement and the transported quantities are stated below reached copies only, never at the
fresh starts, where the iterated constraint has two fresh layers and the product constraint one.
The share-vector statement compares the chart's read-offs; that they are share vectors, or that the
constrained grammars priced at them draw the conditional laws, is not stated here. The locality
statement holds for families satisfying `UniformCostFamily.IsLocal` on rules in `Type`.

## Tags

tree automaton, product automaton, iterated constraint, chart, read-off, share vector, local family
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q₁ Q₂ : Type}
  [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]
  (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂) (s : V)

section Agreement

variable (hs : ¬ 𝒜.IsConstrainRefused s)

/-- **The iterated constraint agrees with the product constraint below a reached copy**: from the
copy `((R, q), q′)` of the iterated constraint and its renamed copy `(R, (q, q′))`; the rules
reached correspond along the renaming, their productions along
`TreeAutomaton.iterKeptProductionEquiv`. Here the constraint by the tree automaton `𝒜`, the
constraint by the tree automaton `ℬ` read on the constrained grammar, and the constraint by the
product `𝒜 × ℬ` are all three not refused at their starts. -/
private noncomputable def iterAgreement
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)) :
    ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).ReachAgreement
      ((𝒜.prod ℬ).constrainedGrammar s hs₂) ⟨_, h₁⟩ (𝒜.iterBelowMap ℬ s hs hs₁ hs₂ ⟨_, h₁⟩) :=
  reachAgreementOfReach _ (𝒜.iterBelowMap ℬ s hs hs₁ hs₂)
    (𝒜.iterBelowEquiv ℬ s hs hs₁ hs₂ x hx q' h₁)
    (by
      rintro ⟨u, hu1⟩ ⟨v, hv1⟩ hu hv huv
      obtain ⟨⟨z1, z2⟩, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
      obtain ⟨⟨y1, y2⟩, hy, k', hv'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hv
      dsimp only at hu' hv'
      subst hu' hv'
      have h : (some ⟨z1, (z2, k)⟩ : Option (Σ _ : V, Q₁ × Q₂)) = some ⟨y1, (y2, k')⟩ :=
        congrArg Subtype.val huv
      simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
    (by
      rintro ⟨u, hu1⟩ hu p ⟨v, hv1⟩ hv
      obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
      obtain ⟨y, hy, k', hv'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hv
      dsimp only at hu' hv'
      subst hu' hv'
      have h := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs₁ z hz k hu1 p y hy k'
      rw [← iterKeptProductionEquiv_apply_val (hs₂ := hs₂)] at h
      exact h)
    (by
      rintro ⟨u, hu1⟩ hu p ⟨T, hT1⟩ hT
      obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
      dsimp only at hu'
      subst hu'
      have hS : (productStart G (Q₁ × Q₂) s).mult (some ⟨z.1, (z.2, k)⟩)
          (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ z hz k hu1 p).1 T ≠ 0 := by
        have hT' : (productStart G (Q₁ × Q₂) s).mult (some ⟨z.1, (z.2, k)⟩)
            (𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k hu1 p).1 T ≠ 0 := hT
        rwa [iterKeptProductionEquiv_apply_val] at hT'
      obtain ⟨w, rfl⟩ := exists_of_productStart_mult_ne_zero s _ hS
      have hm := productStart_mult_ne_zero s p.1.1.1 w
      have hy := 𝒜.constrainedGrammar_child_mem s hs _ p.1.1
        ⟨some ⟨w.1, p.1.1.1.2 w⟩, ⟨0, Nat.pos_of_ne_zero hm⟩⟩
      have h₁' := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs₁ z hz k hu1 p
        ⟨w.1, p.1.1.1.2 w⟩ hy ((𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ z hz k hu1 p).1.2 w).2
      have hm' := h₁' ▸ hS
      have hv := ((productStart (𝒜.constrainedGrammar s hs) Q₂
          (𝒜.constrainedStart s hs)).mem_keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)).2
        ((((productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).mem_keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)).1 hu1).step
          p.1 p.2 hm')
      exact ⟨⟨_, hv⟩, hm', rfl⟩)
    (by
      rintro ⟨u, hu1⟩ hu p
      obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
      dsimp only at hu'
      subst hu'
      change (productStart G (Q₁ × Q₂) s).cost _
        (𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k hu1 p).1 = _
      rw [iterKeptProductionEquiv_apply_val]
      rfl)

end Agreement

set_option synthInstance.maxSize 256 in
variable (G) in
/-- **The conditional share vectors of the iterated constraint and of the product constraint agree
below the fresh roots.** With `P` the pricing output of an admissible `G` at a share vector and the
three constrained grammars formed (by the tree automaton `𝒜`, by the tree automaton `ℬ` read on the
constrained grammar, and by the product `𝒜 × ℬ`), at any charges `γ₁` of the iterated constraint and
`γ₂` of the product constraint that agree on corresponding kept productions of reached copies, the
chart's read-off at `γ₁` of the iterated conditional rows, at a production of a reached copy
`((R, q), q′)`, is the chart's read-off at `γ₂` of the conditional rows given acceptance by `𝒜 × ℬ`
at its renaming; the renamed copy `(R, (q, q′))` is reached. -/
theorem iterated_chartInv_theory (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hs : ¬ 𝒜.IsConstrainRefused s)
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (γ₁ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).ProdFun)
    (γ₂ : ((𝒜.prod ℬ).constrainedGrammar s hs₂).ProdFun)
    (hγ : ∀ (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet
        (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
      (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
        (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁))
      (h₂ : some ⟨x.1, (x.2, q')⟩ ∈ (productStart G (Q₁ × Q₂) s).keptReachSet
        ((𝒜.prod ℬ).constraintKept s) none
        ((𝒜.prod ℬ).isMaskProductive_of_not_isConstrainRefused hs₂))
      (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩)
      (e' : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩),
      e'.1 = (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ x hx q' h₁ e).1 →
        γ₁ ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩ e = γ₂ ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩ e') :
    ∀ (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet
        (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
      (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
        (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁))
      (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩),
      ∃ (h₂ : some ⟨x.1, (x.2, q')⟩ ∈ (productStart G (Q₁ × Q₂) s).keptReachSet
          ((𝒜.prod ℬ).constraintKept s) none
          ((𝒜.prod ℬ).isMaskProductive_of_not_isConstrainRefused hs₂))
        (e' : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩),
        e'.1 = (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ x hx q' h₁ e).1 ∧
        ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).chartInv γ₁
            ((𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs₁
              (𝒜.conditionalRows s hs (G.chart γ m)))
            ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩ e =
          ((𝒜.prod ℬ).constrainedGrammar s hs₂).chartInv γ₂
            ((𝒜.prod ℬ).conditionalRows s hs₂ (G.chart γ m))
            ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩ e' := by
  intro x hx q' h₁ E
  refine ⟨𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs₁ hs₂ h₁,
    𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ x hx q' h₁ E,
    𝒜.iterKeptProductionEquiv_apply_val ℬ s hs hs₁ hs₂ x hx q' h₁ E, ?_⟩
  have hβ := chart_evalProb_ne_zero s 𝒜 γ m hadm hm
  have key := ReachAgreement.chartInv_eq (𝒜.iterAgreement ℬ s hs hs₁ hs₂ x hx q' h₁)
    (γ := γ₁) (γ' := γ₂)
    (Q := (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs₁
      (𝒜.conditionalRows s hs (G.chart γ m)))
    (Q' := (𝒜.prod ℬ).conditionalRows s hs₂ (G.chart γ m))
    (by
      rintro ⟨S, hS1⟩ hS p
      obtain ⟨z, hz, k, hS'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hS
      dsimp only at hS'
      subst hS'
      exact (hγ z hz k hS1 _ p _
        (𝒜.iterKeptProductionEquiv_apply_val ℬ s hs hs₁ hs₂ z hz k hS1 p)).symm)
    (by
      rintro ⟨S, hS1⟩ hS p
      obtain ⟨z, hz, k, hS'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hS
      dsimp only at hS'
      subst hS'
      change (𝒜.prod ℬ).conditionalRawRows s (G.chart γ m) (some ⟨z.1, (z.2, k)⟩)
        (𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k hS1 p).1 = _
      rw [iterKeptProductionEquiv_apply_val]
      exact (𝒜.conditionalRows_readOn_some ℬ s hs (G.chart γ m) hβ hs₁ z hz k hS1 p).symm)
    _ CountFlow.UsedReaches.refl E
  exact key.symm

set_option synthInstance.maxSize 256 in
/-- **Locality across the two constraints**: every local uniform cost family charges a kept
production of a reached copy `((R, q), q′)` of the iterated constraint as it charges the
corresponding kept production of the reached copy `(R, (q, q′))` of the product constraint. Here the
constraint by the tree automaton `𝒜`, the constraint by the tree automaton `ℬ` read on the
constrained grammar, and the constraint by the product `𝒜 × ℬ` are all three not refused at their
starts. -/
theorem iterated_charge_eq_of_isLocal (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsLocal)
    (hs : ¬ 𝒜.IsConstrainRefused s)
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) :
    ∀ (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet
        (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
      (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
        (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁))
      (h₂ : some ⟨x.1, (x.2, q')⟩ ∈ (productStart G (Q₁ × Q₂) s).keptReachSet
        ((𝒜.prod ℬ).constraintKept s) none
        ((𝒜.prod ℬ).isMaskProductive_of_not_isConstrainRefused hs₂))
      (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩)
      (e' : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩),
      e'.1 = (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ x hx q' h₁ e).1 →
        (𝓕.family _).charge
            ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁)
            ⟨some ⟨⟨some x, hx⟩, q'⟩, h₁⟩ e =
          (𝓕.family _).charge ((𝒜.prod ℬ).constrainedGrammar s hs₂)
            ⟨some ⟨x.1, (x.2, q')⟩, h₂⟩ e' := by
  intro x hx q' h₁ h₂ E e' he
  obtain ⟨-, hp₁⟩ :=
    ((𝒜.readOn ℬ s hs).constrained_admissible (𝒜.constrainedStart s hs)).2 hs₁ |>.1
  obtain ⟨-, hp₂⟩ := ((𝒜.prod ℬ).constrained_admissible s).2 hs₂ |>.1
  have key := h𝓕 _ _ _ _ hp₁ hp₂ _ _
    (𝒜.iterRestrictAgreement ℬ s hs hs₁ hs₂ x hx q' h₁) E
  have hE : (𝒜.iterRestrictAgreement ℬ s hs hs₁ hs₂ x hx q' h₁).rootEquiv E = e' := by
    rw [iterRestrictAgreement_rootEquiv]
    exact Subtype.ext ((𝒜.iterKeptProductionEquiv_apply_val ℬ s hs hs₁ hs₂ x hx q' h₁ E).trans
      he.symm)
  rw [← hE]
  exact key.symm

end TreeAutomaton

end Skeleton

end PricedGrammars
