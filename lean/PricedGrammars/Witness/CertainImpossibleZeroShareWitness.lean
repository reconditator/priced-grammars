/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CertainImpossible
import PricedGrammars.Pricing.ClosedFaceExpectedCharge
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.StructureChange.ConstrainRefusal

/-!
# Witness: at a zero share an accepted set can be impossible and not refused

On a grammar admissible at a positive charge, at a share vector, strictly positive by definition,
the derivations accepted by a tree automaton have probability zero under the pricing output exactly
when its constraint is refused, and one exactly when the constraint by the complement automaton is
(by `Skeleton.FiniteMachineWeighting.ofAutomaton_conditional_theory`, at the automaton and at its
complement). One rule with two productions, at the shares `2` and `0`, shows that both equivalences
fail when a share is zero.

## Main definitions

* `ZeroShareWitness.graph`, `ZeroShareWitness.shares` — one rule with two productions that reference
  nothing, and the shares `2` and `0` on them.
* `ZeroShareWitness.rootIs` — the automaton that accepts the derivations whose root production is a
  given one.

## Main results

* `ZeroShareWitness.zero_share` — one rule with two productions that reference nothing: at the share
  vector `(2, 0)` and every positive charge, an accepted set has probability zero and its constraint
  is not refused, and the complementary set has probability one while the constraint by the
  complement of its automaton is not refused.
* `ZeroShareWitness.chart_shares` — the pricing output there is one and zero, at every positive
  charge.

## Modeling decisions

* The shares are a closed share vector (`Skeleton.IsClosedShare`): nonnegative, with every row
  summing to the number of its productions.

## Scope

* One grammar and one closed share vector, at every positive charge.

## Tags

tree automaton, constraint, complement, closed share vector, probability zero, witness
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace ZeroShareWitness

open Skeleton

/-- One rule with two productions that reference nothing. -/
def graph : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The closed share vector `2` on the production `true` and `0` on the production `false`. -/
def shares : graph.ProdFun := fun _ (p : Bool) => if p then 2 else 0

/-- The automaton whose state is the production applied at the root, accepting the state `b`. -/
def rootIs (b : Bool) : graph.TreeAutomaton Bool where
  step _ p _ := p
  accepting := {b}

theorem isClosedShare_shares : graph.IsClosedShare shares := by
  refine ⟨fun R (p : Bool) => ?_, fun R => ?_⟩
  · cases p <;> simp [shares]
  · change ∑ p : Bool, (if p then (2 : ℝ) else 0) = (Fintype.card Bool : ℝ)
    simp

/-- The pricing output is one on the production `true` and zero on `false`, at every positive
charge, at the shares `2` and `0` on the two productions of one rule that reference nothing. -/
theorem chart_shares {γ : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) (p : Bool) :
    graph.chart γ shares () p = if p then 1 else 0 := by
  have hprod : (graph.maskSub isClosedShare_shares.support).Productive := fun R => by
    obtain ⟨p⟩ := (graph.maskSub isClosedShare_shares.support).nonempty R
    exact .step p fun S hS => absurd rfl hS
  have h := (graph.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ shares
    isClosedShare_shares hprod).2 ()
  have hc : ∀ x (p : Bool), graph.prodCharge γ x (R := ()) p = γ () p := fun x p => by
    simp [prodCharge, graph]
  have ht : (0 : ℝ) < γ () true := hγ () true
  have hn : (graph.n () : ℝ) = 2 := by
    change ((Fintype.card Bool : ℕ) : ℝ) = 2
    simp
  have h1 : graph.chargedLfp γ shares () = γ () true := by
    rw [← h]
    unfold chargedPhiAtShares
    rw [hn]
    change 2 / ∑ p : Bool, shares () p * (graph.prodCharge γ _ (R := ()) p)⁻¹ = _
    simp only [hc, Fintype.sum_bool, shares]
    field_simp
    simp
  change shares () p * graph.chargedLfp γ shares () /
    ((graph.n () : ℝ) * graph.prodCharge γ (graph.chargedLfp γ shares) (R := ()) p) = _
  rw [hc, h1, hn]
  cases p <;> simp [shares, ht.ne']

/-- The derivation that applies the production `b`. -/
def leaf (b : Bool) : graph.Derivation () := .node b fun _ i => i.elim0

theorem isAcceptedBy_iff (b : Bool) (τ : graph.Derivation ()) :
    (rootIs b).IsAcceptedBy τ ↔ τ = leaf b := by
  obtain ⟨p, ch⟩ := τ
  have hch : ch = fun _ i => i.elim0 := by funext _ i; exact i.elim0
  subst hch
  have h : (rootIs b).evalState (leaf p) = some p :=
    dif_pos fun x : Σ S, Fin (graph.mult () p S) => x.2.elim0
  constructor
  · rintro ⟨q, hq, hpq⟩
    obtain rfl : p = q := Option.some.inj (h.symm.trans hpq)
    obtain rfl : p = b := Finset.mem_singleton.1 hq
    rfl
  · intro hp
    obtain rfl : p = b := by injection hp
    exact ⟨p, Finset.mem_singleton_self _, h⟩

/-- **Strict positivity of the shares is needed**: on one rule with two productions that reference
nothing, at the closed share vector `(2, 0)` and every positive charge, the derivations accepted by
an automaton have probability zero while its constraint is not refused, and those accepted by
another have probability one while the constraint by its complement is not refused. -/
theorem zero_share :
    graph.IsClosedShare shares ∧ ∀ γ : graph.ProdFun, graph.IsPositiveCharge γ →
      ∃ hP : graph.IsProperLaw (graph.chart γ shares),
        (graph.derivationMeasure _ hP () {τ | (rootIs false).IsAcceptedBy τ} = 0 ∧
          ¬(rootIs false).IsConstrainRefused ()) ∧
        (graph.derivationMeasure _ hP () {τ | (rootIs true).IsAcceptedBy τ} = 1 ∧
          ¬(rootIs true).complement.IsConstrainRefused ()) := by
  refine ⟨isClosedShare_shares, fun γ hγ => ?_⟩
  have hP : graph.IsProperLaw (graph.chart γ shares) := by
    refine ⟨fun R (p : Bool) => ?_, fun R => ?_⟩
    · rw [chart_shares hγ p]
      split_ifs <;> norm_num
    · change ∑ p : Bool, graph.chart γ shares () p = 1
      simp [chart_shares hγ]
  have hsub : graph.IsSubcriticalLaw (graph.chart γ shares) :=
    isSubcriticalLaw_chart_of_isClosedShare hγ isClosedShare_shares fun R => by
      obtain ⟨p⟩ := (graph.maskSub isClosedShare_shares.support).nonempty R
      exact .step p fun S hS => absurd rfl hS
  have hset : ∀ b, {τ | (rootIs b).IsAcceptedBy τ} = {leaf b} := fun b =>
    Set.ext fun τ => isAcceptedBy_iff b τ
  have hprob : ∀ b, Derivation.prob (graph.chart γ shares) (leaf b) = if b then 1 else 0 := by
    intro b
    rw [← chart_shares hγ b]
    exact Derivation.prob_node_of_mult_eq_zero (G := graph) _ b (fun _ => rfl) _
  refine ⟨hP, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hset, RootConditioning.derivationMeasure_singleton graph hP hsub, hprob]
    simp
  · rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    exact ⟨leaf false, (isAcceptedBy_iff _ _).2 rfl⟩
  · rw [hset, RootConditioning.derivationMeasure_singleton graph hP hsub, hprob]
    simp
  · rw [TreeAutomaton.isConstrainRefused_complement_iff]
    intro h
    have := (isAcceptedBy_iff true _).1 (h (leaf false))
    have h1 : false = true := by injection this
    exact absurd h1 (by decide)

end ZeroShareWitness

end PricedGrammars
