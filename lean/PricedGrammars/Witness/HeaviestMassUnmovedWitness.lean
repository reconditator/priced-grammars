/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.DecoratedLaw
public import PricedGrammars.Witness.SelfLoopTailWitness
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Sweep.Laps.ForcedSupport
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.NoChoiceHeaviestMass

/-!
# A heaviest derivation that the minimum does not move

On the grammar `S → a | ⟨A⟩`, `A → ⟨A⟩ | b` (`SelfLoopTailWitness.skeleton`, rules `S = 0`, `A = 1`)
the derivation `a` never meets the one cyclic component `{A}`. With the switch off, every minimum
and every width on `{A}` leaves its mass at the probability of `S → a`; when that production is the
likelier of the two, `a` is the heaviest derivation of the base and of every such forced law, and
the heaviest mass is one number at every minimum.

## Main results

* `Laps.HeaviestUnmovedWitness.unmoved_mass_witness` — with the switch off, at every minimum and
  width: the forced mass of `a` is its base mass `P(a | S)`; and when `P(⟨A⟩ | S) ≤ P(a | S)`, no
  derivation has more, under the base or under the forced law.
* `Laps.HeaviestUnmovedWitness.forcedLaw_singleton_tailDeriv_zero` — with the switch off the forced
  mass of `a` is `P(a | S)`, for every proper subcritical law.
* `Laps.HeaviestUnmovedWitness.forcedLaw_singleton_tailDeriv_zero_of_switch` — with the switch on,
  at every proper, strictly positive, subcritical law, the mass of `a` is zero.

## Modeling decisions

* The derivation `a` is `SelfLoopTailWitness.tailDeriv 0`.
* The switch is off in the main statement: with it on, the start asks for a derivation that enters a
  cyclic component, which `a` does not.

## Scope

One grammar, from the start `S`, at every proper subcritical law. The masses of the other
derivations are bounded, not computed.

## Tags

witness, forced law, forced stay, heaviest derivation
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace HeaviestUnmovedWitness

open Skeleton Condensation DecoratedSkeleton
open SelfLoopTailWitness (skeleton tailDeriv)

/-- The start lies in an acyclic component: no production references it. -/
theorem isAcyclicComponent_zero : IsAcyclicComponent skeleton 0 := by
  rw [isAcyclicComponent_iff_not_isOnCycle]
  rintro ⟨p, T, hT, h⟩
  have key : ∀ U V : Fin 2, Refs skeleton U V → V = 1 := by
    rintro U V ⟨q, hq⟩
    change (if (U = 0 ∧ (q : Fin 2).val = 1 ∧ V = 1) ∨ (U = 1 ∧ (q : Fin 2).val = 0 ∧ V = 1)
      then 1 else 0) ≠ 0 at hq
    by_contra hV
    exact hq (if_neg (by tauto))
  rcases (mem_component_iff _ _ _).1 hT with rfl | ⟨-, h'⟩
  · exact absurd (key _ _ ⟨p, h⟩) (by decide)
  · obtain ⟨U, -, hU⟩ := Relation.TransGen.tail'_iff.1 h'
    exact absurd (key _ _ hU) (by decide)

variable {P : skeleton.ProdFun}

/-- Every node of the derivation `a`, whose root production has no child, is at the start rule. -/
theorem rule_eq_zero (n : DerivationNodes.Node (tailDeriv 0)) : n.rule = 0 := by
  have key : ∀ {R : Fin 2} (p : skeleton.Production R) (_ : ∀ U, skeleton.mult R p U = 0)
      (ch : ∀ U, Fin (skeleton.mult R p U) → skeleton.Derivation U)
      (n : DerivationNodes.Node (Derivation.node p ch)), n.rule = R := by
    intro R p h ch n
    cases n with
    | root => rfl
    | child U i _ => exact (Fin.cast (h U) i).elim0
  exact key (0 : Fin 2) (by decide) _ n

/-- **The forced mass of `a` is `P(a | S)`** at every minimum and width, the switch off. Here `P` is
proper and subcritical. -/
theorem forcedLaw_singleton_tailDeriv_zero (hPp : skeleton.IsProperLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) (σ : DecoratedSkeleton skeleton)
    (hsw : σ.switch = false) :
    σ.forcedLaw P hPp 0 {tailDeriv 0} = ENNReal.ofReal (P 0 0) := by
  rw [forcedLaw_singleton_eq_prob_of_forall_rule hPp hPsub (Or.inl hsw) (tailDeriv 0) fun n => ?_,
    SelfLoopTailWitness.prob_tailDeriv_zero]
  rw [rule_eq_zero n]
  exact ⟨dif_pos isAcyclicComponent_zero, dif_pos isAcyclicComponent_zero⟩

/-- **With the switch on, `a` has mass zero**, at every proper, strictly positive, subcritical law:
the start asks for a derivation that enters a cyclic component. -/
theorem forcedLaw_singleton_tailDeriv_zero_of_switch (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (σ : DecoratedSkeleton skeleton) (hsw : σ.switch = true) :
    σ.forcedLaw P hPp 0 {tailDeriv 0} = 0 := by
  rw [forcedLaw_singleton_eq_zero_iff hPp hPpos hPsub, mem_forcedSupport_iff]
  rintro ⟨-, -, h⟩
  rcases h hsw isAcyclicComponent_zero SelfLoopTailWitness.not_isAcyclicBelow_zero with h | ⟨o, -⟩
  · exact h isAcyclicComponent_zero
  · have key : ∀ U, skeleton.mult (0 : Fin 2) (0 : Fin 2) U = 0 := by decide
    exact (Fin.cast (key o.1) o.2).elim0

/-- **The minimum does not move the heaviest mass** (a witness). On `S → a | ⟨A⟩`, `A → ⟨A⟩ | b`,
with the switch off and any minimum and width on `{A}`: the derivation `a` has forced mass
`P(a | S)`, its probability under the base law `P`; and when `P(⟨A⟩ | S) ≤ P(a | S)` no derivation
from `S` has more, under the forced law or under the base. Here `P` is proper and subcritical. -/
theorem unmoved_mass_witness (hPp : skeleton.IsProperLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (σ : DecoratedSkeleton skeleton) (hsw : σ.switch = false) :
    σ.forcedLaw P hPp 0 {tailDeriv 0} = ENNReal.ofReal (P 0 0) ∧
      skeleton.derivationMeasure P hPp 0 {tailDeriv 0} = ENNReal.ofReal (P 0 0) ∧
      (P 0 1 ≤ P 0 0 → ∀ τ : skeleton.Derivation 0,
        σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal (P 0 0) ∧
        skeleton.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (P 0 0)) := by
  have key : ∀ σ : DecoratedSkeleton skeleton, σ.switch = false → P 0 1 ≤ P 0 0 →
      ∀ τ : skeleton.Derivation 0, σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal (P 0 0) := by
    intro σ hsw hle τ
    have h := forcedLaw_singleton_tailDeriv_zero hPp hPsub σ hsw
    by_cases hτ : τ = tailDeriv 0
    · rw [hτ, h]
    · refine (forcedLaw_singleton_le_one_sub_of_ne hPp hPsub hτ (hPp.1 0 0) h.ge).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hs := hPp.2 0
      rw [Fin.sum_univ_two] at hs
      linarith
  have hbase := (⟨fun _ => 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
    DecoratedSkeleton skeleton).forcedLaw_eq_derivationMeasure_of_unforced (fun _ => rfl)
      (fun _ => rfl) rfl hPp hPsub 0
  refine ⟨forcedLaw_singleton_tailDeriv_zero hPp hPsub σ hsw, ?_, fun hle τ =>
    ⟨key σ hsw hle τ, ?_⟩⟩
  · rw [← hbase]
    exact forcedLaw_singleton_tailDeriv_zero hPp hPsub _ rfl
  · rw [← hbase]
    exact key _ rfl hle τ

end HeaviestUnmovedWitness

end Laps

end PricedGrammars
