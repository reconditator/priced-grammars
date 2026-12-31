/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.Witness.CountableReducibleCoreShareScaleWitness
import PricedGrammars.Countable.DisjointUnionSolvedCharge
import PricedGrammars.Countable.FreshStartExactness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# A size-biased row that vanishes at a production with a reference

Above the skeleton of `PricedGrammars.Witness.CountableReducibleCoreShareScaleWitness`, a rule `o →
a | a` beside an inexact chain, put a start that references `o`. The profile is inexact on the
chain, but the harmonic part is zero at `o` and at the start, so the size-biased mass of the
production of the start is zero, although the production has a reference.

## Main results

* `CountableSkeleton.ReducibleCoreShareScaleWitness.sizeBiased_eq_zero_not_isTerminal` — the facts
  together.

## Modeling decisions

* The start is a fresh rule with one production of share one, at the unit charge. The size-biased
  mass is `P(p)·Σ_S c_p(S)𝔥(S)/𝔥(R)`, with `0/0 = 0`.

## Scope

* One skeleton.

## Tags

witness, size-biased row, harmonic part, irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReducibleCoreShareScaleWitness

/-- **The skeleton**: a start that references `o`, above `o → a | a` and the chain. -/
abbrev startAbove : CountableSkeleton (Option ℕ) :=
  stopBesideChain.addStart fun _ : PUnit => (0 : ℕ)

/-- **The shares**: one at the start, the shares of the lower skeleton elsewhere. -/
def startShares : ∀ o, startAbove.Production o → ℝ≥0∞ :=
  stopBesideChain.addStartRows (fun _ : PUnit => (0 : ℕ)) shares fun _ => 1

/-- **The size-biased row can vanish at a production with a reference**: the profile is a share
profile with a solved charge and a harmonic part that is not zero, and the production of the start,
which has a reference, has size-biased mass zero. Here the grammar is a start that references `o`,
above `o → a | a` and the inexact chain, at the unit charge and the shares `startShares`. -/
theorem sizeBiased_eq_zero_not_isTerminal :
    startAbove.IsShareProfile startShares ∧
      startAbove.IsSolvedCharge startAbove.unitCharge startShares
        (startAbove.chargedLfp startAbove.unitCharge startShares) ∧
      startAbove.harmonicPart startAbove.unitCharge startShares
        (startAbove.chargedLfp startAbove.unitCharge startShares) ≠ 0 ∧
      startAbove.pricingOutput startAbove.unitCharge startShares
          (startAbove.chargedLfp startAbove.unitCharge startShares) none PUnit.unit *
        (∑ S ∈ (startAbove.mult none PUnit.unit).support,
          (startAbove.mult none PUnit.unit S : ℝ≥0∞) *
            startAbove.harmonicPart startAbove.unitCharge startShares
              (startAbove.chargedLfp startAbove.unitCharge startShares) S) /
        startAbove.harmonicPart startAbove.unitCharge startShares
          (startAbove.chargedLfp startAbove.unitCharge startShares) none = 0 ∧
      ¬ startAbove.IsTerminal (R := none) PUnit.unit := by
  have hsp : startAbove.IsShareProfile startShares := by
    refine ⟨fun o p => ?_, fun o => ?_⟩
    · cases o with
      | none => exact ⟨one_pos, ENNReal.one_ne_top⟩
      | some R => exact isShareProfile_shares.1 R p
    · cases o with
      | none => exact (tsum_fintype (β := PUnit) _).trans (by simp [startShares, addStartRows])
      | some R => exact isShareProfile_shares.2 R
  have hl := isPricingLumpingOf_addStart_some (G := stopBesideChain)
    (fun _ : PUnit => (0 : ℕ)) startAbove.unitCharge startShares
  have hh : ∀ R, stopBesideChain.harmonicPart stopBesideChain.unitCharge shares solvedCharge R =
      startAbove.harmonicPart startAbove.unitCharge startShares
        (startAbove.chargedLfp startAbove.unitCharge startShares) (some R) := fun R => by
    rw [← chargedLfp_eq]
    have h1 : stopBesideChain.chargedLfp stopBesideChain.unitCharge shares =
        startAbove.chargedLfp startAbove.unitCharge startShares ∘ some := hl.chargedLfp_eq_comp
    rw [h1]
    exact congrFun (hl.harmonicPart_comp _) R
  have h0 : startAbove.harmonicPart startAbove.unitCharge startShares
      (startAbove.chargedLfp startAbove.unitCharge startShares) (some 0) = 0 := by
    rw [← hh, harmonicPart_zero]
  refine ⟨hsp, ?_, fun h => ?_, ?_, fun h => ?_⟩
  · refine isSolvedCharge_chargedLfp (addStart_productive _ productive) hsp.1
      (hasPositiveRuleFloor_of_hasFiniteProductions (G := startAbove) (fun o => ?_)
        (isPositiveCharge_unitCharge) fun o p => (hsp.1 o p).2)
    cases o with
    | none => exact inferInstanceAs (Finite PUnit)
    | some R => exact inferInstanceAs (Finite Bool)
  · have h1 := congrFun h (some 1)
    rw [← hh, harmonicPart_succ, Pi.zero_apply, pow_zero] at h1
    exact one_ne_zero h1
  · rw [Finset.sum_eq_zero, mul_zero, ENNReal.zero_div]
    intro S hS
    have hS0 : S = some 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hS) (Finsupp.single_eq_of_ne hne)
    rw [hS0, h0, mul_zero]
  · have h1 := DFunLike.congr_fun h (some (0 : ℕ))
    exact one_ne_zero ((Finsupp.single_eq_same).symm.trans h1)

end ReducibleCoreShareScaleWitness

end CountableSkeleton

end PricedGrammars
