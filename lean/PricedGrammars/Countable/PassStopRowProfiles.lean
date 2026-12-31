/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.CoreRuleSetProfile
import PricedGrammars.Countable.ChainCoreRuleSet
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.InliningShareScale

/-!
# The pass/stop chain read as its one rule: exact chain profiles and proper row profiles

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` is the choice chain of the one terminal rule
`R → t_k` (`t_k` = `k` passes, then `a`): inlined onto `{R_0}` its blocks are the paths `t_k`
(`CountableSkeleton.passStopBlockEquiv`), and a chain profile at a solved charge `x` is read on
the rule as the reduced profile, of total the core rule's share scale at `R_0`. A chain profile is
exact at `x` exactly when that row profile is proper (share scale one), at every positive charge,
for a share profile whose passes all have positive shares and whose priced law has row mass one
at `{R_0}`.

## Main results

* `CountableSkeleton.isExactAt_iff_coreShareScale_passStop_eq_one` — positive charge, share
  profile with positive pass shares, solved charge, row mass one of the priced law at `{R_0}`:
  the chain profile is exact at `x` iff the core rule's share scale at `R_0` is one.
* `CountableSkeleton.harmonicPart_passStop_eq_zero_of_zero` — at a closed share profile with
  positive pass shares and a solved charge, a harmonic part vanishing at `R_0` vanishes at every
  rule.

## Modeling decisions

* The chain is `CountableSkeleton.passStop` (production `true` the pass); the row profile is
  `CountableSkeleton.reducedProfile` at `{R_0}`, its share scale
  `CountableSkeleton.coreShareScale`.
* "Exact" is `CountableSkeleton.IsExactAt` at the given solved charge (at its least fixed point
  this is `CountableSkeleton.IsExactProfile`).

## Scope

* That every proper row profile is the row profile of some exact chain profile (the
  correspondence of chain profiles with row profiles) is not stated here.
* Positive pass shares are assumed: with a pass share zero the rules beyond it are not reached
  from `R_0` and the row profile does not see them.
* Row mass one of the priced law at `{R_0}` is assumed (under a charge floor it holds at the least
  fixed point, `CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one`).

## Tags

countable skeleton, chain grammar, core rule set, reduced profile, share scale, exact profile
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- At the core rule set `{R_0}` of the pass/stop chain every core rule has a block. -/
theorem nonempty_block_passStop :
    ∀ R : ({0} : Set ℕ), Nonempty (passStop.Block {0} R) := by
  rintro ⟨r, hr⟩
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨passStopBlockEquiv 0 0⟩

/-- **A harmonic part vanishing at `R_0` vanishes everywhere** on the pass/stop chain, at a
closed share profile whose passes have positive shares and a solved charge. -/
theorem harmonicPart_passStop_eq_zero_of_zero
    {γ : ∀ n, passStop.Production n → ℝ≥0}
    {m : ∀ n, passStop.Production n → ℝ≥0∞} {x : ℕ → ℝ≥0∞}
    (hm : passStop.IsClosedShareProfile m)
    (hpass : ∀ n, 0 < m n true)
    (hx : passStop.IsSolvedCharge γ m x)
    (h0 : passStop.harmonicPart γ m x 0 = 0) :
    passStop.harmonicPart γ m x = 0 := by
  have hh := hx.isHarmonic_harmonicPart hm
  have step : ∀ n, passStop.harmonicPart γ m x n = 0 →
      passStop.harmonicPart γ m x (n + 1) = 0 := by
    intro n hn
    have h := congrFun hh n
    rw [chain_meanMatrix_smul_apply, hn] at h
    have hpos : 0 < passStop.pricingOutput γ m x n true :=
      pricingOutput_pos (hpass n) (hx.pos n) hx.ne_top
    have hmean : chainMean (fun _ b => b.toNat)
        (passStop.pricingOutput γ m x) n ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum true))
      simpa using hpos
    exact (mul_eq_zero.1 h).resolve_left hmean
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => exact step n ih

/-- **Exact chain profiles are exactly the proper row profiles.** On the pass/stop chain, at a
positive charge, a share profile whose passes have positive shares and a solved charge `x` whose
priced law has row mass one at `{R_0}`, the chain profile is exact at `x` iff its row profile at
`{R_0}` is proper: the core rule's share scale at `R_0` is one. -/
theorem isExactAt_iff_coreShareScale_passStop_eq_one
    {γ : ∀ n, passStop.Production n → ℝ≥0}
    {m : ∀ n, passStop.Production n → ℝ≥0∞} {x : ℕ → ℝ≥0∞}
    (hγ : passStop.IsPositiveCharge γ)
    (hm : passStop.IsShareProfile m)
    (hpass : ∀ n, 0 < m n true)
    (hx : passStop.IsSolvedCharge γ m x)
    (hrm : ∀ R : ({0} : Set ℕ),
      passStop.rowMass (passStop.pricingOutput γ m x) {0} R = 1) :
    passStop.IsExactAt γ m x ↔
      passStop.coreShareScale γ m x {0} ⟨0, Set.mem_singleton 0⟩ = 1 := by
  constructor
  · intro h
    exact coreShareScale_eq_one_of_harmonicPart_eq_zero {0} hγ hm.isClosedShareProfile hx hrm
      (congrFun h 0)
  · intro h
    have h0 := harmonicPart_eq_zero_of_coreShareScale_eq_one {0} hγ hm hx nonempty_block_passStop
      hrm (fun R => by
        obtain ⟨r, hr⟩ := R
        rw [Set.mem_singleton_iff] at hr
        subst hr
        exact h) ⟨0, Set.mem_singleton 0⟩
    exact harmonicPart_passStop_eq_zero_of_zero hm.isClosedShareProfile hpass hx h0

end CountableSkeleton

end PricedGrammars

end
