/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammarProductiveRestriction
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# One terminal rule at share scale two

The grammar `R → a` at the charge `1` and the share `2`. The charged operator is the constant
`1/2`, so the one fixed point is `1/2`. A grow grammar rescales the shares it keeps to share scale
one, so its least fixed point is `1` at every cap. At shares of share scale above one the grow
grammars' limit can therefore lie above every fixed point.

## Main definitions

* `DoubledTerminalShareWitness.terminalRule` — one rule, one production, no reference.

## Main results

* `DoubledTerminalShareWitness.gfp_eq`, `DoubledTerminalShareWitness.chargedLfp_eq` — the greatest
  and the least fixed point are `1/2`.
* `DoubledTerminalShareWitness.growValue_succ_eq` — every grow value from the first level on is `1`.
* `DoubledTerminalShareWitness.chargedLfp_growGrammar_eq` — the least fixed point of every grow
  grammar is `1`.
* `DoubledTerminalShareWitness.chargedLfp_renormalizedRestrictedShares_eq` — so is the least fixed
  point of the productive restriction at the renormalised shares.

## Modeling decisions

* The share is `2` at the one production; the shares are unnormalised with share scale `2`.

## Scope

One grammar. At share scale at most one the grow grammars' limit superior at a productive start is
at most the greatest fixed point (`CountableSkeleton.limsup_chargedLfp_growGrammar_le_gfp`).

## Tags

countable skeleton, witness, share scale, grow grammar, greatest fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoubledTerminalShareWitness

/-- **One rule with one terminal production**: `R → a`. -/
abbrev terminalRule : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- The charge `1`. -/
def oneCharge : ∀ R, terminalRule.Production R → ℝ≥0 := fun _ _ => 1

/-- The share `2`. -/
def twoShares : ∀ R, terminalRule.Production R → ℝ≥0∞ := fun _ _ => 2

/-- A series over the one production is its term. -/
theorem tsum_production (f : Unit → ℝ≥0∞) : ∑' p, f p = f () := by
  rw [tsum_fintype, Fintype.sum_unique]

theorem productive_terminalRule : terminalRule.Productive := fun _ =>
  .step () fun _ h => absurd rfl h

theorem isUnnormalizedShares_twoShares : terminalRule.IsUnnormalizedShares twoShares :=
  fun _ _ => ⟨two_pos, ENNReal.ofNat_ne_top⟩

theorem shareScale_twoShares (R : Unit) : terminalRule.shareScale twoShares R = 2 :=
  tsum_production fun _ => 2

theorem hasChargeFloor_oneCharge : terminalRule.HasChargeFloor oneCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

theorem chargedPhiAtShares_terminalRule (m : ∀ R, terminalRule.Production R → ℝ≥0∞)
    (x : Unit → ℝ≥0∞) (R : Unit) :
    terminalRule.chargedPhiAtShares oneCharge m x R = (m R ())⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine (tsum_production _).trans ?_
  simp [prodCharge, oneCharge]

/-- **The greatest fixed point is `1/2`.** Here the grammar is `R → a` at the charge `1` and the
share `2`. -/
theorem gfp_eq (R : Unit) :
    (terminalRule.chargedPhiAtShares oneCharge twoShares).gfp R = 2⁻¹ := by
  rw [← OrderHom.map_gfp]
  exact chargedPhiAtShares_terminalRule _ _ R

/-- **The least fixed point is `1/2`.** Here the grammar is `R → a` at the charge `1` and the share
`2`. -/
theorem chargedLfp_eq (R : Unit) : terminalRule.chargedLfp oneCharge twoShares R = 2⁻¹ := by
  rw [← congrFun (chargedPhiAtShares_chargedLfp oneCharge twoShares) R]
  exact chargedPhiAtShares_terminalRule _ _ R

/-- **Every grow value from the first level on is `1`**: the kept share `2` is rescaled to `1`. Here
the grammar is `R → a` at the charge `1` and the share `2`. -/
theorem growValue_succ_eq (n : ℕ) (R : Unit) :
    terminalRule.growValue oneCharge twoShares (n + 1) R = 1 := by
  have hk : terminalRule.IsGrowKept (n + 1) (R := R) () := fun _ h => absurd rfl h
  have hkept : (terminalRule.keptShares twoShares
      fun _ => {p | terminalRule.IsGrowKept (n + 1) p}) R () = 2 := by
    rw [keptShares_apply]
    exact Set.indicator_of_mem hk _
  rw [growValue_succ, chargedPhiAtShares_terminalRule, growKeptShares,
    show terminalRule.shareScale (terminalRule.keptShares twoShares
      fun _ => {p | terminalRule.IsGrowKept (n + 1) p}) R = 2 from
      (tsum_production _).trans hkept, hkept,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, inv_one]

/-- **The least fixed point of every grow grammar is `1`** at the start `(R, 0)`. Here the grammar
is `R → a`, whose rule is productive, at the charge `1` and the share `2`. -/
theorem chargedLfp_growGrammar_eq (K : ℕ)
    (h : terminalRule.IsProductive () ∧ terminalRule.depth () + 0 ≤ terminalRule.depth () + K) :
    (terminalRule.growGrammar (terminalRule.depth () + K)).chargedLfp
      (terminalRule.growCharge (terminalRule.depth () + K) oneCharge)
      (terminalRule.growShares (terminalRule.depth () + K) twoShares) ⟨((), 0), h⟩ = 1 := by
  rw [chargedLfp_growGrammar]
  have hd : 0 < terminalRule.depth () := depth_pos _ (productive_terminalRule ())
  obtain ⟨n, hn⟩ : ∃ n, terminalRule.depth () + K - 0 = n + 1 :=
    ⟨terminalRule.depth () + K - 1, by omega⟩
  exact (congrArg (fun k => terminalRule.growValue oneCharge twoShares k ()) hn).trans
    (growValue_succ_eq n ())

/-- **The productive restriction's least fixed point at the renormalised shares is `1`**, above the
skeleton's `1/2`. Here the grammar is `R → a` at the charge `1` and the share `2`. -/
theorem chargedLfp_renormalizedRestrictedShares_eq (R : {R : Unit // terminalRule.IsProductive R}) :
    terminalRule.productiveRestriction.chargedLfp (fun R p => oneCharge R.1 p.1)
      (terminalRule.renormalizedRestrictedShares twoShares) R = 1 :=
  tendsto_nhds_unique (tendsto_growValue_productiveRestriction hasChargeFloor_oneCharge
      isUnnormalizedShares_twoShares
      (fun R => by rw [shareScale_twoShares]; exact ENNReal.ofNat_ne_top) R)
    ((Filter.tendsto_add_atTop_iff_nat 1).1 (by
      simp only [growValue_succ_eq]
      exact tendsto_const_nhds))

end DoubledTerminalShareWitness

end CountableSkeleton

end PricedGrammars
