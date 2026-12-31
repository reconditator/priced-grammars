/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Witness.CountableHaltingChainWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.ComputablePricingOutput
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Witness.CountableComputablePresentationWitness

/-!
# Witness: without a productive skeleton the pricing output is not upper semicomputable

On the code chains `R_k → ⟨R_{k+1}⟩` (before the code halts) and `R_k → a` (after), presented
computably over the codes of partial recursive functions at an input `n`, at the unit charge and
share one, every rule has one production, and the pricing output at the solved charge gives it
probability `1` when the code halts on `n` and `0` when it does not. The `0` is the value the
pricing output takes at a rule whose least fixed point is infinite: when the code does not halt no
rule is productive, the least fixed point is `∞` at every rule, and the production charge of the one
production is `∞` as well. So the chart's row, read at every rule of a computable presentation,
carries the halting problem: as a family over the codes it is lower semicomputable and not upper
semicomputable, at every level.

## Main results

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `pricingOutput_codeChain_of_dom`, `pricingOutput_codeChain_of_not_dom` — on the code chain at
  the unit charge and share one, the pricing output at the solved charge is `1` at every rule
  when the code halts on `n`, and `0` at every rule when it does not.
* `not_isUpperSemicomputable_of_dom_of_not_dom` — a family over the codes that is `1` at the
  codes that halt on `n` and `0` at the others is not upper semicomputable.
* `not_isUpperSemicomputable_pricingOutput_codeChain` — at every level `k`, the pricing output
  at `R_k` is not upper semicomputable as a family over the codes.
* `isLowerSemicomputable_pricingOutput_codeChain` — at every level `k`, it is lower
  semicomputable as a family over the codes.

## Modeling decisions

* **The chart's row** at a rule is `CountableSkeleton.pricingOutput` at the least fixed point
  `CountableSkeleton.chargedLfp`, read at the one production `()` of the rule; the charge is
  `unitCharge` and the shares are `1`, the same data at every code.
* **The presentation** is `codeChainComputablePresentation`, under which the unit charge and the
  shares `1` are computable rows; the solved charges are a computable family
  (`isComputable_chargedLfp_codeChain`), so the obstruction is in the pricing output alone.
* **The reduction** is to Mathlib's `ComputablePred.halting_problem_not_re` at the threshold
  `1/2`, through `ENNReal.isUpperSemicomputable_iff_rePred`.

## Scope

This module is a witness: one hand-built family of chain grammars at one charge and one share
vector; nothing here is a result about every admissible grammar.

## Tags

witness, countable skeleton, chain grammar, computable presentation, pricing output, upper
semicomputable, halting problem, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness

/-- **The row is one at a code that halts**: on the code chain at the unit charge and share one,
when the code halts on `n` the pricing output at the solved charge gives the one production of
every rule probability `1`. -/
theorem pricingOutput_codeChain_of_dom {c : Code} {n : ℕ} (h : (c.eval n).Dom) (k : ℕ) :
    (codeChain c n).pricingOutput (codeChain c n).unitCharge (fun _ _ ↦ 1)
      ((codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1)) k () = 1 := by
  have hfin : (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k ≠ ⊤ := by
    rw [Ne, chargedLfp_codeChain_eq_top_iff, not_not]; exact h
  have hpos : 0 < (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k := by
    rw [chargedLfp_pos_iff, tsum_fintype, Fintype.sum_unique]
    refine ENNReal.div_ne_top ENNReal.one_ne_top (prodCharge_pos _ ?_).ne'
    simp [unitCharge]
  have hfix := congrFun ((codeChain c n).chargedPhiAtShares_chargedLfp
    (codeChain c n).unitCharge (fun _ _ ↦ (1 : ℝ≥0∞))) k
  have hs := tsum_pricingOutput hpos hfin hfix
  rwa [tsum_fintype, Fintype.sum_unique] at hs

/-- **The row is zero at a code that does not halt**: on the code chain at the unit charge and
share one, when the code does not halt on `n` no rule is productive and the pricing output at the
solved charge, which is `∞` at every rule, gives the one production of every rule probability
`0`. -/
theorem pricingOutput_codeChain_of_not_dom {c : Code} {n : ℕ} (h : ¬ (c.eval n).Dom) (k : ℕ) :
    (codeChain c n).pricingOutput (codeChain c n).unitCharge (fun _ _ ↦ 1)
      ((codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1)) k () = 0 :=
  pricingOutput_eq_zero_of_not_isProductive (G := codeChain c n) (R := k)
    (codeChain c n).unitCharge (fun _ _ ↦ 1)
    (fun S hS ↦ by
      rw [chargedLfp_codeChain_eq_top_iff, ← isProductive_codeChain_iff c n S]; exact hS)
    (by rw [isProductive_codeChain_iff]; exact h) ()

/-- **The indicator of halting is not upper semicomputable**: a family over the codes that is
`1` at every code that halts on `n` and `0` at every other code is not upper semicomputable. -/
theorem not_isUpperSemicomputable_of_dom_of_not_dom {n : ℕ} {f : Code → ℝ≥0∞}
    (h1 : ∀ c, (c.eval n).Dom → f c = 1) (h0 : ∀ c, ¬ (c.eval n).Dom → f c = 0) :
    ¬ ENNReal.IsUpperSemicomputable f := by
  intro hU
  have hre := ENNReal.isUpperSemicomputable_iff_rePred.1 hU
  have hg : Computable fun c : Code ↦ (c, ((1, 1) : ℕ × ℕ)) :=
    Computable.pair Computable.id (Computable.const _)
  have hc : REPred fun c : Code ↦ f c < ENNReal.ofFracCode (some (1, 1)) := by
    unfold REPred at hre ⊢
    exact Partrec.comp hre hg
  have hhalf : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    simp only [Nat.cast_one, one_add_one_eq_two, one_div]
  refine ComputablePred.halting_problem_not_re n (hc.of_eq fun c ↦ ?_)
  rw [hhalf]
  by_cases h : (c.eval n).Dom
  · rw [h1 c h]
    exact iff_of_false (not_lt.2 (ENNReal.inv_le_one.2 one_le_two)) (not_not.2 h)
  · rw [h0 c h]
    exact iff_of_true (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) h

/-- **Across all rules the chart's row is not upper semicomputable**: on the code chains
presented over the codes at the input `n`, at the unit charge and share one, the pricing output
at the solved charge at `R_k` is not upper semicomputable as a family over the codes. -/
theorem not_isUpperSemicomputable_pricingOutput_codeChain (n k : ℕ) :
    ¬ ENNReal.IsUpperSemicomputable fun c : Code ↦
      (codeChain c n).pricingOutput (codeChain c n).unitCharge (fun _ _ ↦ 1)
        ((codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1)) k () :=
  not_isUpperSemicomputable_of_dom_of_not_dom (fun _ h ↦ pricingOutput_codeChain_of_dom h k)
    fun _ h ↦ pricingOutput_codeChain_of_not_dom h k

/-- **The chart's row on the code chains is lower semicomputable**: at every level `k`, the
pricing output at `R_k` at the unit charge and share one is lower semicomputable as a family over
the codes. -/
theorem isLowerSemicomputable_pricingOutput_codeChain (n k : ℕ) :
    ENNReal.IsLowerSemicomputable fun c : Code ↦
      (codeChain c n).pricingOutput (codeChain c n).unitCharge (fun _ _ ↦ 1)
        ((codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1)) k () := by
  have h := ((codeChainComputablePresentation n).isLowerSemicomputable_pricingOutputRow
    (γ := fun c ↦ (codeChain c n).unitCharge) (m := fun _ _ _ ↦ 1)
    (codeChainComputablePresentation n).isComputableRow_unitCharge
    ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp⟩
    (fun _ _ _ ↦ ⟨one_pos, ENNReal.one_ne_top⟩) (fun _ ↦ hasChargeFloor_unitCharge)
    fun c R ↦ by simp [shareScale]).comp
      (f := fun c : Code ↦ (c, k, 0)) (Computable.id.pair (Computable.const _))
  have hpos : ∀ c : Code, (((codeChainComputablePresentation n).prodEquiv c k ()) : ℕ) = 0 :=
    fun c ↦ rfl
  convert h using 2 with c
  rw [← hpos c, ComputablePresentation.pricingOutputRow_prodEquiv]

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
