/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinKernel
public import PricedGrammars.Witness.CountablePopulationCertificateWitness
import PricedGrammars.Countable.Visitation

/-!
# A loop with zero in place of the charge: an infinite tree-law visitation, no Martin reference at
the start

On the one-rule skeleton `R → ⟨R⟩ | a` (`CountableSkeleton.MergeWitness.passRule`, productive by its
terminal production `a`) put a nonnegative function in place of the charge that vanishes on the loop
production `⟨R⟩`. Then the shares `(1, 0)` (all on the loop) are a closed share profile, every
`x ∈ (0, ∞)` is a solved charge of them, and the pricing output at `x` is the law that always takes
the loop (`CountableSkeleton.PopulationLoopWitness.loopLaw`), whose mean matrix is the identity. The
same law has finite expected charge (zero). The rule reaches every rule, but its tree-law visitation
is infinite, so the point mass at the rule is no Martin reference of the mean matrix: the frame
"reach and a finite tree-law visitation from the reference rule" of the escape measure, the escape
law and the barycentre fails there. At a charge positive on every production the loop law has
infinite expected charge; a positive charge gives the finite tree-law visitation
(`CountableSkeleton.treeLawVisitation_ne_top`,
`CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top`).

## Main results

* `CountableSkeleton.PopulationLoopWitness.hasFiniteExpectedCharge_loopLaw_iff` — the loop law has
  finite expected charge iff the nonnegative function in place of the charge is zero on the loop
  production; in particular not at a positive charge
  (`CountableSkeleton.PopulationLoopWitness.not_hasFiniteExpectedCharge_loopLaw`).
* `CountableSkeleton.PopulationLoopWitness.treeLawVisitation_loopLaw` — the tree-law visitation of
  the mean matrix at the rule is infinite.
* `CountableSkeleton.PopulationLoopWitness.not_isMartinReference_loopLaw` — at zero in place of the
  charge on the loop: the law has finite expected charge, the rule reaches every rule, and the point
  mass at the rule is no Martin reference of the mean matrix.
* `CountableSkeleton.PopulationLoopWitness.not_isMartinReference_pricingOutput` — at zero in place
  of the charge on the loop and every `x ∈ (0, ∞)`: `x` is a solved charge of the closed share
  profile `(1, 0)`, the pricing output is the loop law, the rule reaches every rule, and the point
  mass at the rule is no Martin reference of the pricing output's mean matrix.

## Modeling decisions

* The skeleton and the law are the library's (`CountableSkeleton.MergeWitness.passRule`,
  `CountableSkeleton.PopulationLoopWitness.loopLaw`): the productions are `Bool`, `true` the loop
  `⟨R⟩` and `false` the terminal production `a`. The function `γ` in place of the charge is any
  nonnegative function with `γ(⟨R⟩) = 0`; its value on `a` is free. The share vector `(1, 0)` is
  written as the literal `fun _ b => if b then 1 else 0`.
* The witness is a statement about the frame: it shows the point reference failing, which is what
  the frame's finite tree-law visitation excludes.

## Scope

* The function `γ` here is not positive on every production; at a positive charge the tree-law
  visitation of the pricing output at a solved charge of a closed share profile is finite
  (`CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top`), and the frame holds where the
  reference rule reaches every rule. This module says nothing about laws or functions `γ` other than
  these.
* Nothing is claimed about the escape law or the barycentre at this grammar beyond the failure of
  their frame.

## Tags

witness, countable skeleton, loop, zero in place of the charge, tree-law visitation, Martin
reference, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PopulationLoopWitness

open MergeWitness (passRule)

/-- **The tree-law visitation of the loop law's mean matrix is infinite.** -/
theorem treeLawVisitation_loopLaw : (passRule.meanMatrix loopLaw.rows).green () () = ⊤ := by
  rw [meanMatrix_loopLaw, NonnegKernel.green_apply]
  simp

/-- The expected charge of the loop law satisfies `y = γ(⟨R⟩) + y`. -/
theorem expectedCharge_loopLaw (γ : ∀ R, passRule.Production R → ℝ≥0) :
    passRule.expectedCharge γ loopLaw.rows () =
      γ () true + passRule.expectedCharge γ loopLaw.rows () := by
  conv_lhs => rw [expectedCharge_eq]
  rw [Pi.add_apply, meanMatrix_loopLaw, chargePerNode_apply, tsum_bool, loopLaw_rows,
    loopLaw_rows]
  simp

/-- **The loop law has finite expected charge iff the nonnegative function in place of the charge
is zero on the loop production.** -/
theorem hasFiniteExpectedCharge_loopLaw_iff (γ : ∀ R, passRule.Production R → ℝ≥0) :
    passRule.HasFiniteExpectedCharge γ loopLaw.rows ↔ γ () true = 0 := by
  constructor
  · intro h
    have e := expectedCharge_loopLaw γ
    have e' : (γ () true : ℝ≥0∞) + passRule.expectedCharge γ loopLaw.rows () =
        0 + passRule.expectedCharge γ loopLaw.rows () := by
      rw [zero_add]; exact e.symm
    exact_mod_cast (ENNReal.add_left_inj (h ())).1 e'
  · intro h0 R
    rw [expectedCharge_eq_tsum_treeLawVisitation_mul]
    have : ∀ S, passRule.chargePerNode γ loopLaw.rows S = 0 := fun S => by
      rw [chargePerNode_apply, tsum_bool, loopLaw_rows, loopLaw_rows]
      simp [h0]
    simp [this]

/-- **At a positive charge the loop law has infinite expected charge.** -/
theorem not_hasFiniteExpectedCharge_loopLaw {γ : ∀ R, passRule.Production R → ℝ≥0}
    (hγ : passRule.IsPositiveCharge γ) : ¬ passRule.HasFiniteExpectedCharge γ loopLaw.rows := by
  rw [hasFiniteExpectedCharge_loopLaw_iff]
  exact (hγ () true).ne'

/-- **No Martin reference at the start, at a law of finite expected charge**: at zero in place of
the charge on the loop production, the loop law has finite expected charge, the rule reaches every
rule under its mean matrix, and the point mass at the rule is no Martin reference of the mean
matrix. -/
theorem not_isMartinReference_loopLaw {γ : ∀ R, passRule.Production R → ℝ≥0}
    (hγ : γ () true = 0) :
    passRule.HasFiniteExpectedCharge γ loopLaw.rows ∧
      (∀ R, (passRule.meanMatrix loopLaw.rows).green () R ≠ 0) ∧
      ¬ NonnegKernel.IsMartinReference (passRule.meanMatrix loopLaw.rows) (Pi.single () 1) := by
  refine ⟨(hasFiniteExpectedCharge_loopLaw_iff γ).2 hγ, fun R => ?_, fun h => ?_⟩
  · rw [treeLawVisitation_loopLaw]
    exact ENNReal.top_ne_zero
  · exact ((NonnegKernel.isMartinReference_single_iff _ ()).1 h ()).2 treeLawVisitation_loopLaw

/-- At zero in place of the charge on the loop, the production charge of the loop at `x` is
`x`. -/
theorem prodCharge_true {γ : ∀ R, passRule.Production R → ℝ≥0} (hγ : γ () true = 0)
    (x : Unit → ℝ≥0∞) : passRule.prodCharge γ x (R := ()) true = x () := by
  simp [prodCharge, hγ]

/-- **No Martin reference at the start, at a solved charge**: at zero in place of the charge on the
loop production and every `x ∈ (0, ∞)`, `x` is a solved charge of the closed share profile `(1, 0)`,
the pricing output at `x` is the loop law, the rule reaches every rule under its mean matrix, and
the point mass at the rule is no Martin reference of the pricing output's mean matrix. -/
theorem not_isMartinReference_pricingOutput {γ : ∀ R, passRule.Production R → ℝ≥0}
    (hγ : γ () true = 0) {x : Unit → ℝ≥0∞} (hpos : 0 < x ()) (hfin : x () ≠ ⊤) :
    passRule.IsSolvedCharge γ (fun _ b => if b then 1 else 0) x ∧
      passRule.IsClosedShareProfile (fun _ b => if b then 1 else 0) ∧
      passRule.pricingOutput γ (fun _ b => if b then 1 else 0) x = loopLaw.rows ∧
      (∀ R, (passRule.meanMatrix
        (passRule.pricingOutput γ (fun _ b => if b then 1 else 0) x)).green () R ≠ 0) ∧
      ¬ NonnegKernel.IsMartinReference
        (passRule.meanMatrix (passRule.pricingOutput γ (fun _ b => if b then 1 else 0) x))
        (Pi.single () 1) := by
  have hP : passRule.pricingOutput γ (fun _ b => if b then 1 else 0) x = loopLaw.rows := by
    funext R b
    obtain rfl : R = () := rfl
    rw [pricingOutput_apply, loopLaw_rows]
    cases b
    · simp
    · simp only [if_true, one_mul]
      rw [prodCharge_true hγ, ENNReal.div_self hpos.ne' hfin]
  refine ⟨⟨fun R => hpos, fun R => hfin, ?_⟩, fun R => ?_, hP, ?_⟩
  · funext R
    obtain rfl : R = () := rfl
    rw [chargedPhiAtShares_apply, tsum_bool]
    simp only [Bool.false_eq_true, if_false, if_true, ENNReal.zero_div, zero_add]
    rw [prodCharge_true hγ, one_div, inv_inv]
  · rw [shareScale_apply, tsum_bool]
    simp
  · rw [hP]
    exact (not_isMartinReference_loopLaw hγ).2

end PopulationLoopWitness

end CountableSkeleton

end PricedGrammars
