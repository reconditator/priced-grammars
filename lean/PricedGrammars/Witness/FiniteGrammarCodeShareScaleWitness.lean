/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteGrammarCodeShareScale

/-!
# Witness: above share scale one the two fixed points differ at a rule that is not productive

The code `selfLoopCode` names the one listed rule `S → ⟨S⟩` with charge one and share numerator two
(every other rule of `ℕ` has its one production with no references, charge one, share one). Read
at its share numerators, share scale two at `S`, the least fixed point of the pricing is one at `S`
while the greatest is `∞`. So the productivity hypothesis of
`CountableSkeleton.FiniteGrammarCode.gfp_eq_chargedLfp_listedShares` cannot be dropped.

## Main results

* `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.shareScale_listedShares_zero` — the
  share scale at `S` is two.
* `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.chargedLfp_zero_eq_one`,
  `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.gfp_zero_eq_top` — at `S` the least fixed
  point is one and the greatest is `∞`.
* `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.gfp_ne_chargedLfp` — so the greatest fixed
  point at the code's charge and share numerators is not the least.
* `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.not_productive` — the skeleton the code
  names is not productive (the only hypothesis of the agreement theorem that fails).

## Modeling decisions

* The grammar is a code of `PricedGrammars.Countable.FiniteGrammarCodes`, read at its share
  numerators (`CountableSkeleton.FiniteGrammarCode.listedShares`).

## Scope

* One witness grammar; it shows (`gfp_ne_chargedLfp`) that the hypothesis is needed for the
  agreement of the two fixed points, not that the least fixed point fails to be computable on such
  codes.

## Tags

witness, share scale, greatest fixed point, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteGrammarCodeShareScaleWitness

open FiniteGrammarCode

/-- The code of the one listed rule `S → ⟨S⟩` (the rule `0`), with charge one and share numerator
two. -/
def selfLoopCode : FiniteGrammarCode := [[([0], (0, 0), (1, 0))]]

/-- The vector `v` at the rule `0` and one at every other rule. -/
def atZero (v : ℝ≥0∞) : ℕ → ℝ≥0∞ := fun R ↦ if R = 0 then v else 1

/-- The pricing at the charge and share numerators of `selfLoopCode`, applied to `atZero v`: at the
rule `0` it is `(1 + v)/2`, and one at every other rule. -/
theorem chargedPhiAtShares_atZero (v : ℝ≥0∞) :
    (skeleton selfLoopCode).chargedPhiAtShares (charge selfLoopCode)
      (listedShares selfLoopCode) (atZero v) = atZero ((2 / (1 + v))⁻¹) := by
  funext R
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · change (∑' p, _ / (skeleton selfLoopCode).prodCharge _ _ p)⁻¹ = _
    simp [atZero, prodCharge, skeleton, selfLoopCode, rows, listedShares, shareNumerator, charge,
      ENNReal.ofFracCode_some]
  · have hlen : selfLoopCode.length ≤ R := hR
    have hnil : ∀ t ∈ rows selfLoopCode R, t = terminalEntry := by
      rw [rows_of_length_le hlen]
      simp
    have hrow : ∀ (i : ℕ) (h : i < (rows selfLoopCode R).length),
        (rows selfLoopCode R)[i] = terminalEntry := fun i h ↦ hnil _ (List.getElem_mem h)
    have hlen1 : (rows selfLoopCode R).length = 1 := by rw [rows_of_length_le hlen]; rfl
    change (∑' p, shareNumerator ((rows selfLoopCode R).get p) /
      (skeleton selfLoopCode).prodCharge (charge selfLoopCode) _ p)⁻¹ = _
    simp [prodCharge, skeleton, charge, hrow, terminalEntry, shareNumerator,
      ENNReal.ofFracCode_some, atZero, hR.ne', hlen1]

/-- **The least fixed point of `selfLoopCode` is at most one at the rule `0`**: the vector
`atZero 1` is fixed. -/
theorem chargedLfp_zero_le_one :
    (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) 0 ≤ 1 := by
  have hfix : (skeleton selfLoopCode).chargedPhiAtShares (charge selfLoopCode)
      (listedShares selfLoopCode) (atZero 1) = atZero 1 := by
    rw [chargedPhiAtShares_atZero, one_add_one_eq_two,
      ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, inv_one]
  have h : (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) ≤
      atZero 1 := OrderHom.lfp_le _ hfix.le
  simpa [atZero] using h 0

/-- **The least fixed point of `selfLoopCode` is one at the rule `0`**: at that rule the pricing is
`v ↦ (1 + v)/2`, whose only finite fixed point is `1`. -/
theorem chargedLfp_zero_eq_one :
    (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) 0 = 1 := by
  have hfix : (2 / (1 + (skeleton selfLoopCode).chargedLfp (charge selfLoopCode)
      (listedShares selfLoopCode) 0))⁻¹ =
      (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) 0 := by
    conv_rhs => rw [← chargedPhiAtShares_chargedLfp]
    change _ = (∑' p, _ / (skeleton selfLoopCode).prodCharge _ _ p)⁻¹
    simp [prodCharge, skeleton, selfLoopCode, rows, listedShares, shareNumerator, charge,
      ENNReal.ofFracCode_some]
  have hle := chargedLfp_zero_le_one
  lift (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) 0
    to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hle with x
  rw [ENNReal.inv_div (by simp) (by simp)] at hfix
  have h := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.coe_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.coe_toReal] at h
  have hx : (x : ℝ) = 1 := by linarith
  exact_mod_cast hx

/-- **The greatest fixed point of `selfLoopCode` is `∞` at the rule `0`**: the vector `atZero ∞` is
fixed. -/
theorem gfp_zero_eq_top :
    OrderHom.gfp ((skeleton selfLoopCode).chargedPhiAtShares (charge selfLoopCode)
      (listedShares selfLoopCode)) 0 = ⊤ := by
  have hfix : (skeleton selfLoopCode).chargedPhiAtShares (charge selfLoopCode)
      (listedShares selfLoopCode) (atZero ⊤) = atZero ⊤ := by
    rw [chargedPhiAtShares_atZero]
    simp
  have h := OrderHom.le_gfp _ hfix.ge 0
  simpa [atZero] using h

/-- **Above share scale one the two fixed points differ**: at the charge and share numerators of
`selfLoopCode`, share scale two at the rule `0`, the greatest fixed point of the pricing is not the
least. -/
theorem gfp_ne_chargedLfp :
    OrderHom.gfp ((skeleton selfLoopCode).chargedPhiAtShares (charge selfLoopCode)
      (listedShares selfLoopCode)) ≠
      (skeleton selfLoopCode).chargedLfp (charge selfLoopCode) (listedShares selfLoopCode) := by
  intro h
  have h0 := congrFun h 0
  rw [gfp_zero_eq_top] at h0
  exact absurd (h0 ▸ chargedLfp_zero_le_one) (by simp)

/-- **The skeleton of `selfLoopCode` is not productive**: otherwise the two fixed points would agree
(`CountableSkeleton.FiniteGrammarCode.gfp_eq_chargedLfp_listedShares`). -/
theorem not_productive : ¬ (skeleton selfLoopCode).Productive :=
  fun h ↦ gfp_ne_chargedLfp (gfp_eq_chargedLfp_listedShares h)

/-- The share scale of the share numerators of `selfLoopCode` at the rule `0` is two. -/
theorem shareScale_listedShares_zero :
    (skeleton selfLoopCode).shareScale (listedShares selfLoopCode) 0 = 2 := by
  rw [shareScale_listedShares]
  simp [selfLoopCode, rows, shareNumerator, ENNReal.ofFracCode_some]

end FiniteGrammarCodeShareScaleWitness

end CountableSkeleton

end PricedGrammars
