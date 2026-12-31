/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint

/-!
# One rule with three terminal productions: rescaling the kept shares is not monotone

The one-rule skeleton `R → a | b | c`, every production terminal, at equal shares `1/3` and the
charges `γ(a) = 1`, `γ(b) = 3`, `γ(c) = 1/2`. Keeping the first `N` productions (`N = 1, 2, 3`):
at the kept shares (not rescaled) the least fixed point is `3`, `9/4`, `9/10`, decreasing to the
least fixed point `9/10` of the full row; with the kept shares rescaled to share scale one it is
`1`, `3/2`, `9/10`, which first rises and then falls. So the rescaled rule cut is not monotone in
the kept set.

## Main definitions

* `CountableSkeleton.RuleCutWitness.threeTerminal` — one rule with three terminal productions.
* `CountableSkeleton.RuleCutWitness.thirdShares` — the equal shares `1/3`.
* `CountableSkeleton.RuleCutWitness.witnessCharge` — the charges `(1, 3, 1/2)`.
* `CountableSkeleton.RuleCutWitness.firstKept` — the kept sets `{a}`, `{a, b}`, `{a, b, c}`, ….

## Main results

* `CountableSkeleton.RuleCutWitness.isShareProfile_thirdShares`,
  `CountableSkeleton.RuleCutWitness.hasChargeFloor_witnessCharge` — the data are a share profile
  and a charge with a charge floor.
* `CountableSkeleton.RuleCutWitness.chargedLfp_keptShares_one`,
  `CountableSkeleton.RuleCutWitness.chargedLfp_keptShares_two`,
  `CountableSkeleton.RuleCutWitness.chargedLfp_keptShares_three` — the fixed points at the
  kept shares are `3`, `9/4`, `9/10`.
* `CountableSkeleton.RuleCutWitness.chargedLfp_rescaled_one`,
  `CountableSkeleton.RuleCutWitness.chargedLfp_rescaled_two`,
  `CountableSkeleton.RuleCutWitness.chargedLfp_rescaled_three` — the fixed points at the
  rescaled kept shares are `1`, `3/2`, `9/10`.
* `CountableSkeleton.RuleCutWitness.chargedLfp_thirdShares` — the full rule's least fixed point is
  `9/10`, the limit of the rule cut as `N → ∞`; at the kept set `{a}` the limit of the masked
  charges going to infinity is the fixed point `3` at the kept shares, a different limit
  (`CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge`).
* `CountableSkeleton.RuleCutWitness.not_monotone_rescaled`,
  `CountableSkeleton.RuleCutWitness.not_antitone_rescaled` — the rescaled fixed points are neither
  nondecreasing nor nonincreasing in `N`.

## Modeling decisions

* **Productions indexed by `Fin 3`.** The productions `a`, `b`, `c` are `0`, `1`, `2`; the kept
  set at `N` is `{i | i < N}`, so the kept sets increase and exhaust the row from `N = 3` on.
* **Terminal productions make the charged operator constant**, so each least fixed point is the rule
  floor `Φ(0)`, computed in closed form.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every admissible
grammar. It shows that the monotonicity of the rule cut is lost when the kept shares are rescaled
to share scale one.

## Tags

witness, countable skeleton, rule cut, kept shares, rescaled shares, not monotone
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutWitness

/-- **One rule with three terminal productions** `R → a | b | c`: the rule is `()`, its
productions are `0, 1, 2 : Fin 3`, and no production references a rule. -/
abbrev threeTerminal : CountableSkeleton Unit where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- **The equal shares** `1/3`. -/
def thirdShares : ∀ R, threeTerminal.Production R → ℝ≥0∞ := fun _ _ => 3⁻¹

/-- **The charges** `γ(a) = 1`, `γ(b) = 3`, `γ(c) = 1/2`. -/
def witnessCharge : ∀ R, threeTerminal.Production R → ℝ≥0 := fun _ i => ![1, 3, 2⁻¹] i

/-- **The kept sets** `{i | i < N}`: the first `N` productions. -/
def firstKept (N : ℕ) : ∀ R, Set (threeTerminal.Production R) := fun _ => {i | (i : ℕ) < N}

/-- The production charge is its charge, at every vector. -/
theorem prodCharge_threeTerminal (γ : ∀ R, threeTerminal.Production R → ℝ≥0) (x : Unit → ℝ≥0∞)
    {R : Unit} (i : threeTerminal.Production R) : threeTerminal.prodCharge γ x i = γ R i := by
  simp [prodCharge]

/-- **The least fixed point is the rule floor**: at every charge and shares the charged operator is
constant, so its least fixed point is `Φ(0)`. -/
theorem chargedLfp_threeTerminal (γ : ∀ R, threeTerminal.Production R → ℝ≥0)
    (m : ∀ R, threeTerminal.Production R → ℝ≥0∞) :
    threeTerminal.chargedLfp γ m = threeTerminal.chargedPhiAtShares γ m 0 := by
  have hconst : ∀ x, threeTerminal.chargedPhiAtShares γ m x =
      threeTerminal.chargedPhiAtShares γ m 0 := fun x => by
    funext R
    simp only [chargedPhiAtShares_apply, prodCharge_threeTerminal]
  exact le_antisymm (chargedLfp_le_of_isSupersolution (hconst _).le)
    (chargedPhiAtShares_zero_le_chargedLfp γ m)

/-- **The shares are a share profile**. -/
theorem isShareProfile_thirdShares : threeTerminal.IsShareProfile thirdShares := by
  refine ⟨fun _ _ => ⟨by simp [thirdShares], by simp [thirdShares]⟩, fun _ => ?_⟩
  rw [shareScale_apply, tsum_fintype, Fin.sum_univ_three]
  simp only [thirdShares]
  rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- **The charge has a charge floor** `1/2`. -/
theorem hasChargeFloor_witnessCharge : threeTerminal.HasChargeFloor witnessCharge := by
  refine ⟨2⁻¹, by norm_num, fun _ i => ?_⟩
  fin_cases i
  · simp [witnessCharge]
  · simp only [witnessCharge, Fin.reduceFinMk, Matrix.cons_val]
    rw [inv_le_iff_one_le_mul₀ two_pos]
    norm_num
  · simp [witnessCharge]

/-- The rule floor at the witness charge, at any shares:
`Φ(0) = (m_a/1 + m_b/3 + m_c/(1/2))⁻¹`. -/
theorem chargedPhiAtShares_zero_witnessCharge (m : ∀ R, threeTerminal.Production R → ℝ≥0∞) :
    threeTerminal.chargedPhiAtShares witnessCharge m 0 () =
      (m () 0 + m () 1 / 3 + m () 2 * 2)⁻¹ := by
  rw [chargedPhiAtShares_zero_apply, tsum_fintype, Fin.sum_univ_three]
  simp [witnessCharge, div_eq_mul_inv]

/-- The kept shares at the first `N` productions. -/
theorem keptShares_firstKept (N : ℕ) (i : Fin 3) :
    threeTerminal.keptShares thirdShares (firstKept N) () i = if (i : ℕ) < N then 3⁻¹ else 0 := by
  simp [keptShares_apply, firstKept, Set.indicator_apply, thirdShares]

/-- **The kept shares at `N = 1`**: the least fixed point is `3`. -/
theorem chargedLfp_keptShares_one :
    threeTerminal.chargedLfp witnessCharge
      (threeTerminal.keptShares thirdShares (firstKept 1)) () = 3 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    keptShares_firstKept, keptShares_firstKept, keptShares_firstKept]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ite_true, ite_false,
    ENNReal.zero_div, zero_mul, add_zero, inv_inv]

/-- **The kept shares at `N = 2`**: the least fixed point is `9/4`. -/
theorem chargedLfp_keptShares_two :
    threeTerminal.chargedLfp witnessCharge
      (threeTerminal.keptShares thirdShares (firstKept 2)) () = 9 / 4 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    keptShares_firstKept, keptShares_firstKept, keptShares_firstKept]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.div_eq_top,
    ENNReal.add_eq_top, ENNReal.mul_eq_top]

/-- **The kept shares at `N = 3`**: the least fixed point is `9/10`. -/
theorem chargedLfp_keptShares_three :
    threeTerminal.chargedLfp witnessCharge
      (threeTerminal.keptShares thirdShares (firstKept 3)) () = 9 / 10 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    keptShares_firstKept, keptShares_firstKept, keptShares_firstKept]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.div_eq_top,
    ENNReal.add_eq_top, ENNReal.mul_eq_top]

/-- Keeping the first three productions keeps the whole row. -/
theorem keptShares_firstKept_three :
    threeTerminal.keptShares thirdShares (firstKept 3) = thirdShares := by
  funext R i
  rw [keptShares_apply]
  exact Set.indicator_of_mem (show i ∈ firstKept 3 R from i.isLt) _

/-- **The least fixed point of the full row is `9/10`**: the limit of the rule cut as `N → ∞`,
which differs from the limit `3` of the masked charges going to infinity at the kept set `{a}`
(`CountableSkeleton.RuleCutWitness.chargedLfp_keptShares_one`,
`CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge`). -/
theorem chargedLfp_thirdShares :
    threeTerminal.chargedLfp witnessCharge thirdShares () = 9 / 10 := by
  rw [← keptShares_firstKept_three]
  exact chargedLfp_keptShares_three

/-- The kept share scale at the first `N` productions. -/
theorem shareScale_keptShares_firstKept (N : ℕ) :
    threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept N)) () =
      (if 0 < N then 3⁻¹ else 0) + (if 1 < N then 3⁻¹ else 0) + (if 2 < N then 3⁻¹ else 0) := by
  rw [shareScale_apply, tsum_fintype, Fin.sum_univ_three, keptShares_firstKept,
    keptShares_firstKept, keptShares_firstKept]
  rfl

/-- **The rescaled kept shares at `N = 1`**: the least fixed point is `1`. -/
theorem chargedLfp_rescaled_one :
    threeTerminal.chargedLfp witnessCharge (fun R p =>
      threeTerminal.keptShares thirdShares (firstKept 1) R p /
        threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept 1)) R) () =
      1 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    shareScale_keptShares_firstKept, keptShares_firstKept, keptShares_firstKept,
    keptShares_firstKept]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ite_true, ite_false, add_zero,
    ENNReal.zero_div, zero_mul]
  rw [ENNReal.div_self (by simp) (by simp), inv_one]

/-- **The rescaled kept shares at `N = 2`**: the least fixed point is `3/2`. -/
theorem chargedLfp_rescaled_two :
    threeTerminal.chargedLfp witnessCharge (fun R p =>
      threeTerminal.keptShares thirdShares (firstKept 2) R p /
        threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept 2)) R) () =
      3 / 2 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    shareScale_keptShares_firstKept, keptShares_firstKept, keptShares_firstKept,
    keptShares_firstKept]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.div_eq_top,
    ENNReal.add_eq_top, ENNReal.mul_eq_top]

/-- **The rescaled kept shares at `N = 3`**: the least fixed point is `9/10`. -/
theorem chargedLfp_rescaled_three :
    threeTerminal.chargedLfp witnessCharge (fun R p =>
      threeTerminal.keptShares thirdShares (firstKept 3) R p /
        threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept 3)) R) () =
      9 / 10 := by
  rw [chargedLfp_threeTerminal, chargedPhiAtShares_zero_witnessCharge,
    shareScale_keptShares_firstKept, keptShares_firstKept, keptShares_firstKept,
    keptShares_firstKept]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.div_eq_top,
    ENNReal.add_eq_top, ENNReal.mul_eq_top]

/-- **The rescaled rule cut is not nondecreasing**: its least fixed point falls from `3/2` at
`N = 2` to `9/10` at `N = 3`. -/
theorem not_monotone_rescaled :
    ¬ Monotone fun N => threeTerminal.chargedLfp witnessCharge (fun R p =>
      threeTerminal.keptShares thirdShares (firstKept N) R p /
        threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept N)) R) () := by
  intro h
  have h23 := h (show 2 ≤ 3 by norm_num)
  simp only at h23
  rw [chargedLfp_rescaled_two, chargedLfp_rescaled_three] at h23
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (ENNReal.div_ne_top (by norm_num) (by norm_num))] at h23
  norm_num [ENNReal.toReal_div] at h23

/-- **The rescaled rule cut is not nonincreasing**: its least fixed point rises from `1` at
`N = 1` to `3/2` at `N = 2`. -/
theorem not_antitone_rescaled :
    ¬ Antitone fun N => threeTerminal.chargedLfp witnessCharge (fun R p =>
      threeTerminal.keptShares thirdShares (firstKept N) R p /
        threeTerminal.shareScale (threeTerminal.keptShares thirdShares (firstKept N)) R) () := by
  intro h
  have h12 := h (show 1 ≤ 2 by norm_num)
  simp only at h12
  rw [chargedLfp_rescaled_one, chargedLfp_rescaled_two] at h12
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
    ENNReal.one_ne_top] at h12
  norm_num [ENNReal.toReal_div] at h12

end RuleCutWitness

end CountableSkeleton

end PricedGrammars

end
