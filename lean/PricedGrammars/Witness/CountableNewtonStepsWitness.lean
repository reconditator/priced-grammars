/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LoopRules
import Mathlib.Algebra.Order.Star.Real

/-!
# A supersolution from which no number of Newton steps serves every rule

On the rules `R_n → a | ⟨R_n⟩` (`n ≥ 0`) at the unit charge there are a share profile and a finite
supersolution such that, for every `j`, the `j`-th Newton iterate exceeds any given multiple of the
solved charge at some rule: the supersolution lies below no finite multiple of the solved charge,
and a Newton step takes away at most two thirds of the value at a rule.

## Main results

* `CountableSkeleton.LoopChainWitness.two_pow_mul_level_newtonIter_not_le_mul` — the witness, at the
  shares `4^{−(2n+1)}` of the terminal of `R_n` and the supersolution `2^n` times the least fixed
  point.
* `CountableSkeleton.LoopChainWitness.exists_supersolution_forall_newtonIter_not_le_mul` — the same
  with the shares and the supersolution left unnamed.

## Modeling decisions

* The shares are chosen so that the solved charge at `R_n` is `2^{2n+1}`.

## Scope

* One share profile on infinitely many rules without references between them.

## Tags

witness, countable skeleton, Newton iteration, supersolution, step count
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopChainWitness

/-- **Infinitely many loop rules** `R_n → a | ⟨R_n⟩`, with no reference between them. -/
abbrev loops : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n b := if b then Finsupp.single n 1 else 0

/-- On the rules `R_n → a | ⟨R_n⟩` (`n ≥ 0`) every rule is a loop rule. -/
theorem isLoopRule (n : ℕ) : loops.IsLoopRule n (false : Bool) (true : Bool) where
  ne := Bool.false_ne_true
  eq_or r := (Bool.eq_false_or_eq_true r).symm
  mult_stop := rfl
  mult_loop := rfl

/-- The solved charge `2^{2n+1}` at `R_n`. -/
def level (n : ℕ) : ℝ≥0∞ := 2 ^ (2 * n + 1)

/-- The shares: the terminal of `R_n` has `(2^{2n+1})^{−2}`, the loop the rest. -/
def shares : ∀ n, loops.Production n → ℝ≥0∞ := fun n b =>
  match b with
  | true => 1 - (level n ^ 2)⁻¹
  | false => (level n ^ 2)⁻¹

/-- `level n` is finite. -/
theorem level_ne_top (n : ℕ) : level n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- `level n > 1`. -/
theorem one_lt_level (n : ℕ) : 1 < level n := one_lt_pow₀ ENNReal.one_lt_two (by omega)

/-- `level n` is not zero. -/
theorem level_ne_zero (n : ℕ) : level n ≠ 0 := (zero_lt_one.trans (one_lt_level n)).ne'

/-- The terminal's share is below one. -/
theorem inv_level_sq_lt_one (n : ℕ) : (level n ^ 2)⁻¹ < 1 :=
  ENNReal.inv_lt_one.mpr (one_lt_pow₀ (one_lt_level n) two_ne_zero)

/-- On the rules `R_n → a | ⟨R_n⟩` (`n ≥ 0`) the shares `shares`, `(2^{2n+1})^{−2}` at `a` and the
rest at the loop, are a share profile. -/
theorem isShareProfile_shares : loops.IsShareProfile shares := by
  refine ⟨fun n p => ?_, fun n =>
    (tsum_bool _).trans (add_tsub_cancel_of_le (inv_level_sq_lt_one n).le)⟩
  cases p with
  | false =>
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (level_ne_top n)),
      ((inv_level_sq_lt_one n).trans ENNReal.one_lt_top).ne⟩
  | true =>
    exact ⟨tsub_pos_of_lt (inv_level_sq_lt_one n),
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self⟩

/-- **No number of Newton steps serves, at named shares and a named supersolution**: on the rules
`R_n → a | ⟨R_n⟩` (`n ≥ 0`), productive, at the unit charge (which has a floor), the shares
`shares`, `4^{−(2n+1)}` at the terminal of `R_n` and the rest at its loop, are a share profile with
the least fixed point `level n = 2^{2n+1}`; the vector `2^n` times the least fixed point is a finite
supersolution; and for every number `j` of Newton steps and every `c < ∞` the `j`-th Newton iterate
from it lies above `c` times the least fixed point at some rule. -/
theorem two_pow_mul_level_newtonIter_not_le_mul :
    loops.Productive ∧ loops.HasChargeFloor loops.unitCharge ∧ loops.IsShareProfile shares ∧
      (∀ n, shares n (false : Bool) = (4 ^ (2 * n + 1))⁻¹) ∧
      (∀ n, loops.chargedLfp loops.unitCharge shares n = level n) ∧
      (∀ n, 2 ^ n * level n ≠ ⊤) ∧
      loops.IsSupersolution loops.unitCharge shares (fun n => 2 ^ n * level n) ∧
      ∀ (j : ℕ) (c : ℝ≥0∞), c ≠ ⊤ → ∃ n,
        c * loops.chargedLfp loops.unitCharge shares n <
          loops.newtonIter loops.unitCharge shares (fun n => 2 ^ n * level n) j n := by
  have hlfp : ∀ n, loops.chargedLfp loops.unitCharge shares n = level n := fun n =>
    chargedLfp_eq_of_loop (isLoopRule n) isShareProfile_shares.1
      (add_tsub_cancel_of_le (inv_level_sq_lt_one n).le) (level_ne_zero n) (level_ne_top n) rfl
  have hsum : ∀ n, shares n (false : Bool) + shares n (true : Bool) = 1 := fun n =>
    add_tsub_cancel_of_le (inv_level_sq_lt_one n).le
  have hzt : ∀ n, 2 ^ n * level n ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (level_ne_top n)
  have hz0 : ∀ n, 2 ^ n * level n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero n two_ne_zero) (level_ne_zero n)
  have hsuper : loops.IsSupersolution loops.unitCharge shares fun n => 2 ^ n * level n := by
    intro n
    rw [(isLoopRule n).chargedPhiAtShares_eq]
    refine loop_inv_le_of_one_le (hsum n) (hz0 n) (hzt n) ?_
    change 1 ≤ (level n ^ 2)⁻¹ * (2 ^ n * level n) ^ 2
    calc (1 : ℝ≥0∞) = (level n ^ 2)⁻¹ * level n ^ 2 :=
          (ENNReal.inv_mul_cancel (pow_ne_zero 2 (level_ne_zero n))
            (ENNReal.pow_ne_top (level_ne_top n))).symm
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  refine ⟨fun n => .step (false : Bool) fun S hS => absurd rfl hS,
    ⟨1, one_pos, fun _ _ => le_rfl⟩, isShareProfile_shares,
    fun n => by rw [shares, level, ← pow_mul, mul_comm (2 * n + 1) 2, pow_mul]; norm_num, hlfp, hzt,
    hsuper, fun j c hc => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c * 3 ^ j < 2 ^ n := by
    have hct : c * 3 ^ j ≠ ⊤ := ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    lift c to ℝ≥0 using hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c * 3 ^ j : ℝ≥0) one_lt_two
    exact ⟨n, by exact_mod_cast hn⟩
  refine ⟨n, ?_⟩
  rw [hlfp]
  by_contra hle
  rw [not_lt] at hle
  have htz : shares n (false : Bool) * (2 ^ n * level n) ≤ 1 := by
    change (level n ^ 2)⁻¹ * (2 ^ n * level n) ≤ 1
    calc (level n ^ 2)⁻¹ * (2 ^ n * level n) ≤ (level n ^ 2)⁻¹ * (level n * level n) := by
          gcongr
          exact pow_le_pow_right₀ one_le_two (by omega)
      _ = 1 := by
        rw [← sq]
        exact ENNReal.inv_mul_cancel (pow_ne_zero 2 (level_ne_zero n))
          (ENNReal.pow_ne_top (level_ne_top n))
  have h1 := le_three_pow_mul_newtonIter_of_loop (isLoopRule n) isShareProfile_shares.1 (hsum n)
    hsuper hzt htz j
  have h2 : 2 ^ n * level n ≤ c * 3 ^ j * level n :=
    calc 2 ^ n * level n ≤ 3 ^ j * (c * level n) := h1.trans (mul_le_mul' le_rfl hle)
      _ = c * 3 ^ j * level n := by ring
  exact absurd ((ENNReal.mul_le_mul_iff_left (level_ne_zero n) (level_ne_top n)).mp h2)
    (not_le.mpr hn)

/-- **No number of Newton steps serves**: on the rules `R_n → a | ⟨R_n⟩` (`n ≥ 0`), productive, at
the unit charge (which has a floor), there are a share profile and a finite supersolution `z` such
that for every number `j` of Newton steps and every `c < ∞` the `j`-th Newton iterate from `z` lies
above `c` times the least fixed point at some rule. -/
theorem exists_supersolution_forall_newtonIter_not_le_mul :
    loops.Productive ∧ loops.HasChargeFloor loops.unitCharge ∧
      ∃ (m : ∀ n, loops.Production n → ℝ≥0∞) (z : ℕ → ℝ≥0∞), loops.IsShareProfile m ∧
        (∀ n, z n ≠ ⊤) ∧ loops.IsSupersolution loops.unitCharge m z ∧
        ∀ (j : ℕ) (c : ℝ≥0∞), c ≠ ⊤ → ∃ n,
          c * loops.chargedLfp loops.unitCharge m n <
            loops.newtonIter loops.unitCharge m z j n := by
  obtain ⟨hprod, hfl, hsh, -, -, hzt, hsuper, h⟩ := two_pow_mul_level_newtonIter_not_le_mul
  exact ⟨hprod, hfl, shares, fun n => 2 ^ n * level n, hsh, hzt, hsuper, h⟩

end LoopChainWitness

end CountableSkeleton

end PricedGrammars

end

end
