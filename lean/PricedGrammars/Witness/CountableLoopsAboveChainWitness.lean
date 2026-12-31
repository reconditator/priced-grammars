/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalk
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.SecantWalkOnReach
import PricedGrammars.Countable.SolvedChargeComparison
import PricedGrammars.Witness.CountableLeastFixedPointNotSolvedWitness
import PricedGrammars.Witness.CountableRuleCutFloorWitness

/-!
# Witness: a walk from the least fixed point that does not see two solved charges

One rule `F` with the loops `⟨F⟩_k` (`k ≥ 0`) at the charges and the shares `2^{−k}`, and one more
production `⟨R_0⟩` at the charge and the share `1`, above the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`
with two solved charges when `c > 2`, at the shares `(1/2, 1/2)` and the charges `1` on `a` and
`c^{−n}` on the pass of `R_n`. The charge is positive and the shares are unnormalised. The loops
price `F` at `0` in the least fixed point, so the secant walk from the least fixed point to any
solved charge stops at `F` at once. Two solved charges of the chain give two solved charges that
differ at `F`. So where the least fixed point is not a solved charge, uniqueness at a rule is not
read by the secant walks from it.

## Main results

* `LoopsAboveChainWitness.walks_stop_and_two_solvedCharges` — the witness.

## Modeling decisions

* The rules are `Option ℕ`: `none` is `F`, `some n` is `R_n`. The productions of `F` are
  `Option ℕ`, `some k` the loop `⟨F⟩_k` and `none` the reference to `R_0`; those of `R_n` are
  `Bool`, as in `SolvedChargeContinuumWitness.passChain`.

## Scope

* At a positive charge and unnormalised shares, where the least fixed point is a solved charge, the
  walks do read uniqueness at each rule:
  `CountableSkeleton.forall_isSolvedCharge_apply_eq_iff_secantWalkLaw`.

## Tags

countable skeleton, solved charge, secant walk, uniqueness, witness
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopsAboveChainWitness

open SolvedChargeContinuumWitness

/-- The productions: `Option ℕ` at the rule above, `Bool` at the rules of the chain. -/
abbrev Prod (R : Option ℕ) : Type := match R with
  | none => Option ℕ
  | some _ => Bool

/-- **The loops above the chain**: `F → ⟨F⟩_k | ⟨R_0⟩` (`k ∈ ℕ`) and `R_n → a | ⟨R_{n+1}⟩`; the rule
`F` is `none` and `R_n` is `some n`. -/
abbrev skel : CountableSkeleton (Option ℕ) where
  Production := Prod
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult R := match R with
    | none => fun p : Option ℕ => p.elim (Finsupp.single (some 0) 1) fun _ => Finsupp.single none 1
    | some n => fun b : Bool => if b then Finsupp.single (some (n + 1)) 1 else 0

/-- The charge: `2^{−k}` on the loop `⟨F⟩_k`, `1` on `⟨R_0⟩`, and the chain's. -/
def charge (c : ℝ≥0) : ∀ R, skel.Production R → ℝ≥0
  | none => fun p : Option ℕ => p.elim 1 fun k => 2⁻¹ ^ k
  | some n => fun b : Bool => passCharge c n b

/-- The shares: `2^{−k}` on the loop `⟨F⟩_k`, `1` on `⟨R_0⟩`, and the chain's. -/
def share : ∀ R, skel.Production R → ℝ≥0∞
  | none => fun p : Option ℕ => p.elim 1 fun k => 2⁻¹ ^ k
  | some n => fun b : Bool => halfShares n b

variable {c : ℝ≥0}

/-- The charge `charge c` of the loops above the chain is positive at `c ≠ 0`. -/
theorem isPositiveCharge_charge (hc : c ≠ 0) : skel.IsPositiveCharge (charge c)
  | none, (none : Option ℕ) => one_pos
  | none, (some k : Option ℕ) => by simp [charge]
  | some n, (b : Bool) => passCharge_pos hc n b

/-- The shares `share` on the loops above the chain are positive and finite. -/
theorem isUnnormalizedShares_share : skel.IsUnnormalizedShares share
  | none, (none : Option ℕ) => ⟨one_pos, ENNReal.one_ne_top⟩
  | none, (some k : Option ℕ) => ⟨ENNReal.pow_pos (by simp) _, ENNReal.pow_ne_top (by simp)⟩
  | some _, (_ : Bool) => ⟨by simp [share, halfShares], by simp [share, halfShares]⟩

/-- The pricing map at `F`: `(1/(1 + x(R_0)) + Σ_{k ≥ 0} 2^{−k}/(2^{−k} + x(F)))⁻¹` at every vector
`x`. Here, on the loops above the chain, the charge is `charge c` at any `c ≥ 0`, and the shares are
`share`. -/
theorem chargedPhiAtShares_none (x : Option ℕ → ℝ≥0∞) :
    skel.chargedPhiAtShares (charge c) share x none =
      (1 / (1 + x (some 0)) + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + x none))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine (ENNReal.tsum_option (α := ℕ) _).trans ?_
  congr 1
  · simp [share, charge, prodCharge]
  · refine tsum_congr fun k => ?_
    simp [share, charge, prodCharge, ENNReal.inv_pow]

/-- The pricing map at `R_n` is that of the pass/stop chain at the charge `passCharge c` and the
shares `(1/2, 1/2)`. Here, on the loops above the chain, the charge is `charge c` at any `c ≥ 0`,
and the shares are `share`. -/
theorem chargedPhiAtShares_some (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    skel.chargedPhiAtShares (charge c) share x (some n) =
      (passChain 1).chargedPhiAtShares (passCharge c) halfShares (fun k => x (some k)) n := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  refine (tsum_bool _).trans ((tsum_bool _).trans ?_).symm
  simp [share, charge, prodCharge]

/-- **The least fixed point is `0` at `F`.** Here, on the loops above the chain, the charge is
`charge c` at any `c ≥ 0`, and the shares are `share`. -/
theorem chargedLfp_none : skel.chargedLfp (charge c) share none = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp ((chargedLfp_le_of_isSupersolution
    (y := fun R => R.elim 0 fun _ => ⊤) fun R => ?_) none)
  cases R with
  | none =>
    rw [chargedPhiAtShares_none]
    simp only [Option.elim_none, add_zero]
    have h : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / 2⁻¹ ^ k = ⊤ := by
      simp_rw [fun k : ℕ => ENNReal.div_self (ENNReal.pow_pos (by simp) k).ne'
        (ENNReal.pow_ne_top (a := (2⁻¹ : ℝ≥0∞)) (n := k) (by simp))]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [h, add_top, ENNReal.inv_top]
  | some n => exact le_top

/-- The harmonic sum of the loops at `1/8` is at most `7`. -/
theorem tsum_loops_le : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 8⁻¹) ≤ 7 := by
  have h1 : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 8⁻¹) ≤ 1 := fun k =>
    ENNReal.div_le_of_le_mul (le_of_le_of_eq le_self_add (one_mul _).symm)
  have hq : ((2⁻¹ : ℝ≥0∞) ^ 3) * 8 = 1 := by
    rw [← ENNReal.inv_pow, show ((2 : ℝ≥0∞) ^ 3) = 8 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h2 : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3) / (2⁻¹ ^ (k + 3) + 8⁻¹) ≤ 2⁻¹ ^ k := fun k =>
    calc (2⁻¹ : ℝ≥0∞) ^ (k + 3) / (2⁻¹ ^ (k + 3) + 8⁻¹) ≤ 2⁻¹ ^ (k + 3) / 8⁻¹ :=
          ENNReal.div_le_div_left le_add_self _
      _ = 2⁻¹ ^ k := by rw [div_eq_mul_inv, inv_inv, pow_add, mul_assoc, hq, mul_one]
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable,
    tsum_eq_zero_add' ENNReal.summable]
  calc _ ≤ 1 + (1 + (1 + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k)) := by
        gcongr
        · exact h1 0
        · exact h1 (0 + 1)
        · exact h1 (0 + 1 + 1)
        · exact h2 _
    _ ≤ 7 := by
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      norm_num

/-- **Every solved charge of the chain extends**: a solved charge `z` of the pass/stop chain, at the
charge `passCharge c` and the shares `(1/2, 1/2)`, is the restriction of a solved charge of the
loops above the chain. Here, on the loops above the chain, the charge is `charge c` at any `c ≥ 0`,
and the shares are `share`. -/
theorem exists_isSolvedCharge_extend {z : ℕ → ℝ≥0∞}
    (hz : (passChain 1).IsSolvedCharge (passCharge c) halfShares z) :
    ∃ x, skel.IsSolvedCharge (charge c) share x ∧ ∀ n, x (some n) = z n := by
  have hs : ∀ a : ℝ≥0∞, ∀ n, skel.chargedPhiAtShares (charge c) share
      (fun R => R.elim a z) (some n) = z n := fun a n => by
    rw [chargedPhiAtShares_some]
    exact congrFun hz.fixed n
  have hsub : skel.IsSubsolution (charge c) share fun R => R.elim 8⁻¹ z
    | none => by
      rw [chargedPhiAtShares_none]
      refine ENNReal.inv_le_inv.mpr ?_
      calc 1 / (1 + z 0) + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 8⁻¹) ≤ 1 + 7 :=
            add_le_add (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add))
              tsum_loops_le
        _ = 8 := by norm_num
    | some n => (hs _ n).ge
  have hsup : skel.IsSupersolution (charge c) share fun R => R.elim 1 z
    | none => by
      rw [chargedPhiAtShares_none]
      exact ENNReal.inv_le_one.mpr
        (LeastFixedPointNotSolvedWitness.one_le_tsum_div_add_one.trans le_add_self)
    | some n => (hs _ n).le
  obtain ⟨x, hx, h1, h2⟩ := exists_isSolvedCharge_of_isSubsolution_le hsub
    (fun R => by cases R with
      | none => simp
      | some n => exact hz.pos n) hsup
    (fun R => by cases R with
      | none => exact ENNReal.inv_le_one.mpr (by norm_num)
      | some n => exact le_rfl)
    (fun R => by cases R with
      | none => exact ENNReal.one_ne_top
      | some n => exact hz.ne_top n)
  exact ⟨x, hx, fun n => le_antisymm (h2 (some n)) (h1 (some n))⟩

/-- **The walks from the least fixed point do not read uniqueness**: at `c > 2`, a positive charge
and unnormalised shares, the least fixed point is `0` at `F`; the secant walk from it to any vector,
a solved charge or not, never stops from `F` with probability `0`; and two solved charges differ at
`F`. -/
theorem walks_stop_and_two_solvedCharges (hc : 2 < c) :
    skel.IsPositiveCharge (charge c) ∧ skel.IsUnnormalizedShares share ∧
      skel.chargedLfp (charge c) share none = 0 ∧
      (∀ x', skel.secantWalkLaw (charge c) share (skel.chargedLfp (charge c) share) x' none
        {ω | ∀ n, ω n ≠ none} = 0) ∧
      ∃ x y, skel.IsSolvedCharge (charge c) share x ∧ skel.IsSolvedCharge (charge c) share y ∧
        x none ≠ y none := by
  have hc0 : c ≠ 0 := by positivity
  have hγ := isPositiveCharge_charge hc0
  refine ⟨hγ, isUnnormalizedShares_share, chargedLfp_none, fun x' => ?_, ?_⟩
  · rw [secantWalkLaw_of_isSubstochastic (isSubstochastic_secantWalkKernel_of_fixed
      (chargedPhiAtShares_chargedLfp _ _) x'), NonnegKernel.pathLaw_dirac_some_survives]
    refine nonpos_iff_eq_zero.mp ((NonnegKernel.harmonicPart_le_pow_smul _ 1 1 none).trans ?_)
    rw [pow_one, NonnegKernel.smul_apply]
    refine (ENNReal.tsum_eq_zero.mpr fun S => ?_).le
    rw [secantWalkKernel, NonnegKernel.doobTransform_apply, secantMap, meanMatrix_apply]
    simp [secantRow, chargedLfp_none]
  · obtain ⟨hP, hprof, -, -, hpr, -, hlt, -, -⟩ := tendsto_gfp_ne_chargedLfp_frontKept hc
    have hRF := hpr.hasPositiveRuleFloor_of_isShareProfile hprof
    obtain ⟨x, hx, hxz⟩ := exists_isSolvedCharge_extend (isSolvedCharge_chargedLfp hP hprof.1 hRF)
    obtain ⟨y, hy, hyz⟩ := exists_isSolvedCharge_extend (isSolvedCharge_gfp hP hprof.1 hRF)
    refine ⟨x, y, hx, hy, fun h => ?_⟩
    have h1 := congrFun hx.fixed none
    have h2 := congrFun hy.fixed none
    rw [chargedPhiAtShares_none] at h1 h2
    rw [← h] at h2
    have h3 := inv_injective (h1.trans h2.symm)
    have hS : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + x none) ≠ ⊤ := fun htop => by
      rw [htop, add_top, ENNReal.inv_top] at h1
      exact (hx.pos none).ne h1
    rw [ENNReal.add_left_inj hS, one_div, one_div, inv_inj, hxz, hyz] at h3
    exact hlt.ne ((ENNReal.add_right_inj ENNReal.one_ne_top).mp h3)

end LoopsAboveChainWitness

end CountableSkeleton

end PricedGrammars
