/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# Witnesses: the conductance series converges and the solved charge is unique

At a positive charge and unnormalised shares where the least fixed point is a solved charge, a
conductance series that diverges at a rule gives one value of the solved charges there
(`PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_conductanceSeries_eq_top`). Two grammars
show that divergence is not necessary: on each the series converges at the first rule, and the
solved charge is unique all the same.

* **The chain with a side rule.** Rules `R_n` (`n ∈ ℕ`) and one side rule `F`:
  `R_n → a ∣ ⟨R_{n+1}⟩⟨F⟩` and `F → a`, at shares `1/2, 1/2` and `1`; the terminal productions are
  charged `1`, the pass production of `R_n` is charged `4^{-n}`. The terms of the series obey
  `c_k(R_0) ≥ 2^{k-1}`, so the series at `R_0` is finite. Every solved charge is `1` at `F`, and a
  pass production pays at least that much: the iterates from above and from zero stay within a
  factor two after two steps, so the solved charge is unique by the bracket test. The side rule's
  solved charge acts as a floor on the pass production's charge that the charges alone do not show.
  There is no charge floor, and the pass charges are summable along the one infinite path.
* **The pass/stop chain with falling stop charges.** `R_n → a ∣ ⟨R_{n+1}⟩` at equal shares, the stop
  production charged `4^{-n}`, the pass production `1`. It is path divergent at share scale one, so
  the greatest fixed point is the least and the solved charge is unique; the series converges at
  `R_0` by the same bound. So path divergence is not a case of the divergent series.

## Main results

* `ConductanceSeriesWitness.witness_sideRuleChain_conductanceSeries_ne_top_existsUnique` — the chain
  with a side rule: positive charge, a share profile, productive, the positive rule floor (RF), the
  least fixed point a solved charge, no charge floor, not path divergent; the series converges at
  `R_0`; exactly one solved charge.
* `ConductanceSeriesWitness.witness_stopDecayChain_conductanceSeries_ne_top_existsUnique`
  — the pass/stop chain with falling stop charges: positive charge, a share profile, productive,
  path divergent; the series converges at `R_0`; exactly one solved charge.
* `PricedGrammars.CountableSkeleton.ConductanceSeriesWitness.tsum_inv_ne_top_of_le` — the
  arithmetic shared by both: terms at least `4^n/2` at depth zero and halving along the chain give
  a convergent series of inverses.

## Modeling decisions

* The chain with a side rule lives on `Option ℕ`: `some n` is `R_n`, `none` is `F`. Its productions
  are `Bool` at `R_n` (`false` the terminal, `true` the pass production) and `Unit` at `F`.
* The pass/stop chain is the library's skeleton `CountableSkeleton.passStop`, at
  the equal shares `CountableSkeleton.SolvedChargeContinuumWitness.halfShares`.
* Charges are in `ℝ≥0`, the falling charge written `(4^n)⁻¹`.

## Scope

* These are witnesses only: they show the divergence of the conductance series is not necessary for
  uniqueness (`witness_sideRuleChain_conductanceSeries_ne_top_existsUnique`,
  `witness_stopDecayChain_conductanceSeries_ne_top_existsUnique`). No criterion in both directions
  is claimed.
* The series is shown to converge at `R_0`, not at every rule.
* The witness that the series must follow the most conductive reference of a production (a series
  read through another reference fails) is not treated here.

## Tags

conductance series, witness, bracket test, path divergence, uniqueness of the solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConductanceSeriesWitness

/-! ### The arithmetic of the two witnesses -/

/-- **Terms at least `4^n/2` and halving along a chain give a convergent series of inverses.** If
`a 0 n ≥ 4^n/2` and `a (k+1) n ≥ a k (n+1)/2` for all `k, n`, then `Σ_k 1/a k 0 < ∞`. -/
theorem tsum_inv_ne_top_of_le {a : ℕ → ℕ → ℝ≥0∞} (h0 : ∀ n, 2⁻¹ * 4 ^ n ≤ a 0 n)
    (hs : ∀ k n, 2⁻¹ * a k (n + 1) ≤ a (k + 1) n) : ∑' k, (a k 0)⁻¹ ≠ ⊤ := by
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hb : ∀ k n, 2 ^ (2 * n + k) * 2⁻¹ ≤ a k n := by
    intro k
    induction k with
    | zero =>
      intro n
      calc 2 ^ (2 * n + 0) * 2⁻¹ = 2⁻¹ * 4 ^ n := by
            rw [add_zero, pow_mul, mul_comm]; norm_num
        _ ≤ a 0 n := h0 n
    | succ k ih =>
      intro n
      calc 2 ^ (2 * n + (k + 1)) * 2⁻¹
          = 2⁻¹ * (2 ^ (2 * (n + 1) + k) * 2⁻¹) := by
            rw [show 2 * (n + 1) + k = 2 * n + (k + 1) + 1 by ring, pow_succ]
            calc 2 ^ (2 * n + (k + 1)) * (2 : ℝ≥0∞)⁻¹
                = 2 ^ (2 * n + (k + 1)) * 2⁻¹ * (2 * 2⁻¹) := by rw [h2, mul_one]
              _ = _ := by ring
        _ ≤ 2⁻¹ * a k (n + 1) := by gcongr; exact ih (n + 1)
        _ ≤ a (k + 1) n := hs k n
  have hinv : ∀ k, (a k 0)⁻¹ ≤ 2⁻¹ ^ k * 2 := fun k => by
    have h := hb k 0
    rw [mul_zero, zero_add] at h
    calc (a k 0)⁻¹ ≤ (2 ^ k * 2⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr h
      _ = 2⁻¹ ^ k * 2 := by
        rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
          (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), inv_inv, ENNReal.inv_pow]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hinv)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top

/-! ### The chain with a side rule -/

/-- The productions of the chain with a side rule: two at a chain rule `R_n` (`false` the terminal
`a`, `true` the pass production `⟨R_{n+1}⟩⟨F⟩`), one at the side rule `F`. -/
abbrev sideProduction : Option ℕ → Type
  | none => Unit
  | some _ => Bool

/-- **The chain with a side rule**: `R_n → a ∣ ⟨R_{n+1}⟩⟨F⟩` and `F → a`, with `R_n` the rule
`some n` and `F` the rule `none`. -/
abbrev sideRuleChain : CountableSkeleton (Option ℕ) where
  Production := sideProduction
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult
    | none, _ => 0
    | some n, b => if b then Finsupp.single (some (n + 1)) 1 + Finsupp.single none 1 else 0

/-- **The charge**: `1` on the terminal productions, `4^{-n}` on the pass production of `R_n`. -/
def sideCharge : ∀ R, sideRuleChain.Production R → ℝ≥0
  | none, _ => 1
  | some n, b => bif (show Bool from b) then (4 ^ n)⁻¹ else 1

/-- **The shares**: `1/2` at each production of `R_n`, `1` at the production of `F`. -/
def sideShares : ∀ R, sideRuleChain.Production R → ℝ≥0∞
  | none, _ => 1
  | some _, _ => 2⁻¹

/-- The charge of the chain with a side rule is positive on every production. -/
theorem isPositiveCharge_sideCharge : sideRuleChain.IsPositiveCharge sideCharge := by
  rintro (_ | n) p
  · simp [sideCharge]
  · cases p <;> simp [sideCharge]

/-- The shares of the chain with a side rule are a share profile. -/
theorem isShareProfile_sideShares : sideRuleChain.IsShareProfile sideShares := by
  refine ⟨?_, ?_⟩
  · rintro (_ | n) p <;> simp [sideShares]
  · rintro (_ | n)
    · change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
      simp
    · change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
      rw [tsum_bool]
      exact ENNReal.inv_two_add_inv_two

/-- Every rule of the chain with a side rule is productive: `a` is terminal. -/
theorem productive_sideRuleChain : sideRuleChain.Productive := by
  rintro (_ | n)
  · exact IsProductive.step (G := sideRuleChain) (R := none) () fun S h => by
      simp at h
  · exact IsProductive.step (G := sideRuleChain) (R := some n) (show Bool from false)
      fun S h => by simp at h

/-- The positive rule floor (RF) holds on the chain with a side rule: finitely many productions at
every rule. Here the charge is `sideCharge` and the shares are `sideShares`. -/
theorem hasPositiveRuleFloor_sideCharge :
    sideRuleChain.HasPositiveRuleFloor sideCharge sideShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions
    (fun R => by cases R <;> infer_instance)
    isPositiveCharge_sideCharge fun R p => (isShareProfile_sideShares.1 R p).2

/-- The least fixed point is a solved charge on the chain with a side rule. Here the charge is
`sideCharge` and the shares are `sideShares`. -/
theorem isSolvedCharge_chargedLfp_sideCharge :
    sideRuleChain.IsSolvedCharge sideCharge sideShares
      (sideRuleChain.chargedLfp sideCharge sideShares) :=
  isSolvedCharge_chargedLfp productive_sideRuleChain isShareProfile_sideShares.1
    hasPositiveRuleFloor_sideCharge

/-- At the charge `sideCharge` and the shares `sideShares` the charged operator is `1` at the side
rule, at every vector. -/
theorem chargedPhiAtShares_sideCharge_none (x : Option ℕ → ℝ≥0∞) :
    sideRuleChain.chargedPhiAtShares sideCharge sideShares x none = 1 := by
  rw [chargedPhiAtShares_apply]
  change (∑' p : Unit, sideShares none p / sideRuleChain.prodCharge sideCharge x (R := none) p)⁻¹
    = 1
  simp [sideShares, prodCharge, sideCharge]

/-- At a chain rule the charged operator is at most `2` at every vector: the terminal production
alone gives it. Here, on the chain with a side rule, the charge is `sideCharge` and the shares are
`sideShares`. -/
theorem chargedPhiAtShares_sideCharge_some_le (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    sideRuleChain.chargedPhiAtShares sideCharge sideShares x (some n) ≤ 2 := by
  rw [chargedPhiAtShares_apply]
  have h : (2⁻¹ : ℝ≥0∞) ≤ ∑' p : sideRuleChain.Production (some n),
      sideShares (some n) p / sideRuleChain.prodCharge sideCharge x p := by
    refine le_trans ?_ (ENNReal.le_tsum (show Bool from false))
    simp [sideShares, prodCharge, sideCharge]
  calc _ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr h
    _ = 2 := inv_inv _

/-- At a chain rule the charged operator is at least `1` at every vector at least `1` at the side
rule: the pass production pays at least the side rule's value. Here the charge is `sideCharge` and
the shares are `sideShares`. -/
theorem one_le_chargedPhiAtShares_sideCharge_some {x : Option ℕ → ℝ≥0∞} (hx : 1 ≤ x none)
    (n : ℕ) : 1 ≤ sideRuleChain.chargedPhiAtShares sideCharge sideShares x (some n) := by
  rw [chargedPhiAtShares_apply, ENNReal.one_le_inv]
  change ∑' p : Bool, sideShares (some n) p / sideRuleChain.prodCharge sideCharge x
    (R := some n) p ≤ 1
  rw [tsum_bool]
  have hF : 1 ≤ sideRuleChain.prodCharge sideCharge x (R := some n) true := by
    rw [prodCharge_eq_tsum]
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum none)
    simpa [sideRuleChain] using hx
  have h1 : sideShares (some n) true /
      sideRuleChain.prodCharge sideCharge x (R := some n) true ≤ 2⁻¹ := by
    refine ENNReal.div_le_of_le_mul ?_
    calc sideShares (some n) true = 2⁻¹ * 1 := by simp [sideShares]
      _ ≤ _ := by gcongr
  have h0 : sideShares (some n) false /
      sideRuleChain.prodCharge sideCharge x (R := some n) false = 2⁻¹ := by
    simp [sideShares, prodCharge, sideCharge]
  calc _ ≤ (2⁻¹ : ℝ≥0∞) + 2⁻¹ := by rw [h0]; gcongr
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- After two steps of the charged operator, the iterate from above is at most twice the iterate
from zero at every rule of the chain with a side rule. Here the charge is `sideCharge` and the
shares are `sideShares`. -/
theorem iterate_two_top_le_two_mul_sideCharge (R : Option ℕ) :
    (⇑(sideRuleChain.chargedPhiAtShares sideCharge sideShares))^[2] ⊤ R ≤
      2 * (⇑(sideRuleChain.chargedPhiAtShares sideCharge sideShares))^[2] 0 R := by
  change sideRuleChain.chargedPhiAtShares sideCharge sideShares
      (sideRuleChain.chargedPhiAtShares sideCharge sideShares ⊤) R ≤
    2 * sideRuleChain.chargedPhiAtShares sideCharge sideShares
      (sideRuleChain.chargedPhiAtShares sideCharge sideShares 0) R
  cases R with
  | none =>
    rw [chargedPhiAtShares_sideCharge_none, chargedPhiAtShares_sideCharge_none, mul_one]
    exact one_le_two
  | some n =>
    calc _ ≤ 2 := chargedPhiAtShares_sideCharge_some_le _ n
      _ = 2 * 1 := (mul_one _).symm
      _ ≤ _ := by
        gcongr
        exact one_le_chargedPhiAtShares_sideCharge_some
          (chargedPhiAtShares_sideCharge_none 0).ge n

/-- **One solved charge on the chain with a side rule**, by the bracket test. Here the charge is
`sideCharge` and the shares are `sideShares`. -/
theorem existsUnique_isSolvedCharge_sideCharge :
    ∃! x, sideRuleChain.IsSolvedCharge sideCharge sideShares x :=
  ⟨_, isSolvedCharge_chargedLfp_sideCharge, fun y hy =>
    (isSolvedCharge_iff_eq_chargedLfp_of_iterate_top_le isPositiveCharge_sideCharge
      isShareProfile_sideShares.1 isSolvedCharge_chargedLfp_sideCharge (k := 2)
      ENNReal.ofNat_ne_top (Filter.Eventually.of_forall iterate_two_top_le_two_mul_sideCharge)
      y).mp hy⟩

/-- The first term of the conductance series at `R_n` is at least `4^n/2`: the pass production alone
gives it. Here, on the chain with a side rule, the charge is `sideCharge` and the shares are
`sideShares`. -/
theorem le_conductanceTerm_zero_sideCharge (n : ℕ) :
    2⁻¹ * 4 ^ n ≤ sideRuleChain.conductanceTerm sideCharge sideShares 0 (some n) := by
  rw [conductanceTerm_zero]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (true : sideRuleChain.Production (some n)))
  simp [sideShares, sideCharge, div_eq_mul_inv, ENNReal.coe_inv (pow_ne_zero n four_ne_zero)]

/-- The terms of the conductance series at `R_n` are at least half those at `R_{n+1}` one step
shallower: the pass production refers to `R_{n+1}` once. Here, on the chain with a side rule, the
charge is `sideCharge` and the shares are `sideShares`. -/
theorem le_conductanceTerm_succ_sideCharge (k n : ℕ) :
    2⁻¹ * sideRuleChain.conductanceTerm sideCharge sideShares k (some (n + 1)) ≤
      sideRuleChain.conductanceTerm sideCharge sideShares (k + 1) (some n) := by
  rw [conductanceTerm_succ]
  refine le_trans ?_ (ENNReal.le_tsum (true : sideRuleChain.Production (some n)))
  have hm : sideRuleChain.mult (some n) (true : sideRuleChain.Production (some n))
      (some (n + 1)) = 1 := by simp
  refine mul_le_mul' (by simp [sideShares]) ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun S (_ : sideRuleChain.mult (some n)
    (true : sideRuleChain.Production (some n)) S ≠ 0) =>
      sideRuleChain.conductanceTerm sideCharge sideShares k S /
        (sideRuleChain.mult (some n) (true : sideRuleChain.Production (some n)) S : ℝ≥0∞))
    (some (n + 1)) (by rw [hm]; exact one_ne_zero))
  rw [hm, Nat.cast_one, div_one]

/-- **The conductance series converges at `R_0`** on the chain with a side rule. Here the charge is
`sideCharge` and the shares are `sideShares`. -/
theorem conductanceSeries_sideCharge_ne_top :
    sideRuleChain.conductanceSeries sideCharge sideShares (some 0) ≠ ⊤ :=
  tsum_inv_ne_top_of_le (a := fun k n => sideRuleChain.conductanceTerm sideCharge sideShares k
    (some n)) le_conductanceTerm_zero_sideCharge le_conductanceTerm_succ_sideCharge

/-- The charge of the chain with a side rule has no floor: the pass charges `4^{-n}` tend to `0`. -/
theorem not_hasChargeFloor_sideCharge : ¬ sideRuleChain.HasChargeFloor sideCharge := by
  rintro ⟨c, hc0, hc⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc0 (by norm_num : (4 : ℝ≥0)⁻¹ < 1)
  have h := hc (some n) (true : sideRuleChain.Production (some n))
  simp only [sideCharge, cond_true, ← inv_pow] at h
  exact absurd hn (not_lt.mpr h)

/-- The chain with a side rule is not path divergent: along `R_0, R_1, …` the pass charges `4^{-n}`
have a finite sum. Here the charge is `sideCharge` and the shares are `sideShares`. -/
theorem not_isPathDivergent_sideCharge :
    ¬ sideRuleChain.IsPathDivergent sideCharge sideShares := by
  rintro ⟨-, hpath⟩
  have h := hpath (fun n => some n) (fun n => (true : sideRuleChain.Production (some n)))
    (fun n => by simp)
  have hsum : ∑' n : ℕ, ((sideCharge (some n) (true : sideRuleChain.Production (some n)) : ℝ≥0)
      : ℝ≥0∞) = (1 - 4⁻¹)⁻¹ := by
    rw [← ENNReal.tsum_geometric]
    refine tsum_congr fun n => ?_
    simp [sideCharge, ENNReal.coe_inv (pow_ne_zero n four_ne_zero), ENNReal.inv_pow]
  rw [hsum] at h
  refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne' h
  exact ENNReal.inv_lt_one.mpr (by norm_num)

/-- **Witness: the conductance series is not necessary for one solved charge.** On the chain with a
side rule `R_n → a ∣ ⟨R_{n+1}⟩⟨F⟩`, `F → a` (terminal charges `1`, pass charges `4^{-n}`, shares
`1/2, 1/2` and `1`): the charge is positive, the shares are a share profile, every rule is
productive, the positive rule floor (RF) holds, and the least fixed point is a solved charge; the
charge has no floor and the skeleton is not path divergent. The conductance series CONVERGES at
`R_0`, and yet there is exactly one solved charge. -/
theorem witness_sideRuleChain_conductanceSeries_ne_top_existsUnique :
    sideRuleChain.IsPositiveCharge sideCharge ∧ sideRuleChain.IsShareProfile sideShares ∧
      sideRuleChain.Productive ∧ sideRuleChain.HasPositiveRuleFloor sideCharge sideShares ∧
      sideRuleChain.IsSolvedCharge sideCharge sideShares
        (sideRuleChain.chargedLfp sideCharge sideShares) ∧
      ¬ sideRuleChain.HasChargeFloor sideCharge ∧
      ¬ sideRuleChain.IsPathDivergent sideCharge sideShares ∧
      sideRuleChain.conductanceSeries sideCharge sideShares (some 0) ≠ ⊤ ∧
      ∃! x, sideRuleChain.IsSolvedCharge sideCharge sideShares x :=
  ⟨isPositiveCharge_sideCharge, isShareProfile_sideShares, productive_sideRuleChain,
    hasPositiveRuleFloor_sideCharge, isSolvedCharge_chargedLfp_sideCharge,
    not_hasChargeFloor_sideCharge, not_isPathDivergent_sideCharge,
    conductanceSeries_sideCharge_ne_top, existsUnique_isSolvedCharge_sideCharge⟩

/-! ### The pass/stop chain with falling stop charges -/

open SolvedChargeContinuumWitness

/-- **The falling stop charges** on the pass/stop chain `R_n → a ∣ ⟨R_{n+1}⟩`: the stop production
of `R_n` charged `4^{-n}`, the pass production `1`. -/
def stopDecayCharge : ∀ n, passStop.Production n → ℝ≥0 := fun n b => bif b then 1 else (4 ^ n)⁻¹

/-- The falling stop charges are positive on every production. -/
theorem isPositiveCharge_stopDecayCharge : passStop.IsPositiveCharge stopDecayCharge := by
  intro n b
  cases b <;> simp [stopDecayCharge]

/-- The equal shares `halfShares` are a share profile on the pass/stop chain. -/
theorem isShareProfile_halfShares_passStop : passStop.IsShareProfile halfShares :=
  ⟨fun n b => halfShares_pos_ne_top n b, fun n => by
    change ∑' b : Bool, halfShares n b = 1
    rw [tsum_bool]
    exact ENNReal.inv_two_add_inv_two⟩

/-- **The pass/stop chain with falling stop charges is path divergent**: every path of productions
runs through pass productions only, each charged `1`. Here the charge is `stopDecayCharge` and the
shares are `halfShares`. -/
theorem isPathDivergent_stopDecayCharge : passStop.IsPathDivergent stopDecayCharge halfShares := by
  refine ⟨hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => (inferInstance : Finite Bool))
    isPositiveCharge_stopDecayCharge fun n b => (halfShares_pos_ne_top n b).2, ?_⟩
  intro R p hp
  have h1 : ∀ n, (stopDecayCharge (R n) (p n) : ℝ≥0∞) = 1 := fun n => by
    have h := hp n
    revert h
    generalize p n = b
    cases b <;> simp [stopDecayCharge]
  rw [tsum_congr h1]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **One solved charge on the pass/stop chain with falling stop charges**, by path divergence. Here
the charge is `stopDecayCharge` and the shares are `halfShares`. -/
theorem existsUnique_isSolvedCharge_stopDecayCharge :
    ∃! x, passStop.IsSolvedCharge stopDecayCharge halfShares x :=
  (existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp passStop_productive
    isShareProfile_halfShares_passStop.1 isPathDivergent_stopDecayCharge.1).mpr
    (gfp_eq_chargedLfp_of_isPathDivergent passStop_productive
      isShareProfile_halfShares_passStop.1
      isPathDivergent_stopDecayCharge fun n => (isShareProfile_halfShares_passStop.2 n).le)

/-- The first term of the conductance series at `R_n` is at least `4^n/2`: the stop production alone
gives it. Here the charge is `stopDecayCharge` and the shares are `halfShares`. -/
theorem le_conductanceTerm_zero_stopDecayCharge (n : ℕ) :
    2⁻¹ * 4 ^ n ≤ passStop.conductanceTerm stopDecayCharge halfShares 0 n := by
  rw [conductanceTerm_zero]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (false : passStop.Production n))
  simp [halfShares, stopDecayCharge, div_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero n four_ne_zero)]

/-- The terms of the conductance series at `R_n` are at least half those at `R_{n+1}` one step
shallower: the pass production refers to `R_{n+1}` once. Here the charge is `stopDecayCharge` and
the shares are `halfShares`. -/
theorem le_conductanceTerm_succ_stopDecayCharge (k n : ℕ) :
    2⁻¹ * passStop.conductanceTerm stopDecayCharge halfShares k (n + 1) ≤
      passStop.conductanceTerm stopDecayCharge halfShares (k + 1) n := by
  rw [conductanceTerm_succ]
  refine le_trans ?_ (ENNReal.le_tsum (true : passStop.Production n))
  have hm : passStop.mult n (true : passStop.Production n) (n + 1) = 1 := by simp
  refine mul_le_mul' (by simp [halfShares]) ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun S (_ : passStop.mult n
    (true : passStop.Production n) S ≠ 0) =>
      passStop.conductanceTerm stopDecayCharge halfShares k S /
        (passStop.mult n (true : passStop.Production n) S : ℝ≥0∞))
    (n + 1) (by rw [hm]; exact one_ne_zero))
  rw [hm, Nat.cast_one, div_one]

/-- **The conductance series converges at `R_0`** on the pass/stop chain with falling stop charges.
Here the charge is `stopDecayCharge` and the shares are `halfShares`. -/
theorem conductanceSeries_stopDecayCharge_ne_top :
    passStop.conductanceSeries stopDecayCharge halfShares 0 ≠ ⊤ :=
  tsum_inv_ne_top_of_le (a := fun k n => passStop.conductanceTerm stopDecayCharge halfShares k n)
    le_conductanceTerm_zero_stopDecayCharge le_conductanceTerm_succ_stopDecayCharge

/-- **Witness: path divergence is not a case of the divergent conductance series.** On the pass/stop
chain `R_n → a ∣ ⟨R_{n+1}⟩` at equal shares, the stop production charged `4^{-n}` and the pass
production `1`: the charge is positive, the shares are a share profile, every rule is productive,
and the skeleton is path divergent. The conductance series CONVERGES at `R_0`, and there is exactly
one solved charge. -/
theorem witness_stopDecayChain_conductanceSeries_ne_top_existsUnique :
    passStop.IsPositiveCharge stopDecayCharge ∧ passStop.IsShareProfile halfShares ∧
      passStop.Productive ∧ passStop.IsPathDivergent stopDecayCharge halfShares ∧
      passStop.conductanceSeries stopDecayCharge halfShares 0 ≠ ⊤ ∧
      ∃! x, passStop.IsSolvedCharge stopDecayCharge halfShares x :=
  ⟨isPositiveCharge_stopDecayCharge, isShareProfile_halfShares_passStop,
    passStop_productive,
    isPathDivergent_stopDecayCharge, conductanceSeries_stopDecayCharge_ne_top,
    existsUnique_isSolvedCharge_stopDecayCharge⟩

end ConductanceSeriesWitness

end CountableSkeleton

end PricedGrammars
