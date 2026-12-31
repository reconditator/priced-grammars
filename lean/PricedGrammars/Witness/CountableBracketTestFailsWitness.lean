/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableRuleDependentMaxWitness

/-!
# Witness: the conductance series diverges and the bracket test never applies

Two tests give one solved charge on a countable skeleton: a divergent conductance series at a rule
(`PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_conductanceSeries_eq_top`) and the bracket
test, `Φ^k(∞) ≤ c·Φ^k(0)` outside a finite set of rules for some `k` and finite `c`
(`PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_eventually_iterate_top_le_mul`). This
module gives a grammar the first test settles and the second cannot.

The pass/stop chain `R_n → a ∣ ⟨R_{n+1}⟩` at the unit charge, with the stop production of `R_n`
at share `2^{-(n+1)}` and the pass production at share `1 − 2^{-(n+1)}` (share scale one at every
rule). Every term of the conductance series is at most `1`, so the series diverges at every rule;
the charge floor `1` at share scale one gives exactly one solved charge. Yet for EVERY `k` the
ratio `Φ^k(∞)(R_n)/Φ^k(0)(R_n)` is unbounded along the rules: `Φ^k(0)(R_n) ≤ k`, since one step
adds at most `1`, while `Φ^k(∞)(R_n) ≥ 2^n`, since a value at least `2^{n+1}` one level deeper
leaves the stop production alone to carry the rule. So no `k` and no finite `c` make the bracket
hold outside a finite set of rules.

## Main definitions

* `CountableSkeleton.BracketTestFailsWitness.fallingStopShares` — the shares
  `(2^{-(n+1)}, 1 − 2^{-(n+1)})` of the stop and the pass production of `R_n`.

## Main results

* `CountableSkeleton.BracketTestFailsWitness.witness_conductanceSeries_eq_top_not_bracket` — all
  at once: a positive charge with a floor, a share profile, a productive skeleton, the conductance
  series infinite at every rule, the bracket failing for every `k` and every finite `c`, and
  exactly one solved charge.
* `CountableSkeleton.BracketTestFailsWitness.conductanceSeries_eq_top` — the series diverges at
  every rule.
* `CountableSkeleton.BracketTestFailsWitness.not_eventually_iterate_top_le_mul` — the bracket
  fails for every `k` and finite `c`.
* `CountableSkeleton.BracketTestFailsWitness.iterate_zero_le`,
  `CountableSkeleton.BracketTestFailsWitness.le_iterate_top` — `Φ^k(0)(R_n) ≤ k` and
  `2^n ≤ Φ^k(∞)(R_n)`.
* `CountableSkeleton.BracketTestFailsWitness.existsUnique_isSolvedCharge` — one solved charge.

## Modeling decisions

* **The skeleton** is `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1` (production
  `false` the terminal `a`, production `true` the one reference to `R_{n+1}`), and the unit charge
  is `CountableSkeleton.SolvedChargeContinuumWitness.passCharge 1`, which is `1` on every
  production.
* **The bracket** is read in the form of the bracket test: along the cofinite filter on the rules,
  with the iterates of the charged operator `CountableSkeleton.chargedPhiAtShares` from `∞` and
  from `0`. Its failure is stated as the negation of that hypothesis, at every `k` and every finite
  `c`.
* **Uniqueness** is read through the charge floor at share scale at most one
  (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`); the divergent series gives it as well.

## Scope

* This module is a witness: one hand-built chain with infinitely many rules; nothing here is a
  result about every admissible grammar.
* The witness here is `witness_conductanceSeries_eq_top_not_bracket` (the series diverges, the
  bracket form fails). With
  `ConductanceSeriesWitness.witness_sideRuleChain_conductanceSeries_ne_top_existsUnique`
  (the series converges at `R_0`, the bracket test gives one solved charge) the two tests settle
  different grammars.
* Only the bracket test's own form is refuted (iterates from `∞` and from `0`, a constant factor
  outside a finite set); other comparisons of the iterates are not treated.

## Tags

witness, countable skeleton, chain grammar, conductance series, bracket test, uniqueness of the
solved charge, charge floor
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BracketTestFailsWitness

open SolvedChargeContinuumWitness

/-- **The shares of the witness**: at `R_n` the stop production `a` has share `2^{-(n+1)}` and
the pass production `⟨R_{n+1}⟩` has share `1 − 2^{-(n+1)}`; they sum to one at every rule. -/
def fallingStopShares : ℕ → Bool → ℝ≥0∞ := fun n b =>
  if b then 1 - 2⁻¹ ^ (n + 1) else 2⁻¹ ^ (n + 1)

/-- The shares `fallingStopShares` are a share profile on the pass/stop chain. -/
theorem isShareProfile_fallingStopShares : (passChain 1).IsShareProfile fallingStopShares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · cases b
    · exact ⟨ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _,
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)⟩
    · simp only [fallingStopShares, if_true]
      exact ⟨tsub_pos_of_lt (RuleDependentMaxWitness.half_pow_lt_one n),
        ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self⟩
  · change ∑' b : Bool, fallingStopShares n b = 1
    rw [tsum_bool]
    simp only [fallingStopShares]
    exact add_tsub_cancel_of_le (RuleDependentMaxWitness.half_pow_lt_one n).le

/-- The unit charge of the pass/stop chain has a floor. -/
theorem hasChargeFloor_passCharge_one : (passChain 1).HasChargeFloor (passCharge 1) :=
  ⟨1, one_pos, fun n b => by cases b <;> simp [passCharge]⟩

/-- The positive rule floor (RF) holds: two productions at every rule, the charge positive. Here, on
the pass/stop chain, the charge is the unit charge and the shares are `fallingStopShares`. -/
theorem hasPositiveRuleFloor :
    (passChain 1).HasPositiveRuleFloor (passCharge 1) fallingStopShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
    (fun _ => (inferInstance : Finite Bool)) (γ := passCharge 1)
    (fun n b => passCharge_pos one_ne_zero n b) (m := fallingStopShares)
    fun n b => (isShareProfile_fallingStopShares.1 n b).2

/-- **Exactly one solved charge**, by the charge floor at share scale one. Here, on the pass/stop
chain, the charge is the unit charge and the shares are `fallingStopShares`. -/
theorem existsUnique_isSolvedCharge :
    ∃! x, (passChain 1).IsSolvedCharge (passCharge 1) fallingStopShares x :=
  ⟨_, isSolvedCharge_chargedLfp productive_passChain isShareProfile_fallingStopShares.1
      hasPositiveRuleFloor,
    fun _ hy => eq_chargedLfp_of_hasChargeFloor hasChargeFloor_passCharge_one
      (fun n => (isShareProfile_fallingStopShares.2 n).le) hy⟩

/-- Every term of the conductance series is at most `1`. Here, on the pass/stop chain, the charge is
the unit charge and the shares are `fallingStopShares`. -/
theorem conductanceTerm_le_one (k n : ℕ) :
    (passChain 1).conductanceTerm (passCharge 1) fallingStopShares k n ≤ 1 := by
  induction k generalizing n with
  | zero =>
    rw [conductanceTerm_zero]
    refine le_of_eq ?_
    convert (isShareProfile_fallingStopShares.2 n) using 1
    exact tsum_congr fun b => by cases b <;> simp [passCharge]
  | succ k ih =>
    rw [conductanceTerm_succ]
    calc _ ≤ ∑' b, fallingStopShares n b * 1 := by
          refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
          refine iSup₂_le fun S hS => ?_
          refine (ENNReal.div_le_of_le_mul ?_)
          refine (ih S).trans ?_
          have h1 : (1 : ℝ≥0∞) ≤ (passChain 1).mult n b S := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
          simpa using h1
      _ = 1 := by
        simp only [mul_one]
        exact isShareProfile_fallingStopShares.2 n

/-- **The conductance series diverges at every rule.** Here, on the pass/stop chain, the charge is
the unit charge and the shares are `fallingStopShares`. -/
theorem conductanceSeries_eq_top (n : ℕ) :
    (passChain 1).conductanceSeries (passCharge 1) fallingStopShares n = ⊤ := by
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
    (ENNReal.tsum_le_tsum fun k => ?_))
  exact ENNReal.one_le_inv.mpr (conductanceTerm_le_one k n)

/-- The charged operator at `R_n` reads the value at `R_{n+1}`: the stop production at charge `1`
and the pass production at charge `1 + x(R_{n+1})`. Here, on the pass/stop chain, the charge is the
unit charge and the shares are `fallingStopShares`. -/
theorem chargedPhiAtShares_apply_eq (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares x n =
      (2⁻¹ ^ (n + 1) + (1 - 2⁻¹ ^ (n + 1)) / (1 + x (n + 1)))⁻¹ := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool]
  simp [fallingStopShares, passCharge]

/-- **One step adds at most one**: `Φ(x)(R_n) ≤ 1 + x(R_{n+1})`. Here, on the pass/stop chain, the
charge is the unit charge and the shares are `fallingStopShares`. -/
theorem chargedPhiAtShares_le_one_add (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares x n ≤ 1 + x (n + 1) := by
  rw [chargedPhiAtShares_apply_eq, ENNReal.inv_le_iff_inv_le]
  set e : ℝ≥0∞ := 2⁻¹ ^ (n + 1)
  calc (1 + x (n + 1))⁻¹ = (e + (1 - e)) / (1 + x (n + 1)) := by
        rw [add_tsub_cancel_of_le (RuleDependentMaxWitness.half_pow_lt_one n).le, one_div]
    _ = e / (1 + x (n + 1)) + (1 - e) / (1 + x (n + 1)) := ENNReal.add_div
    _ ≤ e + (1 - e) / (1 + x (n + 1)) := by
        gcongr
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_self_add)

/-- **A deep value at least `2^{n+1}` leaves the stop production to carry `R_n`**: then
`Φ(x)(R_n) ≥ 2^n`. Here, on the pass/stop chain, the charge is the unit charge and the shares are
`fallingStopShares`. -/
theorem two_pow_le_chargedPhiAtShares {x : ℕ → ℝ≥0∞} {n : ℕ} (hx : 2 ^ (n + 1) ≤ x (n + 1)) :
    2 ^ n ≤ (passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares x n := by
  rw [chargedPhiAtShares_apply_eq, ENNReal.le_inv_iff_le_inv]
  calc 2⁻¹ ^ (n + 1) + (1 - 2⁻¹ ^ (n + 1)) / (1 + x (n + 1))
      ≤ 2⁻¹ ^ (n + 1) + 2⁻¹ ^ (n + 1) := by
        gcongr
        calc (1 - 2⁻¹ ^ (n + 1)) / (1 + x (n + 1)) ≤ 1 / x (n + 1) :=
              ENNReal.div_le_div tsub_le_self le_add_self
          _ ≤ 1 / 2 ^ (n + 1) := ENNReal.div_le_div_left hx 1
          _ = 2⁻¹ ^ (n + 1) := by rw [one_div, ENNReal.inv_pow]
    _ = (2 ^ n)⁻¹ := by
        rw [← two_mul, pow_succ, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, ENNReal.inv_pow]

/-- **The iterates from zero stay bounded along the rules**: `Φ^k(0)(R_n) ≤ k`. Here, on the
pass/stop chain, the charge is the unit charge and the shares are `fallingStopShares`. -/
theorem iterate_zero_le (k n : ℕ) :
    (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] 0 n ≤ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc _ ≤ 1 + (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] 0
          (n + 1) := chargedPhiAtShares_le_one_add _ n
      _ ≤ 1 + k := by gcongr; exact ih (n + 1)
      _ = (k + 1 : ℕ) := by push_cast; ring

/-- **The iterates from `∞` grow along the rules**: `2^n ≤ Φ^k(∞)(R_n)` at every `k`. Here, on the
pass/stop chain, the charge is the unit charge and the shares are `fallingStopShares`. -/
theorem le_iterate_top (k n : ℕ) :
    2 ^ n ≤ (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] ⊤ n := by
  induction k generalizing n with
  | zero => exact le_top
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact two_pow_le_chargedPhiAtShares (ih (n + 1))

/-- **The bracket test never applies**: for every `k` and every finite `c`, the bound
`Φ^k(∞)(R_n) ≤ c·Φ^k(0)(R_n)` fails at infinitely many rules. Here, on the pass/stop chain, the
charge is the unit charge and the shares are `fallingStopShares`. -/
theorem not_eventually_iterate_top_le_mul (k : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ¬ ∀ᶠ n in cofinite,
      (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] ⊤ n ≤
        c * (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] 0 n := by
  intro h
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hc (ENNReal.natCast_ne_top k))
  set n := max N j
  have h1 := (le_iterate_top k n).trans ((hN n (le_max_left _ _)).trans
    (mul_le_mul' le_rfl (iterate_zero_le k n)))
  have h2 : (j : ℝ≥0∞) < 2 ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  exact absurd (hj.trans (h2.trans_le h1)) (lt_irrefl _)

/-- **Witness: the conductance series diverges and the bracket test never applies.** On the
pass/stop chain `R_n → a ∣ ⟨R_{n+1}⟩` at the unit charge, the stop production of `R_n` at share
`2^{-(n+1)}` and the pass production at share `1 − 2^{-(n+1)}`: the charge is positive and has a
floor, the shares are a share profile, every rule is productive, and the conductance series is
infinite at every rule; for every `k` and every finite `c` the bracket `Φ^k(∞) ≤ c·Φ^k(0)` fails
at infinitely many rules; and there is exactly one solved charge. -/
theorem witness_conductanceSeries_eq_top_not_bracket :
    (passChain 1).IsPositiveCharge (passCharge 1) ∧
      (passChain 1).HasChargeFloor (passCharge 1) ∧
      (passChain 1).IsShareProfile fallingStopShares ∧ (passChain 1).Productive ∧
      (∀ n, (passChain 1).conductanceSeries (passCharge 1) fallingStopShares n = ⊤) ∧
      (∀ (k : ℕ) (c : ℝ≥0∞), c ≠ ⊤ → ¬ ∀ᶠ n in cofinite,
        (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] ⊤ n ≤
          c * (⇑((passChain 1).chargedPhiAtShares (passCharge 1) fallingStopShares))^[k] 0 n) ∧
      ∃! x, (passChain 1).IsSolvedCharge (passCharge 1) fallingStopShares x :=
  ⟨fun n b => passCharge_pos one_ne_zero n b, hasChargeFloor_passCharge_one,
    isShareProfile_fallingStopShares, productive_passChain, conductanceSeries_eq_top,
    fun k _ hc => not_eventually_iterate_top_le_mul k hc, existsUnique_isSolvedCharge⟩

end BracketTestFailsWitness

end CountableSkeleton

end PricedGrammars
