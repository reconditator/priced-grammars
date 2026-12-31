/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMergeWitness

/-!
# Finishing is not closed at one rule once laws may vanish on a production

On the one-rule skeleton `S → ⟨S⟩ | a` (`MergeWitness.passRule`) the law passing with probability
`p` finishes for every `p < 1`, and the law passing with probability one does not finish. The
laws passing with probability `1 − 1/(k+2)` tend entrywise to the latter. So the finishing laws
are not closed under entrywise limits even on a skeleton with one rule and two productions; the
limit here is not strictly positive (its stop production has probability zero).

## Main definitions

* `CountableSkeleton.OneRuleFinishingWitness.passRuleLaw` — the law passing with probability
  `p ∈ [0, 1]`.

## Main results

* `isFinishing_passRuleLaw` — at `p < 1` the law finishes.
* `not_isFinishing_passRuleLaw_one` — at `p = 1` it does not finish.
* `isFinishing_not_closed_passRule` — strictly positive finishing laws tending entrywise to the
  law passing with probability one, which does not finish.
(All names are in this module's witness namespace.)

## Modeling decisions

* **Probabilities as reals.** The row is `ENNReal.ofReal` of `p` and `1 − p`.

## Scope

This module is a witness on one rule. Its limit law is not strictly positive; it says nothing
about entrywise limits that stay inside the strictly positive laws.

## Tags

witness, one rule, finishing, product topology, closed set
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OneRuleFinishingWitness

open MergeWitness (passRule)

/-- **The law passing with probability `p`** on `S → ⟨S⟩ | a`: `⟨S⟩` with probability `p`, `a`
with probability `1 − p`. -/
def passRuleLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : passRule.ProperLaw where
  productionLaw _ := ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      simp)⟩

theorem passRuleLaw_rows (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : passRule.Production ()) :
    (passRuleLaw p hp0 hp1).rows () b =
      if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- The tree system of the law passing with probability `p` on `S → ⟨S⟩ | a`: `s ↦ (1 − p) + p·s`.
-/
theorem generatingMap_passRuleLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Unit → ℝ≥0∞) :
    passRule.generatingMap (passRuleLaw p hp0 hp1).rows s () =
      ENNReal.ofReal (1 - p) + ENNReal.ofReal p * s () := by
  rw [generatingMap_apply, tsum_bool, passRuleLaw_rows, passRuleLaw_rows]
  simp

/-- **At `p < 1` the law passing with probability `p` on `S → ⟨S⟩ | a` finishes.** -/
theorem isFinishing_passRuleLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    passRule.IsFinishing (passRuleLaw p hp0 hp1.le).rows := by
  funext u
  obtain rfl : u = () := rfl
  set q := passRule.extinctionVector (passRuleLaw p hp0 hp1.le).rows ()
  have hfix : q = ENNReal.ofReal (1 - p) + ENNReal.ofReal p * q := by
    have h := congrFun (generatingMap_extinctionVector (passRuleLaw p hp0 hp1.le).rows) ()
    rw [generatingMap_passRuleLaw] at h
    exact h.symm
  have hq1 : q ≤ 1 := extinctionVector_le_one _ ()
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hreal : q.toReal = (1 - p) + p * q.toReal := by
    conv_lhs => rw [hfix]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0]
  have h1 : q.toReal = 1 := by
    have : (1 - p) * (q.toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [Pi.one_apply, ← ENNReal.ofReal_toReal hqt, h1, ENNReal.ofReal_one]

/-- **At `p = 1` the law passing with probability `p` on `S → ⟨S⟩ | a` does not finish**: `0` solves
its tree system. -/
theorem not_isFinishing_passRuleLaw_one :
    ¬ passRule.IsFinishing (passRuleLaw 1 zero_le_one le_rfl).rows := by
  intro h
  have hle : passRule.extinctionVector (passRuleLaw 1 zero_le_one le_rfl).rows ≤ 0 :=
    extinctionVector_le_of_generatingMap_le fun u => by
      obtain rfl : u = () := rfl
      rw [generatingMap_passRuleLaw]
      simp
  have h0 := hle ()
  rw [h, Pi.one_apply, Pi.zero_apply] at h0
  exact one_ne_zero (le_antisymm h0 bot_le)

theorem passRuleLaw_approx_nonneg (k : ℕ) : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

theorem passRuleLaw_approx_lt_one (k : ℕ) : 1 - 1 / ((k : ℝ) + 2) < 1 :=
  sub_lt_self _ (by positivity)

/-- **Finishing is not closed at one rule**: on `S → ⟨S⟩ | a` the strictly positive laws passing
with probability `1 − 1/(k+2)`, `k ≥ 0`, finish and tend entrywise to the law passing with
probability one, which does not finish. -/
theorem isFinishing_not_closed_passRule :
    (∀ k : ℕ, IsPositiveLaw (passRuleLaw _ (passRuleLaw_approx_nonneg k)
        (passRuleLaw_approx_lt_one k).le) ∧
      passRule.IsFinishing (passRuleLaw _ (passRuleLaw_approx_nonneg k)
        (passRuleLaw_approx_lt_one k).le).rows) ∧
    (∀ (u : Unit) (b : passRule.Production u),
      Tendsto (fun k : ℕ => (passRuleLaw _ (passRuleLaw_approx_nonneg k)
        (passRuleLaw_approx_lt_one k).le).rows u b) atTop
        (𝓝 ((passRuleLaw 1 zero_le_one le_rfl).rows u b))) ∧
    ¬ passRule.IsFinishing (passRuleLaw 1 zero_le_one le_rfl).rows := by
  refine ⟨fun k => ⟨fun u b => ?_, isFinishing_passRuleLaw _ _ (passRuleLaw_approx_lt_one k)⟩,
    fun u b => ?_, not_isFinishing_passRuleLaw_one⟩
  · obtain rfl : u = () := rfl
    change 0 < (passRuleLaw _ _ _).rows () b
    rw [passRuleLaw_rows]
    have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · simp only [if_true]
      exact ENNReal.ofReal_pos.mpr (by linarith)
  · obtain rfl : u = () := rfl
    have hlim : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h' : Tendsto (fun k : ℕ => 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h
      rw [sub_zero] at h'
      refine h'.congr fun k => ?_
      push_cast
      ring
    simp only [passRuleLaw_rows]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
    · simp only [if_true]
      exact ENNReal.tendsto_ofReal hlim

end OneRuleFinishingWitness

end CountableSkeleton

end PricedGrammars

end
