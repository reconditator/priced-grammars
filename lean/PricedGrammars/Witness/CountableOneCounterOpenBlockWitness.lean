/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableOneCounterFinishingWitness
import PricedGrammars.Countable.HubFloorFinishing
import PricedGrammars.Countable.LocalSurvival

/-!
# The one-counter walk with downward drift has no open block at `R_0`

On the patterns `OneCounterPattern.OneCounterFinishingWitness.pmPattern` (one rule per level,
boundary `1`, interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`) at the laws
`OneCounterPattern.OneCounterFinishingWitness.pmLaw` with interior rows `(u, 1 − u)` and
`0 < u < 1/2`, every derivation meets `R_0`: the avoidance vector of `{R_0}` is zero at every rule.
Hence the law has no open block at `{R_0}`, whatever the boundary rows.

## Main results

* `OneCounterPattern.OneCounterFinishingWitness.avoidanceVector_pmLaw_eq_zero` — `0 < u < 1/2`,
  any boundary lists, reference multisets and rows: the avoidance vector of `{R_0}` is zero at every
  rule.
* `OneCounterPattern.OneCounterFinishingWitness.not_hasOpenBlock_pmLaw` — under the same
  hypotheses, no open block at `{R_0}`.
* `OneCounterPattern.OneCounterFinishingWitness.positive_needed_not_hasOpenBlock` — the law of
  `OneCounterPattern.OneCounterFinishingWitness.positive_needed_witness` (boundary row `(1, 0)`,
  interior `(3/10, 7/10)`) has no open block at `{R_0}`; its finishing probabilities are zero
  (`OneCounterPattern.OneCounterFinishingWitness.positive_needed_witness`).

## Modeling decisions

* `R_0` is the rule `(0, ())`. The avoidance vector of `{R_0}` is a bounded fixed point of the tree
  system with `R_0` killed; in the interior it solves `h_{n+1} = u h_{n+2} + (1 − u) h_n`, whose
  increments grow by the factor `(1 − u)/u > 1`, so a solution in `[0, 1]` with `h_0 = 0` is zero.
* No open block follows from a zero avoidance vector
  (`CountableSkeleton.finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le`).

## Scope

* Only `0 < u < 1/2` is treated; the cases `u = 0` and `u ≥ 1/2` are not.
* The witness shows that "`q(R_0) = 1` iff no open block at `{R_0}`" fails at a law with a zero
  entry; it says nothing about strictly positive laws.

## Tags

witness, one-counter, open block, avoidance, random walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterFinishingWitness

open CountableSkeleton OneCounterWalkWitness

variable {B : ℕ → Type} [∀ n, Finite (B n)] [∀ n, Nonempty (B n)] {bb : ∀ n, B n → ℕ →₀ ℕ}
  {r : ∀ n, PMF (B n)} {u : ℝ≥0} {hu : u ≤ 1}

/-- **Every derivation meets `R_0` under downward drift**: on a pattern with interior
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at the rows `(u, 1 − u)` with `0 < u < 1/2`, the avoidance vector of
`{R_0}` is zero at every rule. -/
theorem avoidanceVector_pmLaw_eq_zero (h0 : 0 < u) (h1 : u < 1 / 2) (S : ℕ × Unit) :
    (oneCounter (pmPattern B bb)).avoidanceVector (pmLaw r u hu).rows {((0 : ℕ), ())} S = 0 := by
  have hT : ∀ S, (oneCounter (pmPattern B bb)).avoidanceVector (pmLaw r u hu).rows
      {((0 : ℕ), ())} S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (avoidanceVector_le_one _ _ S)
  set q : ℕ → ℝ := fun n => ((oneCounter (pmPattern B bb)).avoidanceVector (pmLaw r u hu).rows
    {((0 : ℕ), ())} (n, ())).toReal with hq
  have hrec : ∀ n, q (n + 1) = u * q (n + 2) + (1 - u) * q n := by
    intro n
    have hfix := congrFun (avoidanceMap_avoidanceVector (G := oneCounter (pmPattern B bb))
      (pmLaw r u hu) {((0 : ℕ), ())}) (n + 1, ())
    rw [avoidanceMap_apply, if_neg (by simp), generatingMap_pmLaw_succ] at hfix
    simp only [hq]
    rw [← hfix, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hu, NNReal.coe_one]
  have hu0 : (0 : ℝ) < u := h0
  have hu1 : (u : ℝ) < 1 / 2 := by exact_mod_cast h1
  have hb : 1 < (1 - (u : ℝ)) / u := by rw [lt_div_iff₀ hu0]; linarith
  have hbound : ∀ n, 0 ≤ q n ∧ q n ≤ 1 := fun n =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using avoidanceVector_le_one _ _ (n, ()))⟩
  have hinc : ∀ n, q (n + 2) - q (n + 1) = (1 - u) / u * (q (n + 1) - q n) := fun n => by
    have := hrec n
    field_simp
    linarith
  have hq0 : q 0 = 0 := by simp [hq, avoidanceVector_of_mem]
  obtain ⟨n, ⟨⟩⟩ := S
  have hn := eq_apply_zero_of_increment_recurrence hb hbound hinc n
  rw [hq0] at hn
  exact ((ENNReal.toReal_eq_zero_iff _).1 hn).resolve_right (hT _)

/-- **No open block at `R_0` under downward drift**: on a pattern with interior
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at the rows `(u, 1 − u)` with `0 < u < 1/2`, the law has no open block
at `{R_0}`. -/
theorem not_hasOpenBlock_pmLaw (h0 : 0 < u) (h1 : u < 1 / 2) :
    ¬ (oneCounter (pmPattern B bb)).HasOpenBlock (pmLaw r u hu).rows {((0 : ℕ), ())} :=
  fun ⟨R, _, hR⟩ => hR (finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le (pmLaw r u hu)
    _ zero_lt_one (fun S => (avoidanceVector_pmLaw_eq_zero h0 h1 S).le) R)

/-- **The witness law with a zero entry has no open block at `R_0`**: at the killed-walk pattern
with boundary row `(1, 0)` and interior `(3/10, 7/10)` there is no open block at `{R_0}`. -/
theorem positive_needed_not_hasOpenBlock :
    ¬ (oneCounter killedWalkPattern).HasOpenBlock
      (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows {((0 : ℕ), ())} :=
  not_hasOpenBlock_pmLaw (by norm_num) (by norm_num)

end OneCounterFinishingWitness

end OneCounterPattern

end PricedGrammars
