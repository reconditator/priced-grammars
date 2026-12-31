/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoChainOscillationWitness
import PricedGrammars.Countable.DiscountedChargeContinuity
import PricedGrammars.Witness.CountableTwoChainOscillationLimitSetWitness

/-!
# Two chains with a log-periodic tail: the read-off at the start moves along one path

On the witness `PricedGrammars.CountableSkeleton.TwoChainOscillationWitness` (`S → ⟨A_0⟩ | ⟨B_0⟩ |
a` at `(1/3, 1/3, 1/3)`, two chains with log-periodic tails), at the unit charge, the read-off at
`S` at a share scale `𝔰` is the row
`((1 + a)/(3 + a + b), (1 + b)/(3 + a + b), 1/(3 + a + b))` read at the discounted expected charges
`a`, `b` of the two heads, each finite and continuous in `𝔰` on `(1, ∞)`. So the read-off at `S`
is continuous in the share scale on `(1, ∞)`: as `𝔰 ↓ 1` it moves along one continuous path, whose
set of limit points is the segment of
`CountableSkeleton.TwoChainOscillationWitness.dialLimitSet_start`.

## Main results

* `CountableSkeleton.TwoChainOscillationWitness.discountedExpectedCharge_head_ne_top` — the
  discounted expected charge at a head is finite at every finite share scale above one.
* `CountableSkeleton.TwoChainOscillationWitness.continuousOn_shareScaleReadOff_start` — the
  read-off at `S` is continuous in the share scale on `(1, ∞)`.

## Modeling decisions

* The share scale ranges over the finite values above the global rate one, `𝔰 ∈ (1, ∞)` in
  `[0, ∞]`; rows at `S` are functions on its three productions, valued in `[0, ∞]`, in the product
  topology, as in the limit-set module.

## Scope

* A witness: one law on one skeleton, at the unit charge only.
* The value `𝔰 = ∞` is excluded; nothing is claimed there.

## Tags

witness, countable skeleton, chain grammar, log-periodic tail, read-off, share scale, continuity,
path
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Set

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoChainOscillationWitness

/-- A finite share scale above one is `e^ε` for `ε = ln 𝔰 > 0`. -/
theorem eq_ofReal_exp_log {s : ℝ≥0∞} (hs : s ∈ Ioo 1 ⊤) :
    s = ENNReal.ofReal (Real.exp (Real.log s.toReal)) ∧ 0 < Real.log s.toReal := by
  have h1 : 1 < s.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs.2.ne).mpr hs.1
    rwa [ENNReal.toReal_one] at this
  refine ⟨?_, Real.log_pos h1⟩
  rw [Real.exp_log (by linarith), ENNReal.ofReal_toReal hs.2.ne]

/-- **The discounted expected charge at a head is finite** at every finite share scale above one.
Here the law is the law of the two chains and the charge is the unit charge. -/
theorem discountedExpectedCharge_head_ne_top {s : ℝ≥0∞} (hs : s ∈ Ioo 1 ⊤) (b : Bool) :
    twoChains.discountedExpectedCharge twoChains.unitCharge law.rows s (some (b, 0)) ≠ ⊤ := by
  obtain ⟨hse, hε⟩ := eq_ofReal_exp_log hs
  rw [hse, discountedExpectedCharge_head hε b]
  exact ENNReal.ofReal_ne_top

/-- The discounted expected charge at a head, read as a real number, is continuous in the share
scale at every finite share scale above one. Here the law is the law of the two chains and the
charge is the unit charge. -/
theorem continuousAt_toReal_discountedExpectedCharge_head {s : ℝ≥0∞} (hs : s ∈ Ioo 1 ⊤)
    (b : Bool) : ContinuousAt (fun t => (twoChains.discountedExpectedCharge twoChains.unitCharge
      law.rows t (some (b, 0))).toReal) s := by
  obtain ⟨s₁, h1, h2⟩ := exists_between hs.1
  have hs₁ : s₁ ∈ Ioo 1 ⊤ := ⟨h1, h2.trans hs.2⟩
  have hc := continuousOn_discountedExpectedCharge twoChains.unitCharge law.rows
    (zero_lt_one.trans h1).ne' (discountedExpectedCharge_head_ne_top hs₁ b)
  exact (ENNReal.continuousAt_toReal (discountedExpectedCharge_head_ne_top hs b)).comp
    (f := fun t => twoChains.discountedExpectedCharge twoChains.unitCharge law.rows t
      (some (b, 0))) (hc.continuousAt (Ici_mem_nhds h2))

/-- **The read-off at the start is continuous in the share scale** on `(1, ∞)`: as the share scale
decreases to the global rate one it moves along one continuous path. Here the law is the law of the
two chains and the charge is the unit charge. -/
theorem continuousOn_shareScaleReadOff_start :
    ContinuousOn (fun s => twoChains.shareScaleReadOff twoChains.unitCharge s law none)
      (Ioo 1 ⊤) := by
  set A : ℝ≥0∞ → ℝ := fun t => (twoChains.discountedExpectedCharge twoChains.unitCharge
    law.rows t (some (true, 0))).toReal
  set B : ℝ≥0∞ → ℝ := fun t => (twoChains.discountedExpectedCharge twoChains.unitCharge
    law.rows t (some (false, 0))).toReal
  have heq : ∀ t ∈ Ioo (1 : ℝ≥0∞) ⊤,
      twoChains.shareScaleReadOff twoChains.unitCharge t law none = fun p => ENNReal.ofReal
        (![(1 + A t) / (3 + A t + B t), (1 + B t) / (3 + A t + B t), 1 / (3 + A t + B t)] p) := by
    intro t ht
    obtain ⟨hse, -⟩ := eq_ofReal_exp_log ht
    rw [hse]
    refine shareScaleReadOff_start ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_
    · rw [← hse, ENNReal.ofReal_toReal (discountedExpectedCharge_head_ne_top ht true)]
    · rw [← hse, ENNReal.ofReal_toReal (discountedExpectedCharge_head_ne_top ht false)]
  refine (continuousOn_congr heq).mpr fun s hs => ContinuousAt.continuousWithinAt ?_
  have hA := continuousAt_toReal_discountedExpectedCharge_head hs true
  have hB := continuousAt_toReal_discountedExpectedCharge_head hs false
  have hD : 3 + A s + B s ≠ 0 := by
    have : 0 ≤ A s + B s := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  have hDc : ContinuousAt (fun t => 3 + A t + B t) s :=
    (continuousAt_const.add hA).add hB
  refine continuousAt_pi.mpr fun p => ENNReal.continuous_ofReal.continuousAt.comp ?_
  fin_cases p
  · exact (continuousAt_const.add hA).div hDc hD
  · exact (continuousAt_const.add hB).div hDc hD
  · exact continuousAt_const.div hDc hD

end TwoChainOscillationWitness

end CountableSkeleton

end PricedGrammars
