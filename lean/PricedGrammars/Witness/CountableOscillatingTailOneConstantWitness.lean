/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableOscillatingTailWitness
import PricedGrammars.Witness.CountableOscillatingTailDepthWitness

/-!
# The oscillating tail: one constant for the depth law and its two subsequences

On the oscillating-tail witness (`CountableSkeleton.OscillatingTailWitness.oscillating` with the
law `CountableSkeleton.OscillatingTailWitness.oscLaw`), read under the tree law from `R_0`: there
is ONE constant `c > 0` such that the probability of a node at depth `k` and the expected number
of nodes at depth `k` are both `~ c·Tl_k`, and `k·Q(a node at depth k)` tends to `c` along
`k = 4^m − 1` and to `c(1 + sin(2π ln 3/ln 4)/5)` along `k = 3·4^m − 1`. The probability is the
tree-law probability of the event that generation `k` is nonempty
(`CountableSkeleton.OscillatingTailWitness.toReal_productionArrayLaw_generation_ne_empty`
identifies it with the depth tail).

## Main results

* `CountableSkeleton.OscillatingTailWitness.exists_tendsto_generation_ne_empty_div_tail_and_subseq`
  — the constant `c > 0` with the four limits above, on the tree law.

## Modeling decisions

* Probabilities and expectations are the real parts (`toReal`) of the tree-law values, which are
  finite.

## Scope

* A witness: one law on one skeleton. The constant `c` is not computed.

## Tags

witness, countable skeleton, oscillating tail, depth law, Kolmogorov constant
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

/-- **One constant for the depth law.** There is `c > 0` such that, from `R_0` under the tree law,
`Q(a node at depth k) ~ c·Tl_k`, `𝔼[|Z_k|] ~ c·Tl_k`, and `k·Q(a node at depth k)` tends to `c`
along `k = 4^m − 1` and to `c(1 + sin(2π ln 3/ln 4)/5)` along `k = 3·4^m − 1`. -/
theorem exists_tendsto_generation_ne_empty_div_tail_and_subseq : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun k => (oscLaw.productionArrayLaw
      {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal / tail k) atTop (𝓝 c) ∧
    Tendsto (fun k => (∫⁻ ω, ((generation oscillating.mult k 0 ω).card : ℝ≥0∞)
      ∂oscLaw.productionArrayLaw).toReal / tail k) atTop (𝓝 c) ∧
    Tendsto (fun m : ℕ => ((4 ^ m - 1 : ℕ) : ℝ) * (oscLaw.productionArrayLaw
      {ω | generation oscillating.mult (4 ^ m - 1) 0 ω ≠ ∅}).toReal) atTop (𝓝 c) ∧
    Tendsto (fun m : ℕ => ((3 * 4 ^ m - 1 : ℕ) : ℝ) * (oscLaw.productionArrayLaw
      {ω | generation oscillating.mult (3 * 4 ^ m - 1) 0 ω ≠ ∅}).toReal) atTop
      (𝓝 (c * (1 + 5⁻¹ * Real.sin (2 * Real.pi * Real.log 3 / Real.log 4)))) := by
  simp_rw [toReal_productionArrayLaw_generation_ne_empty, toReal_lintegral_card_generation]
  obtain ⟨c, hc, hu, he⟩ := exists_tendsto_depthTail_div_tail
  refine ⟨c, hc, hu, he, ?_, ?_⟩
  · have := (hu.comp tendsto_four_pow_sub_one).mul tendsto_mul_tail_four_pow
    rw [mul_one] at this
    refine this.congr fun m => ?_
    have := tail_pos (4 ^ m - 1)
    simp only [Function.comp]
    field_simp
  · have := (hu.comp tendsto_three_mul_four_pow_sub_one).mul tendsto_mul_tail_three_mul_four_pow
    refine this.congr fun m => ?_
    have := tail_pos (3 * 4 ^ m - 1)
    simp only [Function.comp]
    field_simp

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars
