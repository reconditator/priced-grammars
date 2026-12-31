/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.YieldAutomatonWitness
import PricedGrammars.Witness.SentenceParsingWitness

/-!
# Witness: the tempered law over the parses of a sentence

A labelled witness for the tempered law on the parses of a sentence. On the "yield = a" skeleton
`s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` (rules `s = 0`, `T = 1`, `U = 2`) with the bodies
`YieldAutomatonWitness.letterBody`, priced at equal shares and the unit charge, the sentence `a`
has two parses at the masses `1/2` and `1/4`. At the exponent `2` their powered mass is
`1/4 + 1/16 = 5/16`, so the tempered law gives them `4/5` and `1/5` (the posterior gives `2/3`
and `1/3`), and the most probable parse is the one of mass `1/2`.

## Main results

* `YieldAutomatonWitness.letter_tempered_theory` — the two parses of `a`, their masses `1/2` and
  `1/4`, the powered mass `Σ_{τ ∈ O} P(τ)^2 = 5/16` of the string observation `O` of `a`, the
  tempered masses `P(τ)^2 / Σ_{O} P^2` equal to `4/5` and `1/5`, and the first parse has the largest
  mass among the parses; at the unit charge and equal shares.

## Modeling decisions

* The skeleton, the bodies and the pricing are those of `YieldConstraintWitness.yieldGraph` and
  `YieldAutomatonWitness.letterBody`, as in `YieldAutomatonWitness.letter_posterior_theory`.
* The powered mass is the sum over all derivations of the indicator of the string observation of
  `ENNReal.ofReal P(τ) ^ 2` (a real exponent), in `[0, ∞]`; the tempered masses are its quotients
  in `[0, ∞]`.

## Scope

One concrete grammar at one pricing (the unit charge, equal shares) and one exponent (`2`): the
numbers illustrate how tempering sharpens the posterior odds and prove nothing about other
grammars.

## Tags

witness, parsing, tempering, escort, best parse
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace YieldAutomatonWitness

open Skeleton TokenChecker YieldConstraintWitness

/-- **Tempering two parses at the exponent `2`.** On the skeleton `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`,
`U → a` with its bodies, at equal shares and the unit charge, the sentence `a` has exactly two
parses, at the masses `1/2` and `1/4`; their powered mass at the exponent `2` is `5/16`, the
tempered law gives them `4/5` and `1/5`, and the first is a most probable parse. -/
theorem letter_tempered_theory :
    ∃ τ₁ τ₂ : yieldGraph.Derivation 0, τ₁ ≠ τ₂ ∧
      letterBody.stringObs 0 ['a'] = {τ₁, τ₂} ∧
      τ₁.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 2 ∧
      τ₂.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 4 ∧
      ∑' τ : yieldGraph.Derivation 0, (letterBody.stringObs 0 ['a']).indicator (fun σ =>
          ENNReal.ofReal (σ.prob (yieldGraph.chart yieldGraph.unitCharge
            yieldGraph.equalShares)) ^ (2 : ℝ)) τ = 5 / 16 ∧
      ENNReal.ofReal
          (τ₁.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)) ^ (2 : ℝ) /
          ∑' τ : yieldGraph.Derivation 0, (letterBody.stringObs 0 ['a']).indicator (fun σ =>
            ENNReal.ofReal (σ.prob (yieldGraph.chart yieldGraph.unitCharge
              yieldGraph.equalShares)) ^ (2 : ℝ)) τ = 4 / 5 ∧
      ENNReal.ofReal
          (τ₂.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)) ^ (2 : ℝ) /
          ∑' τ : yieldGraph.Derivation 0, (letterBody.stringObs 0 ['a']).indicator (fun σ =>
            ENNReal.ofReal (σ.prob (yieldGraph.chart yieldGraph.unitCharge
              yieldGraph.equalShares)) ^ (2 : ℝ)) τ = 1 / 5 ∧
      ∀ σ ∈ letterBody.stringObs 0 ['a'],
        σ.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ≤
          τ₁.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) := by
  obtain ⟨τ₁, τ₂, hne, hobs, h1, h2, -⟩ := letter_posterior_theory
  have hsum : ∑' τ : yieldGraph.Derivation 0, (letterBody.stringObs 0 ['a']).indicator (fun σ =>
      ENNReal.ofReal (σ.prob (yieldGraph.chart yieldGraph.unitCharge
        yieldGraph.equalShares)) ^ (2 : ℝ)) τ = 5 / 16 := by
    classical
    rw [hobs, tsum_eq_sum (s := {τ₁, τ₂}) fun b hb => Set.indicator_of_notMem (by simpa using hb) _,
      Finset.sum_pair hne, Set.indicator_of_mem (by simp), Set.indicator_of_mem (by simp), h1, h2]
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [show ((1 / 2 : ℝ) ^ 2 + (1 / 4) ^ 2) = 5 / 16 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  refine ⟨τ₁, τ₂, hne, hobs, h1, h2, hsum, ?_, ?_, ?_⟩
  · rw [hsum, h1, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num),
      show (5 / 16 : ℝ≥0∞) = ENNReal.ofReal (5 / 16) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show ((1 / 2 : ℝ) ^ 2 / (5 / 16)) = 4 / 5 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · rw [hsum, h2, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num),
      show (5 / 16 : ℝ≥0∞) = ENNReal.ofReal (5 / 16) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show ((1 / 4 : ℝ) ^ 2 / (5 / 16)) = 1 / 5 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · intro σ hσ
    rw [hobs] at hσ
    rcases hσ with rfl | rfl
    · exact le_rfl
    · rw [h1, h2]
      norm_num

end YieldAutomatonWitness

end PricedGrammars
