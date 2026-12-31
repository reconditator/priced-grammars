/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.ParsePosteriorWitness

/-!
# A witness: the most probable derivation need not print the most probable sentence

On the two-parse grammar `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` (`ParsePosteriorWitness.postGraph`
with the bodies `ParsePosteriorWitness.postBody`) at the unit charge, take the shares `9/8`, `9/8`,
`3/4` at `s` and `1` at `A` and `B`. The pricing output at `s` is `3/10`, `3/10`, `2/5`. The
derivation `s → c` is the most probable derivation, of probability `2/5`, and it prints `c`, of
probability `2/5`; the sentence `a`, with its two parses of probability `3/10` each, has
probability `3/5` and is the most probable sentence.

## Main definitions

* `MostProbableStringWitness.shares` — the share vector `9/8`, `9/8`, `3/4` at `s`, `1` elsewhere.

## Main results

* `MostProbableStringWitness.best_derivation_yield_not_best_sentence` — the share vector, the
  pricing output, the most probable derivation and its sentence, and the probabilities of the two
  sentences, as listed above.

## Modeling decisions

* The law is the priced law of the full arm, `G.shareLaw false γ m s`, at the unit charge and the
  share vector `MostProbableStringWitness.shares`; the probabilities of the productions are the
  pricing output `G.chart`; a sentence's probability is the mass of its string observation
  `β.stringObs s w`.
* "Most probable" is the pointwise comparison of masses over every derivation from `s` and over
  every word.

## Scope

One labelled witness grammar at one share vector. The case of equal shares is not stated here.
Nothing is said about the existence or the computation of a most probable sentence in general.

## Tags

witness, most probable derivation, string law, ambiguity
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace MostProbableStringWitness

open Skeleton ParsePosteriorWitness

/-- The **share vector** `9/8`, `9/8`, `3/4` on `s → ⟨A⟩ | ⟨B⟩ | c` and `1` on `A → a`, `B → a`. -/
noncomputable def shares : postGraph.ProdFun :=
  fun R p => if R = 0 ∧ p.val = 2 then 3 / 4 else if R = 0 then 9 / 8 else 1

/-- **The most probable derivation prints a less probable sentence.** On `s → ⟨A⟩ | ⟨B⟩ | c`,
`A → a`, `B → a` at the unit charge and the share vector `9/8`, `9/8`, `3/4` (and `1` at `A`,
`B`): the pricing output at `s` is `3/10`, `3/10`, `2/5`; the derivation `s → c` prints `c` and
is at least as probable as every derivation, with probability `2/5`, which is also the
probability of the sentence `c`; the sentence `a` has probability `3/5` and is at least as
probable as every sentence. -/
theorem best_derivation_yield_not_best_sentence :
    postGraph.IsShareVector shares ∧
      postGraph.chart postGraph.unitCharge shares 0 pA = 3 / 10 ∧
      postGraph.chart postGraph.unitCharge shares 0 pB = 3 / 10 ∧
      postGraph.chart postGraph.unitCharge shares 0 pc = 2 / 5 ∧
      postBody.yield dc = ['c'] ∧
      (∀ τ, postGraph.shareLaw false postGraph.unitCharge shares 0 {τ} ≤
        postGraph.shareLaw false postGraph.unitCharge shares 0 {dc}) ∧
      postGraph.shareLaw false postGraph.unitCharge shares 0 {dc} = ENNReal.ofReal (2 / 5) ∧
      postGraph.shareLaw false postGraph.unitCharge shares 0 (postBody.stringObs 0 ['c']) =
        ENNReal.ofReal (2 / 5) ∧
      postGraph.shareLaw false postGraph.unitCharge shares 0 (postBody.stringObs 0 ['a']) =
        ENNReal.ofReal (3 / 5) ∧
      ∀ w, postGraph.shareLaw false postGraph.unitCharge shares 0 (postBody.stringObs 0 w) ≤
        postGraph.shareLaw false postGraph.unitCharge shares 0 (postBody.stringObs 0 ['a']) := by
  have hpos : ∀ R p, 0 < shares R p := by
    intro R p
    simp only [shares]
    split_ifs <;> norm_num
  have hA : shares 0 pA = 9 / 8 := by simp [shares, pA]
  have hB : shares 0 pB = 9 / 8 := by simp [shares, pB]
  have hc : shares 0 pc = 3 / 4 := by simp [shares, pc]
  obtain ⟨hg, h1, h2, h3, h4, h5⟩ := chart_unitCharge shares (fun R p => (hpos R p).le)
    (by simp [shares, pAa]) (by simp [shares, pBa]) (by rw [hA, hB, hc]; norm_num)
  rw [hA, hB, hc] at h1 h2 h3
  have e1 : postGraph.chart postGraph.unitCharge shares 0 pA = 3 / 10 := by rw [h1]; norm_num
  have e2 : postGraph.chart postGraph.unitCharge shares 0 pB = 3 / 10 := by rw [h2]; norm_num
  have e3 : postGraph.chart postGraph.unitCharge shares 0 pc = 2 / 5 := by rw [h3]; norm_num
  have pA' : Derivation.prob (postGraph.chart postGraph.unitCharge shares) dA = 3 / 10 := by
    rw [prob_dA, e1, h4]; norm_num
  have pB' : Derivation.prob (postGraph.chart postGraph.unitCharge shares) dB = 3 / 10 := by
    rw [prob_dB, e2, h5]; norm_num
  have pc' : Derivation.prob (postGraph.chart postGraph.unitCharge shares) dc = 2 / 5 := by
    rw [prob_dc, e3]
  have hsv : postGraph.IsShareVector shares := by
    refine ⟨hpos, fun R => ?_⟩
    rcases (show R = 0 ∨ R = 1 ∨ R = 2 by decide +revert) with rfl | rfl | rfl
    · rw [sum_production_zero, n_postGraph, hA, hB, hc]
      norm_num
    · rw [sum_production_one, n_postGraph]
      simp [shares]
    · rw [sum_production_two, n_postGraph]
      simp [shares]
  have hc' : postGraph.shareLaw false postGraph.unitCharge shares 0
      (postBody.stringObs 0 ['c']) = ENNReal.ofReal (2 / 5) := by
    rcases stringObs_cases ['c'] with ⟨h, -⟩ | ⟨-, h⟩ | h
    · exact absurd h (by decide)
    · rw [h, shareLaw_singleton_eq hg, pc']
    · exact absurd (h ▸ (rfl : postBody.yield dc = ['c'])) (Set.notMem_empty dc)
  have ha' : postGraph.shareLaw false postGraph.unitCharge shares 0
      (postBody.stringObs 0 ['a']) = ENNReal.ofReal (3 / 5) := by
    rw [measure_stringObs_a, shareLaw_singleton_eq hg, shareLaw_singleton_eq hg, pA', pB',
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hsv, e1, e2, e3, rfl, ?_, ?_, hc', ha', ?_⟩
  · intro τ
    rcases derivation_cases τ with rfl | rfl | rfl <;>
      simp only [shareLaw_singleton_eq hg, pA', pB', pc'] <;>
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [shareLaw_singleton_eq hg, pc']
  · intro w
    rw [ha']
    rcases stringObs_cases w with ⟨-, h⟩ | ⟨-, h⟩ | h
    · rw [h, ← stringObs_a, measure_stringObs_a, shareLaw_singleton_eq hg,
        shareLaw_singleton_eq hg, pA', pB', ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [h, shareLaw_singleton_eq hg, pc']
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [h, measure_empty]
      exact zero_le

end MostProbableStringWitness

end PricedGrammars
