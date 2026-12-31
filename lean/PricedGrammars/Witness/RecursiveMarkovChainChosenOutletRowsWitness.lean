/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Witness.ExplicitWitnessForms

/-!
# Witness: every law with the rows of the two-outlet chain

The recursive Markov chain of `PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness` has a
routine with two outlets, and its vertex skeleton names one of them in the references of the two
calls of that routine. This module states two facts about it with no reference to a charge: the
references of the two calls, and the readings of every proper law with the two rows fixed by the
named outlet.

## Main results

* `RecursiveMarkovChain.ChosenOutletWitness.vertexSkeleton_mult_calls` — one of the two calls has
  the references `⟨b⟩⟨e₁⟩` and the other `⟨b⟩⟨x_A⟩`.
* `RecursiveMarkovChain.ChosenOutletWitness.eq_law_of_rows` — a proper law with the two rows is the
  law of the case of the chosen outlet.
* `RecursiveMarkovChain.ChosenOutletWitness.readings_of_rows` — such a law is strictly positive,
  finishes from every vertex and has expected size `11/2` from `a`, while the chain with its rows
  returns from `a` with probability `37/163` and fails to return with probability `126/163`.

## Modeling decisions

* The vertices are `Fin 9`: `a = 0`, `c₁ = 1`, `c₁′ = 2`, `e₁ = 3`, `e₂ = 4`, `x_A = 5`, `b = 6`,
  and the outlets of the second routine `7` and `8`.
* Which outlet the vertex skeleton names is not specified; both statements hold whichever it is.

## Scope

This module is a witness: one chain and one law on its vertex skeleton. Nothing here is claimed
about other chains with a routine of two outlets.

## Tags

witness, recursive Markov chain, vertex skeleton, outlet, return probability, expected size
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace ChosenOutletWitness

open CountableSkeleton
open scoped NNReal ENNReal

/-- **The references of the two calls**: one of the calls `c₁ = 1` and `c₁′ = 2` has the references
`⟨b⟩⟨e₁⟩` in the vertex skeleton of the two-outlet chain and the other `⟨b⟩⟨x_A⟩`. -/
theorem vertexSkeleton_mult_calls :
    ((∀ p, chain.vertexSkeleton.mult 1 p = Finsupp.single 6 1 + Finsupp.single 3 1) ∧
      ∀ p, chain.vertexSkeleton.mult 2 p = Finsupp.single 6 1 + Finsupp.single 5 1) ∨
    ((∀ p, chain.vertexSkeleton.mult 1 p = Finsupp.single 6 1 + Finsupp.single 5 1) ∧
      ∀ p, chain.vertexSkeleton.mult 2 p = Finsupp.single 6 1 + Finsupp.single 3 1) := by
  have h1 : ∀ p, chain.vertexSkeleton.mult 1 p =
      Finsupp.single 6 1 + Finsupp.single (chain.returnVertex 1 chosen) 1 := fun p => by
    rw [← callReturnMult_one]
    exact vertexSkeleton_mult_call (𝔠 := chain) (c := 1) rfl p
  have h2 : ∀ p, chain.vertexSkeleton.mult 2 p =
      Finsupp.single 6 1 + Finsupp.single (chain.returnVertex 2 chosen) 1 := fun p => by
    rw [← callReturnMult_two]
    exact vertexSkeleton_mult_call (𝔠 := chain) (c := 2) rfl p
  obtain ⟨first, hc⟩ := exists_chosen_eq
  rw [returnVertex_one_chosen hc] at h1
  rw [returnVertex_two_chosen hc] at h2
  cases first
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

/-- **The two rows determine the law**: a proper law on the vertex skeleton of the two-outlet chain
that gives, at `a`, `1/20` to `x_A`, `1/20` to the call whose references name `e₁` and `9/10` to the
other call, and at `b`, `1/10` to the chosen outlet and `9/10` to the other, is the law of the case
of that outlet, since every other vertex has a single production. -/
theorem eq_law_of_rows {first : Bool} (hc : chosen = if first then 7 else 8)
    (Q : chain.vertexSkeleton.ProperLaw)
    (h0 : ∀ p : chain.vertexSkeleton.Production 0, Q.rows 0 p =
      if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else if chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else ((9 / 10 : ℝ≥0) : ℝ≥0∞))
    (h6 : ∀ p : chain.vertexSkeleton.Production 6, Q.rows 6 p =
      if p.1 = chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) :
    Q = law first := by
  obtain ⟨hl0, hl6⟩ := law_rows_zero_six hc
  refine ProperLaw.rows_injective (funext fun v => funext fun p => ?_)
  by_cases hv0 : v = 0
  · subst hv0
    rw [h0, hl0]
  by_cases hv6 : v = 6
  · subst hv6
    rw [h6, hl6]
  have hsub : ∀ q : chain.vertexSkeleton.Production v, q = p := fun ⟨w, hw⟩ => by
    obtain ⟨w', hw'⟩ := p
    have h1 := (isVertexStep_iff v w).1 hw
    have h2 := (isVertexStep_iff v w').1 hw'
    simp only [hv0, hv6, false_and, false_or, ne_eq, not_false_eq_true, true_and] at h1 h2
    exact Subtype.ext (h1.trans h2.symm)
  have hone : ∀ L : chain.vertexSkeleton.ProperLaw, L.rows v p = 1 := fun L => by
    rw [← L.tsum_rows v, tsum_eq_single p fun q hq => absurd (hsub q) hq]
  rw [hone, hone]

/-- **The readings of every law with the two rows**: a proper law on the vertex skeleton of the
two-outlet chain that gives, at `a`, `1/20` to `x_A`, `1/20` to the call whose references name `e₁`
and `9/10` to the other call, and at `b`, `1/10` to the chosen outlet and `9/10` to the other, is
strictly positive, finishes from every vertex and has expected size `11/2` from `a`; the chain with
its rows returns from `a` with probability `37/163` and fails to return with probability `126/163`.
-/
theorem readings_of_rows (Q : chain.vertexSkeleton.ProperLaw)
    (h0 : ∀ p : chain.vertexSkeleton.Production 0, Q.rows 0 p =
      if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else if chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else ((9 / 10 : ℝ≥0) : ℝ≥0∞))
    (h6 : ∀ p : chain.vertexSkeleton.Production 6, Q.rows 6 p =
      if p.1 = chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) :
    IsPositiveLaw Q ∧ chain.vertexSkeleton.IsFinishing Q.rows ∧
    chain.vertexSkeleton.expectedSize Q.rows 0 = ((11 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    (chain.ofVertexLaw Q).outcomeTotal ((chain.ofVertexLaw Q).pair 0 (some 5)) =
      ((37 / 163 : ℝ≥0) : ℝ≥0∞) ∧
    (chain.ofVertexLaw Q).outcomeProb ((chain.ofVertexLaw Q).pair 0 none) =
      ((126 / 163 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain rfl := eq_law_of_rows hc Q h0 h6
  exact ⟨isPositiveLaw_law first,
    isFinishing_of_hasFiniteExpectedSize _ fun v =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (expectedSize_law_le hc v),
    expectedSize_law_zero hc, run_outcomeTotal_zero first, run_outcomeProb_zero_none first⟩

end ChosenOutletWitness

end RecursiveMarkovChain

end PricedGrammars
