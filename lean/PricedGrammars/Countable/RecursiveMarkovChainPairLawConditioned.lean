/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton

/-!
# The pair law of a recursive Markov chain is the chain conditioned on its outlet

A recursive Markov chain conditioned on its outlet is a law on its outcome pairs of positive total.
The pair law is a law on the returnable pairs, whose skeleton keeps only the productions with
returnable references. The two laws have the same rules and the same rows, and the conditioned chain
has probability zero at the productions that the skeleton of returnable pairs leaves out.

## Main results

* `RecursiveMarkovChain.outletConditionedLaw_rows_eq_pairLaw` — the rows of the chain conditioned
  on its outlet are those of the pair law, and zero at the productions left out.
* `RecursiveMarkovChain.outcomeTotal_pos_iff_canReturnBy` — the rules of the two laws are the same.

## Modeling decisions

* A production is named by the same `Option V` in both skeletons: the vertex reached, the outlet by
  which the called routine returns, or `none`; the rows are compared at the same name.
* The rule `(v, x)` of the conditioned chain carries the proof that its total is positive, which
  holds at every returnable pair.

## Scope

The vertices are countable, with any number of outlets. The pairs with the outcome "no return" are
not rules of either law.

## Tags

recursive Markov chain, returnable pair, pair law, outcome skeleton, conditioning on the outlet
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

open scoped Classical in
/-- At a returnable pair `(v, x)` the weight of a production of the outcome skeleton times the
outcome totals of its references is the same product on the skeleton of returnable pairs, and it is
zero at a production with a reference that is not returnable. -/
theorem outcomeWeight_mul_prod_outcomeMult {v x : V} (h : 𝔠.CanReturnBy v x) {s : Option V}
    (hs : 𝔠.IsOutcomeStep v (some x) s) :
    𝔠.outcomeWeight v (some x) s *
        ((𝔠.outcomeMult v (some x) s).prod fun S k => 𝔠.outcomeTotal S ^ k) =
      if 𝔠.IsReturnStep v x s then 𝔠.returnWeight v s *
        ((𝔠.returnMult v x s).prod fun S k => 𝔠.returnProb S.1 S.2 ^ k) else 0 := by
  classical
  have hx := mem_outlets_of_canReturnBy h
  cases hk : 𝔠.kind v with
  | outlet =>
    cases s with
    | some w => simp [IsOutcomeStep, hk] at hs
    | none =>
      have e : x = v := (canReturnBy_outlet_iff hk).1 h
      subst e
      rw [if_pos (show 𝔠.IsReturnStep x x none from hk)]
      simp [outcomeWeight, outcomeMult, hk, returnWeight, returnMult]
  | ordinary =>
    cases s with
    | none => simp [IsOutcomeStep, hk] at hs
    | some w =>
      have ht : 𝔠.transition v w ≠ 0 := by simpa [IsOutcomeStep, hk] using hs
      have hw : x ∈ 𝔠.outlets (𝔠.routine w) := by
        rw [𝔠.transition_routine v hk w ht]; exact hx
      have h1 : 𝔠.outcomeWeight v (some x) (some w) *
          ((𝔠.outcomeMult v (some x) (some w)).prod fun S k => 𝔠.outcomeTotal S ^ k) =
          𝔠.transition v w * 𝔠.returnProb w x := by
        simp [outcomeWeight, outcomeMult, hk, returnProb_of_mem hw]
      rw [h1]
      split_ifs with h2
      · simp [returnWeight, hk, returnMult_ordinary hk]
      · rw [returnProb_eq_zero fun h3 => h2 (Or.inl ⟨hk, ht, h3⟩), mul_zero]
  | call =>
    cases s with
    | none =>
      rw [if_neg (show ¬𝔠.IsReturnStep v x none from fun h' => by
        rw [IsReturnStep, hk] at h'; cases h')]
      simp [outcomeWeight, hk]
    | some y =>
      have hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v)) := by simpa [IsOutcomeStep, hk] using hs
      have hr : x ∈ 𝔠.outlets (𝔠.routine (𝔠.returnVertex v y)) := by
        rw [routine_returnVertex hk hy]; exact hx
      have h1 : 𝔠.outcomeWeight v (some x) (some y) *
          ((𝔠.outcomeMult v (some x) (some y)).prod fun S k => 𝔠.outcomeTotal S ^ k) =
          𝔠.returnProb (𝔠.inlet v) y * 𝔠.returnProb (𝔠.returnVertex v y) x := by
        simp only [outcomeWeight, outcomeMult, hk]
        rw [if_pos hy, one_mul, prod_single_add_single, returnProb_of_mem hy, returnProb_of_mem hr]
      rw [h1]
      split_ifs with h2
      · rw [returnMult_call hk, prod_single_add_single (𝔠.inlet v, y) (𝔠.returnVertex v y, x)
          (fun q : V × V => 𝔠.returnProb q.1 q.2)]
        simp [returnWeight, hk]
      · by_cases h3 : 𝔠.CanReturnBy (𝔠.inlet v) y
        · rw [returnProb_eq_zero fun h4 => h2 (Or.inr ⟨hk, hy, h3, h4⟩), mul_zero]
        · rw [returnProb_eq_zero h3, zero_mul]

open scoped Classical in
/-- **The pair law is the chain conditioned on its outlet**, on the skeleton without the productions
of probability zero: at a returnable pair `(v, x)` the row of the conditioned chain is the row of
the pair law at the productions with returnable references, and zero at the others. -/
theorem outletConditionedLaw_rows_eq_pairLaw {v x : V} (h : 𝔠.CanReturnBy v x)
    (hpos : 0 < 𝔠.outcomeTotal (𝔠.pair v (some x)))
    (p : 𝔠.outcomeSkeleton.Production (𝔠.pair v (some x))) :
    𝔠.outletConditionedLaw.rows ⟨𝔠.pair v (some x), hpos⟩ p =
      if hs : 𝔠.IsReturnStep v x p.1 then 𝔠.pairLaw.rows ⟨(v, x), h⟩ ⟨p.1, hs⟩ else 0 := by
  have hx := mem_outlets_of_canReturnBy h
  have hp := returnProb_of_mem hx
  rw [outletConditionedLaw_rows, fixedPointDualRows_apply, ← hp]
  have e : 𝔠.pair v (some x) = ⟨(v, some x), hx⟩ := pair_of_isOutcome (𝔠 := 𝔠) (o := some x) hx
  change 𝔠.outcomeTable (𝔠.pair v (some x)) p * ((𝔠.outcomeSkeleton.mult
    (𝔠.pair v (some x)) p).prod fun S k => 𝔠.outcomeTotal S ^ k) / 𝔠.returnProb v x = _
  clear hpos hp
  revert p
  rw [e]
  intro p
  have key := outcomeWeight_mul_prod_outcomeMult h (s := p.1) p.2
  refine (congrArg (· / 𝔠.returnProb v x) key).trans ?_
  split_ifs with hs
  · exact (pairLaw_rows ⟨(v, x), h⟩ ⟨p.1, hs⟩).symm
  · exact ENNReal.zero_div

/-- **The two laws have the same rules**: at an outlet `x` of the routine of `v`, the pair `(v, x)`
has a positive outcome total iff it is returnable. -/
theorem outcomeTotal_pos_iff_canReturnBy {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    0 < 𝔠.outcomeTotal (𝔠.pair v (some x)) ↔ 𝔠.CanReturnBy v x := by
  rw [← returnProb_of_mem hx, pos_iff_ne_zero, returnProb_ne_zero_iff]

end RecursiveMarkovChain

end PricedGrammars
