/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfRows
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairChart
public import PricedGrammars.Witness.RecursiveMarkovChainEveryOutletWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RecursiveMarkovChainUnitReturnTableFinite

/-!
# A chain the skeleton at every outlet misses and the returnable pairs reach

At finitely many vertices a chain that returns with probability one has finite expected charge at
every positive charge or at none. So its pair law is priced by exactly one share profile on the
returnable pairs, at every positive charge, as soon as one positive charge has a finite expected
value. The chain `RecursiveMarkovChain.EveryOutletWitness.chain`, whose law no share profile prices
on the skeleton at every outlet, is priced there.

## Main results

* `RecursiveMarkovChain.EveryOutletWitness.returns_and_existsUnique_shares_chain` — the chain that
  returns with probability one at `244/41` expected visits and is priced by no share profile on the
  skeleton at every outlet: on the returnable pairs exactly one share profile prices it, at every
  positive charge.

## Modeling decisions

* The chain is `RecursiveMarkovChain.EveryOutletWitness.chain`, unchanged. That no share profile
  prices its law on the skeleton at every outlet is
  `RecursiveMarkovChain.EveryOutletWitness.returns_not_priced`.
* The charge is any charge on the returnable pairs with a floor at every pair. A pair has finitely
  many productions, so this is any positive charge.

## Scope

One explicit chain on eight vertices.

## Tags

recursive Markov chain, returnable pair, share profile, return with probability one, expected
visits, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace EveryOutletWitness

/-- The return probabilities of the eight-vertex chain. -/
def returnValues : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 9 / 10, 1 / 10],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- The expected visits of the eight-vertex chain. -/
def visitValues : Fin 8 → ℝ := ![244 / 41, 221 / 41, 611 / 41, 326 / 41, 1, 2, 1, 1]

theorem row_toRows (v : Fin 8) : chain.toRows.row v =
    if v = 5 then ![0, 0, 0, 0, 0, 0, 9 / 10, 1 / 10] else ![0, 9 / 10, 0, 0, 1 / 10, 0, 0, 0] := by
  funext w
  change ((if v = 5 then rowB else rowA) w).toNNReal = _
  split_ifs
  · exact ENNReal.toNNReal_coe _
  · exact ENNReal.toNNReal_coe _

theorem returns_and_visits : (∀ v, ∑' x, chain.returnProb v x = 1) ∧
    ∀ v, chain.returningCharge (chain.pairCharge (chargeOfSteps chain fun _ _ => 1)) v =
      ENNReal.ofReal (visitValues v) := by
  have h := chain.toRows.returns_of_table (g := fun _ _ => 1) (fun _ _ => one_pos)
    (t := returnValues) (y := visitValues) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [toRows_program] at h
    exact ⟨h.1, h.2.2⟩
  · intro v x
    fin_cases v <;> fin_cases x <;> norm_num [returnValues]
  · intro v
    fin_cases v <;> simp [returnValues, Fin.sum_univ_succ]
    norm_num
  · intro v hv x
    change kindOf v = _ at hv
    rw [row_toRows]
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    all_goals fin_cases x <;> simp [returnValues, Fin.sum_univ_succ]
    all_goals norm_num
  · intro x hx
    change kindOf x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [returnValues]
  · intro c hc x
    change kindOf c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals fin_cases x <;> simp [toRows, chain, returnValues, Fin.sum_univ_succ]
    all_goals norm_num
  · intro v
    fin_cases v <;> simp [visitValues] <;> norm_num
  · intro v hv
    change kindOf v = _ at hv
    rw [row_toRows]
    fin_cases v <;> first | exact absurd hv (by decide) | skip
    all_goals simp [visitValues, Fin.sum_univ_succ]
    all_goals norm_num
  · intro x hx
    change kindOf x = _ at hx
    fin_cases x <;> first | exact absurd hx (by decide) | simp [visitValues]
  · intro c hc
    change kindOf c = _ at hc
    fin_cases c <;> first | exact absurd hc (by decide) | skip
    all_goals simp [toRows, chain, returnValues, visitValues, Fin.sum_univ_succ]
    all_goals norm_num

/-- **The chain that no share profile prices on the skeleton at every outlet is priced on its
returnable pairs.** The eight-vertex chain returns with probability one from every vertex, at
`244/41` expected visits from `a`, and at every positive charge exactly one share profile on its
returnable pairs prices its pair law. -/
theorem returns_and_existsUnique_shares_chain :
    (∀ v, ∑' x, chain.returnProb v x = 1) ∧
      chain.returningCharge (chain.pairCharge (chargeOfSteps chain fun _ _ => 1)) 0 =
        ENNReal.ofReal (244 / 41) ∧
      ∀ γ : ∀ r, chain.returnPairSkeleton.Production r → ℝ≥0,
        chain.returnPairSkeleton.HasPerRuleChargeFloor γ →
        ∃! sp, chain.returnPairSkeleton.IsShareProfile sp ∧
          chain.returnPairSkeleton.chart γ sp = chain.pairLaw.rows := by
  obtain ⟨h1, h2⟩ := returns_and_visits
  refine ⟨h1, h2 0, fun γ hγ =>
    (existsUnique_shares_chart_eq_pairLaw_of_finite hγ (hasFiniteExpectedCharge_pairLaw ?_)).1⟩
  refine returningCharge_ne_top_of_isPositiveCharge h1
    (γ := chain.pairCharge (chargeOfSteps chain fun _ _ => 1)) ?_ ?_ ?_
  · intro r p
    obtain ⟨q, hq⟩ := exists_pairCharge_eq (chargeOfSteps chain fun _ _ => 1) r p
    exact (one_pos : (0 : ℝ≥0) < 1).trans_eq hq.symm
  · exact hγ.isPositiveCharge
  · intro v
    rw [h2]
    exact ENNReal.ofReal_ne_top

end EveryOutletWitness

end RecursiveMarkovChain

end PricedGrammars
