/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainStackRunVertexTree
public import PricedGrammars.Witness.CountableProgramFloorWitness
public import PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RecursiveMarkovChainPriced
import PricedGrammars.Countable.RecursiveMarkovChainStackRunPriced

/-!
# Two witnesses: a run on the stack that need not return, at two outlets and without a charge floor

At the nine-vertex chain of `PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness`, whose
routine `B` has two outlets, a share profile on the vertex skeleton prices a law whose tree dies out
with probability one from every vertex, while the run on stack configurations of the chain with the
priced rows returns from the vertex `a = 0` with probability `37/163`. The depth-first reading of
the tree of calls returns whenever that tree is finite, so at this chain it does not have the law of
the run.

At the one-outlet program of `PricedGrammars.Witness.CountableProgramFloorWitness`, priced at the
shares `1/2`, `1/2` at every `R_n` and at a charge with a per-rule floor and no charge floor, the
probability that the run on stack configurations from `R_0` does not return is at least `5/27`, and
so is the probability that the tree of the priced law is infinite.

## Main results

* `RecursiveMarkovChain.ChosenOutletWitness.exists_shareProfile_returnPaths_lt_extinct` — at every
  charge with a per-rule floor, some share profile prices such a law.
* `RecursiveMarkovChain.ChosenOutletWitness.exists_returnPaths_lt_extinct` — a chain, not of at most
  one outlet in every routine, whose own vertex law has these two probabilities.
* `RecursiveMarkovChain.ChosenOutletWitness.exists_map_depthFirstRun_callTree_ne` — a chain, not of
  at most one outlet in every routine, at which the depth-first reading of the tree of calls does
  not have the law of the run.
* `RecursiveMarkovChain.FloorlessProgram.stackRun_compl_returnPaths_ge` — without a charge floor the
  run of the priced chain need not return, and the tree of the priced law need not be finite.

## Modeling decisions

* The chain, the priced law and the value `37/163` are those of
  `RecursiveMarkovChain.ChosenOutletWitness.returns_lt_one`; the return probability is carried to
  the run by `RecursiveMarkovChain.stackRun_returnPaths`.

## Scope

* The first witness is one chain, beside `RecursiveMarkovChain.map_depthFirstRun_callTree`,
  `RecursiveMarkovChain.stackRun_returnPaths_eq_extinctionVector` and
  `RecursiveMarkovChain.stackRun_returnPaths_pricedLaw`, whose hypothesis
  `RecursiveMarkovChain.AtMostOneOutlet` it fails.
* The second witness is one chain with one outlet and infinitely many vertices, beside
  `RecursiveMarkovChain.stackRun_returnPaths_pricedLaw`, whose charge floor it lacks.

## Tags

recursive Markov chain, stack configuration, several outlets, vertex law, return, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace ChosenOutletWitness

open CountableSkeleton NonnegKernel
open MarkedGaltonWatson (Extinct)
open scoped CountableSkeleton.ProductionSpace

/-- The run on stack configurations of the nine-vertex chain with the rows of the law of either case
returns from `a` with probability `37/163`. -/
theorem stackRun_run_returnPaths_zero (first : Bool) :
    (run first).stackRun 0 (run first).returnPaths = ((37 / 163 : ℝ≥0) : ℝ≥0∞) :=
  (stackRun_returnPaths 0).trans ((tsum_run_outlets_true first fun y =>
    (run first).outcomeTotal ((run first).pair 0 (some y))).trans (run_outcomeTotal_zero first))

/-- **A priced tree that dies out beside a run that need not return**: at every charge with a
per-rule floor, some share profile on the vertex skeleton prices a law whose tree dies out with
probability one from every vertex, while the run on stack configurations of the chain with the
priced rows returns from `a` with probability `37/163`. Here the chain is the nine-vertex chain. -/
theorem exists_shareProfile_returnPaths_lt_extinct
    {γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0}
    (hfl : chain.vertexSkeleton.HasPerRuleChargeFloor γ) :
    ∃ sp, ∃ hsp : chain.vertexSkeleton.IsShareProfile sp,
      let h := isSolvedCharge_chargedLfp_of_hasChargeFloor productive hsp
        hfl.hasChargeFloor_of_finite
      (∀ v, h.pricedLaw.productionArrayLaw (Extinct chain.vertexSkeleton.mult v) = 1) ∧
      (chain.ofVertexLaw h.pricedLaw).stackRun 0 (chain.ofVertexLaw h.pricedLaw).returnPaths =
        ((37 / 163 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain ⟨sp, hsp, heq⟩ := exists_pricedLaw_eq_law hc hfl
  refine ⟨sp, hsp, fun v =>
    ((chain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor productive hfl hsp).2 v).1, ?_⟩
  rw [heq]
  exact stackRun_run_returnPaths_zero first

/-- **A chain whose vertex tree dies out with probability one and whose run from the vertex `0`
returns with probability `37/163`**; one of its routines has two outlets. -/
theorem exists_returnPaths_lt_extinct : ∃ 𝔠 : RecursiveMarkovChain (Fin 9) Bool,
    ¬ 𝔠.AtMostOneOutlet ∧
    (∀ v, 𝔠.vertexLaw.productionArrayLaw (Extinct 𝔠.vertexSkeleton.mult v) = 1) ∧
    𝔠.stackRun 0 𝔠.returnPaths = ((37 / 163 : ℝ≥0) : ℝ≥0∞) := by
  have hfl : chain.vertexSkeleton.HasPerRuleChargeFloor fun _ _ => 1 := fun _ => ⟨1, by simp⟩
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain ⟨sp, hsp, heq⟩ := exists_pricedLaw_eq_law hc hfl
  refine ⟨run first, not_atMostOneOutlet, fun v => ?_, stackRun_run_returnPaths_zero first⟩
  have h := ((chain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor productive hfl hsp).2 v).1
  rw [heq, productionArrayLaw_extinct] at h
  rw [productionArrayLaw_extinct]
  exact (congrFun (extinctionVector_vertexLaw_ofVertexLaw _ (isPositiveLaw_law first)) v).trans h

/-- **With two outlets in a routine the reading of the tree of calls need not have the law of the
run**: at some chain the depth-first reading of the tree of calls from the vertex `0` does not have
the law of the run from that vertex. -/
theorem exists_map_depthFirstRun_callTree_ne : ∃ 𝔠 : RecursiveMarkovChain (Fin 9) Bool,
    ¬ 𝔠.AtMostOneOutlet ∧
    𝔠.vertexLaw.productionArrayLaw.map (fun ω => 𝔠.depthFirstRun (𝔠.callTree ω 0)) ≠
      𝔠.stackRun 0 := by
  obtain ⟨𝔠, h1, hext, hret⟩ := exists_returnPaths_lt_extinct
  refine ⟨𝔠, h1, fun hmap => ?_⟩
  have hd : Measurable fun ω => 𝔠.depthFirstRun (𝔠.callTree ω 0) :=
    measurable_depthFirstRun.comp (measurable_callTree 0)
  have h : 𝔠.stackRun 0 𝔠.returnPaths = 1 := by
    rw [← hmap, Measure.map_apply hd measurableSet_returnPaths, ← hext 0]
    exact congrArg _ (Set.ext fun ω =>
      (depthFirstRun_callTree_mem_returnPaths_iff ω 0).trans callTree_mem_range_iff)
  rw [hret] at h
  norm_cast at h
  norm_num [div_eq_one_iff_eq] at h

end ChosenOutletWitness

namespace FloorlessProgram

open CountableSkeleton
open MarkedGaltonWatson (Extinct)
open scoped CountableSkeleton.ProductionSpace

/-- **Without a charge floor the run of a priced one-outlet program need not return**: at the charge
`charge 4`, which has a per-rule floor and no charge floor
(`RecursiveMarkovChain.FloorlessProgram.program_needs_floor`), the probability that the run on stack
configurations from `R_0` of the chain with the priced rows does not return is at least `5/27`, and
so is the probability that the tree of the priced law from `R_0` is infinite. Here the priced law is
that of the shares `shares`, `1/2`, `1/2` at every `R_n`. -/
theorem stackRun_compl_returnPaths_ge :
    ENNReal.ofReal (5 / 27) ≤
      (prog.ofVertexLaw Q4).stackRun (some 0) (prog.ofVertexLaw Q4).returnPathsᶜ ∧
    ENNReal.ofReal (5 / 27) ≤ Q4.productionArrayLaw (Extinct G.mult (some 0))ᶜ := by
  have h1 : (prog.ofVertexLaw Q4).AtMostOneOutlet := atMostOneOutlet
  have hge := nonReturn_ge.2.trans_eq (stackRun_compl_returnPaths (𝔠 := prog.ofVertexLaw Q4)
    (some 0)).symm
  refine ⟨hge, hge.trans_eq ?_⟩
  have hE : MeasurableSet (Extinct G.mult (some 0)) :=
    MarkedGaltonWatson.measurableSet_extinct G.measurableChildren_mult _
  rw [prob_compl_eq_one_sub measurableSet_returnPaths, prob_compl_eq_one_sub hE,
    productionArrayLaw_extinct, stackRun_returnPaths_eq_extinctionVector h1,
    extinctionVector_vertexLaw_ofVertexLaw _ nonReturn_ge.1]

end FloorlessProgram

end RecursiveMarkovChain

end PricedGrammars

end
