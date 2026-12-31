/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteRuleFloor
public import PricedGrammars.Countable.PricedLawUnderFloor
public import PricedGrammars.Countable.RecursiveMarkovChain

/-!
# Recursive Markov chains priced by share profiles

The vertex skeleton of a recursive Markov chain has the vertices as rules: an ordinary vertex has
one production for each vertex its row can step to, an outlet one production with no references, a
call vertex one production whose references are the inlet and, where the called routine has an
outlet, a return vertex. The skeleton reads the chain's rows only through which steps are possible.
A share profile on it is a strictly positive row of shares on each ordinary vertex's steps (and so
share one at the single production of an outlet or a call vertex); at a charge on the vertex
skeleton, the pricing output of the profile is read as the law of the recursive program's steps.

On a productive vertex skeleton, at a charge with a charge floor, every share profile prices a
strictly positive law whose tree from every vertex is finite with probability one, and whose
expected number of nodes from `v` is at most the solved charge `Γ̄_sp(v)` over the least charge
`γ_min`. On finitely many vertices a per-rule charge floor suffices.

## Main results

* `RecursiveMarkovChain.pricedLaw_tree_finite_of_hasChargeFloor` — on a productive vertex
  skeleton, at a share profile and a charge with a charge floor: the priced law is strictly
  positive, and from every vertex `v` its tree is finite with probability one and its expected
  number of nodes is at most `Γ̄_sp(v)/γ_min`.
* `RecursiveMarkovChain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor` — the same on finitely
  many vertices at a per-rule charge floor.

## Modeling decisions

* **The priced law** is `CountableSkeleton.IsSolvedCharge.pricedLaw` at the least fixed point
  `Γ̄_sp`, a solved charge under a charge floor
  (`CountableSkeleton.isSolvedCharge_chargedLfp_of_hasChargeFloor`); its rows are the
  pricing output. It is a proper law by its type.
* **The tree and its nodes** are read under the production array of the priced law
  (`CountableSkeleton.ProperLaw.productionArrayLaw`): the event `MarkedGaltonWatson.Extinct` of a
  finite tree from `v`, and the series over the generations of the number of their nodes. Every
  node is counted: steps at ordinary vertices, calls and outlets alike.
* **Read, never installed.** The chain's own rows `transition` enter only through which steps
  are possible; the probabilities of the steps are the pricing output of the profile.

## Scope

* The statements are about the tree of the priced law, finite with probability one, not about a run
  returning. With at most one outlet per routine the run on stack configurations of the chain with
  the priced rows returns with probability one
  (`PricedGrammars.RecursiveMarkovChain.stackRun_returnPaths_pricedLaw`). At any number of outlets
  the run of the chain with the priced rows, read on the outcome skeleton, is the subject of
  `PricedGrammars.RecursiveMarkovChain.pricedLaw_everyOutlet_returns` (on the vertex skeleton at
  every outlet); on the vertex skeleton it can fail to return while the tree finishes
  (`PricedGrammars.RecursiveMarkovChain.ChosenOutletWitness.returns_lt_one`).
* The bound is on the expected number of all nodes of the tree; the expected number of calls is
  not stated on its own.
* No recursive program given with its own probabilities is treated here: the chain's rows are
  not the priced law. A chain that returns with probability one and whose own law no share
  profile at every outlet charts is
  `PricedGrammars.RecursiveMarkovChain.EveryOutletWitness.returns_not_priced`.
* With several outlets in a routine, the references of a call vertex's production name one chosen
  outlet of the called routine (`RecursiveMarkovChain.callReturnMult`); the statements hold at every
  chain, and the vertex skeleton is the chain's encoding only under
  `RecursiveMarkovChain.AtMostOneOutlet`. The vertex skeleton at every outlet,
  `PricedGrammars.RecursiveMarkovChain.everyOutletSkeleton`, gives a call one production naming
  every returnable outlet.
* Without a charge floor (or, on finitely many vertices, a per-rule charge floor) nothing is
  stated here.

## Tags

recursive Markov chain, vertex skeleton, share profile, charge floor, priced law, finishing,
expected size
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] (𝔠 : RecursiveMarkovChain V Rt)

/-- **A share profile on a recursive program prices a law whose tree finishes**: on a productive
vertex skeleton, at a share profile `sp` and a charge with a charge floor, the law priced at the
least fixed point `Γ̄_sp` is strictly positive, and from every vertex `v` its tree is finite with
probability one and its expected number of nodes is at most `Γ̄_sp(v)/γ_min`, `γ_min` the least
charge of a production. -/
theorem pricedLaw_tree_finite_of_hasChargeFloor (hP : 𝔠.vertexSkeleton.Productive)
    {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0} (hfl : 𝔠.vertexSkeleton.HasChargeFloor γ)
    {sp : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0∞}
    (hsp : 𝔠.vertexSkeleton.IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    IsPositiveLaw h.pricedLaw ∧
    ∀ v, h.pricedLaw.productionArrayLaw (Extinct 𝔠.vertexSkeleton.mult v) = 1 ∧
      ∫⁻ ω, ∑' n : ℕ, ((generation 𝔠.vertexSkeleton.mult n v ω).card : ℝ≥0∞)
          ∂h.pricedLaw.productionArrayLaw ≤
        𝔠.vertexSkeleton.chargedLfp γ sp v / 𝔠.vertexSkeleton.leastCharge γ := by
  intro h
  obtain ⟨-, -, hsize, -, hfin⟩ := safe_pricing_finishing_of_hasChargeFloor hP hsp hfl
  refine ⟨h.isPositiveLaw_pricedLaw hsp.1, fun v => ⟨?_, ?_⟩⟩
  · rw [productionArrayLaw_extinct, h.pricedLaw_rows]
    exact congrFun hfin v
  · rw [lintegral_tsum_card_generation, h.pricedLaw_rows]
    exact hsize v

/-- **On finitely many vertices a per-rule charge floor suffices**: on a productive vertex skeleton
with finitely many vertices, at a share profile `sp` and a charge with a per-rule charge floor, the
priced law is strictly positive, and from every vertex `v` its tree is finite with probability one
and its expected number of nodes is at most `Γ̄_sp(v)/γ_min`, `γ_min` the least charge of a
production. -/
theorem pricedLaw_tree_finite_of_hasPerRuleChargeFloor [Finite V]
    (hP : 𝔠.vertexSkeleton.Productive) {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hfl : 𝔠.vertexSkeleton.HasPerRuleChargeFloor γ)
    {sp : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0∞}
    (hsp : 𝔠.vertexSkeleton.IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp
      hfl.hasChargeFloor_of_finite
    IsPositiveLaw h.pricedLaw ∧
    ∀ v, h.pricedLaw.productionArrayLaw (Extinct 𝔠.vertexSkeleton.mult v) = 1 ∧
      ∫⁻ ω, ∑' n : ℕ, ((generation 𝔠.vertexSkeleton.mult n v ω).card : ℝ≥0∞)
          ∂h.pricedLaw.productionArrayLaw ≤
        𝔠.vertexSkeleton.chargedLfp γ sp v / 𝔠.vertexSkeleton.leastCharge γ :=
  𝔠.pricedLaw_tree_finite_of_hasChargeFloor hP hfl.hasChargeFloor_of_finite hsp

end RecursiveMarkovChain

end PricedGrammars

end
