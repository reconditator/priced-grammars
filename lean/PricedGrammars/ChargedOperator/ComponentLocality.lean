/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.DerivationLaw.BranchingProcess.Census
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.Skeleton.Basic
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.ReachProductivity
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Class-local facts: blocks, radius bounds and the locality of the solve

Facts read on one component of rules. A nonnegative assignment whose mean matrix is subcritical on
every component block is subcritical. The from-zero solve at a rule reads only the charges and
shares of the rules it reaches.

## Main results

* `Skeleton.chargedLfp_congr_reach` — the from-zero solve at `S` depends only on
  the charges and shares of the rules `S` reaches.
* `Skeleton.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component` — a nonnegative
  assignment whose mean matrix has spectral radius below `1` on every component block has spectral
  radius below `1`.
* `TiltSupersolution.productionLaw_lawOf_ne_zero` — a strictly positive, normalised assignment gives
  every production a nonzero production mass under the law it generates.

## Modeling decisions

* The radius fact is stated for the mean matrix of any nonnegative assignment, so it applies to the
  mean matrix of every pricing.

## Scope

The from-zero solve is read at one rule and what it reaches; the component-block criterion concludes
subcriticality of the whole mean matrix. Not stated here: irreducibility of a component block, a
bound on expected occupancy by `1/(1 − ρ)`, and the locality of a fixed point's value.
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The from-zero solve at a rule reads only what it reaches**: if two charges and two families of
shares agree on every rule reachable from `S` (`S` included), the from-zero solves agree at `S`. -/
theorem chargedLfp_congr_reach {γ γ' m m' : G.ProdFun} {S : V}
    (hγ : ∀ T, G.Reach S T → ∀ p : G.Production T, γ T p = γ' T p)
    (hm : ∀ T, G.Reach S T → ∀ p : G.Production T, m T p = m' T p) :
    G.chargedLfp γ m S = G.chargedLfp γ' m' S := by
  have hS : S ∈ G.reachSet S := (G.mem_reachSet).2 ((G.reach_iff_eq_or_reach).2 (Or.inl rfl))
  rw [← G.precondition_chargedLfp S γ m S hS,
      ← G.precondition_chargedLfp S γ' m' S hS]
  have h1 : G.restrictProdFun S γ = G.restrictProdFun S γ' := by
    funext T p
    exact hγ T.1 ((G.mem_reachSet).1 T.2) p
  have h2 : G.restrictProdFun S m = G.restrictProdFun S m' := by
    funext T p
    exact hm T.1 ((G.mem_reachSet).1 T.2) p
  rw [h1, h2]

variable [DecidableEq V]

end Skeleton

open PricedGrammars.DerivationLaw in
open scoped ENNReal in
/-- **A strictly positive probability assignment leaves no null production.** -/
theorem TiltSupersolution.productionLaw_lawOf_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Pr : (R : V) → G.Production R → ℝ}
    (hPpos : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Pr R p)
    (hnorm : ∀ (R : V), ∑ p, Pr R p = (1 : ℝ)) (U : V) (q : G.Production U) :
    (PricedGrammars.ResidualLedger.lawOf G Pr).productionLaw U q ≠ (0 : ENNReal) := by
  rw [productionLaw_lawOf (fun R p => (hPpos R p).le) hnorm]
  exact (ENNReal.ofReal_pos.mpr (hPpos U q)).ne'

open PricedGrammars.DerivationLaw in
open scoped ENNReal in
/-- **A nonnegative assignment subcritical on every component block is subcritical.** The mean
matrix is block-triangular in condensation order, and each of its strongly connected blocks sits
inside a component of the dependency graph, where a principal block has no larger spectral radius.
-/
theorem Skeleton.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : PricedGrammars.Skeleton V)
    {P : (R : V) → G.Production R → ℝ} (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p)
    (h : ∀ (x : V), spectralRadius ℂ (((G.meanMatrix P).blockOn
      (↑(PricedGrammars.Condensation.component G x) : Set V)).map Complex.ofReal) <
        (1 : ENNReal)) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) < (1 : ENNReal) :=
  (G.spectralRadius_meanMatrix_lt_one_iff hP).mpr fun x =>
    lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le_of_subset
      (G.meanMatrix_nonneg hP) (CondensationRadius.condensationClass_subset_component G hP x)) (h x)

end PricedGrammars
