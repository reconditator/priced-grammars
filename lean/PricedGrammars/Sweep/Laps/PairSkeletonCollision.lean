/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.Sweep.CrossCollisionSystem
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase

/-!
# The cross collision mass of two forced laws on the pair skeleton

Two settings `σ, σ'` of the decorated skeleton at one proper subcritical law `P` give two forced
laws on the derivations of `G` from `s`. This file shows that their cross collision mass
`Σ_τ μ{τ} ν{τ}` is read off the pair skeleton (`CrossCollision.pairSkeleton`): it is the sum over
the start labels `v, v'` of the two start weights times the tree total of the pair coefficient of
the two decorated skeletons' rows at `(s, v, v')` (`CrossCollision.pairCrossSum`).

The bridge is the *fiber mass* of a derivation `τ` at a root value, for any table on a
replicating duplication (`ReplicatingAnnotation.fiberMass`, in `ReplicatingLaw`): the total
likelihood of the derivations of the duplication forgetting to `τ`, computed down `τ`. At the
pair coefficient it is the product of the two fiber masses, and for a setting it is the
decoration sum.

## Main results

* `CrossCollision.fiberMass_pairCoeff` — the fiber mass at the pair coefficient is the product of
  the two fiber masses (any two tables).
* `CrossCollision.tsum_fiberMass_mul_eq_pairCrossSum` — for two nonnegative tables, the sum over
  the derivations of `G` from `R` of the products of their fiber masses at `ℓ, ℓ'` is the pair
  cross collision sum at `(R, ℓ, ℓ')`.
* `Laps.DecoratedSkeleton.decorationMass_eq_fiberMass` — the decoration sum of a setting is the
  fiber mass of its decorated skeleton's rows.
* `Laps.DecoratedSkeleton.crossCollisionMass_forcedLaw` — for a proper subcritical `P` and two
  settings: the cross collision mass of the two forced laws from `s` is
  `Σ_{v, v'} w(v) w'(v') · pairCrossSum (σ.rows P) (σ'.rows P) (s, v, v')`, with `w, w'` the
  start weights.

## Modeling decisions

* **One base law, two settings.** The two forced laws share the law `P` and the start `s`; they
  differ by their settings. The decorated skeleton's rows `Laps.DecoratedSkeleton.rows` name the law
  of the labelled derivations; nothing here edits a row or a law. The pair coefficient is the
  product of the two row tables read through the label projections, a coefficient table of the cross
  collision system, not a law.
* **The fiber mass is a real recursion** (`ReplicatingLaw`); it is read here through its
  identification with a sum of likelihoods, made for nonnegative tables and nonempty value sets.
* **Start weights outside the tree total.** The forced law draws its start label by the start
  weights, so the identity carries the double sum over the start labels with both weights in front
  of the pair cross collision sum, read at the start pair.

## Scope

The identity `crossCollisionMass_forcedLaw` needs `P` proper and subcritical (it reads the forced
point masses through the decoration sums). The value of the pair cross collision sum itself is not
computed or bounded here (its row sums are bounded in `CrossCollisionSystem`): no bound on the
cross collision mass, and no statement on the least-solution property at the pair skeleton, is
proved in this file. The fiber mass is identified with a likelihood sum only for nonnegative
tables.

## Tags

cross collision, pair skeleton, forced law, decoration, replicating duplication, fiber
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace CrossCollision

open Skeleton ReplicatingDuplication ReplicatingAnnotation TreeSystem

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ Φ' : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Fintype (Φ' R)] [∀ R, DecidableEq (Φ' R)]
  [∀ R, Nonempty (Φ R)] [∀ R, Nonempty (Φ' R)]

/-- **The fiber mass at the pair coefficient is the product of the two fiber masses**: at the
pair value `x = (ℓ, ℓ')`, the fiber mass of `τ` under `pairCoeff μ ν` is the fiber mass under `μ`
at `ℓ` times the fiber mass under `ν` at `ℓ'`. -/
theorem fiberMass_pairCoeff (μ : (replicateGraph G Φ).ProdFun)
    (ν : (replicateGraph G Φ').ProdFun) {R : V} (τ : G.Derivation R) (x : Φ R × Φ' R) :
    fiberMass (pairCoeff μ ν) τ x = fiberMass μ τ x.1 * fiberMass ν τ x.2 := by
  induction τ with
  | @node R p ch ih =>
    rw [fiberMass.eq_1, fiberMass.eq_1, fiberMass.eq_1, ← sum_valueTuple_pair_mul]
    refine Finset.sum_congr rfl fun cc _ => ?_
    simp_rw [ih, Finset.prod_mul_distrib]
    simp only [pairCoeff, fstState, sndState, fstProduction, sndProduction]
    ring

open Classical in
/-- **The pair cross collision sum is the sum of the products of the fiber masses**: for two
nonnegative tables `μ, ν` of the duplications by `Φ` and `Φ'`, summing over the derivations `τ`
of `G` from `R` the product of the fiber mass of `τ` under `μ` at `ℓ` and under `ν` at `ℓ'` gives
the pair cross collision sum at `(R, ℓ, ℓ')`. -/
theorem tsum_fiberMass_mul_eq_pairCrossSum {μ : (replicateGraph G Φ).ProdFun}
    {ν : (replicateGraph G Φ').ProdFun} (hμ : ∀ x e, 0 ≤ μ x e) (hν : ∀ x e, 0 ≤ ν x e)
    (R : V) (a : Φ R) (b : Φ' R) :
    ∑' τ : G.Derivation R,
        ENNReal.ofReal (fiberMass μ τ a) * ENNReal.ofReal (fiberMass ν τ b) =
      pairCrossSum μ ν ⟨R, (a, b)⟩ := by
  have hpc : ∀ x (e : (pairSkeleton G Φ Φ').Production x), 0 ≤ pairCoeff μ ν x e :=
    fun x e => mul_nonneg (hμ _ _) (hν _ _)
  rw [pairCrossSum, ← tsum_ofReal_prob_eq_treeTotal _ hpc]
  have hfib : ∀ u : (pairSkeleton G Φ Φ').Derivation ⟨R, (a, b)⟩,
      ENNReal.ofReal (u.prob (pairCoeff μ ν)) = ∑' τ : G.Derivation R,
        (if (eraseValues u : G.Derivation R) = τ then
          ENNReal.ofReal (u.prob (pairCoeff μ ν)) else 0) := by
    intro u
    rw [tsum_eq_single (eraseValues u : G.Derivation R)]
    · exact (if_pos rfl).symm
    · intro τ hτ
      exact if_neg fun h => hτ h.symm
  rw [tsum_congr hfib, ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_fiber_eq_fiberMass hpc, fiberMass_pairCoeff,
    ENNReal.ofReal_mul (fiberMass_nonneg hμ _ _)]

end CrossCollision

namespace Laps

namespace DecoratedSkeleton

open Skeleton ReplicatingDuplication ReplicatingAnnotation CrossCollision

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The decoration sum of a setting is the fiber mass of its decorated skeleton's rows. -/
theorem decorationMass_eq_fiberMass (σ : DecoratedSkeleton G) (P : G.ProdFun) {R : V}
    (τ : G.Derivation R) (v : σ.Label) :
    σ.decorationMass P τ v = fiberMass (σ.rows P) τ v := by
  induction τ generalizing v with
  | node p ch ih =>
    rw [decorationMass.eq_1, fiberMass.eq_1]
    exact Finset.sum_congr rfl fun c _ => congrArg _ (Finset.prod_congr rfl fun o _ => ih _ _ _)

/-- **The cross collision mass of two forced laws on the pair skeleton**: for a proper subcritical
law `P` and two settings `σ, σ'`, the cross collision mass `Σ_τ μ{τ} ν{τ}` of the two forced laws
from `s` is the sum over the start labels `v, v'` of the two start weights times the pair cross
collision sum of the two decorated skeletons' rows at `(s, v, v')`. -/
theorem crossCollisionMass_forcedLaw {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ σ' : DecoratedSkeleton G) (s : V) :
    Occupancy.crossCollisionMass (σ.forcedLaw P hPp s) (σ'.forcedLaw P hPp s) =
      ∑ v : σ.Label, ∑ v' : σ'.Label,
        ENNReal.ofReal (σ.startLaw s v) * ENNReal.ofReal (σ'.startLaw s v') *
          pairCrossSum (σ.rows P) (σ'.rows P) ⟨s, (v, v')⟩ := by
  rw [Occupancy.crossCollisionMass_eq]
  simp_rw [forcedLaw_singleton_eq_decorationMass hPp hPsub, decorationMass_eq_fiberMass,
    Finset.sum_mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Summable.tsum_finsetSum fun v' _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [← tsum_fiberMass_mul_eq_pairCrossSum (rows_nonneg hPp.1) (rows_nonneg hPp.1),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  ring

end DecoratedSkeleton

end Laps

end PricedGrammars
