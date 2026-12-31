/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.Escort
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.CriticalOrder
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
import PricedGrammars.Countable.FiniteSkeletonMasses

/-!
# A finite skeleton as a countable skeleton: the census objects

For a finite skeleton and real rows `Q ≥ 0`, the size-graded sums of powered
derivation probabilities, their growth rates and the orders at which they are finite are those of
the countable skeleton (`Skeleton.toCountableSkeleton`) under the rows read in `[0, ∞]`: the
stratum sums, the census, the pressure, the census growth, the powered sums, the critical order,
the discovery exponent and the counting function.

## Main results

* `Skeleton.strataSum_toCountableSkeleton`, `Skeleton.census_toCountableSkeleton`,
  `Skeleton.pressure_toCountableSkeleton`, `Skeleton.censusGrowth_toCountableSkeleton` — the
  stratum sums and their growth rates are carried; rows `Q ≥ 0`.
* `Skeleton.poweredSum_toCountableSkeleton`, `Skeleton.criticalOrder_toCountableSkeleton`,
  `Skeleton.discoveryExponent_toCountableSkeleton` — the powered sums and the two orders read from
  them are carried; rows `Q ≥ 0`.
* `Skeleton.countingFunction_toCountableSkeleton` — the counting function is carried; rows
  `Q ≥ 0`.
* `Skeleton.poweredSum_productionLaw_toCountableSkeleton`,
  `Skeleton.criticalOrder_productionLaw_toCountableSkeleton` —
  the same for the production masses of a
  finite law: the countable powered sum is `GradedMass.derivMass` and the countable critical order
  is `DerivationLaw.criticalOrder`; any finite law.

## Modeling decisions

* **Rows read in `[0, ∞]`.** Real rows enter by `ENNReal.ofReal`, and the finite probability of a
  derivation, nonnegative at nonnegative rows, is read the same way; the counting function reads
  the countable mass back in `ℝ` by `ENNReal.toReal`, which returns the finite probability.
* **Size.** The size of a derivation is its number of nodes on both sides
  (`Skeleton.nodeCount_toCountable`).
* **Two critical orders.** The finite library has a critical order of rows
  (`Skeleton.criticalOrder`) and one of a finite law (`DerivationLaw.criticalOrder`), joined at a
  proper law by `BatchCollision.criticalOrder_eq_criticalOrder_rowsLaw`; the countable critical
  order is defined as the first and is joined to each.

## Scope

* Only the objects are joined. The finite theorems on them (convexity and finiteness of the
  pressure, the relations between the growth rates) and the countable bounds stand on their own
  proofs; this module replaces neither.

## Tags

countable skeleton, finite skeleton, census, pressure, powered sum, critical order, discovery
exponent, counting function
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Strata and their growth -/

/-- **The stratum sums are carried**: at rows `Q ≥ 0`, the countable stratum sum of the rows read
in `[0, ∞]` is the finite stratum sum. -/
theorem strataSum_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (s : V) (n : ℕ) (β : ℝ) :
    (G.toCountableSkeleton).strataSum (fun R p => ENNReal.ofReal (Q R p)) s n β =
      G.strataSum Q s n β := by
  rw [CountableSkeleton.strataSum, strataSum_eq, ← tsum_toCountable]
  exact tsum_congr fun τ => by rw [nodeCount_toCountable, derivMass_toCountable hQ]

/-- **The census is carried**: at rows `Q ≥ 0`, the countable census is the finite census. -/
theorem census_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (s : V) (n : ℕ) :
    (G.toCountableSkeleton).census (fun R p => ENNReal.ofReal (Q R p)) s n =
      G.census Q s n :=
  strataSum_toCountableSkeleton hQ s n 0

/-- **The pressure is carried**: at rows `Q ≥ 0`, the countable pressure is the finite
pressure. -/
theorem pressure_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (s : V) (β : ℝ) :
    (G.toCountableSkeleton).pressure (fun R p => ENNReal.ofReal (Q R p)) s β =
      G.pressure Q s β := by
  rw [CountableSkeleton.pressure, pressure_eq]
  exact congrArg _ (funext fun n => strataSum_toCountableSkeleton hQ s n β)

/-- **The census growth is carried**: at rows `Q ≥ 0`, the countable census growth is the finite
census growth. -/
theorem censusGrowth_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s : V) :
    (G.toCountableSkeleton).censusGrowth (fun R p => ENNReal.ofReal (Q R p)) s =
      G.censusGrowth Q s :=
  pressure_toCountableSkeleton hQ s 0

/-! ### Powered sums and the orders read from them -/

/-- **The powered sums are carried**: at rows `Q ≥ 0`, the countable powered sum of the rows read
in `[0, ∞]` is the finite powered sum. -/
theorem poweredSum_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) (s : V) :
    (G.toCountableSkeleton).poweredSum (fun R p => ENNReal.ofReal (Q R p)) β s =
      G.poweredSum Q β s := by
  rw [CountableSkeleton.poweredSum, poweredSum_eq, ← tsum_toCountable]
  exact tsum_congr fun τ => by rw [derivMass_toCountable hQ]

/-- **The critical order is carried**: at rows `Q ≥ 0`, the countable critical order is the
finite critical order of the rows. -/
theorem criticalOrder_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s : V) :
    (G.toCountableSkeleton).criticalOrder (fun R p => ENNReal.ofReal (Q R p)) s =
      G.criticalOrder Q s := by
  rw [CountableSkeleton.criticalOrder, criticalOrder_eq]
  simp_rw [poweredSum_toCountableSkeleton hQ]

/-- **The discovery exponent is carried**: at rows `Q ≥ 0`, the countable discovery exponent is
the finite discovery exponent. -/
theorem discoveryExponent_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s : V) :
    (G.toCountableSkeleton).discoveryExponent (fun R p => ENNReal.ofReal (Q R p)) s =
      G.discoveryExponent Q s := by
  rw [CountableSkeleton.discoveryExponent, discoveryExponent_eq]
  simp_rw [poweredSum_toCountableSkeleton hQ]

/-- **The powered sums of a finite law are carried**: the countable powered sum of the production
masses of a finite law `L` is the total powered mass `GradedMass.derivMass`. -/
theorem poweredSum_productionLaw_toCountableSkeleton (L : DerivationLaw.ProperLaw G)
    (β : ℝ) (R : V) :
    (G.toCountableSkeleton).poweredSum (fun R p => L.productionLaw R p) β R =
      GradedMass.derivMass L β R := by
  rw [CountableSkeleton.poweredSum, GradedMass.derivMass, ← tsum_toCountable]
  exact tsum_congr fun τ => by rw [derivMass_productionLaw_toCountable L]

/-- **The critical order of a finite law is carried**: the countable critical order of the
production masses of a finite law `L` is the critical order of `L`. -/
theorem criticalOrder_productionLaw_toCountableSkeleton
    (L : DerivationLaw.ProperLaw G) (R : V) :
    (G.toCountableSkeleton).criticalOrder (fun R p => L.productionLaw R p) R =
      DerivationLaw.criticalOrder L R := by
  rw [CountableSkeleton.criticalOrder, DerivationLaw.criticalOrder]
  simp_rw [poweredSum_productionLaw_toCountableSkeleton L]

/-! ### The counting function -/

/-- **The counting function is carried**: at rows `Q ≥ 0`, the countable counting function of the
rows read in `[0, ∞]` is the finite counting function. -/
theorem countingFunction_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s : V) (x : ℝ) :
    (G.toCountableSkeleton).countingFunction (fun R p => ENNReal.ofReal (Q R p)) s x =
      G.countingFunction Q s x := by
  rw [CountableSkeleton.countingFunction, countingFunction_eq, ProbabilityTheory.Occupancy.nu,
    ProbabilityTheory.Occupancy.nu]
  have hset : ProbabilityTheory.Occupancy.heavySet (fun τ : G.Derivation s => τ.prob Q) x =
      G.toCountableDerivation s ⁻¹' ProbabilityTheory.Occupancy.heavySet
        (fun τ => ((G.toCountableSkeleton).derivMass
          (fun R p => ENNReal.ofReal (Q R p)) τ).toReal) x := by
    ext τ
    simp only [ProbabilityTheory.Occupancy.heavySet, Set.mem_ofPred_eq, Set.mem_preimage,
      toCountableDerivation_apply, derivMass_toCountable hQ,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ τ)]
  rw [hset, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _)
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end Skeleton

end PricedGrammars

end
