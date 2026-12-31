/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.DerivationLaw.Moments.LowOrderPartitionSources
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance

/-!
# The partition source of order five at a constant singleton quantity

The partition source of order `k` at a row is the sum, over the set partitions of `k` points into
at least two blocks, of the row joint cumulants of the block quantities: a singleton block reads
`y`, a block of size `j ≥ 2` reads `U_j`. When `y` is constant on the productions of the rule and
the row sums to one, every joint cumulant with a singleton member vanishes, because a joint
cumulant of order at least two with a constant member is zero. At order five the set partitions
with no singleton block and at least two blocks are the ten partitions into a pair and a triple,
so `b₅ = 10·Cov_R(U₂, U₃)`.

## Main results

* `Skeleton.partitionSource_charge_five_of_prodSolvedCharge_const` — the
  accumulated-charge instance at every priced grammar on a skeleton: at a rule with
  equal solved charges through its productions, `b₅ = 10·Cov_R(U₂, U₃)` (the universal form, at
  every proper row assignment and so at the drawn rows of every cut pricing, is
  `Skeleton.partitionSourceOf_five_of_const`).

## Modeling decisions

* **Block quantities as arguments.** The universal form is stated for the algebraic
  `partitionSourceOf` at arbitrary `y` and `U`; it asks only that the row sums to one at `R` and
  that `y` is constant on the productions of `R`. Nothing is assumed of the skeleton there.
* **The priced-grammar reading.** It instantiates the universal form at `y = condStat f`,
  `U_j = offspringAggregate f j`; at a priced grammar the conditional mean
  of the accumulated charge is the solved charge through the production, so "the solved charges
  through the productions are equal" is the constancy hypothesis.
* **The ingredients are other modules' lemmas.** The vanishing of a joint cumulant with a constant
  member, for the partition logarithm of any set function into a commutative ring, is
  `SetPartition.logSum_insert_eq_zero_of_const` of `SetPartitionCumulants`; the shape of the
  singleton-free partitions of five points and the resulting order-five source at a constant
  singleton quantity are `LowOrderPartitionSources`'s
  (`Skeleton.exists_eq_pair_of_mem_blockSets_five`,
  `Skeleton.partitionSourceOf_five_of_const`); the vanishing share gaps at equal solved
  charges through the productions are
  `Skeleton.PricedGrammar.shareGap_eq_zero_of_prodSolvedCharge_const` of `PricedAccumulatedCharge`.
  This file assembles them into the priced-grammar reading.

## Scope

Order five only, and only at a rule where the singleton quantity `y` is constant on the
productions. At a rule where `y` varies the source of order five is not computed here, and whether
it has a share-gap form is not addressed. No separate cut-law reading is stated here (the
universal form applies to any proper row).

## Tags

cumulant, partition source, set partition, share gap
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open SetPartition

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

variable {G}

variable (G) [DecidableEq V]

/-- **The order-five source of the accumulated charge at equal solved charges through the
productions.** On a skeleton, at every priced grammar, at a rule whose solved charges
through its productions are all equal, the order-five source of the accumulated charge is
`10·Cov_R(U₂, U₃)` (every share gap vanishes there,
`PricedGrammar.shareGap_eq_zero_of_prodSolvedCharge_const`). -/
theorem partitionSource_charge_five_of_prodSolvedCharge_const
    (P : G.PricedGrammar) (R : V)
    (hw : ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) :
    P.partitionSource P.charge 5 R =
      10 * G.pricedCov P.output R (P.offspringAggregate P.charge 2 R)
        (P.offspringAggregate P.charge 3 R) := by
  have hy : G.condStat P.output P.output_isProperLaw P.charge = P.prodSolvedCharge :=
    P.condStat_charge_eq_prodSolvedCharge
  rw [PricedGrammar.partitionSource_eq, partitionSource_eq]
  exact G.partitionSourceOf_five_of_const P.output
    (G.condStat P.output P.output_isProperLaw P.charge)
    (G.offspringAggregate P.output P.output_isProperLaw P.charge) R
    (P.output_isProperLaw.2 R) (by rw [hy]; exact hw)

end Skeleton

end PricedGrammars
