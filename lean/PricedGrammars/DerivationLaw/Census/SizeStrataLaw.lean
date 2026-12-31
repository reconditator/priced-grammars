/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount

/-!
# The size of a derivation: the exact count as a stratum sum

For a rule `R` and a size `n`, two numbers describe the derivations from `R` with `n` nodes: how
many there are, and how much mass the derivation law of rows `P` gives them. Both are read off the
stratum sum `S^R_n(β) = Σ_{|τ| = n} P(τ)^β`: the count is its value at order `0` (proved here at
every rows), the mass its value at order `1` (proved in `CensusPressure` at proper subcritical
rows). This module proves the first reading. The root split of the stratum sums, at every real
order, is `SelfLoopCensus.strataSum_root_split`.

## Main results

* `Skeleton.exactCount_eq_strataSum_zero` — at every rows, the exact count of the
  derivations of size `n` from `R` is the order-`0` stratum sum.

Stated elsewhere, not here: at proper subcritical rows the mass of size `n` is the order-`1`
stratum sum (`SizeEquipartition.derivationMeasure_nodeCount_eq`, in `CensusPressure`) and the
masses of all sizes sum to one (`Skeleton.tsum_derivationMeasure_nodeCount_eq_one`, in
`PricedAccumulatedCharge`); at every order `β ≥ 0` the stratum sums are finite
(`Skeleton.strataSum_ne_top_of_nonneg`, in `StratumRecursion`).

## Modeling decisions

* **Rows, not edits.** The rows `P` are any assignment. Nothing
  here forms or changes a law: the derivation law is the one the rows determine, and it is only
  measured.
* **Values in `[0, ∞]`.** The count and the stratum sums are read in `ℝ≥0∞`.
* **Size** is the node count of a derivation; the recursion is stated over the size profiles of a
  production's offspring, maps from the reference index `Σ_T Fin (c_p(T))` to `ℕ` adding up to `n −
  1`.

## Scope

* The theorem uses no properness, subcriticality, productivity or start rule.
* The size-zero stratum at a rule is empty
  (`Skeleton.strataSum_zero`).
* No closed form of the stratum sums is claimed.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **Counts are stratum sums at order zero.** At any rows `P`, for every rule `R` and size `n`, the
number of derivations of size `n` from `R` is the order-`0` stratum sum. -/
theorem exactCount_eq_strataSum_zero (P : G.ProdFun) (R : V) (n : ℕ) :
    (DerivationSizeCount.exactCount G R n : ℝ≥0∞) = G.strataSum P R n 0 := by
  rw [← DerivationSizeCount.census_eq_exactCount G P R n, census_eq]

end Skeleton

end PricedGrammars
