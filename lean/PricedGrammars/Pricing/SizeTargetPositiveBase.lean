/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Pricing.SizeTargetParameter

/-!
# The parameter rule of the size-tilted reading at a strictly positive base

For a weight table `ω ≥ 0`, the parameter rule of `PricedGrammars.Pricing.SizeTargetParameter` reads
the sizes of positive weight, `{n | G.strataSum ω s n 1 ≠ 0}`: the expected size `n̄_ω(x)` is
strictly increasing below the radius of convergence unless that set has at most one element, and
tends to its least element as `x → 0`. When the table is strictly positive on every production,
every derivation from `s` has positive weight, so the sizes of positive weight are exactly the sizes
of the derivations from `s` (`Skeleton.attainableSizes`). This module records that equality and the
two clauses of the parameter rule it turns into statements about the attainable sizes.

## Main results

- `Skeleton.setOf_strataSum_ne_zero_eq_attainableSizes`: at a strictly positive table `P`
  (`G.IsPositiveLaw P`), `{n | G.strataSum P s n 1 ≠ 0} = G.attainableSizes s`.
- `Skeleton.strictMonoOn_sizeTiltExpectedSize_of_isPositiveLaw`: at a strictly positive table,
  `n̄_P` is strictly increasing on `(0, x_P)` unless every derivation from `s` has one size.
- `Skeleton.tendsto_sizeTiltExpectedSize_zero_of_isPositiveLaw`: at a strictly positive table,
  `n̄_P(x)` tends to the least size of a derivation from `s` as `x → 0⁺`.

## Modeling decisions

- The table `P : G.ProdFun` is any strictly positive assignment on the productions; it need not
  be proper, subcritical, or the pricing output of a charge and a share vector. The results only
  read it as a weight table for the size-tilted reading `G.sizeTiltRows P x`.
- "The sizes of the derivations from `s`" is `G.attainableSizes s`, the node counts of all
  derivations from `s`; "the least size" is its `sInf` (the junk value `0` when the set is
  empty), read in `ℝ≥0∞`.
- The interval below the radius of convergence is written out as
  `{x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall P s}`, the same set the general-table results of
  `PricedGrammars.Pricing.SizeTargetParameter` use.

## Scope

- Strict positivity of the table is assumed: at a table that vanishes on some production,
  derivations using it carry no weight, and the sizes of positive weight can be a proper subset of
  the attainable sizes; the general-table forms in `PricedGrammars.Pricing.SizeTargetParameter` then
  apply, and this module says nothing new there.
- No productivity or preconditioning hypothesis is carried; none is needed for
  these three statements. The other clauses of the parameter rule (derivative, finiteness,
  continuity, divergence at a finite radius of convergence) are the general-table theorems of
  `PricedGrammars.Pricing.SizeTargetParameter` and are not restated here.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **At a strictly positive table the sizes of positive weight are the attainable sizes**:
every derivation from `s` has positive weight, so a size carries a nonzero stratum sum exactly
when some derivation from `s` has that size. -/
theorem setOf_strataSum_ne_zero_eq_attainableSizes {P : G.ProdFun} (hPpos : G.IsPositiveLaw P)
    (s : V) : {n : ℕ | G.strataSum P s n 1 ≠ 0} = G.attainableSizes s := by
  ext n
  constructor
  · intro hn
    by_contra hna
    exact hn (strataSum_eq_zero_of_not_mem_attainableSizes P hna 1)
  · intro hn
    obtain ⟨τ, rfl⟩ := mem_attainableSizes.1 hn
    exact strataSum_nodeCount_ne_zero
      (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ)).ne'

/-- **At a strictly positive table the expected size is strictly increasing below the radius of
convergence** unless every derivation from `s` has one size. -/
theorem strictMonoOn_sizeTiltExpectedSize_of_isPositiveLaw {P : G.ProdFun}
    (hPpos : G.IsPositiveLaw P) {s : V} (hL : ¬ (G.attainableSizes s).Subsingleton) :
    StrictMonoOn (fun x : ℝ => G.sizeTiltExpectedSize P x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall P s} := by
  refine strictMonoOn_sizeTiltExpectedSize (fun T p => (hPpos T p).le) ?_
  rwa [setOf_strataSum_ne_zero_eq_attainableSizes hPpos s]

/-- **At a strictly positive table the expected size tends to the least attainable size** as the
parameter tends to `0` from above. -/
theorem tendsto_sizeTiltExpectedSize_zero_of_isPositiveLaw {P : G.ProdFun}
    (hPpos : G.IsPositiveLaw P) (s : V) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize P x s) (𝓝[>] (0 : ℝ))
      (𝓝 ((sInf (G.attainableSizes s) : ℕ) : ℝ≥0∞)) := by
  have h := tendsto_sizeTiltExpectedSize_zero (fun T p => (hPpos T p).le) s
  rwa [setOf_strataSum_ne_zero_eq_attainableSizes hPpos s] at h

end Skeleton

end PricedGrammars
