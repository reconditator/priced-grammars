/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization

/-!
# The global rate against the local rate and the block rate

For a row function `Q` on a countable skeleton (any rows; a law or not) and a rule `o`, split every
path of the mean matrix `M_Q` from `o` at its last visit to `o`: the generation means from `o` are
the convolution of the return series at `o` with the block series at `o` (the mean numbers of
nodes below an `o`-node reached without passing through `o` again). As power series with
coefficients in `[0, ∞]`, `Σ_n (M_Q^n 𝟙)(o) zⁿ = bg_o(z) / (1 − frm_o(z))`
(`NonnegKernel.rowSumSeries_eq_renewalSeries_mul` at `G.meanMatrix Q`). This module reads the
consequences on the rates of the law: the global rate at `o` is at least the local rate and the
block growth rate at `o`, and equal to the larger of the two when the block means at `o` are
finite; the global rate is attained exactly when `frm_o(1/ρ_glob) < 1` and `bg_o(1/ρ_glob) < ∞`;
the expected size from `o` is finite exactly when `frm_o(1) < 1` and `bg_o(1) < ∞`. At an
irreducible mean matrix the global rate, its attainment and the finiteness of the expected size
are the same at every rule; the block growth rate is read at one rule.

## Main results

* `CountableSkeleton.expectedSize_eq` — the expected size from `o` is
  `(1 − frm_o)⁻¹ · bg_o(1)` (truncated subtraction); any rows.
* `CountableSkeleton.max_localRate_blockGrowthRate_le_globalRate` — any rows.
* `CountableSkeleton.globalRate_eq_max` — any rows, every block mean at `o` finite;
  `CountableSkeleton.globalRate_eq_max_of_pow_smul_ne_top` — every generation mean from `o`
  finite.
* `CountableSkeleton.isGlobalRateAttained_iff_lt_one_and_ne_top` — any rows, at every rate.
* `CountableSkeleton.expectedSize_ne_top_iff` — any rows.
* At an irreducible mean matrix: `CountableSkeleton.expectedSize_ne_top_iff_of_isIrreducible`,
  `CountableSkeleton.isGlobalRateAttained_iff_of_isIrreducible`,
  `CountableSkeleton.globalRate_eq_max_of_isIrreducible` (every generation mean from one rule
  finite: the global rate at every rule is the larger of the local rate and the block growth rate
  at any rule).

## Modeling decisions

* The rates are `CountableSkeleton.globalRate`, `CountableSkeleton.localRate`,
  `CountableSkeleton.blockGrowthRate`, `CountableSkeleton.IsGlobalRateAttained`, read at a row
  function `Q`; the series `frm_o(z)` and `bg_o(z)` are the first-return series and the taboo
  row-sum series of the mean matrix, `frm_o(1)` is `CountableSkeleton.firstReturnMass`, and the
  expected size is `CountableSkeleton.expectedSize`.
* Every statement is the kernel statement of
  `PricedGrammars/Classical/NonnegKernel/LastVisitFactorization.lean` at the mean matrix; nothing
  about the rows is used, so no law, positivity, preconditioning or bound on the number of
  references per production is assumed.
* The attainment criterion is stated at every rate in `[0, ∞]`; at rate `∞` both sides hold
  (attainment is the finiteness of the row-sum series at radius `0`).

## Scope

* `ρ_glob(o) = max(ρ_loc(o), ρ_blk(o))` is proved under finite block means at `o`. For a kernel
  it fails without them: `Counterexample.LastVisitFactorization.rowGrowthRate_ne_max` has a
  block mean infinite at one depth only, a finite block rate, and every later row sum infinite.
  A witness grammar with three rules, one of them with countably many productions, and a strictly
  positive law on a productive skeleton is
  `CountableSkeleton.InfiniteBlockMeanWitness.globalRate_ne_max`.
* No value of either rate is computed here.

## Tags

countable skeleton, global rate, local rate, block growth rate, last exit, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected size from `o` factors at its last visit to `o`**: it is
`(1 − frm_o)⁻¹ · bg_o(1)`, with the truncated subtraction of `[0, ∞]`. -/
theorem expectedSize_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.expectedSize Q o =
      (1 - G.firstReturnMass Q o)⁻¹ * evalENNReal ((G.meanMatrix Q).tabooRowSumSeries o) 1 := by
  rw [expectedSize, NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries,
    NonnegKernel.evalENNReal_rowSumSeries, firstReturnMass]

/-- **The global rate is at least the local rate and the block growth rate**, for any rows. -/
theorem max_localRate_blockGrowthRate_le_globalRate (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    max (G.localRate Q o) (G.blockGrowthRate Q o) ≤ G.globalRate Q o :=
  NonnegKernel.max_le_rowGrowthRate _ o

/-- **The global rate is the larger of the local rate and the block growth rate**, for any rows
whose block means at `o` are finite. -/
theorem globalRate_eq_max (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V)
    (hB : ∀ m, coeff m ((G.meanMatrix Q).tabooRowSumSeries o) ≠ ⊤) :
    G.globalRate Q o = max (G.localRate Q o) (G.blockGrowthRate Q o) :=
  NonnegKernel.rowGrowthRate_eq_max _ o hB

/-- The global rate is the larger of the local rate and the block growth rate at `o` when every
generation mean from `o` is finite. -/
theorem globalRate_eq_max_of_pow_smul_ne_top (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    (h : ∀ n, (G.meanMatrix Q ^ n • (1 : V → ℝ≥0∞)) o ≠ ⊤) :
    G.globalRate Q o = max (G.localRate Q o) (G.blockGrowthRate Q o) :=
  NonnegKernel.rowGrowthRate_eq_max_of_pow_smul_ne_top _ h

/-- **The global rate is attained at `o` iff `frm_o(1/ρ_glob) < 1` and `bg_o(1/ρ_glob) < ∞`**,
`ρ_glob` the global rate at `o`, for any rows, at every rate. -/
theorem isGlobalRateAttained_iff_lt_one_and_ne_top (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.IsGlobalRateAttained Q o ↔
      evalENNReal ((G.meanMatrix Q).firstReturnSeries o) (G.globalRate Q o)⁻¹ < 1 ∧
        evalENNReal ((G.meanMatrix Q).tabooRowSumSeries o) (G.globalRate Q o)⁻¹ ≠ ⊤ :=
  NonnegKernel.isRowGrowthRateAttained_iff_lt_one_and_ne_top _ o

/-- **The expected size from `o` is finite iff `frm_o(1) < 1` and `bg_o(1) < ∞`**, for any
rows. -/
theorem expectedSize_ne_top_iff (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.expectedSize Q o ≠ ⊤ ↔
      G.firstReturnMass Q o < 1 ∧ evalENNReal ((G.meanMatrix Q).tabooRowSumSeries o) 1 ≠ ⊤ :=
  NonnegKernel.potential_one_ne_top_iff _ o

/-- At an irreducible mean matrix, **finite expected size is the same at every rule**. -/
theorem expectedSize_ne_top_iff_of_isIrreducible {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) (i j : V) :
    G.expectedSize Q i ≠ ⊤ ↔ G.expectedSize Q j ≠ ⊤ :=
  hK.potential_one_ne_top_iff i j

/-- At an irreducible mean matrix, **attainment of the global rate is the same at every rule**. -/
theorem isGlobalRateAttained_iff_of_isIrreducible {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) (i j : V) :
    G.IsGlobalRateAttained Q i ↔ G.IsGlobalRateAttained Q j :=
  hK.isRowGrowthRateAttained_iff i j

/-- At an irreducible mean matrix whose generation means from one rule `o` are finite, **the
global rate at every rule is the larger of the local rate and the block growth rate at any
rule**. -/
theorem globalRate_eq_max_of_isIrreducible {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) {o : V}
    (h : ∀ n, (G.meanMatrix Q ^ n • (1 : V → ℝ≥0∞)) o ≠ ⊤) (i j : V) :
    G.globalRate Q i = max (G.localRate Q j) (G.blockGrowthRate Q j) :=
  hK.rowGrowthRate_eq_max h i j

end CountableSkeleton

end PricedGrammars
