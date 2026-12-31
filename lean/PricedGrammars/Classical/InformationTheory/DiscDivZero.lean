/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing

/-!
# The divergence of two countable tables vanishes exactly on the diagonal

The divergence `InformationTheory.discDiv μ ν` of two `[0, ∞]`-valued tables on a countable
carrier sums the nonnegative integrand `a·ln(a/b) − a + b`; for two probability vectors it is
their relative entropy. Each term vanishes exactly when its two entries agree, so the divergence
of two tables with finite entries is zero exactly when the tables are equal. No normalisation and
no summability is needed: the statement is pointwise.

## Main results

* `InformationTheory.discDiv_eq_zero_iff` — for tables with finite entries,
  `discDiv μ ν = 0 ↔ μ = ν`.

## Modeling decisions

* The tables enter the integrand through `ENNReal.toReal`, so an entry `⊤` would be read as `0`;
  the statement therefore assumes every entry finite, which every probability vector satisfies.

## Scope

Only the vanishing criterion is stated; no quantitative lower bound (Pinsker-type) and nothing
about tables with infinite entries is claimed here.

## Tags

relative entropy, Kullback–Leibler divergence, Gibbs inequality, countable carrier
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace InformationTheory

variable {ι : Type*}

/-- **The divergence of two tables with finite entries vanishes exactly when they are equal.** -/
theorem discDiv_eq_zero_iff {μ ν : ι → ℝ≥0∞} (hμ : ∀ i, μ i ≠ ⊤) (hν : ∀ i, ν i ≠ ⊤) :
    discDiv μ ν = 0 ↔ μ = ν := by
  rw [discDiv, ENNReal.tsum_eq_zero, funext_iff]
  refine forall_congr' fun i => ?_
  rw [klTerm_eq_zero_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_eq_toReal_iff' (hμ i) (hν i)]

end InformationTheory

end
