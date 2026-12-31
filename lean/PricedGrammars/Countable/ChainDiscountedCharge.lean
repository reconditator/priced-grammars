/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton

/-!
# The discounted expected charge on a chain

On a chain grammar the discounted expected charge at a level is a sum over the levels below it. Each
term is the product of the means passed on the way down, times the charge per node there, discounted
once per level.

## Main results

* `CountableSkeleton.chain_discountedExpectedCharge_apply` — the sum over the levels.

## Modeling decisions

* The chain is `CountableSkeleton.chain`, the mean number of references at a level is
  `CountableSkeleton.chainMean`, and `s` is the share scale the charge is discounted by.

## Scope

* No hypothesis is made on the rows, the charge or `s`; values lie in `[0, ∞]`.

## Tags

chain grammar, discounted expected charge, mean products
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type*} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}

/-- **The discounted expected charge on a chain**: at level `n` it is the sum over `j` of
`s^{-(j+1)}` times the product of the means at the levels `n, …, n + j - 1`, times the charge per
node at level `n + j`. -/
theorem chain_discountedExpectedCharge_apply (γ : ∀ n, P n → ℝ≥0) (Q : ∀ n, P n → ℝ≥0∞)
    (s : ℝ≥0∞) (n : ℕ) :
    (chain P k).discountedExpectedCharge γ Q s n =
      ∑' j, s⁻¹ ^ (j + 1) * ((∏ i ∈ Finset.range j, chainMean k Q (n + i)) *
        (chain P k).chargePerNode γ Q (n + j)) := by
  simp only [discountedExpectedCharge_apply, chain_meanMatrix_pow_smul_apply]

end CountableSkeleton

end PricedGrammars
