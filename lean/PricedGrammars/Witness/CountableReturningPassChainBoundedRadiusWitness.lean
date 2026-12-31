/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableReturningPassChainProductWitness
import PricedGrammars.Countable.RecursiveMarkovChainCriterion

/-!
# The bounded spectral radius of the returning pass chain's law is one

On the return chain `R_n → ⟨R_{n+1}⟩ | a | ⟨R_0⟩` at the law of
`PricedGrammars.Witness.CountableReturningPassChainProductWitness` (pass `(n+1)/(n+2)`, stop and
return `1/(2(n+2))` each), the bounded spectral radius of the mean matrix (the spectral radius on
bounded vectors, `CountableSkeleton.boundedSpectralRadius`) is one, like the local and the global
rate. So a product certificate at a law at which every rule can finish does not force the bounded
spectral radius below one on countably many rules either.

## Main results

* `CountableSkeleton.ReturningPassChainWitness.boundedSpectralRadius_harmonicLaw` — the bounded
  spectral radius of the law is one.
* `CountableSkeleton.ReturningPassChainWitness.not_forall_boundedSpectralRadius_lt_one` — on the
  return chain, a law at which every rule can finish and which has a product certificate need not
  have bounded spectral radius below one.

## Modeling decisions

* The radius is bounded above by one because the row sums of the mean matrix are at most one
  (`CountableSkeleton.rates_le_one_of_linftyNorm_le_one`), and below by the global rate, which is
  one (`CountableSkeleton.ReturningPassChainWitness.globalRate_harmonicLaw`), since every row
  growth rate is at most the bounded spectral radius.

## Scope

This module is a witness on one law and one skeleton with infinitely many rules; it adds the
bounded spectral radius to the rates of
`PricedGrammars.Witness.CountableReturningPassChainProductWitness` and claims nothing else.

## Tags

witness, countable skeleton, product certificate, bounded spectral radius, return chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReturningPassChainWitness

open EventChainWitness (returnChain)

/-- **The bounded spectral radius is one**: at most one since every row of the mean matrix sums to
at most one, at least one since the global rate is one. Here the law is `harmonicLaw` on the return
chain. -/
theorem boundedSpectralRadius_harmonicLaw :
    returnChain.boundedSpectralRadius harmonicLaw.rows = 1 := by
  have hn : (returnChain.meanMatrix harmonicLaw.rows).linftyNorm ≤ 1 := by
    refine iSup_le fun i => ?_
    have := isExcessive_one i
    simpa [NonnegKernel.smul_apply] using this
  refine le_antisymm (rates_le_one_of_linftyNorm_le_one hn).1 ?_
  rw [← globalRate_harmonicLaw 0, globalRate_eq, boundedSpectralRadius_eq]
  exact NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ _

/-- **The bounded-radius reading of the finite-rule statement fails**: on the return chain, a law at
which every rule can finish and which has a product certificate need not have bounded spectral
radius below one. -/
theorem not_forall_boundedSpectralRadius_lt_one :
    ¬ ∀ Q : returnChain.ProperLaw, (∀ R, 0 < returnChain.extinctionVector Q.rows R) →
      ∀ s, returnChain.IsProductCertificate Q.rows s →
        returnChain.boundedSpectralRadius Q.rows < 1 := fun h =>
  (boundedSpectralRadius_harmonicLaw).not_lt
    (h harmonicLaw extinctionVector_harmonicLaw_pos _ isProductCertificate_certVector)

end ReturningPassChainWitness

end CountableSkeleton

end PricedGrammars

end
