/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.ChargeCensus

/-!
# At a subcritical law the expected generation census of a derivation is a power of the mean matrix

Read the derivation law of proper rows `Q` from a rule `R` as a multitype branching process: a
node labelled `T` is expanded by a production `p` drawn from the row `Q(T, ·)` and gets
`G.mult T p U` children labelled `U`. The nodes at depth `k` of a derivation, counted by label,
form its generation-`k` census `DerivationLaw.derivCensus τ k`. This module states that, when the
mean matrix `M_Q(T, U) = Σ_p Q(T, p)·c_p(U)` has spectral radius below one, the expected number
of nodes labelled `S` at depth `k` below the root `R` is the entry `(M_Q^k)(R, S)`, written in
`ℝ≥0∞` as `ENNReal.ofReal` of that real entry (so it is finite).

## Main results

* `Skeleton.lintegral_derivCensus_eq_ofReal` — for proper rows `Q` whose mean matrix has spectral
  radius below one, every depth `k` and every pair of rules `R`, `S`: the lower integral of the
  generation-`k` census at `S` against the derivation law from `R` is `ofReal ((M_Q^k)(R, S))`.
  The case `k = 0` reads `M_Q^0 = 1` (the root alone).
* `Skeleton.lintegral_derivCensus_one_eq_ofReal` — the case `k = 1`, under the same hypotheses:
  the expected number of children labelled `S` of the root `R` is the mean-matrix entry
  `M_Q(R, S)`.

## Modeling decisions

* **The law is given by its rows.** `Q` is any proper row assignment (a pricing output among
  others), and the law is `Skeleton.derivationMeasure Q hQ R`, the law of complete derivations
  from `R` whose probability is the product of the rows along the derivation. Nothing here builds
  or changes a row. At a priced grammar `P` the law is `P.derivationMeasure R`, the rows are
  `P.output`, and the mean matrix is `P.meanMat`, which is `G.meanMatrix P.output` by definition.
* **Expectations in `ℝ≥0∞`.** The census is a natural number read in `ℝ≥0∞`, the expectation is a
  lower integral, and the identity with the real matrix entry goes through `ENNReal.ofReal`, the
  entries of `M_Q^k` being nonnegative.
* **The census moment.** `DerivationLaw.derivMoment` is the same expectation written as a sum over
  derivations of the derivation mass times the census; the lower integral equals it because the
  derivations are countable and carry the discrete σ-algebra.

## Scope

The result needs the rows proper and the spectral radius of the mean matrix below one; it carries
no hypothesis on the skeleton. At a priced grammar the spectral-radius hypothesis is the theorem
`Skeleton.PricedGrammar.isSubcriticalLaw_output`. The module is about first moments only: no
variance or higher moment of the census is stated here.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected generation census.** For proper rows `Q` whose mean matrix `M_Q` has spectral
radius below one, the expected number of nodes labelled `S` at depth `k` of a derivation drawn
from `R` is `(M_Q^k)(R, S)`, finite. -/
theorem lintegral_derivCensus_eq_ofReal {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (k : ℕ) (R S : V) :
    ∫⁻ τ, (derivCensus τ k S : ℝ≥0∞) ∂G.derivationMeasure Q hQ R =
      ENNReal.ofReal ((G.meanMatrix Q ^ k) R S) := by
  have h : IsSubcritical (G.rowsLaw Q hQ) :=
    isSubcritical_ofAssignment hQ.1 hQ.2 hsub
  rw [G.derivationMeasure_of_isSubcritical Q hQ R h, PMF.lintegral_toMeasure, PMF.expect_def]
  have hm : ∑' τ : G.Derivation R, derivPMF (G.rowsLaw Q hQ) h R τ * (derivCensus τ k S : ℝ≥0∞)
      = derivMoment (G.rowsLaw Q hQ) k R S :=
    tsum_congr fun τ => by rw [derivPMF_apply]
  rw [hm, derivMoment_eq _ h, SubcriticalCertificate.lawMeanMatrix_pow_apply,
    ← meanMatrix_prodProb_rowsLaw hQ, SubcriticalCertificate.meanMatrix_pow_apply,
    ENNReal.ofReal_coe_nnreal]

/-- **One generation.** For proper rows `Q` whose mean matrix `M_Q` has spectral radius below
one, the expected number of children labelled `S` of the root of a derivation drawn from `R` is
the mean-matrix entry `M_Q(R, S)`. -/
theorem lintegral_derivCensus_one_eq_ofReal {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R S : V) :
    ∫⁻ τ, (derivCensus τ 1 S : ℝ≥0∞) ∂G.derivationMeasure Q hQ R =
      ENNReal.ofReal (G.meanMatrix Q R S) := by
  rw [lintegral_derivCensus_eq_ofReal hQ hsub, pow_one]

end Skeleton

end PricedGrammars
