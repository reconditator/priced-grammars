/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw

/-!
# Counts on derivations, summed against the derivation law

Two facts about counting on the derivations from a start `s`. First, the lower integral of a
natural-number count `f` against the derivation law of proper subcritical rows `Q` is the sum
over the derivations of `P(τ)·f(τ)`: when the integral is finite, the real family
`τ ↦ P(τ)·f(τ)` has that integral as its sum. Second, on a skeleton, the number of nodes of a
derivation is the sum over the rules of the number of nodes labelled by each rule.

## Main results

* `Skeleton.hasSum_prob_mul_count` — for proper subcritical rows `Q` and a count `f` on
  the derivations from `s` with finite lower integral, `Σ_τ P(τ) f(τ)` sums to that integral.
* On a skeleton, `Σ_R N_R(τ) = |τ|` for every derivation
  (`Skeleton.sum_visitCount_eq_nodeCount`, proved in
  `PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`).

## Modeling decisions

* **Counts are natural numbers**, read in `ℝ≥0∞` inside the lower integral and in `ℝ` inside the
  sum; the probability of a derivation is `Derivation.prob`, the product of the rows over its
  applications. The derivations are countable and carry the discrete σ-algebra, so the lower
  integral is the sum over singletons, whose masses are the probabilities.
* **The size is `DerivationLaw.nodeCount`**, the number of nodes that apply a production;
  `Derivation.visitCount R` counts every node labelled `R`.

## Scope

The first result needs the rows proper and subcritical and the integral finite; it says nothing
about counts with infinite expectation.
## Tags

derivation, count, lower integral, expected count, visit count, size
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected count is the probability-weighted sum of the count.** For proper subcritical
rows `Q` and a count `f` on the derivations from `s` whose lower integral against the derivation
law is finite, the family `τ ↦ P(τ)·f(τ)` sums to that integral. -/
theorem hasSum_prob_mul_count {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (f : G.Derivation s → ℕ)
    (hf : ∫⁻ τ, (f τ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s ≠ ⊤) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (f τ : ℝ))
      (∫⁻ τ, (f τ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal := by
  rw [lintegral_countable'] at hf ⊢
  simp_rw [RootConditioning.derivationMeasure_singleton G hQ hsub] at hf ⊢
  have hfin : ∀ τ : G.Derivation s, (f τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ≠ ⊤ :=
    fun τ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq hfin]
  convert (ENNReal.summable_toReal hf).hasSum using 1
  funext τ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (EntropyLedger.prob_nonneg hQ τ),
    ENNReal.toReal_natCast, mul_comm]

end Skeleton

end PricedGrammars
