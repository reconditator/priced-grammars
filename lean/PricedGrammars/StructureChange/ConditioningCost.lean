/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.Probability.RejectionSampling
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Classical.InformationTheory.ConditioningDivergence
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedRejectionLaw

/-!
# The cost of conditioning on acceptance

Let `G` be an admissible grammar priced at a share vector, and `𝒜` a tree automaton whose
constraint is not refused, so a derivation from the start is accepted with probability
`P(A) > 0`. Conditioning the derivation law on acceptance carries `−ln P(A)` of information, in
the sense of relative entropy, and paying for it by rejection — drawing derivations independently
until one is accepted — costs `1/P(A)` draws on average, the exponential of that information.

## Main results

* `Skeleton.TreeAutomaton.discreteRelEntropy_cond_isAcceptedBy` — the relative entropy of
  the derivation law conditioned on acceptance, from the derivation law, is `−ln P(A)`, with
  `P(A) > 0`.
* `Skeleton.TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy` — the expected number
  of independent draws to the first accepted derivation is `P(A)⁻¹`, and `P(A)⁻¹` is the
  exponential of that relative entropy.

## Modeling decisions

* **Pricing coordinates.** The base law is the pricing output `G.chart γ m` at an admissible
  charge `γ` (any family) and a share vector `m`, read on the derivations from the start as its
  derivation measure; the conditional law is `ProbabilityTheory.cond` of that measure on
  acceptance. Rejection reads draws and discards them; no row is edited.
* **Divergence and counts.** The relative entropy is `InformationTheory.discreteRelEntropy`, in
  `[0, ∞]`; the expected number of draws is a lower integral in `[0, ∞]` against the product of
  independent copies of the derivation law. Real quantities are carried to `[0, ∞]` by
  `ENNReal.ofReal`.

## Scope

* The laws treated are the pricing outputs of an admissible grammar at share vectors; the
  hypothesis that the constraint is not refused cannot be dropped, since at `P(A) = 0` the
  conditional law is the zero measure and the identities fail.
* The identities are exact and concern one constraint; no bound on `P(A)` itself is claimed.

## Tags

rejection sampling, tree automaton, conditional law, relative entropy
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]
  [Nonempty Q]

/-- **Conditioning on acceptance carries `−ln P(A)`.** Let `G` be admissible at the charge `γ`,
priced at the share vector `m`, and let the constraint of `𝒜` not be refused. The acceptance
probability `P(A)` is positive, and the relative entropy of the derivation law conditioned on
acceptance, from the derivation law, is `−ln P(A)`. -/
theorem discreteRelEntropy_cond_isAcceptedBy (G : Skeleton V) (s : V)
    (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ} ∧
      InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 𝒜.IsAcceptedBy τ})
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal
          (-Real.log (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ}).toReal) := by
  obtain ⟨hP, hpos, -⟩ := rejection_law_theory G s 𝒜 γ m hadm hm hrefuse
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  exact ⟨hP, hpos, InformationTheory.discreteRelEntropy_cond _ hpos⟩

/-- **The rejection cost is the exponential of the information.** The expected number of independent
draws of derivations to the first accepted one is `P(A)⁻¹`, and `P(A)⁻¹` is the exponential of the
relative entropy of the derivation law conditioned on acceptance, from the derivation law. Here `G`
is admissible with start `s` at the charge `γ`, the derivation law is that of its pricing output at
`γ` and a share vector `m`, the constraint of the tree automaton `𝒜` is not refused at `s`, and
`P(A)` is the probability of acceptance. -/
theorem rejection_cost_eq_exp_discreteRelEntropy (G : Skeleton V) (s : V)
    (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit {τ | 𝒜.IsAcceptedBy τ} ω : ℝ≥0∞) + 1)
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ})⁻¹ ∧
      (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ})⁻¹ =
        ENNReal.ofReal (Real.exp (InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 𝒜.IsAcceptedBy τ})
          (G.derivationMeasure (G.chart γ m) hP s)).toReal) := by
  obtain ⟨hP, hpos, -, -, hint, -⟩ := rejection_law_theory G s 𝒜 γ m hadm hm hrefuse
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  exact ⟨hP, hint, InformationTheory.inv_measure_eq_ofReal_exp_discreteRelEntropy_cond _ hpos⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
