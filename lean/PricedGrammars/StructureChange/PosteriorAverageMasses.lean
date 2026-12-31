/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.PosteriorForest
import PricedGrammars.DerivationLaw.BranchingProcess.MixtureSiblingDependence

/-!
# The arithmetic average of two posteriors has the masses of no proper rows

Let two admissible pricings of `G` be conditioned on the accepted set of a constraint automaton,
and read their posteriors on the constrained grammar `G_𝒜`. When the posterior rows differ below
two distinct sibling references of one production of a rule reachable in `G_𝒜`, a strict convex
combination of the two posterior laws is the law of no proper rows on `G_𝒜`. "The law of proper
rows" is read by the masses of the derivations, so the rows may be subcritical, critical or
supercritical.

## Main results

* `Skeleton.TreeAutomaton.posteriorAverage_not_singleton_eq_prob` — two admissible pricings at share
  vectors, an automaton with a nonempty accepted set, posterior rows that differ below two distinct
  references of a production of a reachable rule: at every proper rows on `G_𝒜` some derivation has
  a mass under the average other than its mass under the rows.

## Modeling decisions

* The accepted set, the constrained grammar, its start and the posterior rows are given as in the
  module `PricedGrammars.StructureChange.PosteriorForest`; the average is the measure
  `ofReal λ • μ₁ + ofReal (1 − λ) • μ₂` on the derivations of `G_𝒜` from its start.
* Proper rows `Q'` have a measure `μ` as their law when `μ {t} = ENNReal.ofReal (t.prob Q')` at
  every derivation `t`.

## Scope

The hypothesis that the posterior rows differ below two sibling references is not removed here, and
averages of more than two posteriors are not treated.

## Tags

posterior, arithmetic average, constrained grammar, sibling mutual information
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

/-- **The arithmetic average of two posteriors has the masses of no proper rows.** At two admissible
pricings of `G` and an automaton whose accepted set is a nonempty `O`: the two posterior rows on the
preconditioned constrained grammar `G_𝒜` are proper, and when they differ below two distinct sibling
references of one production of a rule reachable in `G_𝒜`, no proper rows on `G_𝒜`, subcritical or
not, give every derivation its mass under a strict convex combination of the two posterior laws.
Here `m₁` and `m₂` are share vectors. -/
theorem posteriorAverage_not_singleton_eq_prob {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ₁ m₁ γ₂ m₂ : G.ProdFun)
    (hadm₁ : G.IsAdmissibleGrammar s γ₁) (hm₁ : G.IsShareVector m₁)
    (hadm₂ : G.IsAdmissibleGrammar s γ₂) (hm₂ : G.IsShareVector m₂) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) {O : Set (G.Derivation s)}
    (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    ∃ (h₁ : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsProperLaw
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁)))
      (h₂ : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsProperLaw
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂ m₂))),
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R₀ ∈ (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).reachSet
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      ∀ (p : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Production R₀)
        (i j : Σ S,
          Fin ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).mult R₀ p
              S)),
        i ≠ j →
        (∃ R ∈ (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).reachSet
            i.1,
          ∃ q : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).Production R,
            𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁
                m₁) R q ≠
              𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂
                  m₂) R q) →
        (∃ R ∈ (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).reachSet
            j.1,
          ∃ q : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).Production R,
            𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁
                m₁) R q ≠
              𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂
                  m₂) R q) →
        ∀ Q' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsProperLaw Q' →
          ¬ ∀ t : (𝒜.constrainedGrammar s
                (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
            (ENNReal.ofReal lam •
                (𝒜.constrainedGrammar s
                  (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).derivationMeasure
                  (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
                    (G.chart γ₁ m₁)) h₁
                  (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) +
              ENNReal.ofReal (1 - lam) •
                (𝒜.constrainedGrammar s
                  (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).derivationMeasure
                  (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
                    (G.chart γ₂ m₂)) h₂
                  (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) {t} =
              ENNReal.ofReal (t.prob Q') := by
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  have hd₁ := isDrawnRows_conditionalRows 𝒜 s γ₁ m₁ hadm₁ hm₁ hrefuse
  have hd₂ := isDrawnRows_conditionalRows 𝒜 s γ₂ m₂ hadm₂ hm₂ hrefuse
  have hQp₁ := isProperLaw_of_isDrawnRows hd₁
  have hQp₂ := isProperLaw_of_isDrawnRows hd₂
  exact ⟨hQp₁, hQp₂, mixture_not_singleton_eq_prob _ _ hd₁ hd₂ hQp₁ hQp₂ _⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
