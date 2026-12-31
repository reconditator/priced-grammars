/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.StructureChange.WindowAtOwnOdds
import PricedGrammars.Classical.Probability.ImportanceIdentity
import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.RegularMixtureTheory

/-!
# A run on a window

A run of independent draws from a law `Q` on the derivations from `s` that charges only derivations
of at most `b` nodes reads `Q` and, by importance, any law `P` that `Q` dominates on its support.
This module proves the readings for such a `Q` in general and applies them to the window laws of
`PricedGrammars.StructureChange.WindowAtOwnOdds`: the regular mixture of a pricing output `P_x`
equal to the size-tilt rows of a caller's table, by the node counter cut to a window (and by its
product with any tree automaton), at the window factor. Along a run the sample means of every real
statistic converge almost surely to its `Q`-mean; the importance identity
`𝔼_{P_x} f = 𝔼_Q [f · P_x/Q]` holds for every `f` vanishing off the window, with values in `[0, ∞]`
or real; and the importance-weighted sample means of such a real `f` converge almost surely to
`𝔼_{P_x} f`.

## Main results

* `Skeleton.integrable_of_measure_singleton_ne_zero` — a finite measure charging only
  derivations of at most `b` nodes integrates every real statistic.
* `Skeleton.run_readings_of_bounded_support` — for a probability law `Q` charging only derivations
  with a property `S` of at most `b` nodes, and a finite measure `P` with `Q(τ) > 0` wherever `S τ`
  and `P(τ) > 0`: the strong law under `Q`, the importance identity for every `f` vanishing off `S`,
  with values in `[0, ∞]` or real, and the importance-weighted strong law for such real `f`. The
  strong law along a data sample is `Skeleton.IsDataSample.ae_tendsto_integral` of
  `PricedGrammars.Estimation.CorpusCounts`.
* `Skeleton.regularMixture_windowedNodeCounter_run` — the three readings for the window law
  (admissible `G`, the pricing output equal to the size-tilt rows of `ω` at `x`, `b < J`, the
  window holding a derivation of positive `ω`-weight).
* `Skeleton.regularMixture_prod_windowedNodeCounter_run` — the same for the product of any tree
  automaton with the windowed node counter, with "vanishing off the window" read as vanishing off
  the accepted derivations in the window, one of which has positive `ω`-weight.

## Modeling decisions

* A run of independent draws is `Skeleton.IsDataSample` on any probability space: each draw
  has the law, the draws are mutually independent. Sample means are `(Σ_{i<n} f(τ_i))/n`.
* `P/Q` is `Skeleton.importanceWeight Q P` in `[0, ∞]` (`0/0 = 0`); for a real statistic it
  is read in `ℝ` by `toReal`, and expectations are Bochner integrals; for `f ≥ 0` they are lower
  integrals.
* The window law is a draw law: the formation of the live part of the rooted labelled copy and
  the properness of its named law are its arguments, taken as binders by the two window readings
  (`regularMixture_windowedNodeCounter_theory` shows both exist under the window conditions).
* Every real statistic is integrable under a law on boundedly many sizes, since a grammar has
  finitely many derivations of each bounded size; a real `f` vanishing off the window is bounded.

## Scope

* The readings are almost-sure limits and exact identities; no rate of convergence is stated.
* The importance readings are stated for statistics vanishing off the window (or off the accepted
  part of the window); `P_x` outside the window is not read by importance from the window law.
* The window conditions are those of `PricedGrammars.StructureChange.WindowAtOwnOdds`:
  below the cap, a derivation of positive weight in the window, a pricing output equal to the
  size-tilt rows of the table.

## Tags

strong law, importance sampling, size window, regular mixture, draw law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type} [Fintype V] {G : Skeleton V} {s : V}

/-- **A law on boundedly many sizes integrates every real statistic.** A finite measure on the
derivations from `s` charging only derivations of at most `b` nodes integrates every real `f`. -/
theorem integrable_of_measure_singleton_ne_zero {μ : Measure (G.Derivation s)}
    [IsFiniteMeasure μ] {b : ℕ} (hμ : ∀ τ, μ {τ} ≠ 0 → nodeCount τ ≤ b)
    (f : G.Derivation s → ℝ) : Integrable f μ := by
  obtain ⟨C, hC⟩ := ((GradedCensusStratum.finite_nodeCount_le (G := G) b s).image
    fun τ => ‖f τ‖).bddAbove
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C ?_
  rw [ae_iff_of_countable]
  exact fun τ hτ => hC ⟨τ, hμ τ hτ, rfl⟩

/-- **A run of a law on boundedly many sizes reads it, and reads a dominated law by importance.**
Let `Q` be a probability law on the derivations from `s` charging only derivations with a property
`S`, all of at most `b` nodes, and `P` a finite measure such that `Q(τ) > 0` wherever `S τ` and
`P(τ) > 0`. Then (i) along independent draws of `Q` the sample means of every real statistic
converge almost surely to its `Q`-mean; (ii) for every statistic `f` vanishing off `S`, with values
in `[0, ∞]` or real, `𝔼_P f = 𝔼_Q [f · P/Q]`; (iii) for every real `f` vanishing off `S`, the
importance-weighted sample means along independent draws of `Q` converge almost surely to `𝔼_P f`.

Kept, though the proof does not read it: that `Pr`, the measure under which the draws are made, is a
probability measure. Independent draws are made on a probability space; here it follows, since every
draw has the probability law `Q`. -/
theorem run_readings_of_bounded_support (Q P : Measure (G.Derivation s))
    [IsProbabilityMeasure Q] [IsFiniteMeasure P] (S : G.Derivation s → Prop) {b : ℕ}
    (hSb : ∀ τ, S τ → nodeCount τ ≤ b) (hQS : ∀ τ, Q {τ} ≠ 0 → S τ)
    (hdom : ∀ τ, S τ → P {τ} ≠ 0 → Q {τ} ≠ 0) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (τs : ℕ → Ω → G.Derivation s), G.IsDataSample Pr τs Q →
        ∀ f : G.Derivation s → ℝ, ∀ᵐ o ∂Pr,
          Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o)) / (n : ℝ)) atTop
            (𝓝 (∫ τ, f τ ∂Q))) ∧
    (∀ f : G.Derivation s → ℝ≥0∞, (∀ τ, f τ ≠ 0 → S τ) →
      ∫⁻ τ, f τ ∂P = ∫⁻ τ, f τ * importanceWeight Q P τ ∂Q) ∧
    (∀ f : G.Derivation s → ℝ, (∀ τ, f τ ≠ 0 → S τ) →
      ∫ τ, f τ ∂P = ∫ τ, f τ * (importanceWeight Q P τ).toReal ∂Q) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (τs : ℕ → Ω → G.Derivation s), G.IsDataSample Pr τs Q →
      ∀ f : G.Derivation s → ℝ, (∀ τ, f τ ≠ 0 → S τ) →
        ∀ᵐ o ∂Pr, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
            f (τs i o) * (importanceWeight Q P (τs i o)).toReal) / (n : ℝ)) atTop
          (𝓝 (∫ τ, f τ ∂P)) := by
  have hQb : ∀ τ, Q {τ} ≠ 0 → nodeCount τ ≤ b := fun τ h => hSb τ (hQS τ h)
  have hreal : ∀ f : G.Derivation s → ℝ, (∀ τ, f τ ≠ 0 → S τ) →
      ∫ τ, f τ ∂P = ∫ τ, f τ * (importanceWeight Q P τ).toReal ∂Q := by
    intro f hf
    obtain ⟨C, hC⟩ := ((GradedCensusStratum.finite_nodeCount_le (G := G) b s).image
      fun τ => |f τ|).bddAbove
    refine integral_eq_integral_mul_singleton_div Q P f ⟨max C 0, fun τ => ?_⟩
      fun τ hτ hP => hdom τ (hf τ hτ) hP
    by_cases h : f τ = 0
    · rw [h, abs_zero]
      exact le_max_right _ _
    · exact le_max_of_le_left (hC ⟨τ, hSb τ (hf τ h), rfl⟩)
  refine ⟨fun Pr _ τs hτs f => hτs.ae_tendsto_integral
      (integrable_of_measure_singleton_ne_zero hQb f),
    fun f hf => lintegral_eq_lintegral_mul_singleton_div Q P f fun τ hτ =>
      hdom τ (hf τ (left_ne_zero_of_mul hτ)) (right_ne_zero_of_mul hτ),
    hreal, fun Pr _ τs hτs f hf => ?_⟩
  rw [hreal f hf]
  exact hτs.ae_tendsto_integral (integrable_of_measure_singleton_ne_zero hQb _)

section Window

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A run on a window.** Let `G` be admissible with start `s`, `P_x = G.chart γ m` its pricing
output at a share vector `m`, equal to the size-tilt rows of a table `ω` at `x`, and `Q` the window
law, the regular mixture of `P_x` by the windowed node counter at the window factor
(`regularMixture_windowedNodeCounter_theory`), on a window `[a, b]` below the cap `J` holding a
derivation of positive `ω`-weight. Along independent draws of `Q`, the sample means of every real
statistic converge almost surely to its `Q`-mean; for every statistic `f` vanishing off the window,
with values in `[0, ∞]` or real, `𝔼_{P_x} f = 𝔼_Q [f · P_x/Q]`; and for every real `f` vanishing off
the window the importance-weighted sample means converge almost surely to `𝔼_{P_x} f`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight,
and that `Pr`, the measure under which the draws are made, is a probability measure. The law on the
window is normalised by the weight of the window. That weight is positive here by the other
hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is positive, and
with it the weight of every derivation. Independent draws are made on a probability space; here it
follows, since every draw has the probability law of the window. -/
theorem regularMixture_windowedNodeCounter_run (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω)
    (hns : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m)))) none)
    (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hns).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hns)) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (τs : ℕ → Ω → G.Derivation s),
        G.IsDataSample Pr τs
            ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
              hns hQ) →
        ∀ f : G.Derivation s → ℝ, ∀ᵐ o ∂Pr,
          Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o)) / (n : ℝ))
            Filter.atTop
            (nhds (∫ τ, f τ ∂(G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x)
              (G.chart γ m) s hns hQ))) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ f : G.Derivation s → ℝ≥0∞,
        (∀ τ, f τ ≠ 0 → a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b) →
        ∫⁻ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s =
          ∫⁻ τ, f τ * importanceWeight
              ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m)
                s hns hQ)
              (G.derivationMeasure (G.chart γ m) hP s) τ
            ∂(G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
              hns hQ) ∧
      (∀ f : G.Derivation s → ℝ,
        (∀ τ, f τ ≠ 0 → a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b) →
        ∫ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s =
          ∫ τ, f τ * (importanceWeight
              ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m)
                s hns hQ)
              (G.derivationMeasure (G.chart γ m) hP s) τ).toReal
            ∂(G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
              hns hQ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (τs : ℕ → Ω → G.Derivation s),
        G.IsDataSample Pr τs
            ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
              hns hQ) →
        ∀ f : G.Derivation s → ℝ,
          (∀ τ, f τ ≠ 0 → a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b) →
          ∀ᵐ o ∂Pr,
            Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o) * (importanceWeight
                ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x)
                  (G.chart γ m) s hns hQ)
                (G.derivationMeasure (G.chart γ m) hP s) (τs i o)).toReal) / (n : ℝ))
              Filter.atTop (nhds (∫ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s)) := by
  have : Nonempty V := ⟨s⟩
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  obtain ⟨hx, -⟩ := pos_of_isPositiveLaw_sizeTiltRows (hchart ▸ hpos)
  obtain ⟨-, hns₁, hQ₁, hprob, hmass, -⟩ :=
    regularMixture_windowedNodeCounter_theory G s γ m hadm hm ω x hchart J a b hbJ hW
  have : IsProbabilityMeasure ((G.windowedNodeCounter J a b).regularMixture
      (windowSizeFactor J a b x) (G.chart γ m) s hns hQ) := hprob
  have hacc := fun τ : G.Derivation s =>
    windowedNodeCounter_isAcceptedBy_iff (a := a) J hbJ τ
  have hrefuse : ¬ (G.windowedNodeCounter J a b).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    obtain ⟨τ, ha, hb, -⟩ := hW
    exact ⟨τ, (hacc τ).2 ⟨ha, hb⟩⟩
  have hwpos : ∀ k ∈ (G.windowedNodeCounter J a b).accepting, 0 < windowSizeFactor J a b x k :=
    fun k hk => by
      obtain ⟨n, hn, -⟩ := windowSizeFactor_spec J hbJ x (R := s) k hk
      rw [hn]
      exact inv_pos.2 (pow_pos hx n)
  obtain ⟨_, _, _, hdom⟩ := TreeAutomaton.regularMixture_singleton_ne_zero G s _ γ m hadm hm
    hrefuse _ hwpos
  obtain ⟨h1, h2, h3, h4⟩ := run_readings_of_bounded_support
    ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s hns
      hQ) (G.derivationMeasure (G.chart γ m) hP s)
    (fun τ => a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b) (b := b)
    (fun _ h => h.2) (fun τ hτ => by_contra fun h => hτ (by rw [hmass τ, if_neg h]))
    (fun τ hτ hPτ => by
      classical
      refine hdom (fun σ => if a ≤ DerivationLaw.nodeCount σ ∧ DerivationLaw.nodeCount σ ≤ b
        then 1 else 0) (fun σ hσ => (hacc σ).2 (by_contra fun h => hσ (if_neg h))) τ ?_
      rw [if_pos hτ, one_mul]
      exact hPτ)
  exact ⟨h1, hP, h2, h3, h4⟩

/-- **A run on a window of an automaton event.** Let `G` be admissible with start `s` and
`P_x = G.chart γ m` its pricing output at a share vector `m`, equal to the size-tilt rows of a table
`ω` at `x`, let `𝒜` be a tree automaton, and `[a, b]` a window below the cap `J` holding an
`𝒜`-accepted derivation of positive `ω`-weight. Let `Q` be the regular mixture of `P_x` by the
product of `𝒜` with the windowed node counter at the window factor
(`regularMixture_prod_windowedNodeCounter_theory`). Along independent draws of `Q`, the sample means
of every real statistic converge almost surely to its `Q`-mean; the importance identity
`𝔼_{P_x} f = 𝔼_Q [f · P_x/Q]` holds for every `f` vanishing off the accepted derivations in the
window, with values in `[0, ∞]` or real; and the importance-weighted sample means of such a real `f`
converge almost surely to `𝔼_{P_x} f`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight,
and that `Pr`, the measure under which the draws are made, is a probability measure. The law is
normalised by the weight of the accepted derivations in the window. That weight is positive here by
the other hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is
positive, and with it the weight of every derivation. Independent draws are made on a probability
space; here it follows, since the law of every draw is a probability law. -/
theorem regularMixture_prod_windowedNodeCounter_run (G : Skeleton V) (s : V)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω)
    (hns : (LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
              ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
                (fun qk => windowSizeFactor J a b x qk.2))
              ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m)))) none)
    (hQ : (LabeledCopy.livePart G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m)))
            hns).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) hns)) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (τs : ℕ → Ω → G.Derivation s),
        G.IsDataSample Pr τs
            ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ) →
        ∀ f : G.Derivation s → ℝ, ∀ᵐ o ∂Pr,
          Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o)) / (n : ℝ))
            Filter.atTop
            (nhds (∫ τ, f τ ∂(𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ))) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ f : G.Derivation s → ℝ≥0∞,
        (∀ τ, f τ ≠ 0 → 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
          DerivationLaw.nodeCount τ ≤ b) →
        ∫⁻ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s =
          ∫⁻ τ, f τ * importanceWeight
              ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
                (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ)
              (G.derivationMeasure (G.chart γ m) hP s) τ
            ∂(𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ) ∧
      (∀ f : G.Derivation s → ℝ,
        (∀ τ, f τ ≠ 0 → 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
          DerivationLaw.nodeCount τ ≤ b) →
        ∫ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s =
          ∫ τ, f τ * (importanceWeight
              ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
                (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ)
              (G.derivationMeasure (G.chart γ m) hP s) τ).toReal
            ∂(𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (τs : ℕ → Ω → G.Derivation s),
        G.IsDataSample Pr τs
            ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ) →
        ∀ f : G.Derivation s → ℝ,
          (∀ τ, f τ ≠ 0 → 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
            DerivationLaw.nodeCount τ ≤ b) →
          ∀ᵐ o ∂Pr,
            Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o) * (importanceWeight
                ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
                  (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ)
                (G.derivationMeasure (G.chart γ m) hP s) (τs i o)).toReal) / (n : ℝ))
              Filter.atTop (nhds (∫ τ, f τ ∂G.derivationMeasure (G.chart γ m) hP s)) := by
  have : Nonempty V := ⟨s⟩
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  obtain ⟨hx, -⟩ := pos_of_isPositiveLaw_sizeTiltRows (hchart ▸ hpos)
  obtain ⟨-, hns₁, hQ₁, hprob, hmass, -⟩ :=
    regularMixture_prod_windowedNodeCounter_theory G s 𝒜 γ m hadm hm ω x hchart J a b hbJ hW
  have : IsProbabilityMeasure ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
      (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ) := hprob
  have hacc : ∀ τ : G.Derivation s, (𝒜.prod (G.windowedNodeCounter J a b)).IsAcceptedBy τ ↔
      𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b :=
    fun τ => by
      rw [TreeAutomaton.isAcceptedBy_prod_iff,
        windowedNodeCounter_isAcceptedBy_iff J hbJ τ]
  have hrefuse : ¬ (𝒜.prod (G.windowedNodeCounter J a b)).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    obtain ⟨τ, hτ, ha, hb, -⟩ := hW
    exact ⟨τ, (hacc τ).2 ⟨hτ, ha, hb⟩⟩
  have hwpos : ∀ qk ∈ (𝒜.prod (G.windowedNodeCounter J a b)).accepting,
      0 < windowSizeFactor J a b x qk.2 := fun qk hqk => by
    obtain ⟨n, hn, -⟩ := windowSizeFactor_spec J hbJ x (R := s) qk.2
      (Finset.mem_product.1 hqk).2
    rw [hn]
    exact inv_pos.2 (pow_pos hx n)
  obtain ⟨_, _, _, hdom⟩ := TreeAutomaton.regularMixture_singleton_ne_zero G s _ γ m hadm hm
    hrefuse _ hwpos
  obtain ⟨h1, h2, h3, h4⟩ := run_readings_of_bounded_support
    ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
      (fun qk => windowSizeFactor J a b x qk.2) (G.chart γ m) s hns hQ)
    (G.derivationMeasure (G.chart γ m) hP s)
    (fun τ => 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b)
    (b := b) (fun _ h => h.2.2)
    (fun τ hτ => by
      classical
      exact by_contra fun h => hτ (by rw [hmass τ, if_neg h]))
    (fun τ hτ hPτ => by
      classical
      refine hdom (fun σ => if (𝒜.prod (G.windowedNodeCounter J a b)).IsAcceptedBy σ
        then 1 else 0) (fun σ hσ => by_contra fun h => hσ (if_neg h)) τ ?_
      rw [if_pos ((hacc τ).2 hτ), one_mul]
      exact hPτ)
  exact ⟨h1, hP, h2, h3, h4⟩

end Window

end Skeleton

end PricedGrammars
