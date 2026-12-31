/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.TemperedCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ERealExpLog
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.MomentMatchingProjection
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The annealed round

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, and
observation data `(O_i, ω_i)` each of whose observations is the accepted set of a tree automaton
`𝒜_i`. At an exponent `θ > 0` above the discovery exponent of every constrained grammar at its
conditional rows (the abscissa of convergence of its powered sums), or with finitely many
derivations of that grammar from its start, the tempered counts `N_θ = Σ_i ω_i N_i` of
`PricedGrammars.StructureChange.TemperedCounts` conserve flow and are anchored, so the count system
at `N_θ` with base shares `m⁰` yields a gated closed share vector `m⁺ = countSystemShares γ m⁰ N_θ`.
This module proves that this round never lowers the tempered fit
`L_θ(Q) = θ⁻¹ Σ_i ω_i ln Σ_{τ ∈ O_i} Q(τ)^θ` and that at `θ = 1` it is the EM step.

## Main results

* `Skeleton.mul_sum_log_sub_le_log_poweredMass_sub` — nonnegative rows `Q`, `Q'`, `θ > 0`, a
  probability law `ν` of finite mean size with masses `Q(τ)^θ / W` on `O` and `0` elsewhere
  (`W = Σ_O Q^θ` positive and finite), `W' = Σ_O Q'^θ` finite, both rows positive on the productions
  the derivations of `O` use: `θ · Σ_p N_ν(p) (ln Q'(p) − ln Q(p)) ≤ ln W' − ln W`.
* `Skeleton.annealedRound_theory` — admissible `G`, share vectors `m` and `m⁰`, `θ > 0` above every
  constrained grammar's discovery exponent or with finitely many derivations of the constrained
  grammar from its start, positive charges `γ'_i`: `m⁺` is a gated closed share vector priced by its
  support mask, the expected use counts under its law from `s` are `N_θ`, every powered mass
  `Σ_{O_i} P^θ` is positive and finite, `L_θ(P) ≤ L_θ(P⁺)` in `EReal` (`P⁺` the pricing at `m⁺`),
  and at `θ = 1` `m⁺` is `emStep γ m⁰ d m` and `L_1(P)` is the logarithm of the observed likelihood
  of the law at `m`.
* `Skeleton.countSystemShares_temperedCounts_one` — at `θ = 1`, admissible `G`, a share vector `m`
  and any base vector `m⁰`: the count-system shares of the weighted expected uses are
  `emStep γ m⁰ d m` and `Σ_i ω_i ln W_i` is the log observed likelihood.
* `Skeleton.exists_temperedLaw`, `Skeleton.hasFiniteMeanSize_temperedLaw_of_one_le` — the tempered
  law of a set of derivations, a probability law with masses `Q(τ)^θ / W`, exists when `W` is
  positive and finite; at `θ ≥ 1` and proper subcritical rows `W ≤ 1` and its mean size is finite.
* `Skeleton.temperedRound_of_isGatedClosedShare` — at an admissible `G`, a share vector `m⁰` and
  `θ > 0`, the round from a gated closed share vector, zeros allowed, on either arm, when every
  observation contains a derivation of positive probability, the powered masses are finite and the
  tempered laws have finite mean size: `m⁺` is a gated closed share vector, the expected uses of its
  law are the tempered counts, and the tempered fit does not fall.
* `Skeleton.temperedRound_of_isGatedClosedShare_of_one_le` — the same at every `θ ≥ 1`, where the
  tempered laws exist and nothing is assumed of them.

## Modeling decisions

* The tempered fit is read in `EReal` through `ENNReal.log` of the powered masses, so a round that
  leaves a powered mass infinite has fit `⊤`; the statement writes it out as
  `θ⁻¹ · Σ_i ω_i · ENNReal.log (Σ_{τ ∈ O_i} P(τ)^θ)`.
* The law at `m⁺` is the pricing output `G.chart γ m⁺`; at a gated closed share vector it is the
  re-priced output, a proper subcritical law.
* Each constrained grammar, on which the charges `γ'_i` live, is the restriction of the
  automaton's product skeleton along its kept family, formed at the proof that the constraint is
  not refused; the observation's accepted set is the nonempty `O_i`, which supplies it
  (`TreeAutomaton.not_isConstrainRefused_of_observationData`), so the statement gains no hypothesis.
* The ascent needs no Jensen step: on each observation `ln x ≤ x − 1` at
  `x = (P⁺(τ)/P(τ))^θ · W/W⁺` under the tempered law gives the per-observation bound, and the
  weighted sum is closed by the Gibbs inequality for count ratios (`sum_mul_log_sub_nonneg`).

## Scope

`Skeleton.annealedRound_theory` starts from a share vector (strictly positive) and states the
round's own arm only (the pricing of `G`, not the cut skeleton). The round from a closed share
vector is stated on either arm, with the tempered laws given by their values on single derivations:
no automaton enters, and nothing is said about computing the tempered counts. Below `θ = 1` the
finiteness of the powered masses and of the mean sizes is a hypothesis there. `θ > 0` is required
throughout. The inequalities are one-sided: no equality case, no rate and no limit of the rounds is
given. They concern the tempered fit; at every `θ ≠ 1` a round can lower the plain observed
likelihood (`AnnealedRoundPlainFitWitness.annealedRound_lowers_emLikelihood`, in
`Witness/AnnealedRoundPlainFitWitness`).

## Tags

annealing, tempering, EM, expected counts, Gibbs inequality, escort
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The powered mass gains at least the tempered complete-data gain.** Let `Q`, `Q'` be
nonnegative rows, `O` a set of derivations from `s`, `θ > 0`, and `ν` a probability law of finite
mean size giving each `τ ∈ O` the mass `Q(τ)^θ / W` and every other derivation `0`, where
`W = Σ_{τ ∈ O} Q(τ)^θ` is positive and finite; let `W' = Σ_{τ ∈ O} Q'(τ)^θ` be finite and both
rows positive at every production a derivation of `O` uses. Then
`θ · Σ_p N(p)·(ln Q'(p) − ln Q(p)) ≤ ln W' − ln W`, `N` the expected counts under `ν`. -/
theorem mul_sum_log_sub_le_log_poweredMass_sub {Q Q' : G.ProdFun} (hQ0 : ∀ T p, 0 ≤ Q T p)
    (hQ'0 : ∀ T p, 0 ≤ Q' T p) {O : Set (G.Derivation s)} {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure (G.Derivation s)) [IsProbabilityMeasure ν] (hνfin : G.HasFiniteMeanSize ν)
    (hν : ∀ τ, ν {τ} = O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ /
      ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ) τ)
    (hW0 : 0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ)
    (hWt : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ ≠ ⊤)
    (hW't : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ ≠ ⊤)
    (hused : ∀ τ ∈ O, ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Q T p ∧ 0 < Q' T p) :
    θ * ∑ T, ∑ p : G.Production T,
        G.expectedCountsUnder ν T p * (Real.log (Q' T p) - Real.log (Q T p)) ≤
      Real.log (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ).toReal -
        Real.log (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ).toReal := by
  set W := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ with hWdef
  set W' := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ with hW'def
  have hprob : ∀ τ ∈ O, 0 < τ.prob Q ∧ 0 < τ.prob Q' := fun τ hτ =>
    ⟨Derivation.prob_pos_of_useCount fun T p h => (hused τ hτ T p h).1,
      Derivation.prob_pos_of_useCount fun T p h => (hused τ hτ T p h).2⟩
  have hOne : O.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hWdef, h] at hW0
    simp at hW0
  have hW'0 : 0 < W' := by
    obtain ⟨τ, hτ⟩ := hOne
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem hτ]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (hprob τ hτ).2) ENNReal.ofReal_ne_top
  set a := W.toReal with hadef
  set b := W'.toReal with hbdef
  have ha : 0 < a := ENNReal.toReal_pos hW0.ne' hWt
  have hb : 0 < b := ENNReal.toReal_pos hW'0.ne' hW't
  have hsupp : ∀ τ, ν {τ} ≠ 0 → τ ∈ O := fun τ hτ => by
    by_contra h
    rw [hν, Set.indicator_of_notMem h] at hτ
    exact hτ rfl
  -- the expected log-ratio of the rows is the counted sum
  set c : ∀ T, G.Production T → ℝ := fun T p => Real.log (Q' T p) - Real.log (Q T p)
  set g : G.Derivation s → ℝ :=
    fun τ => ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * c T p with hgdef
  have huqi : ∀ T (p : G.Production T),
      Integrable (fun τ : G.Derivation s => (τ.useCount ⟨T, p⟩ : ℝ)) ν := fun T p =>
    integrable_useCount_of_hasFiniteMeanSize hνfin T p
  have hgint : Integrable g ν := integrable_finsetSum _ fun T _ =>
    integrable_finsetSum _ fun p _ => (huqi T p).mul_const _
  have hgq : ∫ τ, g τ ∂ν = ∑ T, ∑ p : G.Production T, G.expectedCountsUnder ν T p * c T p := by
    have huq : ∀ T (p : G.Production T),
        ∫ τ, (τ.useCount ⟨T, p⟩ : ℝ) ∂ν = G.expectedCountsUnder ν T p :=
      integral_useCount_eq_expectedCountsUnder ν
    rw [hgdef, integral_finsetSum _ fun T _ => integrable_finsetSum _ fun p _ =>
      (huqi T p).mul_const _]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_finsetSum _ fun p _ => (huqi T p).mul_const _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_mul_const, huq T p]
  -- the ratio of the powered masses
  set r : G.Derivation s → ℝ := fun τ => τ.prob Q' ^ θ / τ.prob Q ^ θ with hrdef
  have hr0 : ∀ τ, 0 ≤ r τ := fun τ => div_nonneg
    (Real.rpow_nonneg (Derivation.prob_nonneg hQ'0 τ) _)
    (Real.rpow_nonneg (Derivation.prob_nonneg hQ0 τ) _)
  have hrl : ∫⁻ τ, ENNReal.ofReal (r τ) ∂ν = W' * W⁻¹ := by
    rw [lintegral_countable', hW'def, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    by_cases hτ : τ ∈ O
    · rw [hν, Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, hrdef]
      obtain ⟨hp, hp'⟩ := hprob τ hτ
      rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hp θ),
        ← ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_rpow_of_pos hp', div_eq_mul_inv,
        div_eq_mul_inv]
      have hx0 : ENNReal.ofReal (τ.prob Q) ^ θ ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hp) ENNReal.ofReal_ne_top).ne'
      have hxt : ENNReal.ofReal (τ.prob Q) ^ θ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hθ.le ENNReal.ofReal_ne_top
      calc ENNReal.ofReal (τ.prob Q') ^ θ * (ENNReal.ofReal (τ.prob Q) ^ θ)⁻¹ *
            (ENNReal.ofReal (τ.prob Q) ^ θ * W⁻¹)
          = ENNReal.ofReal (τ.prob Q') ^ θ * W⁻¹ *
            (ENNReal.ofReal (τ.prob Q) ^ θ * (ENNReal.ofReal (τ.prob Q) ^ θ)⁻¹) := by ring
        _ = ENNReal.ofReal (τ.prob Q') ^ θ * W⁻¹ := by
          rw [ENNReal.mul_inv_cancel hx0 hxt, mul_one]
    · rw [hν, Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero, zero_mul]
  have hrfin : ∫⁻ τ, ENNReal.ofReal (r τ) ∂ν ≠ ⊤ := by
    rw [hrl]
    exact ENNReal.mul_ne_top hW't (ENNReal.inv_ne_top.2 hW0.ne')
  have hrint : Integrable r ν :=
    (integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable hrfin).congr
      (ae_of_all _ fun τ => ENNReal.toReal_ofReal (hr0 τ))
  have hrle : ∫ τ, r τ ∂ν = b / a := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr0)
      Measurable.of_discrete.aestronglyMeasurable, hrl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv]
  -- log x ≤ x - 1 on the support
  have hae : ∀ᵐ τ ∂ν, θ * g τ ≤ (Real.log b - Real.log a) + r τ * (a / b) - 1 := by
    refine ae_iff_of_countable.2 fun τ hτ => ?_
    have hτO := hsupp τ hτ
    obtain ⟨hp, hp'⟩ := hprob τ hτO
    have hgτ : g τ = Real.log (τ.prob Q') - Real.log (τ.prob Q) := by
      exact (Derivation.log_prob_sub_log_prob_eq_sum (fun T p h => (hused τ hτO T p h).1)
        fun T p h => (hused τ hτO T p h).2).symm
    have hx : 0 < τ.prob Q ^ θ := Real.rpow_pos_of_pos hp θ
    have hx' : 0 < τ.prob Q' ^ θ := Real.rpow_pos_of_pos hp' θ
    have hy : 0 < r τ * (a / b) := mul_pos (div_pos hx' hx) (div_pos ha hb)
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_mul (div_pos hx' hx).ne' (div_pos ha hb).ne', Real.log_div hx'.ne' hx.ne',
      Real.log_div ha.ne' hb.ne', Real.log_rpow hp', Real.log_rpow hp] at hlog
    rw [hgτ]
    linarith
  have hrhs : Integrable (fun τ => (Real.log b - Real.log a) + r τ * (a / b) - 1) ν :=
    ((integrable_const _).add (hrint.mul_const _)).sub (integrable_const _)
  have hmono := integral_mono_ae (hgint.const_mul θ) hrhs hae
  have e1 := integral_sub (μ := ν) ((integrable_const (Real.log b - Real.log a)).add
    (hrint.mul_const (a / b))) (integrable_const (1 : ℝ))
  have e2 := integral_add (μ := ν) (integrable_const (Real.log b - Real.log a))
    (hrint.mul_const (a / b))
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_mul_const, integral_const, integral_const, integral_const_mul, hgq,
    hrle] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have : b / a * (a / b) = 1 := by field_simp
  linarith

end Skeleton

end PricedGrammars

/-! ### The round from a closed share vector -/

section ClosedShareRound

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

omit [DecidableEq V] in
/-- **The tempered law of a set of derivations.** For rows `Q`, a set `O` of derivations from `s`
and a real `θ`, when `W = Σ_{τ ∈ O} Q(τ)^θ` is positive and finite there is a probability law
giving each `τ ∈ O` the mass `Q(τ)^θ / W` and every other derivation the mass `0`. -/
theorem exists_temperedLaw (Q : G.ProdFun) (O : Set (G.Derivation s)) (θ : ℝ)
    (hW0 : 0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ)
    (hWt : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ ≠ ⊤) :
    ∃ ν : Measure (G.Derivation s), IsProbabilityMeasure ν ∧
      ∀ τ, ν {τ} = O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ /
        ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ) τ := by
  set W := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ with hW
  set f : G.Derivation s → ℝ≥0∞ :=
    O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ / W) with hf
  have hs : ∀ τ, Measure.sum (fun a => f a • Measure.dirac a) {τ} = f τ := fun τ =>
    Measure.sum_smul_dirac_singleton
  refine ⟨Measure.sum fun a => f a • Measure.dirac a, ⟨?_⟩, hs⟩
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
  simp_rw [Set.indicator_univ, hs]
  have hfW : ∀ τ, f τ = O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ * W⁻¹ := fun τ => by
    by_cases h : τ ∈ O
    · rw [hf, Set.indicator_of_mem h, Set.indicator_of_mem h, div_eq_mul_inv]
    · rw [hf, Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  simp_rw [hfW]
  rw [ENNReal.tsum_mul_right, ← hW, ENNReal.mul_inv_cancel hW0.ne' hWt]

/-- **At `θ ≥ 1` the tempered law has finite mean size.** At proper subcritical rows `Q` and
`θ ≥ 1`, the powered mass `Σ_{τ ∈ O} Q(τ)^θ` of a set of derivations from `s` is at most one, and
every law giving each `τ ∈ O` the mass `Q(τ)^θ / W`, with `W` the powered mass, and `0` elsewhere,
has finite mean size when `W` is positive. -/
theorem hasFiniteMeanSize_temperedLaw_of_one_le {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (O : Set (G.Derivation s)) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ ≤ 1 ∧
      (0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ →
        ∀ ν : Measure (G.Derivation s),
          (∀ τ, ν {τ} = O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ /
            ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ) τ) →
          G.HasFiniteMeanSize ν) := by
  have hle : ∀ τ : G.Derivation s,
      ENNReal.ofReal (τ.prob Q) ^ θ ≤ ENNReal.ofReal (τ.prob Q) := fun τ => by
    have h1 : ENNReal.ofReal (τ.prob Q) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (EntropyLedger.prob_le_one hQ τ)
    calc ENNReal.ofReal (τ.prob Q) ^ θ ≤ ENNReal.ofReal (τ.prob Q) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_ge h1 hθ
      _ = _ := ENNReal.rpow_one _
  have hprob := isProbabilityMeasure_derivationMeasure hQ hsub s
  refine ⟨?_, fun hW0 ν hν => ?_⟩
  · calc ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ
        ≤ ∑' τ, O.indicator (fun σ => G.derivationMeasure Q hQ s {σ}) τ := by
          refine ENNReal.tsum_le_tsum fun τ => Set.indicator_le_indicator ?_
          rw [RootConditioning.derivationMeasure_singleton G hQ hsub]
          exact hle τ
      _ = G.derivationMeasure Q hQ s O :=
          Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete
      _ ≤ 1 := prob_le_one
  · set W := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ with hW
    have hfin := hasFiniteMeanSize_derivationMeasure (s := s) hQ hsub
    unfold HasFiniteMeanSize at hfin ⊢
    rw [lintegral_countable'] at hfin ⊢
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.inv_ne_top.2 hW0.ne')) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [hν, RootConditioning.derivationMeasure_singleton G hQ hsub]
    refine (Set.indicator_le_self' (fun _ _ => zero_le) τ).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_left (hle τ) _

/-- **One observation's share of the ascent.** Let `Q`, `Q'` be nonnegative rows, `O` a set of
derivations from `s`, `θ > 0`, `ν` a measure of finite mean size with mass `Q(τ)^θ / W` at
each `τ ∈ O` and `0` elsewhere, where `W = Σ_{τ ∈ O} Q(τ)^θ` is positive and finite, and let `Q'`
be positive at every production used by a derivation of `O` of positive probability under `Q`.
Then for every `w ≥ 0`, in the extended reals,
`w ln W + w θ Σ_p N(p)·(ln Q'(p) − ln Q(p)) ≤ w ln Σ_{τ ∈ O} Q'(τ)^θ`, `N` the expected counts
under `ν`. -/
theorem mul_log_poweredMass_add_le {Q Q' : G.ProdFun} (hQ0 : ∀ T p, 0 ≤ Q T p)
    (hQ'0 : ∀ T p, 0 ≤ Q' T p) {O : Set (G.Derivation s)} {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure (G.Derivation s)) (hνfin : G.HasFiniteMeanSize ν)
    (hν : ∀ τ, ν {τ} = O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ /
      ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ) τ)
    (hW0 : 0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ)
    (hWt : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ ≠ ⊤)
    (hused : ∀ τ ∈ O, 0 < τ.prob Q → ∀ T (p : G.Production T),
      0 < τ.useCount ⟨T, p⟩ → 0 < Q' T p)
    {w : ℝ} (hw : 0 ≤ w) :
    (w : EReal) * ENNReal.log (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ) +
        ((w * (θ * ∑ T, ∑ p : G.Production T, G.expectedCountsUnder ν T p *
          (Real.log (Q' T p) - Real.log (Q T p))) : ℝ) : EReal) ≤
      (w : EReal) *
        ENNReal.log (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp
  have : IsProbabilityMeasure ν := by
    obtain ⟨ν', h1, h2⟩ := exists_temperedLaw Q O θ hW0 hWt
    have h3 : ν = ν' := Measure.ext_of_singleton fun τ => (hν τ).trans (h2 τ).symm
    rw [h3]
    exact h1
  set O' := O ∩ {τ | 0 < τ.prob Q} with hO'
  have hOO' : ∀ f : G.Derivation s → ℝ≥0∞, (∀ τ, ¬ 0 < τ.prob Q → f τ = 0) →
      O'.indicator f = O.indicator f := fun f hf => by
    funext τ
    by_cases h1 : τ ∈ O
    · by_cases h2 : 0 < τ.prob Q
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show τ ∈ O' from ⟨h1, h2⟩)]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h : τ ∈ O' => h2 h.2), hf τ h2]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h : τ ∈ O' => h1 h.1]
  have hz : ∀ τ : G.Derivation s, ¬ 0 < τ.prob Q → ENNReal.ofReal (τ.prob Q) ^ θ = 0 :=
    fun τ h => by rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), ENNReal.zero_rpow_of_pos hθ]
  have h1 := hOO' (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) hz
  have h2 := hOO' (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ /
    ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ)
    fun τ h => by simp only [hz τ h, ENNReal.zero_div]
  set W := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ with hWdef
  set W' := ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ with hW'def
  set W'' := ∑' τ, O'.indicator (fun σ => ENNReal.ofReal (σ.prob Q') ^ θ) τ with hW''def
  have hle : W'' ≤ W' := ENNReal.tsum_le_tsum fun τ =>
    Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le) τ
  have hW''0 : 0 < W'' := by
    obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hW0.ne' (ENNReal.tsum_eq_zero.2 h)
    have hτO : τ ∈ O := Set.mem_of_indicator_ne_zero hτ
    have hp : 0 < τ.prob Q := by
      by_contra hc
      exact hτ (by rw [Set.indicator_of_mem hτO, hz τ hc])
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem (show τ ∈ O' from ⟨hτO, hp⟩)]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Derivation.prob_pos_of_useCount
      fun T p h => hused τ hτO hp T p h)) ENNReal.ofReal_ne_top
  by_cases htop : W' = ⊤
  · rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos hw]
    exact le_top
  · have htop' : W'' ≠ ⊤ := ne_top_of_le_ne_top htop hle
    have hasc := mul_sum_log_sub_le_log_poweredMass_sub (Q := Q) (Q' := Q') (O := O') hQ0
      hQ'0 hθ ν hνfin (fun τ => by rw [h1, h2]; exact hν τ)
      (by rw [h1]; exact hW0) (by rw [h1]; exact hWt) htop'
      (fun τ hτ T p hp =>
        ⟨Derivation.pos_of_prob_pos hQ0 hτ.2 hp, hused τ hτ.1 hτ.2 T p hp⟩)
    rw [h1] at hasc
    have hlog : Real.log W''.toReal ≤ Real.log W'.toReal :=
      Real.log_le_log (ENNReal.toReal_pos hW''0.ne' htop') (ENNReal.toReal_mono htop hle)
    rw [ENNReal.log_pos_real hW0.ne' hWt,
      ENNReal.log_pos_real (hW''0.trans_le hle).ne' htop, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := mul_le_mul_of_nonneg_left (hasc.trans (sub_le_sub_right hlog _)) hw.le
    linarith

/-- **The annealed round from a gated closed share vector.** Let `G` be admissible with start `s` at
`γ`, `m` a gated closed share vector of an arm with pricing output `Q`, `m⁰` a share vector,
`(O_i, ω_i)` observation data and `θ > 0`. Let every observation contain a derivation of positive
probability under `Q`, let every powered mass `W_i = Σ_{τ ∈ O_i} Q(τ)^θ` be finite, and let `ν_i` be
a law of finite mean size with `ν_i(τ) = Q(τ)^θ / W_i` on `O_i` and `0` elsewhere. Let
`N = Σ_i ω_i N_{ν_i}` be the weighted expected uses and `m⁺` the count-system shares of `N` over
`m⁰`. Then `m⁺` is a gated closed share vector of the arm, the expected uses of its law from `s` are
`N`, `m⁺` is positive at every production used by a derivation of an observation of positive
probability under `Q`, and the tempered fit `θ⁻¹ Σ_i ω_i ln Σ_{τ ∈ O_i} Q(τ)^θ` (extended real) does
not fall from `m` to `m⁺`. -/
theorem temperedRound_of_isGatedClosedShare {γ m m0 : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {θ : ℝ} (hθ : 0 < θ)
    (hpos : ∀ i, ∃ τ ∈ (d.obs i).carrier, 0 < τ.prob (G.drawnChart cut γ m))
    (hW : ∀ i, ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ ≠ ⊤)
    (ν : Fin d.size → Measure (G.Derivation s))
    (hν : ∀ i τ, ν i {τ} = (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ /
        ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ) τ)
    (hνfin : ∀ i, G.HasFiniteMeanSize (ν i)) :
    let N : G.ProdFun := fun R p => ∑ i, d.weight i * G.expectedCountsUnder (ν i) R p
    let mp := (G.cutIf cut).countSystemShares γ m0 N
    (G.cutIf cut).IsGatedClosedShare mp ∧
      (∀ (R : V) (p : G.Production R),
        ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ mp s = ENNReal.ofReal (N R p)) ∧
      (∀ i, ∀ τ ∈ (d.obs i).carrier, 0 < τ.prob (G.drawnChart cut γ m) →
        ∀ (T : V) (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < mp T p) ∧
      ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
          (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ) ≤
        ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
          (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ mp)) ^ θ) τ) := by
  intro N mp
  obtain ⟨-, -, hQ, -, hQsub⟩ := repricedOutput_pricing_of_isGatedClosedShare G hadm cut hm
  rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hm).1] at hQ hQsub
  set Q := G.drawnChart cut γ m with hQdef
  have hW0 : ∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob Q) ^ θ) τ := fun i => by
    obtain ⟨τ, hτ, hp⟩ := hpos i
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem hτ]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hp) ENNReal.ofReal_ne_top
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => by
    obtain ⟨ν', hν'1, hν'2⟩ := exists_temperedLaw Q (d.obs i).carrier θ (hW0 i) (hW i)
    have : ν i = ν' := Measure.ext_of_singleton fun τ => (hν i τ).trans (hν'2 τ).symm
    rw [this]; exact hν'1
  -- the counts are those of the mixture
  set q := ∑ i, ENNReal.ofReal (d.weight i) • ν i with hq
  have hqN : N = G.expectedCountsUnder q := by
    funext R p
    exact (expectedCountsUnder_sum_smul _ _ (fun i _ => (d.weight_pos i).le) _
      (fun i _ => hνfin i) R p).symm
  have hqprob : IsProbabilityMeasure q := ⟨by
    rw [hq, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (d.weight_pos i).le, d.weight_sum,
      ENNReal.ofReal_one]⟩
  have hqfin : G.HasFiniteMeanSize q := hasFiniteMeanSize_sum_smul _ _ _ fun i _ => hνfin i
  have hflow := conservesFlow_expectedCountsUnder q hqfin
  have hanch := isAnchored_expectedCountsUnder q hqfin
  rw [← hqN] at hflow hanch
  obtain ⟨-, hgated, hrows, -⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanch
  obtain ⟨hdr, hdrP⟩ := Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hgated
  have hN0 : ∀ R (p : G.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hNi0 : ∀ i R (p : G.Production R), 0 ≤ G.expectedCountsUnder (ν i) R p :=
    fun _ _ _ => ENNReal.toReal_nonneg
  have hused : ∀ i, ∀ τ ∈ (d.obs i).carrier, 0 < τ.prob Q → ∀ T (p : G.Production T),
      0 < τ.useCount ⟨T, p⟩ → 0 < G.drawnChart cut γ mp T p := by
    intro i τ hτ hτQ T p hp
    have hτpos : 0 < ν i {τ} := by
      rw [hν i τ, Set.indicator_of_mem hτ]
      exact ENNReal.div_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hτQ)
        ENNReal.ofReal_ne_top).ne' (hW i)
    have hNi := expectedCountsUnder_pos (hνfin i) hτpos hp
    have hNp : 0 < N T p := lt_of_lt_of_le (mul_pos (d.weight_pos i) hNi) (Finset.single_le_sum
      (f := fun j => d.weight j * G.expectedCountsUnder (ν j) T p)
      (fun j _ => mul_nonneg (d.weight_pos j).le (hNi0 j T p)) (Finset.mem_univ i))
    have hRm : 0 < G.ruleMass N T := lt_of_lt_of_le hNp (Finset.single_le_sum
      (f := fun q => N T q) (fun q _ => hN0 T q) (Finset.mem_univ p))
    rw [show G.drawnChart cut γ mp T p = N T p / G.ruleMass N T from hrows T hRm p]
    exact div_pos hNp hRm
  refine ⟨hgated, lintegral_useCount_countSystemShares hadm cut hm0 hflow hanch,
    fun i τ hτ hτQ T p hp => (cutIf_repricedOutput_pos_iff hadm cut hgated T p).1
      (hdr ▸ hused i τ hτ hτQ T p hp), ?_⟩
  -- the ascent, on the derivations of positive probability
  set Q' := G.drawnChart cut γ mp with hQ'def
  have hstep := fun i =>
    mul_log_poweredMass_add_le (Q' := Q') hQ.1 hdrP.1 hθ (ν i) (hνfin i) (hν i) (hW0 i) (hW i)
      (hused i) (d.weight_pos i).le
  have hNQ : ∀ T (p : G.Production T), 0 < N T p → 0 < Q T p := by
    intro T p h
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun i => d.weight i * G.expectedCountsUnder (ν i) T p)
      (by simp only [Finset.sum_const_zero]; exact h)
    refine pos_of_expectedCountsUnder_pos hQ.1 (ν i) (fun τ hs => ?_)
      ((pos_iff_pos_of_mul_pos hi).1 (d.weight_pos i))
    by_contra hc
    refine hs ?_
    rw [hν i τ]
    by_cases hO : τ ∈ (d.obs i).carrier
    · rw [Set.indicator_of_mem hO, ENNReal.ofReal_of_nonpos (not_lt.1 hc),
        ENNReal.zero_rpow_of_pos hθ, ENNReal.zero_div]
    · rw [Set.indicator_of_notMem hO]
  have hgibbs := sum_mul_log_sub_nonneg (Q' := Q') hQ hN0 hNQ (fun R hR p => hrows R hR p)
  have hswap : ∑ i, d.weight i * (θ * ∑ T, ∑ p : G.Production T,
      G.expectedCountsUnder (ν i) T p * (Real.log (Q' T p) - Real.log (Q T p))) =
      θ * ∑ T, ∑ p : G.Production T, N T p * (Real.log (Q' T p) - Real.log (Q T p)) := by
    simp only [N, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (inv_nonneg.2 hθ.le))
  refine (le_add_of_nonneg_right (EReal.coe_nonneg.2 (hswap ▸
    mul_nonneg hθ.le hgibbs))).trans ?_
  rw [EReal.coe_finsetSum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hstep i

/-- **The annealed round at `θ ≥ 1` from a gated closed share vector.** Let `G` be admissible with
start `s` at `γ`, `m` a gated closed share vector of an arm with pricing output `Q`, `m⁰` a share
vector, `(O_i, ω_i)` observation data each of whose observations contains a derivation of positive
probability under `Q`, and `θ ≥ 1`. Then every powered mass `W_i = Σ_{τ ∈ O_i} Q(τ)^θ` is positive
and finite, there are probability laws `ν_i` of finite mean size with `ν_i(τ) = Q(τ)^θ / W_i` on
`O_i` and `0` elsewhere, and the count-system shares `m⁺` of `Σ_i ω_i N_{ν_i}` over `m⁰` are a gated
closed share vector of the arm at which the tempered fit (extended real) is at least the fit
at `m`. -/
theorem temperedRound_of_isGatedClosedShare_of_one_le {γ m m0 : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {θ : ℝ} (hθ : 1 ≤ θ)
    (hpos : ∀ i, ∃ τ ∈ (d.obs i).carrier, 0 < τ.prob (G.drawnChart cut γ m)) :
    (∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
        (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ ∧
      ∑' τ, (d.obs i).carrier.indicator
        (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ ≠ ⊤) ∧
    ∃ ν : Fin d.size → Measure (G.Derivation s),
      (∀ i, IsProbabilityMeasure (ν i) ∧ G.HasFiniteMeanSize (ν i) ∧
        ∀ τ, ν i {τ} = (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ /
            ∑' τ, (d.obs i).carrier.indicator
              (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ) τ) ∧
      let mp := (G.cutIf cut).countSystemShares γ m0
        fun R p => ∑ i, d.weight i * G.expectedCountsUnder (ν i) R p
      (G.cutIf cut).IsGatedClosedShare mp ∧
        ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
            (d.obs i).carrier.indicator
              (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ) ≤
          ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
            (d.obs i).carrier.indicator
              (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ mp)) ^ θ) τ) := by
  have hθ0 : 0 < θ := one_pos.trans_le hθ
  obtain ⟨-, -, hQ, -, hQsub⟩ := repricedOutput_pricing_of_isGatedClosedShare G hadm cut hm
  rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hm).1] at hQ hQsub
  have hb := fun i => hasFiniteMeanSize_temperedLaw_of_one_le hQ hQsub (d.obs i).carrier hθ
  have hWt := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hb i).1
  have hW0 : ∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.drawnChart cut γ m)) ^ θ) τ := fun i => by
    obtain ⟨τ, hτ, hp⟩ := hpos i
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem hτ]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hp) ENNReal.ofReal_ne_top
  choose ν hν1 hν2 using fun i => exists_temperedLaw _ (d.obs i).carrier θ (hW0 i) (hWt i)
  have hfin := fun i => (hb i).2 (hW0 i) (ν i) (hν2 i)
  obtain ⟨h1, -, -, h4⟩ := temperedRound_of_isGatedClosedShare hadm cut hm hm0 d hθ0 hpos hWt ν
    hν2 hfin
  exact ⟨fun i => ⟨hW0 i, hWt i⟩, ν, fun i => ⟨hν1 i, hfin i, hν2 i⟩, h1, h4⟩

/-- **The tempered round at `θ = 1` is the EM step.** Let `G` be admissible with start `s` at
`γ`, `m` a share vector, `m⁰` any base vector, `(O_i, ω_i)` observation data,
`W_i = Σ_{τ ∈ O_i} Q(τ)` the masses under the pricing `Q = G.chart γ m`, and `ν_i` measures with
`ν_i(τ) = Q(τ) / W_i` on `O_i` and `0` elsewhere. Then the count-system shares of
`Σ_i ω_i N_{ν_i}` over `m⁰` are `emStep γ m⁰ d m`, and `Σ_i ω_i ln W_i` is the logarithm of the
observed likelihood of the law at `m`. -/
theorem countSystemShares_temperedCounts_one {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (m0 : G.ProdFun) (d : G.ObservationData s)
    (ν : Fin d.size → Measure (G.Derivation s))
    (hν : ∀ i τ, ν i {τ} = (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ) /
        ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ)) τ) τ) :
    G.countSystemShares γ m0
        (fun R p => ∑ i, d.weight i * G.expectedCountsUnder (ν i) R p) = G.emStep γ m0 d m ∧
      ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
          (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ)) τ) =
        ((Real.log (d.observationLikelihood (G.repricedMeasure γ m s)) : ℝ) : EReal) := by
  have hPsafe := drawnChart_safe hadm false hm
  have hP : G.IsProperLaw (G.chart γ m) := hPsafe.1
  have hW0 : ∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ)) τ := fun i => by
    obtain ⟨τ, hτ⟩ := (d.obs i).nonempty
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem hτ]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Derivation.prob_pos_of_useCount
      fun T p _ => hPsafe.2.1 T p)) ENNReal.ofReal_ne_top
  have hg : G.IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive false hadm.productive) hm.1 hm.2
  have hrep : G.repricedMeasure γ m s = G.derivationMeasure (G.chart γ m) hP s := by
    have hro : G.drawnChart false γ m = G.repricedOutput γ m :=
      (Corpus.drawnChart_eq_repricedOutput G s γ hadm false hg).1
    rw [repricedMeasure_eq, ← hro]
    exact G.rowsMeasure_of_isProperLaw _ _ hP
  have hWμ : ∀ i, ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ)) τ =
        G.derivationMeasure (G.chart γ m) hP s (d.obs i).carrier := by
    intro i
    rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
    refine tsum_congr fun τ => ?_
    by_cases hτ : τ ∈ (d.obs i).carrier
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, ENNReal.rpow_one,
        RootConditioning.derivationMeasure_singleton _ hP hPsafe.2.2]
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ]
  have := isProbabilityMeasure_derivationMeasure hP hPsafe.2.2 s
  have hWt : ∀ i, ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ (1 : ℝ)) τ ≠ ⊤ := fun i => by
    rw [hWμ i]
    exact measure_ne_top _ _
  have hνfin : ∀ i, G.HasFiniteMeanSize (ν i) := fun i =>
    (hasFiniteMeanSize_temperedLaw_of_one_le hP hPsafe.2.2 (d.obs i).carrier le_rfl).2 (hW0 i)
      (ν i) (hν i)
  have hνeq : ∀ i, ν i =
      ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (d.obs i).carrier := by
    intro i
    refine Measure.ext_of_singleton fun τ => ?_
    rw [hν i τ, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    by_cases hτ : τ ∈ (d.obs i).carrier
    · rw [Set.indicator_of_mem hτ, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ),
        RootConditioning.derivationMeasure_singleton _ hP hPsafe.2.2, ENNReal.rpow_one, hWμ,
        div_eq_mul_inv, mul_comm]
    · rw [Set.indicator_of_notMem hτ, Set.inter_singleton_eq_empty.2 hτ, measure_empty,
        mul_zero]
  refine ⟨?_, ?_⟩
  · rw [emStep_eq, hrep, ObservationData.posteriorMix_eq]
    have hmix : ∑ i, ENNReal.ofReal (d.weight i) •
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (d.obs i).carrier =
          ∑ i, ENNReal.ofReal (d.weight i) • ν i :=
      Finset.sum_congr rfl fun i _ => by rw [hνeq i]
    rw [hmix]
    refine congrArg _ (funext fun R => funext fun p => ?_)
    rw [expectedCountsUnder_sum_smul _ _ (fun i _ => (d.weight_pos i).le) _
      (fun i _ => hνfin i)]
  · have hpos : ∀ i, 0 < (G.derivationMeasure (G.chart γ m) hP s (d.obs i).carrier).toReal :=
      fun i => by
        rw [← hWμ i]
        exact ENNReal.toReal_pos (hW0 i).ne' (hWt i)
    rw [ObservationData.observationLikelihood_eq, hrep,
      Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne']
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (hpos i), EReal.coe_mul, ENNReal.log_pos_real (hW0 i).ne' (hWt i), hWμ i]

end Skeleton

end PricedGrammars

end ClosedShareRound

/-! ### The annealed round -/

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The annealed round.** Let `G` be admissible with start `s` at `γ`, `P` its pricing at the
share vector `m`, base shares `m⁰` a share vector, observation data `(O_i, ω_i)` each of whose
observations is the accepted set of an automaton `𝒜_i`, and `θ > 0` such that each constrained
grammar has, at its conditional rows under `P`, a discovery exponent below `θ` (the abscissa of
convergence of its powered sums) or only finitely many derivations from its start. Let `N_θ` be the
tempered count table (`escortCountTable` at positive charges `γ'_i` of the constrained grammars) and
`m⁺ = countSystemShares γ m⁰ N_θ`. Then `m⁺` is a gated closed share vector, and priced by its
support (the kept set built from that proof); the expected use count of every production under its
law from `s` is `N_θ`; every powered mass `Σ_{O_i} P^θ` is positive and finite; the tempered fit
`L_θ(Q) = θ⁻¹ Σ_i ω_i ln Σ_{τ ∈ O_i} Q(τ)^θ` (in `EReal`) does not decrease from `P` to the pricing
at `m⁺`; and at `θ = 1`, `m⁺` is the EM step and `L_1(P)` is the log observed likelihood. -/
theorem annealedRound_theory {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    {decP : DecidableEq (Σ S : V, G.Production S)} (s : V) (γ m m0 : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {Q : Fin d.size → Type} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)] (𝒜 : ∀ i, G.TreeAutomaton (Q i))
    (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ : ∀ i, (((𝒜 i).constrainedGrammar s
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
          ((𝒜 i).conditionalRows s (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO
            i)
            (G.chart γ m))
          ((𝒜 i).constrainedStart s (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO
            i)) < θ ∨
        Finite (((𝒜 i).constrainedGrammar s
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).Derivation
          ((𝒜 i).constrainedStart s (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO
            i)))))
    (γ' : ∀ i, ((𝒜 i).constrainedGrammar s
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).ProdFun)
    (hγ' : ∀ i, ((𝒜 i).constrainedGrammar s
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).IsPositiveCharge (γ' i)) :
    (∃ hg : G.IsGatedClosedShare (G.countSystemShares γ m0 (escortCountTable d 𝒜
        (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ')),
    (G.maskSub (G.supportOf (G.countSystemShares γ m0
        (escortCountTable d 𝒜 (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO)
          (G.chart γ m) θ γ')) hg.share.isKeptSet_supportMask)).Productive ∧
      Skeleton.IsNonnegFixedPoint (G.maskSub (G.supportOf
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))
          hg.share.isKeptSet_supportMask))
        (G.maskCharge γ (G.supportOf
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))
          hg.share.isKeptSet_supportMask))
        (G.maskSubShares (G.supportOf
            (G.countSystemShares γ m0 (escortCountTable d 𝒜
                (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ
                  γ'))
            hg.share.isKeptSet_supportMask)
          (G.faceShares (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))
            hg.share.isKeptSet_supportMask))
        (G.repricedChargedLfp γ
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ')))
                ∧
      G.IsProperLaw (G.repricedOutput γ
        (G.countSystemShares γ m0 (escortCountTable d 𝒜
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))) ∧
      (∀ R (p : G.Production R),
        0 < G.countSystemShares γ m0 (escortCountTable d 𝒜
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ') R p
              →
        0 < G.repricedOutput γ
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))
                R p) ∧
      G.IsSubcriticalLaw (G.repricedOutput γ
        (G.countSystemShares γ m0 (escortCountTable d 𝒜
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))))
              ∧
    (∀ (R : V) (p : G.Production R),
      ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw false γ
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ'))
                s =
        ENNReal.ofReal (escortCountTable d 𝒜
            (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ' R
              p)) ∧
    (∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ∧
      ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ≠ ⊤) ∧
    ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
        (d.obs i).carrier.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ) ≤
      ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
        (d.obs i).carrier.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ
          (G.countSystemShares γ m0 (escortCountTable d 𝒜
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ
                γ'))))
          ^ θ) τ) ∧
    (θ = 1 →
      G.countSystemShares γ m0 (escortCountTable d 𝒜
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ m) θ γ') =
        G.emStep γ m0 d m ∧
      ((θ⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
          (d.obs i).carrier.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ) =
        ((Real.log (d.observationLikelihood (G.repricedMeasure γ m s)) : ℝ) : EReal)) := by
  have hsO := TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO
  have hθ' : ∀ i, (((𝒜 i).constrainedGrammar s (hsO i)).discoveryExponent
      ((𝒜 i).conditionalRows s (hsO i) (G.chart γ m)) ((𝒜 i).constrainedStart s (hsO i)) < θ ∨
      (Finite (((𝒜 i).constrainedGrammar s (hsO i)).Derivation
        ((𝒜 i).constrainedStart s (hsO i))) ∧ 0 ≤ θ)) :=
    fun i => (hθ i).imp id fun h => ⟨h, hθ0.le⟩
  obtain ⟨hmass, -, -, -, hflow, hanch⟩ := TreeAutomaton.temperedCounts_theory (decP := decP) G s
    γ m hadm hm d 𝒜 hO θ hθ' γ' hγ'
  obtain ⟨-, hgated, hrows, -⟩ := countSystemShares_of_anchored hadm false hm0 hflow hanch
  have hper := fun i => TreeAutomaton.escort_counts_theory (decP := decP) s γ m hadm hm (𝒜 i)
    (hO i) (d.obs i).nonempty θ (hθ' i)
  choose ν hνprob hνfin hνs hνc using fun i => (hper i).2
  have hN : ∀ i R p, (𝒜 i).escortCopyUses s (hsO i) (G.chart γ m) θ (γ' i) R p =
      G.expectedCountsUnder (ν i) R p := fun i R p => (hνc i (γ' i) (hγ' i) R p).symm
  have hNdef : ∀ R p, escortCountTable d 𝒜 hsO (G.chart γ m) θ γ' R p =
      ∑ i, d.weight i * G.expectedCountsUnder (ν i) R p := fun R p => by
    unfold escortCountTable
    exact Finset.sum_congr rfl fun i _ => by rw [hN]
  have hPpos : G.IsPositiveLaw (G.chart γ m) := (drawnChart_safe hadm false hm).2.1
  refine ⟨⟨hgated, repricedOutput_pricing_of_isGatedClosedShare G hadm false hgated⟩,
    lintegral_useCount_countSystemShares hadm false hm0 hflow hanch, hmass, ?_, ?_⟩
  rotate_left
  · -- the round at `θ = 1`
    intro h1
    subst h1
    obtain ⟨hstep, hlog⟩ := countSystemShares_temperedCounts_one hadm hm m0 d ν hνs
    rw [← funext fun R => funext fun p => hNdef R p] at hstep
    exact ⟨hstep, by rw [inv_one, EReal.coe_one, one_mul, hlog]⟩
  · -- the ascent of the tempered fit
    have hpos : ∀ i, ∃ τ ∈ (d.obs i).carrier, 0 < τ.prob (G.drawnChart false γ m) := fun i => by
      obtain ⟨τ, hτ⟩ := (d.obs i).nonempty
      exact ⟨τ, hτ, Derivation.prob_pos_of_useCount fun T p _ => by
        rw [drawnChart_false]; exact hPpos T p⟩
    have hasc := (temperedRound_of_isGatedClosedShare hadm false
      (IsGatedClosedShare.of_pos (G.cutIf_productive false hadm.productive) hm.1 hm.2) hm0 d hθ0
      hpos (by simp only [drawnChart_false]; exact fun i => (hmass i).2) ν
      (by simp only [drawnChart_false]; exact hνs) hνfin).2.2.2
    simp only [drawnChart_false] at hasc
    rw [funext fun R => funext fun p => hNdef R p]
    exact hasc

end Skeleton

end PricedGrammars
