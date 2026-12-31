/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.PosteriorForest
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.EscortAdmission
import PricedGrammars.Pricing.GeometricMixtureDrawnRows
import PricedGrammars.Pricing.GeometricMixtureRows
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible

/-!
# Tempering the posterior: the escort and the geometric mixture commute with conditioning

Let `G` be admissible with start `s`, `P` its pricing at a charge and a share vector, and `𝒜` a
constraint automaton whose accepted set from `s` is a nonempty set `O`. Conditioning `P` on
acceptance gives the conditional rows on the constrained grammar `G_𝒜` of `𝒜` (the posterior).
This module proves that two tempering operations on laws commute with that conditioning:

* the escort of order `θ` (powered masses renormalised): the escort of the posterior gives a
  derivation over `τ ∈ O` the mass `P(τ)^θ / Σ_{σ ∈ O} P(σ)^θ`, the conditional of the base's
  escort;
* the geometric mixture of two pricings at `α ∈ [0, 1]`: the mixture of the two posteriors is the
  conditional of the mixture of the two pricings.

In both cases the result is the pricing of `G_𝒜` at exactly one share vector at every positive
charge.

## Main results

* `Skeleton.TreeAutomaton.constrainedGrammar_escort_theory` — admissible `G`, share vector
  `m`, accepted set a nonempty `O`: the abscissa of convergence (the discovery exponent) of the
  posterior is at most the base's; above it, or at every `θ ≥ 0` when the constrained grammar has
  finitely many derivations (`θ = 0` included), the mass formula and the chart clause on `G_𝒜`;
  above the base's abscissa of convergence, the escort of the posterior and the conditional rows of
  the base's escort give every derivation the same mass.
* `Skeleton.TreeAutomaton.constrainedGrammar_geometricMixture_theory` — two admissible
  pricings, `α ∈ [0, 1]`: the mixture of the posteriors and the conditional rows of the mixture
  give every derivation the same mass; the chart clause on `G_𝒜`.

* `Skeleton.TreeAutomaton.poweredSum_conditionalRows_eq_tsum_indicator`,
  `Skeleton.TreeAutomaton.discoveryExponent_conditionalRows_le` — the powered sums of the posterior
  rows are sums over `O`; their abscissa of convergence is at most the pricing's.

## Modeling decisions

* `G_𝒜` is `𝒜.constrainedGrammar s hs` with start `𝒜.constrainedStart s hs`, formed because the
  fresh start of the construction before pruning derives
  (`hs := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne`, from the accepted set being a nonempty
      `O`).
* The escort rows are `escortRows` and the mixture rows `geometricMixtureRows`, computed on `G_𝒜`
  from the posterior rows `𝒜.conditionalRows s hs`.
* The abscissa of convergence is `discoveryExponent`; "above" it is a strict inequality, and the
  finite case at `θ = 0` (where the abscissa is `0` and not strictly below) is covered through the
  escort certificate at order zero.
* The sum over the accepted set is written `∑' σ, if σ ∈ O then … else 0` at any decision
  procedure for membership in `O` (an implicit argument read off the statement).
* "Exactly one share vector" is the chart's read-off with its uniqueness, at every positive charge
  of `G_𝒜`.

## Scope

The escort statements need `θ` above the posterior's abscissa of convergence, or a finite
constrained grammar and `θ ≥ 0`; below the abscissa of convergence the escort is not a law and
nothing is claimed. The commutation with the base's escort is stated above the base's abscissa of
convergence only. The geometric mixture is stated for `α ∈ [0, 1]` only.

## Tags

escort, geometric mixture, posterior, conditioning, constrained grammar
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q]

/-- **The powered sums of the posterior**: at an admissible grammar and a share vector, when the
accepted set of `𝒜` is a nonempty `O` and `P` is the pricing, the powered sum of order `β` of the
conditional rows at the constrained start is the sum of `(P(σ)/P(O))^β` over `σ ∈ O`. -/
theorem poweredSum_conditionalRows_eq_tsum_indicator [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty)
    (hP : G.IsProperLaw (G.chart γ m)) (β : ℝ) :
    (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).poweredSum
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) β
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) =
      ∑' σ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m) /
        (G.derivationMeasure (G.chart γ m) hP s O).toReal) ^ β) σ := by
  obtain ⟨_, _, hmass⟩ := prob_conditionalRows_eq_div 𝒜 s γ m hadm hm hO hne
  exact tsum_eq_tsum_indicator_of_constrainedForget 𝒜 hO hne _ _
    fun t τ h => by rw [(hmass t τ h).2]

/-- **Conditioning does not raise the abscissa of convergence**: at an admissible grammar and a
share vector, when the accepted set of `𝒜` is a nonempty `O`, the discovery exponent of the
conditional rows on the constrained grammar is at most that of the pricing. -/
theorem discoveryExponent_conditionalRows_le [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).discoveryExponent
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) ≤
      G.discoveryExponent (G.chart γ m) s := by
  obtain ⟨hP, hZ, -⟩ := prob_conditionalRows_eq_div 𝒜 s γ m hadm hm hO hne
  have hPsafe := drawnChart_safe hadm false hm
  have hdrawnG : Skeleton.IsDrawnRows G (G.chart γ m) :=
    isDrawnRows_of_laws hPsafe.1 hPsafe.2.1 hPsafe.2.2
  rw [discoveryExponent_eq, discoveryExponent_eq]
  refine csInf_le_csInf ⟨0, fun β hβ => hβ.1⟩
    ⟨1, zero_le_one, by
      rw [BatchCollision.poweredSum_one_of_isDrawnRows hdrawnG]
      exact ENNReal.one_ne_top⟩ ?_
  rintro β ⟨hβ0, hβfin⟩
  refine ⟨hβ0, ?_⟩
  rw [poweredSum_conditionalRows_eq_tsum_indicator 𝒜 s γ m hadm hm hO hne hP β]
  have hc : ENNReal.ofReal (G.derivationMeasure (G.chart γ m) hP s O).toReal ^ β ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hZ) ENNReal.ofReal_ne_top).ne'
  refine ne_top_of_le_ne_top (b := ∑' σ : G.Derivation s,
    ENNReal.ofReal (σ.prob (G.chart γ m)) ^ β *
      (ENNReal.ofReal (G.derivationMeasure (G.chart γ m) hP s O).toReal ^ β)⁻¹) ?_
    (ENNReal.tsum_le_tsum fun σ => (Set.indicator_le_self _ _ σ).trans (le_of_eq ?_))
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hβfin (ENNReal.inv_ne_top.2 hc)
  · rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_rpow_of_nonneg _ _ hβ0, div_eq_mul_inv]

/-- At two admissible pricings `P₁`, `P₂`, an automaton whose accepted set is a nonempty `O` and
`α ∈ [0, 1]`: the geometric mixture of the two posterior rows gives a derivation of the constrained
grammar forgetting to `τ` the mass `P₁(τ)^α P₂(τ)^(1-α)` divided by the sum of the same product
over `O`. -/
private theorem prob_geometricMixtureRows_conditionalRows [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (s : V) (γ₁ m₁ γ₂ m₂ : G.ProdFun) (hadm₁ : G.IsAdmissibleGrammar s γ₁)
    (hm₁ : G.IsShareVector m₁) (hadm₂ : G.IsAdmissibleGrammar s γ₂) (hm₂ : G.IsShareVector m₂)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
      (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)))
    (τ : G.Derivation s)
    (hτ : 𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ) :
    t.prob ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
        hne)).geometricMixtureRows
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂ m₂)) α) =
      τ.prob (G.chart γ₁ m₁) ^ α * τ.prob (G.chart γ₂ m₂) ^ (1 - α) /
        ∑' σ, O.indicator (fun σ => σ.prob (G.chart γ₁ m₁) ^ α *
          σ.prob (G.chart γ₂ m₂) ^ (1 - α)) σ := by
  have hsF : ¬ 𝒜.IsConstrainRefused s := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne
  have hd₁ := isDrawnRows_conditionalRows 𝒜 s γ₁ m₁ hadm₁ hm₁ hsF
  have hd₂ := isDrawnRows_conditionalRows 𝒜 s γ₂ m₂ hadm₂ hm₂ hsF
  obtain ⟨hP₁, hZ₁, hmass₁⟩ := prob_conditionalRows_eq_div 𝒜 s γ₁ m₁ hadm₁ hm₁ hO hne
  obtain ⟨hP₂, hZ₂, hmass₂⟩ := prob_conditionalRows_eq_div 𝒜 s γ₂ m₂ hadm₂ hm₂ hO hne
  have hPpos₁ : G.IsPositiveLaw (G.chart γ₁ m₁) := (drawnChart_safe hadm₁ false hm₁).2.1
  have hPpos₂ : G.IsPositiveLaw (G.chart γ₂ m₂) := (drawnChart_safe hadm₂ false hm₂).2.1
  have hnn₁ : ∀ σ : G.Derivation s, 0 ≤ σ.prob (G.chart γ₁ m₁) := fun σ =>
    Derivation.prob_nonneg (fun _ _ => (hPpos₁ _ _).le) σ
  have hnn₂ : ∀ σ : G.Derivation s, 0 ≤ σ.prob (G.chart γ₂ m₂) := fun σ =>
    Derivation.prob_nonneg (fun _ _ => (hPpos₂ _ _).le) σ
  have hZpow : 0 < (G.derivationMeasure (G.chart γ₁ m₁) hP₁ s O).toReal ^ α *
      (G.derivationMeasure (G.chart γ₂ m₂) hP₂ s O).toReal ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos hZ₁ _) (Real.rpow_pos_of_pos hZ₂ _)
  have hTH : (𝒜.constrainedGrammar s hsF).twoLawPoweredSum
      (𝒜.conditionalRows s hsF (G.chart γ₁ m₁)) (𝒜.conditionalRows s hsF (G.chart γ₂ m₂)) α
      (𝒜.constrainedStart s hsF) =
        ∑' σ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ₁ m₁) /
          (G.derivationMeasure (G.chart γ₁ m₁) hP₁ s O).toReal) ^ α *
          ENNReal.ofReal (σ.prob (G.chart γ₂ m₂) /
            (G.derivationMeasure (G.chart γ₂ m₂) hP₂ s O).toReal) ^ (1 - α)) σ :=
    tsum_eq_tsum_indicator_of_constrainedForget 𝒜 hO hne _ _ fun t' τ' h' => by
      rw [(hmass₁ t' τ' h').2, (hmass₂ t' τ' h').2,
        if_pos (div_pos (RootConditioning.prob_pos hPpos₁ τ') hZ₁)]
  have hYF := (congrArg ENNReal.toReal hTH).trans
      (ENNReal.tsum_toReal_eq fun σ => by
        classical
        rw [Set.indicator_apply]
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα.1 ENNReal.ofReal_ne_top)
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hα.2) ENNReal.ofReal_ne_top)
        · exact ENNReal.zero_ne_top)
  have hterm : ∀ σ : G.Derivation s, (O.indicator (fun σ => ENNReal.ofReal
      (σ.prob (G.chart γ₁ m₁) / (G.derivationMeasure (G.chart γ₁ m₁) hP₁ s O).toReal) ^ α *
        ENNReal.ofReal (σ.prob (G.chart γ₂ m₂) /
          (G.derivationMeasure (G.chart γ₂ m₂) hP₂ s O).toReal) ^ (1 - α)) σ).toReal =
      O.indicator (fun σ => σ.prob (G.chart γ₁ m₁) ^ α * σ.prob (G.chart γ₂ m₂) ^ (1 - α)) σ /
        ((G.derivationMeasure (G.chart γ₁ m₁) hP₁ s O).toReal ^ α *
          (G.derivationMeasure (G.chart γ₂ m₂) hP₂ s O).toReal ^ (1 - α)) := by
    intro σ
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs
    · rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (div_nonneg (hnn₁ σ) hZ₁.le),
        ENNReal.toReal_ofReal (div_nonneg (hnn₂ σ) hZ₂.le),
        Real.div_rpow (hnn₁ σ) hZ₁.le, Real.div_rpow (hnn₂ σ) hZ₂.le, div_mul_div_comm]
    · simp
  rw [tsum_congr hterm, tsum_div_const] at hYF
  have hval₁ := (hmass₁ t τ hτ).2
  have hval₂ := (hmass₂ t τ hτ).2
  have hpos₁ := hval₁ ▸ div_pos (RootConditioning.prob_pos hPpos₁ τ) hZ₁
  refine (prob_geometricMixtureRows_of_isDrawnRows hd₁ hd₂ hα _ t).trans
    ((congrArg (fun a => a / _) (if_pos hpos₁)).trans
      ((congrArg₂ (fun a b => a / b) (congrArg₂ (fun a b => a ^ α * b ^ (1 - α))
        hval₁ hval₂) hYF).trans ?_))
  rw [Real.div_rpow (hnn₁ τ) hZ₁.le, Real.div_rpow (hnn₂ τ) hZ₂.le, div_mul_div_comm,
    div_div_div_cancel_right₀ hZpow.ne']

/-- **The escort commutes with conditioning.** Let `G` be admissible with start `s` at `γ`, `P` its
pricing at the share vector `m`, and `𝒜` an automaton whose accepted set is a nonempty `O`. The
abscissa of convergence of the posterior rows on the constrained grammar `G_𝒜` is at most the
base's; above it, or at any `θ ≥ 0` when `G_𝒜` has finitely many derivations, the escort of the
posterior gives a derivation forgetting to `τ` the mass `P(τ)^θ / Σ_{σ ∈ O} P(σ)^θ` and is the
pricing of `G_𝒜` at exactly one share vector at every positive charge; above the base's abscissa of
convergence it gives every derivation the same mass as the conditional rows of the base's escort. -/
theorem constrainedGrammar_escort_theory [Nonempty Q] (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (𝒜 : G.TreeAutomaton Q)
    {O : Set (G.Derivation s)} {decO : DecidablePred (· ∈ O)}
    (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).discoveryExponent
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) ≤
      G.discoveryExponent (G.chart γ m) s ∧
    (∀ θ : ℝ, ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
        hne)).discoveryExponent
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) < θ ∨
        (Finite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) ∧ 0 ≤ θ)) →
      (∀ (t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)))
          (τ : G.Derivation s),
          𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ →
        t.prob ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) θ) =
          τ.prob (G.chart γ m) ^ θ /
            ∑' σ : G.Derivation s, if σ ∈ O then σ.prob (G.chart γ m) ^ θ else 0) ∧
      ∀ γ' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
            hne)).IsPositiveCharge γ' →
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsShareVector
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
            ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                  m)) θ)) ∧
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chart γ'
            ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
              ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
                (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                    m)) θ)) =
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) θ ∧
        ∀ m' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).IsShareVector m' →
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chart γ' m' =
            (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                  m)) θ →
          m' = (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
            ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                  m)) θ)) ∧
    ∀ θ : ℝ, G.discoveryExponent (G.chart γ m) s < θ →
      ∀ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
        t.prob ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).escortRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) θ) =
          t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
            (G.escortRows (G.chart γ m) θ)) := by
  -- the setting
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  set hsF := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne with hhsF
  obtain ⟨hpre', -⟩ := ((𝒜.constrained_admissible s).2 hrefuse).1
  have hdrawnF := isDrawnRows_conditionalRows 𝒜 s γ m hadm hm hrefuse
  obtain ⟨hP, hZ, hmass⟩ := prob_conditionalRows_eq_div 𝒜 s γ m hadm hm hO hne
  have hPsafe := drawnChart_safe hadm false hm
  have hγG : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hdrawnG : Skeleton.IsDrawnRows G (G.chart γ m) :=
    isDrawnRows_of_laws hPsafe.1 hPsafe.2.1 hPsafe.2.2
  have hwall0 : ∀ {W : Type} [Fintype W] (K : Skeleton W) (Q' : K.ProdFun) (r : W),
      0 ≤ K.discoveryExponent Q' r := fun K Q' r => by
    rw [discoveryExponent_eq]
    exact Real.sInf_nonneg fun x hx => hx.1
  -- the forest's abscissa of convergence is at most the base's
  have h1 := discoveryExponent_conditionalRows_le 𝒜 s γ m hadm hm hO hne
  -- above the forest's abscissa of convergence, or a finite forest
  have h2 : ∀ θ : ℝ, ((𝒜.constrainedGrammar s hsF).discoveryExponent
          (𝒜.conditionalRows s hsF (G.chart γ m)) (𝒜.constrainedStart s hsF) < θ ∨
        (Finite ((𝒜.constrainedGrammar s hsF).Derivation (𝒜.constrainedStart s hsF)) ∧
          0 ≤ θ)) →
      (∀ (t : (𝒜.constrainedGrammar s hsF).Derivation (𝒜.constrainedStart s hsF))
          (τ : G.Derivation s), 𝒜.constrainedForget s hsF t = some τ →
        t.prob ((𝒜.constrainedGrammar s hsF).escortRows
            (𝒜.conditionalRows s hsF (G.chart γ m)) θ) =
          τ.prob (G.chart γ m) ^ θ /
            ∑' σ : G.Derivation s, if σ ∈ O then σ.prob (G.chart γ m) ^ θ else 0) ∧
      ∀ γ' : (𝒜.constrainedGrammar s hsF).ProdFun,
        (𝒜.constrainedGrammar s hsF).IsPositiveCharge γ' →
        (𝒜.constrainedGrammar s hsF).IsShareVector
          ((𝒜.constrainedGrammar s hsF).chartInv γ'
            ((𝒜.constrainedGrammar s hsF).escortRows
              (𝒜.conditionalRows s hsF (G.chart γ m)) θ)) ∧
        (𝒜.constrainedGrammar s hsF).chart γ'
            ((𝒜.constrainedGrammar s hsF).chartInv γ'
              ((𝒜.constrainedGrammar s hsF).escortRows
                (𝒜.conditionalRows s hsF (G.chart γ m)) θ)) =
          (𝒜.constrainedGrammar s hsF).escortRows (𝒜.conditionalRows s hsF (G.chart γ m)) θ ∧
        ∀ m' : (𝒜.constrainedGrammar s hsF).ProdFun,
          (𝒜.constrainedGrammar s hsF).IsShareVector m' →
          (𝒜.constrainedGrammar s hsF).chart γ' m' =
            (𝒜.constrainedGrammar s hsF).escortRows (𝒜.conditionalRows s hsF (G.chart γ m)) θ →
          m' = (𝒜.constrainedGrammar s hsF).chartInv γ'
            ((𝒜.constrainedGrammar s hsF).escortRows
              (𝒜.conditionalRows s hsF (G.chart γ m)) θ) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := hθ.elim (fun h => (hwall0 _ _ _).trans h.le) fun h => h.2
    obtain ⟨hfin, hchartF⟩ := poweredSum_ne_top_and_lawShares_escortRows_of_lt_or_finite
      hpre' hdrawnF hθ
    refine ⟨fun t τ h => ?_, fun γ' hγ' => ?_⟩
    · have hPpos : G.IsPositiveLaw (G.chart γ m) := hPsafe.2.1
      have hterm : ∀ σ : G.Derivation s, (O.indicator (fun σ => ENNReal.ofReal
          (σ.prob (G.chart γ m) / (G.derivationMeasure (G.chart γ m) hP s O).toReal) ^ θ)
          σ).toReal = (if σ ∈ O then σ.prob (G.chart γ m) ^ θ else 0) /
            (G.derivationMeasure (G.chart γ m) hP s O).toReal ^ θ := by
        intro σ
        rw [Set.indicator_apply]
        split_ifs
        · rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (div_nonneg
            (Derivation.prob_nonneg (fun _ _ => (hPpos _ _).le) σ) hZ.le),
            Real.div_rpow (Derivation.prob_nonneg (fun _ _ => (hPpos _ _).le) σ) hZ.le]
        · simp
      have hval := (hmass t τ h).2
      have hY := (congrArg ENNReal.toReal
        (poweredSum_conditionalRows_eq_tsum_indicator 𝒜 s γ m hadm hm hO hne hP θ)).trans
        (ENNReal.tsum_toReal_eq fun σ => by
          rw [Set.indicator_apply]
          split_ifs
          · exact ENNReal.rpow_ne_top_of_nonneg hθ0 ENNReal.ofReal_ne_top
          · exact ENNReal.zero_ne_top)
      rw [tsum_congr hterm, tsum_div_const] at hY
      refine (prob_escortRows_of_isPreconditioned hdrawnF hpre' hθ0 hfin t).trans
        ((congrArg₂ (fun a b => a ^ θ / b) hval hY).trans ?_)
      rw [Real.div_rpow (Derivation.prob_nonneg (fun _ _ => (hPpos _ _).le) τ) hZ.le,
        div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hZ θ).ne']
    · rw [← lawShares_eq_chartInv]
      exact hchartF γ' hγ'
  refine ⟨h1, h2, fun θ hθG t => ?_⟩
  have hθ0 : 0 ≤ θ := (hwall0 _ _ _).trans hθG.le
  obtain ⟨τ, hτ, -⟩ := 𝒜.constrainedForget_isSome s hrefuse t
  rw [(h2 θ (Or.inl (lt_of_le_of_lt h1 hθG))).1 t τ hτ]
  have hPpos : G.IsPositiveLaw (G.chart γ m) := hPsafe.2.1
  have hfinG : G.poweredSum (G.chart γ m) θ s ≠ ⊤ :=
    poweredSum_ne_top_of_discoveryExponent_lt hPsafe.1 hθG
  have hYpos : 0 < (G.poweredSum (G.chart γ m) θ s).toReal :=
    ENNReal.toReal_pos (BatchCollision.poweredSum_pos_of_isDrawnRows hdrawnG θ s).ne'
      hfinG
  obtain ⟨hmE, hchartE, -⟩ := lawShares_escortRows G hadm.productive hdrawnG
    hadm.preconditioned hθG hγG
  have hE : G.escortRows (G.chart γ m) θ =
      G.chart G.unitCharge (G.lawShares G.unitCharge (G.escortRows (G.chart γ m) θ)) :=
    hchartE.symm
  have hadmU : G.IsAdmissibleGrammar s G.unitCharge :=
    ⟨hadm.preconditioned, hadm.productive, hγG.isActiveCharge s⟩
  obtain ⟨hPE, -, hmassE⟩ := prob_conditionalRows_eq_div 𝒜 s G.unitCharge
    (G.lawShares G.unitCharge (G.escortRows (G.chart γ m) θ)) hadmU hmE hO hne
  have hsubE := (ChargedChartBijection.chart_mem hadm.productive hγG hmE).2.2
  have hprobE : ∀ σ : G.Derivation s, σ.prob (G.chart G.unitCharge
      (G.lawShares G.unitCharge (G.escortRows (G.chart γ m) θ))) =
        σ.prob (G.chart γ m) ^ θ / (G.poweredSum (G.chart γ m) θ s).toReal := fun σ => by
    rw [← hE]
    exact prob_escortRows_of_isPreconditioned hdrawnG hadm.preconditioned hθ0
      hfinG σ
  have hμE : (G.derivationMeasure (G.chart G.unitCharge
      (G.lawShares G.unitCharge (G.escortRows (G.chart γ m) θ))) hPE s O).toReal =
        (∑' σ : G.Derivation s, if σ ∈ O then σ.prob (G.chart γ m) ^ θ else 0) /
          (G.poweredSum (G.chart γ m) θ s).toReal := by
    rw [toReal_derivationMeasure_eq_tsum_indicator hPE hsubE, ← tsum_div_const]
    refine tsum_congr fun σ => ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact hprobE σ
    · exact (zero_div _).symm
  rw [hE, (hmassE t τ hτ).2, hμE, hprobE,
    div_div_div_cancel_right₀ hYpos.ne']

/-- **The geometric mixture commutes with conditioning.** At two admissible pricings `P₁`, `P₂` of
`G`, an automaton whose accepted set is a nonempty `O`, and `α ∈ [0, 1]`: the geometric mixture of
the two posterior rows on the constrained grammar `G_𝒜` gives every derivation the mass of the
conditional rows of the geometric mixture of `P₁` and `P₂`, and it is the pricing of `G_𝒜` at
exactly one share vector at every positive charge. -/
theorem constrainedGrammar_geometricMixture_theory [Nonempty Q] (s : V)
    (γ₁ m₁ γ₂ m₂ : G.ProdFun) (hadm₁ : G.IsAdmissibleGrammar s γ₁) (hm₁ : G.IsShareVector m₁)
    (hadm₂ : G.IsAdmissibleGrammar s γ₂) (hm₂ : G.IsShareVector m₂) (𝒜 : G.TreeAutomaton Q)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      t.prob ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
          hne)).geometricMixtureRows
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂ m₂)) α) =
        t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
          (G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α))) ∧
    ∀ γ' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
      (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsPositiveCharge γ' →
      (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsShareVector
        ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).geometricMixtureRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂
                m₂)) α)) ∧
      (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chart γ'
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
            ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
                hne)).geometricMixtureRows
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂ m₂))
              α)) =
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
            hne)).geometricMixtureRows
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂ m₂)) α ∧
      ∀ m' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsShareVector m' →
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chart γ' m' =
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).geometricMixtureRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂
                m₂)) α →
        m' = (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).chartInv γ'
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).geometricMixtureRows
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₁ m₁))
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ₂
                m₂)) α) := by
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  set hsF := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne with hhsF
  obtain ⟨-, hprod'⟩ := ((𝒜.constrained_admissible s).2 hrefuse).1
  have hd₁ := isDrawnRows_conditionalRows 𝒜 s γ₁ m₁ hadm₁ hm₁ hrefuse
  have hd₂ := isDrawnRows_conditionalRows 𝒜 s γ₂ m₂ hadm₂ hm₂ hrefuse
  refine ⟨fun t => ?_, fun γ' hγ' => ?_⟩
  · have hsafe₁ := drawnChart_safe hadm₁ false hm₁
    have hsafe₂ := drawnChart_safe hadm₂ false hm₂
    have hPpos₁ : G.IsPositiveLaw (G.chart γ₁ m₁) := hsafe₁.2.1
    have hγG : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
    have hdG₁ : Skeleton.IsDrawnRows G (G.chart γ₁ m₁) :=
      isDrawnRows_of_laws hsafe₁.1 hsafe₁.2.1 hsafe₁.2.2
    have hdG₂ : Skeleton.IsDrawnRows G (G.chart γ₂ m₂) :=
      isDrawnRows_of_laws hsafe₂.1 hsafe₂.2.1 hsafe₂.2.2
    obtain ⟨τ, hτ, -⟩ := 𝒜.constrainedForget_isSome s hrefuse t
    -- the base side
    obtain ⟨hmM, hchartM, -⟩ := geometricMixtureRows_lawShares hadm₁.productive
      hdG₁ hdG₂ hα hγG
    have hM : G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α =
        G.chart G.unitCharge (G.lawShares G.unitCharge
          (G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α)) := hchartM.symm
    have hadmU : G.IsAdmissibleGrammar s G.unitCharge :=
      ⟨hadm₁.preconditioned, hadm₁.productive, hγG.isActiveCharge s⟩
    obtain ⟨hPM, -, hmassM⟩ := prob_conditionalRows_eq_div 𝒜 s G.unitCharge _ hadmU hmM hO hne
    have hsafeM := ChargedChartBijection.chart_mem hadm₁.productive hγG hmM
    have hYG : 0 < (G.twoLawPoweredSum (G.chart γ₁ m₁) (G.chart γ₂ m₂) α s).toReal :=
      ENNReal.toReal_pos (twoLawPoweredSum_pos_of_isDrawnRows hdG₁ hdG₂ α s).ne'
        (Icc_subset_twoLawPoweredSum_ne_top_of_isDrawnRows hdG₁ hdG₂ s hα)
    have hprobM : ∀ σ : G.Derivation s, σ.prob (G.chart G.unitCharge (G.lawShares G.unitCharge
        (G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α))) =
          σ.prob (G.chart γ₁ m₁) ^ α * σ.prob (G.chart γ₂ m₂) ^ (1 - α) /
            (G.twoLawPoweredSum (G.chart γ₁ m₁) (G.chart γ₂ m₂) α s).toReal := fun σ => by
      rw [← hM, prob_geometricMixtureRows_of_isDrawnRows hdG₁ hdG₂ hα s σ,
        geometricMixtureLaw, if_pos (RootConditioning.prob_pos hPpos₁ σ)]
    have hμM : (G.derivationMeasure (G.chart G.unitCharge (G.lawShares G.unitCharge
        (G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α))) hPM s O).toReal =
          (∑' σ, O.indicator (fun σ => σ.prob (G.chart γ₁ m₁) ^ α *
            σ.prob (G.chart γ₂ m₂) ^ (1 - α)) σ) /
            (G.twoLawPoweredSum (G.chart γ₁ m₁) (G.chart γ₂ m₂) α s).toReal := by
      classical
      rw [toReal_derivationMeasure_eq_tsum_indicator hPM hsafeM.2.2, ← tsum_div_const]
      refine tsum_congr fun σ => ?_
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs
      · exact hprobM σ
      · exact (zero_div _).symm
    have hRHS : t.prob (𝒜.conditionalRows s hsF
        (G.geometricMixtureRows (G.chart γ₁ m₁) (G.chart γ₂ m₂) α)) =
          τ.prob (G.chart γ₁ m₁) ^ α * τ.prob (G.chart γ₂ m₂) ^ (1 - α) /
            ∑' σ, O.indicator (fun σ => σ.prob (G.chart γ₁ m₁) ^ α *
              σ.prob (G.chart γ₂ m₂) ^ (1 - α)) σ := by
      rw [hM, (hmassM t τ hτ).2, hμM, hprobM, div_div_div_cancel_right₀ hYG.ne']
    rw [hRHS]
    exact prob_geometricMixtureRows_conditionalRows 𝒜 s γ₁ m₁ γ₂ m₂ hadm₁ hm₁ hadm₂ hm₂ hO hne
      hα t τ hτ
  · rw [← lawShares_eq_chartInv]
    exact geometricMixtureRows_lawShares hprod' hd₁ hd₂ hα hγ'

end TreeAutomaton

end Skeleton

end PricedGrammars
