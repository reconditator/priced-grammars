/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
import PricedGrammars.Classical.InformationTheory.FiberChainRule
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.Estimation.ShareLocalAsymptoticNormality
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# What the yield keeps of a priced law

Let `G` be an admissible grammar with start `s`, charge `γ` and bodies `β`, and `P` the priced law
from `s` at a closed share vector `m` whose support is productive, on either arm
(`G.shareLaw cut γ m s`). Reading `P` through the yield gives the string law
`w ↦ P(β.stringObs s w)`. This module compares the two: the surprise and the entropy split along the
yield, the string entropy is at most the derivation entropy with equality exactly on an unambiguous
support, divergences can only shrink along the yield with equality, where the relative entropy is
finite, exactly when the parse posteriors agree at every word the first law charges, and unambiguous
bodies identify the shares from strings exactly as from derivations.

## Main results

* `PricedGrammars.Pricing.ShareIdentifiability`'s `Skeleton.isProbabilityMeasure_shareLaw_of_gated`
  — the priced law at a closed share vector with productive support is a probability law.
* `Skeleton.ofReal_derivationEntropy_drawnChart` — there the closed-form derivation entropy at the
  drawn rows is the Shannon sum of the priced law.
* `Skeleton.BodyAssignment.shareLaw_yield_chain_rule` — the chain rule at the yield, pointwise
  (derivations of positive mass) and for the entropy.
* `Skeleton.BodyAssignment.tsum_negMulLog_stringObs_le`,
  `Skeleton.BodyAssignment.tsum_negMulLog_stringObs_eq_iff` — the string entropy is at most the
  derivation entropy, with equality exactly when the bodies are unambiguous on the support of `P`.
* `Skeleton.BodyAssignment.tsum_negMulLog_stringObs_eq_iff_unambiguous` — at a share vector,
  equality exactly for unambiguous bodies.
* `Skeleton.BodyAssignment.discDiv_stringObs_le`, `Skeleton.BodyAssignment.discDiv_stringObs_eq_iff`
  — for two priced laws (any admissible charges, closed share vectors with productive support,
  arms), the divergence of the string laws is at most the relative entropy of the laws; under finite
  relative entropy, equality holds exactly when the parse posteriors agree at every word the first
  law charges.
* `Skeleton.BodyAssignment.shareLaw_stringObs_eq_iff` — under unambiguous bodies from `s`, two
  closed share vectors with productive support give the same string law exactly when they agree on
  every rule the first visits with positive probability.

## Modeling decisions

* No measure on words is formed: the string law is the table of masses `P(β.stringObs s w)`, and
  the comparisons are the fiber statements of
  `PricedGrammars.Classical.InformationTheory.FiberChainRule` at the yield map.
* The derivation entropy is the closed form `G.derivationEntropy` at the drawn rows
  `G.drawnChart cut γ m`, the rows the priced law is drawn from; it is identified with the Shannon
  sum of the law, so the entropy identities live in `[0, ∞]` with a finite left side.
* The parse posterior given `w` is `ProbabilityTheory.cond P (β.stringObs s w)`.
* The share vectors range over the closed simplex with a productive support, so a law need not
  charge every derivation; the share-vector statement is the strictly positive case.

## Scope

* Every statement asks an admissible charge (the general charge, not a special one) and closed share
  vectors with productive support on the priced arm.
* The equality case of data processing asks a finite relative entropy.
* Identification from strings asks the yield to be injective on all derivations from `s`;
  injectivity on the support of a law alone does not suffice
  (`ParsePosteriorWitness.support_injective_not_identified`), and an ambiguous grammar may still be
  identified (`StringIdentificationWitness.ambiguous_identified`); no characterisation of
  identifiability from strings is claimed.

## Tags

yield, string law, entropy, chain rule, data processing, unambiguous grammar, identifiability
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)

/-- **The derivation entropy is the Shannon sum of the priced law**: for the priced law `P` of an
admissible grammar at a closed share vector with productive support, on either arm, the closed form
at the drawn rows is `Σ_τ η(P{τ})` in `[0, ∞]`, with `η(x) = −x ln x`. -/
theorem ofReal_derivationEntropy_drawnChart {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ENNReal.ofReal (G.derivationEntropy (G.drawnChart cut γ m) s) =
      ∑' τ : G.Derivation s, ENNReal.ofReal (G.shareLaw cut γ m s {τ}).toReal.negMulLog := by
  obtain ⟨hP, -, hsub, -⟩ := drawnChart_gated_safe hadm cut hm
  have hprob := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  have hpt : ∀ τ : G.Derivation s,
      (G.shareLaw cut γ m s {τ}).toReal = Derivation.prob (G.drawnChart cut γ m) τ := by
    intro τ
    rw [shareLaw_of_isProperLaw G cut γ m s hP, RootConditioning.derivationMeasure_singleton G hP
      hsub, ENNReal.toReal_ofReal (Derivation.prob_nonneg hP.1 τ)]
  have hle : ∀ τ : G.Derivation s, Derivation.prob (G.drawnChart cut γ m) τ ≤ 1 := by
    intro τ
    rw [← hpt τ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  simp_rw [hpt]
  rw [derivationEntropy_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun τ => Real.negMulLog_nonneg (Derivation.prob_nonneg hP.1 τ) (hle τ))
    (EntropyLedger.summable_negMulLog_prob G hP hsub s)]

namespace BodyAssignment

variable {G} {T : Type*} (β : G.BodyAssignment T)


/-- **The chain rule at the yield.** For a priced law `P` of an admissible grammar with bodies, at a
closed share vector with productive support, on either arm: the surprise of a derivation of positive
mass is the surprise of its word plus the surprise of the parse given the word, and the derivation
entropy (the closed form at the drawn rows) is the string entropy plus the expected entropy of the
parse posterior, an identity in `[0, ∞]`. -/
theorem shareLaw_yield_chain_rule (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (hm : (G.cutIf cut).IsGatedClosedShare m) :
    (∀ τ : G.Derivation s, 0 < G.shareLaw cut γ m s {τ} →
      -Real.log (G.shareLaw cut γ m s {τ}).toReal =
        -Real.log (G.shareLaw cut γ m s (β.stringObs s (β.yield τ))).toReal -
          Real.log (ProbabilityTheory.cond (G.shareLaw cut γ m s)
            (β.stringObs s (β.yield τ)) {τ}).toReal) ∧
    ENNReal.ofReal (G.derivationEntropy (G.drawnChart cut γ m) s) =
      ∑' w : List T, ENNReal.ofReal
          (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog +
        ∑' w : List T, G.shareLaw cut γ m s (β.stringObs s w) *
          ∑' τ : G.Derivation s, ENNReal.ofReal
            (ProbabilityTheory.cond (G.shareLaw cut γ m s)
              (β.stringObs s w) {τ}).toReal.negMulLog := by
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  refine ⟨fun τ hτ => neg_log_measure_singleton_eq β.yield _ hτ, ?_⟩
  rw [ofReal_derivationEntropy_drawnChart G s hadm cut hm]
  exact tsum_negMulLog_eq_preimage_add_cond β.yield _

/-- **The string entropy is at most the derivation entropy**, for a priced law of an admissible
grammar at a closed share vector with productive support, on either arm. -/
theorem tsum_negMulLog_stringObs_le (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ∑' w : List T, ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog ≤
      ENNReal.ofReal (G.derivationEntropy (G.drawnChart cut γ m) s) := by
  rw [(β.shareLaw_yield_chain_rule s γ m hadm cut hm).2]
  exact le_self_add

/-- **Equal string and derivation entropies exactly on an unambiguous support**: for a priced law of
an admissible grammar at a closed share vector with productive support, on either arm, the string
entropy equals the derivation entropy exactly when distinct derivations of positive mass yield
distinct words. -/
theorem tsum_negMulLog_stringObs_eq_iff (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ∑' w : List T, ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog =
        ENNReal.ofReal (G.derivationEntropy (G.drawnChart cut γ m) s) ↔
      β.UnambiguousOn s {τ | 0 < G.shareLaw cut γ m s {τ}} := by
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  have hle := β.tsum_negMulLog_stringObs_le s γ m hadm cut hm
  have hfin : ∑' w : List T,
      ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hcancel : ∀ b : ℝ≥0∞, (∑' w : List T,
      ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog) + b =
        ∑' w : List T,
          ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog ↔ b = 0 :=
    fun b => ⟨fun h => (ENNReal.add_right_inj hfin).1 (h.trans (add_zero _).symm),
      fun h => by rw [h, add_zero]⟩
  rw [(β.shareLaw_yield_chain_rule s γ m hadm cut hm).2, eq_comm, hcancel]
  exact tsum_mul_tsum_negMulLog_cond_eq_zero_iff β.yield _

/-- **At a share vector, equal string and derivation entropies exactly for unambiguous bodies**:
a share vector of an admissible grammar gives a law charging every derivation, so its support is
every derivation from `s`. -/
theorem tsum_negMulLog_stringObs_eq_iff_unambiguous (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (hm : G.IsShareVector m) :
    ∑' w : List T, ENNReal.ofReal (G.shareLaw cut γ m s (β.stringObs s w)).toReal.negMulLog =
        ENNReal.ofReal (G.derivationEntropy (G.drawnChart cut γ m) s) ↔
      β.Unambiguous s := by
  have hg : (G.cutIf cut).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (cutIf_productive G cut hadm.productive) hm.1 hm.2
  have hsupp : {τ : G.Derivation s | 0 < G.shareLaw cut γ m s {τ}} = Set.univ :=
    Set.eq_univ_of_forall fun τ => by
      rw [Set.mem_ofPred_eq, shareLaw_singleton hadm cut hm]
      exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  rw [β.tsum_negMulLog_stringObs_eq_iff s γ m hadm cut hg, hsupp, unambiguousOn_univ_iff]

/-- **Data processing at the yield**: for two priced laws `P`, `Q` of the same grammar with the same
bodies (admissible charges, closed share vectors with productive support, either arms), the
divergence of the string laws is at most the relative entropy of the laws. -/
theorem discDiv_stringObs_le (γ m γ' m' : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hadm' : G.IsAdmissibleGrammar s γ') (cut cut' : Bool)
    (hm : (G.cutIf cut).IsGatedClosedShare m) (hm' : (G.cutIf cut').IsGatedClosedShare m') :
    InformationTheory.discDiv (fun w : List T => G.shareLaw cut γ m s (β.stringObs s w))
        (fun w => G.shareLaw cut' γ' m' s (β.stringObs s w)) ≤
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cut' γ' m' s) := by
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm' cut' hm'
  rw [discreteRelEntropy_eq]
  simp_rw [show ∀ (P : Measure (G.Derivation s)) (w : List T), P (β.stringObs s w) =
      coverSum (fun τ => P {τ}) β.yield w from
    fun P w => measure_preimage_singleton_eq_coverSum _ _ _]
  exact discDiv_coverSum_le _ _ _ (by rw [tsum_measure_singleton]; exact measure_ne_top _ _)
    (by rw [tsum_measure_singleton]; exact measure_ne_top _ _)

/-- **The equality case of data processing at the yield**: for two priced laws `P`, `Q` of the same
grammar with the same bodies (admissible charges, closed share vectors with productive support,
either arms), the relative entropy of `P` from `Q` finite, the divergence of the string laws equals
the relative entropy of the laws exactly when the parse posteriors `P(· | w)`, `Q(· | w)` agree at
every word charged by `P`. -/
theorem discDiv_stringObs_eq_iff (γ m γ' m' : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hadm' : G.IsAdmissibleGrammar s γ') (cut cut' : Bool)
    (hm : (G.cutIf cut).IsGatedClosedShare m) (hm' : (G.cutIf cut').IsGatedClosedShare m')
    (hfin : InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
      (G.shareLaw cut' γ' m' s) ≠ ⊤) :
    InformationTheory.discDiv (fun w : List T => G.shareLaw cut γ m s (β.stringObs s w))
          (fun w => G.shareLaw cut' γ' m' s (β.stringObs s w)) =
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cut' γ' m' s) ↔
      ∀ w : List T, 0 < G.shareLaw cut γ m s (β.stringObs s w) →
        ProbabilityTheory.cond (G.shareLaw cut γ m s) (β.stringObs s w) =
          ProbabilityTheory.cond (G.shareLaw cut' γ' m' s) (β.stringObs s w) := by
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm cut hm
  have := isProbabilityMeasure_shareLaw_of_gated G s hadm' cut' hm'
  exact discDiv_preimage_eq_iff_cond_eq β.yield _ _ hfin

/-- **Identification of shares from strings under unambiguous bodies**: when the yield is injective
on the derivations from `s`, at an admissible charge, on either arm, two closed share vectors with
productive support give the same string law exactly when they agree on every rule the first visits
with positive probability, the identified set of identification from complete derivations
(`Skeleton.shareLaw_identifiability`). -/
theorem shareLaw_stringObs_eq_iff (hβ : β.Unambiguous s) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m' : G.ProdFun)
    (hm : (G.cutIf cut).IsGatedClosedShare m) (hm' : (G.cutIf cut).IsGatedClosedShare m') :
    (∀ w : List T, G.shareLaw cut γ m s (β.stringObs s w) =
        G.shareLaw cut γ m' s (β.stringObs s w)) ↔
      ∀ R, 0 < G.shareLaw cut γ m s {τ | 0 < τ.visitCount R} →
        ∀ p : G.Production R, m R p = m' R p := by
  rw [← (shareLaw_identifiability G s γ hadm cut).1 m m' hm hm']
  refine ⟨fun h => ?_, fun h w => by rw [h]⟩
  rw [Measure.ext_iff_singleton]
  intro τ
  have hO : β.stringObs s (β.yield τ) = {τ} :=
    Set.ext fun σ => ⟨fun hσ => hβ hσ, fun hσ => by rw [hσ]; rfl⟩
  rw [← hO]
  exact h _

end BodyAssignment

end Skeleton

end PricedGrammars
