/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# Mixing two pricings makes siblings dependent

Take two priced laws on one skeleton, `P` and `Q` (pricing outputs at any charges and share vectors,
or the drawn rows of cut pricings), and a proportion `λ ∈ (0, 1)`. The arithmetic mixture
`ν = λ·μ_P + (1 − λ)·μ_Q` of their derivation laws from a start `s` is a law named by a formula on
whole derivations; no row of either pricing is touched. Pick a production `p` of a rule reachable
from `s` and two distinct references `i`, `j` of `p`, and suppose the rows of `P` and `Q` differ
somewhere below the rule of `i` and somewhere below the rule of `j`. Then, at the first node
applying `p` in pre-order, the sub-derivations at `i` and `j` are dependent under `ν`: the sibling
mutual information of the indicators of some two sets of derivations is positive. Every derivation
law of proper rows, subcritical or not, has sibling mutual information zero, so `ν` is the law of no
proper row assignment, in particular of no share vector at any charge.

The mechanism: under each of `μ_P`, `μ_Q` the event that some node applies `p` has positive
probability, and given it the sub-derivations at the two references are independent with the laws
from their rules. The conditioned mixture is therefore a mixture of two product laws with both
proportions positive, and two indicators whose means differ between the components have covariance
`w(1 − w)(P(E) − Q(E))(P(F) − Q(F)) ≠ 0`.

## Main results

* `Skeleton.derivationMeasure_selectedApplies_preorderSelection_ne_zero` — under proper,
  strictly positive, subcritical rows, some node applies a given production of a rule reachable
  from the start with positive probability.
* `Skeleton.exists_derivationMeasure_singleton_ne` — under proper subcritical rows `P`, `Q`
  with `P` strictly positive, rows that differ at a rule reachable from `S` give some derivation
  from `S` different masses.
* `Skeleton.exists_siblingMutualInfo_mix_pos`, `Skeleton.mixture_not_singleton_eq_prob` — the
  statement above: positive sibling mutual information of the mixture at indicators of some sets of
  derivations, and at every proper rows some derivation has another mass under the mixture than
  under the rows.
* `Skeleton.mixture_ne_derivationMeasure` — so the mixture differs from the measure
  `Skeleton.derivationMeasure` of every proper rows.

## Modeling decisions

* **The two laws are priced laws** (`Skeleton.IsDrawnRows`: a pricing output of a priced
  grammar or the drawn rows of a cut pricing) on a skeleton; the properness proofs
  are the typing arguments of the derivation laws. Priced laws are strictly positive and
  subcritical, which supplies the positive mass of the selection event and the positive expected
  visits that separate the laws.
* **The law of proper rows `A`** is read by its masses, `μ {τ} = ENNReal.ofReal (τ.prob A)`, at
  subcritical, critical and supercritical rows alike. The measure
  `Skeleton.derivationMeasure A hA s` has these masses at subcritical rows and is the zero measure
  at all others.
* **The mixture is a measure, not a row assignment**: `ofReal λ • μ_P + ofReal (1 − λ) • μ_Q` on
  the derivations from `s`. It is read, never installed.
* **The selection** is the pre-order-first node applying `p` (`preorderSelection`), whose event is
  that some node applies `p` (`selectedApplies_preorderSelection`); the readings are indicators of
  `Sigma.mk S '' E`, i.e. of a set `E` of derivations from the referenced rule. The proof takes
  singletons as the separating sets, found by comparing the two laws from each referenced rule.
* **Mutual information** is the `SiblingInformation.mutualInfo` (Mathlib's `klDiv` of the
  joint law from the product of the marginals); its positivity under a mixture of two product laws
  is `SiblingInformation.mutualInfo_mix_pos`, and conditioning the mixture on the selection event
  is `SiblingInformation.cond_add_smul`.
* "Reachable" is `reachSet`, the rule itself included.

## Scope

Positivity is proved, not a value or a lower bound of the mutual information. The statements assume
that the rows differ below BOTH references. Which mixtures not covered here are laws of proper rows
is not addressed (a mixture of terminal rows on a one-rule skeleton is again a pricing, see
`MixtureSiblingWitness.mixture_pricing_witness`).

## Tags

arithmetic mixture, sibling mutual information, independence, derivation law, pricing
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PricedGrammars


namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Some node applies a production of a reachable rule, with positive probability**, under
proper, strictly positive, subcritical rows. -/
theorem derivationMeasure_selectedApplies_preorderSelection_ne_zero {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    {s R : V} (hR : G.Reach s R) (p : G.Production R) :
    G.derivationMeasure P hPp s (G.selectedApplies (G.preorderSelection s p) p) ≠ 0 := by
  rw [selectedApplies_preorderSelection]
  intro h0
  have hpos : 0 < G.expectedUses P hPp s p := by
    rw [VisitationNeumann.expectedUses_eq_expectedVisits_mul G hPp hPsub]
    exact mul_pos (DivergenceRigidity.expectedVisits_pos_of_reach hPp hPpos hPsub hR) (hPpos R p)
  rw [expectedUses_eq] at hpos
  have hae : ∀ᵐ τ ∂G.derivationMeasure P hPp s,
      (τ.useCount ⟨R, p⟩ : ℝ≥0∞) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    simp only [Derivation.useCount, Nat.cast_eq_zero, Multiset.count_eq_zero]
    exact hτ
  rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Distinct rows below a rule give distinct derivation laws from it**: under proper,
subcritical rows `P`, `Q` with `P` strictly positive, if the rows differ at a production of a rule
reachable from `S`, some derivation from `S` gets different masses. -/
theorem exists_derivationMeasure_singleton_ne {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {S : V}
    (h : ∃ R ∈ G.reachSet S, ∃ q : G.Production R, P R q ≠ Q R q) :
    ∃ τ : G.Derivation S, G.derivationMeasure P hPp S {τ} ≠ G.derivationMeasure Q hQp S {τ} := by
  obtain ⟨R, hR, q, hq⟩ := h
  by_contra hall
  push Not at hall
  have heq : G.derivationMeasure P hPp S = G.derivationMeasure Q hQp S :=
    Measure.ext_iff_singleton.mpr hall
  exact hq (rows_eq_of_derivationMeasure_eq hPp hPsub hQp hQsub heq
    (DivergenceRigidity.expectedVisits_pos_of_reach hPp hPpos hPsub
      ((G.mem_reachSet).mp hR)) q)

/-- **Mixing two pricings makes siblings dependent.** On a skeleton, let `P`, `Q`
be priced laws and `λ ∈ (0, 1)`. For a production `p` of a rule reachable from `s` and two distinct
references `i`, `j` of `p` such that the rows of `P` and `Q` differ at some rule reachable from the
rule of `i` and at some rule reachable from the rule of `j`, the arithmetic mixture of the two
derivation laws from `s` has positive sibling mutual information, at the pre-order-first node
applying `p`, between the indicators of some sets of derivations from the rules of `i` and `j`. -/
theorem exists_siblingMutualInfo_mix_pos (P Q : G.ProdFun)
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q)
    (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q) (s : V) (lam : ℝ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (R₀ : V) (hR₀ : R₀ ∈ G.reachSet s) (p : G.Production R₀)
    (i j : Σ S : V, Fin (G.mult R₀ p S)) (hij : i ≠ j)
    (hi : ∃ R ∈ G.reachSet i.1, ∃ q : G.Production R, P R q ≠ Q R q)
    (hj : ∃ R ∈ G.reachSet j.1, ∃ q : G.Production R, P R q ≠ Q R q) :
    ∃ (E : Set (G.Derivation i.1)) (F : Set (G.Derivation j.1)),
      0 < G.siblingMutualInfo
        (ENNReal.ofReal lam • G.derivationMeasure P hPp s +
          ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s)
        (G.preorderSelection s p) p i j
        ((Sigma.mk i.1 '' E).indicator 1) ((Sigma.mk j.1 '' F).indicator 1) := by
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hPsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hQsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hR := (G.mem_reachSet).mp hR₀
  set μP := G.derivationMeasure P hPp s with hμP
  set μQ := G.derivationMeasure Q hQp s with hμQ
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hP hPp s
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  set A := G.selectedApplies (G.preorderSelection s p) p with hA
  have hAP : μP A ≠ 0 :=
    derivationMeasure_selectedApplies_preorderSelection_ne_zero hPp hPpos hPsub hR p
  have hAQ : μQ A ≠ 0 :=
    derivationMeasure_selectedApplies_preorderSelection_ne_zero hQp hQpos hQsub hR p
  obtain ⟨σ, hσ⟩ := exists_derivationMeasure_singleton_ne hPp hPpos hPsub hQp hQsub hi
  obtain ⟨ω, hω⟩ := exists_derivationMeasure_singleton_ne hPp hPpos hPsub hQp hQsub hj
  have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam.1).ne'
  have hl1 : ENNReal.ofReal (1 - lam) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith [hlam.2])).ne'
  have hpos : 0 < G.siblingMutualInfo
      (ENNReal.ofReal lam • μP + ENNReal.ofReal (1 - lam) • μQ)
      (G.preorderSelection s p) p i j
      ((Sigma.mk i.1 '' {σ}).indicator 1) ((Sigma.mk j.1 '' {ω}).indicator 1) := by
    set c := (ENNReal.ofReal lam • μP + ENNReal.ofReal (1 - lam) • μQ) A with hc
    have hc0 : c ≠ 0 := by
      rw [hc, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact fun h => mul_ne_zero hl0 hAP (add_eq_zero.mp h).1
    have hctop : c ≠ ⊤ := by
      rw [hc, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      finiteness
    have := cond_isProbabilityMeasure (μ := μP) hAP
    have := cond_isProbabilityMeasure (μ := μQ) hAQ
    rw [siblingMutualInfo_eq, SiblingInformation.cond_add_smul μP μQ _ _ MeasurableSet.of_discrete]
    have hmarg : ∀ (Q₁ : G.ProdFun) (hQ₁ : G.IsProperLaw Q₁)
        (hE : G.derivationMeasure Q₁ hQ₁ s A ≠ 0) (k : Σ S : V, Fin (G.mult R₀ p S))
        (τ : G.Derivation k.1),
        (G.derivationMeasure Q₁ hQ₁ s)[|A]
            ((fun x => ((Sigma.mk k.1 '' {τ}).indicator 1 (G.selectedChild
              (G.preorderSelection s p) k x) : ℝ)) ⁻¹' {1}) =
          G.derivationMeasure Q₁ hQ₁ k.1 {τ} := by
      intro Q₁ hQ₁ hE k τ
      have hpre : (fun x => ((Sigma.mk k.1 '' {τ}).indicator 1 (G.selectedChild
          (G.preorderSelection s p) k x) : ℝ)) ⁻¹' {1} =
          G.selectedChild (G.preorderSelection s p) k ⁻¹' (Sigma.mk k.1 '' {τ}) := by
        ext x
        rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hx : G.selectedChild (G.preorderSelection s p) k x ∈ Sigma.mk k.1 '' {τ}
        · rw [Set.indicator_of_mem hx]
          exact ⟨fun _ => hx, fun _ => rfl⟩
        · rw [Set.indicator_of_notMem hx]
          exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hx⟩
      rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        map_selectedChild_cond Q₁ hQ₁ _ p hE k,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Set.preimage_image_eq _ sigma_mk_injective]
    set f : (Σ T : V, G.Derivation T) → ℝ := (Sigma.mk i.1 '' {σ}).indicator 1 with hf
    set g : (Σ T : V, G.Derivation T) → ℝ := (Sigma.mk j.1 '' {ω}).indicator 1 with hg
    refine SiblingInformation.mutualInfo_mix_pos
      (X := f ∘ G.selectedChild (G.preorderSelection s p) i)
      (Y := g ∘ G.selectedChild (G.preorderSelection s p) j) Measurable.of_discrete
      Measurable.of_discrete
      ((indepFun_selectedChild_cond P hPp _ p hAP hij).comp (Measurable.of_discrete (f := f))
        (Measurable.of_discrete (f := g)))
      ((indepFun_selectedChild_cond Q hQp _ p hAQ hij).comp (Measurable.of_discrete (f := f))
        (Measurable.of_discrete (f := g))) ?_ ?_ ?_ ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr hctop) hl0) hAP
    · exact mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr hctop) hl1) hAQ
    · rw [mul_assoc, mul_assoc, ← mul_add]
      convert ENNReal.inv_mul_cancel hc0 hctop using 2
      simp only [hc, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hA]
    · exact (hmarg P hPp hAP i σ).trans_ne (hσ.trans_eq (hmarg Q hQp hAQ i σ).symm)
    · exact (hmarg P hPp hAP j ω).trans_ne (hω.trans_eq (hmarg Q hQp hAQ j ω).symm)
  exact ⟨{σ}, {ω}, hpos⟩

/-- **The mixture of two pricings has the masses of no proper rows** when their rows differ below
two distinct references of a production of a reachable rule: at every proper rows `A`, subcritical
or not, some derivation has a mass under the mixture other than its mass under `A`. Here `P` and `Q`
are priced laws, `0 < λ < 1`, and the mixture is that of their derivation laws from `s` with weights
`λ` and `1 − λ`. -/
theorem mixture_not_singleton_eq_prob (P Q : G.ProdFun)
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q)
    (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q) (s : V) (lam : ℝ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (R₀ : V) (hR₀ : R₀ ∈ G.reachSet s) (p : G.Production R₀)
    (i j : Σ S : V, Fin (G.mult R₀ p S)) (hij : i ≠ j)
    (hi : ∃ R ∈ G.reachSet i.1, ∃ q : G.Production R, P R q ≠ Q R q)
    (hj : ∃ R ∈ G.reachSet j.1, ∃ q : G.Production R, P R q ≠ Q R q) :
    ∀ A : G.ProdFun, G.IsProperLaw A →
      ¬ ∀ τ : G.Derivation s,
        (ENNReal.ofReal lam • G.derivationMeasure P hPp s +
          ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s) {τ} =
            ENNReal.ofReal (τ.prob A) := by
  obtain ⟨E, F, hpos⟩ :=
    exists_siblingMutualInfo_mix_pos P Q hP hQ hPp hQp s lam hlam R₀ hR₀ p i j hij hi hj
  exact not_singleton_eq_prob_of_siblingMutualInfo_pos _ ⟨_, _, p, i, j, _, _, hij, hpos⟩

/-- **The mixture of two pricings is no derivation law.** For priced laws `P`, `Q` and `λ ∈ (0, 1)`,
let `p` be a production of a rule reachable from `s` with two distinct references such that the rows
of `P` and `Q` differ at some rule reachable from the rule of each. Then the arithmetic mixture,
with weights `λ` and `1 − λ`, of the two derivation laws from `s` is the derivation law of no proper
row assignment. -/
theorem mixture_ne_derivationMeasure (P Q : G.ProdFun)
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q)
    (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q) (s : V) (lam : ℝ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (R₀ : V) (hR₀ : R₀ ∈ G.reachSet s) (p : G.Production R₀)
    (i j : Σ S : V, Fin (G.mult R₀ p S)) (hij : i ≠ j)
    (hi : ∃ R ∈ G.reachSet i.1, ∃ q : G.Production R, P R q ≠ Q R q)
    (hj : ∃ R ∈ G.reachSet j.1, ∃ q : G.Production R, P R q ≠ Q R q) :
    ∀ (Q' : G.ProdFun) (hQ'p : G.IsProperLaw Q'),
      ENNReal.ofReal lam • G.derivationMeasure P hPp s +
          ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s ≠
        G.derivationMeasure Q' hQ'p s := by
  intro Q' hQ'p h
  refine mixture_not_singleton_eq_prob P Q hP hQ hPp hQp s lam hlam R₀ hR₀ p i j hij hi hj Q' hQ'p
    (singleton_eq_prob_of_eq_derivationMeasure hQ'p (fun h0 => ?_) h)
  have hprob := BatchCollision.isProbabilityMeasure_derivationMeasure hP hPp s
  have hu := congrArg (fun m : Measure (G.Derivation s) => m Set.univ) h0
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    Measure.coe_zero, Pi.zero_apply, add_eq_zero, ENNReal.ofReal_eq_zero] at hu
  exact absurd hu.1 (not_le.2 hlam.1)

end Skeleton

end PricedGrammars
