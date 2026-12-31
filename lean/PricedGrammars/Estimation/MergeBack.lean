/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.Refinement
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Classical.InformationTheory.JeffreyRule
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.RefinementForgetting

/-!
# The merge back: forgetting the copies of a refinement, measured

Let `G'` refine `G` (`GrammarCoarsening.Refinement`) and let `m'` be a gated closed share vector of
`G'` with pricing output `P'`. Forgetting the copies carries the law of `P'` to a law `μ` on the
derivations of `G` (the *forgotten law*). This file proves that `μ` is a probability law of finite
mean size whose expected uses are the fibre totals of the fine expected uses, and studies the *merge
back*: the maximisation step of `G`'s priced skeleton at `μ` (the share map at the expected counts
`N_μ`, base shares on the rules `μ` never visits). The merge back is a gated closed share vector
priced by its mask; it maximises the expected complete-data score and is the unique maximiser
keeping the base shares off the visited rules; it is the closest pricing of `G` to `μ` in relative
entropy; it reproduces `μ` and the fine fit when the copies `P'` visits agree; and in general its
distance from `μ` is at most the *spread of the copies*, the visit-weighted divergence of each
visited copy's fibre totals from the merge back's rows, which vanishes exactly when the visited
copies agree. The spread is that distance plus the mean, over the forgotten derivation, of the
divergence between two laws of the copies given it. Share mixtures of the copies' rows are closed
share vectors, share vectors that price safely when `m'` is one, and, when gated, are measured the
same way and are never closer than the merge back.

## Main results

* `Skeleton.discreteRelEntropy_derivationMeasure_eq_add_of_pos` — for a probability law of finite
  mean size and proper rows `Y` (subcritical) and `Z` positive on the productions the law uses, with
  a nonnegative expected log-ratio, `KL(μ ‖ P_Y)` splits as the divergence from the likelihoods of
  `Z`, the expected log-ratio, and the missing mass.
* `Skeleton.discreteRelEntropy_rowsMeasure_le_of_countRatio` — for a probability law of finite mean
  size, proper subcritical rows that are its count ratios on the rules it visits are the closest
  among proper subcritical rows.
* `Skeleton.discreteRelEntropy_derivationMeasure_eq_sum_treeLawVisitation` — the divergence of two
  proper subcritical laws is the visit-weighted row divergence (second rows positive where the first
  are, on the visited rules).
* `Skeleton.arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize` — at an admissible grammar,
  on either arm, the laws of gated closed share vectors are probability laws of finite mean size.
* `Refinement.map_forgetDerivation_theory`, `Refinement.expectedCountsUnder_map_forgetDerivation`,
  `Refinement.hasFiniteMeanSize_map_forgetDerivation`, `Refinement.expectedCountsUnder_forgotten_eq`
  — the forgotten law and its expected uses.
* `Refinement.exists_imgProd_eq`, `Refinement.prodFiberTotal_mul_eq`,
  `Refinement.fiberCount_eq_div_ruleMass` — every copy of a rule has a production over each
  production of the rule, and the fibre sums of visit-weighted rows whose visited copies agree.
* `Refinement.exists_split_sum_treeLawVisitation_eq`, `Refinement.mergeBack_spread_eq` — the
  spread as an identity: the divergence of the fine law from the law of the coarse rows split within
  each fibre as the fine rows split it, which is the divergence of the forgotten laws plus the mean
  divergence of the conditional laws given the forgotten derivation.
* `Refinement.prodFiberTotal_mul_pos` — a visited copy's positive fibre total is counted.
* `Refinement.discreteRelEntropy_map_forgetDerivation_le` — forgetting a proper subcritical fine
  law loses at most the spread of the copies from any proper subcritical rows of `G`.
* `Refinement.mergeBack_closest`, `Refinement.fiberCount_eq_mergeBack_repricedOutput`,
  `Refinement.mergeBack_exact`, `Refinement.mergeBack_spread` — the merge back at a gated closed
  share vector of the refinement (admissible grammars, either arm of each, base shares a share
  vector): closest, exact when the visited copies agree, measured by the spread.
* `Refinement.sum_copyMixture`, `Refinement.isShareVector_copyMixture`,
  `Refinement.copyMixture_theory` — share mixtures of the copies' rows.
* `Refinement.map_posteriorMix_fiberData`, `Refinement.observationLikelihood_fiberData` — along
  every refinement, forgetting the posterior mixture given the fibre data is the posterior mixture
  of the forgotten law given the data, and the observed likelihood on the fibre data is that of the
  forgotten law on the data.

## Modeling decisions

* **Nothing is installed but shares.** The merge back is the maximisation step
  (`Skeleton.mStep`, `Skeleton.cutMStep`; its theory at a law of finite mean size is
  `Skeleton.arm_mStep_theory`) read at the expected counts of the forgotten law; share
  mixtures mix share vectors. Laws enter only as pricing outputs and their derivation laws,
  measured. The comparison rows of the spread (the rows of `G` split within each fibre as the fine
  output splits it) are given by an existence statement with their values, not by a definition.
* **Divergences in `ℝ≥0∞`.** `KL` is `InformationTheory.discreteRelEntropy`, the sum of the
  nonnegative integrand `klTerm`; row divergences are sums of `klTerm`. No finiteness of the
  entropy of the forgotten law is assumed.
* **The score through its exponential.** The expected complete-data score is read as
  `Π_R Π_p P_{γ,m}(p|R)^{N(p)}` with `0^0 = 1`, as in the M-step's characterisation.
* **Arms.** Statements on the arm flags read the library's `bif`/`if` forms of the laws, fits and
  maximisation steps of the priced skeletons.

## Scope

The divergence bounds need the rows compared to be proper and subcritical (true of every pricing
output of a gated closed share vector at an admissible grammar). The spread is an upper bound on the
loss, and it exceeds the loss by the mean divergence of the conditional laws
(`Refinement.mergeBack_spread_eq`). Admissibility of both grammars is a hypothesis wherever the
pricing of a share vector is read. The round on the coarse grammar at the forgotten posterior can
have a lower fit than the refinement (`SplitMergeWitness.mergeBack_fit_lt_of_complete`, in
`Witness/SplitMergeWitness`).

## Tags

refinement, merge back, forgotten law, M-step, relative entropy, data processing, spread of the
copies, share mixture
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

open InformationTheory in
/-- **The divergence from a law of rows, against a second table of rows**, without positivity of
the rows off the support of the law `μ`: for a probability law `μ` of finite mean size and proper
rows `Y` (subcritical) and `Z`, both positive on every production `μ` uses in expectation, with a
nonnegative expected log-ratio, `KL_s(μ ‖ P_Y)` is the divergence of `μ` from the likelihoods of
`Z`, plus the expected log-ratio `Σ_p N_μ(p)·(ln Z(p) − ln Y(p))`, plus the mass the likelihoods
of `Z` miss. -/
theorem discreteRelEntropy_derivationMeasure_eq_add_of_pos (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) {Y Z : G.ProdFun}
    (hY : G.IsProperLaw Y) (hYsub : G.IsSubcriticalLaw Y) (hZ : G.IsProperLaw Z)
    (hYpos : ∀ T (p : G.Production T), 0 < G.expectedCountsUnder μ T p → 0 < Y T p)
    (hZpos : ∀ T (p : G.Production T), 0 < G.expectedCountsUnder μ T p → 0 < Z T p)
    (hnn : 0 ≤ ∑ T, ∑ p : G.Production T,
      G.expectedCountsUnder μ T p * (Real.log (Z T p) - Real.log (Y T p))) :
    discreteRelEntropy μ (G.derivationMeasure Y hY s) =
      discDiv (fun τ => μ {τ}) (fun τ => ENNReal.ofReal (τ.prob Z)) +
        ENNReal.ofReal (∑ T, ∑ p : G.Production T,
          G.expectedCountsUnder μ T p * (Real.log (Z T p) - Real.log (Y T p))) +
        ENNReal.ofReal (1 - ∑' τ : G.Derivation s, τ.prob Z) := by
  set U := G.expectedCountsUnder μ with hUdef
  have hsum : ∀ T (p : G.Production T),
      HasSum (fun τ => (μ {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ)) (U T p) := fun T p =>
    hasSum_toReal_mul_useCount μ p (lintegral_derivProductionCount_ne_top μ hμ p)
  have hused : ∀ τ : G.Derivation s, 0 < (μ {τ}).toReal →
      ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < U T p := fun τ hτ T p hc =>
    lt_of_lt_of_le (mul_pos hτ (by exact_mod_cast hc))
      (le_hasSum (hsum T p) τ fun σ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  have := isProbabilityMeasure_derivationMeasure hY hYsub s
  have hYsing : ∀ τ : G.Derivation s, G.derivationMeasure Y hY s {τ} =
      ENNReal.ofReal (τ.prob Y) := fun τ =>
    RootConditioning.derivationMeasure_singleton G hY hYsub τ
  have hys : HasSum (fun τ : G.Derivation s => τ.prob Y) 1 := by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton (G.derivationMeasure Y hY s)
    have h := ENNReal.hasSum_toReal (h1.symm ▸ ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun τ => measure_ne_top _ _, h1, ENNReal.toReal_one] at h
    exact h.congr_fun fun τ => by
      rw [hYsing, ENNReal.toReal_ofReal (Derivation.prob_nonneg hY.1 τ)]
  have hZtop : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_ofReal_prob_le_one hZ s)
  have hzs : Summable fun τ : G.Derivation s => τ.prob Z :=
    (ENNReal.summable_toReal hZtop).congr fun τ =>
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hZ.1 τ)
  have hz1 : ∑' τ : G.Derivation s, τ.prob Z ≤ 1 := by
    rw [← tsum_congr fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hZ.1 τ),
      ← ENNReal.tsum_toReal_eq fun τ => ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((tsum_ofReal_prob_le_one hZ s).trans_eq ENNReal.ofReal_one.symm)
  set w : G.ProdFun := fun T p => Real.log (Z T p) - Real.log (Y T p)
  have hxL : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal *
      ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * w T p)
      (∑ T, ∑ p : G.Production T, U T p * w T p) := by
    have h := hasSum_sum fun T (_ : T ∈ Finset.univ) =>
      hasSum_sum fun p (_ : p ∈ Finset.univ) => (hsum T p).mul_right (w T p)
    refine h.congr_fun fun τ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
  -- the support of the likelihoods of `Y`
  set T₀ : Set (G.Derivation s) := {τ | 0 < τ.prob Y} with hT₀
  have hxy : ∀ τ : G.Derivation s, 0 < (μ {τ}).toReal → τ ∈ T₀ := fun τ hτ =>
    Derivation.prob_pos_of_useCount fun T p hc => hYpos T p (hused τ hτ T p hc)
  have hx0 : ∀ τ : G.Derivation s, τ ∉ T₀ → (μ {τ}).toReal = 0 := fun τ hτ =>
    le_antisymm (not_lt.1 fun h => hτ (hxy τ h)) ENNReal.toReal_nonneg
  have hy0 : ∀ τ : G.Derivation s, τ ∉ T₀ → τ.prob Y = 0 := fun τ hτ =>
    le_antisymm (not_lt.1 hτ) (Derivation.prob_nonneg hY.1 τ)
  have hxL0 : Function.support (fun τ : G.Derivation s => (μ {τ}).toReal *
      ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * w T p) ⊆ T₀ := fun τ hτ => by
    by_contra h
    exact hτ (by simp only [hx0 τ h, zero_mul])
  have hys0 : Function.support (fun τ : G.Derivation s => τ.prob Y) ⊆ T₀ := fun τ hτ => by
    by_contra h
    exact hτ (hy0 τ h)
  have key := InformationTheory.tsum_klTerm_eq_add (T := T₀)
    (x := fun t => (μ {t.1}).toReal) (y := fun t => t.1.prob Y) (z := fun t => t.1.prob Z)
    (L := fun t => ∑ T, ∑ p : G.Production T, (t.1.useCount ⟨T, p⟩ : ℝ) * w T p)
    (fun t => ENNReal.toReal_nonneg) (fun t => t.2)
    ((hasSum_subtype_iff_of_support_subset hys0).2 hys)
    (fun t => Derivation.prob_nonneg hZ.1 _) (hzs.subtype _)
    ((hzs.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun τ _ => Derivation.prob_nonneg hZ.1 τ) (fun _ => le_rfl) hzs |>.trans hz1)
    (fun t ht => Derivation.prob_pos_of_useCount fun T p hc => hZpos T p (hused t.1 ht T p hc))
    (fun t ht => by
      exact Derivation.log_prob_sub_log_prob_eq_sum (fun T p hc => hYpos T p (hused t.1 ht T p hc))
        fun T p hc => hZpos T p (hused t.1 ht T p hc))
    (hxL.summable.subtype _)
    (by rw [tsum_subtype_eq_of_support_subset hxL0, hxL.tsum_eq]; exact hnn)
  have hsplit : ∀ f : G.Derivation s → ℝ≥0∞,
      ∑' τ, f τ = ∑' t : T₀, f t + ∑' t : (T₀ᶜ : Set (G.Derivation s)), f t := fun f =>
    (ENNReal.summable.tsum_add_tsum_compl ENNReal.summable).symm
  rw [discreteRelEntropy_eq, discDiv, discDiv, hsplit, hsplit (fun τ => klTerm _ _)]
  have hc1 : ∑' t : (T₀ᶜ : Set (G.Derivation s)),
      klTerm (μ {t.1}).toReal ((G.derivationMeasure Y hY s) {t.1}).toReal = 0 :=
    ENNReal.tsum_eq_zero.2 fun t => by
      rw [hYsing, hy0 t.1 t.2, hx0 t.1 t.2, ENNReal.ofReal_zero, ENNReal.toReal_zero]
      exact klTerm_self_eq_zero le_rfl
  have hc2 : ∑' t : (T₀ᶜ : Set (G.Derivation s)),
      klTerm (μ {t.1}).toReal (ENNReal.ofReal (t.1.prob Z)).toReal =
        ENNReal.ofReal (∑' t : (T₀ᶜ : Set (G.Derivation s)), t.1.prob Z) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun t => Derivation.prob_nonneg hZ.1 _) (hzs.subtype _)]
    exact tsum_congr fun t => by
      rw [hx0 t.1 t.2, ENNReal.toReal_ofReal (Derivation.prob_nonneg hZ.1 _),
        klTerm_of_nonpos le_rfl]
  have hc0 : ∑' t : T₀, klTerm (μ {t.1}).toReal ((G.derivationMeasure Y hY s) {t.1}).toReal =
      ∑' t : T₀, klTerm (μ {t.1}).toReal (t.1.prob Y) := tsum_congr fun t => by
    rw [hYsing, ENNReal.toReal_ofReal (Derivation.prob_nonneg hY.1 _)]
  have hc0' : ∑' t : T₀, klTerm (μ {t.1}).toReal (ENNReal.ofReal (t.1.prob Z)).toReal =
      ∑' t : T₀, klTerm (μ {t.1}).toReal (t.1.prob Z) := tsum_congr fun t => by
    rw [ENNReal.toReal_ofReal (Derivation.prob_nonneg hZ.1 _)]
  rw [hc1, hc2, hc0, hc0', add_zero, key, tsum_subtype_eq_of_support_subset hxL0, hxL.tsum_eq]
  have hzsplit : ∑' t : T₀, t.1.prob Z + ∑' t : (T₀ᶜ : Set (G.Derivation s)), t.1.prob Z =
      ∑' τ : G.Derivation s, τ.prob Z := (hzs.subtype _).tsum_add_tsum_compl (hzs.subtype _)
  have hnnc : 0 ≤ ∑' t : (T₀ᶜ : Set (G.Derivation s)), t.1.prob Z :=
    tsum_nonneg fun t => Derivation.prob_nonneg hZ.1 _
  have h1 : 1 - ∑' t : T₀, t.1.prob Z =
      ∑' t : (T₀ᶜ : Set (G.Derivation s)), t.1.prob Z + (1 - ∑' τ : G.Derivation s, τ.prob Z) := by
    linarith
  rw [h1, ENNReal.ofReal_add hnnc (by linarith)]
  ac_rfl

open InformationTheory in
/-- **The count rows are the closest rows**: for a probability law `μ` of finite mean size, rows
`P₁` that are the count ratios `N_μ(p)/N_μ(R)` on every rule `μ` visits are at most as far from
`μ` as any proper subcritical rows `P₂`: `KL_s(μ ‖ P_{P₁}) ≤ KL_s(μ ‖ P_{P₂})` (`P₁` proper and
subcritical). -/
theorem discreteRelEntropy_rowsMeasure_le_of_countRatio (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) {P₁ P₂ : G.ProdFun}
    (hP₁ : G.IsProperLaw P₁) (hP₁sub : G.IsSubcriticalLaw P₁) (hP₂ : G.IsProperLaw P₂)
    (hP₂sub : G.IsSubcriticalLaw P₂)
    (h₁ : ∀ R (p : G.Production R), 0 < G.ruleMass (G.expectedCountsUnder μ) R →
      P₁ R p = G.expectedCountsUnder μ R p / G.ruleMass (G.expectedCountsUnder μ) R) :
    discreteRelEntropy μ (G.rowsMeasure P₁ s) ≤ discreteRelEntropy μ (G.rowsMeasure P₂ s) := by
  rw [rowsMeasure_of_isProperLaw _ _ _ hP₁, rowsMeasure_of_isProperLaw _ _ _ hP₂]
  by_cases htop : discreteRelEntropy μ (G.derivationMeasure P₂ hP₂ s) = ⊤
  · rw [htop]
    exact le_top
  set U := G.expectedCountsUnder μ with hUdef
  have hUnn : ∀ R (p : G.Production R), 0 ≤ U R p := fun _ _ => ENNReal.toReal_nonneg
  have hsum : ∀ T (p : G.Production T),
      HasSum (fun τ => (μ {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ)) (U T p) := fun T p =>
    hasSum_toReal_mul_useCount μ p (lintegral_derivProductionCount_ne_top μ hμ p)
  have hmass : ∀ R (p : G.Production R), 0 < U R p → 0 < G.ruleMass U R := fun R p h =>
    lt_of_lt_of_le h (Finset.single_le_sum (fun q _ => hUnn R q) (Finset.mem_univ p))
  have hP₂pos : ∀ T (p : G.Production T), 0 < U T p → 0 < P₂ T p := by
    intro T p hU
    obtain ⟨τ, hτ⟩ : ∃ τ, 0 < (μ {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ) := by
      by_contra h
      push Not at h
      have h0 : U T p = 0 := (hsum T p).unique (hasSum_zero.congr_fun fun τ =>
        le_antisymm (h τ) (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))
      exact hU.ne' h0
    have hμτ : 0 < (μ {τ}).toReal := pos_of_mul_pos_left hτ (Nat.cast_nonneg _)
    have huse : 0 < τ.useCount ⟨T, p⟩ := by
      exact_mod_cast pos_of_mul_pos_right hτ ENNReal.toReal_nonneg
    by_contra hP
    have hP0 : P₂ T p = 0 := le_antisymm (not_lt.1 hP) (hP₂.1 T p)
    have hprob : τ.prob P₂ = 0 := by
      rw [Derivation.prob_eq_prod_pow_useCount]
      exact Finset.prod_eq_zero (Finset.mem_univ T) (Finset.prod_eq_zero (Finset.mem_univ p)
        (by rw [hP0]; exact zero_pow huse.ne'))
    apply htop
    rw [discreteRelEntropy_eq]
    refine discDiv_eq_top_of_ne_zero_of_eq_zero _ _ τ ?_ (measure_ne_top _ _) ?_
    · exact (ENNReal.toReal_pos_iff.1 hμτ).1.ne'
    · rw [RootConditioning.derivationMeasure_singleton G hP₂ hP₂sub, hprob, ENNReal.ofReal_zero]
  have hP₁pos : ∀ T (p : G.Production T), 0 < U T p → 0 < P₁ T p := fun T p h => by
    rw [h₁ T p (hmass T p h)]
    exact div_pos h (hmass T p h)
  have hnn : 0 ≤ ∑ T, ∑ p : G.Production T,
      U T p * (Real.log (P₁ T p) - Real.log (P₂ T p)) := Finset.sum_nonneg fun T _ => by
    have hrow : ∑ p : G.Production T, U T p * (Real.log (P₁ T p) - Real.log (P₂ T p)) =
        ∑ p : G.Production T, U T p * (Real.log (U T p / ∑ j, U T j) - Real.log (P₂ T p)) :=
      Finset.sum_congr rfl fun p _ => by
        rcases (hUnn T p).eq_or_lt with h0 | h
        · rw [← h0, zero_mul, zero_mul]
        · rw [h₁ T p (hmass T p h)]
          rfl
    have hrow1 : ∑ p : G.Production T, P₂ T p ≤ 1 := (hP₂.2 T).le
    rw [hrow]
    exact Real.sum_mul_log_div_sum_sub_log_nonneg (hP₂.1 T) hrow1 (hUnn T) (hP₂pos T)
  have e2 := discreteRelEntropy_derivationMeasure_eq_add_of_pos μ hμ hP₂ hP₂sub hP₁ hP₂pos
    hP₁pos hnn
  have e1 : discreteRelEntropy μ (G.derivationMeasure P₁ hP₁ s) =
      discDiv (fun τ => μ {τ}) (fun τ => ENNReal.ofReal (τ.prob P₁)) := by
    rw [discreteRelEntropy_eq]
    congr 1
    funext τ
    exact RootConditioning.derivationMeasure_singleton G hP₁ hP₁sub τ
  rw [e2, e1, add_assoc]
  exact le_self_add

open InformationTheory in
/-- **The divergence of two laws is the visit-weighted row divergence**, without positivity of the
second rows off what the first visits: for proper subcritical rows `P` and `Q` with `Q` positive
wherever `P` is, on the rules `P` visits from `s`,
`KL_s(P_P ‖ P_Q) = Σ_R v_P(R)·Σ_p klTerm(P(p|R), Q(p|R))`. -/
theorem discreteRelEntropy_derivationMeasure_eq_sum_treeLawVisitation {P Q : G.ProdFun}
    (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (hQ : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ R, 0 < G.treeLawVisitation P s R → ∀ p : G.Production R, 0 < P R p → 0 < Q R p) :
    discreteRelEntropy (G.derivationMeasure P hP s) (G.derivationMeasure Q hQ s) =
      ∑ R, ENNReal.ofReal (G.treeLawVisitation P s R) *
        ∑ p : G.Production R, klTerm (P R p) (Q R p) := by
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  have hU := expectedCountsUnder_derivationMeasure hP hPsub s
  have hv : ∀ R, 0 ≤ G.treeLawVisitation P s R := treeLawVisitation_nonneg hP.1 s
  have hUpos : ∀ T (p : G.Production T),
      0 < G.expectedCountsUnder (G.derivationMeasure P hP s) T p →
        0 < G.treeLawVisitation P s T ∧ 0 < P T p := fun T p h => by
    rw [hU] at h
    exact ⟨pos_of_mul_pos_left h (hP.1 T p), pos_of_mul_pos_right h (hv T)⟩
  have hsums : ∀ T, ∑ p : G.Production T, P T p = ∑ p : G.Production T, Q T p :=
    fun T => (hP.2 T).trans (hQ.2 T).symm
  -- the row divergence, as a real number, on a visited rule
  have hrow : ∀ T, 0 < G.treeLawVisitation P s T →
      0 ≤ ∑ p : G.Production T, P T p * (Real.log (P T p) - Real.log (Q T p)) ∧
      ENNReal.ofReal (∑ p : G.Production T, P T p * (Real.log (P T p) - Real.log (Q T p))) =
        ∑ p : G.Production T, klTerm (P T p) (Q T p) := by
    intro T hT
    have hterm : ∀ p : G.Production T, klTerm (P T p) (Q T p) =
        ENNReal.ofReal (P T p * (Real.log (P T p) - Real.log (Q T p)) - P T p + Q T p) ∧
        0 ≤ P T p * (Real.log (P T p) - Real.log (Q T p)) - P T p + Q T p := fun p => by
      rcases (hP.1 T p).eq_or_lt with h0 | h
      · rw [← h0, klTerm_of_nonpos le_rfl]
        constructor <;> simp [hQ.1 T p]
      · have hq := hpos T hT p h
        rw [← Real.log_div h.ne' hq.ne']
        exact ⟨klTerm_of_pos h hq, sub_add_nonneg_of_pos h hq⟩
    rw [Finset.sum_congr rfl fun p _ => (hterm p).1,
      ← ENNReal.ofReal_sum_of_nonneg fun p _ => (hterm p).2, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [hsums T, sub_add_cancel]
    refine ⟨?_, rfl⟩
    have h := Real.sum_mul_log_div_sum_sub_log_nonneg (hQ.1 T) (hQ.2 T).le (hP.1 T)
      (hpos T hT)
    rwa [hP.2 T, Finset.sum_congr rfl fun p _ => by rw [div_one]] at h
  have hnn : 0 ≤ ∑ T, ∑ p : G.Production T,
      G.expectedCountsUnder (G.derivationMeasure P hP s) T p *
        (Real.log (P T p) - Real.log (Q T p)) := Finset.sum_nonneg fun T _ => by
    rw [hU]
    simp only [mul_assoc, ← Finset.mul_sum]
    rcases (hv T).eq_or_lt with h0 | h
    · rw [← h0, zero_mul]
    · exact mul_nonneg h.le (hrow T h).1
  have e := discreteRelEntropy_derivationMeasure_eq_add_of_pos (G.derivationMeasure P hP s)
    (hasFiniteMeanSize_derivationMeasure hP hPsub) hQ hQsub hP
    (fun T p h => hpos T (hUpos T p h).1 p (hUpos T p h).2) (fun T p h => (hUpos T p h).2) hnn
  have hself : discDiv (fun τ => G.derivationMeasure P hP s {τ})
      (fun τ => ENNReal.ofReal (τ.prob P)) = 0 := by
    simp_rw [RootConditioning.derivationMeasure_singleton G hP hPsub]
    exact discDiv_self_eq_zero _
  have hone : ∑' τ : G.Derivation s, τ.prob P = 1 := by
    have h := tsum_ofReal_prob_eq_one hP hPsub s
    have hs : Summable fun τ : G.Derivation s => τ.prob P :=
      (ENNReal.summable_toReal (by rw [h]; exact ENNReal.one_ne_top)).congr fun τ =>
        ENNReal.toReal_ofReal (Derivation.prob_nonneg hP.1 τ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => Derivation.prob_nonneg hP.1 τ) hs] at h
    exact ENNReal.ofReal_eq_one.1 h
  rw [e, hself, hone, sub_self, ENNReal.ofReal_zero, zero_add, add_zero, hU]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun T _ => ?_]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rcases (hv T).eq_or_lt with h0 | h
    · rw [← h0, zero_mul, ENNReal.ofReal_zero, zero_mul]
    · rw [ENNReal.ofReal_mul h.le, (hrow T h).2]
  · rcases (hv T).eq_or_lt with h0 | h
    · rw [← h0, zero_mul]
    · exact mul_nonneg h.le (hrow T h).1

end Skeleton


namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- The law at a gated closed share vector of the priced skeleton (either arm, admissible
grammar) is a probability law of finite mean size. -/
theorem arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    IsProbabilityMeasure (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) ∧
      G.HasFiniteMeanSize (bif cut then G.cutRepricedMeasure γ m s
        else G.repricedMeasure γ m s) := by
  obtain ⟨-, -, hP, -, hsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm
  rw [arm_repricedMeasure_eq_rowsMeasure, rowsMeasure_of_isProperLaw _ _ _ hP]
  exact ⟨isProbabilityMeasure_derivationMeasure hP hsub s,
    hasFiniteMeanSize_derivationMeasure hP hsub⟩

end Skeleton

namespace GrammarCoarsening.Refinement

open Skeleton DerivationLaw ResidualLedger

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

omit [DecidableEq V] [DecidableEq V'] in
/-- Forgetting keeps a finite mean size. -/
theorem hasFiniteMeanSize_map_forgetDerivation (r : Refinement G' s' G s)
    {ν : Measure (G'.Derivation s')} (hν : G'.HasFiniteMeanSize ν) :
    G.HasFiniteMeanSize (ν.map r.forgetDerivation) := by
  unfold HasFiniteMeanSize at hν ⊢
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simpa only [nodeCount_forgetDerivation] using hν

/-- **The expected uses of a forgotten law are fibre totals**: for a law of finite mean size on
the derivations of the refinement, the expected uses of each production of `G` under its
push-forward along forgetting are the total of the expected uses of the fine productions over
it, at every copy. -/
theorem expectedCountsUnder_map_forgetDerivation (r : Refinement G' s' G s)
    {ν : Measure (G'.Derivation s')} (hν : G'.HasFiniteMeanSize ν) :
    G.expectedCountsUnder (ν.map r.forgetDerivation) =
      r.prodFiberTotal (G'.expectedCountsUnder ν) := by
  classical
  funext R p
  have h : ∀ τ' : G'.Derivation s', derivProductionCount G p (r.forgetDerivation τ') =
      ∑ e' ∈ r.prodFiber ⟨R, p⟩, derivProductionCount G' e'.2 τ' := by
    intro τ'
    rw [← prodCount_cast, forgetDerivation, GrammarCoarsening.prodCount_relabel,
      r.prodCount_forget ⟨R, p⟩ τ', Nat.cast_sum]
    exact Finset.sum_congr rfl fun e' _ => prodCount_cast G' e'.2 τ'
  simp only [expectedCountsUnder]
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp_rw [h]
  rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    ENNReal.toReal_sum fun e' _ => lintegral_derivProductionCount_ne_top ν hν _,
    Coarsening.prodFiberTotal_apply]
  rfl

/-- **The forgotten law of a law of finite mean size**: the push-forward along forgetting of a
probability law of finite mean size on the derivations of the refinement is a probability law of
finite mean size whose expected uses are the fibre totals of the fine expected uses. -/
theorem map_forgetDerivation_theory (r : Refinement G' s' G s) (ν : Measure (G'.Derivation s'))
    (hν1 : IsProbabilityMeasure ν) (hν : G'.HasFiniteMeanSize ν) :
    IsProbabilityMeasure (ν.map r.forgetDerivation) ∧
      G.HasFiniteMeanSize (ν.map r.forgetDerivation) ∧
      G.expectedCountsUnder (ν.map r.forgetDerivation) =
        r.prodFiberTotal (G'.expectedCountsUnder ν) :=
  ⟨Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable,
    r.hasFiniteMeanSize_map_forgetDerivation hν, r.expectedCountsUnder_map_forgetDerivation hν⟩

/-- **The forgotten law of a gated closed share vector** of the refinement (either arm, admissible
refinement) is a probability law of finite mean size whose expected uses are the fibre totals of
the fine expected uses. -/
theorem forgotten_theory (r : Refinement G' s' G s) {γ' : G'.ProdFun}
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    IsProbabilityMeasure ((bif cut' then G'.cutRepricedMeasure γ' m' s'
      else G'.repricedMeasure γ' m' s').map r.forgetDerivation) ∧
    G.HasFiniteMeanSize ((bif cut' then G'.cutRepricedMeasure γ' m' s'
      else G'.repricedMeasure γ' m' s').map r.forgetDerivation) ∧
    G.expectedCountsUnder ((bif cut' then G'.cutRepricedMeasure γ' m' s'
        else G'.repricedMeasure γ' m' s').map r.forgetDerivation) =
      r.prodFiberTotal (G'.expectedCountsUnder (bif cut' then G'.cutRepricedMeasure γ' m' s'
        else G'.repricedMeasure γ' m' s')) :=
  r.map_forgetDerivation_theory _
    (arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm').1
    (arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm').2

/-- **The forgotten posterior**: for shares of the refinement fed by the fibre data (either arm,
admissible refinement), the push-forward along forgetting of the posterior mixture is a probability
law of finite mean size whose expected uses are the fibre totals of the fine posterior counts. -/
theorem forgottenPosterior_theory (r : Refinement G' s' G s) {γ' : G'.ProdFun}
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) (d : G.ObservationData s)
    {m' : G'.ProdFun}
    (hfed : if cut' = true then G'.IsCutFed γ' (r.fiberData d) m'
      else G'.IsFed γ' (r.fiberData d) m') :
    IsProbabilityMeasure (((r.fiberData d).posteriorMix (bif cut' then
      G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s')).map r.forgetDerivation) ∧
    G.HasFiniteMeanSize (((r.fiberData d).posteriorMix (bif cut' then
      G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s')).map r.forgetDerivation) ∧
    G.expectedCountsUnder (((r.fiberData d).posteriorMix (bif cut' then
        G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s')).map r.forgetDerivation) =
      r.prodFiberTotal (G'.expectedCountsUnder ((r.fiberData d).posteriorMix (bif cut' then
        G'.cutRepricedMeasure γ' m' s' else G'.repricedMeasure γ' m' s'))) :=
  r.map_forgetDerivation_theory _
    (posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G' hadm' cut' _ hfed).1
    (posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G' hadm' cut' _ hfed).2

omit [DecidableEq V] [DecidableEq V'] in
/-- Every copy of a rule has a production over each production of the rule. -/
theorem exists_imgProd_eq (r : Refinement G' s' G s) {S' : V'} {e : Prods G}
    (h : r.vmap S' = e.1) : ∃ q : G'.Production S', r.imgProd ⟨S', q⟩ = e := by
  obtain ⟨R, p⟩ := e
  change r.vmap S' = R at h
  subst h
  obtain ⟨q, hq⟩ := r.emap_surjective S' p
  exact ⟨q, by rw [Coarsening.imgProd, hq]⟩

omit [DecidableEq V] [DecidableEq V'] in
/-- **The fibre totals of visit-weighted rows whose visited copies agree**: for nonnegative weights
`v` on the copies, if the fibre totals of fine rows `P'` agree between any two copies of positive
weight, the fibre total over all copies of the weighted rows `v·P'` at a production of the image of
a copy `R'₀` of positive weight is the total weight of the copies times the fibre total at `R'₀`. -/
theorem prodFiberTotal_mul_eq (r : Refinement G' s' G s) {P' : G'.ProdFun} {v : V' → ℝ}
    (hv : ∀ R', 0 ≤ v R')
    (hagree : ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'), 0 < v R' →
      0 < v S' → r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ →
        r.fiberTotal P' R' p' = r.fiberTotal P' S' q')
    {R'₀ : V'} (hR'₀ : 0 < v R'₀) (p : G.Production (r.vmap R'₀)) :
    r.prodFiberTotal (fun R' p' => v R' * P' R' p') (r.vmap R'₀) p =
      (∑ S' ∈ r.ruleFiber (r.vmap R'₀), v S') * r.fiberCount P' R'₀ p := by
  classical
  rw [Coarsening.prodFiberTotal_apply,
    Coarsening.sum_prodFiber_eq_sum_ruleFiber r.toCoarsening ⟨r.vmap R'₀, p⟩, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S' hS' => ?_
  rcases (hv S').eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact Finset.sum_eq_zero fun q _ => by split_ifs <;> simp [← h0]
  obtain ⟨q₀, hq₀⟩ := r.exists_imgProd_eq (e := ⟨r.vmap R'₀, p⟩)
    ((Coarsening.mem_ruleFiber _ _ _).1 hS')
  obtain ⟨p'₀, hp'₀⟩ := r.exists_imgProd_eq (S' := R'₀) (e := ⟨r.vmap R'₀, p⟩) rfl
  have hsum : ∑ q, (if r.imgProd ⟨S', q⟩ = ⟨r.vmap R'₀, p⟩ then v S' * P' S' q else 0) =
      v S' * ∑ q, (if r.imgProd ⟨S', q⟩ = ⟨r.vmap R'₀, p⟩ then P' S' q else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [hsum, r.sum_ite_imgProd_eq_fiberTotal P' hq₀,
    hagree S' R'₀ q₀ p'₀ hpos hR'₀ (hq₀.trans hp'₀.symm), Coarsening.fiberTotal_apply]
  have hp : r.emap R'₀ p'₀ = p := eq_of_heq (Sigma.mk.inj hp'₀).2
  rw [hp, mul_comm]

omit [DecidableEq V] [DecidableEq V'] in
/-- **The count ratio of the forgotten weights is the common fibre total**: for nonnegative weights
on the copies, proper fine rows whose fibre totals agree between any two copies of positive weight,
and a copy `R'₀` of positive weight, the weighted fibre totals have positive mass at the image of
`R'₀`, and their count ratio there is the fibre total of the fine rows at `R'₀`. -/
theorem fiberCount_eq_div_ruleMass (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hP' : G'.IsProperLaw P') {v : V' → ℝ} (hv : ∀ R', 0 ≤ v R')
    (hagree : ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'), 0 < v R' →
      0 < v S' → r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ →
        r.fiberTotal P' R' p' = r.fiberTotal P' S' q')
    {R'₀ : V'} (hR'₀ : 0 < v R'₀) :
    0 < G.ruleMass (r.prodFiberTotal (fun R' p' => v R' * P' R' p')) (r.vmap R'₀) ∧
    ∀ p : G.Production (r.vmap R'₀), r.fiberCount P' R'₀ p =
      r.prodFiberTotal (fun R' p' => v R' * P' R' p') (r.vmap R'₀) p /
        G.ruleMass (r.prodFiberTotal (fun R' p' => v R' * P' R' p')) (r.vmap R'₀) := by
  classical
  set W := ∑ S' ∈ r.ruleFiber (r.vmap R'₀), v S' with hWdef
  have hW : 0 < W := lt_of_lt_of_le hR'₀ (Finset.single_le_sum (fun S' _ => hv S')
    ((Coarsening.mem_ruleFiber _ _ _).2 rfl))
  have hsum1 : ∑ p, r.fiberCount P' R'₀ p = 1 := by
    have h := r.sum_mul_emap_eq_sum_fiberCount_mul P' R'₀ fun _ => 1
    simp only [mul_one] at h
    rw [← h]
    exact hP'.2 R'₀
  have hmass : G.ruleMass (r.prodFiberTotal (fun R' p' => v R' * P' R' p')) (r.vmap R'₀) = W := by
    rw [ruleMass]
    simp_rw [r.prodFiberTotal_mul_eq hv hagree hR'₀]
    rw [← Finset.mul_sum, hsum1, mul_one]
  refine ⟨hmass ▸ hW, fun p => ?_⟩
  rw [hmass, r.prodFiberTotal_mul_eq hv hagree hR'₀, mul_div_cancel_left₀ _ hW.ne']

open InformationTheory in
/-- **The spread of the copies is what forgetting loses, and what the copies say beyond it.** For a
proper subcritical fine law `P'` of the refinement and proper subcritical rows `P` of `G`, positive
wherever a copy that `P'` visits has a positive fibre total, there are proper subcritical fine rows
`Q'`, the row of `P` split within each fibre as `P'` splits it, whose forgotten rows are `P` at
every copy, such that the visit-weighted divergence of the copies' fibre totals from `P`,
`Σ_{R'} v_{P'}(R')·Σ_p klTerm(f_{R'}(p), P(p|φR'))` (`φ` the map of the refinement, `v_{P'}` the
visits of `P'` from its start), is the divergence of the law of `P'` from the law of `Q'`, and is
the divergence `KL_s(φ_*P_{P'} ‖ P_P)` of the forgotten laws plus the mean, over the forgotten
derivation `τ`, of the divergence of the two conditional laws given `τ`. -/
theorem exists_split_sum_treeLawVisitation_eq (r : Refinement G' s' G s)
    {P' : G'.ProdFun} (hP' : G'.IsProperLaw P') (hP'sub : G'.IsSubcriticalLaw P')
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hfpos : ∀ R', 0 < G'.treeLawVisitation P' s' R' → ∀ p : G.Production (r.vmap R'),
      0 < r.fiberCount P' R' p → 0 < P (r.vmap R') p) :
    ∃ Q' : G'.ProdFun, G'.IsProperLaw Q' ∧ G'.IsSubcriticalLaw Q' ∧
      (∀ R' (p : G.Production (r.vmap R')), r.fiberCount Q' R' p = P (r.vmap R') p) ∧
      (∀ R' (p' : G'.Production R'), 0 < r.fiberCount P' R' (r.emap R' p') →
        Q' R' p' = P (r.vmap R') (r.emap R' p') * P' R' p' /
          r.fiberCount P' R' (r.emap R' p')) ∧
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation P' s' R') *
          ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount P' R' p) (P (r.vmap R') p) =
        discreteRelEntropy (G'.rowsMeasure P' s') (G'.rowsMeasure Q' s') ∧
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation P' s' R') *
          ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount P' R' p) (P (r.vmap R') p) =
        discreteRelEntropy ((G'.rowsMeasure P' s').map r.forgetDerivation) (G.rowsMeasure P s) +
          ∑' τ, (G'.rowsMeasure P' s').map r.forgetDerivation {τ} *
            discreteRelEntropy (ProbabilityTheory.cond (G'.rowsMeasure P' s')
                (r.forgetDerivation ⁻¹' {τ}))
              (ProbabilityTheory.cond (G'.rowsMeasure Q' s') (r.forgetDerivation ⁻¹' {τ})) := by
  classical
  have hf0 : ∀ R' (p : G.Production (r.vmap R')), 0 ≤ r.fiberCount P' R' p := fun R' p => by
    rw [Coarsening.fiberCount_eq]
    exact Finset.sum_nonneg fun q _ => hP'.1 _ _
  -- the comparison rows: the rows of `P` split within each fibre as the fine law splits it
  set Q' : G'.ProdFun := fun R' p' =>
    if r.fiberCount P' R' (r.emap R' p') = 0 then
      P (r.vmap R') (r.emap R' p') / Nat.card {q // r.emap R' q = r.emap R' p'}
    else P (r.vmap R') (r.emap R' p') * P' R' p' / r.fiberCount P' R' (r.emap R' p') with hQ'def
  have hcard : ∀ R' (p : G.Production (r.vmap R')),
      ((Finset.univ.filter fun q => r.emap R' q = p).card : ℝ) ≠ 0 := fun R' p => by
    obtain ⟨p', hp'⟩ := r.emap_surjective R' p
    exact_mod_cast (Finset.card_pos.2 ⟨p', by simp [hp']⟩).ne'
  have hfQ : ∀ R' (p : G.Production (r.vmap R')), r.fiberCount Q' R' p = P (r.vmap R') p := by
    intro R' p
    rw [Coarsening.fiberCount_eq]
    have hterm : ∀ q ∈ Finset.univ.filter fun q => r.emap R' q = p, Q' R' q =
        if r.fiberCount P' R' p = 0 then
          P (r.vmap R') p / (Finset.univ.filter fun q => r.emap R' q = p).card
        else P (r.vmap R') p * P' R' q / r.fiberCount P' R' p := fun q hq => by
      have he : r.emap R' q = p := (Finset.mem_filter.1 hq).2
      simp only [hQ'def, he]
      congr 3
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with h
    · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hcard R' p)]
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← Coarsening.fiberCount_eq, mul_div_cancel_right₀ _ h]
  have hQ0 : ∀ R' (p' : G'.Production R'), 0 ≤ Q' R' p' := fun R' p' => by
    simp only [hQ'def]
    split_ifs
    · exact div_nonneg (hP.1 _ _) (Nat.cast_nonneg _)
    · exact div_nonneg (mul_nonneg (hP.1 _ _) (hP'.1 _ _)) (hf0 _ _)
  have hQ' : G'.IsProperLaw Q' := by
    refine ⟨hQ0, fun R' => ?_⟩
    have h := r.sum_mul_emap_eq_sum_fiberCount_mul Q' R' fun _ => 1
    simp only [mul_one] at h
    rw [h]
    simp_rw [hfQ]
    exact hP.2 _
  have hQ'sub : G'.IsSubcriticalLaw Q' := (r.isSubcriticalLaw_iff_of_fiberCount_eq hQ0 hfQ).1 hPsub
  have hmapQ : (G'.rowsMeasure Q' s').map r.forgetDerivation = G.rowsMeasure P s :=
    r.map_forgetDerivation_rowsMeasure_of_closed hQ' hQ'sub hP hPsub (fun _ => True) trivial
      (fun _ _ _ _ _ _ => trivial) fun R' _ p => hfQ R' p
  have hpos : ∀ R', 0 < G'.treeLawVisitation P' s' R' → ∀ p' : G'.Production R', 0 < P' R' p' →
      0 < Q' R' p' := by
    intro R' hv p' hp'
    have hf : P' R' p' ≤ r.fiberCount P' R' (r.emap R' p') := by
      rw [Coarsening.fiberCount_eq]
      exact Finset.single_le_sum (f := fun q => P' R' q) (fun q _ => hP'.1 _ _) (by simp)
    have hfp : 0 < r.fiberCount P' R' (r.emap R' p') := hp'.trans_le hf
    simp only [hQ'def, if_neg hfp.ne']
    exact div_pos (mul_pos (hfpos R' hv _ hfp) hp') hfp
  have := isProbabilityMeasure_derivationMeasure hP' hP'sub s'
  have := isProbabilityMeasure_derivationMeasure hQ' hQ'sub s'
  have hspread : discreteRelEntropy (G'.rowsMeasure P' s') (G'.rowsMeasure Q' s') =
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation P' s' R') *
        ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount P' R' p) (P (r.vmap R') p) :=
    calc
    _ = ∑ R', ENNReal.ofReal (G'.treeLawVisitation P' s' R') *
          ∑ p' : G'.Production R', klTerm (P' R' p') (Q' R' p') := by
        rw [rowsMeasure_of_isProperLaw _ _ _ hP', rowsMeasure_of_isProperLaw _ _ _ hQ']
        exact discreteRelEntropy_derivationMeasure_eq_sum_treeLawVisitation hP' hP'sub hQ' hQ'sub
            hpos
    _ = _ := by
        refine Finset.sum_congr rfl fun R' _ => ?_
        rcases (treeLawVisitation_nonneg hP'.1 s' R').eq_or_lt with h0 | hv
        · rw [← h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
        congr 1
        rw [← Finset.sum_fiberwise Finset.univ (r.emap R')
          (fun p' => klTerm (P' R' p') (Q' R' p'))]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hmem : ∀ q ∈ Finset.univ.filter (fun q => r.emap R' q = p), r.emap R' q = p :=
          fun q hq => (Finset.mem_filter.1 hq).2
        by_cases hf : r.fiberCount P' R' p = 0
        · have hz : ∀ q ∈ Finset.univ.filter (fun q => r.emap R' q = p), P' R' q = 0 := by
            refine (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hP'.1 _ _).1 ?_
            rw [← Coarsening.fiberCount_eq]
            exact hf
          rw [hf, klTerm_of_nonpos le_rfl, ← hfQ R' p, Coarsening.fiberCount_eq,
            ENNReal.ofReal_sum_of_nonneg fun q _ => hQ0 _ _]
          exact Finset.sum_congr rfl fun q hq => by rw [hz q hq, klTerm_of_nonpos le_rfl]
        · have hfp : 0 < r.fiberCount P' R' p := lt_of_le_of_ne (hf0 R' p) (Ne.symm hf)
          have hPp := hfpos R' hv p hfp
          set f := r.fiberCount P' R' p with hfdef
          set c := Real.log (f / P (r.vmap R') p) - 1 + P (r.vmap R') p / f with hcdef
          have hc : 0 ≤ c := by
            have h := Real.log_le_sub_one_of_pos (div_pos hPp hfp)
            rw [Real.log_div hPp.ne' hfp.ne'] at h
            rw [hcdef, Real.log_div hfp.ne' hPp.ne']
            linarith
          have hterm : ∀ q ∈ Finset.univ.filter (fun q => r.emap R' q = p),
              klTerm (P' R' q) (Q' R' q) = ENNReal.ofReal (P' R' q * c) := by
            intro q hq
            have hQq : Q' R' q = P (r.vmap R') p * P' R' q / f := by
              simp only [hQ'def, hmem q hq]
              exact if_neg hf
            rw [hQq]
            rcases (hP'.1 R' q).eq_or_lt with h0 | h
            · rw [← h0, zero_mul, mul_zero, zero_div, klTerm_of_nonpos le_rfl]
            · rw [klTerm_of_pos h (div_pos (mul_pos hPp h) hfp)]
              have hratio : P' R' q / (P (r.vmap R') p * P' R' q / f) = f / P (r.vmap R') p := by
                field_simp
              rw [hratio, hcdef]
              congr 1
              field_simp
          rw [Finset.sum_congr rfl hterm,
            ← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hP'.1 _ _) hc,
            ← Finset.sum_mul, ← Coarsening.fiberCount_eq, ← hfdef, klTerm_of_pos hfp hPp, hcdef]
          congr 1
          field_simp
  refine ⟨Q', hQ', hQ'sub, hfQ, fun R' p' h => ?_, hspread.symm, ?_⟩
  · simp only [hQ'def, if_neg h.ne']
  · rw [← hspread, ← hmapQ]
    have : IsFiniteMeasure (G'.rowsMeasure P' s') := by
      rw [rowsMeasure_of_isProperLaw _ _ _ hP']; infer_instance
    have : IsFiniteMeasure (G'.rowsMeasure Q' s') := by
      rw [rowsMeasure_of_isProperLaw _ _ _ hQ']; infer_instance
    rw [discreteRelEntropy_eq_discDiv_add_tsum_cond r.forgetDerivation, discreteRelEntropy_eq
      ((G'.rowsMeasure P' s').map r.forgetDerivation)]
    simp only [Measure.map_apply (measurable_of_countable r.forgetDerivation)
      (MeasurableSet.singleton _)]

open InformationTheory in
/-- **Forgetting loses at most the spread of the copies**: for a proper subcritical fine law `P'` of
the refinement and proper subcritical rows `P` of `G`, the divergence of the forgotten law of `P'`
from the law of `P` is at most the visit-weighted divergence of each copy's fibre totals from the
row of `P` at its image, with `φ` the map of the refinement and `v_{P'}` the visits of `P'` from its
start: `KL_s(φ_*P_{P'} ‖ P_P) ≤ Σ_{R'} v_{P'}(R')·Σ_p klTerm(f_{R'}(p), P(p|φR'))`. -/
theorem discreteRelEntropy_map_forgetDerivation_le (r : Refinement G' s' G s)
    {P' : G'.ProdFun} (hP' : G'.IsProperLaw P') (hP'sub : G'.IsSubcriticalLaw P')
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) :
    discreteRelEntropy ((G'.rowsMeasure P' s').map r.forgetDerivation) (G.rowsMeasure P s) ≤
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation P' s' R') *
        ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount P' R' p) (P (r.vmap R') p) := by
  classical
  by_cases hfpos : ∀ R', 0 < G'.treeLawVisitation P' s' R' → ∀ p : G.Production (r.vmap R'),
      0 < r.fiberCount P' R' p → 0 < P (r.vmap R') p
  · obtain ⟨Q', -, -, -, -, -, h⟩ :=
      r.exists_split_sum_treeLawVisitation_eq hP' hP'sub hP hPsub hfpos
    exact h ▸ le_self_add
  · push Not at hfpos
    obtain ⟨R', hv, p, hf, hP0⟩ := hfpos
    refine le_top.trans_eq (Eq.symm (ENNReal.sum_eq_top.2 ⟨R', Finset.mem_univ _, ?_⟩))
    refine ENNReal.mul_eq_top.2 (Or.inl ⟨(ENNReal.ofReal_pos.2 hv).ne', ?_⟩)
    exact ENNReal.sum_eq_top.2 ⟨p, Finset.mem_univ _, klTerm_of_pos_of_nonpos hf hP0⟩

end GrammarCoarsening.Refinement

end PricedGrammars

namespace PricedGrammars

namespace GrammarCoarsening.Refinement

open Skeleton InformationTheory

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- The expected uses of the forgotten law of a gated closed share vector of the refinement
(either arm, admissible refinement) are the fibre totals of the visit-weighted fine output. -/
theorem expectedCountsUnder_forgotten_eq (r : Refinement G' s' G s) {γ' : G'.ProdFun}
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    G.expectedCountsUnder ((bif cut' then G'.cutRepricedMeasure γ' m' s'
        else G'.repricedMeasure γ' m' s').map r.forgetDerivation) =
      r.prodFiberTotal (fun R' p' =>
        G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' *
          (G'.cutIf cut').repricedOutput γ' m' R' p') := by
  obtain ⟨h1, h2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  rw [(r.map_forgetDerivation_theory _ h1 h2).2.2]
  obtain ⟨-, -, hP, -, hsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  rw [arm_repricedMeasure_eq_rowsMeasure, rowsMeasure_of_isProperLaw _ _ _ hP,
    expectedCountsUnder_derivationMeasure hP hsub]

/-- **The merge back is the closest pricing**: the law at the merge back is at most as far
(`KL_s(μ ‖ ·)`) from the forgotten law `μ` as the law at any gated closed share vector of `G`, on
either arm of each grammar, at admissible grammars, base shares a share vector. -/
theorem mergeBack_closest (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
          else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        (bif cut then G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s
        else G.repricedMeasure γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s) ≤
      discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
          else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) := by
  intro m hm
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  obtain ⟨h1, h2, -⟩ := r.map_forgetDerivation_theory _ hν1 hν2
  have hmb := (arm_mStep_theory hadm cut hm0 _ h1 h2).1
  obtain ⟨-, -, hPb, -, hPbsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hmb
  obtain ⟨-, -, hPm, -, hPmsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm
  rw [arm_repricedMeasure_eq_rowsMeasure G cut γ _ s,
    arm_repricedMeasure_eq_rowsMeasure G cut γ m s]
  exact discreteRelEntropy_rowsMeasure_le_of_countRatio _ h2 hPb hPbsub hPm hPmsub
    fun R p hR => repricedOutput_mStep G s γ hadm cut hm0 _ h2 R hR p

omit [DecidableEq V] [DecidableEq V'] in
/-- For nonnegative fine rows and nonnegative weights on the copies, a positive fibre total at a
copy of positive weight gives a positive weighted fibre total over all the copies. -/
theorem prodFiberTotal_mul_pos (r : Refinement G' s' G s) {P' : G'.ProdFun}
    (hP' : ∀ R' (p' : G'.Production R'), 0 ≤ P' R' p') {v : V' → ℝ} (hv : ∀ R', 0 ≤ v R') {R' : V'}
    (hR' : 0 < v R') {p : G.Production (r.vmap R')} (hf : 0 < r.fiberCount P' R' p) :
    0 < r.prodFiberTotal (fun R' p' => v R' * P' R' p') (r.vmap R') p := by
  classical
  rw [Coarsening.fiberCount_eq] at hf
  obtain ⟨q', hq', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf.ne'
  have hpos : 0 < v R' * P' R' q' := mul_pos hR' ((hP' R' q').lt_of_ne' hne)
  rw [Coarsening.prodFiberTotal_apply]
  refine hpos.trans_le (Finset.single_le_sum
    (f := fun e' : Prods G' => v e'.1 * P' e'.1 e'.2) (a := ⟨R', q'⟩)
    (fun e' _ => mul_nonneg (hv _) (hP' _ _)) ?_)
  rw [Coarsening.prodFiber, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  change (⟨r.vmap R', r.emap R' q'⟩ : Prods G) = ⟨r.vmap R', p⟩
  rw [(Finset.mem_filter.1 hq').2]

/-- **When the visited copies agree, the merge back reads their fibre totals**: at every copy the
fine law visits, the fibre totals of the fine output are the output of the merge back at the image
rule. Here `G` is admissible from `s` at the charge `γ`, `G'` from `s'` at `γ'`, `m0` is a share
vector, and `m'` is a gated closed share vector on the priced skeleton of `G'`; either arm of each
grammar is allowed. -/
theorem fiberCount_eq_mergeBack_repricedOutput (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (hagree : ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'),
      0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' →
      0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' S' →
      r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ →
        r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') R' p' =
          r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') S' q') :
    ∀ R', 0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' →
      ∀ p, r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p =
        (G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p := by
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  obtain ⟨h1, h2, -⟩ := r.map_forgetDerivation_theory _ hν1 hν2
  have hN := r.expectedCountsUnder_forgotten_eq hadm' cut' hm'
  obtain ⟨-, -, hP, -, -⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  intro R' hR' p
  obtain ⟨hmass, heq⟩ := r.fiberCount_eq_div_ruleMass hP (treeLawVisitation_nonneg hP.1 s') hagree
      hR'
  rw [← hN] at hmass heq
  rw [heq p, repricedOutput_mStep G s γ hadm cut hm0 _ h2 _ hmass p]

/-- **What the spread of the copies measures.** At the output `P♯` of a gated closed share vector of
the refinement and the output `P` of the merge back there are proper subcritical fine rows `Q'`, the
row of `P` split within each fibre as `P♯` splits it, whose forgotten rows are `P` at every copy,
such that the spread of the copies (the visit-weighted divergence of their fibre totals from `P`) is
the divergence of the law of `P♯` from the law of `Q'`, and is the divergence of the forgotten law
from the law of the merge back plus the mean, over the forgotten derivation `τ`, of the divergence
of the two conditional laws given `τ` (either arm of each grammar, admissible grammars, base shares
a share vector). -/
theorem mergeBack_spread_eq (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    ∃ Q' : G'.ProdFun, G'.IsProperLaw Q' ∧ G'.IsSubcriticalLaw Q' ∧
      (∀ R' (p : G.Production (r.vmap R')), r.fiberCount Q' R' p =
        (G.cutIf cut).repricedOutput γ
          (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p) ∧
      (∀ R' (p' : G'.Production R'),
        0 < r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' (r.emap R' p') →
        Q' R' p' = (G.cutIf cut).repricedOutput γ
            (bif cut then G.cutMStep γ m0
              ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
            else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation))
            (r.vmap R') (r.emap R' p') *
          (G'.cutIf cut').repricedOutput γ' m' R' p' /
            r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' (r.emap R' p')) ∧
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R') *
          ∑ p : G.Production (r.vmap R'),
            klTerm (r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p)
              ((G.cutIf cut).repricedOutput γ
                (bif cut then G.cutMStep γ m0
                  ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                      else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
                else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                      else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p) =
        discreteRelEntropy (bif cut' then G'.cutRepricedMeasure γ' m' s'
          else G'.repricedMeasure γ' m' s') (G'.rowsMeasure Q' s') ∧
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R') *
          ∑ p : G.Production (r.vmap R'),
            klTerm (r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p)
              ((G.cutIf cut).repricedOutput γ
                (bif cut then G.cutMStep γ m0
                  ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                      else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
                else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                      else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p) =
        discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          (bif cut then G.cutRepricedMeasure γ
            (bif cut then G.cutMStep γ m0
              ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
            else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s
          else G.repricedMeasure γ
            (bif cut then G.cutMStep γ m0
              ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
            else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s) +
          ∑' τ, ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation) {τ} *
            discreteRelEntropy
              (ProbabilityTheory.cond (bif cut' then G'.cutRepricedMeasure γ' m' s'
                  else G'.repricedMeasure γ' m' s') (r.forgetDerivation ⁻¹' {τ}))
              (ProbabilityTheory.cond (G'.rowsMeasure Q' s') (r.forgetDerivation ⁻¹' {τ})) := by
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  obtain ⟨h1, h2, -⟩ := r.map_forgetDerivation_theory _ hν1 hν2
  have hmb := (arm_mStep_theory hadm cut hm0 _ h1 h2).1
  obtain ⟨-, -, hPb, -, hPbsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hmb
  obtain ⟨-, -, hP, -, hPsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  have hN := r.expectedCountsUnder_forgotten_eq hadm' cut' hm'
  have key := r.exists_split_sum_treeLawVisitation_eq (s := s) (s' := s') hP hPsub hPb hPbsub
    fun R' hR' p hf => by
      have hpos := r.prodFiberTotal_mul_pos hP.1 (treeLawVisitation_nonneg hP.1 s') hR' hf
      rw [← hN] at hpos
      have hmass := hpos.trans_le (Finset.single_le_sum (f := fun q => G.expectedCountsUnder _
        (r.vmap R') q) (fun q _ => ENNReal.toReal_nonneg) (Finset.mem_univ p))
      rw [← ruleMass_apply] at hmass
      rw [repricedOutput_mStep G s γ hadm cut hm0 _ h2 _ hmass p]
      exact div_pos hpos hmass
  rw [← arm_repricedMeasure_eq_rowsMeasure G' cut' γ' m' s'] at key
  rw [arm_repricedMeasure_eq_rowsMeasure G cut γ _ s]
  exact key

/-- **When the copies the fine law visits agree, the merge back is exact**: the law at the merge
back is the forgotten law, and the fit of the merge back on data equals the fit of the fine shares
on the fibre data (either arm of each grammar, admissible grammars, base shares a share
vector). -/
theorem mergeBack_exact (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (hagree : ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'),
      0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' →
      0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' S' →
      r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ →
        r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') R' p' =
          r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') S' q') :
    (bif cut then G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s
      else G.repricedMeasure γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s) =
      (bif cut' then G'.cutRepricedMeasure γ' m' s'
        else G'.repricedMeasure γ' m' s').map r.forgetDerivation ∧
    ∀ d : G.ObservationData s,
      (bif cut then G.cutEmLikelihood γ d (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation))
        else G.emLikelihood γ d (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation))) =
        (bif cut' then G'.cutEmLikelihood γ' (r.fiberData d) m'
          else G'.emLikelihood γ' (r.fiberData d) m') := by
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  obtain ⟨h1, h2, -⟩ := r.map_forgetDerivation_theory _ hν1 hν2
  have hN := r.expectedCountsUnder_forgotten_eq hadm' cut' hm'
  have hmb := (arm_mStep_theory hadm cut hm0 _ h1 h2).1
  obtain ⟨-, -, hPb, -, hPbsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hmb
  obtain ⟨-, -, hP, -, hPsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  have hfD := r.fiberCount_eq_mergeBack_repricedOutput hadm hadm' cut cut' hm0 hm' hagree
  have hlaw := r.map_forgetDerivation_rowsMeasure_of_closed hP hPsub hPb hPbsub
    (fun R' => 0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R')
    (lt_of_lt_of_le one_pos (one_le_treeLawVisitation_self hP hPsub))
    (fun R' hR' p' hp' S' hS' => treeLawVisitation_pos_of_mult_ne_zero hP hPsub hR'
      ((hP.1 R' p').lt_of_ne (Ne.symm hp')) hS') hfD
  have hμ : (bif cut' then G'.cutRepricedMeasure γ' m' s'
      else G'.repricedMeasure γ' m' s').map r.forgetDerivation =
        G.rowsMeasure ((G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation))) s := by
    rw [← hlaw, arm_repricedMeasure_eq_rowsMeasure G' cut' γ' m' s']
  refine ⟨(arm_repricedMeasure_eq_rowsMeasure G cut γ _ s).trans hμ.symm, fun d => ?_⟩
  rw [arm_emLikelihood_eq_observationLikelihood, arm_emLikelihood_eq_observationLikelihood]
  refine (congrArg d.observationLikelihood hμ.symm).trans ?_
  rw [ObservationData.observationLikelihood_eq, ObservationData.observationLikelihood_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    arm_repricedMeasure_eq_rowsMeasure]
  rfl


/-- **The merge back is measured by the spread of the copies**: the divergence of the forgotten law
from the law at the merge back is at most the visit-weighted divergence of each visited copy's fibre
totals from the output of the merge back at its image, and that spread is zero exactly when the
copies the fine law visits agree (either arm of each grammar, admissible grammars, base shares a
share vector). -/
theorem mergeBack_spread (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
        else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
      (bif cut then G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s
      else G.repricedMeasure γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s) ≤
      ∑ R', ENNReal.ofReal (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R') *
        ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount ((G'.cutIf cut').repricedOutput γ' m')
          R' p) ((G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p) ∧
    (∑ R', ENNReal.ofReal (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R') *
        ∑ p : G.Production (r.vmap R'), klTerm (r.fiberCount ((G'.cutIf cut').repricedOutput γ' m')
          R' p) ((G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p) = 0 ↔
      ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'),
        0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' →
        0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' S' →
        r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ →
          r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') R' p' =
            r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m') S' q') := by
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm' cut' hm'
  obtain ⟨h1, h2, -⟩ := r.map_forgetDerivation_theory _ hν1 hν2
  have hmb := (arm_mStep_theory hadm cut hm0 _ h1 h2).1
  obtain ⟨-, -, hPb, -, hPbsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hmb
  obtain ⟨-, -, hP, -, hPsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
  have hf0 : ∀ R' (p : G.Production (r.vmap R')),
      0 ≤ r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p := fun R' p =>
    Finset.sum_nonneg fun q _ => hP.1 _ _
  refine ⟨?_, ⟨fun hzero => ?_, fun hagree => ?_⟩⟩
  · have key := r.discreteRelEntropy_map_forgetDerivation_le hP hPsub hPb hPbsub
    rw [← arm_repricedMeasure_eq_rowsMeasure G' cut' γ' m' s'] at key
    rw [arm_repricedMeasure_eq_rowsMeasure G cut γ _ s]
    exact key
  · have hrow : ∀ R', 0 < G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R' →
        ∀ p, r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p =
          (G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) (r.vmap R') p := by
      intro R' hR' p
      have hterm := (Finset.sum_eq_zero_iff.1 hzero) R' (Finset.mem_univ _)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h (ENNReal.ofReal_pos.2 hR').ne'
      · exact (klTerm_eq_zero_iff (hf0 R' p) (hPb.1 _ p)).1
          ((Finset.sum_eq_zero_iff.1 h) p (Finset.mem_univ _))
    intro R' S' p' q' hR' hS' he
    change r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' (r.emap R' p') =
      r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') S' (r.emap S' q')
    rw [hrow R' hR', hrow S' hS']
    exact congrArg (fun e : Prods G => (G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0
          ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) e.1 e.2) he
  · have hfD := r.fiberCount_eq_mergeBack_repricedOutput hadm hadm' cut cut' hm0 hm' hagree
    refine Finset.sum_eq_zero fun R' _ => ?_
    rcases (treeLawVisitation_nonneg hP.1 s' R').eq_or_lt with h0 | hR'
    · rw [← h0, ENNReal.ofReal_zero, zero_mul]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => ?_)
      rw [hfD R' hR' p]
      exact klTerm_self_eq_zero (hPb.1 _ p)


omit [DecidableEq V] [DecidableEq V'] in
/-- **A share mixture of the copies' rows keeps the row totals**: mixing, at weights summing to
one over the copies of each rule, each copy's normalised shares summed over the productions over
each production and rescaled to the rule's production count, gives normalised shares of `G`. -/
theorem sum_copyMixture (r : Refinement G' s' G s) {m' : G'.ProdFun}
    (hm' : G'.IsShareNormalized m') {w : V' → ℝ} (hw1 : ∀ R, ∑ R' ∈ r.ruleFiber R, w R' = 1)
    (R : V) :
    ∑ p, r.prodFiberTotal (fun R' p' => w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) *
      m' R' p') R p = G.n R := by
  rw [Coarsening.sum_prodFiberTotal]
  have hterm : ∀ R' ∈ r.ruleFiber R, ∑ p', w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) *
      m' R' p' = w R' * G.n R := fun R' hR' => by
    have hv : r.vmap R' = R := (Coarsening.mem_ruleFiber _ _ _).1 hR'
    have hn' : (G'.n R' : ℝ) ≠ 0 := by exact_mod_cast G'.n_ne_zero R'
    rw [← Finset.mul_sum, hm' R', hv]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hw1 R, one_mul]

omit [DecidableEq V] [DecidableEq V'] in
/-- **A share mixture of a share vector's copies is a share vector** (weights nonnegative, summing
to one over the copies of each rule). -/
theorem isShareVector_copyMixture (r : Refinement G' s' G s) {m' : G'.ProdFun}
    (hm' : G'.IsShareVector m') {w : V' → ℝ} (hw0 : ∀ R', 0 ≤ w R')
    (hw1 : ∀ R, ∑ R' ∈ r.ruleFiber R, w R' = 1) :
    G.IsShareVector (r.prodFiberTotal (fun R' p' =>
      w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) := by
  classical
  refine ⟨fun R p => ?_, fun R => r.sum_copyMixture hm'.2 hw1 R⟩
  obtain ⟨R'₁, hR'₁, hw⟩ : ∃ R'₁ ∈ r.ruleFiber R, 0 < w R'₁ := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    rw [hw1 R] at this
    exact absurd this (by norm_num)
  have hv : r.vmap R'₁ = R := (Coarsening.mem_ruleFiber _ _ _).1 hR'₁
  obtain ⟨q, hq⟩ := r.exists_imgProd_eq (S' := R'₁) (e := ⟨R, p⟩) hv
  have hn : (0 : ℝ) < G.n (r.vmap R'₁) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨r.emap R'₁ q⟩
  have hn' : (0 : ℝ) < G'.n R'₁ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩
  rw [Coarsening.prodFiberTotal_apply]
  refine lt_of_lt_of_le (mul_pos (mul_pos hw (div_pos hn hn')) (hm'.1 R'₁ q))
    (Finset.single_le_sum (f := fun e' : Prods G' => w e'.1 *
      ((G.n (r.vmap e'.1) : ℝ) / (G'.n e'.1 : ℝ)) * m' e'.1 e'.2)
      (fun e' _ => mul_nonneg (mul_nonneg (hw0 _) (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))) (hm'.1 _ _).le) ((Coarsening.mem_prodFiber _ _ _).2 hq))

/-- **Share mixtures of the copies' rows** (either arm of each grammar, admissible grammars, base
shares a share vector, the fine shares a gated closed share vector of the refinement, weights
nonnegative and summing to one over the copies of each rule): the mixture is a closed share vector
of `G`'s priced skeleton; a share vector that prices safely when the fine shares are a share vector;
and when its support is productive, the forgotten law diverges from its law at least as much as from
the law at the merge back, and at most by the spread of the copies against its own output. -/
theorem copyMixture_theory (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {m' : G'.ProdFun}
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') {w : V' → ℝ} (hw0 : ∀ R', 0 ≤ w R')
    (hw1 : ∀ R, ∑ R' ∈ r.ruleFiber R, w R' = 1) :
    (G.cutIf cut).IsClosedShare (r.prodFiberTotal (fun R' p' =>
      w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) ∧
    (G'.IsShareVector m' →
      G.IsShareVector (r.prodFiberTotal (fun R' p' =>
        w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) ∧
      (G.cutIf cut).IsNonnegFixedPoint γ (r.prodFiberTotal (fun R' p' =>
          w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p'))
        ((G.cutIf cut).chargedLfp γ (r.prodFiberTotal (fun R' p' =>
          w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p'))) ∧
      G.IsProperLaw (G.drawnChart cut γ (r.prodFiberTotal (fun R' p' =>
          w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p'))) ∧
      G.IsPositiveLaw (G.drawnChart cut γ (r.prodFiberTotal (fun R' p' =>
          w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p'))) ∧
      G.IsSubcriticalLaw (G.drawnChart cut γ (r.prodFiberTotal (fun R' p' =>
          w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')))) ∧
    ((G.cutIf cut).IsGatedClosedShare (r.prodFiberTotal (fun R' p' =>
        w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) →
      discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
          else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        (bif cut then G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s
        else G.repricedMeasure γ (bif cut then G.cutMStep γ m0
            ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          else G.mStep γ m0 ((bif cut' then G'.cutRepricedMeasure γ' m' s'
              else G'.repricedMeasure γ' m' s').map r.forgetDerivation)) s) ≤
        discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
            else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
          (bif cut then G.cutRepricedMeasure γ (r.prodFiberTotal (fun R' p' =>
              w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) s
            else G.repricedMeasure γ (r.prodFiberTotal (fun R' p' =>
              w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) s) ∧
      discreteRelEntropy ((bif cut' then G'.cutRepricedMeasure γ' m' s'
          else G'.repricedMeasure γ' m' s').map r.forgetDerivation)
        (bif cut then G.cutRepricedMeasure γ (r.prodFiberTotal (fun R' p' =>
            w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) s
          else G.repricedMeasure γ (r.prodFiberTotal (fun R' p' =>
            w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) s) ≤
        ∑ R', ENNReal.ofReal (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s' R') *
          ∑ p : G.Production (r.vmap R'),
            klTerm (r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' p)
              ((G.cutIf cut).repricedOutput γ (r.prodFiberTotal (fun R' p' =>
                w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) (r.vmap R') p)) := by
  have hnn : ∀ R (p : G.Production R), 0 ≤ r.prodFiberTotal (fun R' p' =>
      w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p') R p := fun R p =>
    Finset.sum_nonneg fun e' _ => mul_nonneg (mul_nonneg (hw0 _) (div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))) (hm'.nonneg _ _)
  refine ⟨⟨hnn, fun R => r.sum_copyMixture hm'.share hw1 R⟩, fun hsv => ?_,
    fun hgc => ⟨mergeBack_closest r hadm hadm' cut cut' hm0 hm' _ hgc, ?_⟩⟩
  · have hmix := r.isShareVector_copyMixture hsv hw0 hw1
    have hgc : (G.cutIf cut).IsGatedClosedShare (r.prodFiberTotal (fun R' p' =>
        w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p')) :=
      IsGatedClosedShare.of_pos (cutIf_productive G cut hadm.productive) hmix.1 hmix.2
    exact ⟨hmix, (drawnChart_gated_safe hadm cut hgc).2.2.2.2, drawnChart_safe hadm cut hmix⟩
  · obtain ⟨-, -, hP, -, hPsub⟩ := G'.repricedOutput_pricing_of_isGatedClosedShare hadm' cut' hm'
    obtain ⟨-, -, hPx, -, hPxsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hgc
    have key := r.discreteRelEntropy_map_forgetDerivation_le hP hPsub hPx hPxsub
    rw [← arm_repricedMeasure_eq_rowsMeasure G' cut' γ' m' s',
      ← arm_repricedMeasure_eq_rowsMeasure G cut γ _ s] at key
    exact key


end GrammarCoarsening.Refinement

end PricedGrammars

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace GrammarCoarsening.Refinement

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'} {s : V}
  {s' : V'}

/-- **Forgetting commutes with the posterior mixture**: along a refinement, the push-forward of
the posterior mixture of a law given the fibre data is the posterior mixture of the push-forward of
the law given the data. -/
theorem map_posteriorMix_fiberData (r : Refinement G' s' G s) (d : G.ObservationData s)
    (ν : Measure (G'.Derivation s')) :
    ((r.fiberData d).posteriorMix ν).map r.forgetDerivation =
      d.posteriorMix (ν.map r.forgetDerivation) := by
  have hm : Measurable r.forgetDerivation := Measurable.of_discrete
  refine Measure.ext_of_singleton fun τ => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, ObservationData.posteriorMix_eq,
    ObservationData.posteriorMix_eq, Measure.coe_finsetSum, Measure.coe_finsetSum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete, Measure.map_apply hm MeasurableSet.of_discrete,
    Measure.map_apply hm MeasurableSet.of_discrete]
  rfl

/-- The observed likelihood of a law on the fibre data is that of its push-forward along
forgetting on the data. -/
theorem observationLikelihood_fiberData (r : Refinement G' s' G s) (d : G.ObservationData s)
    (ν : Measure (G'.Derivation s')) :
    (r.fiberData d).observationLikelihood ν =
      d.observationLikelihood (ν.map r.forgetDerivation) := by
  rw [ObservationData.observationLikelihood_eq, ObservationData.observationLikelihood_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

end GrammarCoarsening.Refinement

end PricedGrammars
