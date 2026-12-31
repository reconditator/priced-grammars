/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.ShareEstimatorNormality

/-!
# The plug-in estimate at draws of any law of finite mean size on derivations

Let `μ` be any probability law on the derivations from `s` with finite expected size; it need not be
the derivation law of any grammar. For independent draws from `μ`, the production counts of the
first `n` draws divided by `n` converge almost surely to the expected counts `t^μ` under `μ`, and
the plug-in estimate converges almost surely to the maximisation step `m⁺_μ` at `μ`, at an
admissible charge, on either priced skeleton and for every base. At a rule `μ` visits, the limit is
the count-system share of `t^μ` (productions `μ` never uses are allowed); at a rule `μ` never
visits, the limit is the base row `m⁰` (`Skeleton.arm_mStep_of_ruleMass_eq_zero`). When every
production has positive expected count and the base is a share vector, `m⁺_μ` is moreover a share
vector whose pricing reproduces the expected counts of `μ`; by `Skeleton.arm_mStep_pythagorean` and
`Skeleton.arm_mStep_moments` its pricing is the law closest to `μ` in relative entropy among the
pricings of gated closed share vectors.

## Main results

* `Skeleton.ae_tendsto_count_div_expectedCountsUnder` — `μ` of finite expected size, a data
  sample of `μ`: the counts divided by `n` converge almost surely to `t^μ` at every production.
* `Skeleton.ae_tendsto_plugIn_mStep` — admissible charge, either arm, any base, `μ` a probability
  law of finite expected size: the plug-in estimate converges almost surely to the maximisation
  step at `μ` at every production (the base row at the rules `μ` never visits).
* `Skeleton.ae_tendsto_plugIn_mStep_of_pos` — admissible charge, either arm, a base share vector,
  `μ` a probability law of finite expected size with every production of positive expected
  count: the maximisation step is a share vector, its pricing has expected uses `t^μ` from `s`,
  and the plug-in estimate converges to it almost surely.

## Modeling decisions

* The draws are a data sample of `μ` (`Skeleton.IsDataSample`): independent, each of law `μ`; the
  plug-in estimate of the first `n` draws is that of the unweighted corpus `Corpus.ofSeq`.
* The limit is the library's maximisation step: `Skeleton.mStep` on the full arm,
  `Skeleton.cutMStep` on the cut arm, the count-system shares of `t^μ` on the priced skeleton.
* The visited rules are those of positive rule mass of `t^μ`; they are closed under the
  productions `μ` uses. On the other rules the counts are replaced by the expected uses of the
  pricing at equal shares, which changes no count-system share at a visited rule
  (`Skeleton.countSystemShares_eq_ite_splice`) and keeps the spectral radius of the count matrix
  below one (`Skeleton.spectralRadius_countMatrix_splice_lt_one`); the count-system shares are then
  continuous there within the nonnegative count vectors
  (`Skeleton.continuousWithinAt_countSystemShares`).

## Scope

* The rule type is a `Type` (the strong law for data samples is stated there) and finite.
* No rate of convergence is claimed.

## Tags

plug-in estimate, strong consistency, maximisation step, closest priced law, data sample
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The strong law for the production counts at any law.** For independent draws from any law
`μ` on derivations from `s` with finite expected size, the production counts of the first `n`
unweighted draws, divided by `n`, converge almost surely at every production to the expected
counts under `μ`. -/
theorem ae_tendsto_count_div_expectedCountsUnder {μ : Measure (G.Derivation s)}
    (hμ : G.HasFiniteMeanSize μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ μ) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / (n : ℝ))
      atTop (𝓝 (G.expectedCountsUnder μ R p)) := by
  have h : ∀ R (p : G.Production R), ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / (n : ℝ))
      atTop (𝓝 (G.expectedCountsUnder μ R p)) := by
    intro R p
    have hfin := lintegral_derivProductionCount_ne_top μ hμ p
    have hm : AEMeasurable (fun τ => DerivationLaw.derivProductionCount G p τ) μ :=
      Measurable.of_discrete.aemeasurable
    have hint := integrable_toReal_of_lintegral_ne_top hm hfin
    filter_upwards [hdata.ae_tendsto_integral hint] with ω hω
    rw [expectedCountsUnder_apply, ← integral_toReal hm (ae_lt_top' hm hfin)]
    refine hω.congr fun n => ?_
    rw [Corpus.ofSeq_count]
    simp
  rw [ae_all_iff]
  intro R
  rw [ae_all_iff]
  exact h R

/-- **The plug-in estimate at draws of any law.** At an admissible charge, on either priced
skeleton, for every base `m⁰` and every probability law `μ` on derivations from `s` with finite
expected size: for independent draws from `μ`, the plug-in estimate of the first `n` unweighted
draws converges almost surely, at every production, to the maximisation step at `μ`. At a rule of
positive expected count under `μ` the limit is the count-system share of the expected counts
(productions `μ` never uses are allowed); at a rule `μ` never visits it is the base row `m⁰`
(`Skeleton.arm_mStep_of_ruleMass_eq_zero`). -/
theorem ae_tendsto_plugIn_mStep (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ μ) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
          R p) atTop (𝓝 (cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ) R p)) := by
  have : Nonempty V := ⟨s⟩
  set H := G.cutIf cut with hH
  set N0 := G.expectedCountsUnder μ with hN0def
  set U := G.drawnUses cut γ G.equalShares s with hUdef
  have hU : ∀ R (p : G.Production R), 0 < U R p := drawnUses_pos hadm cut isShareVector_equalShares
  have hflowG := (anchoredFlow_instances G s γ hadm false).2.1 μ inferInstance hμ
  have hflowH := (anchoredFlow_instances G s γ hadm cut).2.1 μ inferInstance hμ
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N0 R p := fun _ _ => ENNReal.toReal_nonneg
  have hclosed0 : ∀ R (p : H.Production R) S, 0 < N0 R p → H.mult R p S ≠ 0 →
      0 < H.ruleMass N0 S := fun _ _ _ hp hm => ruleMass_pos_of_conservesFlow hflowH.1 hp hm
  set A : V → Prop := fun R => 0 < H.ruleMass N0 R with hA
  set N0s : H.ProdFun := fun R p => if A R then N0 R p else U R p with hN0sdef
  have hN0s : ∀ R (p : H.Production R), 0 ≤ N0s R p := fun R p => by
    simp only [hN0sdef]; split_ifs
    · exact hN0 R p
    · exact (hU R p).le
  have hmass : ∀ R, 0 < H.ruleMass N0s R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    by_cases hR : A R
    · have : H.ruleMass N0s R = H.ruleMass N0 R :=
        Finset.sum_congr rfl fun q _ => if_pos hR
      rw [this]; exact hR
    · have : H.ruleMass N0s R = ∑ q, U R q :=
        Finset.sum_congr rfl fun q _ => if_neg hR
      rw [this]
      exact lt_of_lt_of_le (hU R q)
        (Finset.single_le_sum (f := fun q => U R q) (fun q _ => (hU R q).le) (Finset.mem_univ q))
  have hρ : spectralRadius ℂ ((H.countMatrix N0s).map Complex.ofReal) < 1 :=
    H.spectralRadius_countMatrix_splice_lt_one (N₁ := N0) (N₂ := U) hN0 (fun R p => (hU R p).le)
      (summable_countMatrix_pow_of_anchored hflowG.1 hflowG.2 cut)
      (summable_countMatrix_pow_of_anchored (conservesFlow_drawnUses hadm cut
        isShareVector_equalShares) (isAnchored_drawnUses hadm cut isShareVector_equalShares) cut)
      hclosed0
  have hx : 0 ≤ H.countSystemSolution γ N0s :=
    H.countSystemSolution_nonneg hN0s fun R p => (hadm.charge_pos R p).le
  have hcont := continuousWithinAt_countSystemShares (H := H) γ m0
    (N0 := fun a => N0s a.1 a.2) (fun a => hN0s a.1 a.2) hmass hρ
    (fun R => (H.sum_mul_prodChargeFun_pos hadm.charge_pos hx hN0s (hmass R)).ne')
  have htarget : cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ) =
      fun R p => if A R then H.countSystemShares γ m0 N0s R p else m0 R p := by
    rw [← countSystemShares_eq_ite_splice (H := H) γ m0 N0 U hN0 hclosed0]
    cases cut <;> rfl
  -- almost surely no draw uses a production of a rule that `μ` never visits
  have hzero : ∀ᵐ ω ∂P, ∀ (i : ℕ) (R : V) (p : G.Production R), ¬ A R →
      DerivationLaw.derivProductionCount G p (τ i ω) = 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro R
    rw [ae_all_iff]; intro p
    by_cases hR : A R
    · exact Eventually.of_forall fun _ h => absurd hR h
    have hNp : N0 R p = 0 := by
      have hm : H.ruleMass N0 R = 0 := le_antisymm (not_lt.1 hR)
        (Finset.sum_nonneg fun q _ => hN0 R q)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN0 R q).1 hm p (Finset.mem_univ p)
    have hfin := lintegral_derivProductionCount_ne_top μ hμ p
    have hl : ∫⁻ t, DerivationLaw.derivProductionCount G p t ∂μ = 0 := by
      rw [hN0def, expectedCountsUnder_apply, ENNReal.toReal_eq_zero_iff] at hNp
      exact hNp.resolve_right hfin
    have hae : ∀ᵐ t ∂μ, DerivationLaw.derivProductionCount G p t = 0 :=
      (lintegral_eq_zero_iff Measurable.of_discrete).1 hl
    have hlaw := hdata.hasLaw i
    rw [← hlaw.map_eq] at hae
    filter_upwards [ae_of_ae_map hlaw.aemeasurable hae] with ω hω _
    exact hω
  filter_upwards [ae_tendsto_count_div_expectedCountsUnder hμ hdata, hzero] with ω hω hz R p
  set c := fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count
    with hc
  have hc0 : ∀ n R (p : G.Production R), ¬ A R → c n R p = 0 := by
    intro n R p hR
    simp only [hc, Corpus.ofSeq_count, hz _ R p hR, ENNReal.toReal_zero, mul_zero,
      Finset.sum_const_zero]
  have hmass0 : ∀ n R, ¬ A R → ¬ 0 < H.ruleMass (c n) R := by
    intro n R hR
    have h0 : H.ruleMass (c n) R = 0 := Finset.sum_eq_zero fun q _ => hc0 n R q hR
    rw [h0]; exact lt_irrefl 0
  have hcnn : ∀ n R (p : G.Production R), 0 ≤ c n R p := fun n R p => by
    simp only [hc, Corpus.ofSeq_count, one_mul]; positivity
  have hev : ∀ᶠ n : ℕ in atTop, ∀ R, A R → 0 < H.ruleMass (c n) R := by
    rw [eventually_all]
    intro R
    by_cases hR : A R
    · have hsum : Tendsto (fun n : ℕ => (∑ q : G.Production R, c n R q) / (n : ℝ)) atTop
          (𝓝 (∑ q : G.Production R, N0 R q)) := by
        simp only [Finset.sum_div]
        exact tendsto_finsetSum _ fun q _ => hω R q
      filter_upwards [hsum.eventually (lt_mem_nhds hR), eventually_gt_atTop 0] with n hn hn0 _
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      exact (div_pos_iff_of_pos_right hn').1 hn
    · exact Eventually.of_forall fun _ h => absurd h hR
  rw [htarget]
  by_cases hR : A R
  · simp only [if_pos hR]
    have hz' : Tendsto (fun n : ℕ => fun a : Σ R : V, G.Production R =>
        if A a.1 then c n a.1 a.2 / (n : ℝ) else U a.1 a.2) atTop (𝓝 fun a => N0s a.1 a.2) := by
      refine tendsto_pi_nhds.2 fun a => ?_
      by_cases ha : A a.1
      · simp only [hN0sdef, if_pos ha]; exact hω a.1 a.2
      · simp only [hN0sdef, if_neg ha]; exact tendsto_const_nhds
    have hnn : ∀ n : ℕ, (fun a : Σ R : V, G.Production R =>
        if A a.1 then c n a.1 a.2 / (n : ℝ) else U a.1 a.2) ∈
        {N : (Σ R : V, H.Production R) → ℝ | 0 ≤ N} := by
      intro n a
      simp only
      split_ifs
      · exact div_nonneg (hcnn n a.1 a.2) (Nat.cast_nonneg n)
      · exact (hU a.1 a.2).le
    have hlim := hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz', Eventually.of_forall hnn⟩)
    refine ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R)) p).congr' ?_
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hsplice : (fun R p => if 0 < H.ruleMass (c n) R then c n R p else (n : ℝ) * U R p) =
        fun R p => (n : ℝ) * (if A R then c n R p / (n : ℝ) else U R p) := by
      funext T q
      by_cases hT : A T
      · rw [if_pos (hn T hT), if_pos hT, mul_div_cancel₀ _ hn'.ne']
      · rw [if_neg (hmass0 n T hT), if_neg hT]
    have key : H.countSystemShares γ m0 (c n) R p =
        H.countSystemShares γ m0 (fun R p => if A R then c n R p / (n : ℝ) else U R p) R p := by
      have h1 := congrFun (congrFun (countSystemShares_eq_ite_splice (H := H) γ m0 (c n)
        (fun R p => (n : ℝ) * U R p) (hcnn n)
        (fun R p S hp hm => Corpus.cutIf_count_closed
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) cut R p S hp hm)) R) p
      rw [h1, if_pos (hn R hR)]
      exact (congrFun (congrFun (congrArg (H.countSystemShares γ m0) hsplice) R) p).trans
        (congrFun (congrFun (countSystemShares_const_mul H γ m0 _ hn') R) p)
    rw [Corpus.plugIn_eq_shareAtCounts]
    exact key.symm
  · simp only [if_neg hR]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [Corpus.plugIn_eq_shareAtCounts]
    exact (shareAtCounts_of_not_pos _ _ _ _ _ (hmass0 n R hR) p).symm

/-- **The plug-in estimate at draws of any law that uses every production.** At an admissible
charge, on either priced skeleton, for every base share vector `m⁰` and every probability law `μ`
on derivations from `s` with finite expected size under which every production has positive
expected count: the maximisation step `m⁺_μ` at `μ` is a share vector, the expected uses from `s`
of its pricing are the expected counts under `μ`, and for independent draws from `μ` the plug-in
estimate of the first `n` unweighted draws converges almost surely to `m⁺_μ` at every
production. -/
theorem ae_tendsto_plugIn_mStep_of_pos (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ)
    (hpos : ∀ R (p : G.Production R), 0 < G.expectedCountsUnder μ R p)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ μ) :
    G.IsShareVector (cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ)) ∧
    G.drawnUses cut γ (cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ)) s =
      G.expectedCountsUnder μ ∧
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
          R p) atTop (𝓝 (cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ) R p)) := by
  have htarget : cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ) =
      (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder μ) := by
    cases cut <;> rfl
  have hflow := ((anchoredFlow_instances G s γ hadm false).2.1 μ inferInstance hμ).1
  have hvis : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder μ) R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hpos R q)
      (Finset.single_le_sum (fun q _ => (hpos R q).le) (Finset.mem_univ q))
  rw [htarget]
  exact ⟨(drawnUses_countSystemShares hadm cut hm0 hpos hflow).1,
    (drawnUses_countSystemShares hadm cut hm0 hpos hflow).2,
    htarget ▸ ae_tendsto_plugIn_mStep G s γ hadm cut m0 μ hμ P τ hdata⟩

end Skeleton

end PricedGrammars
