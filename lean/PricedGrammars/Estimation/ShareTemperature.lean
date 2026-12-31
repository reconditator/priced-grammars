/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.PerTreeRatioWitness
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.ReferencelessRulePricing
import PricedGrammars.Pricing.SoftmaxChartSmooth

/-!
# Shares at a temperature

The tempered shares `m^T = softmaxShare (log m⁰ + (log m − log m⁰)/T)` interpolate between base
shares `m⁰` (at `T = ∞`) and the shares concentrated on the productions maximising `m/m⁰` (at
`T → 0⁺`). This file proves what the drawn rows do along that path, on either arm of the skeleton
chosen by the cut flag, at an admissible grammar and a general charge.

## Main results

* `temperedShares_safe` — for `T > 0` the tempered shares are a share vector, the solve from
  zero is a fixed point and the drawn rows are proper, strictly positive and
  subcritical; the drawn rows are `C¹` in `T` on `(0, ∞)`; the tempered shares tend to `m⁰` as
  `T → ∞`.
* `analyticOnNhd_drawnChart_temperedShares` — the drawn rows are real-analytic in `T` on
  `(0, ∞)`.
* `temperLimit` and `temperedShares_zero_limit` — as `T → 0⁺` the tempered shares converge to a
  closed share vector supported exactly on the argmax of `m/m⁰`; if that support is productive on
  the priced skeleton the drawn rows converge to its re-priced output, otherwise the largest solved
  charge diverges.
* `temperedShares_referenceless` — at a rule referencing no rule and carrying one common charge,
  the drawn row is `m/n`, and tempering from equal shares is row tempering `P^{1/T}/Σ P^{1/T}`
  there; `treeSkeleton_temper_ne_rowTemper` shows it is not row tempering on the one-rule tree
  skeleton at unit charge.
* `drawnChart_temperedShares_chartInv_smul` — read in the chart of the charge, tempering is
  invariant under proportional charges.

## Modeling decisions

* **Pricing coordinates.** Tempering moves shares only (a logit interpolation); the rows are always
  the pricing output at the from-zero solve of the shares.
* **The arm is a Boolean** selecting the priced skeleton `G.cutIf cut`; its productions
  are those of `G`.
* **The zero-temperature limit** is named explicitly: on the argmax of `m/m⁰` it is `m⁰`
  renormalised to the out-degree, zero elsewhere.
* **Continuum limits from sequences.** The `T → 0⁺` limits of the pricing are obtained from the
  sequential closed-face limits, since `𝓝[>] 0` is countably generated.

## Scope

* The witness that tempering differs from row tempering is one skeleton at one charge; no claim
  is made at every other rule.
* Nothing is said about rates of convergence in `T`.

## Tags

witness
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

section Limits

variable (G : Skeleton V)

/-- **Tempered shares tend to the base shares as `T → ∞`**, for a share vector `m⁰`. -/
theorem tendsto_temperedShares_atTop {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (m : G.ProdFun) (R : V) (p : G.Production R) :
    Tendsto (fun T => G.temperedShares m0 T m R p) atTop (𝓝 (m0 R p)) := by
  have hθ : Tendsto (fun T => G.temperLogits m0 T m) atTop
      (𝓝 (fun R p => Real.log (m0 R p))) := by
    refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
    simp only [temperLogits_apply]
    have := (tendsto_const_nhds (x := Real.log (m R p) - Real.log (m0 R p))).div_atTop
      tendsto_id
    simpa using (tendsto_const_nhds (x := Real.log (m0 R p))).add this
  have hc := ((SoftmaxChartSmooth.analyticAt_softmaxShare G
    (fun R p => Real.log (m0 R p))).continuousAt.tendsto).comp hθ
  rw [G.softmaxShare_log_eq hm0.1 hm0.2] at hc
  have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc R) p
  simpa [Function.comp_def, temperedShares_eq] using this

open Classical in
/-- **The zero-temperature shares** of `m` from base shares `m⁰`: on the productions of a rule
maximising `m/m⁰`, the base shares renormalised to the out-degree; zero elsewhere. JUNK VALUES:
`m/m⁰` is read as `0` where `m⁰` is `0`, and every value at a rule is `0` where the base shares on
its maximising productions sum to `0`. -/
noncomputable def temperLimit (m0 m : G.ProdFun) : G.ProdFun :=
  fun R p => (G.n R : ℝ) *
    ((if ∀ q : G.Production R, m R q / m0 R q ≤ m R p / m0 R p then m0 R p else 0) /
      ∑ q : G.Production R, if ∀ q' : G.Production R, m R q' / m0 R q' ≤ m R q / m0 R q then m0 R q
          else 0)

open Classical in
/-- The argmax mass of a rule, the sum of the base shares `m⁰` over its productions maximising
`m/m⁰`, is positive. Here `m⁰` is strictly positive. -/
lemma sum_argmax_pos {m0 m : G.ProdFun} (hm0 : ∀ R (p : G.Production R), 0 < m0 R p) {R : V}
    (p : G.Production R) :
    0 < ∑ q : G.Production R,
      if ∀ q' : G.Production R, m R q' / m0 R q' ≤ m R q / m0 R q then m0 R q else 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun q => m R q / m0 R q)
    ⟨p, Finset.mem_univ p⟩
  refine Finset.sum_pos' (fun r _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
  · split_ifs
    · exact (hm0 R r).le
    · exact le_rfl
  · rw [if_pos fun q' => hq q' (Finset.mem_univ q')]
    exact hm0 R q

open Classical in
/-- The zero-temperature shares of `m` from base shares `m⁰` are a closed share vector supported
exactly on the argmax of `m/m⁰`. Here `m⁰` is strictly positive. -/
theorem temperLimit_isClosedShare {m0 : G.ProdFun} (hm0 : ∀ R (p : G.Production R), 0 < m0 R p)
    (m : G.ProdFun) :
    G.IsClosedShare (G.temperLimit m0 m) ∧
      ∀ R, G.supportMask (G.temperLimit m0 m) R =
        Finset.univ.filter fun p : G.Production R => ∀ q : G.Production R, m R q / m0 R q ≤ m R p
            / m0 R p := by
  refine ⟨⟨fun R p => ?_, fun R => ?_⟩, fun R => ?_⟩
  · refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg ?_ (sum_argmax_pos G hm0 p).le)
    split_ifs
    · exact (hm0 R p).le
    · exact le_rfl
  · obtain ⟨p⟩ : Nonempty (G.Production R) := inferInstance
    simp only [temperLimit, ← Finset.mul_sum, ← Finset.sum_div]
    rw [div_self (sum_argmax_pos G hm0 p).ne', mul_one]
  · ext p
    rw [mem_supportMask, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hn : (0 : ℝ) < G.n R := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
    have hs := sum_argmax_pos G hm0 (m := m) p
    constructor
    · intro h
      by_contra hp
      simp only [temperLimit, if_neg hp, zero_div, mul_zero] at h
      exact lt_irrefl 0 h
    · intro hp
      simp only [temperLimit, if_pos hp]
      exact mul_pos hn (div_pos (hm0 R p) hs)

open Classical in
/-- **Tempered shares at `T → 0⁺`** converge to the zero-temperature shares. Here the shares `m` and
the base shares `m⁰` are strictly positive. -/
theorem tendsto_temperedShares_temperLimit {m0 m : G.ProdFun}
    (hm0 : ∀ R (p : G.Production R), 0 < m0 R p) (hm : ∀ R (p : G.Production R), 0 < m R p) (R : V)
    (p : G.Production R) :
    Tendsto (fun T => G.temperedShares m0 T m R p) (𝓝[>] 0) (𝓝 (G.temperLimit m0 m R p)) := by
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_max_image Finset.univ (fun q => m R q / m0 R q)
    ⟨p, Finset.mem_univ p⟩
  set c := Real.log (m R q₀ / m0 R q₀)
  have hr : ∀ q : G.Production R, 0 < m R q / m0 R q := fun q => div_pos (hm R q) (hm0 R q)
  -- each shifted exponential converges to its zero-temperature mass
  have hq : ∀ q : G.Production R, Tendsto (fun T => Real.exp (G.temperLogits m0 T m R q - c / T))
      (𝓝[>] 0) (𝓝 (if ∀ q' : G.Production R, m R q' / m0 R q' ≤ m R q / m0 R q then m0 R q
        else 0)) := by
    intro q
    simp_rw [G.temperLogits_sub_div (hm0 R q) (hm R q)]
    split_ifs with hmax
    · have heq : m R q / m0 R q = m R q₀ / m0 R q₀ :=
        le_antisymm (hq₀ q (Finset.mem_univ q)) (hmax q₀)
      simp only [c, heq, sub_self, zero_div, add_zero, Real.exp_log (hm0 R q)]
      exact tendsto_const_nhds
    · simp only [not_forall, not_le] at hmax
      obtain ⟨q', hq'⟩ := hmax
      have hlt : m R q / m0 R q < m R q₀ / m0 R q₀ :=
        hq'.trans_le (hq₀ q' (Finset.mem_univ q'))
      have hneg : Real.log (m R q / m0 R q) - c < 0 :=
        sub_neg.2 (Real.log_lt_log (hr q) hlt)
      have h1 : Tendsto (fun T : ℝ => (Real.log (m R q / m0 R q) - c) / T) (𝓝[>] 0) atBot := by
        simp_rw [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ h1)
  have hsum := tendsto_finsetSum Finset.univ fun q _ => hq q
  have hlim := ((hq p).div hsum (sum_argmax_pos G hm0 p).ne').const_mul (G.n R : ℝ)
  refine hlim.congr fun T => ?_
  rw [temperedShares_eq, G.softmaxShare_eq_sub _ R p (c / T)]
  rfl

end Limits

section Pricing

variable [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The drawn rows are real-analytic in the temperature** on `(0, ∞)`, at an admissible grammar,
on either arm. -/
theorem analyticOnNhd_drawnChart_temperedShares (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (m m0 : G.ProdFun) :
    AnalyticOnNhd ℝ (fun T : ℝ => G.drawnChart cut γ (G.temperedShares m0 T m)) (Set.Ioi 0) := by
  intro T hT
  have hT0 : T ≠ 0 := (Set.mem_Ioi.1 hT).ne'
  set a : G.ProdFun := fun R p => Real.log (m0 R p)
  set b : G.ProdFun := fun R p => Real.log (m R p) - Real.log (m0 R p)
  have hfun : (fun T : ℝ => G.temperLogits m0 T m) = fun T => a + T⁻¹ • b := by
    funext T R p
    simp [a, b, temperLogits_apply, div_eq_inv_mul]
  have hlog : AnalyticAt ℝ (fun T : ℝ => G.temperLogits m0 T m) T := by
    rw [hfun]
    exact analyticAt_const.add ((analyticAt_inv hT0).smul analyticAt_const)
  have hout := analyticOnNhd_drawnChart_softmaxShare hadm cut (G.temperLogits m0 T m)
    (Set.mem_univ _)
  simp only [temperedShares_eq]
  exact AnalyticAt.comp (g := fun θ => G.drawnChart cut γ (G.softmaxShare θ))
    (f := fun T => G.temperLogits m0 T m) hout hlog

/-- **Tempering is safe at every positive temperature.** At an admissible grammar, on either arm,
for base shares `m⁰` a share vector and any `m`: at every `T > 0` the tempered shares are a share
vector, the solve from zero on the priced skeleton is a fixed point, and the drawn rows are proper,
strictly positive and subcritical; `T ↦` drawn rows is `C¹` on `(0, ∞)`; and the tempered shares
tend to `m⁰` as `T → ∞`.

Kept, though the proof does not read it: `0 < T`. A temperature is positive; at zero there are no
tempered shares. -/
theorem temperedShares_safe (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) :
    (∀ T : ℝ, 0 < T → G.IsShareVector (G.temperedShares m0 T m) ∧
      ((G.cutIf cut).IsNonnegFixedPoint γ (G.temperedShares m0 T m)
          ((G.cutIf cut).chargedLfp γ (G.temperedShares m0 T m)) ∧
        G.IsProperLaw (G.drawnChart cut γ (G.temperedShares m0 T m)) ∧
        G.IsPositiveLaw (G.drawnChart cut γ (G.temperedShares m0 T m)) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ (G.temperedShares m0 T m)))) ∧
    ContDiffOn ℝ 1 (fun T : ℝ => G.drawnChart cut γ (G.temperedShares m0 T m)) (Set.Ioi 0) ∧
    (∀ R (p : G.Production R),
      Tendsto (fun T => G.temperedShares m0 T m R p) atTop (𝓝 (m0 R p))) := by
  refine ⟨fun T _ => ?_,
    (analyticOnNhd_drawnChart_temperedShares hadm cut m m0).contDiffOn (uniqueDiffOn_Ioi 0),
    G.tendsto_temperedShares_atTop hm0 m⟩
  have hsv : G.IsShareVector (G.temperedShares m0 T m) :=
    ⟨G.softmaxShare_pos _, G.softmaxShare_isShareNormalized _⟩
  exact ⟨hsv, ChargedLfp.isNonnegFixedPoint_chargedLfp (G :=
      G.cutIf cut)
    hadm.charge_pos hsv.1 (G.cutIf_productive cut hadm.productive),
    drawnChart_safe hadm cut hsv⟩

open Classical in
/-- **Tempering to zero temperature.** At an admissible grammar, on either arm, for share vectors
`m`, `m⁰`: as `T → 0⁺` the tempered shares converge to a closed share vector supported exactly on
the argmax of `m/m⁰`; if that support is productive on the priced skeleton, the drawn rows converge
to its re-priced output; otherwise the largest solved charge of the priced skeleton diverges. -/
theorem temperedShares_zero_limit (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m m0 : G.ProdFun} (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0) :
    ∃ mbar : G.ProdFun, ∃ hmbar : G.IsClosedShare mbar,
      (∀ R, G.supportMask mbar R =
        Finset.univ.filter fun p : G.Production R => ∀ q : G.Production R, m R q / m0 R q ≤ m R p
            / m0 R p) ∧
      (∀ R (p : G.Production R),
        Tendsto (fun T => G.temperedShares m0 T m R p) (𝓝[>] 0) (𝓝 (mbar R p))) ∧
      (((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive →
        ∀ R (p : G.Production R), Tendsto (fun T => G.drawnChart cut γ (G.temperedShares m0 T m) R
            p)
          (𝓝[>] 0) (𝓝 ((G.cutIf cut).repricedOutput γ mbar R p))) ∧
      (¬ ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive →
        Tendsto (fun T => ⨆ R,
            (G.cutIf cut).chargedLfp γ (G.temperedShares m0 T m) R)
          (𝓝[>] 0) atTop) := by
  set H := G.cutIf cut
  set mbar := G.temperLimit m0 m
  obtain ⟨hclosed, hsupp⟩ := G.temperLimit_isClosedShare hm0.1 m
  have hlim := G.tendsto_temperedShares_temperLimit hm0.1 hm.1
  have hclosedH : H.IsClosedShare mbar := hclosed
  have hmult : ∀ T, H.IsUnnormalizedShares (G.temperedShares m0 T m) := fun T => G.softmaxShare_pos
      _
  refine ⟨mbar, hclosed, hsupp, hlim, fun hprod R p => ?_, fun hprod => ?_⟩
  · have hvec : Tendsto (fun T => G.drawnChart cut γ (G.temperedShares m0 T m)) (𝓝[>] 0)
        (𝓝 (H.repricedOutput γ mbar)) := by
      rw [H.repricedOutput_eq γ mbar, ← H.maskLaw_faceShares_eq_chart γ mbar
        hclosedH.2.isKeptSet_supportMask hclosedH.1, tendsto_iff_seq_tendsto]
      intro x hx
      exact H.tendsto_chart_maskLaw_of_productive_maskSub γ
        hadm.charge_pos mbar hclosedH (fun t => hmult (x t))
        (fun R p => (hlim R p).comp hx) hprod
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hvec R) p
  · rw [tendsto_iff_seq_tendsto]
    intro x hx
    exact H.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
      (G.cutIf_productive cut hadm.productive) γ
      hadm.charge_pos mbar hclosedH (fun t => hmult (x t))
      (tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => (hlim R p).comp hx) hprod

/-- At an admissible grammar, on either arm, at a rule referencing no rule and carrying one common
charge, the drawn row at a share vector is the share row divided by the out-degree. -/
lemma drawnChart_referenceless (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) {L : V} (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) {u : ℝ}
    (hu : ∀ p : G.Production L, γ L p = u) (p : G.Production L) :
    G.drawnChart cut γ m L p = m L p / G.n L := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp (G :=
      G.cutIf cut)
    hadm.charge_pos hm.1 (G.cutIf_productive cut hadm.productive)
  have hrow : (G.cutIf cut).pricingOutput γ m _ L p =
      m L p / γ L p / ∑ q : G.Production L, m L q / γ L q :=
    (G.cutIf cut).pricingOutput_of_forall_mult_eq_zero
      (G.cutIf_mult_eq_zero_of_forall cut hL) (hfix.2 L) p
  have hu0 : 0 < u := hu p ▸ hadm.charge_pos L p
  have e : G.drawnChart cut γ m L p =
      (G.cutIf cut).pricingOutput γ m ((G.cutIf cut).chargedLfp γ m) L p :=
    congrFun (congrFun ((G.cutIf cut).chart_eq γ m) L) p
  rw [e, hrow]
  simp only [hu]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hu0.ne', hm.2 L]

omit [DecidableEq V] in
/-- Tempered shares from equal shares at a positive `m`: `n_R · m^{1/T} / Σ m^{1/T}`. -/
lemma temperedShares_equalShares {m : G.ProdFun} (hm : ∀ R (p : G.Production R), 0 < m R p) (T : ℝ)
    (R : V) (p : G.Production R) :
    G.temperedShares G.equalShares T m R p =
      (G.n R : ℝ) * (m R p ^ (1 / T) / ∑ q : G.Production R, m R q ^ (1 / T)) := by
  have h : ∀ q : G.Production R, Real.exp (G.temperLogits G.equalShares T m R q) = m R q ^ (1 / T)
      := by
    intro q
    rw [temperLogits_apply, Real.rpow_def_of_pos (hm R q)]
    simp only [equalShares, unitCharge, Real.log_one, zero_add, sub_zero]
    ring_nf
  simp only [temperedShares_eq, softmaxShare, h]

/-- **Tempering at a referenceless rule.** At an admissible grammar, on either arm, at a rule `L`
none of whose productions references a rule and whose productions carry one common charge `u`:
the drawn row at a share vector `m` is `m/n_L`, and the drawn row at the shares tempered from
equal shares is the row tempering `P^{1/T}/Σ P^{1/T}` of the drawn row `P` at `m`.

Kept, though the proof does not read it: `0 < T`. A temperature is positive; at zero there are no
tempered shares. -/
theorem temperedShares_referenceless (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) {L : V}
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) {u : ℝ} (hu : ∀ p : G.Production L, γ L
        p = u) :
    (∀ p : G.Production L, G.drawnChart cut γ m L p = m L p / G.n L) ∧
    (∀ T : ℝ, 0 < T → ∀ p : G.Production L,
      G.drawnChart cut γ (G.temperedShares G.equalShares T m) L p =
        G.drawnChart cut γ m L p ^ (1 / T) /
          ∑ q : G.Production L, G.drawnChart cut γ m L q ^ (1 / T)) := by
  refine ⟨drawnChart_referenceless hadm cut hm hL hu, fun T _ p => ?_⟩
  have hsv : G.IsShareVector (G.temperedShares G.equalShares T m) :=
    ⟨G.softmaxShare_pos _, G.softmaxShare_isShareNormalized _⟩
  have hn : (0 : ℝ) < G.n L := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
  rw [drawnChart_referenceless hadm cut hsv hL hu, G.temperedShares_equalShares hm.1]
  simp only [drawnChart_referenceless hadm cut hm hL hu]
  have hdiv : ∀ q : G.Production L, (m L q / G.n L) ^ (1 / T) = m L q ^ (1 / T) / (G.n L : ℝ) ^ (1
      / T) :=
    fun q => Real.div_rpow (hm.1 L q).le hn.le _
  simp only [hdiv, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hn _).ne']
  field_simp

/-- **Tempering is invariant under proportional charges** in the chart of the charge. For any rows
`Q`, `Q⁰` and `λ > 0`, on either arm, the drawn rows at charge `λγ` and the shares tempered between
the shares the chart reads off `Q⁰` and `Q` at `λγ` equal those at charge `γ`. -/
theorem drawnChart_temperedShares_chartInv_smul (cut : Bool) (Q Q0 : G.ProdFun) {lam : ℝ}
    (hlam : 0 < lam) (T : ℝ) :
    G.drawnChart cut (fun R p => lam * γ R p)
        (G.temperedShares ((G.cutIf cut).chartInv (fun R p => lam * γ R p) Q0) T
          ((G.cutIf cut).chartInv (fun R p => lam * γ R p) Q)) =
      G.drawnChart cut γ
        (G.temperedShares ((G.cutIf cut).chartInv γ Q0) T
          ((G.cutIf cut).chartInv γ Q)) := by
  set H := G.cutIf cut
  have h0 := ChargeRescale.chartInv_smul (G.cutIf cut) γ Q0 hlam.ne'
  have h1 := ChargeRescale.chartInv_smul (G.cutIf cut) γ Q hlam.ne'
  have h2 := ChargeRescale.chart_smul (G.cutIf cut) γ
    (G.temperedShares ((G.cutIf cut).chartInv γ Q0) T
      ((G.cutIf cut).chartInv γ Q)) hlam
  have e : G.drawnChart cut (fun R p => lam * γ R p)
      (G.temperedShares (H.chartInv (fun R p => lam * γ R p) Q0) T
        (H.chartInv (fun R p => lam * γ R p) Q)) =
      H.chart (lam • γ) (G.temperedShares (H.chartInv (lam • γ) Q0) T
        (H.chartInv (lam • γ) Q)) := rfl
  exact e.trans ((congrArg₂ (fun a b => H.chart (lam • γ) (G.temperedShares a T b)) h0 h1).trans
    h2)

end Pricing

section Witness

open BranchingDivergence PooledWitness

/-- **Tempering is not row tempering in general.** On the one-rule tree skeleton `A → ⟨A⟩⟨A⟩ | ε` at
unit charge, there are a share vector `m'` and a temperature `T > 0` at which the drawn row at the
shares tempered from equal shares differs, at some production, from the row tempering
`P^{1/T}/Σ P^{1/T}` of the drawn row `P` at `m'`. -/
theorem treeSkeleton_temper_ne_rowTemper :
    ∃ (m' : treeSkeleton.ProdFun) (T : ℝ), treeSkeleton.IsShareVector m' ∧ 0 < T ∧
      ∃ p : treeSkeleton.Production (), treeSkeleton.chart treeSkeleton.unitCharge
          (treeSkeleton.temperedShares treeSkeleton.equalShares T m') () p ≠
        treeSkeleton.chart treeSkeleton.unitCharge m' () p ^ (1 / T) /
          ∑ q : treeSkeleton.Production (),
            treeSkeleton.chart treeSkeleton.unitCharge m' () q ^ (1 / T) := by
  refine ⟨treeSkeleton.equalShares, 1 / 2, isShareVector_equalShares, by norm_num, ?_⟩
  have htemp : treeSkeleton.temperedShares treeSkeleton.equalShares (1 / 2)
      treeSkeleton.equalShares = treeSkeleton.equalShares := by
    have hsv : treeSkeleton.IsShareVector treeSkeleton.equalShares := isShareVector_equalShares
    have hl : treeSkeleton.temperLogits treeSkeleton.equalShares (1 / 2) treeSkeleton.equalShares =
        fun R p => Real.log (treeSkeleton.equalShares R p) := by
      funext R p
      simp [temperLogits_apply]
    rw [temperedShares_eq, hl, treeSkeleton.softmaxShare_log_eq hsv.1 hsv.2]
  rw [htemp]
  set P := treeSkeleton.chart treeSkeleton.unitCharge treeSkeleton.equalShares
  have hpos : ∀ p, 0 < P () p := fun p =>
    (drawnChart_safe isAdmissibleGrammar_unitCharge false isShareVector_equalShares).2.1 () p
  have hform : ∀ p, P () p = treeSkeleton.chargedLfp treeSkeleton.unitCharge
      treeSkeleton.equalShares () /
        (2 * treeSkeleton.prodCharge treeSkeleton.unitCharge
          (treeSkeleton.chargedLfp treeSkeleton.unitCharge
              treeSkeleton.equalShares) p) := by
    intro p
    have hn2 : (treeSkeleton.n () : ℝ) = 2 := by
      rw [treeSkeleton_n]; norm_num
    simp only [P, chart_eq, pricingOutput_apply, equalShares, unitCharge, one_mul, hn2]
  set Γ := treeSkeleton.chargedLfp treeSkeleton.unitCharge treeSkeleton.equalShares
  have hc : ∀ p : Bool, treeSkeleton.prodCharge treeSkeleton.unitCharge Γ (R := ()) p =
      1 + (if p then 2 else 0) * Γ () := by
    intro p
    simp [prodCharge, unitCharge, treeSkeleton]
  have hf : P () false = Γ () / 2 := by
    refine (hform false).trans ?_
    rw [hc]; norm_num
  have ht : P () true = Γ () / (2 * (1 + 2 * Γ ())) := by
    refine (hform true).trans ?_
    rw [hc]; norm_num
  have hΓ : 0 < Γ () := by
    have := hpos false
    rw [hf] at this
    linarith
  have hne : P () false ≠ P () true := by
    rw [hf, ht]
    intro h
    have h2 : (0 : ℝ) < 2 * (1 + 2 * Γ ()) := by positivity
    field_simp at h
    nlinarith
  by_contra hall
  simp only [not_exists, not_not] at hall
  have hsq : ∀ p, P () p ^ (1 / (1 / 2 : ℝ)) = P () p ^ 2 := fun p => by
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simp only [hsq] at hall
  set S := ∑ q : treeSkeleton.Production (), P () q ^ 2
  have hS : 0 < S := Finset.sum_pos (fun q _ => pow_pos (hpos q) 2) ⟨false, Finset.mem_univ _⟩
  have hp : ∀ p, P () p = S := fun p => by
    have h := hall p
    rw [eq_div_iff hS.ne'] at h
    nlinarith [hpos p]
  exact hne ((hp false).trans (hp true).symm)

end Witness

end Skeleton

end PricedGrammars
