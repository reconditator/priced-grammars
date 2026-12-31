/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.ExactSizeCost
import PricedGrammars.Classical.Probability.RejectionSamplingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.TotalCharge.TotalChargeTail

/-!
# The size-window cost: the expected total charge of all draws until a size lies in a window

Let `Q` be a proper law. Draw derivations from a rule `R` of positive critical height at the size
tilt `x = e^{−λ/n}`, `λ > 0`, until one comes whose size lies in the window `(αn, βn]`, `0 < α < β`.
At a nonnegative charge positive on the productions of positive probability the expected total
charge of all these draws lies, from some `n` on, between two positive multiples of `n`, whatever
the critical height.

## Main definitions

* `PricedGrammars.Skeleton.sizeWindowCost` — the size-window cost: the expected total charge of all
  draws until one has a size in a set.

## Main results

* `PricedGrammars.Skeleton.sizeWindowCost_eq` — the cost as a quotient.
* `PricedGrammars.Skeleton.exists_bounds_sizeWindowCost` — the two bounds of order `n`, at a charge
  positive on the productions of positive probability.

## Modeling decisions

* The draws are independent, at the law `PricedGrammars.Skeleton.sizeTiltLaw` of one draw at the
  size tilt, and none is reused.
* The definition takes any set of sizes; the window is the set of the natural numbers in `(αn, βn]`.
* The cost has values in `[0, ∞]`; the bounds are stated for its real value.

## Scope

* The statement gives two positive constants, not the limit of the cost over `n`.
* The window has a positive lower end and the rule has positive critical height.

## Tags

size window, rejection, size tilt, solved charge, critical class, critical height
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.RejectionSampling Topology
  PricedGrammars.DepthTail PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
include hQ

/-- The **size-window cost** of a set `A` of sizes at the size tilt `x = e^{−t}`: the expected total
charge of the independent draws up to and including the first derivation of such a size. Here `Q` is
a proper law, `t ≥ 0` and `R` finishes with positive probability. JUNK VALUE: a draw of negative
total charge counts as `0`. -/
def sizeWindowCost {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R) (γ : G.ProdFun)
    (A : Set ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, costUntilAccept (fun τ : G.Derivation R => ENNReal.ofReal (τ.pathStat γ))
    {τ | nodeCount τ ∈ A} ω ∂(Measure.infinitePi fun _ : ℕ => (sizeTiltLaw hQ ht hR).toMeasure)

/-- The probabilities of the derivations with size in `(x, y]` sum to the difference of the tails of
the size at `x` and at `y`. Here `Q` is a proper law and `x ≤ y`, and the tails are written with the
total charge at the unit charge, which is the size. -/
theorem hasSum_window {R : V} {x y : ℝ} (hxy : x ≤ y) :
    HasSum (fun τ : G.Derivation R =>
        if x < (nodeCount τ : ℝ) ∧ (nodeCount τ : ℝ) ≤ y then τ.prob Q else 0)
      ((∑' τ : G.Derivation R, if x < τ.pathStat G.unitCharge then τ.prob Q else 0) -
        ∑' τ : G.Derivation R, if y < τ.pathStat G.unitCharge then τ.prob Q else 0) := by
  have hs : ∀ z : ℝ, Summable fun τ : G.Derivation R =>
      if z < τ.pathStat G.unitCharge then τ.prob Q else 0 := fun z =>
    (summable_prob hQ R).of_nonneg_of_le (fun τ => by
      split_ifs; exacts [Derivation.prob_nonneg hQ.1 τ, le_rfl]) fun τ => by
      split_ifs; exacts [le_rfl, Derivation.prob_nonneg hQ.1 τ]
  refine ((hs x).hasSum.sub (hs y).hasSum).congr_fun fun τ => ?_
  rw [Derivation.pathStat_unitCharge]
  by_cases h1 : x < (nodeCount τ : ℝ) <;> by_cases h2 : y < (nodeCount τ : ℝ)
  · simp [h1, h2]
  · simp [h1, h2, not_lt.1 h2]
  · exact absurd (hxy.trans_lt h2) h1
  · simp [h1, h2]

/-- With `w` the sum of the probabilities `Q(τ)` over the sizes in `(x, y]`, the probability of the
window at the size tilt, times the charge transform `φ_R(t)` of the unit charge, lies between
`e^{−t y} w` and `e^{−t x} w`. Here `Q` is a proper law, `t ≥ 0` and `R` finishes with positive
probability. -/
theorem sizeTiltLaw_window {t x y : ℝ} (ht : 0 ≤ t) {R : V}
    (hR : 0 < G.extinctionVector Q R) {w : ℝ}
    (hw : HasSum (fun τ : G.Derivation R =>
        if x < (nodeCount τ : ℝ) ∧ (nodeCount τ : ℝ) ≤ y then τ.prob Q else 0) w) :
    Real.exp (-(t * y)) * w ≤ (sizeTiltLaw hQ ht hR).toMeasure.real
        {τ | nodeCount τ ∈ {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ y}} *
          G.chargeTransform Q G.unitCharge t R ∧
      (sizeTiltLaw hQ ht hR).toMeasure.real
        {τ | nodeCount τ ∈ {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ y}} *
          G.chargeTransform Q G.unitCharge t R ≤ Real.exp (-(t * x)) * w := by
  have hy := chargeTransform_pos hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht hR.ne'
  have hs := summable_prob_mul_exp hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht R
  set f : G.Derivation R → ℝ := fun τ =>
    if x < (nodeCount τ : ℝ) ∧ (nodeCount τ : ℝ) ≤ y then
      τ.prob Q * Real.exp (-(t * τ.pathStat G.unitCharge)) else 0 with hf
  have hf0 : ∀ τ, 0 ≤ f τ := fun τ => by
    rw [hf]; dsimp only
    split_ifs
    exacts [mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le, le_rfl]
  have hfs : Summable f := hs.of_nonneg_of_le hf0 fun τ => by
    rw [hf]; dsimp only
    split_ifs
    exacts [le_rfl, mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le]
  have hm : (sizeTiltLaw hQ ht hR).toMeasure.real
      {τ | nodeCount τ ∈ {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ y}} *
        G.chargeTransform Q G.unitCharge t R = ∑' τ, f τ := by
    rw [Measure.real, PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← eq_div_iff hy.ne',
      ← tsum_div_const, ← ENNReal.toReal_ofReal (tsum_nonneg fun τ => div_nonneg (hf0 τ) hy.le),
      ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg (hf0 τ) hy.le) (hfs.div_const _)]
    congr 1
    refine tsum_congr fun τ => ?_
    rw [Set.indicator_apply, hf]
    simp only [Set.mem_ofPred_eq]
    split_ifs with h
    · rw [sizeTiltLaw_apply, prob_sizeTiltRows_exp hQ ht]
    · rw [zero_div, ENNReal.ofReal_zero]
  rw [hm]
  constructor
  · refine hasSum_le (fun τ => ?_) (hw.mul_left _) hfs.hasSum
    rw [hf]; dsimp only
    split_ifs with h
    · rw [mul_comm, Derivation.pathStat_unitCharge]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left h.2 ht))) (Derivation.prob_nonneg hQ.1 τ)
    · rw [mul_zero]
  · refine hasSum_le (fun τ => ?_) hfs.hasSum (hw.mul_left _)
    rw [hf]; dsimp only
    split_ifs with h
    · rw [mul_comm (Real.exp _), Derivation.pathStat_unitCharge]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left h.1.le ht))) (Derivation.prob_nonneg hQ.1 τ)
    · rw [mul_zero]

variable [DecidableEq V]

/-- **The size-window cost is the expected charge of one draw over the probability of the set of
sizes**, for a nonnegative charge. Here `Q` is a proper law, `t > 0` and `R` finishes with positive
probability. -/
theorem sizeWindowCost_eq {t : ℝ} (ht : 0 < t) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (A : Set ℕ) :
    sizeWindowCost hQ ht.le hR γ A =
      ENNReal.ofReal (G.expectedCharge γ (G.sizeTiltRows Q (Real.exp (-t))) R) /
        (sizeTiltLaw hQ ht.le hR).toMeasure {τ | nodeCount τ ∈ A} := by
  rw [sizeWindowCost, lintegral_costUntilAccept, lintegral_pathStat_sizeTiltLaw hQ ht hγ]

/-- **A window of sizes costs order `n`, whatever the critical height.** Let `R` be a rule of
positive critical height at a proper law, `γ` a charge positive on the productions of positive
probability, `0 < α < β` and `λ > 0`. Draw at the size tilt `x = e^{−λ/n}` until a derivation comes
whose size lies in `(αn, βn]`. There are `c, K > 0` such that from some `n` on the expected total
charge of the draws lies between `c n` and `K n`. Here `γ` is nonnegative. -/
theorem exists_bounds_sizeWindowCost {γ : G.ProdFun} (hγ0 : ∀ R p, 0 ≤ γ R p)
    (hγ : ∀ R p, 0 < Q R p → 0 < γ R p) {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) {lam : ℝ} (hlam : 0 < lam) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ (sizeWindowCost hQ (div_nonneg hlam.le n.cast_nonneg) hR γ
        {m : ℕ | α * n < (m : ℝ) ∧ (m : ℝ) ≤ β * n}).toReal ∧
      (sizeWindowCost hQ (div_nonneg hlam.le n.cast_nonneg) hR γ
        {m : ℕ | α * n < (m : ℝ) ∧ (m : ℝ) ≤ β * n}).toReal ≤ K * n := by
  set a := ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
  have hβ : 0 < β := hα.trans hαβ
  set T : ℝ → ℝ := fun x =>
    ∑' τ : G.Derivation R, if x < τ.pathStat G.unitCharge then τ.prob Q else 0 with hT
  set L : ℝ := G.extinctionVector Q R * G.chargeConstant Q hQ G.unitCharge R /
    Real.Gamma (1 - a) with hL
  have hL0 : 0 < L := div_pos (mul_pos hR (chargeConstant_pos hQ
    (fun _ _ => zero_le_one) (fun _ _ _ => one_pos) R)) (Real.Gamma_pos_of_pos (sub_pos.2 ha1))
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTt : Tendsto (fun x => x ^ a * T x) atTop (𝓝 L) :=
    tendsto_rpow_mul_tail_pathStat hQ (fun _ _ => zero_le_one) hk
  have hTu : ∀ u : ℝ, 0 < u →
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * T (u * n)) atTop (𝓝 (u ^ (-a) * L)) := fun u hu => by
    refine ((hTt.comp (hnR.const_mul_atTop hu)).const_mul (u ^ (-a))).congr fun n => ?_
    change u ^ (-a) * ((u * n) ^ a * T (u * n)) = _
    rw [Real.mul_rpow hu.le n.cast_nonneg, Real.rpow_neg hu.le]
    field_simp [(Real.rpow_pos_of_pos hu a).ne']
  have hW := (hTu α hα).sub (hTu β hβ)
  set ℓ : ℝ := α ^ (-a) * L - β ^ (-a) * L with hℓ
  have hℓ0 : 0 < ℓ := sub_pos.2 (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_neg hα hαβ (neg_lt_zero.2 ha0)) hL0)
  have ht : Tendsto (fun n : ℕ => lam / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hnR.const_div_atTop lam, by
      filter_upwards [hnR.eventually_gt_atTop 0] with l hl using div_pos hlam hl⟩
  have h1 := (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge)
      (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) hγ0 hR).comp ht
  have h2 := (tendsto_chargeTransform hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) R).comp ht
  have hAmp := solvedChargeAmplitude_pos hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) hγ0 hγ R
  have h3 := ((h1.mul_const (lam ^ (a - 1))).mul h2).div hW hℓ0.ne'
  set ρ : ℝ := G.solvedChargeAmplitude Q hQ G.unitCharge γ R * lam ^ (a - 1) *
    G.extinctionVector Q R / ℓ with hρ
  have hρ0 : 0 < ρ := div_pos (mul_pos (mul_pos hAmp (Real.rpow_pos_of_pos hlam _)) hR) hℓ0
  refine ⟨Real.exp (lam * α) * (ρ / 2), Real.exp (lam * β) * (2 * ρ), by positivity, by positivity,
    ?_⟩
  filter_upwards [hnR.eventually_gt_atTop 0, h2.eventually (lt_mem_nhds hR),
    hW.eventually (lt_mem_nhds hℓ0), h1.eventually (lt_mem_nhds hAmp),
    h3.eventually (lt_mem_nhds (half_lt_self hρ0)),
    h3.eventually (gt_mem_nhds (by linarith : ρ < 2 * ρ))] with n hn hy hw hE hlo hhi
  have htn : 0 < lam / (n : ℝ) := div_pos hlam hn
  change 0 < G.chargeTransform Q G.unitCharge (lam / n) R at hy
  set y := G.chargeTransform Q G.unitCharge (lam / n) R with hydef
  change 0 < (lam / (n : ℝ)) ^ (1 - a) * G.expectedCharge γ
    (G.namedRows (G.chargeTiltWeights Q G.unitCharge (lam / n))) R at hE
  set E := G.expectedCharge γ (G.namedRows (G.chargeTiltWeights Q G.unitCharge (lam / n))) R with
      hEd
  have hE0 : 0 < E := pos_of_mul_pos_right hE (Real.rpow_nonneg htn.le _)
  set w := T (α * n) - T (β * n) with hwd
  have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn a
  have hw' : 0 < w := by
    rw [← mul_sub] at hw
    exact pos_of_mul_pos_right hw hna.le
  -- the ratio that both bounds read
  have hr : (lam / (n : ℝ)) ^ (1 - a) * E * lam ^ (a - 1) * y /
      ((n : ℝ) ^ a * T (α * n) - (n : ℝ) ^ a * T (β * n)) = E * y / (n * w) := by
    rw [← mul_sub, ← hwd, Real.div_rpow hlam.le hn.le, show a - 1 = -(1 - a) by ring,
      Real.rpow_neg hlam.le]
    have h4 : (n : ℝ) ^ (1 - a) * (n : ℝ) ^ a = n := by
      rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
    have h5 := (Real.rpow_pos_of_pos hlam (1 - a)).ne'
    have h6 := (Real.rpow_pos_of_pos hn (1 - a)).ne'
    rw [show E * y / (n * w) = E * y / ((n : ℝ) ^ (1 - a) * (n : ℝ) ^ a * w) by rw [h4]]
    field_simp
  change ρ / 2 < (lam / (n : ℝ)) ^ (1 - a) * E * lam ^ (a - 1) * y /
    ((n : ℝ) ^ a * T (α * n) - (n : ℝ) ^ a * T (β * n)) at hlo
  change (lam / (n : ℝ)) ^ (1 - a) * E * lam ^ (a - 1) * y /
    ((n : ℝ) ^ a * T (α * n) - (n : ℝ) ^ a * T (β * n)) < 2 * ρ at hhi
  rw [hr] at hlo hhi
  obtain ⟨hS1, hS2⟩ := sizeTiltLaw_window hQ htn.le hR
    (hasSum_window hQ (R := R) (mul_le_mul_of_nonneg_right hαβ.le hn.le))
  change Real.exp (-(lam / n * (β * n))) * w ≤ _ * y at hS1
  change _ * y ≤ Real.exp (-(lam / n * (α * n))) * w at hS2
  rw [show lam / n * (β * n) = lam * β by field_simp] at hS1
  rw [show lam / n * (α * n) = lam * α by field_simp] at hS2
  rw [sizeWindowCost_eq hQ htn hγ0 hR, ENNReal.toReal_div, sizeTiltRows_exp_eq,
    show (1 : G.ProdFun) = G.unitCharge from rfl, ← hEd, ENNReal.toReal_ofReal hE0.le]
  change _ ≤ E / Measure.real _ _ ∧ E / Measure.real _ _ ≤ _
  set S := (sizeTiltLaw hQ htn.le hR).toMeasure.real
    {τ | nodeCount τ ∈ {m : ℕ | α * n < (m : ℝ) ∧ (m : ℝ) ≤ β * n}} with hSd
  have hSy : 0 < S * y := (mul_pos (Real.exp_pos _) hw').trans_le hS1
  have hS0 : 0 < S := pos_of_mul_pos_left hSy hy.le
  have hEy : 0 < E * y := mul_pos hE0 hy
  rw [lt_div_iff₀ (mul_pos hn hw')] at hlo
  rw [div_lt_iff₀ (mul_pos hn hw')] at hhi
  rw [Real.exp_neg] at hS1 hS2
  constructor
  · rw [le_div_iff₀ hS0]
    refine le_of_mul_le_mul_right ?_ hy
    have h7 : S * y * Real.exp (lam * α) ≤ w := by
      rwa [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at hS2
    calc Real.exp (lam * α) * (ρ / 2) * n * S * y
        = ρ / 2 * n * (S * y * Real.exp (lam * α)) := by ring
      _ ≤ ρ / 2 * n * w := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ E * y := by linarith
  · rw [div_le_iff₀ hS0]
    refine le_of_mul_le_mul_right ?_ hy
    have h7 : w ≤ S * y * Real.exp (lam * β) := by
      rwa [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)] at hS1
    calc E * y ≤ 2 * ρ * n * w := by linarith
      _ ≤ 2 * ρ * n * (S * y * Real.exp (lam * β)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = Real.exp (lam * β) * (2 * ρ) * n * S * y := by ring

end PricedGrammars.Skeleton
