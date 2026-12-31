/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.RejectionSampling
public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
import PricedGrammars.Classical.Probability.RejectionSamplingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.OrderOneGap
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses

/-!
# The exact-size cost: the expected total charge of all draws until one has a given size

Let `Q` be a proper law. Draw derivations from a rule `R` at the size tilt `Q_x`, `x = e^{−λ/n}`
with `λ > 0`, until one of size `n` comes. The exact-size cost is the expected total charge of all
these draws. At a nonnegative charge it is the expected charge of one draw over the probability
`Q_x(|τ| = n)` of the size.

Let `D ≥ 1` be a common multiple of the size periods of the critical classes that finish surely and
`j` a residue modulo `D`. Let `h(R)` be the critical height of the rule and `h(R, j) ≥ 1` that at
the residue, and put `a = 2^{−h(R)}`, `a' = 2^{−h(R, j)}`. Along `n ≡ j (mod D)`

`cost / n ^ {2 + a' − a} → β_R Γ(1 − a') e^λ λ ^ {a − 1} / (a' D c_{R,j})`,

`β` the solved-charge amplitude along the size tilt, `Γ` the gamma function and `c_{R,j}` the size
constant at the residue. At a residue of the critical height of the rule the order is `n²`,
whatever the critical height. Over `λ` the limit is least at `λ = 1 − a`.

## Main definitions

* `PricedGrammars.Skeleton.sizeTiltLaw` — the law of one draw at the size tilt.
* `PricedGrammars.Skeleton.exactSizeCost` — the exact-size cost.

## Main results

* `PricedGrammars.Skeleton.exactSizeCost_eq` — the cost as a quotient.
* `PricedGrammars.Skeleton.tendsto_exactSizeCost` — its order and its constant, at a nonnegative
  charge and a residue of positive critical height.
* `PricedGrammars.Skeleton.tendsto_exactSizeCost_div_sq` — the order `n²`, at a residue of the
  critical height of the rule.
* `PricedGrammars.Skeleton.tendsto_exactSizeCost_unitCharge_div_sq` — the expected number of nodes
  drawn, at a rule of a critical class that finishes surely.
* `Real.exp_mul_rpow_neg_le` — the choice of `λ`.

## Modeling decisions

* The size tilt is a named law, given by its rows `PricedGrammars.Skeleton.sizeTiltRows`. The law of
  one draw, `PricedGrammars.Skeleton.sizeTiltLaw`, is a law on the derivations from a rule that
  finishes with positive probability; other rules may never finish.
* The draws are independent and none is reused.
* The cost has values in `[0, ∞]`; the limits are stated for its real value.

## Scope

* The residue is one of positive critical height. At a residue of critical height zero the
  probability of the size is geometrically small
  (`PricedGrammars.Skeleton.exists_geometric_strataSum_of_criticalHeightAt_eq_zero`) and no limit is
  stated.
* No rate of convergence is given.

## Tags

exact size, rejection, size tilt, solved charge, critical class, critical height
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory ProbabilityTheory.RejectionSampling Topology
  PricedGrammars.DepthTail PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

/-- For `0 < b` the function `e^λ λ ^ {−b}` on the positive reals is least at `λ = b`. -/
theorem Real.exp_mul_rpow_neg_le {b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    Real.exp b * b ^ (-b) ≤ Real.exp l * l ^ (-b) := by
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hl, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos hl hb)
  rw [Real.log_div hl.ne' hb.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hb.ne'] at h2
  linarith

namespace PricedGrammars.Skeleton

/-- The algebra of the exact-size cost: the powers of `n` in the two asymptotics combine to
`n ^ {2 + b − a}`. -/
private theorem exactSizeCost_algebra {lam n s y K : ℝ} (hlam : 0 < lam) (hn : 0 < n) (hs : 0 < s)
    (hy : 0 < y) (hK : 0 < K) (E a b : ℝ) :
    (lam / n) ^ (1 - a) * E * y / (s / (K * n ^ (-(1 + b)))) *
        (Real.exp lam * lam ^ (a - 1) * K⁻¹) =
      E / (Real.exp (-lam) * s / y) / n ^ (2 + b - a) := by
  rw [Real.div_rpow hlam.le hn.le, Real.exp_neg, show a - 1 = -(1 - a) by ring,
    Real.rpow_neg hlam.le, Real.rpow_neg hn.le, show 2 + b - a = (1 - a) + (1 + b) by ring,
    Real.rpow_add hn (1 - a) (1 + b)]
  generalize 1 + b = b' at *
  have h1 := (Real.rpow_pos_of_pos hlam (1 - a)).ne'
  have h2 := (Real.rpow_pos_of_pos hn (1 - a)).ne'
  have h3 := (Real.rpow_pos_of_pos hn b').ne'
  have h4 := (Real.exp_pos lam).ne'
  field_simp

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
include hQ

/-- The size transform at `e^{−t}` is the charge transform of the unit charge at `t`. Here `Q` is a
proper law. -/
theorem toReal_sizeTransform_exp {t : ℝ} (R : V) :
    (BranchingGap.sizeTransform G Q (Real.exp (-t)) R).toReal =
      G.chargeTransform Q G.unitCharge t R := by
  rw [BranchingGap.sizeTransform, chargeTransform, ENNReal.tsum_toReal_eq fun τ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ), ← Real.exp_nat_mul,
    Derivation.pathStat_unitCharge, mul_comm]
  congr 2
  ring

/-- The size transform of a proper law is finite at `e^{−t}`, `t ≥ 0`. -/
theorem sizeTransform_exp_ne_top {t : ℝ} (ht : 0 ≤ t) (R : V) :
    BranchingGap.sizeTransform G Q (Real.exp (-t)) R ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q)) ?_ ?_
  · exact (summable_prob hQ R).tsum_ofReal_ne_top
  · refine ENNReal.tsum_le_tsum fun τ => mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))

/-- The probability of a derivation `τ` from `R` at the size tilt `x = e^{−t}` is
`Q(τ) e^{−t |τ|} / φ_R(t)`, `φ` the charge transform of the unit charge. Here `Q` is a proper law
and `t ≥ 0`. -/
theorem prob_sizeTiltRows_exp {t : ℝ} (ht : 0 ≤ t) {R : V} (τ : G.Derivation R) :
    τ.prob (G.sizeTiltRows Q (Real.exp (-t))) =
      τ.prob Q * Real.exp (-(t * τ.pathStat G.unitCharge)) /
        G.chargeTransform Q G.unitCharge t R := by
  rw [prob_sizeTiltRows_of_ne_top hQ.1 (Real.exp_pos _) τ (sizeTransform_exp_ne_top hQ ht R),
    toReal_sizeTransform_exp hQ, ← Real.exp_nat_mul, Derivation.pathStat_unitCharge, mul_comm]
  congr 3
  ring

/-- The **size-tilt law**, the law of one draw at the size tilt `x = e^{−t}`, `t ≥ 0`, from a rule
that finishes with positive probability: the derivation `τ` has as its probability the product of
the rows `PricedGrammars.Skeleton.sizeTiltRows` over its productions. Here `Q` is a proper law. -/
def sizeTiltLaw {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R) :
    PMF (G.Derivation R) :=
  ⟨fun τ => ENNReal.ofReal (τ.prob (G.sizeTiltRows Q (Real.exp (-t)))), by
    have hs := (summable_prob_mul_exp hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht R)
    have hy := chargeTransform_pos hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht hR.ne'
    have h := hs.hasSum.div_const (G.chargeTransform Q G.unitCharge t R)
    change HasSum _ (G.chargeTransform Q G.unitCharge t R / _) at h
    rw [div_self hy.ne'] at h
    refine ENNReal.summable.hasSum_iff.2 ?_
    simp only [prob_sizeTiltRows_exp hQ ht]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg (mul_nonneg
      (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le) hy.le) h.summable, h.tsum_eq,
      ENNReal.ofReal_one]⟩

/-- The value of the size-tilt law at one derivation: the probability of the derivation at the
size-tilted rows. Here `Q` is a proper law, `t ≥ 0` and `R` finishes with positive probability. -/
theorem sizeTiltLaw_apply {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R)
    (τ : G.Derivation R) :
    sizeTiltLaw hQ ht hR τ = ENNReal.ofReal (τ.prob (G.sizeTiltRows Q (Real.exp (-t)))) := rfl

/-- The probability of the size `n` at the size tilt is `e^{−t n} Q_R(|τ| = n) / φ_R(t)`, `φ` the
charge transform of the unit charge. Here `Q` is a proper law, `t ≥ 0` and `R` finishes with
positive probability. -/
theorem sizeTiltLaw_nodeCount {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R)
    (n : ℕ) : (sizeTiltLaw hQ ht hR).toMeasure {τ | nodeCount τ = n} =
      ENNReal.ofReal (Real.exp (-(t * n)) * (G.strataSum Q R n 1).toReal /
        G.chargeTransform Q G.unitCharge t R) := by
  have hy := chargeTransform_pos hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht hR.ne'
  have hst : G.strataSum Q R n 1 ≠ ⊤ := by
    classical
    rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0]
    exact ENNReal.ofReal_ne_top
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, mul_div_right_comm, ENNReal.ofReal_mul
    (div_nonneg (Real.exp_pos _).le hy.le), ENNReal.ofReal_toReal hst, strataSum_one_eq,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · rw [sizeTiltLaw_apply, prob_sizeTiltRows_exp hQ ht, Derivation.pathStat_unitCharge, h,
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hy.le)]
    congr 1
    ring
  · rw [mul_zero]

variable [DecidableEq V]

/-- The mean total charge of one draw at the size tilt is the expected charge of the tilted rows.
Here `Q` is a proper law, `t > 0`, the charge is nonnegative and `R` finishes with positive
probability. -/
theorem lintegral_pathStat_sizeTiltLaw {t : ℝ} (ht : 0 < t) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) {R : V} (hR : 0 < G.extinctionVector Q R) :
    ∫⁻ τ, ENNReal.ofReal (τ.pathStat γ) ∂(sizeTiltLaw hQ ht.le hR).toMeasure =
      ENNReal.ofReal (G.expectedCharge γ (G.sizeTiltRows Q (Real.exp (-t))) R) := by
  have hy := chargeTransform_pos hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) ht.le hR.ne'
  have hw : Summable fun τ : G.Derivation R =>
      τ.prob Q * Real.exp (-(t * τ.pathStat G.unitCharge)) * τ.pathStat γ := by
    refine (ENNReal.summable_toReal (chargeTotal_chargeTiltWeights_ne_top hQ hγ
      (ζ := G.unitCharge) (fun _ _ _ => one_pos) ht R)).congr fun τ => ?_
    rw [ENNReal.toReal_mul, prob_chargeTiltWeights, ENNReal.toReal_ofReal (mul_nonneg
      (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (ChargeStatistic.pathStat_nonneg hγ τ)]
  rw [sizeTiltRows_exp_eq, show (1 : G.ProdFun) = G.unitCharge from rfl,
    expectedCharge_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one)
      (fun _ _ _ => one_pos) hγ ht, weightedTransform, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg
      (mul_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le)
        (ChargeStatistic.pathStat_nonneg hγ τ)) hy.le) (hw.div_const _), lintegral_countable']
  refine tsum_congr fun τ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton τ), sizeTiltLaw_apply,
    prob_sizeTiltRows_exp hQ ht.le, ← ENNReal.ofReal_mul (ChargeStatistic.pathStat_nonneg hγ τ)]
  congr 1
  ring

omit [DecidableEq V] in
/-- The **exact-size cost** of the size `n` at the size tilt `x = e^{−t}`: the expected total charge
of the independent draws up to and including the first derivation of size `n`. Here `Q` is a proper
law, `t ≥ 0` and `R` finishes with positive probability. JUNK VALUE: a draw of negative total charge
counts as `0`. -/
def exactSizeCost {t : ℝ} (ht : 0 ≤ t) {R : V} (hR : 0 < G.extinctionVector Q R) (γ : G.ProdFun)
    (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, costUntilAccept (fun τ : G.Derivation R => ENNReal.ofReal (τ.pathStat γ))
    {τ | nodeCount τ = n} ω ∂(Measure.infinitePi fun _ : ℕ => (sizeTiltLaw hQ ht hR).toMeasure)

/-- **The exact-size cost is the expected charge of one draw over the probability of the size**, for
a nonnegative charge. Here `Q` is a proper law, `t > 0` and `R` finishes with positive probability.
-/
theorem exactSizeCost_eq {t : ℝ} (ht : 0 < t) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (n : ℕ) :
    exactSizeCost hQ ht.le hR γ n =
      ENNReal.ofReal (G.expectedCharge γ (G.sizeTiltRows Q (Real.exp (-t))) R) /
        (sizeTiltLaw hQ ht.le hR).toMeasure {τ | nodeCount τ = n} := by
  rw [exactSizeCost, lintegral_costUntilAccept, lintegral_pathStat_sizeTiltLaw hQ ht hγ]

/-- **The order of the exact-size cost.** Let `D ≥ 1` be a common multiple of the size periods of
the critical classes that finish surely, `R` a rule and `j` a residue modulo `D` of critical height
`h(R, j) ≥ 1`, `γ ≥ 0` a charge, and put `a = 2^{−h(R)}`, `a' = 2^{−h(R, j)}`. Draw at the size tilt
`x = e^{−λ/n}`, `λ > 0`, until a derivation of size `n` comes. Along `n ≡ j (mod D)` the expected
total charge of the draws, over `n ^ {2 + a' − a}`, tends to
`β_R Γ(1 − a') e^λ λ ^ {a − 1} / (a' D c_{R,j})`, `β` the solved-charge amplitude of `γ` along the
size tilt and `c_{R,j}` the size constant at the residue. Here `Q` is a proper law, `q_R > 0` and
the size tilt is the tilt by the unit charge. -/
theorem tendsto_exactSizeCost {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {D : ℕ} [NeZero D]
    (hD : G.IsSizePeriodMultiple Q D) {R : V} {j : ZMod D} (hk : 1 ≤ G.criticalHeightAt Q D R j)
    (hR : 0 < G.extinctionVector Q R) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun l : ℕ => (exactSizeCost hQ
        (div_nonneg hlam.le (j.val + D * l : ℕ).cast_nonneg) hR γ (j.val + D * l)).toReal /
          ((j.val + D * l : ℕ) : ℝ) ^
          (2 + ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹ - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)) atTop
      (𝓝 (G.solvedChargeAmplitude Q hQ G.unitCharge γ R *
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹) *
        (Real.exp lam * lam ^ (((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ - 1)) /
        (((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹ * D * G.residueSizeConstant Q hQ D R j))) := by
  set a := ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ with ha
  set b := ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hG : 0 < Real.Gamma (1 - b) := Real.Gamma_pos_of_pos
    (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))))
  have hω : 0 < G.residueSizeConstant Q hQ D R j := by
    refine residueSizeConstant_pos hQ ?_
    by_contra hne
    push Not at hne
    rw [criticalHeightAt_eq_zero_of_forall_notMem hne] at hk
    omega
  have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  set n : ℕ → ℕ := fun l => j.val + D * l with hn
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun l => (Nat.le_mul_of_pos_left l (Nat.pos_of_ne_zero (NeZero.ne D))).trans
      (Nat.le_add_left _ _)) tendsto_id
  have hnR : Tendsto (fun l => (n l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnt
  have ht : Tendsto (fun l => lam / (n l : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hnR.const_div_atTop lam, by
      filter_upwards [hnR.eventually_gt_atTop 0] with l hl using div_pos hlam hl⟩
  -- the expected charge along the size tilt
  have h1 := (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge)
      (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) hγ hR).comp ht
  have h2 := (tendsto_chargeTransform hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one) R).comp ht
  -- the probability of the size
  have h3 := (isEquivalent_iff_tendsto_one (by
    filter_upwards [hnR.eventually_gt_atTop 0] with l hl
    have : 0 < b / Real.Gamma (1 - b) := div_pos hb0 hG
    have h4 : (0 : ℝ) < (n l : ℝ) ^ (-(1 + b)) := Real.rpow_pos_of_pos hl _
    positivity)).1 (isEquivalent_toReal_strataSum_residue hQ hD hk)
  have h4 := ((h1.mul h2).div h3 one_ne_zero).mul_const
    (Real.exp lam * lam ^ (a - 1) * (G.extinctionVector Q R * D * G.residueSizeConstant Q hQ D R j *
      (b / Real.Gamma (1 - b)))⁻¹)
  refine (h4.congr' ?_).trans_eq ?_
  · filter_upwards [hnR.eventually_gt_atTop 0, h2.eventually (lt_mem_nhds hR),
      h3.eventually (lt_mem_nhds one_pos)] with l hl hy hs
    have htl : 0 < lam / (n l : ℝ) := div_pos hlam hl
    have hE : 0 ≤ G.expectedCharge γ (G.sizeTiltRows Q (Real.exp (-(lam / (n l : ℝ))))) R := by
      rw [sizeTiltRows_exp_eq, show (1 : G.ProdFun) = G.unitCharge from rfl,
        expectedCharge_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one)
          (fun _ _ _ => one_pos) hγ htl]
      exact div_nonneg (tsum_nonneg fun τ => mul_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ)
        (Real.exp_pos _).le) (ChargeStatistic.pathStat_nonneg hγ τ)) hy.le
    change 0 < G.chargeTransform Q G.unitCharge (lam / (n l : ℝ)) R at hy
    change 0 < (G.strataSum Q R (n l) 1).toReal / (G.extinctionVector Q R * D *
      G.residueSizeConstant Q hQ D R j * (b / Real.Gamma (1 - b)) * (n l : ℝ) ^ (-(1 + b))) at hs
    have hs' : 0 < (G.strataSum Q R (n l) 1).toReal :=
      ENNReal.toReal_nonneg.lt_of_ne' fun h => by simp [h] at hs
    change _ = (exactSizeCost hQ htl.le hR γ (n l)).toReal / (n l : ℝ) ^ (2 + b - a)
    rw [exactSizeCost_eq hQ htl hγ hR,
      sizeTiltLaw_nodeCount hQ htl.le hR, ENNReal.toReal_div, ENNReal.toReal_ofReal hE,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
        hy.le), div_mul_cancel₀ _ hl.ne', sizeTiltRows_exp_eq]
    exact exactSizeCost_algebra hlam hl hs' hy
      (mul_pos (mul_pos (mul_pos hR hD0) hω) (div_pos hb0 hG)) _ a b
  · congr 1
    field_simp

/-- **At a residue of the critical height of the rule the exact-size cost over `n²` has a limit**:
with `a = 2^{−h(R)}`, along `n ≡ j (mod D)` with `h(R, j) = h(R) ≥ 1` it tends to
`β_R Γ(1 − a) e^λ λ ^ {a − 1} / (a D c_{R,j})`. At a charge positive on the productions of positive
probability `β_R` is positive (`PricedGrammars.Skeleton.solvedChargeAmplitude_pos`). Here `Q` is a
proper law, `D` a common multiple of the size periods of the critical classes that finish surely,
`γ` a nonnegative charge, `q_R > 0`, the draws are at the size tilt `x = e^{−λ/n}` with `λ > 0`, and
`β` is the amplitude of `γ` along the tilt by the unit charge. -/
theorem tendsto_exactSizeCost_div_sq {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {D : ℕ} [NeZero D]
    (hD : G.IsSizePeriodMultiple Q D) {R : V} {j : ZMod D} (hk : 1 ≤ G.criticalHeight Q R)
    (hj : G.criticalHeightAt Q D R j = G.criticalHeight Q R) (hR : 0 < G.extinctionVector Q R)
    {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun l : ℕ => (exactSizeCost hQ
        (div_nonneg hlam.le (j.val + D * l : ℕ).cast_nonneg) hR γ (j.val + D * l)).toReal /
          ((j.val + D * l : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (G.solvedChargeAmplitude Q hQ G.unitCharge γ R *
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
        (Real.exp lam * lam ^ (((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ - 1)) /
        (((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ * D * G.residueSizeConstant Q hQ D R j))) := by
  have h := tendsto_exactSizeCost hQ hγ hD (hk.trans_eq hj.symm) hR hlam
  rw [hj] at h
  refine h.congr fun l => ?_
  rw [add_sub_cancel_right]
  norm_cast

/-- **The expected number of nodes drawn, at a rule of a critical class that finishes surely**: with
`d` the size period of the class and `a = 2^{−h(R)}`, along `n ≡ j (mod D)`, `j` a residue of some
size of positive probability from `R`, the exact-size cost at the unit charge over `n²` tends to
`Γ(1 − a) e^λ λ ^ {a − 1} / d`. Here `Q` is a proper law, `D` a common multiple of the size periods
of the critical classes that finish surely and the draws are at the size tilt `x = e^{−λ/n}` with
`λ > 0`. -/
theorem tendsto_exactSizeCost_unitCharge_div_sq {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    {R : V}
    (hRC : R ∈ C) {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) (hR : 0 < G.extinctionVector Q R) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun l : ℕ => (exactSizeCost hQ
        (div_nonneg hlam.le (j.val + D * l : ℕ).cast_nonneg) hR G.unitCharge
          (j.val + D * l)).toReal /
          ((j.val + D * l : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
        (Real.exp lam * lam ^ (((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ - 1)) /
        sizePeriod (G.sizeSupport Q R))) := by
  have hh : G.criticalHeight Q R = classHeight (G.meanMatrix Q) C :=
    (ruleHeight_conditionedSystem hQ R 0).symm.trans ((ruleHeight_eq_classHeight
      (G.conditionedSystem Q hQ).meanMatrix_nonneg ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
        (show (R, (0 : ZMod 1)) ∈ Prod.fst ⁻¹' C from hRC)).trans (classHeight_conditionedSystem hQ
            hC))
  have hk := criticalHeightAt_of_mem_isFinishingCriticalClass hQ hC hRC hD hj
  have h1 := hh.symm ▸ one_le_classHeight (meanMatrix_nonneg_of_isProperLaw hQ) hC.1
  have h := tendsto_exactSizeCost_div_sq hQ (γ := G.unitCharge) (fun _ _ => zero_le_one) hD h1
    (hk.trans hh.symm) hR hlam
  refine h.trans_eq (congrArg _ ?_)
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have hc := (sizeConstant_pos hQ R).ne'
  rw [solvedChargeAmplitude_self hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one)
      (fun _ _ _ => one_pos),
    chargeConstant_unitCharge, residueSizeConstant_of_mem_isFinishingCriticalClass hQ hC hRC hD hj]
  field_simp

end PricedGrammars.Skeleton
