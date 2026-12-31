/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
public import PricedGrammars.DerivationLaw.TotalCharge.WeightedTransformLimit
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The expected charge along a tilt, and the solved-charge amplitude

Let `Q` be a proper law and `ζ` a nonnegative charge positive on the productions of positive
probability. For `t > 0` the charge tilt weights `Q(p|R) e^{−t ζ(p)}` name a law `Q_t`; at the unit
charge it is the size tilt of `Q` at `x = e^{−t}`. As `t ↓ 0`, at every rule `R` that may finish
(`q_R > 0`, `q` the finishing probabilities) and every nonnegative charge `η`,

`t ^ {1 − 2^{−h(R)}} Γ̄^η_{Q_t}(R) → β_R`,

`Γ̄^η_{Q_t}(R)` the expected charge at `η` from `R` under `Q_t`, `h` the critical height and `β` the
solved-charge amplitude. At critical height zero the exponent is zero and the expected charge itself
converges.

## Main definitions

* `PricedGrammars.Skeleton.solvedChargeAmplitude` — the solved-charge amplitude `β`.
* `PricedGrammars.Skeleton.conditionedWeightedTransform` — the weighted transform under the law
  conditioned on finishing, on the rules of the conditioned system.

## Main results

* `PricedGrammars.Skeleton.tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights` — the limit
  of the expected charges along the tilt by a charge positive on the productions of positive
  probability.
* `PricedGrammars.Skeleton.tendsto_rpow_mul_expectedCharge_sizeTiltRows` — the same along the size
  tilt, with `1 − x` in the place of `t`.
* `PricedGrammars.Skeleton.solvedChargeAmplitude_pos` — positivity, at charges `ζ` and `η` positive
  on the productions of positive probability.
* `PricedGrammars.Skeleton.solvedChargeAmplitude_self` — at `η = ζ`, `ζ` positive on the productions
  of positive probability, the solved-charge amplitude is `2^{−h(R)}` times the charge constant.

## Modeling decisions

* The laws along a tilt are named laws, `PricedGrammars.Skeleton.namedRows` of the charge tilt
  weights; the share vector of such a law at a charge is its read-off by the chart,
  `PricedGrammars.Skeleton.chartInv`.
* The solved-charge amplitude is defined on the conditioned system of the law. The limits are stated
  at the rules that may finish; at a rule that never finishes the rows of the named law are zero.

## Scope

* The law is any proper law on a finite grammar, with any number of critical classes in any order;
  the charge `η` is any nonnegative charge.
* The limit of the shares is not treated here, and no rate of convergence is given.

## Tags

charge tilt, size tilt, critical class, critical height, expected charge, solved-charge amplitude
-/

@[expose] public section

open Filter Matrix Topology PricedGrammars.DepthTail PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- The **solved-charge amplitude** `β_R` of a proper law `Q` at a charge `η` along the tilt by a
charge `ζ`: that of its conditioned system at the charge source of `η`, over the charge constant of
`ζ`. At a rule that may finish it is the constant of the order of the expected charge at `η` along
the tilt, for `ζ` positive on the productions of positive probability,
`PricedGrammars.Skeleton.tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights`. -/
def solvedChargeAmplitude (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (ζ η : G.ProdFun) (R : V) : ℝ :=
  (G.conditionedSystem Q hQ).solvedChargeAmplitude
    ((G.conditionedSystem Q hQ).chargeConstant fun x => G.chargeSource Q ζ x.1)
    (fun x => G.chargeSource Q η x.1) (R, 0)

/-- The weighted transform under the law conditioned on finishing, read on the rules of the
conditioned system. JUNK VALUE: `e^{−t}` at a rule that never finishes, the weighted transform of a
constant monomial of charge `1`. -/
def conditionedWeightedTransform (G : Skeleton V) (Q ζ η : G.ProdFun) (t : ℝ) (x : V × ZMod 1) :
    ℝ :=
  if G.extinctionVector Q x.1 = 0 then Real.exp (-t)
  else G.weightedTransform Q ζ η t x.1 / G.extinctionVector Q x.1

variable (hQ : G.IsProperLaw Q)
include hQ

omit [DecidableEq V] in
/-- The weighted transform is nonnegative at a nonnegative charge. Here `Q` is a proper law. -/
theorem weightedTransform_nonneg {ζ η : G.ProdFun} (hη : ∀ R p, 0 ≤ η R p) (t : ℝ) (R : V) :
    0 ≤ G.weightedTransform Q ζ η t R :=
  tsum_nonneg fun τ => mul_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le)
    (ChargeStatistic.pathStat_nonneg hη τ)

omit [DecidableEq V] in
/-- The weighted transform on the conditioned system is nonnegative. Here `Q` is a proper law and
the charge `η` is nonnegative. -/
theorem conditionedWeightedTransform_nonneg {ζ η : G.ProdFun} (hη : ∀ R p, 0 ≤ η R p) (t : ℝ)
    (x : V × ZMod 1) : 0 ≤ G.conditionedWeightedTransform Q ζ η t x := by
  rw [conditionedWeightedTransform]
  split_ifs
  exacts [(Real.exp_pos _).le, div_nonneg (weightedTransform_nonneg hQ hη t _)
    (extinctionVector_nonneg_of_isProperLaw hQ _)]

omit [DecidableEq V] in
/-- **The weighted transforms of a law solve the equations of the conditioned system**, at `t > 0`,
a charge `ζ` positive on the productions of positive probability and a charge `η ≥ 0`. Here `Q` is a
proper law and `ζ` is nonnegative. -/
theorem isWeightedTransform_conditionedWeightedTransform {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) {t : ℝ} (ht : 0 < t) :
    IsWeightedTransform (G.conditionedSystem Q hQ) (conditionedSystemCharge hQ ζ)
        (conditionedSystemCharge hQ η) t
      (G.transformDeficit Q ζ t) (G.conditionedWeightedTransform Q ζ η t) := by
  rintro ⟨R, j⟩
  rw [sum_coeff_conditionedSystem hQ R j _ (Real.exp (-t)) (fun p => Real.exp (-(t * ζ R p)) *
    (∏ S, (1 - G.transformDeficit Q ζ t (S, 0)) ^ G.mult R p S) * (η R p + ∑ S, (G.mult R p S : ℝ) *
      (G.conditionedWeightedTransform Q ζ η t (S, 0) / (1 - G.transformDeficit Q ζ t (S, 0)))))
    (by
      have he : ∀ x, (G.conditionedSystem Q hQ).exponent (R, j) none x = 0 := fun _ => rfl
      rw [show conditionedSystemCharge hQ ζ (R, j) none = 1 from rfl,
        show conditionedSystemCharge hQ η (R, j) none = 1 from rfl, mul_one]
      simp [he])
    (fun b => by
      simp only [Fintype.prod_prod_zmod_one, Fintype.sum_prod_zmod_one, exponent_conditionedSystem
          hQ,
        conditionedSystemCharge])]
  rw [conditionedWeightedTransform]
  split_ifs with hR
  · rfl
  rw [show G.weightedTransform Q ζ η t (R, j).1 = G.weightedTransform Q ζ η t R from rfl,
    weightedTransform_eq hQ hζ0 hζ hη ht, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [extinctionDualRows_apply]
  by_cases hp : ∃ S, G.mult R p S ≠ 0 ∧ G.extinctionVector Q S = 0
  · obtain ⟨S, hS, hqS⟩ := hp
    have h1 : ∏ T, G.extinctionVector Q T ^ G.mult R p T = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ S) (by rw [hqS, zero_pow hS])
    have h2 : ∏ T, G.chargeTransform Q ζ t T ^ G.mult R p T = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ S) (by
        rw [← extinctionVector_mul_one_sub_transformDeficit hQ hζ0 ht.le S 0, hqS, zero_mul,
          zero_pow hS])
    simp [h1, h2]
  · have hsum : ∑ S, (G.mult R p S : ℝ) * (G.weightedTransform Q ζ η t S /
        G.chargeTransform Q ζ t S) = ∑ S, (G.mult R p S : ℝ) *
          (G.conditionedWeightedTransform Q ζ η t (S, 0) / (1 - G.transformDeficit Q ζ t (S, 0))) :=
              by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      have hqS : G.extinctionVector Q S ≠ 0 := fun h => hp ⟨S, hS, h⟩
      rw [conditionedWeightedTransform, if_neg (show ¬G.extinctionVector Q (S, 0).1 = 0 from hqS),
          div_div,
        extinctionVector_mul_one_sub_transformDeficit hQ hζ0 ht.le S 0]
    rw [hsum]
    simp only [← extinctionVector_mul_one_sub_transformDeficit hQ hζ0 ht.le _ 0, mul_pow,
      Finset.prod_mul_distrib]
    ring

/-- The weighted transform is at most of order `t ^ {2^{−h(R)} − 1}` as `t ↓ 0`, for a charge `ζ`
positive on the productions of positive probability. Here `Q` is a proper law, `η` a nonnegative
charge, the transform is that of the law conditioned on finishing and `h(R)` is the critical height
on the conditioned system. -/
theorem exists_rpow_mul_conditionedWeightedTransform_le {ζ η : G.ProdFun}
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      t ^ (1 - ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix x)⁻¹) *
        G.conditionedWeightedTransform Q ζ η t x ≤ K := by
  obtain ⟨κ, hκ, h1⟩ := exists_pos_le_charge hζ
  obtain ⟨B, hB, h2⟩ := exists_charge_le η
  obtain ⟨K, hK⟩ := exists_transformDeficit_le_mul_rpow hQ (ζ := fun _ _ => κ) fun _ _ => hκ.le
  refine ⟨max 1 (B * K / κ), ?_⟩
  filter_upwards [hK, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t hKt ht x
  obtain ⟨R, j⟩ := x
  set a := ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, j))⁻¹ with ha
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hta : t ^ (1 - a) * t ^ a = t := by
    rw [← Real.rpow_add ht.1, sub_add_cancel, Real.rpow_one]
  rw [conditionedWeightedTransform]
  split_ifs with hR
  · refine le_max_of_le_left (mul_le_one₀ (Real.rpow_le_one ht.1.le ht.2.le (sub_nonneg.2 ha1))
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1.le)))
  · refine le_max_of_le_right ?_
    have hR' : 0 < G.extinctionVector Q R :=
      (extinctionVector_nonneg_of_isProperLaw hQ _).lt_of_ne' hR
    have h3 := (weightedTransform_le hQ hη hκ hB.le h1 (fun R p _ => h2 R p) ht.1 R).2
    have hps : ∀ τ : G.Derivation R, τ.pathStat (fun _ _ => κ) = κ * nodeCount τ := fun τ =>
      le_antisymm (τ.pathStat_le_mul_nodeCount fun _ _ => le_rfl)
        (τ.mul_nodeCount_le_pathStat fun _ _ => le_rfl)
    have h4 : ∑' τ : G.Derivation R, τ.prob Q * (1 - Real.exp (-(t * κ)) ^ nodeCount τ) =
        G.extinctionVector Q R * G.transformDeficit Q (fun _ _ => κ) t (R, j) := by
      rw [transformDeficit, if_neg hR, mul_sub, mul_one, mul_div_cancel₀ _ hR,
        ← tsum_prob hQ R, chargeTransform]
      rw [← (summable_prob hQ R).tsum_sub
        (summable_prob_mul_exp hQ (fun _ _ => hκ.le) ht.1.le R)]
      refine tsum_congr fun τ => ?_
      rw [mul_sub, mul_one, ← Real.exp_nat_mul, hps]
      congr 3
      ring
    rw [h4] at h3
    have h5 := hKt (R, j)
    rw [← ha] at h5
    have ht0 := ht.1
    have hp1 : 0 < t ^ (1 - a) := Real.rpow_pos_of_pos ht0 _
    rw [← mul_div_assoc, div_le_iff₀ hR', div_mul_eq_mul_div, le_div_iff₀ hκ]
    have h6 : t * (t ^ (1 - a) * G.weightedTransform Q ζ η t R * κ) ≤
        t * (B * K * G.extinctionVector Q R) := by
      calc t * (t ^ (1 - a) * G.weightedTransform Q ζ η t R * κ)
          = t ^ (1 - a) * (t * κ * G.weightedTransform Q ζ η t R) := by ring
        _ ≤ t ^ (1 - a) * (B * (G.extinctionVector Q R * (K * t ^ a))) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h5 hR'.le) hB.le)) hp1.le
        _ = (t ^ (1 - a) * t ^ a) * (B * K * G.extinctionVector Q R) := by ring
        _ = _ := by rw [hta]
    exact le_of_mul_le_mul_left h6 ht0

/-- The solved-charge amplitude is positive at charges positive on the productions of positive
probability. Here `Q` is a proper law and the charges are nonnegative. -/
theorem solvedChargeAmplitude_pos {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη0 : ∀ R p, 0 ≤ η R p)
    (hη : ∀ R p, 0 < Q R p → 0 < η R p) (R : V) : 0 < G.solvedChargeAmplitude Q hQ ζ η R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hF := leastSolution_conditionedSystem hQ
  have hc := MonotonePolySystem.isChargeConstant_chargeConstant hF huv
    fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ0 x.1
  have hc0 := hc.pos hF huv fun x => chargeSource_pos hQ hζ0 hζ x.1
  exact (MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude hF huv
    (fun x => (hc0 x).le) fun x : V × ZMod 1 => chargeSource_nonneg hQ hη0 x.1).pos hF huv hc0
    (fun x => chargeSource_pos hQ hη0 hη x.1) (R, 0)

/-- The solved-charge amplitude is nonnegative at nonnegative charges. Here `Q` is a proper law. -/
theorem solvedChargeAmplitude_nonneg {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hη0 : ∀ R p, 0 ≤ η R p) (R : V) : 0 ≤ G.solvedChargeAmplitude Q hQ ζ η R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hF := leastSolution_conditionedSystem hQ
  have hc := MonotonePolySystem.chargeConstant_nonneg hF
    fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ0 x.1
  have hd := fun x : V × ZMod 1 => chargeSource_nonneg hQ hη0 x.1
  obtain ⟨β, -, hβ0, h⟩ := existsUnique_isSolvedChargeAmplitude hF huv hc hd
  rw [solvedChargeAmplitude, h _ (MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude
      hF huv hc hd)]
  exact hβ0 _

/-- **The solved-charge amplitude at the charge that tilts**, positive on the productions of
positive probability: `β_R = 2^{−h(R)} c^ζ(R)`. Here `Q` is a proper law, `ζ` is nonnegative and
`h(R)` is the critical height. -/
theorem solvedChargeAmplitude_self {ζ : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (R : V) :
    G.solvedChargeAmplitude Q hQ ζ ζ R =
      ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ * G.chargeConstant Q hQ ζ R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hF := leastSolution_conditionedSystem hQ
  have hd := fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ0 x.1
  have h := (MonotonePolySystem.isChargeConstant_chargeConstant hF huv hd).isSolvedChargeAmplitude
    hF huv fun x => chargeSource_pos hQ hζ0 hζ x.1
  rw [solvedChargeAmplitude, ← MonotonePolySystem.eq_solvedChargeAmplitude hF huv
    (MonotonePolySystem.chargeConstant_nonneg hF hd) hd h]
  dsimp only
  rw [ruleHeight_conditionedSystem hQ, chargeConstant]

/-- **The order of the expected charges along the tilt by a charge** `ζ` positive on the productions
of positive probability. At a rule that may finish and a charge `η ≥ 0`,
`t ^ {1 − 2^{−h(R)}} Γ̄^η_{Q_t}(R) → β_R` as `t ↓ 0`, `Q_t` the law named by the weights
`Q(p|R) e^{−t ζ(p)}`. Here `Q` is a proper law, `ζ` is nonnegative, `h(R)` is the critical height
and `β` the solved-charge amplitude of `η` along the tilt by `ζ`. -/
theorem tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights {ζ η : G.ProdFun}
    (hζ0 : ∀ R p, 0 ≤ ζ R p) (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun t => t ^ (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
      G.expectedCharge η (G.namedRows (G.chargeTiltWeights Q ζ t)) R) (𝓝[>] 0)
      (𝓝 (G.solvedChargeAmplitude Q hQ ζ η R)) := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hF := leastSolution_conditionedSystem hQ
  have hdζ := fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ0 x.1
  have hc := MonotonePolySystem.isChargeConstant_chargeConstant hF huv hdζ
  have hc0 := hc.pos hF huv fun x => chargeSource_pos hQ hζ0 hζ x.1
  have hβ := MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude hF huv
    (fun x => (hc0 x).le) fun x : V × ZMod 1 => chargeSource_nonneg hQ hη x.1
  obtain ⟨K, hK⟩ := exists_rpow_mul_conditionedWeightedTransform_le hQ hζ hη
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hE := tendsto_rpow_mul_of_isSolvedChargeAmplitude hF huv
    (conditionedSystemCharge_nonneg hQ hη) hc hc0
    (by rw [sum_coeff_mul_conditionedSystemCharge hQ η]; exact hβ) tendsto_id
    (tendsto_transformDeficit_div_rpow hQ hζ0)
    (hpos.mono fun t ht => isWeightedTransform_conditionedWeightedTransform hQ hζ0 hζ hη ht)
    (Eventually.of_forall fun t => conditionedWeightedTransform_nonneg hQ hη t) hK (R, 0)
  have hδ : Tendsto (fun t => G.transformDeficit Q ζ t (R, 0)) (𝓝[>] 0) (𝓝 0) := by
    have ha : (0 : ℝ) < ((2 : ℝ) ^ ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, 0))⁻¹ := by
        positivity
    have h1 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) ^
        ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, 0))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto
      rw [Real.zero_rpow ha.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_transformDeficit_div_rpow hQ hζ0 (R, 0)).mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hpos] with t ht
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne'
  have h3 := hE.div (hδ.const_sub 1) (by norm_num)
  rw [sub_zero, div_one, ruleHeight_conditionedSystem hQ] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with t ht
  rw [expectedCharge_namedRows_chargeTiltWeights hQ hζ0 hζ hη ht, Pi.div_apply, mul_div_assoc]
  congr 1
  rw [conditionedWeightedTransform, if_neg (show ¬G.extinctionVector Q (R, 0).1 = 0 from hR.ne'),
    div_div, extinctionVector_mul_one_sub_transformDeficit hQ hζ0 ht.le R 0]
  rfl

/-! ### The size tilt -/

omit [DecidableEq V] hQ in
/-- The parameter `t = −log x` of the size tilt tends to zero from above as `x ↑ 1`. -/
theorem _root_.Real.tendsto_neg_log_nhdsLT_one :
    Tendsto (fun x : ℝ => -Real.log x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Real.continuousAt_log one_ne_zero).neg.tendsto
    simp only [Pi.neg_apply, Real.log_one, neg_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact neg_pos.2 (Real.log_neg hx.1 hx.2)

/-- **The expected charge along the size tilt**: at a rule that may finish,
`(1 − x) ^ {1 − 2^{−h(R)}} Γ̄^η_{Q_x}(R) → β_R` as `x ↑ 1`, `Q_x` the size tilt and `β` the
solved-charge amplitude along the tilt by the unit charge. Here `Q` is a proper law, `η` a
nonnegative charge and `h(R)` the critical height. -/
theorem tendsto_rpow_mul_expectedCharge_sizeTiltRows {η : G.ProdFun} (hη : ∀ R p, 0 ≤ η R p)
    {R : V} (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun x : ℝ => (1 - x) ^ (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
      G.expectedCharge η (G.sizeTiltRows Q x) R) (𝓝[<] 1)
      (𝓝 (G.solvedChargeAmplitude Q hQ G.unitCharge η R)) := by
  have h1 := (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge)
      (fun _ _ => zero_le_one)
    (fun _ _ _ => one_pos) hη hR).comp Real.tendsto_neg_log_nhdsLT_one
  have hb : (0 : ℝ) ≤ 1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  have h2 : Tendsto (fun x : ℝ => (1 - x) / -Real.log x) (𝓝[<] 1) (𝓝 1) := by
    have h3 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
      (nhdsWithin_mono (1 : ℝ) fun x (hx : x < 1) => hx.ne)
    have h5 := h4.inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr fun x => ?_
    rw [slope_def_field, Real.log_one, sub_zero, inv_div, ← neg_sub x 1, neg_div_neg_eq]
  have h6 := ((Real.continuousAt_rpow_const 1 _ (Or.inr hb)).tendsto.comp h2).mul h1
  rw [Real.one_rpow, one_mul] at h6
  refine h6.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hl : 0 < -Real.log x := neg_pos.2 (Real.log_neg hx.1 hx.2)
  have h := sizeTiltRows_exp_eq Q (-Real.log x)
  rw [neg_neg, Real.exp_log hx.1] at h
  simp only [Function.comp_apply]
  rw [h, Real.div_rpow (by linarith [hx.2]) hl.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hl _).ne']
  rfl

end PricedGrammars.Skeleton
