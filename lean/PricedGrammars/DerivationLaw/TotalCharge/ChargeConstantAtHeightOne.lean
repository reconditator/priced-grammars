/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursion
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The charge constant and the solved-charge amplitude at critical heights zero and one

Let `Q` be a proper law, `q_R` the probability that a derivation from the rule `R` finishes, `c^γ`
the charge constant of a charge `γ`, and `β` the solved-charge amplitude of a charge `η` along the
tilt by a charge `ζ`. The charges are nonnegative. At a rule of critical height zero with `q_R > 0`
the total charge of a derivation that finishes has a finite mean, and the charge constant and the
solved-charge amplitude are the means at their charges:

`q_R c^γ(R) = Σ_τ Q(τ) Γ^γ(τ)`, `q_R β_R = Σ_τ Q(τ) Γ^η(τ)`,

the sums over the derivations from `R`, `Γ^γ(τ)` the total charge of `τ`.

On a critical class `C` of height one that finishes surely this closes the recursion. With a Perron
pair `(u, v)` of `C`, its constant `B` and

`d^γ_T = Σ_p Q(p|T) γ(p) + Σ_{S ∉ C} M_Q(T, S) Σ_τ Q(τ) Γ^γ(τ)`,

the charge outside the class: the mean charge of the node at `T` together with the derivations from
the rules outside `C` that the node refers to,

`c^γ(R) = v_R √(u · d^γ / B)`, `β_R = v_R (u · d^η) / (2 √(B (u · d^ζ)))`.

## Main definitions

* `PricedGrammars.Skeleton.classOutsideCharge` — the charge outside a critical class, the vector
  `d^γ`.

## Main results

* `PricedGrammars.Skeleton.summable_prob_mul_pathStat`,
  `PricedGrammars.Skeleton.extinctionVector_mul_solvedChargeAmplitude`,
  `PricedGrammars.Skeleton.extinctionVector_mul_chargeConstant` — the charge constant and the
  solved-charge amplitude at critical height zero.
* `PricedGrammars.Skeleton.criticalHeight_eq_zero_of_exit` — a critical class of height one that
  finishes surely refers, outside itself, to rules of critical height zero only.
* `PricedGrammars.Skeleton.chargeConstant_eq_of_classHeight_eq_one`,
  `PricedGrammars.Skeleton.solvedChargeAmplitude_eq_of_classHeight_eq_one` — the two vectors on a
  critical class of height one that finishes surely. The statements on the solved-charge amplitude
  ask `ζ` positive on the productions of positive probability.

## Modeling decisions

* The mean is that of a derivation conditioned on finishing; the sum over the finite derivations
  with the probabilities of the law is `q_R` times it.
* The sums of `PricedGrammars.Skeleton.classOutsideCharge` are real sums, `0` where they do not
  converge. On a critical class of height one that finishes surely every rule outside the class that
  the class refers to has critical height zero, so there the sums that count converge.

## Scope

* The law is any proper law on a finite grammar. Other critical classes of any height may reach the
  class or be unrelated to it.
* No closed form is given on a class of height two or more, or at a rule of critical height one in
  no critical class.

## Tags

expected charge, critical class, critical height, Perron vector, solved-charge amplitude
-/

@[expose] public section

open Filter Matrix Topology PricedGrammars.DepthTail PricedGrammars.DerivationLaw

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

open scoped Classical in
/-- The **charge outside a critical class** `C`,
`Σ_p Q(p|T) γ(p) + Σ_{S ∉ C} M_Q(T, S) Σ_τ Q(τ) Γ^γ(τ)` at a rule `T`: the mean charge of the node
at `T` together with the derivations from the rules outside `C` that the node refers to. JUNK VALUE:
an inner sum that does not converge counts as `0`. -/
def classOutsideCharge (G : Skeleton V) (Q γ : G.ProdFun) (C : Set V) (T : V) : ℝ :=
  ∑ p, Q T p * γ T p + ∑ S, if S ∉ C then
    G.meanMatrix Q T S * ∑' τ : G.Derivation S, τ.prob Q * τ.pathStat γ else 0

variable (hQ : G.IsProperLaw Q)
include hQ

/-! ### Critical height zero -/

/-- At a rule of critical height zero that may finish the sum `Σ_τ Q(τ) Γ^η(τ)` converges to
`q_R β_R`, `β` the solved-charge amplitude of `η` along the tilt by any charge `ζ` positive on the
productions of positive probability. Here `Q` is a proper law and the charges `ζ` and `η` are
nonnegative. -/
theorem hasSum_prob_mul_pathStat {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (h0 : G.criticalHeight Q R = 0) :
    HasSum (fun τ : G.Derivation R => τ.prob Q * τ.pathStat η)
      (G.extinctionVector Q R * G.solvedChargeAmplitude Q hQ ζ η R) := by
  have hnn : ∀ τ : G.Derivation R, 0 ≤ τ.prob Q * τ.pathStat η := fun τ =>
    mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (ChargeStatistic.pathStat_nonneg hη τ)
  have hlim : Tendsto (fun t => G.weightedTransform Q ζ η t R) (𝓝[>] 0)
      (𝓝 (G.extinctionVector Q R * G.solvedChargeAmplitude Q hQ ζ η R)) := by
    have h := ((tendsto_chargeTransform hQ hζ0 R).mono_left
      (le_refl (𝓝[>] (0 : ℝ)))).mul (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ
          hζ0 hζ hη hR)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : G.chargeTransform Q ζ t R ≠ 0 :=
      (chargeTransform_pos hQ hζ0 (le_of_lt ht) hR.ne').ne'
    rw [expectedCharge_namedRows_chargeTiltWeights hQ hζ0 hζ hη ht, h0]
    simp only [pow_zero, inv_one, sub_self, Real.rpow_zero, one_mul]
    exact mul_div_cancel₀ _ hp
  have hterm : ∀ τ : G.Derivation R, Tendsto (fun t : ℝ =>
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η) (𝓝[>] 0)
        (𝓝 (τ.prob Q * τ.pathStat η)) := fun τ => by
    have h : Continuous fun t : ℝ =>
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ t : ℝ, 0 < t → ∀ τ : G.Derivation R,
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η ≤ τ.prob Q * τ.pathStat η :=
    fun t ht τ => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Derivation.prob_nonneg hQ.1 τ) (Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg ht.le (ChargeStatistic.pathStat_nonneg hζ0 τ)))))
      (ChargeStatistic.pathStat_nonneg hη τ)
  have hsw : ∀ t : ℝ, 0 < t → Summable fun τ : G.Derivation R =>
      τ.prob Q * Real.exp (-(t * τ.pathStat ζ)) * τ.pathStat η := fun t ht => by
    have hn := chargeTiltWeights_nonneg (ζ := ζ) hQ.1 t
    refine (ENNReal.summable_toReal (chargeTotal_chargeTiltWeights_ne_top hQ hη hζ ht R)).congr
      fun τ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Derivation.prob_nonneg hn τ),
      ENNReal.toReal_ofReal (ChargeStatistic.pathStat_nonneg hη τ), prob_chargeTiltWeights]
  have hs : Summable fun τ : G.Derivation R => τ.prob Q * τ.pathStat η := by
    refine summable_of_sum_le hnn (c := G.extinctionVector Q R *
      G.solvedChargeAmplitude Q hQ ζ η R) fun s => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum s fun τ _ => hterm τ) hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hsw t ht).sum_le_tsum s fun τ _ => mul_nonneg (mul_nonneg
      (Derivation.prob_nonneg hQ.1 τ) (Real.exp_pos _).le) (ChargeStatistic.pathStat_nonneg hη τ)
  have h2 : Tendsto (fun t => G.weightedTransform Q ζ η t R) (𝓝[>] 0)
      (𝓝 (∑' τ : G.Derivation R, τ.prob Q * τ.pathStat η)) := by
    refine tendsto_tsum_of_dominated_convergence hs hterm ?_
    filter_upwards [self_mem_nhdsWithin] with t ht τ
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ)
      (Real.exp_pos _).le) (ChargeStatistic.pathStat_nonneg hη τ))]
    exact hle t ht τ
  rw [tendsto_nhds_unique hlim h2]
  exact hs.hasSum

/-- At a rule of critical height zero that may finish the sum `Σ_τ Q(τ) Γ^η(τ)` converges, for every
nonnegative charge `η`. Here `Q` is a proper law. -/
theorem summable_prob_mul_pathStat {η : G.ProdFun} (hη : ∀ R p, 0 ≤ η R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (h0 : G.criticalHeight Q R = 0) :
    Summable fun τ : G.Derivation R => τ.prob Q * τ.pathStat η :=
  (hasSum_prob_mul_pathStat hQ (ζ := G.unitCharge) (fun _ _ => zero_le_one)
    (fun _ _ _ => zero_lt_one) hη hR h0).summable

/-- **The solved-charge amplitude at critical height zero** is the mean total charge of the
derivations that finish: `q_R β_R = Σ_τ Q(τ) Γ^η(τ)`. Here `Q` is a proper law, `R` a rule that may
finish, `η` a nonnegative charge and `β` its amplitude along the tilt by a nonnegative charge `ζ`
positive on the productions of positive probability. -/
theorem extinctionVector_mul_solvedChargeAmplitude {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (h0 : G.criticalHeight Q R = 0) :
    G.extinctionVector Q R * G.solvedChargeAmplitude Q hQ ζ η R =
      ∑' τ : G.Derivation R, τ.prob Q * τ.pathStat η :=
  (hasSum_prob_mul_pathStat hQ hζ0 hζ hη hR h0).tsum_eq.symm

/-- **The charge constant at critical height zero** is the mean total charge of the derivations that
finish: `q_R c^γ(R) = Σ_τ Q(τ) Γ^γ(τ)`. Here `Q` is a proper law, `γ` a nonnegative charge and `R` a
rule that may finish. -/
theorem extinctionVector_mul_chargeConstant {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (h0 : G.criticalHeight Q R = 0) :
    G.extinctionVector Q R * G.chargeConstant Q hQ γ R =
      ∑' τ : G.Derivation R, τ.prob Q * τ.pathStat γ := by
  have hs := summable_prob_mul_pathStat hQ hγ hR h0
  have h1 := (tendsto_one_sub_chargeTransform_div_rpow hQ hγ hR).const_mul (G.extinctionVector Q R)
  have h2 : Tendsto (fun t : ℝ => ∑' τ : G.Derivation R,
      τ.prob Q * ((1 - Real.exp (-(t * τ.pathStat γ))) / t)) (𝓝[>] 0)
        (𝓝 (∑' τ : G.Derivation R, τ.prob Q * τ.pathStat γ)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun τ => ?_) ?_
    · refine Tendsto.const_mul _ ?_
      have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t * τ.pathStat γ))) (τ.pathStat γ) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).mul_const (τ.pathStat γ)).neg.exp).const_sub 1
        simpa using this
      have h := hd.tendsto_slope_zero_right
      refine h.congr fun t => ?_
      simp [div_eq_inv_mul]
    · filter_upwards [self_mem_nhdsWithin] with t ht τ
      have ht' : (0 : ℝ) < t := ht
      have hx := mul_nonneg ht'.le (ChargeStatistic.pathStat_nonneg hγ τ)
      have h1 : 0 ≤ (1 - Real.exp (-(t * τ.pathStat γ))) / t :=
        div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hx))) ht'.le
      rw [Real.norm_of_nonneg (mul_nonneg (Derivation.prob_nonneg hQ.1 τ) h1)]
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ ht').2 ?_) (Derivation.prob_nonneg hQ.1 τ)
      have := Real.add_one_le_exp (-(t * τ.pathStat γ))
      linarith
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hsum := (summable_prob hQ R).tsum_sub (summable_prob_mul_exp hQ hγ ht'.le R)
  rw [tsum_prob hQ R] at hsum
  rw [h0, pow_zero, inv_one, Real.rpow_one, ← mul_div_assoc, mul_sub, mul_one,
    mul_div_cancel₀ _ hR.ne']
  refine Eq.trans (congrArg (· / t) hsum.symm) ?_
  rw [← tsum_div_const]
  exact tsum_congr fun τ => by ring

/-! ### A class of height one -/

/-- A critical class of height one that finishes surely refers, outside itself, to rules of critical
height zero only. Here `Q` is a proper law. -/
theorem criticalHeight_eq_zero_of_exit {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    (h1 : classHeight (G.meanMatrix Q) C = 1) {T S : V} (hT : T ∈ C) (hS : S ∉ C)
    (hTS : G.meanMatrix Q T S ≠ 0) : G.criticalHeight Q S = 0 := by
  have hM : (G.conditionedSystem Q hQ).meanMatrix (T, 0) (S, 0) = G.meanMatrix Q T S :=
    MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one (isProbabilistic_offspringSystem hQ)
      ((congrFun (extinctionProb_offspringSystem hQ) T).trans (hC.2 T hT)) S 0 0
  have h := ruleHeight_add_one_le_classHeight_of_exit (G.conditionedSystem Q hQ).meanMatrix_nonneg
    ((isCriticalClass_conditionedSystem_iff hQ).2 hC) (R := (T, 0)) (S := (S, 0)) hT hS
      (((G.conditionedSystem Q hQ).meanMatrix_nonneg _ _).lt_of_ne' (hM ▸ hTS))
  rw [classHeight_conditionedSystem hQ hC, h1, ruleHeight_conditionedSystem hQ] at h
  omega

open scoped Classical in
/-- On a critical class of height one that finishes surely the charge forcing is the charge outside
the class, for a vector `c` that at critical height zero is the mean charge of the derivations that
finish. Here `Q` is a proper law. -/
theorem chargeForcing_eq_classOutsideCharge {γ : G.ProdFun} {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) (h1 : classHeight (G.meanMatrix Q) C = 1) {c : V → ℝ}
    (hc : ∀ S, 0 < G.extinctionVector Q S → G.criticalHeight Q S = 0 →
      G.extinctionVector Q S * c S = ∑' τ : G.Derivation S, τ.prob Q * τ.pathStat γ)
    {T : V} (hT : T ∈ C) :
    ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * γ T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * c S else 0) = G.classOutsideCharge Q γ C T := by
  rw [if_pos h1, classOutsideCharge]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  by_cases hS : S ∈ C
  · rw [if_neg fun h => h.1 hS, if_neg (not_not.2 hS)]
  · rw [if_pos hS]
    by_cases hTS : G.meanMatrix Q T S = 0
    · rw [hTS, zero_mul, zero_mul, ite_self]
    · have h0 := criticalHeight_eq_zero_of_exit hQ hC h1 hT hS hTS
      have hq : G.extinctionVector Q S = 1 := extinctionVector_eq_one_of_reachable hQ
        (hC.2 T hT) (reachable_of_apply_pos
          ((meanMatrix_nonneg_of_isProperLaw hQ T S).lt_of_ne' hTS))
      rw [if_pos ⟨hS, by rw [h0, h1]⟩, ← hc S (hq ▸ one_pos) h0, hq, one_mul]

/-- **The charge constant on a critical class of height one that finishes surely**:
`c^γ(R) = v_R √(u · d^γ / B)`, `d^γ` the charge outside the class. Here `Q` is a proper law, `γ` a
nonnegative charge, `(u, v)` a Perron pair of the class, `B` its class constant and `R` a rule of
the class. -/
theorem chargeConstant_eq_of_classHeight_eq_one {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {C : Set V} (hC : G.IsFinishingCriticalClass Q C) (h1 : classHeight (G.meanMatrix Q) C = 1)
    {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) {R : V} (hR : R ∈ C) :
    G.chargeConstant Q hQ γ R = v R * √((u ⬝ᵥ G.classOutsideCharge Q γ C) /
      classConstant (G.offspringSystem Q hQ.1) u v) := by
  classical
  rw [chargeConstant_eq_of_mem_isFinishingCriticalClass hQ hγ hC huv hR]
  refine congrArg (fun x => v R * √(x / _)) (Finset.sum_congr rfl fun T _ => ?_)
  by_cases hT : T ∈ C
  · rw [chargeForcing_eq_classOutsideCharge hQ hC h1
      (fun S hS h0 => extinctionVector_mul_chargeConstant hQ hγ hS h0) hT]
  · rw [(huv.2.1 T hT).1, zero_mul, zero_mul]

/-- **The solved-charge amplitude on a critical class of height one that finishes surely**:
`β_R = v_R (u · d^η) / (2 √(B (u · d^ζ)))`, for a charge `ζ` positive on the productions of positive
probability. Here `Q` is a proper law, `ζ` and `η` are nonnegative, `(u, v)` is a Perron pair of the
class, `B` its class constant and `R` a rule of the class. -/
theorem solvedChargeAmplitude_eq_of_classHeight_eq_one {ζ η : G.ProdFun}
    (hζ0 : ∀ R p, 0 ≤ ζ R p) (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη : ∀ R p, 0 ≤ η R p)
    {C : Set V} (hC : G.IsFinishingCriticalClass Q C) (h1 : classHeight (G.meanMatrix Q) C = 1)
    {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) {R : V} (hR : R ∈ C) :
    G.solvedChargeAmplitude Q hQ ζ η R = v R * ((u ⬝ᵥ G.classOutsideCharge Q η C) /
      (2 * √(classConstant (G.offspringSystem Q hQ.1) u v *
        (u ⬝ᵥ G.classOutsideCharge Q ζ C)))) := by
  classical
  rw [solvedChargeAmplitude_eq_of_mem_isFinishingCriticalClass hQ hζ0 hη hC huv hR]
  have hnum : (∑ T, u T * ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * η T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * G.solvedChargeAmplitude Q hQ ζ η S else 0)) =
      u ⬝ᵥ G.classOutsideCharge Q η C := Finset.sum_congr rfl fun T _ => by
    by_cases hT : T ∈ C
    · rw [chargeForcing_eq_classOutsideCharge hQ hC h1 (fun S hS h0 =>
        extinctionVector_mul_solvedChargeAmplitude hQ hζ0 hζ hη hS h0) hT]
    · rw [(huv.2.1 T hT).1, zero_mul, zero_mul]
  set D := u ⬝ᵥ G.classOutsideCharge Q ζ C with hD
  set B := classConstant (G.offspringSystem Q hQ.1) u v with hB
  have hc : ∀ T, G.chargeConstant Q hQ ζ T * u T = u T * v T * √(D / B) := fun T => by
    by_cases hT : T ∈ C
    · rw [chargeConstant_eq_of_classHeight_eq_one hQ hζ0 hC h1 huv hT]
      ring
    · rw [(huv.2.1 T hT).1, mul_zero, zero_mul, zero_mul]
  have hden : ∑ T, u T * G.chargeConstant Q hQ ζ T = √(D / B) := by
    rw [Finset.sum_congr rfl fun T _ => (mul_comm _ _).trans (hc T), ← Finset.sum_mul]
    exact (congrArg (· * √(D / B)) huv.2.2.2.2).trans (one_mul _)
  have hpos : 0 < √(D / B) := hden ▸ Finset.sum_pos' (fun T _ => mul_nonneg
      (by by_cases hT : T ∈ C; exacts [(huv.1 T hT).1.le, (huv.2.1 T hT).1.ge])
      (chargeConstant_pos hQ hζ0 hζ T).le)
    ⟨R, Finset.mem_univ R, mul_pos (huv.1 R hR).1 (chargeConstant_pos hQ hζ0 hζ R)⟩
  have hB1 : 0 < B := by
    rw [hB, ← classConstant_conditionedSystem hQ hC huv]
    exact classConstant_pos_of_leastSolution_eq_one (leastSolution_conditionedSystem hQ)
      ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
          (MonotonePolySystem.isClassPerronPair_residueCopy_one
        (isProbabilistic_offspringSystem hQ)
        (fun T hT => (congrFun (extinctionProb_offspringSystem hQ) T).trans (hC.2 T hT)) huv)
  have hkey : √(D / B) * B = √(B * D) := by
    rw [Real.sqrt_div' _ hB1.le, Real.sqrt_mul hB1.le, div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_pos.2 hB1).ne']
    calc √D * B = √D * (√B * √B) := by rw [Real.mul_self_sqrt hB1.le]
      _ = _ := by ring
  rw [hnum, hden, mul_assoc 2, hkey]

end PricedGrammars.Skeleton
