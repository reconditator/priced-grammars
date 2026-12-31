/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursion
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The recursions determine the charge constant and the solved-charge amplitude

The charge constant and the solved-charge amplitude of a proper law solve recursions along the
critical heights. This module proves that each recursion has one solution at the rules that finish
with positive probability: a vector that solves it there has the values of the charge constant, or
of the solved-charge amplitude, there. What it is at a rule that never finishes plays no part.

## Main results

* `PricedGrammars.Skeleton.meanMatrix_extinctionDualRows_eq_zero` — the rows conditioned on
  finishing refer to no rule that never finishes.
* `PricedGrammars.Skeleton.eq_chargeConstant_of_recursion` — at a nonnegative charge a vector that
  solves the recursion of the charge constant is the charge constant, at the rules that finish with
  positive probability.
* `PricedGrammars.Skeleton.eq_solvedChargeAmplitude_of_recursion` — the same for the solved-charge
  amplitude, at nonnegative charges.

## Modeling decisions

* A family of Perron pairs `u C`, `v C` is asked at the critical classes that finish surely only.
  The two vectors are defined without a choice of it, so the conclusion is the same at every
  family.
* The recursion of the solved-charge amplitude reads the charge constant of the charge that tilts,
  not a second unknown.

## Scope

* The equations are asked at the rules that finish with positive probability. Nothing is stated on
  a vector at a rule that never finishes.

## Tags

recursion, uniqueness, Perron pair, critical class, critical height
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)

/-- The rows conditioned on finishing refer to no rule that never finishes. -/
theorem meanMatrix_extinctionDualRows_eq_zero (R : V) {S : V} (hS : G.extinctionVector Q S = 0) :
    G.meanMatrix (G.extinctionDualRows Q) R S = 0 := by
  rw [meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases Nat.eq_zero_or_pos (G.mult R p S) with h | h
  · rw [h, Nat.cast_zero, mul_zero]
  · rw [extinctionDualRows_apply, Finset.prod_eq_zero (Finset.mem_univ S)
      (by rw [hS, zero_pow h.ne']), mul_zero, zero_div, zero_mul]

include hQ

/-- A rule that finishes with probability one refers, under the law, to no rule that never finishes.
Here `Q` is a proper law.
-/
theorem meanMatrix_eq_zero_of_extinctionVector_eq_one {T S : V} (hT : G.extinctionVector Q T = 1)
    (hS : G.extinctionVector Q S = 0) : G.meanMatrix Q T S = 0 := by
  rw [← meanMatrix_extinctionDualRows_eq_zero T hS, meanMatrix_apply, meanMatrix_apply]
  exact Finset.sum_congr rfl fun p _ => by
    rw [extinctionDualRows_eq_of_extinctionVector_eq_one hQ hT]

/-- On the conditioned system a rule that never finishes refers to no rule. Here `Q` is a proper
law. -/
theorem meanMatrix_conditionedSystem_eq_zero {R : V} (hR : G.extinctionVector Q R = 0) (S : V)
    (j i : ZMod 1) : (G.conditionedSystem Q hQ).meanMatrix (R, j) (S, i) = 0 := by
  refine (sum_coeff_conditionedSystem hQ R j
      (fun k => ((G.conditionedSystem Q hQ).exponent (R, j) k (S, i) :
      ℝ)) 0
    (fun p => (G.mult R p S : ℝ)) (Nat.cast_eq_zero.2 rfl) fun b => ?_).trans ?_
  · exact congrArg Nat.cast (exponent_conditionedSystem hQ R j b S i)
  · rw [Finset.sum_eq_zero fun p _ => by
      rw [extinctionDualRows_apply, hR, div_zero, zero_mul], ite_self]

variable [DecidableEq V]

/-- A family of Perron pairs of the critical classes that finish surely, read on the rules of the
conditioned system, is a family of Perron pairs of that system. Here `Q` is a proper law. -/
theorem isPerronFamily_conditionedSystem {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    IsPerronFamily (G.conditionedSystem Q hQ).meanMatrix (fun E x => u (Prod.fst '' E) x.1)
      fun E x => v (Prod.fst '' E) x.1 := fun E hE => by
  obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
  have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
  simp only [Set.image_preimage_eq C Prod.fst_surjective]
  exact MonotonePolySystem.isClassPerronPair_residueCopy_one (isProbabilistic_offspringSystem hQ)
    (fun T hT => (congrFun (extinctionProb_offspringSystem hQ) T).trans (hC.2 T hT)) (huv C hC)

open scoped Classical in
/-- **The recursion determines the charge constant.** A vector that solves the recursion of the
charge constant at the rules that finish with positive probability is the charge constant at these
rules. Here `Q` is a proper law, `γ` a nonnegative charge, and the recursion is written at a Perron
pair of every critical class that finishes surely. -/
theorem eq_chargeConstant_of_recursion {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {c : V → ℝ}
    (hon : ∀ C, G.IsFinishingCriticalClass Q C → ∀ R ∈ C, c R = v C R * √((∑ T, u C T *
      ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * γ T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * c S else 0)) / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)))
    (hoff : ∀ R, 0 < G.extinctionVector Q R → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
      c R = (if G.criticalHeight Q R = 0 then ∑ p, G.extinctionDualRows Q R p * γ R p else 0) +
        ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
          G.meanMatrix (G.extinctionDualRows Q) R S * c S else 0)
    {R : V} (hR : 0 < G.extinctionVector Q R) : c R = G.chargeConstant Q hQ γ R := by
  set c' : V × ZMod 1 → ℝ := fun x =>
    if G.extinctionVector Q x.1 = 0 then G.chargeConstant Q hQ γ x.1 else c x.1 with hc'
  have hfam := isPerronFamily_conditionedSystem hQ huv
  have hd := fun x : V × ZMod 1 => chargeSource_nonneg hQ hγ x.1
  have hK := MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ)
      hfam hd
  have key : IsChargeConstant (G.conditionedSystem Q hQ) (fun E x => u (Prod.fst '' E) x.1)
      (fun E x => v (Prod.fst '' E) x.1) (fun x => G.chargeSource Q γ x.1) c' := by
    refine ⟨fun E hE x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
      have hx1 : G.extinctionVector Q x.1 ≠ 0 := by rw [hC.2 x.1 hx]; exact one_ne_zero
      simp only [Set.image_preimage_eq C Prod.fst_surjective]
      rw [classConstant_conditionedSystem hQ hC (huv C hC),
        dotProduct_chargeForcing_conditionedSystem hQ hC (huv C hC), hc']
      dsimp only
      rw [if_neg hx1, hon C hC x.1 hx]
      congr 3
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ C
      · congr 2
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.extinctionVector Q S = 0
        · rw [meanMatrix_eq_zero_of_extinctionVector_eq_one hQ (hC.2 T hT) hS, zero_mul, zero_mul]
        · rw [if_neg hS]
      · rw [((huv C hC).2.1 T hT).1, zero_mul, zero_mul]
    · obtain ⟨R, j⟩ := x
      obtain rfl := Subsingleton.elim j 0
      by_cases hR0 : G.extinctionVector Q R = 0
      · have h := hK.off_class (R, 0) hx
        have h0 : c' (R, 0) = (G.conditionedSystem Q hQ).chargeConstant
            (fun x => G.chargeSource Q γ x.1) (R, 0) := if_pos hR0
        rw [h0, h]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [meanMatrix_conditionedSystem_eq_zero hQ hR0, zero_mul, zero_mul]
      · have hRp := (extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' hR0
        have h := hoff R hRp fun C hC hRC => hx _ ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
            hRC
        simp only [Fintype.sum_prod_zmod_one, ruleHeight_conditionedSystem hQ,
            meanMatrix_conditionedSystem_eq
            hQ hRp,
          chargeSource, if_neg hR0, hc']
        rw [h]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.extinctionVector Q S = 0
        · rw [meanMatrix_extinctionDualRows_eq_zero R hS, zero_mul, zero_mul]
        · rw [if_neg hS]
  have h := congrFun (MonotonePolySystem.eq_chargeConstant (leastSolution_conditionedSystem hQ) hfam
      hd key)
    (R, 0)
  rw [hc'] at h
  dsimp only at h
  rwa [if_neg hR.ne'] at h

open scoped Classical in
/-- **The recursion determines the solved-charge amplitude.** A vector that solves the recursion of
the solved-charge amplitude at the rules that finish with positive probability is the solved-charge
amplitude at these rules. Here `Q` is a proper law, `ζ` and `η` are nonnegative charges, and the
recursion is written at a Perron pair of every critical class that finishes surely. -/
theorem eq_solvedChargeAmplitude_of_recursion {ζ η : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p)
    (hη : ∀ R p, 0 ≤ η R p)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {β : V → ℝ}
    (hon : ∀ C, G.IsFinishingCriticalClass Q C → ∀ R ∈ C, β R = v C R * ((∑ T, u C T *
      ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * η T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * β S else 0)) / (2 * (∑ T, u C T * G.chargeConstant Q hQ ζ T) *
            classConstant (G.offspringSystem Q hQ.1) (u C) (v C))))
    (hoff : ∀ R, 0 < G.extinctionVector Q R → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
      β R = (if G.criticalHeight Q R = 0 then ∑ p, G.extinctionDualRows Q R p * η R p else 0) +
        ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
          G.meanMatrix (G.extinctionDualRows Q) R S * β S else 0)
    {R : V} (hR : 0 < G.extinctionVector Q R) : β R = G.solvedChargeAmplitude Q hQ ζ η R := by
  set β' : V × ZMod 1 → ℝ := fun x =>
    if G.extinctionVector Q x.1 = 0 then G.solvedChargeAmplitude Q hQ ζ η x.1 else β x.1 with hβ'
  have hfam := isPerronFamily_conditionedSystem hQ huv
  have hd := fun x : V × ZMod 1 => chargeSource_nonneg hQ hη x.1
  have hc := MonotonePolySystem.chargeConstant_nonneg (leastSolution_conditionedSystem hQ)
    fun x : V × ZMod 1 => chargeSource_nonneg hQ hζ x.1
  have hK := MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude
      (leastSolution_conditionedSystem hQ)
      hfam hc hd
  have key : IsSolvedChargeAmplitude (G.conditionedSystem Q hQ) (fun E x => u (Prod.fst '' E) x.1)
      (fun E x => v (Prod.fst '' E) x.1)
      ((G.conditionedSystem Q hQ).chargeConstant fun x => G.chargeSource Q ζ x.1)
      (fun x => G.chargeSource Q η x.1) β' := by
    refine ⟨fun E hE x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
      have hx1 : G.extinctionVector Q x.1 ≠ 0 := by rw [hC.2 x.1 hx]; exact one_ne_zero
      simp only [Set.image_preimage_eq C Prod.fst_surjective]
      rw [classConstant_conditionedSystem hQ hC (huv C hC),
        dotProduct_chargeForcing_conditionedSystem hQ hC (huv C hC), hβ']
      dsimp only
      rw [if_neg hx1, hon C hC x.1 hx, show ((fun x : V × ZMod 1 => u C x.1) ⬝ᵥ
        (G.conditionedSystem Q hQ).chargeConstant fun x => G.chargeSource Q ζ x.1) =
          ∑ T, u C T * G.chargeConstant Q hQ ζ T from Fintype.sum_prod_zmod_one _]
      congr 2
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ C
      · congr 2
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.extinctionVector Q S = 0
        · rw [meanMatrix_eq_zero_of_extinctionVector_eq_one hQ (hC.2 T hT) hS, zero_mul, zero_mul]
        · rw [if_neg hS]
      · rw [((huv C hC).2.1 T hT).1, zero_mul, zero_mul]
    · obtain ⟨R, j⟩ := x
      obtain rfl := Subsingleton.elim j 0
      by_cases hR0 : G.extinctionVector Q R = 0
      · have h := hK.off_class (R, 0) hx
        have h0 : β' (R, 0) = (G.conditionedSystem Q hQ).solvedChargeAmplitude
            ((G.conditionedSystem Q hQ).chargeConstant fun x => G.chargeSource Q ζ x.1)
            (fun x => G.chargeSource Q η x.1) (R, 0) := if_pos hR0
        rw [h0, h]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [meanMatrix_conditionedSystem_eq_zero hQ hR0, zero_mul, zero_mul]
      · have hRp := (extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' hR0
        have h := hoff R hRp fun C hC hRC => hx _ ((isCriticalClass_conditionedSystem_iff hQ).2 hC)
            hRC
        simp only [Fintype.sum_prod_zmod_one, ruleHeight_conditionedSystem hQ,
            meanMatrix_conditionedSystem_eq
            hQ hRp,
          chargeSource, if_neg hR0, hβ']
        rw [h]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.extinctionVector Q S = 0
        · rw [meanMatrix_extinctionDualRows_eq_zero R hS, zero_mul, zero_mul]
        · rw [if_neg hS]
  have h := congrFun (MonotonePolySystem.eq_solvedChargeAmplitude (leastSolution_conditionedSystem
      hQ) hfam
      hc hd
    key) (R, 0)
  rw [hβ'] at h
  dsimp only at h
  rwa [if_neg hR.ne'] at h

end PricedGrammars.Skeleton
