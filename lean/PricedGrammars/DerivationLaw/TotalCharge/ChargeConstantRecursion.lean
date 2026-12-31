/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The recursions of the charge constant and of the solved-charge amplitude on the law

The charge constant `c^γ` and the solved-charge amplitude `β` of a proper law `Q` are defined on the
conditioned system of the law. This module states their recursions with the rows and the mean
matrices of the law itself. Write `q_R` for the finishing probability of the rule `R`, `h` for the
critical height, `Q̂` for the rows conditioned on finishing, `M̂` for their mean matrix and
`d^γ_R = Σ_p Q̂(p|R) γ(p)` for the charge source. The charges are nonnegative.

## Main results

* `PricedGrammars.Skeleton.chargeConstant_eq_of_forall_notMem`,
  `PricedGrammars.Skeleton.solvedChargeAmplitude_eq_of_forall_notMem` — at a rule that may finish
  (`q_R > 0`) and lies in no critical class that finishes surely,
  `c(R) = [h(R) = 0] d_R + Σ_{h(S) = h(R)} M̂(R, S) c(S)`, and the same for `β`.
* `PricedGrammars.Skeleton.chargeConstant_eq_of_mem_isFinishingCriticalClass`,
  `PricedGrammars.Skeleton.solvedChargeAmplitude_eq_of_mem_isFinishingCriticalClass` — on a critical
  class `C` that finishes surely, with Perron pair `(u, v)` and class constant `B`,
  `c(R) = v_R √(u · f / B)` and `β_R = v_R (u · g) / (2 (u · c^ζ) B)`, `c^ζ` the charge constant of
  the charge that tilts, with `f` and `g` the charge forcings: the values of `c`, or of `β`, at the
  rules outside `C` of critical height one less, carried into `C` by the mean matrix, plus the mean
  charge of a production where `C` has height one.

## Modeling decisions

* On a critical class that finishes surely the class equations are written with the mean matrix of
  `Q`. Off these classes the equations are written with the rows conditioned on finishing. At a rule
  that finishes with probability one the two rows are the same,
  `PricedGrammars.Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one`.
* One Perron pair of the class in question is asked; none is asked at any other class.

## Scope

* That the equations determine the two vectors at the rules that may finish is not proved here.
* No equation is stated at a rule that never finishes, and no closed form is given.

## Tags

recursion, Perron pair, critical class, critical height, finishing probability
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
include hQ

/-- The mean matrix of the conditioned system at a rule that may finish is that of the rows
conditioned on finishing. Here `Q` is a proper law. -/
theorem meanMatrix_conditionedSystem_eq {R : V} (hR : 0 < G.extinctionVector Q R) (S : V)
    (j i : ZMod 1) :
    (G.conditionedSystem Q hQ).meanMatrix (R, j) (S, i) = G.meanMatrix (G.extinctionDualRows Q) R S
        := by
  refine (sum_coeff_conditionedSystem hQ R j
      (fun k => ((G.conditionedSystem Q hQ).exponent (R, j) k (S, i) :
      ℝ)) 0
    (fun p => (G.mult R p S : ℝ)) (Nat.cast_eq_zero.2 rfl) fun b => ?_).trans ?_
  · exact congrArg Nat.cast (exponent_conditionedSystem hQ R j b S i)
  · rw [if_neg hR.ne', meanMatrix_apply]

variable [DecidableEq V]

/-- A Perron pair of a critical class that finishes surely extends to a family of Perron pairs of
the conditioned system. Here `Q` is a proper law. -/
theorem exists_isPerronFamily_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    {u v : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C u v) :
    ∃ u' v' : Set (V × ZMod 1) → V × ZMod 1 → ℝ,
      IsPerronFamily (G.conditionedSystem Q hQ).meanMatrix u' v' ∧
        u' (Prod.fst ⁻¹' C) = (fun x => u x.1) ∧ v' (Prod.fst ⁻¹' C) = fun x => v x.1 := by
  have hP := isProbabilistic_offspringSystem hQ
  have hq : ∀ T ∈ C, (G.offspringSystem Q hQ.1).extinctionProb T = 1 := fun T hT => by
    rw [extinctionProb_offspringSystem hQ]
    exact hC.2 T hT
  have huv' := MonotonePolySystem.isClassPerronPair_residueCopy_one hP hq huv
  obtain ⟨u₀, v₀, h₀⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  refine ⟨Function.update u₀ (Prod.fst ⁻¹' C) fun x => u x.1,
    Function.update v₀ (Prod.fst ⁻¹' C) fun x => v x.1, fun E hE => ?_,
    Function.update_self .., Function.update_self ..⟩
  by_cases h : E = Prod.fst ⁻¹' C
  · subst h
    rw [Function.update_self, Function.update_self]
    exact huv'
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact h₀ E hE

/-- The class constant of a critical class that finishes surely, on the conditioned system, is that
of the offspring system. Here `Q` is a proper law and `u`, `v` are the Perron pair of the class. -/
theorem classConstant_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) :
    classConstant (G.conditionedSystem Q hQ) (fun x => u x.1) (fun x => v x.1) =
      classConstant (G.offspringSystem Q hQ.1) u v :=
  MonotonePolySystem.classConstant_residueCopy_one (isProbabilistic_offspringSystem hQ)
    (fun T hT => (huv.2.1 T fun hTC => hT (by
      rw [extinctionProb_offspringSystem hQ]
      exact hC.2 T hTC)).1) v

open scoped Classical in
/-- The pairing of a left Perron vector of a critical class that finishes surely with the charge
forcing of the conditioned system, written with the rows and the mean matrix of the law. Here `Q` is
a proper law. -/
theorem dotProduct_chargeForcing_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    {u v : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C u v) (γ : G.ProdFun)
    (c : V × ZMod 1 → ℝ) :
    ((fun x : V × ZMod 1 => u x.1) ⬝ᵥ chargeForcing (G.conditionedSystem Q hQ) (Prod.fst ⁻¹' C)
      (fun x => G.chargeSource Q γ x.1) c) =
      ∑ T, u T * ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * γ T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * c (S, 0) else 0) := by
  have hP := isProbabilistic_offspringSystem hQ
  rw [dotProduct, Fintype.sum_prod_zmod_one]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T ∈ C
  · have hqT := hC.2 T hT
    have hM : ∀ S, (G.conditionedSystem Q hQ).meanMatrix (T, 0) (S, 0) = G.meanMatrix Q T S := fun S
        =>
      MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one hP
        ((congrFun (extinctionProb_offspringSystem hQ) T).trans hqT) S 0 0
    have hd : G.chargeSource Q γ T = ∑ p, Q T p * γ T p := by
      rw [chargeSource, if_neg (by rw [hqT]; exact one_ne_zero)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [extinctionDualRows_eq_of_extinctionVector_eq_one hQ hqT]
    simp only [chargeForcing, Fintype.sum_prod_zmod_one, classHeight_conditionedSystem hQ hC,
      ruleHeight_conditionedSystem hQ, hM, Set.mem_preimage, hd]
  · rw [(huv.2.1 T hT).1, zero_mul, zero_mul]

open scoped Classical in
/-- **The recursion of the charge constant on a critical class that finishes surely**, `C`, with
Perron pair `(u, v)`: for `R ∈ C`, `c(R) = v_R √(u · f / B_C)` with
`f_T = [k(C) = 1] Σ_p Q(p|T) γ(p) + Σ_{S ∉ C, h(S) = k(C) − 1} M_Q(T, S) c(S)`, `k(C)` the height of
`C` and `B_C` its class constant. Here `Q` is a proper law and `γ` a nonnegative charge. -/
theorem chargeConstant_eq_of_mem_isFinishingCriticalClass {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {C : Set V} (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) {R : V} (hR : R ∈ C) :
    G.chargeConstant Q hQ γ R = v R * √((∑ T, u T *
      ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * γ T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * G.chargeConstant Q hQ γ S else 0)) /
            classConstant (G.offspringSystem Q hQ.1) u v) := by
  obtain ⟨u', v', hfam, hu, hv⟩ := exists_isPerronFamily_conditionedSystem hQ hC huv
  have h := (MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ)
      hfam
    fun x => chargeSource_nonneg hQ hγ x.1).on_class _ ((isCriticalClass_conditionedSystem_iff hQ).2
        hC)
      (R, 0) hR
  rw [hu, hv, classConstant_conditionedSystem hQ hC huv, dotProduct_chargeForcing_conditionedSystem
      hQ hC huv] at h
  exact h

open scoped Classical in
/-- **The recursion of the solved-charge amplitude on a critical class that finishes surely**, `C`,
with Perron pair `(u, v)`: for `R ∈ C`, `β_R = v_R (u · g) / (2 (u · c^ζ) B_C)` with
`g_T = [k(C) = 1] Σ_p Q(p|T) η(p) + Σ_{S ∉ C, h(S) = k(C) − 1} M_Q(T, S) β_S`, `k(C)` the height of
`C`, `B_C` its class constant and `c^ζ` the charge constant of the charge that tilts. The quotient
is `0` where its denominator is. Here `Q` is a proper law and the charges `ζ` and `η` are
nonnegative. -/
theorem solvedChargeAmplitude_eq_of_mem_isFinishingCriticalClass {ζ η : G.ProdFun}
    (hζ : ∀ R p, 0 ≤ ζ R p) (hη : ∀ R p, 0 ≤ η R p) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) {R : V} (hR : R ∈ C) :
    G.solvedChargeAmplitude Q hQ ζ η R = v R * ((∑ T, u T *
      ((if classHeight (G.meanMatrix Q) C = 1 then ∑ p, Q T p * η T p else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * G.solvedChargeAmplitude Q hQ ζ η S else 0)) /
            (2 * (∑ T, u T * G.chargeConstant Q hQ ζ T) *
              classConstant (G.offspringSystem Q hQ.1) u v)) := by
  obtain ⟨u', v', hfam, hu, hv⟩ := exists_isPerronFamily_conditionedSystem hQ hC huv
  have hF := leastSolution_conditionedSystem hQ
  have h := (MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude hF hfam
    (MonotonePolySystem.chargeConstant_nonneg hF fun x => chargeSource_nonneg hQ hζ x.1)
    fun x => chargeSource_nonneg hQ hη x.1).on_class _ ((isCriticalClass_conditionedSystem_iff hQ).2
        hC)
      (R, 0) hR
  rw [hu, hv, classConstant_conditionedSystem hQ hC huv, dotProduct_chargeForcing_conditionedSystem
      hQ hC huv] at h
  refine h.trans ?_
  have h2 : ((fun x : V × ZMod 1 => u x.1) ⬝ᵥ (G.conditionedSystem Q hQ).chargeConstant
      fun x => G.chargeSource Q ζ x.1) = ∑ T, u T * G.chargeConstant Q hQ ζ T :=
    Fintype.sum_prod_zmod_one _
  rw [h2]
  rfl

/-- **The recursion of the charge constant off the critical classes that finish surely**, at a rule
that may finish: `c(R) = [h(R) = 0] d_R + Σ_{h(S) = h(R)} M̂(R, S) c(S)`. Here `Q` is a proper law,
`γ` a nonnegative charge, `h` the critical height, `d_R = Σ_p Q̂(p|R) γ(p)` the charge source and
`Q̂`, `M̂` the rows conditioned on finishing and their mean matrix. -/
theorem chargeConstant_eq_of_forall_notMem {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (hRC : ∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) :
    G.chargeConstant Q hQ γ R =
      (if G.criticalHeight Q R = 0 then ∑ p, G.extinctionDualRows Q R p * γ R p else 0) +
        ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
          G.meanMatrix (G.extinctionDualRows Q) R S * G.chargeConstant Q hQ γ S else 0 := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have h := (MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ)
      huv
    fun x => chargeSource_nonneg hQ hγ x.1).off_class (R, 0) fun E hE => by
      obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      exact hRC C ((isCriticalClass_conditionedSystem_iff hQ).1 hE)
  simp only [Fintype.sum_prod_zmod_one, ruleHeight_conditionedSystem hQ,
      meanMatrix_conditionedSystem_eq hQ
      hR,
    chargeSource, if_neg hR.ne'] at h
  exact h

/-- **The recursion of the solved-charge amplitude off the critical classes that finish surely**, at
a rule that may finish: `β_R = [h(R) = 0] d_R + Σ_{h(S) = h(R)} M̂(R, S) β_S`. Here `Q` is a proper
law, `ζ` and `η` are nonnegative charges, `h` is the critical height, `d_R = Σ_p Q̂(p|R) η(p)` the
charge source and `Q̂`, `M̂` the rows conditioned on finishing and their mean matrix. -/
theorem solvedChargeAmplitude_eq_of_forall_notMem {ζ η : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p)
    (hη : ∀ R p, 0 ≤ η R p) {R : V} (hR : 0 < G.extinctionVector Q R)
    (hRC : ∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) :
    G.solvedChargeAmplitude Q hQ ζ η R =
      (if G.criticalHeight Q R = 0 then ∑ p, G.extinctionDualRows Q R p * η R p else 0) +
        ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
          G.meanMatrix (G.extinctionDualRows Q) R S * G.solvedChargeAmplitude Q hQ ζ η S
            else 0 := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hF := leastSolution_conditionedSystem hQ
  have h := (MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude hF huv
    (MonotonePolySystem.chargeConstant_nonneg hF fun x => chargeSource_nonneg hQ hζ x.1)
    fun x => chargeSource_nonneg hQ hη x.1).off_class (R, 0) fun E hE => by
      obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      exact hRC C ((isCriticalClass_conditionedSystem_iff hQ).1 hE)
  simp only [Fintype.sum_prod_zmod_one, ruleHeight_conditionedSystem hQ,
      meanMatrix_conditionedSystem_eq hQ
      hR,
    chargeSource, if_neg hR.ne'] at h
  exact h

end PricedGrammars.Skeleton
