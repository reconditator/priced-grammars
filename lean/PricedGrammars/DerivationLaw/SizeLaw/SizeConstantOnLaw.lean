/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The recursion of the size constant on the law itself

The size constant `c_R` of a proper law `Q` solves a recursion on the conditioned system of `Q`.
Written for the products `γ_R = q_R c_R`, `q` the finishing probabilities, the recursion reads on
`Q` itself: the reference `R → S` carries the number
`J(R, S) = Σ_p Q(p | R) Σ_{z : S_z = S} Π_{z' ≠ z} q`, the derivative of the offspring system at
`q`. Among the vectors that are `0` at the rules that never finish, `γ` is its only solution.

## Main definitions

* `PricedGrammars.Skeleton.SolvesSizeRecursion` — a vector solves the recursion on the law.

## Main results

All at a proper law `Q`, with `γ_R = q_R c_R`; the recursion is taken at a family of Perron pairs of
the critical classes that finish surely.

* `PricedGrammars.Skeleton.exists_solvesSizeRecursion`,
  `PricedGrammars.Skeleton.solvesSizeRecursion_iff` — among the vectors that are `0` where `q_R = 0`
  the recursion on the law has exactly one solution, `γ`, and it is positive where `q_R > 0`.
* `PricedGrammars.Skeleton.solvesSizeRecursion_iff_of_forall_extinctionVector_pos` — where every
  rule finishes with positive probability the recursion has exactly one solution.
* `PricedGrammars.Skeleton.solvesSizeRecursion_smul_iff` — the recursion does not depend on the
  normalisation of the Perron pairs.
* `PricedGrammars.Skeleton.sizeConstant_eq_of_mem_isFinishingCriticalClass` — `c_R` on a critical
  class that finishes surely.
* `PricedGrammars.Skeleton.extinctionVector_mul_sizeConstant_of_criticalHeight_eq_zero`,
  `PricedGrammars.Skeleton.extinctionVector_mul_sizeConstant_of_forall_notMem` — the recursion at
  critical height zero, and at positive critical height outside those classes.
* `PricedGrammars.Skeleton.extinctionVector_mul_meanMatrix_conditionedSystem` —
  `q_R M(R, S) = q_S J(R, S)`, `M` the mean matrix of the conditioned system.

## Modeling decisions

* `J` is `(G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q)`.
* The recursion on a critical class is stated with one Perron pair of that class; no pair is asked
  at the critical classes that do not finish surely. The predicate `SolvesSizeRecursion` takes a
  family of pairs; the theorems constrain it at the critical classes that finish surely only.
* The condition `γ_R = 0` where `q_R = 0` is not part of `SolvesSizeRecursion`; it is a hypothesis
  of the statements that need it.

## Scope

* The solution is not computed in closed form.
* The condition `γ_R = 0` where `q_R = 0` cannot be dropped: without it the recursion can have many
  solutions (`PricedGrammars.SizeConstantOnLawWitness.solvesSizeRecursion_loopLaw`).

## Tags

size constant, recursion, finishing probability, offspring system, Jacobian, critical class
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

/-- A sum over the pairs over the one residue modulo `1` is a sum over the rules. -/
theorem _root_.Fintype.sum_prod_zmod_one {V A : Type*} [Fintype V] [AddCommMonoid A]
    (f : V × ZMod 1 → A) : ∑ x, f x = ∑ S, f (S, 0) :=
  (Fintype.sum_prod_type f).trans
    (Finset.sum_congr rfl fun S _ => Fintype.sum_subsingleton (fun i => f (S, i)) 0)

/-- A product over the pairs over the one residue modulo `1` is a product over the rules. -/
theorem _root_.Fintype.prod_prod_zmod_one {V A : Type*} [Fintype V] [CommMonoid A]
    (f : V × ZMod 1 → A) : ∏ x, f x = ∏ S, f (S, 0) :=
  (Fintype.prod_prod_type f).trans
    (Finset.prod_congr rfl fun S _ => Fintype.prod_subsingleton (fun i => f (S, i)) 0)

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- For a probabilistic system the second derivative at `𝟙` at a rule `R` that finishes with
probability `q_R = 1` is unchanged in the residue copy at the modulus `1`. -/
theorem hessianOne_residueCopy_one_of_eq_one (hF : F.IsProbabilistic) {R : V}
    (hR : F.extinctionProb R = 1) (w : V → ℝ) (j : ZMod 1) :
    (F.residueCopy 1).hessianOne (fun x => w x.1) (R, j) = F.hessianOne w R := by
  simp only [hessianOne]
  have hmem : ∀ κ : (F.residueCopy 1).Monomial (R, j), κ ∈ Finset.univ := Finset.mem_univ
  refine (Finset.sum_of_injOn (fun k => some ⟨⟨k, fun _ => 0⟩, Subsingleton.elim _ _⟩)
    (fun k _ k' _ h => congrArg (fun a => a.1.1) (Option.some.inj h))
    (fun _ _ => Finset.mem_coe.2 (hmem _)) (fun κ _ hκ => ?_) fun k _ => ?_).symm
  · rcases κ with _ | ⟨⟨k, α⟩, hα⟩
    · rw [coeff_residueCopy_one_none_of_eq_one hF hR, zero_mul]
    · refine absurd ⟨k, Finset.mem_coe.2 (Finset.mem_univ k), ?_⟩ hκ
      exact congrArg some (Subtype.ext (Sigma.ext rfl
        (heq_of_eq (funext fun _ => Subsingleton.elim _ _))))
  · have he := fun S => exponent_residueCopy_one R k (fun _ => 0) j (Subsingleton.elim _ _) S 0
    simp only [coeff_residueCopy_one_of_eq_one hF hR, Fintype.sum_prod_zmod_one, he]

/-- For a probabilistic system the class constant at a pair `(u, v)` with `u = 0` where `q ≠ 1` is
that of the residue copy at the modulus `1` at the same pair. Here `q_R` is the probability of
finishing at the rule `R`. -/
theorem classConstant_residueCopy_one (hF : F.IsProbabilistic) {u : V → ℝ}
    (hu : ∀ R, F.extinctionProb R ≠ 1 → u R = 0) (v : V → ℝ) :
    classConstant (F.residueCopy 1) (fun x => u x.1) (fun x => v x.1) = classConstant F u v := by
  rw [classConstant, classConstant, dotProduct, dotProduct, Fintype.sum_prod_zmod_one]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun R _ => ?_)
  by_cases hR : F.extinctionProb R = 1
  · rw [hessianOne_residueCopy_one_of_eq_one hF hR]
  · rw [hu R hR, zero_mul, zero_mul]

/-- For a probabilistic system a Perron pair of a class with `q = 1` is one of the class in the
residue copy at the modulus `1`. Here `q_R` is the probability of finishing at the rule `R`. -/
theorem isClassPerronPair_residueCopy_one (hF : F.IsProbabilistic) {C : Set V}
    (hq : ∀ R ∈ C, F.extinctionProb R = 1) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) :
    IsClassPerronPair (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C) (fun x => u x.1)
      (fun x => v x.1) := by
  have hb : ∀ x y : V × ZMod 1, blockOn (F.residueCopy 1).meanMatrix (Prod.fst ⁻¹' C) x y =
      blockOn F.meanMatrix C x.1 y.1 := fun x y => by
    by_cases hx : x.1 ∈ C
    · by_cases hy : y.1 ∈ C
      · rw [blockOn_of_mem hx hy, blockOn_of_mem (show x ∈ Prod.fst ⁻¹' C from hx)
          (show y ∈ Prod.fst ⁻¹' C from hy)]
        exact meanMatrix_residueCopy_one_of_eq_one hF (hq _ hx) _ _ _
      · rw [blockOn_of_notMem_right hy,
          blockOn_of_notMem_right (show y ∉ Prod.fst ⁻¹' C from hy)]
    · rw [blockOn_of_notMem_left hx, blockOn_of_notMem_left (show x ∉ Prod.fst ⁻¹' C from hx)]
  obtain ⟨h1, h2, h3, h4, h5⟩ := huv
  refine ⟨fun x hx => h1 x.1 hx, fun x hx => h2 x.1 hx, funext fun x => ?_, funext fun x => ?_, ?_⟩
  · refine Eq.trans ?_ (congrFun h3 x.1)
    simp only [vecMul, dotProduct, hb, Fintype.sum_prod_zmod_one]
  · refine Eq.trans ?_ (congrFun h4 x.1)
    simp only [mulVec, dotProduct, hb, Fintype.sum_prod_zmod_one]
  · rw [← h5]
    simp only [dotProduct, Fintype.sum_prod_zmod_one]

/-- The product rule `y_S ∂_S Π_T y_T ^ e(T) = e(S) Π_T y_T ^ e(T)` summed over the monomials of
`R`. -/
theorem mul_jacobian_apply [DecidableEq V] (F : MonotonePolySystem V) (y : V → ℝ) (R S : V) :
    y S * F.jacobian y R S =
      ∑ k, F.coeff R k * F.exponent R k S * ∏ T, y T ^ F.exponent R k T := by
  rw [jacobian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
  · simp [h0]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), ← mul_pow_sub_one h0.ne' (y S)]
    ring

end MonotonePolySystem

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  (hQ : G.IsProperLaw Q)

/-- The mean matrix of the conditioned system against the derivative of the offspring system at the
finishing probabilities: `q_R M(R, S) = q_S J(R, S)` at every pair of rules. Here `Q` is a proper
law, `q` its finishing probabilities, `M` the mean matrix of the conditioned system and `J` that
derivative. -/
theorem extinctionVector_mul_meanMatrix_conditionedSystem (R S : V) (j i : ZMod 1) :
    G.extinctionVector Q R * (G.conditionedSystem Q hQ).meanMatrix (R, j) (S, i) =
      G.extinctionVector Q S *
        (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S := by
  rw [← extinctionProb_offspringSystem hQ, MonotonePolySystem.mul_jacobian_apply]
  exact MonotonePolySystem.extinctionProb_mul_meanMatrix_residueCopy_one
    (isProbabilistic_offspringSystem hQ) R S j i

/-- A partial row sum of the conditioned system against its size constant, times the finishing
probability, on the law: `q_R Σ_{P S} M(R, S) c_S = Σ_{P S} J(R, S) γ_S`. Here `Q` is a proper law,
`q` its finishing probabilities, `M` the mean matrix and `c` the size constants of its conditioned
system, `J` the derivative of its offspring system at `q`, and `γ_S = q_S c_S`. -/
theorem extinctionVector_mul_sum_conditionedSystem (R : V) (P : V → Prop) [DecidablePred P] :
    G.extinctionVector Q R * (∑ x : V × ZMod 1, if P x.1 then
        (G.conditionedSystem Q hQ).meanMatrix (R, 0) x * (G.conditionedSystem Q hQ).sizeConstant x
      else 0) =
      ∑ S, if P S then (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S *
        (G.extinctionVector Q S * G.sizeConstant Q hQ S) else 0 := by
  rw [Fintype.sum_prod_zmod_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [← mul_assoc, extinctionVector_mul_meanMatrix_conditionedSystem hQ, sizeConstant]
    ring
  · exact mul_zero _

/-- **The recursion at critical height zero**: if the critical height of `R` is `0` then
`γ_R = q_R + Σ_S J(R, S) γ_S`, the sum over the `S` of critical height zero. Here `Q` is a proper
law, `q` its finishing probabilities, `c` its size constants, `γ_S = q_S c_S` and `J` the derivative
of its offspring system at `q`. -/
theorem extinctionVector_mul_sizeConstant_of_criticalHeight_eq_zero {R : V}
    (hR : G.criticalHeight Q R = 0) :
    G.extinctionVector Q R * G.sizeConstant Q hQ R = G.extinctionVector Q R +
      ∑ S, if G.criticalHeight Q S = 0 then
        (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S *
          (G.extinctionVector Q S * G.sizeConstant Q hQ S) else 0 := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have h := (MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ)
    huv).height_zero (R, 0) ((ruleHeight_conditionedSystem hQ R 0).trans hR)
  rw [sizeConstant, h, mul_add, mul_one]
  refine congrArg (G.extinctionVector Q R + ·) ?_
  simpa only [ruleHeight_conditionedSystem hQ] using
    extinctionVector_mul_sum_conditionedSystem hQ R (G.criticalHeight Q · = 0)

/-- **The recursion at positive critical height outside the critical classes that finish surely**:
if `R` has critical height `k ≥ 1` and lies in no such class then `γ_R = Σ_S J(R, S) γ_S`, the sum
over the `S` of critical height `k`. Here `Q` is a proper law, `q` its finishing probabilities, `c`
its size constants, `γ_S = q_S c_S` and `J` the derivative of its offspring system at `q`. -/
theorem extinctionVector_mul_sizeConstant_of_forall_notMem {R : V} (hR : 1 ≤ G.criticalHeight Q R)
    (hRC : ∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) :
    G.extinctionVector Q R * G.sizeConstant Q hQ R =
      ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
        (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S *
          (G.extinctionVector Q S * G.sizeConstant Q hQ S) else 0 := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have h := (MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ)
    huv).off_class (R, 0) (hR.trans_eq (ruleHeight_conditionedSystem hQ R 0).symm) fun E hE => by
      obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      exact hRC C ((isCriticalClass_conditionedSystem_iff hQ).1 hE)
  rw [sizeConstant, h]
  simpa only [ruleHeight_conditionedSystem hQ] using
    extinctionVector_mul_sum_conditionedSystem hQ R (G.criticalHeight Q · = G.criticalHeight Q R)

open scoped Classical in
/-- The forcing vector of a critical class that finishes surely in the conditioned system, at a rule
that finishes with probability one, read on `M_Q`. Here `Q` is a proper law and `M_Q` its mean
matrix. -/
theorem classForcing_conditionedSystem {C : Set V} (hC : G.IsFinishingCriticalClass Q C) {T : V}
    (hT : G.extinctionVector Q T = 1) :
    classForcing (G.conditionedSystem Q hQ) (Prod.fst ⁻¹' C)
        (G.conditionedSystem Q hQ).sizeConstant (T, 0) =
      (if classHeight (G.meanMatrix Q) C = 1 then 1 else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * G.sizeConstant Q hQ S else 0 := by
  have hM (S : V) : (G.conditionedSystem Q hQ).meanMatrix (T, 0) (S, 0) = G.meanMatrix Q T S :=
    MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one (isProbabilistic_offspringSystem hQ)
      ((congrFun (extinctionProb_offspringSystem hQ) T).trans hT) S 0 0
  simp only [classForcing, Fintype.sum_prod_zmod_one, classHeight_conditionedSystem hQ hC,
    ruleHeight_conditionedSystem hQ, hM, Set.mem_preimage, sizeConstant]

open scoped Classical in
/-- **The recursion on a critical class that finishes surely** `C` of height `k` with Perron pair
`(u, v)`: for `R ∈ C`, where `q_R = 1`, `c_R = v_R √(u · f / B_C)` with
`f_T = [k = 1] + Σ_S M_Q(T, S) c_S`, the sum over the `S ∉ C` of critical height `k − 1`, and `B_C`
the class constant at `(u, v)`. Here `Q` is a proper law, `M_Q` its mean matrix, `q` its finishing
probabilities and `c` its size constants. -/
theorem sizeConstant_eq_of_mem_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) {R : V} (hR : R ∈ C) :
    G.sizeConstant Q hQ R = v R * √((∑ T, u T *
      ((if classHeight (G.meanMatrix Q) C = 1 then 1 else 0) +
        ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
          G.meanMatrix Q T S * G.sizeConstant Q hQ S else 0)) /
            classConstant (G.offspringSystem Q hQ.1) u v) := by
  have hP := isProbabilistic_offspringSystem hQ
  have hq : ∀ T ∈ C, (G.offspringSystem Q hQ.1).extinctionProb T = 1 := fun T hT => by
    rw [extinctionProb_offspringSystem hQ]
    exact hC.2 T hT
  have huv' := MonotonePolySystem.isClassPerronPair_residueCopy_one hP hq huv
  obtain ⟨u₀, v₀, h₀⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hfam : IsPerronFamily (G.conditionedSystem Q hQ).meanMatrix
      (Function.update u₀ (Prod.fst ⁻¹' C) fun x => u x.1)
      (Function.update v₀ (Prod.fst ⁻¹' C) fun x => v x.1) := fun E hE => by
    by_cases h : E = Prod.fst ⁻¹' C
    · subst h
      rw [Function.update_self, Function.update_self]
      exact huv'
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact h₀ E hE
  have h := (MonotonePolySystem.isSizeConstant_sizeConstant (leastSolution_conditionedSystem hQ)
    hfam).on_class _ ((isCriticalClass_conditionedSystem_iff hQ).2 hC) (R, 0) hR
  rw [Function.update_self, Function.update_self] at h
  have hB : classConstant (G.conditionedSystem Q hQ) (fun x => u x.1) (fun x => v x.1) =
      classConstant (G.offspringSystem Q hQ.1) u v :=
    MonotonePolySystem.classConstant_residueCopy_one hP
      (fun T hT => (huv.2.1 T fun hTC => hT (hq T hTC)).1) v
  rw [hB, dotProduct, Fintype.sum_prod_zmod_one] at h
  refine h.trans (congrArg (fun x => v R * √(x / _)) (Finset.sum_congr rfl fun T _ => ?_))
  by_cases hT : T ∈ C
  · rw [classForcing_conditionedSystem hQ hC (hC.2 T hT)]
  · rw [(huv.2.1 T hT).1, zero_mul, zero_mul]

/-! ### The recursion on the law has one solution -/

open scoped Classical in
/-- `γ` **solves the recursion of the size constant on the law** `Q`, a proper law, at the Perron
pairs `(u C, v C)` of the critical classes that finish surely. Let `q` be the finishing
probabilities, `J` the derivative of the offspring system at `q`, `height_cr(R)` the critical height
of a rule and `B_C` the class constant of `C` at its pair. Then
`γ_R = q_R + Σ_{height_cr(S) = 0} J(R, S) γ_S` at critical height zero; `γ_R = v_R √(u · f / B_C)`,
`f_T = [k = 1] + Σ_{S ∉ C, height_cr(S) = k − 1} M_Q(T, S) γ_S`, on such a class `C` of height `k`;
and `γ_R = Σ_{height_cr(S) = height_cr(R)} J(R, S) γ_S` at positive critical height outside these
classes. Here `M_Q` is the mean matrix of `Q`. That the pairs are Perron pairs is not part of the
definition. JUNK VALUE: the class formula gives `0` where `B_C = 0` or the quotient `u · f / B_C` is
negative. -/
structure SolvesSizeRecursion (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (u v : Set V → V → ℝ) (γ : V → ℝ) : Prop where
  /-- At critical height zero. -/
  height_zero : ∀ R, G.criticalHeight Q R = 0 → γ R = G.extinctionVector Q R +
    ∑ S, if G.criticalHeight Q S = 0 then
      (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S * γ S else 0
  /-- On a critical class that finishes surely. -/
  on_class : ∀ C, G.IsFinishingCriticalClass Q C → ∀ R ∈ C, γ R = v C R * √((∑ T, u C T *
    ((if classHeight (G.meanMatrix Q) C = 1 then 1 else 0) +
      ∑ S, if S ∉ C ∧ G.criticalHeight Q S + 1 = classHeight (G.meanMatrix Q) C then
        G.meanMatrix Q T S * γ S else 0)) / classConstant (G.offspringSystem Q hQ.1) (u C) (v C))
  /-- At positive critical height outside those classes. -/
  off_class : ∀ R, 1 ≤ G.criticalHeight Q R → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
    γ R = ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
      (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S * γ S else 0

omit [DecidableEq V] in
include hQ in
/-- At a rule `T` that finishes with probability one every rule it references finishes with
probability one, so the entry `M_Q(T, S)` absorbs the factor `q_S`. Here `Q` is a proper law and
`M_Q` its mean matrix. -/
theorem meanMatrix_mul_extinctionVector_mul {T : V} (hT : G.extinctionVector Q T = 1) (S : V)
    (x : ℝ) : G.meanMatrix Q T S * (G.extinctionVector Q S * x) = G.meanMatrix Q T S * x := by
  rcases (meanMatrix_nonneg_of_isProperLaw hQ T S).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · classical
    rw [extinctionVector_eq_one_of_reachable hQ hT (reachable_of_apply_pos h), one_mul]

/-- **The products `q_R c_R` solve the recursion on the law**, at every family of Perron pairs of
the critical classes that finish surely. Here `Q` is a proper law, `q` its finishing probabilities
and `c` its size constants. -/
theorem solvesSizeRecursion_extinctionVector_mul_sizeConstant {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    G.SolvesSizeRecursion Q hQ u v fun R => G.extinctionVector Q R * G.sizeConstant Q hQ R where
  height_zero _ hR := extinctionVector_mul_sizeConstant_of_criticalHeight_eq_zero hQ hR
  off_class _ hR hRC := extinctionVector_mul_sizeConstant_of_forall_notMem hQ hR hRC
  on_class C hC R hR := by
    classical
    rw [hC.2 R hR, one_mul, sizeConstant_eq_of_mem_isFinishingCriticalClass hQ hC (huv C hC) hR]
    refine congrArg (fun x => v C R * √(x / _)) (Finset.sum_congr rfl fun T _ => ?_)
    by_cases hT : T ∈ C
    · simp only [meanMatrix_mul_extinctionVector_mul hQ (hC.2 T hT)]
    · rw [((huv C hC).2.1 T hT).1, zero_mul, zero_mul]

/-- **The recursion on the law has one solution that vanishes where the law never finishes.** At a
proper law and a family of Perron pairs of the critical classes that finish surely, a vector `γ`
solves the recursion on the law and is `0` at every rule with `q_R = 0` exactly when
`γ_R = q_R c_R` at every rule. -/
theorem solvesSizeRecursion_iff {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {γ : V → ℝ} :
    (G.SolvesSizeRecursion Q hQ u v γ ∧ ∀ R, G.extinctionVector Q R = 0 → γ R = 0) ↔
      ∀ R, γ R = G.extinctionVector Q R * G.sizeConstant Q hQ R := by
  classical
  refine ⟨fun ⟨h, h0⟩ => ?_, fun h => ?_⟩
  swap
  · obtain rfl : γ = fun R => G.extinctionVector Q R * G.sizeConstant Q hQ R := funext h
    exact ⟨solvesSizeRecursion_extinctionVector_mul_sizeConstant hQ huv, fun R hR => by
      simp only [hR, zero_mul]⟩
  -- the solution on the conditioned system that belongs to `γ`
  set K := G.conditionedSystem Q hQ with hK
  set c : V × ZMod 1 → ℝ := fun x => if G.extinctionVector Q x.1 = 0 then 1 else
    γ x.1 / G.extinctionVector Q x.1 with hc
  have hqc : ∀ S j, G.extinctionVector Q S * c (S, j) = γ S := fun S j => by
    by_cases hS : G.extinctionVector Q S = 0
    · rw [hS, zero_mul, h0 S hS]
    · simp only [hc, if_neg hS, mul_div_cancel₀ _ hS]
  have hc1 : ∀ S j, G.extinctionVector Q S = 1 → c (S, j) = γ S := fun S j hS => by
    rw [← hqc S j, hS, one_mul]
  have hrow : ∀ R, G.extinctionVector Q R = 0 → ∀ j x, K.meanMatrix (R, j) x = 0 := fun R hR j x =>
    MonotonePolySystem.meanMatrix_residueCopy_of_residueMass_eq_zero_left 1 (by
      rw [MonotonePolySystem.residueMass_one (isProbabilistic_offspringSystem hQ),
        extinctionProb_offspringSystem hQ, hR]) x
  have hsum : ∀ (R : V) (j : ZMod 1) (P : V → Prop) [DecidablePred P],
      G.extinctionVector Q R * (∑ x : V × ZMod 1, if P x.1 then K.meanMatrix (R, j) x * c x
        else 0) = ∑ S, if P S then (G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) R S *
          γ S else 0 := fun R j P _ => by
    rw [Fintype.sum_prod_zmod_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · rw [← mul_assoc, hK, extinctionVector_mul_meanMatrix_conditionedSystem hQ, ← hqc S 0]
      ring
    · exact mul_zero _
  have hfst : ∀ C : Set V, Prod.fst '' (Prod.fst ⁻¹' C : Set (V × ZMod 1)) = C := fun C =>
    Set.image_preimage_eq C fun R => ⟨(R, 0), rfl⟩
  have hfam : IsPerronFamily K.meanMatrix (fun E x => u (Prod.fst '' E) x.1)
      (fun E x => v (Prod.fst '' E) x.1) := fun E hE => by
    obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
    have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
    simp only [hfst]
    exact MonotonePolySystem.isClassPerronPair_residueCopy_one (isProbabilistic_offspringSystem hQ)
      (fun T hT => by rw [extinctionProb_offspringSystem hQ]; exact hC.2 T hT) (huv C hC)
  have hsol : IsSizeConstant K (fun E x => u (Prod.fst '' E) x.1)
      (fun E x => v (Prod.fst '' E) x.1) c := by
    refine ⟨fun ⟨R, j⟩ hR => ?_, fun E hE ⟨R, j⟩ hR => ?_, fun ⟨R, j⟩ hR hRC => ?_⟩
    · simp only [hK, ruleHeight_conditionedSystem hQ] at hR ⊢
      by_cases hq : G.extinctionVector Q R = 0
      · rw [Finset.sum_eq_zero fun x _ => by rw [← hK, hrow R hq, zero_mul, ite_self]]
        simp only [hc, if_pos hq, add_zero]
      · refine mul_left_cancel₀ hq ?_
        rw [hqc, mul_add, mul_one, ← hK, hsum R j (G.criticalHeight Q · = 0)]
        exact h.height_zero R hR
    · obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
      have hB : classConstant K (fun x => u C x.1) (fun x => v C x.1) =
          classConstant (G.offspringSystem Q hQ.1) (u C) (v C) :=
        MonotonePolySystem.classConstant_residueCopy_one (isProbabilistic_offspringSystem hQ)
          (fun T hT => ((huv C hC).2.1 T fun hTC => hT (by
            rw [extinctionProb_offspringSystem hQ]; exact hC.2 T hTC)).1) _
      simp only [hfst]
      rw [hc1 R j (hC.2 R hR), h.on_class C hC R hR, hB, dotProduct, Fintype.sum_prod_zmod_one]
      refine congrArg (fun x => v C R * √(x / _)) (Finset.sum_congr rfl fun T _ => ?_)
      by_cases hT : T ∈ C
      · refine congrArg (u C T * ·) ?_
        simp only [classForcing, Fintype.sum_prod_zmod_one, hK, classHeight_conditionedSystem hQ hC,
          ruleHeight_conditionedSystem hQ, Set.mem_preimage]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun S _ => ?_)
        have hM : (G.conditionedSystem Q hQ).meanMatrix (T, 0) (S, 0) = G.meanMatrix Q T S :=
          MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one
            (isProbabilistic_offspringSystem hQ)
            ((congrFun (extinctionProb_offspringSystem hQ) T).trans (hC.2 T hT)) S 0 0
        rw [hM, ← hqc S 0, meanMatrix_mul_extinctionVector_mul hQ (hC.2 T hT)]
      · rw [((huv C hC).2.1 T hT).1, zero_mul, zero_mul]
    · simp only [hK, ruleHeight_conditionedSystem hQ] at hR ⊢
      have hq : G.extinctionVector Q R ≠ 0 := fun hq => by
        rw [criticalHeight_eq_zero_of_extinctionVector_eq_zero hQ hq] at hR
        omega
      refine mul_left_cancel₀ hq ?_
      rw [hqc, ← hK, hsum R j (G.criticalHeight Q · = G.criticalHeight Q R)]
      exact h.off_class R hR fun C hC hRC' =>
        hRC _ ((isCriticalClass_conditionedSystem_iff hQ).2 hC) hRC'
  have hcK := hsol.eq_sizeConstant (leastSolution_conditionedSystem hQ) hfam
  intro R
  rw [← hqc R 0, hcK, sizeConstant]

/-- The recursion on the law does not change when each `u C` and each `v C` is multiplied by a
positive number, so any normalisation of the Perron pairs may be used in it. Here `Q` is a proper
law. -/
theorem solvesSizeRecursion_smul_iff {a b : Set V → ℝ} (ha : ∀ C, 0 < a C) (hb : ∀ C, 0 < b C)
    {u v : Set V → V → ℝ} {γ : V → ℝ} :
    G.SolvesSizeRecursion Q hQ (fun C => a C • u C) (fun C => b C • v C) γ ↔
      G.SolvesSizeRecursion Q hQ u v γ := by
  have key : ∀ C R (f : V → ℝ), (b C • v C) R * √((∑ T, (a C • u C) T * f T) /
      classConstant (G.offspringSystem Q hQ.1) (a C • u C) (b C • v C)) =
      v C R * √((∑ T, u C T * f T) / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) :=
    fun C R f => by
      have h0 : ∑ T, (a C • u C) T * f T = a C * ∑ T, u C T * f T := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      have h1 : (∑ T, (a C • u C) T * f T) /
          classConstant (G.offspringSystem Q hQ.1) (a C • u C) (b C • v C) =
          ((∑ T, u C T * f T) / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) /
            b C ^ 2 := by
        rw [h0, classConstant_smul_smul, mul_assoc, mul_div_mul_left _ _ (ha C).ne', div_div,
          mul_comm (b C ^ 2)]
      rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hb C).le, Pi.smul_apply, smul_eq_mul]
      field_simp [(hb C).ne']
  constructor
  · intro h
    exact ⟨h.height_zero, fun C hC R hR => (h.on_class C hC R hR).trans (key C R _), h.off_class⟩
  · intro h
    exact ⟨h.height_zero, fun C hC R hR => (h.on_class C hC R hR).trans (key C R _).symm,
      h.off_class⟩

/-- **Where every rule finishes with positive probability the recursion on the law has one
solution**, `γ_R = q_R c_R`, at every family of Perron pairs of the critical classes that finish
surely. Here `Q` is a proper law, `q` its finishing probabilities and `c` its size constants. -/
theorem solvesSizeRecursion_iff_of_forall_extinctionVector_pos
    (hpos : ∀ R, 0 < G.extinctionVector Q R) {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {γ : V → ℝ} : G.SolvesSizeRecursion Q hQ u v γ ↔
      ∀ R, γ R = G.extinctionVector Q R * G.sizeConstant Q hQ R :=
  ⟨fun h => (solvesSizeRecursion_iff hQ huv).1 ⟨h, fun R hR => absurd hR (hpos R).ne'⟩,
    fun h => ((solvesSizeRecursion_iff hQ huv).2 h).1⟩

/-- **The recursion on the law: existence, uniqueness and positivity.** At a proper law and a family
of Perron pairs of the critical classes that finish surely there is exactly one solution of the
recursion on the law that is `0` at every rule with `q_R = 0`; it is positive at every other rule.
-/
theorem exists_solvesSizeRecursion {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    ∃ γ : V → ℝ, G.SolvesSizeRecursion Q hQ u v γ ∧
      (∀ R, G.extinctionVector Q R = 0 → γ R = 0) ∧ (∀ R, 0 < G.extinctionVector Q R → 0 < γ R) ∧
        ∀ γ' : V → ℝ, G.SolvesSizeRecursion Q hQ u v γ' →
          (∀ R, G.extinctionVector Q R = 0 → γ' R = 0) → γ' = γ := by
  obtain ⟨h1, h2⟩ := (solvesSizeRecursion_iff hQ huv
    (γ := fun R => G.extinctionVector Q R * G.sizeConstant Q hQ R)).2 fun _ => rfl
  exact ⟨_, h1, h2, fun R hR => mul_pos hR (sizeConstant_pos hQ R), fun γ' h h0 =>
    funext ((solvesSizeRecursion_iff hQ huv).1 ⟨h, h0⟩)⟩

end PricedGrammars.Skeleton
