/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.TwoExponentsHeightsWitness
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.ResidueSizeConstants
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Witness.TwoExponentsResidueHeightsWitness

/-!
# A witness: two exponents at one rule

On the skeleton `S → A | W`, `W → C`, `A → AA | BB`, `B → BB | b`, `C → CC | c`, at the uniform law,
the derivations from `S` of even size pass through the critical classes `{A}` and `{B}`, the first
reaching the second, and those of odd size pass through the critical class `{C}` alone. So the
probability of `n` nodes from `S` decays like `n^{−5/4}` along the even `n` and like `n^{−3/2}`
along the odd `n`: the exponent of the size law depends on the rule and the residue of the size, not
on the rule alone. No single constant and power serve all sizes; the statement for all `n` needs
size period one at the critical classes of greatest height, and here `{A}` has size period two.

## Main results

* `PricedGrammars.TwoExponentsWitness.isEquivalent_start_even` —
  `Q_S(|τ| = n) ~ 2^{3/4} / (4 Γ(3/4)) · n^{−5/4}` over the even `n`.
* `PricedGrammars.TwoExponentsWitness.isEquivalent_start_odd` —
  `Q_S(|τ| = n) ~ 1 / √(2π) · n^{−3/2}` over the odd `n`.
* `PricedGrammars.TwoExponentsWitness.tendsto_tail_start` —
  `n^{1/4} Q_S(|τ| > n) → 2^{−1/4} / Γ(3/4)`.
* `PricedGrammars.TwoExponentsWitness.sizeConstant_start`,
  `PricedGrammars.TwoExponentsWitness.residueSizeConstant_start_zero`,
  `PricedGrammars.TwoExponentsWitness.residueSizeConstant_start_one` — the size constants
  `c_S = c_{S,0} = 2^{−1/4}` and `c_{S,1} = √2 / 2`.

## Modeling decisions

* The skeleton and its law are `PricedGrammars.TwoExponentsWitness.fork` and
  `PricedGrammars.TwoExponentsWitness.uniformLaw` of
  `PricedGrammars.Witness.TwoExponentsHeightsWitness`; the rules `S, W, A, B, C` are
  `0, 1, 2, 3, 4`.
* The even `n` are `l ↦ 2 * l`, the odd `n` are `l ↦ 1 + 2 * l`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

* This module is a witness: one hand-built skeleton with one law read on it. Nothing here is a
  result about every grammar.

## Tags

witness, critical class, critical height, residue class, size law
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.TwoExponentsWitness

open Skeleton

/-! ### The size constants -/

/-- The unit vector at `R` is a left and a right Perron vector of the class `{R}`, for `R` one of
`A, B, C`, under the uniform law on `fork`. -/
theorem isClassPerronPair_single {R : Fin 5} (hR : R = 2 ∨ R = 3 ∨ R = 4) :
    IsClassPerronPair (fork.meanMatrix uniformLaw) {R} (Pi.single R 1) (Pi.single R 1) := by
  have hd : fork.meanMatrix uniformLaw R R = 1 := by
    rw [meanMatrix_uniformLaw]
    rcases hR with rfl | rfl | rfl <;> simp
  refine ⟨fun S hS => ?_, fun S hS => ?_, ?_, ?_, by simp⟩
  · obtain rfl := Set.mem_singleton_iff.1 hS
    simp
  · simp [Pi.single_eq_of_ne (show S ≠ R from hS)]
  · funext S
    rw [Matrix.single_one_vecMul, Matrix.row_apply]
    by_cases hS : S = R
    · subst hS
      rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S), hd,
        Pi.single_eq_same]
    · rw [Matrix.blockOn_of_notMem_right (show S ∉ ({R} : Set (Fin 5)) from hS),
        Pi.single_eq_of_ne hS]
  · funext S
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hS : S = R
    · subst hS
      rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S), hd,
        Pi.single_eq_same]
    · rw [Matrix.blockOn_of_notMem_left (show S ∉ ({R} : Set (Fin 5)) from hS),
        Pi.single_eq_of_ne hS]

/-- The class constant of `{A}`, `{B}` and `{C}` at the unit vectors is `1/2`, under the uniform law
on `fork`. -/
theorem classConstant_single {R : Fin 5} (hR : R = 2 ∨ R = 3 ∨ R = 4) :
    classConstant (fork.offspringSystem uniformLaw isProperLaw_uniformLaw.1) (Pi.single R 1)
      (Pi.single R 1) = 1 / 2 := by
  have h2 : ∀ f : Fin 2 → ℝ, ∑ p, f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [classConstant, single_one_dotProduct, MonotonePolySystem.hessianOne]
  rcases hR with rfl | rfl | rfl <;>
  · refine congrArg (· / 2) ((h2 _).trans ?_)
    simp [offspringSystem, fork, uniformLaw, Pi.single_apply]
    norm_num

/-- The size constant at `A`, `B` and `C` is `√(2 f)`, `f` the forcing of the class at its one rule,
under the uniform law on `fork`.
-/
theorem sizeConstant_eq_sqrt {R : Fin 5} (hR : R = 2 ∨ R = 3 ∨ R = 4) :
    fork.sizeConstant uniformLaw isProperLaw_uniformLaw R =
      √(((if classHeight (fork.meanMatrix uniformLaw) {R} = 1 then 1 else 0) +
        ∑ S, if S ≠ R ∧ fork.criticalHeight uniformLaw S + 1 =
            classHeight (fork.meanMatrix uniformLaw) {R} then
          fork.meanMatrix uniformLaw R S *
            fork.sizeConstant uniformLaw isProperLaw_uniformLaw S
          else 0) * 2) := by
  have hC : fork.IsFinishingCriticalClass uniformLaw {R} :=
    ⟨isCriticalClass_singleton hR, fun S _ => extinctionVector_uniformLaw S⟩
  rw [sizeConstant_eq_of_mem_isFinishingCriticalClass isProperLaw_uniformLaw hC
    (isClassPerronPair_single hR) rfl, classConstant_single hR, Pi.single_eq_same, one_mul]
  refine congrArg _ ?_
  rw [Finset.sum_eq_single R (fun S _ hS => by rw [Pi.single_eq_of_ne hS, zero_mul])
    (fun h => absurd (Finset.mem_univ R) h), Pi.single_eq_same, one_mul, div_div_eq_mul_div,
    div_one]
  simp only [Set.mem_singleton_iff, ne_eq]

/-- The size constant at `B` and at `C` in `fork` at the uniform law is `√2`. -/
theorem sizeConstant_of_eq_three_or_eq_four {R : Fin 5} (hR : R = 3 ∨ R = 4) :
    fork.sizeConstant uniformLaw isProperLaw_uniformLaw R = √2 := by
  have h : ∀ S, ¬ fork.criticalHeight uniformLaw S + 1 = 1 := fun S => by
    rw [criticalHeight_uniformLaw]
    split_ifs <;> omega
  rw [sizeConstant_eq_sqrt (Or.inr hR), classHeight_of_eq_three_or_eq_four hR]
  simp only [h, and_false, if_false, Finset.sum_const_zero, if_true, add_zero, one_mul]

/-- The size constant at `A` in `fork` at the uniform law is `2^{3/4}`. -/
theorem sizeConstant_two :
    fork.sizeConstant uniformLaw isProperLaw_uniformLaw 2 = (2 : ℝ) ^ (3 / 4 : ℝ) := by
  have h : ∑ S : Fin 5, (if S ≠ 2 ∧ fork.criticalHeight uniformLaw S + 1 = 2 then
      fork.meanMatrix uniformLaw 2 S * fork.sizeConstant uniformLaw isProperLaw_uniformLaw S
      else 0) = √2 := by
    rw [Finset.sum_eq_single 3 (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ _) h),
      sizeConstant_of_eq_three_or_eq_four (Or.inl rfl), criticalHeight_uniformLaw,
        meanMatrix_uniformLaw]
    · simp
    · split_ifs with h
      · have h0 : fork.meanMatrix uniformLaw 2 S = 0 := by
          refine le_antisymm (not_lt.1 fun h1 => ?_) (meanMatrix_uniformLaw_nonneg 2 S)
          have h2 : S = 2 ∨ S = 3 := by simpa using of_meanMatrix_uniformLaw_pos h1
          exact h2.elim h.1 hS
        rw [h0, zero_mul]
      · rfl
  rw [sizeConstant_eq_sqrt (Or.inl rfl), classHeight_two, h, if_neg (by norm_num), zero_add,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add_one two_ne_zero,
    ← Real.rpow_mul two_pos.le]
  norm_num

/-- At `S` and at `W`, the rules in no critical class, the size constant is the sum of the size
constants of the rules of the same critical height, each times its entry of the mean matrix, in
`fork` at the uniform law. -/
theorem sizeConstant_eq_sum {R : Fin 5} (hR : R = 0 ∨ R = 1) :
    fork.sizeConstant uniformLaw isProperLaw_uniformLaw R =
      ∑ S, if fork.criticalHeight uniformLaw S = fork.criticalHeight uniformLaw R then
        fork.meanMatrix uniformLaw R S * fork.sizeConstant uniformLaw isProperLaw_uniformLaw S
        else 0 := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily meanMatrix_uniformLaw_nonneg
  have h := (isSizeConstant_sizeConstant isProperLaw_uniformLaw extinctionVector_uniformLaw
    huv).off_class R
  simp only [meanMatrix_offspringSystem,
    ← criticalHeight_eq_ruleHeight isProperLaw_uniformLaw extinctionVector_uniformLaw] at h
  refine h ?_ fun C hC hRC => ?_
  · rw [criticalHeight_uniformLaw]
    split_ifs <;> omega
  · rcases eq_singleton_of_isCriticalClass hC with rfl | rfl | rfl <;>
      rcases hR with rfl | rfl <;> simp at hRC

/-- The size constant at `W` in `fork` at the uniform law is `√2`. -/
theorem sizeConstant_one : fork.sizeConstant uniformLaw isProperLaw_uniformLaw 1 = √2 := by
  rw [sizeConstant_eq_sum (Or.inr rfl), Fin.sum_univ_five, meanMatrix_uniformLaw]
  simp [criticalHeight_uniformLaw, sizeConstant_of_eq_three_or_eq_four]

/-- The size constant of `S` in `fork` at the uniform law is `2^{−1/4}`, its size constant at the
residue `0` modulo `2` (`residueSizeConstant_start_zero`): only the residue of greatest critical
height enters it. -/
theorem sizeConstant_start :
    fork.sizeConstant uniformLaw isProperLaw_uniformLaw 0 = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [sizeConstant_eq_sum (Or.inl rfl), Fin.sum_univ_five, meanMatrix_uniformLaw]
  have h : (2 : ℝ) ^ (3 / 4 : ℝ) = 2 * 2 ^ (-(1 / 4 : ℝ)) := by
    rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  simp [criticalHeight_uniformLaw, sizeConstant_two, h]

/-- The size constant of `S` at the residue `0` modulo `2` is `½ · 2^{3/4} = 2^{−1/4}`, in `fork` at
the uniform law. -/
theorem residueSizeConstant_start_zero :
    fork.residueSizeConstant uniformLaw isProperLaw_uniformLaw 2 0 0 =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h := sum_residueSizeConstant isProperLaw_uniformLaw isSizePeriodMultiple_two 0
  rwa [show (Finset.univ.filter fun j : ZMod 2 => fork.criticalHeightAt uniformLaw 2 0 j =
    fork.criticalHeight uniformLaw 0) = {0} from ?_, Finset.sum_singleton, sizeConstant_start] at h
  refine Finset.eq_singleton_iff_unique_mem.2
    ⟨by simp [criticalHeight_start, criticalHeightAt_start_zero],
    fun j hj => ?_⟩
  rcases eq_zero_or_eq_one_of_zmod_two j with rfl | rfl
  · rfl
  · simp [criticalHeight_start, criticalHeightAt_start_one] at hj

/-- The size constant of `W` at the residue `0` modulo `2` in `fork` at the uniform law is `√2`. -/
theorem residueSizeConstant_one_zero :
    fork.residueSizeConstant uniformLaw isProperLaw_uniformLaw 2 1 0 = √2 := by
  have h1 : fork.criticalHeightAt uniformLaw 2 1 1 = 0 :=
    criticalHeightAt_eq_zero (R := 1) one_ne_zero
  have hh : fork.criticalHeight uniformLaw 1 = 1 := by rw [criticalHeight_uniformLaw]; rfl
  have h0 := criticalHeightAt_one_zero
  have h := sum_residueSizeConstant isProperLaw_uniformLaw isSizePeriodMultiple_two 1
  rwa [show (Finset.univ.filter fun j : ZMod 2 => fork.criticalHeightAt uniformLaw 2 1 j =
    fork.criticalHeight uniformLaw 1) = {0} from ?_, Finset.sum_singleton, sizeConstant_one] at h
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hh, h0], fun j hj => ?_⟩
  rcases eq_zero_or_eq_one_of_zmod_two j with rfl | rfl
  · rfl
  · simp [hh, h1] at hj

/-- In the residue copy modulo `2` of `fork` at the uniform law the pair of `S` and the even sizes
does not refer to the pair of `W` and the even sizes. -/
theorem meanMatrix_residueCopy_start_zero :
    ((fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueCopy 2).meanMatrix
      ((0, 0), 0)
      ((1, 0), 0) = 0 := by
  have hF := leastSolution_conditionedSystem isProperLaw_uniformLaw
  have hP := MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one _ hF
  refine le_antisymm (not_lt.1 fun h => ?_) (MonotonePolySystem.meanMatrix_nonneg _ _ _)
  have hr := reachable_of_apply_pos h
  obtain ⟨h0, h1⟩ := MonotonePolySystem.residueMass_pos_of_reachable 2 hr
  obtain ⟨t, ht, h2⟩ := (MonotonePolySystem.reachable_residueCopy_iff hF 2 h0 h1).1 hr
  obtain ⟨n, hn, hn0⟩ := (MonotonePolySystem.residueMass_pos_iff hP).1 h1
  have h3 := (passesThrough_conditionedSystem_iff isProperLaw_uniformLaw (R := 0)
    (by rw [extinctionVector_uniformLaw]; exact one_pos) 0 {1} (n := t + n)).1
    ⟨(1, 0), rfl, t, ht.isContextSize, n, hn, rfl⟩
  have h4 : (t + n) % 2 = 1 := by simpa using of_mem_sizesThrough_start h3
  have h5 := (ZMod.natCast_eq_one_iff_odd).2 (Nat.odd_iff.2 h4)
  rw [Nat.cast_add, hn0, ← h2] at h5
  exact absurd h5 (by decide)

/-- Every rule finishes with probability one, so the conditioned system has the mean matrix of the
law, here the uniform law on `fork`. -/
theorem meanMatrix_conditionedSystem_uniformLaw (R S : Fin 5) (i i' : ZMod 1) :
    (fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).meanMatrix (R, i) (S, i') =
      fork.meanMatrix uniformLaw R S :=
  MonotonePolySystem.meanMatrix_residueCopy_one_of_eq_one
    (isProbabilistic_offspringSystem isProperLaw_uniformLaw)
    ((congrFun (extinctionProb_offspringSystem isProperLaw_uniformLaw) R).trans
      (extinctionVector_uniformLaw R)) S i i'

/-- The height of a pair of the residue copy modulo `2` of `fork` at the uniform law is the critical
height of the rule at the residue. -/
theorem ruleHeight_residueCopy_uniformLaw (R : Fin 5) (i : ZMod 1) (j : ZMod 2) :
    ruleHeight ((fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueCopy 2).meanMatrix
      ((R, i), j) = fork.criticalHeightAt uniformLaw 2 R j :=
  (MonotonePolySystem.ruleHeight_residueCopy_eq_criticalHeightAt
    (leastSolution_conditionedSystem isProperLaw_uniformLaw)
    ((isSizePeriodMultiple_conditionedSystem_iff isProperLaw_uniformLaw).2
      isSizePeriodMultiple_two) (R, i) j).trans
    (criticalHeightAt_conditionedSystem isProperLaw_uniformLaw R i 2 j)

/-- In `fork` at the uniform law the mass of `S` on the odd sizes times its reference to `W` on the
even sizes is half the mass of `W` there. -/
theorem residueMass_mul_meanMatrix_start_one :
    (fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueMass 2 (0, 0) 1 *
      ((fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueCopy 2).meanMatrix
        ((0, 0), 1) ((1, 0), 0) =
      1 / 2 *
        (fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueMass 2 (1, 0) 0 := by
  have h0 := meanMatrix_residueCopy_start_zero
  have hM : (fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).meanMatrix (0, 0) (1, 0) =
    1 / 2 := by
    rw [meanMatrix_conditionedSystem_uniformLaw, meanMatrix_uniformLaw]
    rfl
  have hF := leastSolution_conditionedSystem isProperLaw_uniformLaw
  revert h0 hM hF
  generalize fork.conditionedSystem uniformLaw isProperLaw_uniformLaw = F
  intro h0 hM hF
  rcases (F.residueMass_nonneg 2 (1, 0) 0).eq_or_lt with hW | hW
  · rw [MonotonePolySystem.meanMatrix_residueCopy_eq 2]
    dsimp only
    rw [← hW, mul_zero, zero_div, mul_zero, mul_zero]
  have h2 : ∀ f : ZMod 2 → ℝ, ∑ j, f j = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h := MonotonePolySystem.sum_residueKernel_column 2 hF hW (0, 0)
  rw [Finset.sum_filter, h2, hM, ite_eq_right_iff.2 fun h3 => ?_, zero_add] at h
  · split_ifs at h with h1
    · rw [MonotonePolySystem.residueMass_mul_meanMatrix_residueCopy (x := ((0, 0), 1)) h1, h]
    · norm_num at h
  · have h4 := MonotonePolySystem.residueMass_mul_meanMatrix_residueCopy (x := ((0, 0), 0)) h3
      ((1, 0), 0)
    rw [h0, mul_zero] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_right hW.ne'

/-- In the residue copy modulo `2` of `fork` at the uniform law the pair of `S` and the odd sizes
refers to one pair of height one only, that of `W` and the even sizes. -/
theorem eq_of_meanMatrix_start_one_pos {S : Fin 5} {i : ZMod 1} {j : ZMod 2}
    (h : 0 < ((fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueCopy 2).meanMatrix
      ((0, 0), 1)
      ((S, i), j)) (hj : fork.criticalHeightAt uniformLaw 2 S j = 1) : S = 1 ∧ j = 0 := by
  set F := fork.conditionedSystem uniformLaw isProperLaw_uniformLaw with hFdef
  have hF : F.leastSolution = 1 := leastSolution_conditionedSystem isProperLaw_uniformLaw
  obtain ⟨h0, h1⟩ := MonotonePolySystem.residueMass_pos_of_reachable 2 (reachable_of_apply_pos h)
  have hM : 0 < fork.meanMatrix uniformLaw 0 S := by
    have h2 := mul_pos h0 h
    rw [MonotonePolySystem.residueMass_mul_meanMatrix_residueCopy h0] at h2
    rw [← meanMatrix_conditionedSystem_uniformLaw 0 S 0 i, ← hFdef,
      ← MonotonePolySystem.sum_residueKernel_row 2 hF (0, 0) (S, i) 1]
    exact Finset.sum_pos' (fun _ _ => F.residueKernel_nonneg 2 _ _)
      ⟨j, Finset.mem_univ j, pos_of_mul_pos_left h2 h1.le⟩
  obtain ⟨n, hn, hnj⟩ := (residueMass_conditionedSystem_pos_iff isProperLaw_uniformLaw
    (by rw [extinctionVector_uniformLaw]; exact one_pos) i).1 h1
  have hS : S = 1 ∨ S = 2 := by simpa using of_meanMatrix_uniformLaw_pos hM
  rcases hS with rfl | rfl
  · refine ⟨rfl, (eq_zero_or_eq_one_of_zmod_two j).resolve_right fun h2 => ?_⟩
    exact cast_ne_of_mem_sizeSupport one_ne_zero hn (hnj.trans h2)
  · rcases eq_zero_or_eq_one_of_zmod_two j with h2 | rfl
    · exact absurd (hnj.trans h2) (cast_ne_of_mem_sizeSupport (R := 2) (by decide) hn)
    · have h3 := criticalHeight_eq_max 2
      have h4 : fork.criticalHeightAt uniformLaw 2 2 0 = 0 :=
        criticalHeightAt_eq_zero (R := 2) (by decide)
      rw [criticalHeight_uniformLaw, if_pos (Or.inr rfl), h4, hj] at h3
      omega

/-- The size constant of `S` at the residue `1` modulo `2` in `fork` at the uniform law is `√2 / 2`.
-/
theorem residueSizeConstant_start_one :
    fork.residueSizeConstant uniformLaw isProperLaw_uniformLaw 2 0 1 = √2 / 2 := by
  have hW := residueSizeConstant_one_zero
  rw [Skeleton.residueSizeConstant, MonotonePolySystem.residueSizeConstant] at hW ⊢
  have hm := residueMass_mul_meanMatrix_start_one
  have hF := leastSolution_conditionedSystem isProperLaw_uniformLaw
  have hD := (isSizePeriodMultiple_conditionedSystem_iff isProperLaw_uniformLaw).2
    isSizePeriodMultiple_two
  have hh := ruleHeight_residueCopy_uniformLaw
  have hN := fun S i j => eq_of_meanMatrix_start_one_pos (S := S) (i := i) (j := j)
  have hcl : ∀ E, IsCriticalClass
    ((fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).residueCopy
      2).meanMatrix E → ((0, 0), 1) ∉ E := fun E hE h0 => by
    have h1 := (MonotonePolySystem.isCriticalClass_image_fst hF hD hE).1
    obtain ⟨C, hC⟩ := Set.exists_eq_preimage_fst_zmod_one (Prod.fst '' E)
    have h2 : (0 : Fin 5) ∈ C := by
      have h3 : ((0, 0) : Fin 5 × ZMod 1) ∈ Prod.fst ⁻¹' C := hC ▸ ⟨_, h0, rfl⟩
      exact h3
    rw [hC, isCriticalClass_conditionedSystem_iff isProperLaw_uniformLaw,
      isFinishingCriticalClass_uniformLaw_iff] at h1
    rcases h1 with rfl | rfl | rfl <;> simp at h2
  obtain ⟨u, v, huv⟩ :=
    exists_isPerronFamily
      (fork.conditionedSystem uniformLaw isProperLaw_uniformLaw).meanMatrix_nonneg
  have h := (MonotonePolySystem.isSizeConstant_residueCopy hF hD huv).off_class ((0, 0), 1)
    (by rw [hh, criticalHeightAt_start_one]) hcl
  rw [Finset.sum_eq_single ((1, 0), 0) (fun y _ hy => ?_)
    (fun h => absurd (Finset.mem_univ _) h), if_pos ?_] at h
  · rw [h, ← mul_assoc, hm, mul_assoc, hW]
    ring
  · rw [hh, hh, criticalHeightAt_start_one, criticalHeightAt_one_zero]
  · obtain ⟨⟨S, i⟩, j⟩ := y
    split_ifs with h1
    · rw [hh, hh, criticalHeightAt_start_one] at h1
      rcases (MonotonePolySystem.meanMatrix_nonneg _ ((0, 0), 1) ((S, i), j)).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul]
      · obtain ⟨rfl, rfl⟩ := hN S i j h2 h1
        exact absurd (by rw [Subsingleton.elim i 0]) hy
    · rfl

/-- **Over the even sizes the exponent is `5/4`**: `Q_S(|τ| = n) ~ 2^{3/4} / (4 Γ(3/4)) · n^{−5/4}`
along the even `n`, `Q` the uniform law on `fork`. -/
theorem isEquivalent_start_even :
    IsEquivalent atTop (fun l : ℕ => (fork.strataSum uniformLaw 0 (2 * l) 1).toReal)
      (fun l : ℕ => (2 : ℝ) ^ (3 / 4 : ℝ) / (4 * Real.Gamma (3 / 4)) *
        ((2 * l : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have h := isEquivalent_toReal_strataSum_residue isProperLaw_uniformLaw isSizePeriodMultiple_two
    (R := 0) (j := 0) (by rw [criticalHeightAt_start_zero]; exact one_le_two)
  rw [criticalHeightAt_start_zero, residueSizeConstant_start_zero, extinctionVector_uniformLaw] at h
  simp only [ZMod.val_zero, zero_add] at h
  refine h.congr_right (.of_forall fun l => ?_)
  rw [show -(1 + ((2 : ℝ) ^ 2)⁻¹) = -(5 / 4 : ℝ) by norm_num,
    show (1 : ℝ) - (2 ^ 2)⁻¹ = 3 / 4 by norm_num,
    show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  push_cast
  ring

/-- **Over the odd sizes the exponent is `3/2`**: `Q_S(|τ| = n) ~ 1 / √(2π) · n^{−3/2}` along the
odd `n`, `Q` the uniform law on `fork`. -/
theorem isEquivalent_start_odd :
    IsEquivalent atTop (fun l : ℕ => (fork.strataSum uniformLaw 0 (1 + 2 * l) 1).toReal)
      (fun l : ℕ => 1 / √(2 * Real.pi) * ((1 + 2 * l : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h := isEquivalent_toReal_strataSum_residue_of_criticalHeightAt_eq_one isProperLaw_uniformLaw
    isSizePeriodMultiple_two criticalHeightAt_start_one
  rw [residueSizeConstant_start_one, extinctionVector_uniformLaw,
    show (1 : ZMod 2).val = 1 from rfl] at h
  refine h.congr_right (.of_forall fun l => ?_)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have h3 : √2 ≠ 0 := by positivity
  have h4 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h5 : (1 : ℝ) * ((2 : ℕ) : ℝ) * (√2 / 2) / (2 * √Real.pi) = 1 / √(2 * Real.pi) := by
    rw [Real.sqrt_mul two_pos.le]
    push_cast
    field_simp
    linarith
  exact congrArg (· * ((1 + 2 * l : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) h5

/-- **The tail sees the even sizes only**: `n^{1/4} Q_S(|τ| > n) → 2^{−1/4} / Γ(3/4)`, `Q` the
uniform law on `fork`. -/
theorem tendsto_tail_start :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) *
      (∑' τ : fork.Derivation 0, if n < DerivationLaw.nodeCount τ then
        ENNReal.ofReal (τ.prob uniformLaw) else 0).toReal) atTop
      (𝓝 ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4))) := by
  have h := tendsto_rpow_mul_tail_nodeCount isProperLaw_uniformLaw (R := 0)
    (by rw [criticalHeight_start]; exact one_le_two)
  rw [criticalHeight_start, sizeConstant_start, extinctionVector_uniformLaw, one_mul,
    show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  exact h

end PricedGrammars.TwoExponentsWitness
