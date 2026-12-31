/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.Pricing.ConditionedImport

/-!
# A law under which some derivations do not finish and the finite ones are deep

The grammar `S → ⟨S⟩⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, with probabilities `2/3`, `1/3`
at `S` and at `B` and `1/2`, `1/2` at `A`. A derivation from `S` or from `B` finishes with
probability `1/2`; one from `A` finishes with probability one, and `{A}` is a critical class. `S`
and `B` each refer to themselves `4/3` times on average. The mass of the finite derivations with a
node at depth `n` is asymptotic to `2 / n` from `S`, which refers to `A`, as it is from `A`; from
`B`, which does not, it is asymptotic to a multiple of `(2/3) ^ n`.

## Main definitions

* `branchOrLeave`, `leaveLaw` — the skeleton and the law.

## Main results

* `extinctionVector_leaveLaw` — the finishing probabilities `1/2`, `1`, `1/2`.
* `isFinishingCriticalClass_leaveLaw_iff` — `{A}` is the one critical class whose rules finish with
  probability one.
* `criticalHeight_leaveLaw` — the critical heights are `1`, `1`, `0`.
* `tendsto_mul_depthMass_leaveLaw` — `n` times the mass tends to `2` at `S` and at `A`.
* `tendsto_root_cond_leaveLaw` — given that the derivation from `S` finishes and is deep, its root
  branches with probability tending to `2/3`; given only that it finishes, the probability is `1/3`.
* `exists_tendsto_depthMass_div_pow_leaveLaw` — at `B` the mass over `(2/3) ^ n` has a positive
  limit.

## Modeling decisions

* The rules are `Fin 3`, `S = 0`, `A = 1`, `B = 2`; production `0` of a rule is the one that
  branches.

## Scope

* One skeleton and one law.

## Tags

witness, supercritical law, finishing probability, critical class, depth tail
-/

@[expose] public section

open Filter PricedGrammars.Skeleton PricedGrammars.DepthTail Matrix
open scoped Topology

namespace PricedGrammars.BranchOrLeaveWitness

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {R : V}

/-! ### A rule that refers to no other rule -/

/-- A rule whose row has no entry off the diagonal reaches no other rule. Here `M` is a nonnegative
matrix. -/
theorem eq_of_reachable (hM : ∀ i j, 0 ≤ M i j) (hR : ∀ T, T ≠ R → M R T = 0) {S : V}
    (h : M.Reachable R S) : S = R :=
  mem_of_reachable_of_closed hM (U := {R}) (fun T hT S hS => by
    rw [Set.mem_singleton_iff.1 hT]
    exact hR S hS) rfl h

/-- A rule that refers to itself once on average, and to no other rule, is a critical class of
height one. Here `M` is a nonnegative matrix. -/
theorem isCriticalClass_and_classHeight_singleton (hM : ∀ i j, 0 ≤ M i j)
    (hR : ∀ T, T ≠ R → M R T = 0) (h1 : M R R = 1) :
    IsCriticalClass M {R} ∧ classHeight M {R} = 1 := by
  have hC : IsCriticalClass M {R} := isCriticalClass_singleton_of_apply_eq_one hM h1
    fun v h _ => eq_of_reachable hM hR h
  refine ⟨hC, ?_⟩
  have h2 := one_le_classHeight hM hC
  by_contra hne
  obtain ⟨C, hC', ⟨hCne, c, hc, c', hc', h⟩, -⟩ :=
    exists_classAbove_of_two_le hM (C := {R}) (by omega)
  rw [Set.mem_singleton_iff.1 hc] at h
  exact hCne (IsClass.eq_of_mem hC.1 hC'.1 rfl (eq_of_reachable hM hR h ▸ hc'))

/-- The matrix cut down to a rule that refers to no other rule is its block on that rule. Here `M`
is a nonnegative matrix. -/
theorem reachedMatrix_eq_blockOn_singleton (hM : ∀ i j, 0 ≤ M i j) (hR : ∀ T, T ≠ R → M R T = 0) :
    reachedMatrix M R = M.blockOn {R} := by
  rw [reachedMatrix_eq_blockOn hM]
  refine congrArg _ (Set.ext fun S => ?_)
  rw [Finset.mem_coe, Matrix.mem_reachFinset, Set.mem_singleton_iff]
  exact ⟨fun h => h.elim Eq.symm fun h => eq_of_reachable hM hR h, fun h => Or.inl h.symm⟩

/-- The own rate of a rule that refers to no other rule is its diagonal entry. Here `M` is a
nonnegative matrix. -/
theorem ownRate_eq_apply_self (hM : ∀ i j, 0 ≤ M i j) (hR : ∀ T, T ≠ R → M R T = 0) :
    ownRate M R = M R R := by
  have : Nonempty V := ⟨R⟩
  rw [ownRate, reachedMatrix_eq_blockOn_singleton hM hR, Matrix.realRadius,
    Matrix.spectralRadius_blockOn_singleton hM, ENNReal.toReal_ofReal (hM R R)]

/-- The own height of a rule that refers to itself and to no other rule is one. Here `M` is a
nonnegative matrix. -/
theorem ownHeight_eq_one (hM : ∀ i j, 0 ≤ M i j) (hR : ∀ T, T ≠ R → M R T = 0)
    (h0 : 0 < M R R) : ownHeight M R = 1 := by
  have hA : ∀ i j, 0 ≤ ((M R R)⁻¹ • M) i j := fun i j =>
    mul_nonneg (inv_nonneg.2 h0.le) (hM i j)
  have h := isCriticalClass_and_classHeight_singleton (M := (M R R)⁻¹ • M) (R := R) hA
    (fun T hT => mul_eq_zero_of_right _ (hR T hT)) (inv_mul_cancel₀ h0.ne')
  rw [ownHeight, ownRate_eq_apply_self hM hR, ruleHeight_eq_classHeight hA h.1 rfl, h.2]

/-- The class of a rule that refers to itself and to no other rule is aperiodic. Here `M` is a
nonnegative matrix. -/
theorem isPeriodMultiple_one_reachedMatrix (hM : ∀ i j, 0 ≤ M i j) (hR : ∀ T, T ≠ R → M R T = 0)
    (h0 : 0 < M R R) : IsPeriodMultiple ((M R R)⁻¹ • reachedMatrix M R) 1 := by
  rw [reachedMatrix_eq_blockOn_singleton hM hR]
  have hA : ∀ i j, 0 ≤ ((M R R)⁻¹ • M.blockOn {R}) i j := fun i j =>
    mul_nonneg (inv_nonneg.2 h0.le) (Matrix.blockOn_nonneg hM _ i j)
  refine isPeriodMultiple_of_loop hA fun C hC c hc => ?_
  have hcR : c = R := by
    by_contra hne
    obtain ⟨k, hk, hpos⟩ := hC.1.connected c hc c hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine hpos.ne' ?_
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun T _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    exact Matrix.blockOn_of_notMem_left (S := {R}) hne
  rw [pow_one, hcR]
  refine mul_pos (inv_pos.2 h0) ?_
  exact h0.trans_eq (Matrix.blockOn_of_mem (S := {R}) rfl rfl).symm

end

/-! ### The grammar -/

/-- **The skeleton** `S → ⟨S⟩⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 3`, with
`S = 0`, `A = 1`, `B = 2`; production `0` of a rule branches. -/
def branchOrLeave : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = 0 then (if S = R then 2 else 0) else if R = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law**: `2/3` on the branching production of `S` and of `B`, `1/2` on that of `A`. -/
noncomputable def leaveLaw : branchOrLeave.ProdFun := fun R (p : Fin 2) =>
  (![![2 / 3, 1 / 2, 2 / 3], ![1 / 3, 1 / 2, 1 / 3]] : Fin 2 → Fin 3 → ℝ) p R

/-- The last entry of a vector over the three rules. -/
theorem vec_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- A sum over the productions of a rule is the sum of its two terms. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 3)
    (f : branchOrLeave.Production R → M) : ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two (f := f)

/-- The probabilities of the branching productions. Here the law is `leaveLaw`. -/
theorem leaveLaw_zero (R : Fin 3) :
    leaveLaw R (0 : Fin 2) = (![2 / 3, 1 / 2, 2 / 3] : Fin 3 → ℝ) R := rfl

/-- The probabilities of the other productions. Here the law is `leaveLaw`. -/
theorem leaveLaw_one (R : Fin 3) :
    leaveLaw R (1 : Fin 2) = (![1 / 3, 1 / 2, 1 / 3] : Fin 3 → ℝ) R := rfl

/-- A branching production refers twice to its own rule. -/
theorem mult_zero (R S : Fin 3) :
    branchOrLeave.mult R (0 : Fin 2) S = if S = R then 2 else 0 := rfl

/-- The other production of `S` refers once to `A`; those of `A` and `B` have no references. -/
theorem mult_one (R S : Fin 3) :
    branchOrLeave.mult R (1 : Fin 2) S = if R = 0 ∧ S = 1 then 1 else 0 := rfl

/-- The law `leaveLaw` is proper. -/
theorem isProperLaw_leaveLaw : branchOrLeave.IsProperLaw leaveLaw := by
  refine ⟨fun R (p : Fin 2) => ?_, fun R => ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
    · rw [leaveLaw_zero]
      fin_cases R <;> norm_num
    · rw [leaveLaw_one]
      fin_cases R <;> norm_num
  · rw [sum_production, leaveLaw_zero, leaveLaw_one]
    fin_cases R <;> norm_num

/-- The offspring map: `(2/3) x_S² + (1/3) x_A` at `S`, `(1/2) x_A² + 1/2` at `A` and
`(2/3) x_B² + 1/3` at `B`. Here the law is `leaveLaw`. -/
theorem sum_leaveLaw_mul_prod (x : Fin 3 → ℝ) (R : Fin 3) :
    ∑ p, leaveLaw R p * ∏ S, x S ^ branchOrLeave.mult R p S =
      ![2 / 3 * x 0 ^ 2 + 1 / 3 * x 1, 1 / 2 * x 1 ^ 2 + 1 / 2, 2 / 3 * x 2 ^ 2 + 1 / 3] R := by
  rw [sum_production]
  simp only [leaveLaw_zero, leaveLaw_one, mult_zero, mult_one, Fin.prod_univ_three]
  fin_cases R <;> simp

/-- **The finishing probabilities** are `1/2`, `1`, `1/2`. Here the law is `leaveLaw`. -/
theorem extinctionVector_leaveLaw :
    branchOrLeave.extinctionVector leaveLaw = ![1 / 2, 1, 1 / 2] := by
  have hle := extinctionVector_le_of_eq_sum (G := branchOrLeave) isProperLaw_leaveLaw.1
    (x := ![1 / 2, 1, 1 / 2]) (fun R => by fin_cases R <;> norm_num) fun R => by
      rw [sum_leaveLaw_mul_prod, vec_two]
      fin_cases R <;> norm_num
  generalize hx : branchOrLeave.extinctionVector leaveLaw = x at hle ⊢
  have h : ∀ R, x R = ![2 / 3 * x 0 ^ 2 + 1 / 3 * x 1, 1 / 2 * x 1 ^ 2 + 1 / 2,
      2 / 3 * x 2 ^ 2 + 1 / 3] R := fun R => by
    rw [← sum_leaveLaw_mul_prod x R, ← hx]
    exact extinctionVector_eq_sum isProperLaw_leaveLaw R
  have h0 : x 0 = 2 / 3 * x 0 ^ 2 + 1 / 3 * x 1 := h 0
  have h1 : x 1 = 1 / 2 * x 1 ^ 2 + 1 / 2 := h 1
  have h2 : x 2 = 2 / 3 * x 2 ^ 2 + 1 / 3 := h 2
  have l0 : x 0 ≤ 1 / 2 := hle 0
  have l2 : x 2 ≤ 1 / 2 := hle 2
  have e1 : x 1 = 1 := by nlinarith [sq_nonneg (x 1 - 1)]
  rw [e1] at h0
  have key : ∀ y : ℝ, y = 2 / 3 * y ^ 2 + 1 / 3 → y ≤ 1 / 2 → y = 1 / 2 := fun y hy hl => by
    have h3 : (y - 1 / 2) * (y - 1) = 0 := by linarith [hy]
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
  have e0 := key (x 0) (by linarith) l0
  have e2 := key (x 2) h2 l2
  ext R
  fin_cases R
  exacts [e0, e1, e2]

/-- The mean matrix: `S` and `B` refer to themselves `4/3` times on average, `A` once. Here the law
is `leaveLaw`. -/
theorem meanMatrix_leaveLaw :
    branchOrLeave.meanMatrix leaveLaw = !![4 / 3, 1 / 3, 0; 0, 1, 0; 0, 0, 4 / 3] := by
  ext R S
  rw [meanMatrix_apply, sum_production, leaveLaw_zero, leaveLaw_one, mult_zero, mult_one]
  fin_cases R <;> fin_cases S <;> norm_num

/-- The rows conditioned on finishing: the root of a finite derivation from `S` or from `B` branches
with probability `1/3`, one from `A` with probability `1/2`. Here the law is `leaveLaw`. -/
theorem extinctionDualRows_leaveLaw (R : Fin 3) :
    branchOrLeave.extinctionDualRows leaveLaw R (0 : Fin 2) =
        (![1 / 3, 1 / 2, 1 / 3] : Fin 3 → ℝ) R ∧
      branchOrLeave.extinctionDualRows leaveLaw R (1 : Fin 2) =
        (![2 / 3, 1 / 2, 2 / 3] : Fin 3 → ℝ) R := by
  refine ⟨(extinctionDualRows_apply _ _ _ _).trans ?_, (extinctionDualRows_apply _ _ _ _).trans ?_⟩
  · simp only [extinctionVector_leaveLaw, Fin.prod_univ_three, leaveLaw_zero, mult_zero, vec_two]
    fin_cases R
    exacts [(by norm_num : (2 / 3 : ℝ) * ((1 / 2) ^ 2 * 1 ^ 0 * (1 / 2) ^ 0) / (1 / 2) = 1 / 3),
      (by norm_num : (1 / 2 : ℝ) * ((1 / 2) ^ 0 * 1 ^ 2 * (1 / 2) ^ 0) / 1 = 1 / 2),
      (by norm_num : (2 / 3 : ℝ) * ((1 / 2) ^ 0 * 1 ^ 0 * (1 / 2) ^ 2) / (1 / 2) = 1 / 3)]
  · simp only [extinctionVector_leaveLaw, Fin.prod_univ_three, leaveLaw_one, mult_one, vec_two]
    fin_cases R
    exacts [(by norm_num : (1 / 3 : ℝ) * ((1 / 2) ^ 0 * 1 ^ 1 * (1 / 2) ^ 0) / (1 / 2) = 2 / 3),
      (by norm_num : (1 / 2 : ℝ) * ((1 / 2) ^ 0 * 1 ^ 0 * (1 / 2) ^ 0) / 1 = 1 / 2),
      (by norm_num : (1 / 3 : ℝ) * ((1 / 2) ^ 0 * 1 ^ 0 * (1 / 2) ^ 0) / (1 / 2) = 2 / 3)]

/-- The mean matrix of the rows conditioned on finishing. Here the law is `leaveLaw`. -/
theorem meanMatrix_extinctionDualRows_leaveLaw :
    branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw) =
      !![2 / 3, 2 / 3, 0; 0, 1, 0; 0, 0, 2 / 3] := by
  ext R S
  rw [meanMatrix_apply, sum_production, (extinctionDualRows_leaveLaw R).1,
    (extinctionDualRows_leaveLaw R).2, mult_zero, mult_one]
  fin_cases R <;> fin_cases S <;> norm_num

/-- The row of `A` in the mean matrix has no entry off the diagonal. Here the law is `leaveLaw`. -/
theorem meanMatrix_one_apply {T : Fin 3} (hT : T ≠ 1) :
    branchOrLeave.meanMatrix leaveLaw 1 T = 0 := by
  rw [meanMatrix_leaveLaw]
  fin_cases T <;> simp_all

/-- `{A}` is a critical class of height one. Here the law is `leaveLaw`. -/
theorem isCriticalClass_and_classHeight_leaveLaw :
    IsCriticalClass (branchOrLeave.meanMatrix leaveLaw) {1} ∧
      classHeight (branchOrLeave.meanMatrix leaveLaw) {1} = 1 :=
  isCriticalClass_and_classHeight_singleton (meanMatrix_nonneg_of_isProperLaw isProperLaw_leaveLaw)
    (fun _ hT => meanMatrix_one_apply hT) (by simp [meanMatrix_leaveLaw])

/-- **`{A}` is the one critical class whose rules finish with probability one.** Here the law is
`leaveLaw`. -/
theorem isFinishingCriticalClass_leaveLaw_iff (C : Set (Fin 3)) :
    branchOrLeave.IsFinishingCriticalClass leaveLaw C ↔ C = {1} := by
  constructor
  · rintro ⟨hC, hq⟩
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨hC.1.nonempty, fun R hR => ?_⟩
    have h := hq R hR
    rw [extinctionVector_leaveLaw] at h
    fin_cases R
    exacts [absurd h (by norm_num), rfl, absurd h (by norm_num [vec_two])]
  · rintro rfl
    refine ⟨isCriticalClass_and_classHeight_leaveLaw.1, ?_⟩
    rintro R rfl
    simp [extinctionVector_leaveLaw]

/-- The row of `B` in the mean matrix given finishing has no entry off the diagonal. Here the law is
`leaveLaw`. -/
theorem meanMatrix_extinctionDualRows_two_apply {T : Fin 3} (hT : T ≠ 2) :
    branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw) 2 T = 0 := by
  rw [meanMatrix_extinctionDualRows_leaveLaw]
  fin_cases T <;> simp_all

/-- The diagonal entry of `B` in the mean matrix given finishing. Here the law is `leaveLaw`. -/
theorem meanMatrix_extinctionDualRows_two_two :
    branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw) 2 2 = 2 / 3 := by
  rw [meanMatrix_extinctionDualRows_leaveLaw]
  simp

/-- **The critical heights** are `1` at `S` and at `A` and `0` at `B`. Here the law is `leaveLaw`.
-/
theorem criticalHeight_leaveLaw (R : Fin 3) :
    branchOrLeave.criticalHeight leaveLaw R = (![1, 1, 0] : Fin 3 → ℕ) R := by
  have hQ := isProperLaw_leaveLaw
  have hM := meanMatrix_extinctionDualRows_nonneg hQ
  have hone : ∀ C, IsCriticalClass
      (branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw)) C → C = {1} :=
    fun C hC => (isFinishingCriticalClass_leaveLaw_iff C).1
      ((isCriticalClass_extinctionDualRows_iff hQ).1 hC)
  have hcl := (isCriticalClass_extinctionDualRows_iff hQ).2
    ((isFinishingCriticalClass_leaveLaw_iff {1}).2 rfl)
  have h1 : ∀ R : Fin 3, R = 0 ∨ R = 1 → branchOrLeave.criticalHeight leaveLaw R = 1 := fun R hR =>
      by
    rw [← ruleHeight_extinctionDualRows hQ]
    refine le_antisymm (ruleHeight_le_one_of_forall_not_reachable hM (fun C C' hC hC' hne => ?_) R)
        ?_
    · exact absurd ((hone C hC).trans (hone C' hC').symm) hne
    · refine (one_le_classHeight hM hcl).trans (classHeight_le_ruleHeight hcl ?_)
      rcases hR with rfl | rfl
      · refine Or.inr ⟨1, rfl, Matrix.reachable_of_apply_pos ?_⟩
        rw [meanMatrix_extinctionDualRows_leaveLaw]
        norm_num
      · exact Or.inl rfl
  have h2 : branchOrLeave.criticalHeight leaveLaw 2 = 0 := by
    rw [← ownRate_extinctionDualRows_lt_one_iff hQ, ownRate_eq_apply_self hM
      (fun _ hT => meanMatrix_extinctionDualRows_two_apply hT),
      meanMatrix_extinctionDualRows_two_two]
    norm_num
  fin_cases R
  exacts [h1 0 (Or.inl rfl), h1 1 (Or.inr rfl), h2]

/-- The indicator of `A` is a Perron pair of the class `{A}`. Here the law is `leaveLaw`. -/
theorem isClassPerronPair_leaveLaw :
    IsClassPerronPair (branchOrLeave.meanMatrix leaveLaw) {1} (Pi.single 1 1) (Pi.single 1 1) := by
  have hb : (branchOrLeave.meanMatrix leaveLaw).blockOn {1} = !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext R S
    simp only [Matrix.blockOn, Matrix.of_apply, meanMatrix_leaveLaw, Set.mem_singleton_iff]
    fin_cases R <;> fin_cases S <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro R rfl
    simp
  · intro R hR
    rw [Pi.single_eq_of_ne hR]
    exact ⟨rfl, rfl⟩
  · rw [hb]
    ext S
    fin_cases S <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · rw [hb]
    ext S
    fin_cases S <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp

/-- The constant of the class `{A}` is `1/2`. Here the law is `leaveLaw`. -/
theorem classConstant_leaveLaw :
    classConstant (branchOrLeave.offspringSystem leaveLaw isProperLaw_leaveLaw.1)
      (Pi.single 1 1) (Pi.single 1 1) = 1 / 2 := by
  rw [classConstant, single_one_dotProduct, MonotonePolySystem.hessianOne]
  refine (congrArg (· / 2) (sum_production 1 _)).trans ?_
  change ((![2 / 3, 1 / 2, 2 / 3] : Fin 3 → ℝ) 1 * _ +
    (![1 / 3, 1 / 2, 1 / 3] : Fin 3 → ℝ) 1 * _) / 2 = _
  have e0 : ∀ S : Fin 3, ((branchOrLeave.offspringSystem leaveLaw isProperLaw_leaveLaw.1).exponent
      1 (0 : Fin 2) S : ℝ) = if S = 1 then 2 else 0 := fun S => by
    refine (congrArg Nat.cast (mult_zero 1 S)).trans ?_
    split_ifs <;> simp
  have e1 : ∀ S : Fin 3, ((branchOrLeave.offspringSystem leaveLaw isProperLaw_leaveLaw.1).exponent
      1 (1 : Fin 2) S : ℝ) = 0 := fun S => by
    refine (congrArg Nat.cast (mult_one 1 S)).trans ?_
    simp
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [e0, e1, Fin.sum_univ_three, h21, if_false]
  norm_num

/-- **The tail vector at critical height one** (index `0`) of the law of the finite derivations is
`(4, 2, 0)`. Here the finite derivations are those of `leaveLaw`. -/
theorem isTailVector_leaveLaw :
    IsTailVector (branchOrLeave.finishingSystem leaveLaw isProperLaw_leaveLaw) 0 ![4, 2, 0] := by
  have hQ := isProperLaw_leaveLaw
  choose κ hκ _ _ using exists_isTailVector_of_finish _ (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ)
  obtain ⟨h1, h2, -, h4⟩ := (isTailVector_finishingSystem_iff_recursion hQ
    (u := fun _ => Pi.single 1 1) (v := fun _ => Pi.single 1 1) (fun C hC => by
      rw [(isFinishingCriticalClass_leaveLaw_iff C).1 hC]
      exact isClassPerronPair_leaveLaw) κ).1 hκ
  have e1 : κ 0 1 = 2 := by
    rw [h2 {1} ((isFinishingCriticalClass_leaveLaw_iff {1}).2 rfl)
      isCriticalClass_and_classHeight_leaveLaw.2 1 rfl, classConstant_leaveLaw]
    simp
  have e2 : κ 0 2 = 0 := h1 0 2 (by rw [criticalHeight_leaveLaw]; simp)
  have e0 : κ 0 0 = 4 := by
    have h := h4 0 0 (by rw [criticalHeight_leaveLaw]; simp) fun C hC => by
      rw [(isFinishingCriticalClass_leaveLaw_iff C).1 hC]
      simp
    simp only [meanMatrix_extinctionDualRows_leaveLaw, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, e1, e2] at h
    norm_num at h
    linarith
  have : κ 0 = ![4, 2, 0] := by
    ext R
    fin_cases R
    exacts [e0, e1, e2]
  exact this ▸ hκ 0

/-- **At `S` and at `A`, `n` times the mass of the finite derivations with a node at depth `n` tends
to `2`.** At `S` half of the derivations do not finish, and the finite ones are deep with the slow
order `1 / n` of the critical class `{A}` below it. Here the law is `leaveLaw`. -/
theorem tendsto_mul_depthMass_leaveLaw {R : Fin 3} (hR : R = 0 ∨ R = 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : branchOrLeave.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass
        (branchOrLeave.rowsLaw leaveLaw isProperLaw_leaveLaw) τ else 0).toReal) atTop (𝓝 2) := by
  have h := tendsto_rpow_mul_depthMass isProperLaw_leaveLaw isTailVector_leaveLaw (R := R)
    (by rcases hR with rfl | rfl <;> rw [criticalHeight_leaveLaw] <;> simp)
  simp only [extinctionVector_leaveLaw, pow_zero, Real.rpow_one] at h
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  rcases hR with rfl | rfl <;> norm_num

open scoped Classical in
/-- **Given that the derivation from `S` finishes and has a node at depth `n`, the probability that
its root branches tends to `2/3`**, twice the probability `1/3` of the same event given only that
the derivation finishes (`extinctionDualRows_leaveLaw`). Here the law is `leaveLaw`. -/
theorem tendsto_root_cond_leaveLaw :
    Tendsto (fun n : ℕ =>
      (∑' τ : branchOrLeave.Derivation 0, if (∃ ch, τ = .node (0 : Fin 2) ch) ∧
        n < DerivationLaw.height τ then DerivationLaw.derivMass
          (branchOrLeave.rowsLaw leaveLaw isProperLaw_leaveLaw) τ else 0).toReal /
      (∑' τ : branchOrLeave.Derivation 0, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (branchOrLeave.rowsLaw leaveLaw isProperLaw_leaveLaw) τ
          else 0).toReal) atTop (𝓝 (2 / 3)) := by
  refine (tendsto_root_cond_of_criticalHeight isProperLaw_leaveLaw isTailVector_leaveLaw (R := 0)
    (by norm_num) (0 : Fin 2)).trans (le_of_eq (congrArg 𝓝 ?_))
  simp only [extinctionVector_leaveLaw, Fin.prod_univ_three, Fin.sum_univ_three, leaveLaw_zero,
    mult_zero, vec_two, (by decide : (2 : Fin 3) ≠ 0), if_false]
  norm_num

/-- **At `B` the mass of the finite derivations with a node at depth `n`, over `(2/3) ^ n`, has a
positive limit**: half of the derivations do not finish, and the finite ones are deep with a
geometric probability only. Here the law is `leaveLaw`. -/
theorem exists_tendsto_depthMass_div_pow_leaveLaw :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (∑' τ : branchOrLeave.Derivation 2,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass
        (branchOrLeave.rowsLaw leaveLaw isProperLaw_leaveLaw) τ else 0).toReal /
          (2 / 3 : ℝ) ^ n) atTop (𝓝 c) := by
  have hQ := isProperLaw_leaveLaw
  have hM := meanMatrix_extinctionDualRows_nonneg hQ
  have hrow : ∀ T, T ≠ 2 →
      branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw) 2 T = 0 :=
    fun _ hT => meanMatrix_extinctionDualRows_two_apply hT
  have h22 := meanMatrix_extinctionDualRows_two_two
  have hσ := (ownRate_eq_apply_self hM hrow).trans h22
  have h0 : 0 < branchOrLeave.meanMatrix (branchOrLeave.extinctionDualRows leaveLaw) 2 2 := by
    rw [h22]
    norm_num
  obtain ⟨-, -, h⟩ := depthMass_order_of_criticalHeight_eq_zero hQ (R := 2)
    (by rw [criticalHeight_leaveLaw]; simp)
  obtain ⟨k, hk, -, hlim⟩ := h (by rw [hσ]; norm_num)
  rw [ownHeight_eq_one hM hrow h0] at hk
  obtain rfl : k = 0 := by omega
  have hP := isPeriodMultiple_one_reachedMatrix hM hrow h0
  rw [← ownRate_eq_apply_self hM hrow] at hP
  obtain ⟨c, hc, ht⟩ := hlim 1 one_pos hP 0
  refine ⟨c, hc, ht.congr fun n => ?_⟩
  simp only [hσ, one_mul, add_zero, pow_zero]

end PricedGrammars.BranchOrLeaveWitness
