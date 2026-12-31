/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
public import PricedGrammars.Witness.CriticalChainDepthWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.LargestDerivationAnyCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Witness.LargestDerivationWitness

/-!
# Witnesses: a critical class that reaches a critical class, and its size period

On the skeleton `A → AA | Bᵐ`, `B → BB | b`, `m ≥ 1`, at the uniform law, each of `{A}` and `{B}` is
a critical class and `{A}` reaches `{B}`. So `A` has critical height two. At `m = 1` and `m = 2` the
probability of `n` nodes from `A` decays like `n^{−5/4}` along the sizes of `A`, while from `B` it
decays like `n^{−3/2}` along the odd `n`. So the exponent `3/2` of one critical class needs that no
critical class reaches another.

* For `m = 1` the sizes of `A` have size period one, though those of `B` have size period two: one
  constant serves all `n` at `A`. The size period of a class of smaller height does not obstruct it.
* For `m = 2` the sizes of `A` are odd: the size law at `A` is along the odd `n` with twice the
  constant, and the probability of an even size is zero. So one constant for all sizes needs size
  period one at the critical class of greatest height.

## Main definitions

* `PricedGrammars.CriticalChainSizeLawWitness.twoClassChain` — the skeleton `A → AA | Bᵐ`,
  `B → BB | b`.
* `PricedGrammars.CriticalChainSizeLawWitness.uniformLaw` — the law with probability `1/2` at every
  production.

## Main results

* `PricedGrammars.CriticalChainSizeLawWitness.isEquivalent_upper_one` — at `m = 1`,
  `Q_A(|τ| = n) ~ 2^{1/4} / (4 Γ(3/4)) · n^{−5/4}` over all `n`;
  `PricedGrammars.CriticalChainSizeLawWitness.residueSizeConstant_upper_one` — the size constants of
  `A` at the two residues modulo `2` are equal, `2^{1/4} / 2`.
* `PricedGrammars.CriticalChainSizeLawWitness.isEquivalent_upper_two`,
  `PricedGrammars.CriticalChainSizeLawWitness.strataSum_upper_two_even` — at `m = 2`,
  `Q_A(|τ| = n) ~ 2^{3/4} / (2 Γ(3/4)) · n^{−5/4}` over the odd `n`, and `0` at even `n`.
* `PricedGrammars.CriticalChainSizeLawWitness.isEquivalent_lower`,
  `PricedGrammars.CriticalChainSizeLawWitness.strataSum_lower_even` — at every `m`,
  `Q_B(|τ| = n) ~ √(2/π) · n^{−3/2}` over the odd `n`, and `0` at even `n`.
* `PricedGrammars.CriticalChainSizeLawWitness.criticalHeight_criticalChain`,
  `PricedGrammars.CriticalChainSizeLawWitness.sizeConstant_criticalChain` — on
  `PricedGrammars.CriticalChainWitness.criticalChain`, whose rule `A` can also stop, at the law
  `criticalChainLaw`, the critical height of `A` is two and its size constant is `2^{−1/4}`.

## Modeling decisions

* `A` is the rule `0` and `B` the rule `1`; the number `m` of references of the second production of
  `A` is a parameter, and the two cases are `m = 1` and `m = 2`.
* "Over the odd `n`" is the sequence `l ↦ 1 + 2 * l`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

* This module is a witness: one hand-built family of skeletons with one law read on each, and the
  grammar `PricedGrammars.CriticalChainWitness.criticalChain` at one law. Nothing here is a result
  about every grammar.

## Tags

witness, critical class, critical height, size period, size law
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.CriticalChainSizeLawWitness

open Skeleton

/-- **The skeleton** `A → AA | Bᵐ`, `B → BB | b` on `Fin 2` (`A = 0`, `B = 1`): production `0` of
`A` is `AA` and production `1` is `Bᵐ`; production `0` of `B` is `BB` and production `1` is `b`. -/
def twoClassChain (m : ℕ) : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 ∧ p.val = 0 ∧ S = 0 then 2 else if R = 0 ∧ p.val = 1 ∧ S = 1 then m
    else if R = 1 ∧ p.val = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The uniform law on `twoClassChain m`: every production has probability `1/2`. -/
def uniformLaw (m : ℕ) : (twoClassChain m).ProdFun := fun _ _ => 1 / 2

variable (m : ℕ)

/-- A sum over the productions of a rule of `twoClassChain m`. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 2)
    (f : (twoClassChain m).Production R → M) : ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two (f := f)

/-- The uniform law on `twoClassChain m` is proper. -/
theorem isProperLaw_uniformLaw : (twoClassChain m).IsProperLaw (uniformLaw m) := by
  refine ⟨fun R p => by norm_num [uniformLaw], fun R => ?_⟩
  rw [sum_production]
  norm_num [uniformLaw]

/-- The mean matrix of the uniform law is `[[1, m/2], [0, 1]]`. Here the grammar is
`twoClassChain m`. -/
theorem meanMatrix_uniformLaw :
    (twoClassChain m).meanMatrix (uniformLaw m) = !![1, (m : ℝ) / 2; 0, 1] := by
  ext R S
  rw [meanMatrix_apply, sum_production]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> simp [twoClassChain, uniformLaw]
  ring

/-- Every rule finishes with probability one at the uniform law. Here the grammar is
`twoClassChain m`. -/
theorem extinctionVector_uniformLaw (R : Fin 2) :
    (twoClassChain m).extinctionVector (uniformLaw m) R = 1 := by
  have h1 : (twoClassChain m).extinctionVector (uniformLaw m) 1 = 1 := by
    have h : (twoClassChain m).extinctionVector (uniformLaw m) 1 =
        2⁻¹ * (twoClassChain m).extinctionVector (uniformLaw m) 1 ^ 2 + 2⁻¹ := by
      refine (extinctionVector_eq_sum (isProperLaw_uniformLaw m) 1).trans ?_
      rw [sum_production]
      simp [twoClassChain, uniformLaw]
    nlinarith [sq_nonneg ((twoClassChain m).extinctionVector (uniformLaw m) 1 - 1)]
  have h0 : (twoClassChain m).extinctionVector (uniformLaw m) 0 = 1 := by
    have h : (twoClassChain m).extinctionVector (uniformLaw m) 0 =
        2⁻¹ * (twoClassChain m).extinctionVector (uniformLaw m) 0 ^ 2 +
          2⁻¹ * (twoClassChain m).extinctionVector (uniformLaw m) 1 ^ m := by
      refine (extinctionVector_eq_sum (isProperLaw_uniformLaw m) 0).trans ?_
      rw [sum_production]
      simp [twoClassChain, uniformLaw]
    rw [h1, one_pow] at h
    nlinarith [sq_nonneg ((twoClassChain m).extinctionVector (uniformLaw m) 0 - 1)]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  exacts [h0, h1]

/-- The mean matrix has the entry `1` at `(R, R)`. Here the grammar is `twoClassChain m` and the law
`uniformLaw`. -/
theorem meanMatrix_uniformLaw_self (R : Fin 2) :
    (twoClassChain m).meanMatrix (uniformLaw m) R R = 1 := by
  rw [meanMatrix_uniformLaw]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp

/-- `B` does not reach `A`. Here the grammar is `twoClassChain m`, with rules `A` and `B`, and the
law `uniformLaw`. -/
theorem not_reachable_lower_upper :
    ¬ Reachable ((twoClassChain m).meanMatrix (uniformLaw m)) 1 0 := by
  rintro ⟨k, -, hk⟩
  refine hk.ne' ?_
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
    simp [meanMatrix_uniformLaw]

/-- The critical classes that finish surely are `{A}` and `{B}`. Here the grammar is
`twoClassChain m`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem isFinishingCriticalClass_uniformLaw_iff (C : Set (Fin 2)) :
    (twoClassChain m).IsFinishingCriticalClass (uniformLaw m) C ↔ C = {0} ∨ C = {1} := by
  have hM := meanMatrix_nonneg_of_isProperLaw (isProperLaw_uniformLaw m)
  have hcl : ∀ i, IsCriticalClass ((twoClassChain m).meanMatrix (uniformLaw m)) {i} := fun i => by
    refine ⟨⟨Set.singleton_nonempty i, ?_, ?_⟩, ?_⟩
    · rintro a rfl b rfl
      exact reachable_of_apply_pos (by rw [meanMatrix_uniformLaw_self]; exact one_pos)
    · rintro v ⟨c, rfl, h⟩ ⟨c', rfl, h'⟩
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨c', rfl⟩ with rfl | rfl
      exacts [rfl, absurd h' (not_reachable_lower_upper m),
        absurd h (not_reachable_lower_upper m), rfl]
    · rw [spectralRadius_blockOn_singleton hM, meanMatrix_uniformLaw_self, ENNReal.ofReal_one]
  constructor
  · rintro ⟨hC, -⟩
    obtain ⟨i, hi⟩ := hC.1.nonempty
    rw [IsClass.eq_of_mem hC.1 (hcl i).1 hi rfl]
    exact (Fin.exists_fin_two.1 ⟨i, rfl⟩).imp (congrArg _) (congrArg _)
  · rintro (rfl | rfl)
    exacts [⟨hcl 0, fun R _ => extinctionVector_uniformLaw m R⟩,
      ⟨hcl 1, fun R _ => extinctionVector_uniformLaw m R⟩]

/-- `{B}` has height one. Here the grammar is `twoClassChain m`, with rules `A` and `B`, and the law
`uniformLaw`. -/
theorem classHeight_lower :
    classHeight ((twoClassChain m).meanMatrix (uniformLaw m)) {1} = 1 := by
  have hM := meanMatrix_nonneg_of_isProperLaw (isProperLaw_uniformLaw m)
  have h1 := one_le_classHeight hM
    ((isFinishingCriticalClass_uniformLaw_iff m {1}).2 (Or.inr rfl)).1
  by_contra hne
  obtain ⟨C, hC, ⟨hCne, c, rfl, c', hc', h⟩, -⟩ :=
    exists_classAbove_of_two_le hM (C := {1}) (by omega)
  rcases (isFinishingCriticalClass_uniformLaw_iff m C).1
    ⟨hC, fun R _ => extinctionVector_uniformLaw m R⟩ with
    rfl | rfl
  · obtain rfl := Set.mem_singleton_iff.1 hc'
    exact not_reachable_lower_upper m h
  · exact hCne rfl

/-- For `m ≥ 1` the class `{A}` reaches the class `{B}`. Here the grammar is `twoClassChain m`, with
rules `A` and `B`, and the law `uniformLaw`. -/
theorem reachable_upper_lower (hm : 1 ≤ m) :
    Reachable ((twoClassChain m).meanMatrix (uniformLaw m)) 0 1 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact reachable_of_apply_pos (by simpa [meanMatrix_uniformLaw] using this)

/-- For `m ≥ 1` the class `{A}` has height two. Here the grammar is `twoClassChain m`, with rules
`A` and `B`, and the law `uniformLaw`. -/
theorem classHeight_upper (hm : 1 ≤ m) :
    classHeight ((twoClassChain m).meanMatrix (uniformLaw m)) {0} = 2 := by
  have hM := meanMatrix_nonneg_of_isProperLaw (isProperLaw_uniformLaw m)
  have hab : ClassAbove ((twoClassChain m).meanMatrix (uniformLaw m)) {0} {1} := by
    refine ⟨fun h => zero_ne_one (Set.singleton_injective h), 0, rfl, 1, rfl,
      reachable_of_apply_pos ?_⟩
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simpa [meanMatrix_uniformLaw] using this
  have hlt := classHeight_lt_of_classAbove hM
    ((isFinishingCriticalClass_uniformLaw_iff m {0}).2 (Or.inl rfl)).1
    ((isFinishingCriticalClass_uniformLaw_iff m {1}).2 (Or.inr rfl)).1 hab
  rw [classHeight_lower] at hlt
  obtain ⟨C, hC, ⟨hCne, -⟩, hht⟩ := exists_classAbove_of_two_le hM hlt
  rcases (isFinishingCriticalClass_uniformLaw_iff m C).1
    ⟨hC, fun R _ => extinctionVector_uniformLaw m R⟩ with
    rfl | rfl
  · exact absurd rfl hCne
  · rw [← hht, classHeight_lower]

/-- For `m ≥ 1` the critical height of `A` is two. Here the grammar is `twoClassChain m`, with rules
`A` and `B`, and the law `uniformLaw`. -/
theorem criticalHeight_upper (hm : 1 ≤ m) :
    (twoClassChain m).criticalHeight (uniformLaw m) 0 = 2 := by
  have hQ := isProperLaw_uniformLaw m
  rw [criticalHeight_eq_ruleHeight hQ (extinctionVector_uniformLaw m)]
  exact (ruleHeight_eq_classHeight (meanMatrix_nonneg_of_isProperLaw hQ)
    ((isFinishingCriticalClass_uniformLaw_iff m {0}).2 (Or.inl rfl)).1 rfl).trans
      (classHeight_upper m hm)

/-- The critical height of `B` is one. Here the grammar is `twoClassChain m`, with rules `A` and
`B`, and the law `uniformLaw`. -/
theorem criticalHeight_lower : (twoClassChain m).criticalHeight (uniformLaw m) 1 = 1 := by
  have hQ := isProperLaw_uniformLaw m
  rw [criticalHeight_eq_ruleHeight hQ (extinctionVector_uniformLaw m)]
  exact (ruleHeight_eq_classHeight (meanMatrix_nonneg_of_isProperLaw hQ)
    ((isFinishingCriticalClass_uniformLaw_iff m {1}).2 (Or.inr rfl)).1 rfl).trans
      (classHeight_lower m)

/-- The indicator of `R` is the left and the right Perron vector of `{R}`. Here the grammar is
`twoClassChain m` and the law `uniformLaw`. -/
theorem isClassPerronPair_single (R : Fin 2) :
    IsClassPerronPair ((twoClassChain m).meanMatrix (uniformLaw m)) {R} (Pi.single R 1)
      (Pi.single R 1) := by
  have hR := (blockOn_of_mem (A := (twoClassChain m).meanMatrix (uniformLaw m))
    (Set.mem_singleton R) (Set.mem_singleton R)).trans (meanMatrix_uniformLaw_self m R)
  refine ⟨?_, fun i hi => ?_, ?_, ?_, by simp⟩
  · rintro i rfl
    simp
  · rw [Pi.single_eq_of_ne hi]
    exact ⟨rfl, rfl⟩
  · ext S
    rw [single_one_vecMul, row_apply]
    rcases eq_or_ne S R with rfl | hS
    · rw [hR, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hS, blockOn_of_notMem_right (show S ∉ ({R} : Set (Fin 2)) from hS)]
  · ext S
    rw [mulVec_single_one, col_apply]
    rcases eq_or_ne S R with rfl | hS
    · rw [hR, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hS, blockOn_of_notMem_left (show S ∉ ({R} : Set (Fin 2)) from hS)]

/-- The class constant of `{R}` at its indicator is `1/2`. Here the grammar is `twoClassChain m` and
the law `uniformLaw`. -/
theorem classConstant_single (R : Fin 2) :
    classConstant ((twoClassChain m).offspringSystem (uniformLaw m) (isProperLaw_uniformLaw m).1)
      (Pi.single R 1) (Pi.single R 1) = 1 / 2 := by
  have hm : ∀ p : Fin 2, (twoClassChain m).mult R p R = if p = 0 then 2 else 0 := fun p => by
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl <;> simp [twoClassChain]
  have hp : ∀ p : Fin 2, 1 / 2 * ((∑ S, ((twoClassChain m).mult R p S : ℝ) *
      (Pi.single R 1 : Fin 2 → ℝ) S) ^ 2 - ∑ S, ((twoClassChain m).mult R p S : ℝ) *
        (Pi.single R 1 : Fin 2 → ℝ) S ^ 2) = if p = 0 then 1 else 0 := fun p => by
    simp only [Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hm]
    split_ifs <;> norm_num
  rw [classConstant, single_one_dotProduct, MonotonePolySystem.hessianOne]
  refine congrArg (· / 2) ((sum_production m R _).trans ?_)
  refine (congrArg₂ (· + ·) (hp 0) (hp 1)).trans ?_
  simp

/-- The size constant at `B` is `√2`. Here the grammar is `twoClassChain m`, with rules `A` and `B`,
and the law `uniformLaw`. -/
theorem sizeConstant_lower :
    (twoClassChain m).sizeConstant (uniformLaw m) (isProperLaw_uniformLaw m) 1 = √2 := by
  classical
  rw [sizeConstant_eq_of_mem_isFinishingCriticalClass (isProperLaw_uniformLaw m)
    ((isFinishingCriticalClass_uniformLaw_iff m {1}).2 (Or.inr rfl))
      (isClassPerronPair_single m 1) rfl,
    classConstant_single, classHeight_lower, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, criticalHeight_lower]
  simp [meanMatrix_uniformLaw]

/-- The size constant at `A` is `√(m √2)`, for `m ≥ 1`: it is `2^{1/4}` at `m = 1` and `2^{3/4}` at
`m = 2`. Here the grammar is `twoClassChain m`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem sizeConstant_upper (hm : 1 ≤ m) :
    (twoClassChain m).sizeConstant (uniformLaw m) (isProperLaw_uniformLaw m) 0 = √(m * √2) := by
  classical
  rw [sizeConstant_eq_of_mem_isFinishingCriticalClass (isProperLaw_uniformLaw m)
    ((isFinishingCriticalClass_uniformLaw_iff m {0}).2 (Or.inl rfl))
      (isClassPerronPair_single m 0) rfl,
    classConstant_single, classHeight_upper m hm, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, criticalHeight_lower, sizeConstant_lower]
  rw [Pi.single_eq_same, one_mul]
  congr 1
  simp [meanMatrix_uniformLaw]
  ring

/-- A family of members of the sets `T S` over the slots of a monomial that refers to the rule `S`
alone is a family over the references to `S`. -/
theorem exists_ref_family_iff {e : Fin 2 → ℕ} {S : Fin 2} (h0 : ∀ U, U ≠ S → e U = 0)
    (T : Fin 2 → Set ℕ) (n : ℕ) :
    (∃ f : (Σ U, Fin (e U)) → ℕ, (∀ z, f z ∈ T z.1) ∧ n = 1 + ∑ z, f z) ↔
      ∃ f : Fin (e S) → ℕ, (∀ i, f i ∈ T S) ∧ n = 1 + ∑ i, f i := by
  have hsum : ∀ f : (Σ U, Fin (e U)) → ℕ, ∑ z, f z = ∑ i, f ⟨S, i⟩ := fun f => by
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_single S (fun U _ hU => Finset.sum_eq_zero fun i _ =>
      absurd i.2 (by simp [h0 U hU])) fun h => absurd (Finset.mem_univ S) h
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun i => f ⟨S, i⟩, fun i => hf ⟨S, i⟩, by rw [hsum]⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun z => if h : z.1 = S then f (h ▸ z.2) else 0, ?_, by simp [hsum]⟩
    rintro ⟨U, i⟩
    by_cases h : U = S
    · subst h
      simpa using hf i
    · exact absurd i.2 (by simp [h0 U h])

/-- The sizes from `R`, one step at the uniform law. Here the grammar is `twoClassChain m`. -/
theorem mem_sizeSupport_uniformLaw_iff (R : Fin 2) (n : ℕ) :
    n ∈ (twoClassChain m).sizeSupport (uniformLaw m) R ↔ ∃ p : Fin 2,
      ∃ f : (Σ U, Fin ((twoClassChain m).mult R p U)) → ℕ,
        (∀ z, f z ∈ (twoClassChain m).sizeSupport (uniformLaw m) z.1) ∧ n = 1 + ∑ z, f z := by
  have h (S : Fin 2) : (twoClassChain m).sizeSupport (uniformLaw m) S =
      ((twoClassChain m).offspringSystem (uniformLaw m) (isProperLaw_uniformLaw m).1).sizes S :=
    Set.ext fun _ => mem_sizeSupport_iff_treeCoeff_pos (isProperLaw_uniformLaw m)
  simp only [h]
  refine MonotonePolySystem.mem_sizes_iff.trans (exists_congr fun p => and_iff_right ?_)
  exact one_half_pos (α := ℝ)

/-- The sizes from `B`, one step: `1`, or `1 + a + b` with `a`, `b` sizes from `B`. Here the grammar
is `twoClassChain m`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem mem_sizeSupport_lower_iff (n : ℕ) :
    n ∈ (twoClassChain m).sizeSupport (uniformLaw m) 1 ↔
      (∃ f : Fin 2 → ℕ, (∀ i, f i ∈ (twoClassChain m).sizeSupport (uniformLaw m) 1) ∧
        n = 1 + ∑ i, f i) ∨ n = 1 := by
  rw [mem_sizeSupport_uniformLaw_iff, Fin.exists_fin_two]
  refine or_congr (exists_ref_family_iff (S := 1) (by simp [twoClassChain]) _ n)
    ((exists_ref_family_iff (S := 1) (by simp [twoClassChain]) _ n).trans ?_)
  have h : (twoClassChain m).mult 1 (1 : Fin 2) 1 = 0 := by simp [twoClassChain]
  rw [h]
  simp

/-- The sizes from `A`, one step: `1 + a + b` with `a`, `b` sizes from `A`, or one more than the sum
of `m` sizes from `B`. Here the grammar is `twoClassChain m`, with rules `A` and `B`, and the law
`uniformLaw`. -/
theorem mem_sizeSupport_upper_iff (n : ℕ) :
    n ∈ (twoClassChain m).sizeSupport (uniformLaw m) 0 ↔
      (∃ f : Fin 2 → ℕ, (∀ i, f i ∈ (twoClassChain m).sizeSupport (uniformLaw m) 0) ∧
        n = 1 + ∑ i, f i) ∨
      ∃ f : Fin m → ℕ, (∀ i, f i ∈ (twoClassChain m).sizeSupport (uniformLaw m) 1) ∧
        n = 1 + ∑ i, f i := by
  rw [mem_sizeSupport_uniformLaw_iff, Fin.exists_fin_two]
  refine or_congr (exists_ref_family_iff (S := 0) (by simp [twoClassChain]) _ n)
    ((exists_ref_family_iff (S := 1) (by simp [twoClassChain]) _ n).trans ?_)
  have h : (twoClassChain m).mult 0 (1 : Fin 2) 1 = m := by simp [twoClassChain]
  rw [h]

/-- The sizes of `B` are the odd numbers. Here the grammar is `twoClassChain m`, with rules `A` and
`B`, and the law `uniformLaw`. -/
theorem sizeSupport_lower :
    (twoClassChain m).sizeSupport (uniformLaw m) 1 = {n | n % 2 = 1} := by
  ext n
  rw [Set.mem_ofPred_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [mem_sizeSupport_lower_iff]
    constructor
    · rintro (⟨f, hf, rfl⟩ | rfl)
      · rw [Fin.sum_univ_two] at ih ⊢
        have h0 := (ih (f 0) (by omega)).1 (hf 0)
        have h1 := (ih (f 1) (by omega)).1 (hf 1)
        omega
      · rfl
    · intro hn
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Or.inr rfl
      · refine Or.inl ⟨![1, n - 2], fun i => ?_, by simp [Fin.sum_univ_two]; omega⟩
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · exact (ih 1 (by omega)).2 rfl
        · exact (ih (n - 2) (by omega)).2 (by omega)

/-- For `m = 1` the sizes of `A` have size period one. Here the grammar is `twoClassChain 1`, with
rules `A` and `B`, and the law `uniformLaw`. -/
theorem sizePeriod_upper_one : sizePeriod ((twoClassChain 1).sizeSupport (uniformLaw 1) 0) = 1 := by
  have hB : ∀ n, n % 2 = 1 → 1 + n ∈ (twoClassChain 1).sizeSupport (uniformLaw 1) 0 := fun n hn =>
    (mem_sizeSupport_upper_iff 1 _).2 (Or.inr ⟨fun _ => n, fun _ => by
      rw [sizeSupport_lower]; exact hn, by simp⟩)
  have h5 : 4 + 1 ∈ (twoClassChain 1).sizeSupport (uniformLaw 1) 0 :=
    (mem_sizeSupport_upper_iff 1 _).2 (Or.inl ⟨fun _ => 2, fun _ => hB 1 rfl, by simp⟩)
  exact Nat.dvd_one.1 (sizePeriod_dvd_of_mem_of_add_mem (hB 3 rfl) h5)

/-- For `m = 2` the sizes of `A` are the odd numbers from `3` on. Here the grammar is
`twoClassChain 2`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem sizeSupport_upper_two :
    (twoClassChain 2).sizeSupport (uniformLaw 2) 0 = {n | n % 2 = 1 ∧ 3 ≤ n} := by
  ext n
  rw [Set.mem_ofPred_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [mem_sizeSupport_upper_iff, sizeSupport_lower]
    constructor
    · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) <;> rw [Fin.sum_univ_two] at ih ⊢
      · have h0 := (ih (f 0) (by omega)).1 (hf 0)
        have h1 := (ih (f 1) (by omega)).1 (hf 1)
        omega
      · have h0 : f 0 % 2 = 1 := hf 0
        have h1 : f 1 % 2 = 1 := hf 1
        omega
    · rintro ⟨hn, hn3⟩
      refine Or.inr ⟨![1, n - 2], fun i => ?_, by simp [Fin.sum_univ_two]; omega⟩
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · exact rfl
      · change (n - 2) % 2 = 1
        omega

/-- The sizes of `B` have size period two. Here the grammar is `twoClassChain m`, with rules `A` and
`B`, and the law `uniformLaw`. -/
theorem sizePeriod_lower : sizePeriod ((twoClassChain m).sizeSupport (uniformLaw m) 1) = 2 := by
  rw [sizeSupport_lower]
  exact Nat.dvd_antisymm (sizePeriod_dvd_of_mem_of_add_mem (n := 1) rfl rfl)
    (two_dvd_sizePeriod fun _ hn => hn)

/-- For `m = 2` the sizes of `A` have size period two. Here the grammar is `twoClassChain 2`, with
rules `A` and `B`, and the law `uniformLaw`. -/
theorem sizePeriod_upper_two : sizePeriod ((twoClassChain 2).sizeSupport (uniformLaw 2) 0) = 2 := by
  rw [sizeSupport_upper_two]
  exact Nat.dvd_antisymm
    (sizePeriod_dvd_of_mem_of_add_mem (n := 3) ⟨rfl, le_rfl⟩ ⟨rfl, by omega⟩)
    (two_dvd_sizePeriod fun _ hn => hn.1)

/-- At every `m` the size period of the sizes of `A` divides `2`. Here the grammar is
`twoClassChain m`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem sizePeriod_upper_dvd_two :
    sizePeriod ((twoClassChain m).sizeSupport (uniformLaw m) 0) ∣ 2 := by
  rcases m with _ | m
  · have h1 : 1 ∈ (twoClassChain 0).sizeSupport (uniformLaw 0) 0 :=
      (mem_sizeSupport_upper_iff 0 1).2 (Or.inr ⟨fun _ => 0, fun i => i.elim0, by simp⟩)
    exact sizePeriod_dvd_of_mem_of_add_mem h1
      ((mem_sizeSupport_upper_iff 0 _).2 (Or.inl ⟨fun _ => 1, fun _ => h1, by simp⟩))
  · have h : ∀ a, a % 2 = 1 →
        1 + (a + m) ∈ (twoClassChain (m + 1)).sizeSupport (uniformLaw (m + 1)) 0 :=
      fun a ha => (mem_sizeSupport_upper_iff (m + 1) _).2 (Or.inr ⟨Fin.cons a fun _ => 1,
        fun i => by
          rw [sizeSupport_lower]
          refine Fin.cases ha (fun _ => ?_) i
          exact rfl, by simp [Fin.sum_univ_succ]⟩)
    refine sizePeriod_dvd_of_mem_of_add_mem (h 1 rfl) ?_
    have h3 := h 3 rfl
    rwa [show 1 + (3 + m) = 1 + (1 + m) + 2 by omega] at h3

/-- `2` is a common multiple of the size periods of the critical classes that finish surely. Here
the grammar is `twoClassChain m` and the law `uniformLaw`. -/
theorem isSizePeriodMultiple_two : (twoClassChain m).IsSizePeriodMultiple (uniformLaw m) 2 := by
  intro C hC R hR
  rcases (isFinishingCriticalClass_uniformLaw_iff m C).1 hC with rfl | rfl
  · obtain rfl := Set.mem_singleton_iff.1 hR
    exact sizePeriod_upper_dvd_two m
  · obtain rfl := Set.mem_singleton_iff.1 hR
    rw [sizePeriod_lower]

/-- The factor `2^{−k} / Γ(1 − 2^{−k})` at `k = 2` is `1 / (4 Γ(3/4))`. -/
theorem _root_.Real.inv_four_div_Gamma_one_sub :
    ((2 : ℝ) ^ 2)⁻¹ / Real.Gamma (1 - ((2 : ℝ) ^ 2)⁻¹) = 1 / (4 * Real.Gamma (3 / 4)) := by
  rw [show (1 : ℝ) - (2 ^ 2)⁻¹ = 3 / 4 by norm_num, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num,
    div_div]

/-- **From `B`, over the odd sizes**, at every `m`: `Q_B(|τ| = n) ~ √(2/π) · n^{−3/2}`. Here
`Q_B(|τ| = n)` is the probability that a derivation from `B` has `n` nodes, the grammar is
`twoClassChain m`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem isEquivalent_lower :
    IsEquivalent atTop
      (fun l : ℕ => ((twoClassChain m).strataSum (uniformLaw m) 1 (1 + 2 * l) 1).toReal)
      (fun l : ℕ => √(2 / Real.pi) * ((1 + 2 * l : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h := isEquivalent_toReal_strataSum_of_mem_isFinishingCriticalClass (isProperLaw_uniformLaw m)
    ((isFinishingCriticalClass_uniformLaw_iff m {1}).2 (Or.inr rfl)) (R := 1) rfl
      (isSizePeriodMultiple_two m)
    (j := 1) ⟨1, by rw [sizeSupport_lower]; exact rfl, rfl⟩
  rw [classHeight_lower, Real.inv_two_div_Gamma_one_sub, sizePeriod_lower, sizeConstant_lower,
    show (1 : ZMod 2).val = 1 from rfl] at h
  refine h.congr_right (.of_forall fun l => ?_)
  have h2 : ((2 : ℕ) : ℝ) * √2 * (1 / (2 * √Real.pi)) = √(2 / Real.pi) := by
    rw [Real.sqrt_div two_pos.le]
    push_cast
    field_simp
  simp only [h2]
  rw [show -(1 + ((2 : ℝ) ^ 1)⁻¹) = -(3 / 2 : ℝ) by norm_num]

/-- From `B` every even size has probability zero. Here the grammar is `twoClassChain m`, with rules
`A` and `B`, and the law `uniformLaw`. -/
theorem strataSum_lower_even {n : ℕ} (hn : n % 2 = 0) :
    (twoClassChain m).strataSum (uniformLaw m) 1 n 1 = 0 := by
  by_contra h
  have h1 : n ∈ (twoClassChain m).sizeSupport (uniformLaw m) 1 := pos_iff_ne_zero.2 h
  rw [sizeSupport_lower, Set.mem_ofPred_eq] at h1
  omega

/-- **One constant for all sizes above a class of size period two.** For `m = 1`, over all `n`,
`Q_A(|τ| = n) ~ 2^{1/4} / (4 Γ(3/4)) · n^{−5/4}`. Here `Q_A(|τ| = n)` is the probability that a
derivation from `A` has `n` nodes, the grammar is `twoClassChain 1`, with rules `A` and `B`, and the
law `uniformLaw`. -/
theorem isEquivalent_upper_one :
    IsEquivalent atTop (fun n : ℕ => ((twoClassChain 1).strataSum (uniformLaw 1) 0 n 1).toReal)
      (fun n : ℕ => (2 : ℝ) ^ (1 / 4 : ℝ) / (4 * Real.Gamma (3 / 4)) *
        (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have hk := criticalHeight_upper 1 le_rfl
  have h := isEquivalent_toReal_strataSum_of_sizePeriod_eq_one (isProperLaw_uniformLaw 1) (R := 0)
    (by rw [hk]; exact one_le_two) fun C hC _ hh S hS => by
      rcases (isFinishingCriticalClass_uniformLaw_iff 1 C).1 hC with rfl | rfl
      · obtain rfl := Set.mem_singleton_iff.1 hS
        exact sizePeriod_upper_one
      · rw [classHeight_lower, hk] at hh
        omega
  rw [hk, Real.inv_four_div_Gamma_one_sub, extinctionVector_uniformLaw,
    sizeConstant_upper 1 le_rfl] at h
  refine h.congr_right (.of_forall fun n => ?_)
  have h2 : √(((1 : ℕ) : ℝ) * √2) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_one, one_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
    norm_num
  rw [h2, show -(1 + ((2 : ℝ) ^ 2)⁻¹) = -(5 / 4 : ℝ) by norm_num]
  ring

/-- **The size constants of `A` at the two residues modulo `2` are equal** at `m = 1`:
`c_{A,0} = c_{A,1} = 2^{1/4} / 2`, each half the size constant `c_A` (`sizeConstant_upper`). Here
the grammar is `twoClassChain 1`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem residueSizeConstant_upper_one (j : ZMod 2) :
    (twoClassChain 1).residueSizeConstant (uniformLaw 1) (isProperLaw_uniformLaw 1) 2 0 j =
      (2 : ℝ) ^ (1 / 4 : ℝ) / 2 := by
  have hB : ∀ n, n % 2 = 1 → 1 + n ∈ (twoClassChain 1).sizeSupport (uniformLaw 1) 0 := fun n hn =>
    (mem_sizeSupport_upper_iff 1 _).2 (Or.inr ⟨fun _ => n, fun _ => by
      rw [sizeSupport_lower]; exact hn, by simp⟩)
  have h5 : 5 ∈ (twoClassChain 1).sizeSupport (uniformLaw 1) 0 :=
    (mem_sizeSupport_upper_iff 1 _).2 (Or.inl ⟨fun _ => 2, fun _ => hB 1 rfl, by simp⟩)
  have hj : ∃ n ∈ (twoClassChain 1).sizeSupport (uniformLaw 1) 0, (n : ZMod 2) = j := by
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h
    · exact ⟨2, hB 1 rfl, h ▸ rfl⟩
    · exact ⟨5, h5, h ▸ rfl⟩
  rw [residueSizeConstant_of_mem_isFinishingCriticalClass (isProperLaw_uniformLaw 1)
    ((isFinishingCriticalClass_uniformLaw_iff 1 {0}).2 (Or.inl rfl)) rfl
      (isSizePeriodMultiple_two 1) hj,
    sizePeriod_upper_one, sizeConstant_upper 1 le_rfl, Nat.cast_one, one_mul,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
  norm_num
  ring

/-- **Size period two at `A`.** For `m = 2`, over the odd `n`,
`Q_A(|τ| = n) ~ 2^{3/4} / (2 Γ(3/4)) · n^{−5/4}`. Here `Q_A(|τ| = n)` is the probability that a
derivation from `A` has `n` nodes, the grammar is `twoClassChain 2`, with rules `A` and `B`, and the
law `uniformLaw`. -/
theorem isEquivalent_upper_two :
    IsEquivalent atTop
      (fun l : ℕ => ((twoClassChain 2).strataSum (uniformLaw 2) 0 (1 + 2 * l) 1).toReal)
      (fun l : ℕ => (2 : ℝ) ^ (3 / 4 : ℝ) / (2 * Real.Gamma (3 / 4)) *
        ((1 + 2 * l : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have hQ := isProperLaw_uniformLaw 2
  have h := isEquivalent_toReal_strataSum_of_mem_isFinishingCriticalClass hQ
    ((isFinishingCriticalClass_uniformLaw_iff 2 {0}).2 (Or.inl rfl)) (R := 0) rfl
    (isSizePeriodMultiple_two 2) (j := 1)
    ⟨3, by rw [sizeSupport_upper_two]; exact ⟨rfl, le_rfl⟩, rfl⟩
  rw [classHeight_upper 2 one_le_two, Real.inv_four_div_Gamma_one_sub, sizePeriod_upper_two,
    sizeConstant_upper 2 one_le_two, show (1 : ZMod 2).val = 1 from rfl] at h
  refine h.congr_right (.of_forall fun l => ?_)
  have h2 : √(((2 : ℕ) : ℝ) * √2) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Nat.cast_two, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos, ← Real.rpow_mul two_pos.le]
    norm_num
  simp only [h2]
  rw [show -(1 + ((2 : ℝ) ^ 2)⁻¹) = -(5 / 4 : ℝ) by norm_num]
  push_cast
  ring

/-- For `m = 2`, from `A` every even size has probability zero. Here the grammar is
`twoClassChain 2`, with rules `A` and `B`, and the law `uniformLaw`. -/
theorem strataSum_upper_two_even {n : ℕ} (hn : n % 2 = 0) :
    (twoClassChain 2).strataSum (uniformLaw 2) 0 n 1 = 0 := by
  by_contra h
  have h1 : n ∈ (twoClassChain 2).sizeSupport (uniformLaw 2) 0 := pos_iff_ne_zero.2 h
  rw [sizeSupport_upper_two, Set.mem_ofPred_eq] at h1
  omega

/-! ### A chain with a rule that can also stop -/

open CriticalChainWitness in
/-- On `criticalChain` at the law `criticalChainLaw` every rule finishes with probability one. -/
theorem extinctionVector_criticalChainLaw (R : Fin 2) :
    criticalChain.extinctionVector criticalChainLaw R = 1 := by
  rw [extinctionVector_eq_toReal_mass isProperLaw_criticalChainLaw,
    LargestDerivationWitness.mass_criticalChainLaw, ENNReal.toReal_one]

open CriticalChainWitness in
/-- On `criticalChain` at the law `criticalChainLaw` the critical height of the rule `A` is two. -/
theorem criticalHeight_criticalChain : criticalChain.criticalHeight criticalChainLaw 0 = 2 := by
  have hQ := isProperLaw_criticalChainLaw
  have hM := meanMatrix_nonneg_of_isProperLaw hQ
  have hcl := isCriticalClass_criticalChainLaw
  have hC : ∀ C, IsCriticalClass (criticalChain.meanMatrix criticalChainLaw) C →
      C = {0} ∨ C = {1} := fun C hC => by
    obtain ⟨i, hi⟩ := hC.1.nonempty
    rw [IsClass.eq_of_mem hC.1 (hcl i).1 hi rfl]
    exact (Fin.exists_fin_two.1 ⟨i, rfl⟩).imp (congrArg _) (congrArg _)
  have h1 : classHeight (criticalChain.meanMatrix criticalChainLaw) {1} = 1 := by
    have h1 := one_le_classHeight hM (hcl 1)
    by_contra hne
    obtain ⟨C, hC', ⟨hCne, c, rfl, c', hc', h⟩, -⟩ :=
      exists_classAbove_of_two_le hM (C := {1}) (by omega)
    rcases hC C hC' with rfl | rfl
    · obtain rfl := Set.mem_singleton_iff.1 hc'
      exact reachable_criticalChainLaw.2 h
    · exact hCne rfl
  have hlt := classHeight_lt_of_classAbove hM (hcl 0) (hcl 1)
    ⟨fun h => zero_ne_one (Set.singleton_injective h), 0, rfl, 1, rfl,
      reachable_criticalChainLaw.1⟩
  rw [h1] at hlt
  rw [criticalHeight_eq_ruleHeight hQ extinctionVector_criticalChainLaw,
    ruleHeight_eq_classHeight hM (hcl 0) rfl]
  obtain ⟨C, hC', ⟨hCne, -⟩, hht⟩ := exists_classAbove_of_two_le hM hlt
  rcases hC C hC' with rfl | rfl
  · exact absurd rfl hCne
  · rw [← hht, h1]

open CriticalChainWitness in
/-- On `criticalChain` at the law `criticalChainLaw` the size constant of the rule `A` is
`2^{−1/4}`. -/
theorem sizeConstant_criticalChain :
    criticalChain.sizeConstant criticalChainLaw isProperLaw_criticalChainLaw 0 =
      (2 : ℝ) ^ (-(1 / 4) : ℝ) := by
  have hQ := isProperLaw_criticalChainLaw
  have hk := criticalHeight_criticalChain
  have h := Skeleton.tendsto_rpow_mul_measureReal_lt_nodeCount hQ (R := 0) (by rw [hk]; decide)
  rw [conditionedDerivPMF_eq_derivPMFOfConsistent hQ
    LargestDerivationWitness.mass_criticalChainLaw, hk,
    show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  have h' := tendsto_nhds_unique h
    LargestDerivationWitness.tendsto_rpow_mul_measureReal_lt_nodeCount
  exact (div_left_inj' (Real.Gamma_pos_of_pos (by norm_num)).ne').1 h'

end PricedGrammars.CriticalChainSizeLawWitness
