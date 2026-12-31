/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
public import PricedGrammars.Witness.PeriodTwoEnteredTwiceWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ReachedCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# A periodic class entered at two residues: the conditioned generation has no direction

Rules `R`, `A`, `B` with two productions each: `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`,
`B → ⟨A⟩⟨A⟩ | b`, every production at one half. The rules `A` and `B` form the one critical class,
of height one and period two; `R` reaches `A` by a walk of length one and by a walk of length two.
Along every residue class of the depth `n`, the law over `n` of the generation at depth `n`, given a
node there, converges weakly, and the limit is not the law of a random multiple of one vector.

## Main definitions

* `halfLaw` — the law, on the skeleton `PeriodTwoEnteredTwiceWitness.enteredPair`.
* `halfMatrix` — the mean matrix.

## Main results

* `not_exists_law_smul_residue` — the law is proper and its derivations finish, `{A, B}` is the one
  critical class, the critical height of `R` is one and the period two, `R` enters the class at both
  residues, and no residue class of the depth has a direction.

## Modeling decisions

* The rules are `0 = R`, `1 = A`, `2 = B` in `Fin 3`; the productions are indexed by `Fin 2`.
* The moduli are the multiples of the period.

## Scope

* One skeleton at one law.

## Tags

witness grammar, period, critical class, conditioned derivations, direction
-/

@[expose] public section

open PricedGrammars.PeriodTwoEnteredTwiceWitness Filter MeasureTheory PricedGrammars.DepthTail
  PricedGrammars.Skeleton
open scoped Topology ProbabilityTheory Matrix NNReal

namespace PricedGrammars.TwoEntriesDirectionWitness

/-- **The half-and-half law** on `enteredPair`: every production at one half. -/
noncomputable abbrev halfLaw : enteredPair.ProdFun := fun _ _ => 1 / 2

/-- The half-and-half law on `enteredPair` is proper. -/
theorem isProperLaw_halfLaw : enteredPair.IsProperLaw halfLaw := by
  refine ⟨fun R p => by norm_num [halfLaw], fun R => ?_⟩
  change ∑ _p : Fin 2, (1 / 2 : ℝ) = 1
  norm_num

/-- The half-and-half mean matrix, that of the half-and-half law on `enteredPair`: `R → A` and
`R → B` with mean one half, `A → B` and `B → A` with mean one. -/
noncomputable abbrev halfMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / 2, 1 / 2; 0, 0, 1; 0, 1, 0]

/-- The mean matrix of the half-and-half law on `enteredPair`. -/
theorem meanMatrix_halfLaw : enteredPair.meanMatrix halfLaw = halfMatrix := by
  ext R S
  rw [meanMatrix_apply, Fin.sum_univ_two]
  fin_cases R <;> fin_cases S <;> simp [halfLaw, halfMatrix]

/-- The entries of the half-and-half mean matrix are nonnegative. -/
theorem halfMatrix_nonneg : ∀ i j, 0 ≤ halfMatrix i j := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [halfMatrix]

/-- `A` reaches `B` in the half-and-half mean matrix. -/
theorem reachable_one_two : halfMatrix.Reachable 1 2 :=
  Matrix.reachable_of_apply_pos (by simp [halfMatrix])

/-- `B` reaches `A` in the half-and-half mean matrix. -/
theorem reachable_two_one : halfMatrix.Reachable 2 1 :=
  Matrix.reachable_of_apply_pos (by simp [halfMatrix])

/-- No rule reaches `R` in the half-and-half mean matrix. -/
theorem not_reachable_zero (i : Fin 3) : ¬ halfMatrix.Reachable i 0 := by
  rintro ⟨k, hk, hpos⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_] at hpos
  · exact lt_irrefl _ hpos
  · have : halfMatrix j 0 = 0 := by fin_cases j <;> simp [halfMatrix]
    rw [this, mul_zero]

/-- The half-and-half mean matrix has the positive fixed vector `𝟙`: its radius is one. -/
theorem realRadius_halfMatrix : halfMatrix.realRadius = 1 :=
  Matrix.realRadius_eq_of_mulVec_eq (A := halfMatrix) (v := fun _ => 1) (c := 1)
    halfMatrix_nonneg (fun _ => one_pos) zero_le_one (fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [halfMatrix]
      norm_num)

/-- `{A, B}` is the one critical class of the half-and-half mean matrix. -/
theorem isCriticalClass_iff (C : Set (Fin 3)) : IsCriticalClass halfMatrix C ↔ C = {1, 2} := by
  constructor
  · intro hC
    have h0 : (0 : Fin 3) ∉ C := fun h => not_reachable_zero 0 (hC.1.connected 0 h 0 h)
    have h1 : (1 : Fin 3) ∈ C ↔ (2 : Fin 3) ∈ C :=
      ⟨fun h => hC.1.maximal 2 ⟨1, h, reachable_two_one⟩ ⟨1, h, reachable_one_two⟩,
        fun h => hC.1.maximal 1 ⟨2, h, reachable_one_two⟩ ⟨2, h, reachable_two_one⟩⟩
    obtain ⟨x, hx⟩ := hC.1.nonempty
    have h12 : (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∈ C := by
      fin_cases x
      · exact absurd hx h0
      · exact ⟨hx, h1.1 hx⟩
      · exact ⟨h1.2 hx, hx⟩
    ext y
    fin_cases y
    · simpa using h0
    · simpa using h12.1
    · simpa using h12.2
  · rintro rfl
    refine ⟨⟨⟨1, by simp⟩, ?_, ?_⟩, ?_⟩
    · intro i hi j hj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      exacts [reachable_one_two.trans halfMatrix_nonneg reachable_two_one, reachable_one_two,
        reachable_two_one, reachable_two_one.trans halfMatrix_nonneg reachable_one_two]
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      fin_cases v
      · exact absurd hcv (not_reachable_zero c')
      · simp
      · simp
    · have h := Matrix.spectralRadius_blockOn_class (M := halfMatrix) (C := {1, 2}) (rho := 1)
        (u := fun i => if i = 0 then 0 else 1) halfMatrix_nonneg ⟨1, by simp⟩ one_pos
        (fun i hi => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
          rcases hi with rfl | rfl <;> simp)
        (fun i hi => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
          fin_cases i <;> simp_all)
        (by
          funext j
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
            one_mul, Matrix.blockOn, Matrix.of_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
          fin_cases j <;> simp)
      rw [h, ENNReal.ofReal_one]

/-- No critical class of the half-and-half mean matrix reaches another, there being one. -/
theorem noCriticalReach_halfMatrix : ∀ C C' : Set (Fin 3), IsCriticalClass halfMatrix C →
    IsCriticalClass halfMatrix C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ halfMatrix.Reachable c c' := fun C C' hC hC' hne =>
  absurd (((isCriticalClass_iff C).1 hC).trans ((isCriticalClass_iff C').1 hC').symm) hne

/-- `R` has critical height one in the half-and-half mean matrix. -/
theorem ruleHeight_zero_eq_one : ruleHeight halfMatrix 0 = 1 :=
  le_antisymm (ruleHeight_le_one_of_forall_not_reachable halfMatrix_nonneg
      noCriticalReach_halfMatrix 0)
    ((one_le_ruleHeight_iff halfMatrix_nonneg).2 ⟨{1, 2}, (isCriticalClass_iff _).2 rfl, 1, by simp,
      Matrix.reachable_of_apply_pos (by simp)⟩)

/-- Every derivation finishes at the half-and-half law on `enteredPair`. -/
theorem mass_halfLaw (hQ : enteredPair.IsProperLaw halfLaw) (T : Fin 3) :
    DerivationLaw.mass (enteredPair.rowsLaw halfLaw hQ) T = 1 := by
  obtain ⟨u, v, huv⟩ :=
    exists_isPerronFamily (enteredPair.offspringSystem halfLaw hQ.1).meanMatrix_nonneg
  refine (forall_mass_rowsLaw_eq_one_iff hQ).2 (exists_isDepthTailVector (u := u) (v := v)
    ⟨isProbabilistic_offspringSystem hQ, ?_, ?_, ?_⟩ huv).1 T
  · rw [meanMatrix_offspringSystem, meanMatrix_halfLaw]
    exact (ENNReal.toReal_eq_one_iff _).1 realRadius_halfMatrix
  · rw [meanMatrix_offspringSystem, meanMatrix_halfLaw]
    exact noCriticalReach_halfMatrix
  · intro C hC
    rw [meanMatrix_offspringSystem, meanMatrix_halfLaw] at hC
    obtain rfl := (isCriticalClass_iff C).1 hC
    refine ⟨1, by simp, (0 : Fin 2), 
      (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
    rw [Fin.sum_univ_three]
    simp [offspringSystem]

/-- The walks from `A` in the half-and-half mean matrix: at an even length they end at `A`, at an
odd length at `B`. -/
theorem halfMatrix_pow_one (k : ℕ) : (halfMatrix ^ k) 1 0 = 0 ∧
    (halfMatrix ^ k) 1 1 = (if Even k then 1 else 0) ∧
    (halfMatrix ^ k) 1 2 = (if Even k then 0 else 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, Nat.even_add_one]
    by_cases hk : Even k <;> simp [hk, halfMatrix]

/-- The class `{A, B}` of the half-and-half mean matrix has period two. -/
theorem isPeriod_two : (halfMatrix.submatrix (Subtype.val : ({1, 2} : Set (Fin 3)) → Fin 3)
    Subtype.val).IsPeriod ⟨1, by simp⟩ 2 := by
  have hC := ((isCriticalClass_iff {1, 2}).2 rfl).1
  refine ⟨two_pos, fun k hk => ?_, fun e _ he => he 2 ?_⟩
  · have h := hk.trans_le (Matrix.pow_submatrix_le halfMatrix_nonneg
      Subtype.val_injective k _ _)
    change 0 < (halfMatrix ^ k) 1 1 at h
    rw [(halfMatrix_pow_one k).2.1] at h
    by_contra hcon
    rw [if_neg fun hev => hcon hev.two_dvd] at h
    exact lt_irrefl _ h
  · refine hC.pow_pos_submatrix halfMatrix_nonneg 2 _ _ ?_
    change 0 < (halfMatrix ^ 2) 1 1
    rw [(halfMatrix_pow_one 2).2.1, if_pos even_two]
    exact one_pos

/-- One step of the offspring system of the half-and-half law on `enteredPair`: at `R` the mean of
the values at `A` and `B`. -/
theorem evalReal_zero (hQ : enteredPair.IsProperLaw halfLaw) (x : Fin 3 → ℝ) :
    (enteredPair.offspringSystem halfLaw hQ.1).evalReal x 0 = 1 / 2 * (x 1 + x 2) := by
  change ∑ p : Fin 2, (1 / 2 : ℝ) * ∏ S, x S ^ enteredPair.mult 0 p S = _
  simp only [Fin.sum_univ_two, Fin.prod_univ_three]
  simp
  ring

/-- One step of the offspring system of the half-and-half law on `enteredPair`, at `A`. -/
theorem evalReal_one (hQ : enteredPair.IsProperLaw halfLaw) (x : Fin 3 → ℝ) :
    (enteredPair.offspringSystem halfLaw hQ.1).evalReal x 1 = 1 / 2 * (x 2 ^ 2 + 1) := by
  change ∑ p : Fin 2, (1 / 2 : ℝ) * ∏ S, x S ^ enteredPair.mult 1 p S = _
  simp only [Fin.sum_univ_two, Fin.prod_univ_three]
  simp
  ring

/-- One step of the offspring system of the half-and-half law on `enteredPair`, at `B`. -/
theorem evalReal_two (hQ : enteredPair.IsProperLaw halfLaw) (x : Fin 3 → ℝ) :
    (enteredPair.offspringSystem halfLaw hQ.1).evalReal x 2 = 1 / 2 * (x 1 ^ 2 + 1) := by
  change ∑ p : Fin 2, (1 / 2 : ℝ) * ∏ S, x S ^ enteredPair.mult 2 p S = _
  simp only [Fin.sum_univ_two, Fin.prod_univ_three]
  simp
  ring

/-- **The iterates at `R` read the starts at `A` and `B` symmetrically**: after `n + 1` steps the
value at `R` is the mean of the `n`-th iterates of `s ↦ (s² + 1) / 2` from the two starts, for the
half-and-half law on `enteredPair`. -/
theorem iterate_evalReal_zero (hQ : enteredPair.IsProperLaw halfLaw) (x : Fin 3 → ℝ) (n : ℕ) :
    (enteredPair.offspringSystem halfLaw hQ.1).evalReal^[n + 1] x 0 =
      1 / 2 * ((fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 1) +
        (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 2)) := by
  obtain ⟨F, hF⟩ : ∃ F, F = (enteredPair.offspringSystem halfLaw hQ.1).evalReal := ⟨_, rfl⟩
  have h1 : ∀ y, F y 1 = 1 / 2 * (y 2 ^ 2 + 1) := hF ▸ evalReal_one hQ
  have h2 : ∀ y, F y 2 = 1 / 2 * (y 1 ^ 2 + 1) := hF ▸ evalReal_two hQ
  have key : ∀ n, (F^[n] x 1 = (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 1) ∧
        F^[n] x 2 = (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 2)) ∨
      (F^[n] x 1 = (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 2) ∧
        F^[n] x 2 = (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] (x 1)) := by
    intro n
    induction n with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply', h1, h2]
      rcases ih with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr ⟨by rw [e2], by rw [e1]⟩
      · exact Or.inl ⟨by rw [e2], by rw [e1]⟩
  rw [← hF, Function.iterate_succ_apply', hF, evalReal_zero hQ, ← hF]
  rcases key n with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, add_comm]

/-- **One rule against all rules.** At `R`, one minus the iterate from the start `expStart` that
counts one of the rules `A`, `B` is half of one minus the iterate from the start that counts every
rule, for the half-and-half law on `enteredPair`. -/
theorem one_sub_iterate_expStart_single (hQ : enteredPair.IsProperLaw halfLaw) {T : Fin 3}
    (hT : T ≠ 0) (t : ℝ) (n : ℕ) :
    1 - (enteredPair.offspringSystem halfLaw hQ.1).evalReal^[n + 1]
        (expStart t (Pi.single T 1) (n + 1)) 0 =
      1 / 2 * (1 - (enteredPair.offspringSystem halfLaw hQ.1).evalReal^[n + 1]
        (expStart t (fun _ => 1) (n + 1)) 0) := by
  have hfix : (fun s : ℝ => 1 / 2 * (s ^ 2 + 1))^[n] 1 = 1 :=
    Function.iterate_fixed (by norm_num) n
  have hs : ∀ S : Fin 3, expStart t (Pi.single T 1) (n + 1) S =
      if S = T then expStart t (fun _ => 1) (n + 1) S else 1 := fun S => by
    change Real.exp (-(t * (Pi.single T (1 : ℝ) : Fin 3 → ℝ) S) / ((n + 1 : ℕ) : ℝ)) = _
    by_cases hS : S = T
    · rw [if_pos hS, hS, Pi.single_eq_same]
      rfl
    · rw [if_neg hS, Pi.single_eq_of_ne hS, mul_zero, neg_zero, zero_div, Real.exp_zero]
  have he : expStart t (fun _ : Fin 3 => 1) (n + 1) 1 =
    expStart t (fun _ : Fin 3 => 1) (n + 1) 2 := rfl
  rw [iterate_evalReal_zero hQ, iterate_evalReal_zero hQ, hs 1, hs 2]
  fin_cases T
  · exact absurd rfl hT
  · simp only [Fin.mk_one, Fin.reduceEq, if_true, if_false, hfix, he]
    ring
  · simp only [Fin.reduceFinMk, Fin.reduceEq, if_true, if_false, hfix, he]
    ring

open scoped Classical in
/-- **A critical class of period two entered at two residues: no direction.** On the skeleton
`R → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b` with every production at one half (the
half-and-half law on `enteredPair`): the law is proper and its derivations all finish; `{A, B}` is
the one critical class; `R` has critical height one and the class period two; `R` reaches `A` by a
walk of length one and by a walk of length two. For every modulus `H ≥ 1` that the period divides
and every residue `r`, the law of `gen_n / n` from `R` given a node at depth `n` converges weakly
along the depths `n ≡ r` modulo `H`, and the limit is not the law of `W • u` for any random `W ≥ 0`
and any vector `u ≥ 0`. -/
theorem not_exists_law_smul_residue :
    enteredPair.IsProperLaw halfLaw ∧
    (∀ (hQ : enteredPair.IsProperLaw halfLaw) (T : Fin 3),
      DerivationLaw.mass (enteredPair.rowsLaw halfLaw hQ) T = 1) ∧
    (∀ C : Set (Fin 3), IsCriticalClass (enteredPair.meanMatrix halfLaw) C ↔ C = {1, 2}) ∧
    ruleHeight (enteredPair.meanMatrix halfLaw) 0 = 1 ∧
    ((enteredPair.meanMatrix halfLaw).submatrix (Subtype.val : ({1, 2} : Set (Fin 3)) → Fin 3)
      Subtype.val).IsPeriod ⟨1, by simp⟩ 2 ∧
    0 < (enteredPair.meanMatrix halfLaw ^ 1) 0 1 ∧ 0 < (enteredPair.meanMatrix halfLaw ^ 2) 0 1 ∧
    ∀ (hQ : enteredPair.IsProperLaw halfLaw)
      (hcons : ∀ T, DerivationLaw.mass (enteredPair.rowsLaw halfLaw hQ) T = 1)
      (H : ℕ) [NeZero H], 2 ∣ H → ∀ r : ZMod H,
      ∃ ν : ℕ → ProbabilityMeasure (Fin 3 → ℝ≥0),
        (∀ n, (ν n : Measure (Fin 3 → ℝ≥0)) =
          ((CriticalSize.derivPMFOfConsistent (enteredPair.rowsLaw halfLaw hQ) hcons
            0).toMeasure[|{τ | n < DerivationLaw.height τ}]).map
            (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
        ∃ μ₀ : ProbabilityMeasure (Fin 3 → ℝ≥0),
          Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) ∧
          ¬ ∃ μW : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x) ∧
            ∃ u : Fin 3 → ℝ, (∀ S, 0 ≤ u S) ∧ (μ₀ : Measure (Fin 3 → ℝ≥0)) =
              (μW : Measure ℝ).map (fun x S => (x * u S).toNNReal) := by
  rw [meanMatrix_halfLaw]
  refine ⟨isProperLaw_halfLaw, mass_halfLaw, isCriticalClass_iff, ruleHeight_zero_eq_one, ?_, ?_,
    ?_, ?_⟩
  · convert isPeriod_two
  · simp [halfMatrix]
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    simp [halfMatrix]
  intro hQ hcons H _ hdvd r
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish halfLaw hQ hcons
  have hM := meanMatrix_halfLaw
  have hR : ruleHeight (enteredPair.meanMatrix halfLaw) 0 = 0 + 1 := hM ▸ ruleHeight_zero_eq_one
  obtain ⟨κ, hκ, -, -⟩ := exists_isTailVector_of_finish halfLaw hQ hcons 0
  have hH : ∀ C : Set (Fin 3), IsCriticalClass (enteredPair.meanMatrix halfLaw) C →
      (∀ c ∈ C, ruleHeight (enteredPair.meanMatrix halfLaw) c = 1) →
      (∃ c ∈ C, (enteredPair.meanMatrix halfLaw).Reachable 0 c) → ∃ (c₀ : C) (h : ℕ),
        ((enteredPair.meanMatrix halfLaw).submatrix (Subtype.val : C → Fin 3)
          Subtype.val).IsPeriod c₀ h ∧ h ∣ H := by
    intro C hC _ _
    rw [hM] at hC ⊢
    obtain rfl := (isCriticalClass_iff C).1 hC
    exact ⟨⟨1, by simp⟩, 2, by convert isPeriod_two, hdvd⟩
  have hprofile := fun (w : Fin 3 → ℝ) (hw : ∀ S, 0 ≤ w S) (t : ℝ) (ht : 0 ≤ t) =>
    exists_isTransformLimit_reachedSystem_depthUnrolledMod hF hrad hBR (R := 0) H hH hR.ge (j := 0)
      hR.le hw r ht
  obtain ⟨ν, hν, μ₀, hlim, hμ₀⟩ := exists_tendsto_law_derivCensus_div_of_tendsto_laplace hQ hcons
    (R := 0) hR.ge H r fun w hw t ht => by
      obtain ⟨K, -, hK⟩ := hprofile w hw t ht
      exact ⟨_, tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR inf_le_left hK⟩
  refine ⟨ν, hν, μ₀, hlim, ?_⟩
  rintro ⟨μW, hW, u, hu, hray⟩
  -- the transform of the limit reads the vector through one number
  have hψ : ∀ (w : Fin 3 → ℝ) (t : ℝ),
      ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (Fin 3 → ℝ≥0)) =
        ∫ x, Real.exp (-(t * (w ⬝ᵥ u)) * x) ∂(μW : Measure ℝ) := fun w t => by
    have h := integral_exp_neg_dotProduct_map_smul hW hu (t • w)
    simp only [smul_dotProduct, smul_eq_mul] at h
    rw [hray]
    exact h
  -- one of the rules `A`, `B` against all rules
  have hhalf : ∀ T : Fin 3, T ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      ∫ x, Real.exp (-(t * ((Pi.single T (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ fun S => (x S : ℝ))))
          ∂(μ₀ : Measure (Fin 3 → ℝ≥0)) =
        1 / 2 + 1 / 2 * ∫ x, Real.exp (-(t * ((fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ fun S => (x S : ℝ))))
          ∂(μ₀ : Measure (Fin 3 → ℝ≥0)) := by
    intro T hT t ht
    obtain ⟨K, -, hK⟩ := hprofile (fun _ => 1) (fun _ => zero_le_one) t ht
    have hw : ∀ S, 0 ≤ (Pi.single T (1 : ℝ) : Fin 3 → ℝ) S := fun S => by
      by_cases hS : S = T
      · rw [hS, Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hS]
    have hK' := (hK.const_mul (1 / 2)).congr' (f₂ := fun n : ℕ =>
      (1 - (enteredPair.offspringSystem halfLaw hQ.1).evalReal^[n] (expStart t (Pi.single T 1) n) 0)
        /
        Real.decayScale ((1 / 2 : ℝ) ^ 0) n) (by
      filter_upwards [Filter.mem_inf_of_left (Ioi_mem_atTop 0)] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 0 < n := hn; omega⟩
      rw [one_sub_iterate_expStart_single hQ hT, mul_div_assoc])
    rw [hμ₀ _ hw t ht _ (tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR
        inf_le_left hK'),
      hμ₀ _ (fun _ => zero_le_one) t ht _ (tendsto_integral_exp_neg_derivCensus hQ hcons
        (fun _ => zero_le_one) ht hκ hR inf_le_left hK)]
    ring
  -- in the pairing with the tail vector the transform falls below one half
  have hthird : ∫ x, Real.exp (-(2 * (κ ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (Fin 3 → ℝ≥0)) =
      1 / 3 := by
    rw [hμ₀ κ hκ.nonneg 2 zero_le_two _ ((tendsto_laplace_cond_lt_height_tailVector halfLaw hQ
      hcons hκ hR zero_le_two).mono_left inf_le_left)]
    norm_num
  have hκu : 0 ≤ κ ⬝ᵥ u := Finset.sum_nonneg fun S _ => mul_nonneg (hκ.nonneg S) (hu S)
  have hzero : ∀ T : Fin 3, T ≠ 0 → u T = 0 := by
    intro T hT
    by_contra hne
    have hpos : 0 < u T := (hu T).lt_of_ne (Ne.symm hne)
    have h1 := hhalf T hT (2 * (κ ⬝ᵥ u) / u T) (by positivity)
    rw [hψ, single_one_dotProduct, div_mul_cancel₀ _ hne, ← hψ, hthird] at h1
    have h2 : 0 ≤ ∫ x, Real.exp (-(2 * (κ ⬝ᵥ u) / u T *
        ((fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (Fin 3 → ℝ≥0)) :=
      integral_nonneg fun x => (Real.exp_pos _).le
    linarith
  have h1 : u 1 = 0 := hzero 1 (by decide)
  have h2 : u 2 = 0 := hzero 2 (by decide)
  have h3 := hhalf 1 (by decide) (2 * κ 0) (mul_nonneg zero_le_two (hκ.nonneg 0))
  rw [hψ, hψ, single_one_dotProduct, h1] at h3
  have h4 : 2 * κ 0 * ((fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ u) = 2 * (κ ⬝ᵥ u) := by
    simp only [dotProduct, Fin.sum_univ_three, h1, h2]
    ring
  rw [h4, ← hψ, hthird] at h3
  simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at h3
  norm_num at h3

end PricedGrammars.TwoEntriesDirectionWitness
