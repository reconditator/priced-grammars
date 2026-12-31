/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# Witness: a start rule above a class of period two

The grammar `S → ⟨A⟩ | s`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at a critical law, whose one critical
class `{A, B}` has period two. Given a node at depth `n`, the transform of the count of `A` at depth
`n` over `n` has different limits along the odd and along the even depths.

## Main definitions

* `startedPair`, `startedPairLaw` — the skeleton and the law.
* `startedPairMatrix` — the mean matrix.
* `transformA` — the transform read.

## Main results

* `eq_one_iff_odd_of_derivCensus_ne_zero`: parity on the witness.
* `not_exists_tendsto_transform`: no limit of the conditioned generation along all depths, at a
  periodic critical class.
* `not_exists_tendsto_pow_mulVec`: the powers of the mean matrix read against the same vector do not
  converge.

## Modeling decisions

* The rules are `0 = S`, `1 = A`, `2 = B` in `Fin 3`; production `0` is the one with references.

## Scope

* One grammar at one law.

## Tags

witness, grammar, period, conditioned generation
-/

@[expose] public section

open PricedGrammars.DepthTail Filter PricedGrammars.Skeleton MeasureTheory
open scoped Matrix Topology ProbabilityTheory

namespace PricedGrammars.StartedPairWitness

/-- **A start rule above the alternating pair**: rules `0 = S`, `1 = A`, `2 = B`, each with two
productions; `S → ⟨A⟩` and `S → s`, `A → ⟨B⟩⟨B⟩` and `A → a`, `B → ⟨A⟩` and `B → b` (the production
`0` is the one with references). -/
abbrev startedPair : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 then
    (if R = 1 then (if S = 2 then 2 else 0) else (if S = 1 then 1 else 0)) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness law**: `(1/2, 1/2)` at `S`, `(1, 0)` at `A`, `(1/2, 1/2)` at `B`. -/
noncomputable abbrev startedPairLaw : startedPair.ProdFun :=
  fun R p => if R = 1 then (if (p : ℕ) = 0 then 1 else 0) else 1 / 2

/-- The mean matrix of the witness: `S → A` with mean `1/2`, `A → B` with mean `2`, `B → A` with
mean `1/2`. -/
noncomputable abbrev startedPairMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = 1 then (if j = 2 then 2 else 0) else (if j = 1 then 1 / 2 else 0)

/-- The entries of the mean matrix of the witness. -/
theorem startedPairMatrix_apply (i j : Fin 3) :
    startedPairMatrix i j = if i =
      1 then (if j = 2 then 2 else 0) else (if j = 1 then 1 / 2 else 0) := rfl

/-- The mean matrix of the witness law. -/
theorem meanMatrix_startedPairLaw : startedPair.meanMatrix startedPairLaw = startedPairMatrix := by
  ext R S
  rw [meanMatrix_apply, Fin.sum_univ_two, startedPairMatrix_apply]
  by_cases hR : R = 1 <;> by_cases hS2 : S = 2 <;> by_cases hS1 : S = 1 <;>
    simp [startedPairLaw, hR, hS1, hS2]

/-- The mean matrix of the witness is nonnegative. -/
theorem startedPairMatrix_nonneg : ∀ i j, 0 ≤ startedPairMatrix i j := fun i j => by
  rw [startedPairMatrix_apply]
  split_ifs <;> norm_num

/-- No walk of positive length ends at the start rule of the witness. -/
theorem startedPairMatrix_pow_col_zero (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    (startedPairMatrix ^ k) i 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : startedPairMatrix j 0 = 0 := by
    rw [startedPairMatrix_apply]
    simp
  rw [this, mul_zero]

/-- No rule of the witness reaches the start rule. -/
theorem not_reachable_zero (i : Fin 3) : ¬ Matrix.Reachable startedPairMatrix i 0 :=
    fun ⟨k, hk, hpos⟩ => by
  rw [startedPairMatrix_pow_col_zero k hk i] at hpos
  exact lt_irrefl _ hpos

/-- `A` reaches `B` in the mean matrix of the witness. -/
theorem reachable_one_two : Matrix.Reachable startedPairMatrix 1 2 :=
  Matrix.reachable_of_apply_pos (by rw [startedPairMatrix_apply]; norm_num)

/-- `B` reaches `A` in the mean matrix of the witness. -/
theorem reachable_two_one : Matrix.Reachable startedPairMatrix 2 1 :=
  Matrix.reachable_of_apply_pos (by
    rw [startedPairMatrix_apply, if_neg (by decide : (2 : Fin 3) ≠ 1), if_pos rfl]; norm_num)

/-- The only class of the witness is `{A, B}`. -/
theorem isClass_iff (C : Set (Fin 3)) : startedPairMatrix.IsClass C ↔ C = {1, 2} := by
  constructor
  · intro hC
    have h0 : (0 : Fin 3) ∉ C := fun h => not_reachable_zero 0 (hC.connected 0 h 0 h)
    have h1 : (1 : Fin 3) ∈ C ↔ (2 : Fin 3) ∈ C :=
      ⟨fun h => hC.maximal 2 ⟨1, h, reachable_two_one⟩ ⟨1, h, reachable_one_two⟩,
        fun h => hC.maximal 1 ⟨2, h, reachable_one_two⟩ ⟨2, h, reachable_two_one⟩⟩
    obtain ⟨x, hx⟩ := hC.nonempty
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
    have r11 := Matrix.Reachable.trans startedPairMatrix_nonneg reachable_one_two reachable_two_one
    have r22 := Matrix.Reachable.trans startedPairMatrix_nonneg reachable_two_one reachable_one_two
    refine ⟨⟨1, by simp⟩, ?_, ?_⟩
    · intro i hi j hj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      exacts [r11, reachable_one_two, reachable_two_one, r22]
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      fin_cases v
      · exact absurd hcv (not_reachable_zero c')
      · simp
      · simp

/-- `{A, B}` is the one critical class of the witness. -/
theorem isCriticalClass_iff (C : Set (Fin 3)) : IsCriticalClass startedPairMatrix C ↔ C = {1, 2} :=
    by
  constructor
  · exact fun hC => (isClass_iff C).1 hC.1
  · rintro rfl
    refine ⟨(isClass_iff _).2 rfl, ?_⟩
    have h := Matrix.spectralRadius_blockOn_class (M := startedPairMatrix) (C := {1, 2}) (rho := 1)
      (u := fun i => if i = 1 then 1 / 4 else if i = 2 then 1 / 2 else 0) startedPairMatrix_nonneg
      ⟨1, by simp⟩ one_pos
      (fun i hi => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl
        · norm_num
        · rw [if_neg (by decide : (2 : Fin 3) ≠ 1), if_pos rfl]; norm_num)
      (fun i hi => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
        simp [hi.1, hi.2])
      (by
        funext j
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          one_mul, Matrix.blockOn, Matrix.of_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases hj2 : j = 2 <;> by_cases hj1 : j = 1 <;> simp [hj1, hj2] <;> norm_num)
    rw [h, ENNReal.ofReal_one]

/-- The mean matrix of the witness has spectral radius one. -/
theorem spectralRadius_startedPairMatrix : spectralRadius ℂ (startedPairMatrix.map Complex.ofReal) =
    1 := by
  have h := Matrix.realRadius_eq_of_mulVec_eq (A := startedPairMatrix)
    (v := fun i => if i = 1 then 2 else 1)
    (c := 1) startedPairMatrix_nonneg (fun i => by split_ifs <;> norm_num) zero_le_one
    (fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, startedPairMatrix_apply]
      by_cases hi : i = 1 <;> simp [hi])
  exact (ENNReal.toReal_eq_one_iff _).1 h

/-- The witness law is proper. -/
theorem isProperLaw_startedPairLaw : startedPair.IsProperLaw startedPairLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [startedPairLaw]
  · change ∑ p : Fin 2, startedPairLaw R p = 1
    fin_cases R <;> norm_num [startedPairLaw, Fin.sum_univ_two]

/-- **Parity on the witness.** A rule present at depth `n` of a derivation rooted at `R` is `A`
exactly when `n` plus the parity of the root (one at `A`, zero at `S` and `B`) is odd. -/
theorem eq_one_iff_odd_of_derivCensus_ne_zero {R : Fin 3} (τ : startedPair.Derivation R) (n : ℕ)
    (T : Fin 3) (h : DerivationLaw.derivCensus τ n T ≠ 0) :
    (T = 1 ↔ Odd (n + if R = 1 then 1 else 0)) := by
  induction τ generalizing n T with
  | @node R p ch ih =>
    cases n with
    | zero =>
      rw [DerivationLaw.derivCensus_zero] at h
      have hTR : T = R := by
        by_contra hne
        exact h (by simp [DerivationLaw.single, hne])
      subst hTR
      by_cases hT : T = 1 <;> simp [hT]
    | succ n =>
      rw [DerivationLaw.derivCensus_node_succ, Finset.sum_apply] at h
      obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finset.sum_apply] at hU
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
      have hm : 0 < startedPair.mult R p U := lt_of_le_of_lt (Nat.zero_le _) i.2
      have key : (Odd (n + if U = 1 then 1 else 0) ↔ Odd (n + 1 + if R = 1 then 1 else 0)) := by
        by_cases hR : R = 1
        · have hU2 : U = 2 := by
            by_contra hne
            simp [hR, hne] at hm
          simp [hR, hU2, Nat.odd_add_one, parity_simps]
        · have hU1 : U = 1 := by
            by_contra hne
            simp [hR, hne] at hm
          simp [hR, hU1]
      rw [ih U i n T hi, key]

open scoped Classical in
/-- No critical class of the witness law reaches another. -/
theorem noCriticalReach_startedPairLaw : ∀ C C' : Set (Fin 3),
    IsCriticalClass (startedPair.meanMatrix startedPairLaw) C →
    IsCriticalClass (startedPair.meanMatrix startedPairLaw) C' → C ≠ C' →
    ∀ c ∈ C, ∀ c' ∈ C', ¬ (startedPair.meanMatrix startedPairLaw).Reachable c c' := by
  intro C C' hC hC' hne
  rw [meanMatrix_startedPairLaw] at hC hC'
  exact absurd (((isCriticalClass_iff C).1 hC).trans ((isCriticalClass_iff C').1 hC').symm) hne

open scoped Classical in
/-- Each critical class of the witness law has a production of positive probability with two
references into it. -/
theorem branching_startedPairLaw : ∀ C : Set (Fin 3),
    IsCriticalClass (startedPair.meanMatrix startedPairLaw) C → ∃ R ∈ C, ∃ p,
      0 < startedPairLaw R p ∧ 2 ≤ ∑ S, if S ∈ C then startedPair.mult R p S else 0 := by
  intro C hC
  rw [meanMatrix_startedPairLaw] at hC
  obtain rfl := (isCriticalClass_iff C).1 hC
  refine ⟨1, by simp, (0 : Fin 2), by norm_num [startedPairLaw], ?_⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Fin.sum_univ_three]
  simp [h01, h02, h12]

open scoped Classical in
/-- The offspring system of the witness law is reducible critical. -/
theorem reducibleCritical_startedPairLaw :
    ReducibleCritical (startedPair.offspringSystem startedPairLaw isProperLaw_startedPairLaw.1) :=
  ⟨Skeleton.isProbabilistic_offspringSystem isProperLaw_startedPairLaw, by
    rw [Skeleton.meanMatrix_offspringSystem, meanMatrix_startedPairLaw];
      exact spectralRadius_startedPairMatrix,
    noCriticalReach_startedPairLaw, branching_startedPairLaw⟩

/-- Every derivation of the witness finishes under the witness law. -/
theorem mass_startedPairLaw (T : Fin 3) :
    DerivationLaw.mass (startedPair.rowsLaw startedPairLaw isProperLaw_startedPairLaw) T = 1 := by
  have hQ := isProperLaw_startedPairLaw
  have hF := reducibleCritical_startedPairLaw
  obtain ⟨u, v, huv⟩ :=
    exists_isPerronFamily (startedPair.offspringSystem startedPairLaw hQ.1).meanMatrix_nonneg
  exact (Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).2 (exists_isDepthTailVector hF huv).1 T

/-- On the witness, from the start rule, a generation at even depth holds no `A`, and one at odd
depth holds only `A`s. -/
theorem derivCensus_parity (τ : startedPair.Derivation 0) (n : ℕ) :
    (Even n → DerivationLaw.derivCensus τ n 1 = 0) ∧
    (Odd n → ∀ T, T ≠ 1 → DerivationLaw.derivCensus τ n T = 0) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun he => ?_, fun ho T hT => ?_⟩
  · by_contra h
    have := (eq_one_iff_odd_of_derivCensus_ne_zero τ n 1 h).1 rfl
    rw [if_neg h01, add_zero] at this
    exact (Nat.not_even_iff_odd.2 this) he
  · by_contra h
    exact hT ((eq_one_iff_odd_of_derivCensus_ne_zero τ n T h).2
      (by rw [if_neg h01, add_zero]; exact ho))

/-- The Laplace transform at `t` of the number of `A`s at depth `n` over `n`, given a node at depth
`n`, from the start rule, under the witness law; at `n = 0` the quotient is `0`. -/
noncomputable def transformA (hQ : startedPair.IsProperLaw startedPairLaw)
    (hcons : ∀ T, DerivationLaw.mass (startedPair.rowsLaw startedPairLaw hQ) T = 1) (t : ℝ)
    (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-t * x) ∂
    ((CriticalSize.derivPMFOfConsistent (startedPair.rowsLaw startedPairLaw hQ) hcons
      0).toMeasure[|{τ | n < DerivationLaw.height τ}]).map
      (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ
        (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0) / n)

open scoped Classical in
/-- **No limit along all depths at a periodic critical class.** On the skeleton `S → ⟨A⟩ | s`,
`A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at the law `(1/2, 1/2)`, `(1, 0)`, `(1/2, 1/2)`: the law is proper,
its mean matrix has spectral radius one, `{A, B}` is its one critical class, the class has a
production with two references into it, every derivation finishes; from `S`, a generation at even
depth holds no `A` and one at odd depth only `A`s. Given a node at depth `n`, the transform at every
`t ≥ 0` of the number of `A`s over `n` tends to `1 / (1 + c t)` along the odd depths, for a constant
`c > 0`, and to `1` along the even depths; for `t > 0` it has no limit. -/
theorem not_exists_tendsto_transform :
    startedPair.IsProperLaw startedPairLaw ∧
    spectralRadius ℂ ((startedPair.meanMatrix startedPairLaw).map Complex.ofReal) = 1 ∧
    (∀ C : Set (Fin 3), IsCriticalClass (startedPair.meanMatrix startedPairLaw) C ↔ C = {1, 2}) ∧
    (∀ C : Set (Fin 3), IsCriticalClass (startedPair.meanMatrix startedPairLaw) C → ∃ R ∈ C, ∃ p,
      0 < startedPairLaw R p ∧ 2 ≤ ∑ S, if S ∈ C then startedPair.mult R p S else 0) ∧
    (∀ (hQ : startedPair.IsProperLaw startedPairLaw) (T : Fin 3),
      DerivationLaw.mass (startedPair.rowsLaw startedPairLaw hQ) T = 1) ∧
    (∀ (τ : startedPair.Derivation 0) (n : ℕ),
      (Even n → DerivationLaw.derivCensus τ n 1 = 0) ∧
      (Odd n → ∀ T, T ≠ 1 → DerivationLaw.derivCensus τ n T = 0)) ∧
    ∀ (hQ : startedPair.IsProperLaw startedPairLaw)
      (hcons : ∀ T, DerivationLaw.mass (startedPair.rowsLaw startedPairLaw hQ) T = 1),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m + 1)) atTop (𝓝 (1 / (1 + c * t))) ∧
        Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m)) atTop (𝓝 1) ∧
        (0 < t → ¬ ∃ ℓ : ℝ, Tendsto (fun n : ℕ => transformA hQ hcons t n) atTop (𝓝 ℓ)) := by
  refine ⟨isProperLaw_startedPairLaw, by
    rw [meanMatrix_startedPairLaw]; exact spectralRadius_startedPairMatrix,
    fun C => by rw [meanMatrix_startedPairLaw]; exact isCriticalClass_iff C,
    branching_startedPairLaw, fun _ => mass_startedPairLaw, derivCensus_parity,
    fun hQ hcons => ?_⟩
  have hF := reducibleCritical_startedPairLaw
  obtain ⟨u, v, κ, vt, ut, huv, hκ, hpos, hvt, hut⟩ := exists_perron_depthTail_entrance_vectors hF
  have hcrit : IsCriticalClass (startedPair.meanMatrix startedPairLaw) {1, 2} := by
    rw [meanMatrix_startedPairLaw]; exact (isCriticalClass_iff _).2 rfl
  have hr12 : (startedPair.meanMatrix startedPairLaw).Reachable 1 2 := by
    rw [meanMatrix_startedPairLaw]; exact reachable_one_two
  have hr01 : (startedPair.meanMatrix startedPairLaw).Reachable 0 1 := by
    rw [meanMatrix_startedPairLaw]
    exact Matrix.reachable_of_apply_pos (by
      rw [startedPairMatrix_apply, if_neg (by decide : (0 : Fin 3) ≠ 1), if_pos rfl]; norm_num)
  have hκ1 : 0 < κ 1 := (hpos 1).2 ⟨{1, 2}, hcrit, 2, by simp, hr12⟩
  have hκ0 : 0 < κ 0 := (hpos 0).2 ⟨{1, 2}, hcrit, 1, by simp, hr01⟩
  have hg := (Skeleton.classMixMean_depthTailVector_rowsLaw_eq_one startedPair startedPairLaw hQ
    (by rw [meanMatrix_startedPairLaw]; exact spectralRadius_startedPairMatrix)
      noCriticalReach_startedPairLaw
    branching_startedPairLaw u v huv κ hκ ut hut).2.2 vt hvt hcons 0 hκ0
  refine ⟨(κ 1)⁻¹, inv_pos.2 hκ1, fun t ht => ?_⟩
  have hmap : ∀ (w' : Fin 3 → ℝ) (s : ℝ) (n : ℕ), ∫ x, Real.exp (-s * x) ∂
      ((CriticalSize.derivPMFOfConsistent (startedPair.rowsLaw startedPairLaw hQ) hcons
        0).toMeasure[|{τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w' / n) =
      ∫ τ, Real.exp (-s * ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w' / n)) ∂
        (CriticalSize.derivPMFOfConsistent (startedPair.rowsLaw startedPairLaw hQ) hcons
          0).toMeasure[|{τ | n < DerivationLaw.height τ}] := fun w' s n =>
    integral_map Measurable.of_discrete.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have he1 : ∀ (τ : startedPair.Derivation 0) (n : ℕ),
      (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ
        (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0) =
      (DerivationLaw.derivCensus τ n 1 : ℝ) := fun τ n => by
    simp [dotProduct]
  have hodd : ∀ m : ℕ, transformA hQ hcons t (2 * m + 1) = ∫ x, Real.exp (-(t * (κ 1)⁻¹) * x) ∂
      ((CriticalSize.derivPMFOfConsistent (startedPair.rowsLaw startedPairLaw hQ) hcons
        0).toMeasure[|{τ | 2 * m + 1 < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ⬝ᵥ κ /
          ((2 * m + 1 : ℕ) : ℝ)) := fun m => by
    unfold transformA
    rw [hmap, hmap]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hp := (derivCensus_parity τ (2 * m + 1)).2 (odd_two_mul_add_one m)
    have h0 := hp 0 (by decide)
    have h2 := hp 2 (by decide)
    have e2 : (fun S => (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ⬝ᵥ κ =
        (DerivationLaw.derivCensus τ (2 * m + 1) 1 : ℝ) * κ 1 := by
      simp only [dotProduct, Fin.sum_univ_three, h0, h2, Nat.cast_zero, zero_mul, zero_add,
        add_zero]
    have hk : (κ 1)⁻¹ * κ 1 = 1 := inv_mul_cancel₀ hκ1.ne'
    change Real.exp _ = Real.exp _
    rw [he1, e2]
    congr 1
    linear_combination (t * ((DerivationLaw.derivCensus τ (2 * m + 1) 1 : ℕ) : ℝ) /
      ((2 * m + 1 : ℕ) : ℝ)) * hk
  have heven : ∀ m : ℕ, transformA hQ hcons t (2 * m) = ∫ x, Real.exp (-0 * x) ∂
      ((CriticalSize.derivPMFOfConsistent (startedPair.rowsLaw startedPairLaw hQ) hcons
        0).toMeasure[|{τ | 2 * m < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ⬝ᵥ κ /
          ((2 * m : ℕ) : ℝ)) := fun m => by
    unfold transformA
    rw [hmap, hmap]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have h1 := (derivCensus_parity τ (2 * m)).1 (even_two_mul m)
    change Real.exp _ = Real.exp _
    rw [he1, h1]
    simp
  have hsub1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hsub0 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hL1 : Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m + 1)) atTop
      (𝓝 (1 / (1 + (κ 1)⁻¹ * t))) := by
    rw [mul_comm (κ 1)⁻¹ t]
    exact ((hg (t * (κ 1)⁻¹) (mul_nonneg ht (inv_nonneg.2 hκ1.le))).comp hsub1).congr
      fun m => (hodd m).symm
  have hL0 : Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m)) atTop (𝓝 1) := by
    have h := (hg 0 le_rfl).comp hsub0
    rw [add_zero, div_one] at h
    exact h.congr fun m => (heven m).symm
  refine ⟨hL1, hL0, fun ht0 ⟨ℓ, hℓ⟩ => ?_⟩
  have h1 := tendsto_nhds_unique
    (show Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m + 1)) atTop (𝓝 ℓ) from
      hℓ.comp hsub1) hL1
  have h0 := tendsto_nhds_unique
    (show Tendsto (fun m : ℕ => transformA hQ hcons t (2 * m)) atTop (𝓝 ℓ) from hℓ.comp hsub0) hL0
  have hc := mul_pos (inv_pos.2 hκ1) ht0
  have hlt : 1 / (1 + (κ 1)⁻¹ * t) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  rw [← h1, h0] at hlt
  exact lt_irrefl _ hlt

/-- The mean matrix of the witness applied to the indicator of `A` is `1/2` at `S` and `B`, zero at
`A`. -/
theorem startedPairMatrix_mulVec_A :
    startedPairMatrix *ᵥ (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0) =
    fun S => if S = 1 then 0 else 1 / 2 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, startedPairMatrix_apply]
  by_cases hi : i = 1 <;> simp [hi]

/-- The mean matrix of the witness applied to the vector that is `1/2` at `S` and `B` and zero at
`A` gives the indicator of `A`. -/
theorem startedPairMatrix_mulVec_A_step :
    startedPairMatrix *ᵥ (fun S : Fin 3 => if S = 1 then (0 : ℝ) else 1 / 2) =
    fun S => if S = 1 then 1 else 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, startedPairMatrix_apply]
  by_cases hi : i = 1 <;> simp [hi]

/-- Every even power of the mean matrix of the witness fixes the indicator of `A`. -/
theorem startedPairMatrix_pow_mulVec_A (m : ℕ) :
    (startedPairMatrix ^ (2 * m)) *ᵥ (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0) =
      fun S => if S = 1 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ, pow_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, startedPairMatrix_mulVec_A, startedPairMatrix_mulVec_A_step, ih]

/-- **The powers do not converge on the witness.** With `M` the mean matrix of the witness law and
`w` the indicator of `A`, `(M ^ n w)_A` is `1` at even `n` and `0` at odd `n`, so it has no limit at
this rule of the critical class. -/
theorem not_exists_tendsto_pow_mulVec :
    (∀ m : ℕ, ((startedPair.meanMatrix startedPairLaw ^ (2 * m)) *ᵥ
      (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0)) 1 = 1) ∧
    (∀ m : ℕ, ((startedPair.meanMatrix startedPairLaw ^ (2 * m + 1)) *ᵥ
      (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0)) 1 = 0) ∧
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => ((startedPair.meanMatrix startedPairLaw ^ n) *ᵥ
      (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0)) 1) atTop (𝓝 L) := by
  have h0 : ∀ m : ℕ, ((startedPair.meanMatrix startedPairLaw ^ (2 * m)) *ᵥ
      (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0)) 1 = 1 := fun m => by
    rw [meanMatrix_startedPairLaw, startedPairMatrix_pow_mulVec_A]
    simp
  have h1 : ∀ m : ℕ, ((startedPair.meanMatrix startedPairLaw ^ (2 * m + 1)) *ᵥ
      (fun S : Fin 3 => if S = 1 then (1 : ℝ) else 0)) 1 = 0 := fun m => by
    rw [meanMatrix_startedPairLaw, pow_succ', ← Matrix.mulVec_mulVec,
      startedPairMatrix_pow_mulVec_A,
      startedPairMatrix_mulVec_A]
    simp
  refine ⟨h0, h1, fun ⟨L, hL⟩ => ?_⟩
  have hsub1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hsub0 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have e0 : L = 1 := tendsto_nhds_unique ((hL.comp hsub0).congr fun m => h0 m)
    tendsto_const_nhds
  have e1 : L = 0 := tendsto_nhds_unique ((hL.comp hsub1).congr fun m => h1 m)
    tendsto_const_nhds
  rw [e0] at e1
  exact one_ne_zero e1

end PricedGrammars.StartedPairWitness
