/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail

/-!
# Witness: two periodic classes, one above the other

The grammar `T₁ → ⟨T₂⟩⟨T₂⟩ | t`, `T₂ → ⟨T₁⟩ | ⟨A⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at a critical
law: `{T₁, T₂}` and `{A, B}` are critical classes of period two, one above the other. Given a node
at depth `n`, the transform of the generation at depth `n` over `n`, read against a suitable
vector, has different limits along the even and along the odd depths.

## Main definitions

* `stackedPairs`, `stackedPairsLaw` — the skeleton and the law.
* `stackedPairsMatrix` — the mean matrix.
* `evenPart`, `evenTransform` — the vector and the transform read.

## Main results

* `ruleHeight_zero`: `T₁` has critical height two.
* `parity_of_derivCensus_ne_zero`: parity on the witness.
* `evenPart_eq_single`: for a tail vector `κ₀` at critical height one, `evenPart κ₀` is `κ₀` at `A`
  and zero elsewhere.
* `not_exists_tendsto_transform`: no limit of the conditioned generation along all depths, at
  critical height two.

## Modeling decisions

* The rules are `0 = T₁`, `1 = T₂`, `2 = A`, `3 = B` in `Fin 4`; production `0` is the first one.

## Scope

* One grammar at one law.

## Tags

witness, grammar, period, critical height, conditioned generation
-/

@[expose] public section

open PricedGrammars.DepthTail Filter PricedGrammars.Skeleton MeasureTheory
open scoped Matrix Topology ProbabilityTheory

namespace PricedGrammars.StackedPairsWitness

/-- **Two alternating pairs, one above the other**: rules `0 = T₁`, `1 = T₂`, `2 = A`, `3 = B`,
each with two productions; `T₁ → ⟨T₂⟩⟨T₂⟩ | t`, `T₂ → ⟨T₁⟩ | ⟨A⟩`, `A → ⟨B⟩⟨B⟩ | a`,
`B → ⟨A⟩ | b` (the production `0` is the first one). -/
abbrev stackedPairs : Skeleton (Fin 4) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 then
      (if R = 0 then (if S = 1 then 2 else 0)
        else if R = 1 then (if S = 0 then 1 else 0)
        else if R = 2 then (if S = 3 then 2 else 0)
        else (if S = 2 then 1 else 0))
    else (if R = 1 then (if S = 2 then 1 else 0) else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness law**: `(1, 0)` at `T₁` and at `A`, `(1/2, 1/2)` at `T₂` and at `B`. -/
noncomputable abbrev stackedPairsLaw : stackedPairs.ProdFun :=
  fun R p => if R = 0 ∨ R = 2 then (if (p : ℕ) = 0 then 1 else 0) else 1 / 2

/-- The mean matrix of the witness: `T₁ → T₂` with mean `2`, `T₂ → T₁` and `T₂ → A` with mean
`1/2` each, `A → B` with mean `2`, `B → A` with mean `1/2`. -/
noncomputable abbrev stackedPairsMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 1 then 2 else 0)
    else if i = 1 then (if j = 0 ∨ j = 2 then 1 / 2 else 0)
    else if i = 2 then (if j = 3 then 2 else 0)
    else (if j = 2 then 1 / 2 else 0)

/-- The entries of the mean matrix of the witness. -/
theorem stackedPairsMatrix_apply (i j : Fin 4) : stackedPairsMatrix i j =
    if i = 0 then (if j = 1 then 2 else 0)
    else if i = 1 then (if j = 0 ∨ j = 2 then 1 / 2 else 0)
    else if i = 2 then (if j = 3 then 2 else 0)
    else (if j = 2 then 1 / 2 else 0) := rfl

/-- The mean matrix of the witness law. -/
theorem meanMatrix_stackedPairsLaw : stackedPairs.meanMatrix stackedPairsLaw = stackedPairsMatrix :=
    by
  ext R S
  rw [meanMatrix_apply, Fin.sum_univ_two, stackedPairsMatrix_apply]
  fin_cases R <;> fin_cases S <;> simp [stackedPairsLaw]

/-- The mean matrix of the witness is nonnegative. -/
theorem stackedPairsMatrix_nonneg : ∀ i j, 0 ≤ stackedPairsMatrix i j := fun i j => by
  rw [stackedPairsMatrix_apply]
  split_ifs <;> norm_num

/-- Every rule of the witness is in `{T₁, T₂}` or in `{A, B}`. -/
theorem mem_lower_or_mem_upper (x : Fin 4) : x ∈ ({0, 1} : Set (Fin 4)) ∨
    x ∈ ({2, 3} : Set (Fin 4)) := by
  fin_cases x <;> simp

/-- The pairs `{T₁, T₂}` and `{A, B}` of the witness are disjoint. -/
theorem disjoint_lower_upper (x : Fin 4) (h : x ∈ ({0, 1} : Set (Fin 4)))
    (h' : x ∈ ({2, 3} : Set (Fin 4))) :
    False := by
  fin_cases x <;> simp at h h'

/-- The complement of the pair `{A, B}` is `{T₁, T₂}` in the witness. -/
theorem compl_lower : ({2, 3} : Set (Fin 4))ᶜ = {0, 1} := by
  ext x
  fin_cases x <;> simp

/-- No production of `A` or `B` refers to `T₁` or `T₂` in the witness. -/
theorem forwardClosed_lower : stackedPairsMatrix.ForwardClosed ({2, 3} : Set (Fin 4)) := by
  intro i hi j hpos
  have hi' : i = 2 ∨ i = 3 := by simpa using hi
  have hj : j = 2 ∨ j = 3 := by
    by_contra hj'
    have hj : j ≠ 2 ∧ j ≠ 3 := not_or.1 hj'
    have h0 : stackedPairsMatrix i j = 0 := by
      rw [stackedPairsMatrix_apply]
      rcases hi' with rfl | rfl <;> simp [hj.1, hj.2]
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  simpa using hj

/-- What a rule of `{A, B}` reaches lies in `{A, B}`, in the witness. -/
theorem mem_lower_of_reachable {i j : Fin 4} (hi : i ∈ ({2, 3} : Set (Fin 4)))
    (h : Matrix.Reachable stackedPairsMatrix i j) : j ∈ ({2, 3} : Set (Fin 4)) := by
  obtain ⟨k, -, hpos⟩ := h
  exact forwardClosed_lower.mem_of_pow_pos stackedPairsMatrix_nonneg k hi hpos

/-- The block of the witness's mean matrix on `{A, B}` has spectral radius one. -/
theorem blockOn_lower :
    spectralRadius ℂ ((Matrix.blockOn stackedPairsMatrix {2, 3}).map Complex.ofReal) = 1 := by
  have h := Matrix.spectralRadius_blockOn_class (M := stackedPairsMatrix) (C := {2, 3}) (rho := 1)
    (u := fun i => if i = 2 then 1 / 4 else if i = 3 then 1 / 2 else 0) stackedPairsMatrix_nonneg
    ⟨2, by simp⟩ one_pos
    (fun i hi => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · norm_num
      · rw [if_neg (by decide : (3 : Fin 4) ≠ 2), if_pos rfl]; norm_num)
    (fun i hi => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
      simp [hi.1, hi.2])
    (by
      funext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        one_mul, Matrix.blockOn, Matrix.of_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases j <;> simp <;> norm_num)
  rw [h, ENNReal.ofReal_one]

/-- The block of the witness's mean matrix on `{T₁, T₂}` has spectral radius one. -/
theorem blockOn_upper :
    spectralRadius ℂ ((Matrix.blockOn stackedPairsMatrix {0, 1}).map Complex.ofReal) = 1 := by
  have h := Matrix.spectralRadius_blockOn_class (M := stackedPairsMatrix) (C := {0, 1}) (rho := 1)
    (u := fun i => if i = 0 then 1 / 4 else if i = 1 then 1 / 2 else 0) stackedPairsMatrix_nonneg
    ⟨0, by simp⟩ one_pos
    (fun i hi => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · norm_num
      · rw [if_neg (by decide : (1 : Fin 4) ≠ 0), if_pos rfl]; norm_num)
    (fun i hi => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
      simp [hi.1, hi.2])
    (by
      funext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        one_mul, Matrix.blockOn, Matrix.of_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases j <;> simp <;> norm_num)
  rw [h, ENNReal.ofReal_one]

/-- The mean matrix of the witness has spectral radius one. -/
theorem spectralRadius_stackedPairsMatrix :
    spectralRadius ℂ (stackedPairsMatrix.map Complex.ofReal) = 1 := by
  rw [Matrix.spectralRadius_eq_max_of_forwardClosed stackedPairsMatrix_nonneg forwardClosed_lower,
    compl_lower,
    blockOn_lower, blockOn_upper, max_self]

/-- `T₁` reaches `T₂` in the mean matrix of the witness. -/
theorem reachable_zero_one : Matrix.Reachable stackedPairsMatrix 0 1 :=
  Matrix.reachable_of_apply_pos (by rw [stackedPairsMatrix_apply]; norm_num)

/-- `T₂` reaches `T₁` in the mean matrix of the witness. -/
theorem reachable_one_zero : Matrix.Reachable stackedPairsMatrix 1 0 :=
  Matrix.reachable_of_apply_pos (by rw [stackedPairsMatrix_apply]; norm_num)

/-- `T₂` reaches `A` in the mean matrix of the witness. -/
theorem reachable_one_two : Matrix.Reachable stackedPairsMatrix 1 2 :=
  Matrix.reachable_of_apply_pos (by rw [stackedPairsMatrix_apply]; norm_num)

/-- `A` reaches `B` in the mean matrix of the witness. -/
theorem reachable_two_three : Matrix.Reachable stackedPairsMatrix 2 3 :=
  Matrix.reachable_of_apply_pos (by
    rw [stackedPairsMatrix_apply, if_neg (by decide : (2 : Fin 4) ≠ 0),
      if_neg (by decide : (2 : Fin 4) ≠ 1),
      if_pos rfl, if_pos rfl]
    norm_num)

/-- `B` reaches `A` in the mean matrix of the witness. -/
theorem reachable_three_two : Matrix.Reachable stackedPairsMatrix 3 2 :=
  Matrix.reachable_of_apply_pos (by
    rw [stackedPairsMatrix_apply, if_neg (by decide : (3 : Fin 4) ≠ 0),
      if_neg (by decide : (3 : Fin 4) ≠ 1),
      if_neg (by decide : (3 : Fin 4) ≠ 2), if_pos rfl]
    norm_num)

/-- `{T₁, T₂}` is a class of the witness's mean matrix. -/
theorem isClass_upper : stackedPairsMatrix.IsClass ({0, 1} : Set (Fin 4)) := by
  have r00 := Matrix.Reachable.trans stackedPairsMatrix_nonneg reachable_zero_one reachable_one_zero
  have r11 := Matrix.Reachable.trans stackedPairsMatrix_nonneg reachable_one_zero reachable_zero_one
  refine ⟨⟨0, by simp⟩, ?_, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    exacts [r00, reachable_zero_one, reachable_one_zero, r11]
  · rintro v ⟨c, hc, hvc⟩ -
    rcases mem_lower_or_mem_upper v with hv | hv
    · exact hv
    · exact (disjoint_lower_upper c hc (mem_lower_of_reachable hv hvc)).elim

/-- `{A, B}` is a class of the witness's mean matrix. -/
theorem isClass_lower : stackedPairsMatrix.IsClass ({2, 3} : Set (Fin 4)) := by
  have r22 :=
    Matrix.Reachable.trans stackedPairsMatrix_nonneg reachable_two_three reachable_three_two
  have r33 :=
    Matrix.Reachable.trans stackedPairsMatrix_nonneg reachable_three_two reachable_two_three
  refine ⟨⟨2, by simp⟩, ?_, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    exacts [r22, reachable_two_three, reachable_three_two, r33]
  · rintro v - ⟨c', hc', hcv⟩
    exact mem_lower_of_reachable hc' hcv

/-- `{T₁, T₂}` is a critical class of the witness's mean matrix. -/
theorem isCriticalClass_upper : IsCriticalClass stackedPairsMatrix {0, 1} :=
    ⟨isClass_upper, blockOn_upper⟩

/-- `{A, B}` is a critical class of the witness's mean matrix. -/
theorem isCriticalClass_lower : IsCriticalClass stackedPairsMatrix {2, 3} :=
    ⟨isClass_lower, blockOn_lower⟩

/-- The mean matrix of the witness has no class besides `{T₁, T₂}` and `{A, B}`. -/
theorem eq_lower_or_eq_upper_of_isClass {C : Set (Fin 4)} (hC : stackedPairsMatrix.IsClass C) : C =
    {0, 1} ∨ C = {2, 3} := by
  obtain ⟨x, hx⟩ := hC.nonempty
  rcases mem_lower_or_mem_upper x with hx' | hx'
  · exact Or.inl (IsClass.eq_of_mem hC isClass_upper hx hx')
  · exact Or.inr (IsClass.eq_of_mem hC isClass_lower hx hx')

/-- The critical classes of the witness are `{T₁, T₂}` and `{A, B}`. -/
theorem isCriticalClass_iff (C : Set (Fin 4)) :
    IsCriticalClass stackedPairsMatrix C ↔ C = {0, 1} ∨ C = {2, 3} := by
  constructor
  · exact fun hC => eq_lower_or_eq_upper_of_isClass hC.1
  · rintro (rfl | rfl)
    exacts [isCriticalClass_upper, isCriticalClass_lower]

/-- `A` has critical height at least one in the witness. -/
theorem one_le_ruleHeight_lower : 1 ≤ ruleHeight stackedPairsMatrix 2 :=
  (one_le_ruleHeight_iff stackedPairsMatrix_nonneg).2
    ⟨{2, 3}, isCriticalClass_lower, 3, by simp, reachable_two_three⟩

/-- `T₁` has critical height at least two in the witness. -/
theorem two_le_ruleHeight_zero : 1 + 1 ≤ ruleHeight stackedPairsMatrix 0 :=
  (add_one_le_ruleHeight_iff stackedPairsMatrix_nonneg).2
    ⟨{0, 1}, isCriticalClass_upper, 1, by simp, reachable_zero_one,
    Or.inr ⟨2, by simp, reachable_one_two, one_le_ruleHeight_lower⟩⟩

/-- The rules of `{A, B}` have critical height at most one in the witness. -/
theorem ruleHeight_lower_le_one {S : Fin 4} (hS : S ∈ ({2, 3} : Set (Fin 4))) :
    ruleHeight stackedPairsMatrix S ≤ 1 := by
  by_contra h
  obtain ⟨C, hC, c, hc, hSc, h'⟩ :=
    (add_one_le_ruleHeight_iff stackedPairsMatrix_nonneg (k := 1) (R := S)).1 (by omega)
  rcases h' with h0 | ⟨S', hS', hcS', -⟩
  · exact absurd h0 one_ne_zero
  · have hcb := mem_lower_of_reachable hS hSc
    have hCb : C = {2, 3} := IsClass.eq_of_mem hC.1 isClass_lower hc hcb
    exact hS' (hCb ▸ mem_lower_of_reachable hcb hcS')

/-- `T₁` has critical height at most two in the witness. -/
theorem ruleHeight_zero_le_two : ruleHeight stackedPairsMatrix 0 ≤ 2 := by
  by_contra h
  obtain ⟨C, hC, c, hc, -, h'⟩ :=
    (add_one_le_ruleHeight_iff stackedPairsMatrix_nonneg (k := 2) (R := 0)).1 (by omega)
  rcases h' with h0 | ⟨S, hS, hcS, hD⟩
  · exact absurd h0 two_ne_zero
  · rcases mem_lower_or_mem_upper S with hSt | hSb
    · rcases eq_lower_or_eq_upper_of_isClass hC.1 with rfl | rfl
      · exact hS hSt
      · exact disjoint_lower_upper S hSt (mem_lower_of_reachable hc hcS)
    · have := ruleHeight_lower_le_one hSb
      omega

/-- **`T₁` has critical height two** in the witness. -/
theorem ruleHeight_zero : ruleHeight stackedPairsMatrix 0 = 2 :=
  le_antisymm ruleHeight_zero_le_two two_le_ruleHeight_zero

/-- The witness law is proper. -/
theorem isProperLaw_stackedPairsLaw : stackedPairs.IsProperLaw stackedPairsLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · change (0 : ℝ) ≤ if R = 0 ∨ R = 2 then (if (p : ℕ) = 0 then 1 else 0) else 1 / 2
    split_ifs <;> norm_num
  · change ∑ p : Fin 2, stackedPairsLaw R p = 1
    fin_cases R <;> norm_num [stackedPairsLaw, Fin.sum_univ_two]

/-- The offspring system of the witness law has no final component. -/
theorem not_isFinalComponent (C : Finset (Fin 4)) :
    ¬ (stackedPairs.offspringSystem stackedPairsLaw
      isProperLaw_stackedPairsLaw.1).IsFinalComponent C := by
  rintro ⟨⟨R, hR⟩, hfin⟩
  have hRC : R ∈ C := by
    have h : R ∈ (C : Set (Fin 4)) := by rw [hR]; exact Matrix.self_mem_sccClass _ R
    exact h
  have key : ∀ (R' : Fin 4) (p : Fin 2), R' ∈ C → 0 < stackedPairsLaw R' p →
      ∑ S ∈ C, stackedPairs.mult R' p S = 1 := fun R' p hR' hp => hfin R' hR' p hp
  by_cases h0 : (0 : Fin 4) ∈ C
  · have h := key 0 0 h0 (by norm_num [stackedPairsLaw])
    have e : ∀ S : Fin 4, stackedPairs.mult 0 (0 : Fin 2) S = if S = 1 then 2 else 0 :=
      fun S => by simp
    rw [Finset.sum_congr rfl fun S _ => e S, Finset.sum_ite_eq'] at h
    split_ifs at h; omega
  by_cases h2 : (2 : Fin 4) ∈ C
  · have h := key 2 0 h2 (by norm_num [stackedPairsLaw])
    have e : ∀ S : Fin 4, stackedPairs.mult 2 (0 : Fin 2) S = if S = 3 then 2 else 0 :=
      fun S => by simp
    rw [Finset.sum_congr rfl fun S _ => e S, Finset.sum_ite_eq'] at h
    split_ifs at h; omega
  by_cases h3 : (3 : Fin 4) ∈ C
  · have h := key 3 1 h3 (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2)
      (show stackedPairsLaw 3 (1 : Fin 2) = 1 / 2 from if_neg (by decide)).symm)
    have e : ∀ S : Fin 4, stackedPairs.mult 3 (1 : Fin 2) S = 0 := fun S => by simp
    rw [Finset.sum_congr rfl fun S _ => e S, Finset.sum_const_zero] at h
    exact absurd h zero_ne_one
  have h1 : (1 : Fin 4) ∈ C := by
    fin_cases R
    · exact absurd hRC h0
    · exact hRC
    · exact absurd hRC h2
    · exact absurd hRC h3
  have h := key 1 0 h1 (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2)
    (show stackedPairsLaw 1 (0 : Fin 2) = 1 / 2 from if_neg (by decide)).symm)
  have e : ∀ S : Fin 4, stackedPairs.mult 1 (0 : Fin 2) S = if S = 0 then 1 else 0 :=
    fun S => by simp
  rw [Finset.sum_congr rfl fun S _ => e S, Finset.sum_ite_eq', if_neg h0] at h
  exact absurd h zero_ne_one

/-- Every derivation of the witness finishes under the witness law. -/
theorem mass_stackedPairsLaw (T : Fin 4) :
    DerivationLaw.mass (stackedPairs.rowsLaw stackedPairsLaw isProperLaw_stackedPairsLaw) T =
      1 := by
  have hQ := isProperLaw_stackedPairsLaw
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have hls := (stackedPairs.offspringSystem stackedPairsLaw
    hQ.1).leastSolution_eq_one_of_spectralRadius_le_one hF not_isFinalComponent
    (le_of_eq (by
      rw [Skeleton.meanMatrix_offspringSystem, meanMatrix_stackedPairsLaw];
        exact spectralRadius_stackedPairsMatrix))
  exact (Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).2 hls T

/-- Every reference of the witness flips the kind of the rule: `T₂` and `B` are referred to by `T₁`
and `A` only, and conversely. -/
theorem parity_of_mult_pos : ∀ (R : Fin 4) (p : Fin 2) (U : Fin 4),
    0 < stackedPairs.mult R p U → ((U = 1 ∨ U = 3) ↔ ¬ (R = 1 ∨ R = 3)) := by
  decide

/-- **Parity on the witness.** A rule present at depth `n` of a derivation rooted at `R` is `T₂`
or `B` exactly when `n` plus the parity of the root (one at `T₂` and `B`, zero at `T₁` and `A`) is
odd. -/
theorem parity_of_derivCensus_ne_zero {R : Fin 4} (τ : stackedPairs.Derivation R) (n : ℕ)
    (T : Fin 4) (h : DerivationLaw.derivCensus τ n T ≠ 0) :
    ((T = 1 ∨ T = 3) ↔ Odd (n + if (R = 1 ∨ R = 3) then 1 else 0)) := by
  induction τ generalizing n T with
  | @node R p ch ih =>
    cases n with
    | zero =>
      rw [DerivationLaw.derivCensus_zero] at h
      have hTR : T = R := by
        by_contra hne
        exact h (by simp [DerivationLaw.single, hne])
      subst hTR
      by_cases hT : (T = 1 ∨ T = 3) <;> simp [hT]
    | succ n =>
      rw [DerivationLaw.derivCensus_node_succ, Finset.sum_apply] at h
      obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finset.sum_apply] at hU
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
      have hm : 0 < stackedPairs.mult R p U := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hflip := parity_of_mult_pos R p U hm
      have key : (Odd (n + if (U = 1 ∨ U = 3) then 1 else 0) ↔
          Odd (n + 1 + if (R = 1 ∨ R = 3) then 1 else 0)) := by
        by_cases hR : (R = 1 ∨ R = 3)
        · have hU' : ¬ (U = 1 ∨ U = 3) := fun hu => (hflip.1 hu) hR
          rw [if_pos hR, if_neg hU']
          simp [Nat.odd_add_one, parity_simps]
        · have hU' : (U = 1 ∨ U = 3) := hflip.2 hR
          rw [if_pos hU', if_neg hR]
      rw [ih U i n T hi, key]

/-- On the witness, from `T₁`, a generation at even depth holds no `T₂` and no `B`, and one at odd
depth holds no `T₁` and no `A`. -/
theorem derivCensus_parity (τ : stackedPairs.Derivation 0) (n : ℕ) :
    (Even n → DerivationLaw.derivCensus τ n 1 = 0 ∧ DerivationLaw.derivCensus τ n 3 = 0) ∧
    (Odd n → DerivationLaw.derivCensus τ n 0 = 0 ∧ DerivationLaw.derivCensus τ n 2 = 0) := by
  have hroot : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) := by decide
  have key : ∀ T : Fin 4, DerivationLaw.derivCensus τ n T ≠ 0 →
      ((T = 1 ∨ T = 3) ↔ Odd n) := by
    intro T h
    have := parity_of_derivCensus_ne_zero τ n T h
    rwa [if_neg hroot, add_zero] at this
  refine ⟨fun he => ⟨?_, ?_⟩, fun ho => ⟨?_, ?_⟩⟩
  · by_contra h
    exact (Nat.not_even_iff_odd.2 ((key 1 h).1 (Or.inl rfl))) he
  · by_contra h
    exact (Nat.not_even_iff_odd.2 ((key 3 h).1 (Or.inr rfl))) he
  · by_contra h
    exact absurd ((key 0 h).2 ho) (by decide)
  · by_contra h
    exact absurd ((key 2 h).2 ho) (by decide)

/-- The vector of the witness: for a given vector `κ₀`, its entries at `T₁` and `A` and zero at `T₂`
and `B`. -/
noncomputable def evenPart (κ₀ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun S => if S = 0 ∨ S = 2 then κ₀ S else 0

/-- **The vector of the witness is carried by one rule.** A tail vector of the witness law at
critical height one is zero at `T₁`, whose critical height is two, so `evenPart κ₀` is `κ₀` at `A`
and zero elsewhere. -/
theorem evenPart_eq_single
    (hQ : stackedPairs.IsProperLaw stackedPairsLaw) {κ₀ : Fin 4 → ℝ}
    (hκ₀ : IsTailVector (stackedPairs.offspringSystem stackedPairsLaw hQ.1) 0 κ₀) :
    evenPart κ₀ = Pi.single 2 (κ₀ 2) := by
  have h0 : κ₀ 0 = 0 := le_antisymm (not_lt.1 fun h => by
    have h1 : ruleHeight (stackedPairs.meanMatrix stackedPairsLaw) 0 = 0 + 1 :=
      (hκ₀.pos_iff_ruleHeight_eq 0).1 h
    rw [meanMatrix_stackedPairsLaw, ruleHeight_zero] at h1
    omega) (hκ₀.nonneg 0)
  funext S
  fin_cases S <;> simp [evenPart, h0]

/-- The Laplace transform at `t` of `⟨gen_n, w⟩ / n` given a node at depth `n`, from `T₁`, with
`w = evenPart κ₀`, under the witness law; at `n = 0` the quotient is `0`. -/
noncomputable def evenTransform (hQ : stackedPairs.IsProperLaw stackedPairsLaw)
    (hcons : ∀ T, DerivationLaw.mass (stackedPairs.rowsLaw stackedPairsLaw hQ) T = 1)
    (κ₀ : Fin 4 → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-t * x) ∂
    ((CriticalSize.derivPMFOfConsistent (stackedPairs.rowsLaw stackedPairsLaw hQ) hcons
      0).toMeasure[|{τ | n < DerivationLaw.height τ}]).map
      (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ evenPart κ₀ / n)

open scoped Classical in
/-- **No limit along all depths at critical height two.** On the skeleton `T₁ → ⟨T₂⟩⟨T₂⟩ | t`,
`T₂ → ⟨T₁⟩ | ⟨A⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at the law `(1, 0)`, `(1/2, 1/2)`, `(1, 0)`,
`(1/2, 1/2)`: the law is proper, the critical classes are `{T₁, T₂}` and `{A, B}`, the rule `T₁` has
critical height two, every derivation finishes; from `T₁`, a generation at even depth holds no `T₂`
and no `B`, and one at odd depth no `T₁` and no `A`. There is a tail vector `κ₀` at critical height
one such that, with `w = evenPart κ₀ ≥ 0` and given a node at depth `n`, the transform at every
`t ≥ 0` of `⟨gen_n, w⟩ / n` tends to `1 - √(t / (1 + t))` along the even depths and to `1` along the
odd depths; for `t > 0` it has no limit. -/
theorem not_exists_tendsto_transform :
    stackedPairs.IsProperLaw stackedPairsLaw ∧
    (∀ C : Set (Fin 4), IsCriticalClass (stackedPairs.meanMatrix stackedPairsLaw) C ↔
      C = {0, 1} ∨ C = {2, 3}) ∧
    ruleHeight (stackedPairs.meanMatrix stackedPairsLaw) 0 = 2 ∧
    (∀ (hQ : stackedPairs.IsProperLaw stackedPairsLaw) (T : Fin 4),
      DerivationLaw.mass (stackedPairs.rowsLaw stackedPairsLaw hQ) T = 1) ∧
    (∀ (τ : stackedPairs.Derivation 0) (n : ℕ),
      (Even n → DerivationLaw.derivCensus τ n 1 = 0 ∧ DerivationLaw.derivCensus τ n 3 = 0) ∧
      (Odd n → DerivationLaw.derivCensus τ n 0 = 0 ∧ DerivationLaw.derivCensus τ n 2 = 0)) ∧
    ∀ (hQ : stackedPairs.IsProperLaw stackedPairsLaw)
      (hcons : ∀ T, DerivationLaw.mass (stackedPairs.rowsLaw stackedPairsLaw hQ) T = 1),
      ∃ κ₀ : Fin 4 → ℝ, IsTailVector (stackedPairs.offspringSystem stackedPairsLaw hQ.1) 0 κ₀ ∧
        (∀ S, 0 ≤ evenPart κ₀ S) ∧ ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m)) atTop
            (𝓝 (1 - Real.sqrt (t / (1 + t)))) ∧
          Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m + 1)) atTop (𝓝 1) ∧
          (0 < t → ¬ ∃ ℓ : ℝ, Tendsto (fun n : ℕ => evenTransform hQ hcons κ₀ t n) atTop
            (𝓝 ℓ)) := by
  refine ⟨isProperLaw_stackedPairsLaw,
    fun C => by rw [meanMatrix_stackedPairsLaw]; exact isCriticalClass_iff C,
    by rw [meanMatrix_stackedPairsLaw]; exact ruleHeight_zero,
    fun _ => mass_stackedPairsLaw,
    derivCensus_parity, fun hQ hcons => ?_⟩
  obtain ⟨κ₀, hκ₀, -, -⟩ := exists_isTailVector_of_finish stackedPairsLaw hQ hcons 0
  refine ⟨κ₀, hκ₀, fun S => ?_, fun t ht => ?_⟩
  · unfold evenPart
    split_ifs
    · exact hκ₀.nonneg S
    · exact le_rfl
  have hR : ruleHeight (stackedPairs.meanMatrix stackedPairsLaw) 0 = 1 + 1 := by
    rw [meanMatrix_stackedPairsLaw]; exact ruleHeight_zero
  have hg := fun (s : ℝ) (hs : 0 ≤ s) =>
    tendsto_laplace_cond_lt_height_tailVector stackedPairsLaw hQ hcons hκ₀ hR (t := s) hs
  have hmap : ∀ (w' : Fin 4 → ℝ) (s : ℝ) (n : ℕ), ∫ x, Real.exp (-s * x) ∂
      ((CriticalSize.derivPMFOfConsistent (stackedPairs.rowsLaw stackedPairsLaw hQ) hcons
        0).toMeasure[|{τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w' / n) =
      ∫ τ, Real.exp (-s * ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w' / n)) ∂
        (CriticalSize.derivPMFOfConsistent (stackedPairs.rowsLaw stackedPairsLaw hQ) hcons
          0).toMeasure[|{τ | n < DerivationLaw.height τ}] := fun w' s n =>
    integral_map Measurable.of_discrete.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have heven : ∀ m : ℕ, evenTransform hQ hcons κ₀ t (2 * m) = ∫ x, Real.exp (-t * x) ∂
      ((CriticalSize.derivPMFOfConsistent (stackedPairs.rowsLaw stackedPairsLaw hQ) hcons
        0).toMeasure[|{τ | 2 * m < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ⬝ᵥ κ₀ /
          ((2 * m : ℕ) : ℝ)) := fun m => by
    unfold evenTransform
    rw [hmap, hmap]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    obtain ⟨h1, h3⟩ := (derivCensus_parity τ (2 * m)).1 (even_two_mul m)
    have e : (fun S => (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ⬝ᵥ evenPart κ₀ =
        (fun S => (DerivationLaw.derivCensus τ (2 * m) S : ℝ)) ⬝ᵥ κ₀ := by
      simp [dotProduct, Fin.sum_univ_four, evenPart, h1, h3]
    change Real.exp _ = Real.exp _
    rw [e]
  have hodd : ∀ m : ℕ, evenTransform hQ hcons κ₀ t (2 * m + 1) = ∫ x, Real.exp (-0 * x) ∂
      ((CriticalSize.derivPMFOfConsistent (stackedPairs.rowsLaw stackedPairsLaw hQ) hcons
        0).toMeasure[|{τ | 2 * m + 1 < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ⬝ᵥ κ₀ /
          ((2 * m + 1 : ℕ) : ℝ)) := fun m => by
    unfold evenTransform
    rw [hmap, hmap]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    obtain ⟨h0, h2⟩ := (derivCensus_parity τ (2 * m + 1)).2 (odd_two_mul_add_one m)
    have e : (fun S => (DerivationLaw.derivCensus τ (2 * m + 1) S : ℝ)) ⬝ᵥ evenPart κ₀ = 0 := by
      simp [dotProduct, Fin.sum_univ_four, evenPart, h0, h2]
    change Real.exp _ = Real.exp _
    rw [e]
    simp
  have hsub1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hsub0 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hL0 : Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m)) atTop
      (𝓝 (1 - Real.sqrt (t / (1 + t)))) := by
    have h := (hg t ht).comp hsub0
    rw [pow_one, ← Real.sqrt_eq_rpow] at h
    exact h.congr fun m => (heven m).symm
  have hL1 : Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m + 1)) atTop (𝓝 1) := by
    have h := (hg 0 le_rfl).comp hsub1
    have e0 : (1 : ℝ) - ((0 : ℝ) / (1 + 0)) ^ ((1 / 2 : ℝ) ^ 1) = 1 := by
      rw [zero_div, Real.zero_rpow (by norm_num), sub_zero]
    rw [e0] at h
    exact h.congr fun m => (hodd m).symm
  refine ⟨hL0, hL1, fun ht0 ⟨ℓ, hℓ⟩ => ?_⟩
  have h1 := tendsto_nhds_unique
    (show Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m + 1)) atTop (𝓝 ℓ) from
      hℓ.comp hsub1) hL1
  have h0 := tendsto_nhds_unique
    (show Tendsto (fun m : ℕ => evenTransform hQ hcons κ₀ t (2 * m)) atTop (𝓝 ℓ) from
      hℓ.comp hsub0) hL0
  have hpos : 0 < Real.sqrt (t / (1 + t)) := Real.sqrt_pos.2 (div_pos ht0 (by linarith))
  rw [h1] at h0
  linarith

end PricedGrammars.StackedPairsWitness
