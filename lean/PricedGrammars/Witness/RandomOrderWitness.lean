/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.GrowthOrderOnSurvival
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.BlockProcess
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.RestartAtGeneration
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple

/-!
# Witness: the rate and the power of a run are random

Four rules. Rule `0` chooses one of the three others and never comes back; each of the others either
branches or stops, in one of two ways:

* `0 → ⟨1⟩ | ⟨2⟩ | ⟨3⟩`, each with probability `1/3`;
* `1 → ⟨1⟩⟨1⟩⟨2⟩ | x | y` and `2 → ⟨2⟩⟨2⟩ | x | y`, with probabilities `3/4`, `1/8`, `1/8`;
* `3 → ⟨3⟩⟨3⟩ | x | y`, with probabilities `3/5`, `1/5`, `1/5`.

The rules `1` and `2` are classes of rate `3/2`, the first above the second, and rule `3` is a class
of rate `6/5`. A run from rule `0` grows with positive probability at each of three orders: at
`n (3/2) ^ n` when it keeps rule `1`, at `(3/2) ^ n` when it keeps rule `2` alone, and at
`(6/5) ^ n` when it keeps rule `3`.

## Main definitions

* `choice`, `law` — the skeleton and the law.

## Main results

* `growsAtOrder_three_orders_pos` — from rule `0` each of the three pairs of a rate and a
  power has positive probability, with limits that are not zero.
* `not_ae_growsAtOrder` — so no one pair serves for almost every run that does not die out.

## Modeling decisions

* The period is one. The charges of the productions are zero: no statement here reads them.

## Scope

* One grammar: a witness that the pair in `Skeleton.ae_slow_or_growsAtOrder` is not a function of
  the rule at the start, neither in its rate nor in its power.

## Tags

witness, grammar, growth rate, branching process
-/

@[expose] public section

open Matrix Filter MeasureTheory MultitypeGaltonWatson PricedGrammars.DepthTail

namespace PricedGrammars.RandomOrderWitness

/-- The references of each production of `choice`. -/
def refs : Fin 4 → Fin 3 → Fin 4 → ℕ :=
  ![![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 2, 1, 0], 0, 0], ![![0, 0, 2, 0], 0, 0],
    ![![0, 0, 0, 2], 0, 0]]

/-- **The skeleton** `0 → ⟨1⟩ | ⟨2⟩ | ⟨3⟩`, `1 → ⟨1⟩⟨1⟩⟨2⟩ | x | y`, `2 → ⟨2⟩⟨2⟩ | x | y`,
`3 → ⟨3⟩⟨3⟩ | x | y`: rule `0` chooses one of the others, which branch or stop. -/
def choice : Skeleton (Fin 4) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult := refs
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The probabilities of the productions of `choice`. -/
noncomputable def prob : Fin 4 → Fin 3 → ℝ :=
  ![![1 / 3, 1 / 3, 1 / 3], ![3 / 4, 1 / 8, 1 / 8], ![3 / 4, 1 / 8, 1 / 8], ![3 / 5, 1 / 5, 1 / 5]]

/-- **The law** of `choice`: the row `(1/3, 1/3, 1/3)` at rule `0`, `(3/4, 1/8, 1/8)` at the rules
`1` and `2`, and `(3/5, 1/5, 1/5)` at rule `3`. -/
noncomputable def law : choice.ProdFun := prob

/-- The law of `choice` is proper. -/
theorem isProperLaw_law : choice.IsProperLaw law := by
  refine ⟨fun R (p : Fin 3) => ?_, fun R => (Fin.sum_univ_three (prob R)).trans ?_⟩
  · change 0 ≤ prob R p
    fin_cases R <;> fin_cases p <;> norm_num [prob]
  · fin_cases R <;> simp [prob] <;> norm_num

/-- **The mean matrix** of `choice` at its law: from rule `0` the entry `1/3` to each other rule, on
the diagonal `3/2`, `3/2`, `6/5` at the rules `1`, `2`, `3`, the entry `3/4` from rule `1` to rule
`2`, and zero elsewhere. -/
noncomputable def choiceMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 3, 1 / 3, 1 / 3; 0, 3 / 2, 3 / 4, 0; 0, 0, 3 / 2, 0; 0, 0, 0, 6 / 5]

/-- The mean matrix of `choice` at its law is `choiceMatrix`. -/
theorem meanMatrix_law : choice.meanMatrix law = choiceMatrix := by
  ext R S
  rw [Skeleton.meanMatrix_apply]
  refine (Fin.sum_univ_three _).trans ?_
  change prob R 0 * (refs R 0 S : ℝ) + prob R 1 * (refs R 1 S : ℝ) + prob R 2 * (refs R 2 S : ℝ) = _
  fin_cases R <;> fin_cases S <;> simp [prob, refs, choiceMatrix] <;> norm_num

/-- The mean matrix of `choice` is nonnegative. -/
theorem choiceMatrix_nonneg : ∀ i j, 0 ≤ choiceMatrix i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [choiceMatrix]

/-- The entry from rule `0` to rule `1`, and the entries of the other rules that are not zero, in
the mean matrix of `choice`. -/
theorem choiceMatrix_entries : choiceMatrix 0 1 = 1 / 3 ∧ choiceMatrix 1 1 = 3 / 2 ∧
    choiceMatrix 1 2 = 3 / 4 ∧
    choiceMatrix 2 2 = 3 / 2 ∧ choiceMatrix 3 3 = 6 / 5 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The diagonal entries of the mean matrix of `choice` at the rules other than `0` lie above one
and are at most `3/2`. -/
theorem choiceMatrix_self_mem {i : Fin 4} (hi : i ≠ 0) : 1 < choiceMatrix i i ∧ choiceMatrix i i ≤
    3 / 2 := by
  obtain ⟨-, h1, -, h2, h3⟩ := choiceMatrix_entries
  have h : i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  rcases h with rfl | rfl | rfl
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

/-- A positive entry of the mean matrix of `choice` leads from rule `0` to another rule, from a rule
to itself, or from rule `1` to rule `2`. -/
theorem of_choiceMatrix_pos {i j : Fin 4} (h : 0 < choiceMatrix i j) :
    j ≠ 0 ∧ (i = 0 ∨ i = j ∨ i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> first | decide | (norm_num [choiceMatrix] at h)

/-- What a rule can reach in the mean matrix of `choice`: rule `0` only the others, rule `1` only
itself and rule `2`, the rules `2` and `3` only themselves. -/
theorem of_reachable {i j : Fin 4} (h : choiceMatrix.Reachable i j) :
    j ≠ 0 ∧ (i = 0 ∨ i = j ∨ i = 1 ∧ j = 2) := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction n generalizing j with
  | zero => rw [Nat.succ_eq_add_one, zero_add, pow_one] at h; exact of_choiceMatrix_pos h
  | succ n ih =>
    rw [Nat.succ_eq_add_one, pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have h1 := ih (lt_of_le_of_ne (Matrix.pow_apply_nonneg choiceMatrix_nonneg _ i l)
      (Ne.symm (left_ne_zero_of_mul hl)))
    have h2 := of_choiceMatrix_pos
      (lt_of_le_of_ne (choiceMatrix_nonneg l j) (Ne.symm (right_ne_zero_of_mul hl)))
    clear ih h hl
    revert i j l
    decide

/-- Every rule of `choice` but `0` refers to itself. -/
theorem choiceMatrix_self_pos {i : Fin 4} (hi : i ≠ 0) : 0 < choiceMatrix i i :=
  one_pos.trans (choiceMatrix_self_mem hi).1

/-- Every class of the mean matrix of `choice` is a single rule, not rule `0`. -/
theorem eq_singleton_of_isClass {C : Set (Fin 4)} (hC : choiceMatrix.IsClass C) {c : Fin 4}
    (hc : c ∈ C) :
    c ≠ 0 ∧ C = {c} := by
  refine ⟨(of_reachable (hC.connected c hc c hc)).1, Set.eq_singleton_iff_unique_mem.2
    ⟨hc, fun d hd => ?_⟩⟩
  have h1 := of_reachable (hC.connected c hc d hd)
  have h2 := of_reachable (hC.connected d hd c hc)
  clear hc hd
  revert c d
  decide

/-- A rule other than `0` is a class of the mean matrix of `choice`. -/
theorem isClass_singleton {i : Fin 4} (hi : i ≠ 0) : choiceMatrix.IsClass {i} := by
  refine ⟨⟨i, rfl⟩, ?_, ?_⟩
  · rintro a rfl b rfl
    exact Matrix.reachable_of_apply_pos (choiceMatrix_self_pos hi)
  · rintro v ⟨a, rfl, h1⟩ ⟨b, rfl, h2⟩
    have h3 := of_reachable h1
    have h4 := of_reachable h2
    clear h1 h2
    revert v b
    decide

/-- In the mean matrix of `choice`, the radius of the class of a rule is its diagonal entry. -/
theorem realRadius_blockOn_singleton (i : Fin 4) :
    (choiceMatrix.blockOn {i}).realRadius = choiceMatrix i i := by
  have h := Matrix.componentRadius_singleton choiceMatrix_nonneg i
  rwa [Matrix.componentRadius_eq, Finset.coe_singleton] at h

/-- For `ρ > 0`, each rule other than `0` whose diagonal entry in the mean matrix of `choice` is `ρ`
is a critical class at the rate `ρ`. -/
theorem isCriticalClass_singleton {ρ : ℝ} (hρ : 0 < ρ) {i : Fin 4} (hi : i ≠ 0)
    (h : choiceMatrix i i = ρ) : IsCriticalClass (ρ⁻¹ • choiceMatrix) {i} :=
  (isCriticalClass_inv_smul_iff choiceMatrix_nonneg hρ _).2
    ⟨isClass_singleton hi, (realRadius_blockOn_singleton i).trans h⟩

/-- **The own rate of a rule other than `0`** is its diagonal entry in the mean matrix of `choice`.
-/
theorem ownRate_eq {i : Fin 4} (hi : i ≠ 0) : ownRate choiceMatrix i = choiceMatrix i i := by
  have hge : choiceMatrix i i ≤ ownRate choiceMatrix i := by
    rw [← realRadius_blockOn_singleton]
    exact realRadius_blockOn_le_ownRate choiceMatrix_nonneg (isClass_singleton hi) rfl (Or.inl rfl)
  refine le_antisymm ?_ hge
  have hpos := (choiceMatrix_self_pos hi).trans_le hge
  obtain ⟨C, hC, c, hc, hic⟩ :=
    (one_le_ruleHeight_iff (inv_smul_apply_nonneg choiceMatrix_nonneg hpos)).1
    (one_le_ownHeight choiceMatrix_nonneg hpos)
  obtain ⟨hCl, hrad⟩ := (isCriticalClass_inv_smul_iff choiceMatrix_nonneg hpos C).1 hC
  rw [(eq_singleton_of_isClass hCl hc).2, realRadius_blockOn_singleton] at hrad
  have h := of_reachable ((reachable_smul_iff (inv_pos.2 hpos)).1 hic)
  rw [← hrad]
  clear hrad hc hCl hC hic hpos hge
  rcases h.2 with h1 | rfl | ⟨rfl, rfl⟩
  · exact absurd h1 hi
  · exact le_rfl
  · norm_num [choiceMatrix_entries]

/-- At any positive rate the critical height of a rule of `choice` is at most two, and at most one
at a rule that reaches only itself. -/
theorem ruleHeight_le {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 4) :
    ruleHeight (ρ⁻¹ • choiceMatrix) i ≤ 2 ∧
      (i = 2 ∨ i = 3 → ruleHeight (ρ⁻¹ • choiceMatrix) i ≤ 1) := by
  have hA := inv_smul_apply_nonneg choiceMatrix_nonneg hρ
  have hr : ∀ {a b}, (ρ⁻¹ • choiceMatrix).Reachable a b → b ≠ 0 ∧ (a = 0 ∨ a = b ∨ a = 1 ∧ b = 2) :=
    fun h => of_reachable ((reachable_smul_iff (inv_pos.2 hρ)).1 h)
  have h1 : ∀ i, i = 2 ∨ i = 3 → ruleHeight (ρ⁻¹ • choiceMatrix) i ≤ 1 := fun i hi => by
    by_contra h
    obtain ⟨C, hC, c, hc, hic, h'⟩ := (add_one_le_ruleHeight_iff hA (k := 1) (R := i)).1 (by omega)
    obtain ⟨S, hS, hcS, -⟩ := h'.resolve_left one_ne_zero
    have h2 : c = S := by
      have h3 := hr hic
      have h4 := hr hcS
      clear hc hS hic hcS h' h
      revert i c S
      decide
    exact hS (h2 ▸ hc)
  refine ⟨?_, h1 i⟩
  by_contra h
  obtain ⟨C, hC, c, hc, hic, h'⟩ := (add_one_le_ruleHeight_iff hA (k := 2) (R := i)).1 (by omega)
  obtain ⟨S, hS, hcS, h2⟩ := h'.resolve_left two_ne_zero
  have h3 : c = S ∨ S = 2 ∨ S = 3 := by
    have h4 := hr hic
    have h5 := hr hcS
    clear hc hS hic hcS h2 h h'
    revert i c S
    decide
  rcases h3 with h3 | h3
  · exact hS (h3 ▸ hc)
  · have := h1 S h3
    omega

/-- **Rule `1` of `choice` has critical height two at the rate `3/2`**, and so does rule `0`. -/
theorem ruleHeight_eq_two {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    ruleHeight ((3 / 2 : ℝ)⁻¹ • choiceMatrix) i = 2 := by
  have h0 : (0 : ℝ) < 3 / 2 := by norm_num
  have hA := inv_smul_apply_nonneg choiceMatrix_nonneg h0
  have hr : ∀ {a b}, 0 < choiceMatrix a b → ((3 / 2 : ℝ)⁻¹ • choiceMatrix).Reachable a b := fun h =>
    (reachable_smul_iff (inv_pos.2 h0)).2 (Matrix.reachable_of_apply_pos h)
  refine le_antisymm (ruleHeight_le h0 i).1 ((add_one_le_ruleHeight_iff hA (k := 1)).2 ⟨{1},
    isCriticalClass_singleton h0 (by decide) (by norm_num [choiceMatrix_entries]), 1, rfl, hr ?_,
    Or.inr ⟨2, by simp, hr (by norm_num [choiceMatrix_entries]), (one_le_ruleHeight_iff hA).2 ⟨{2},
      isCriticalClass_singleton h0 (by decide) (by norm_num [choiceMatrix_entries]), 2, rfl,
      hr (by norm_num [choiceMatrix_entries])⟩⟩⟩)
  rcases hi with rfl | rfl <;> norm_num [choiceMatrix_entries]

/-- The own order of rule `1` of `choice` is `(3/2, 2)`; those of the rules `2` and `3` are
`(3/2, 1)` and `(6/5, 1)`. -/
theorem ownRate_and_ownHeight :
    (ownRate choiceMatrix 1 = 3 / 2 ∧ ownHeight choiceMatrix 1 = 2) ∧
    (ownRate choiceMatrix 2 = 3 / 2 ∧ ownHeight choiceMatrix 2 = 1) ∧
    ownRate choiceMatrix 3 = 6 / 5 ∧ ownHeight choiceMatrix 3 = 1 := by
  have h1 : ownRate choiceMatrix 1 = 3 / 2 :=
    (ownRate_eq (by decide)).trans (by norm_num [choiceMatrix_entries])
  have h2 : ownRate choiceMatrix 2 = 3 / 2 :=
    (ownRate_eq (by decide)).trans (by norm_num [choiceMatrix_entries])
  have h3 : ownRate choiceMatrix 3 = 6 / 5 :=
    (ownRate_eq (by decide)).trans (by norm_num [choiceMatrix_entries])
  have p2 : 0 < ownRate choiceMatrix 2 := by rw [h2]; norm_num
  have p3 : 0 < ownRate choiceMatrix 3 := by rw [h3]; norm_num
  refine ⟨⟨h1, ?_⟩, ⟨h2, le_antisymm ((ruleHeight_le p2 2).2 (Or.inl rfl))
    (one_le_ownHeight choiceMatrix_nonneg p2)⟩, h3,
      le_antisymm ((ruleHeight_le p3 3).2 (Or.inr rfl))
      (one_le_ownHeight choiceMatrix_nonneg p3)⟩
  unfold ownHeight
  rw [h1]
  exact ruleHeight_eq_two (Or.inr rfl)

/-- Every rule of `choice` has own rate at most `3/2`. -/
theorem ownRate_le (i : Fin 4) : ownRate choiceMatrix i ≤ 3 / 2 := by
  by_cases hpos : 0 < ownRate choiceMatrix i
  · obtain ⟨C, hC, c, hc, -⟩ :=
      (one_le_ruleHeight_iff (inv_smul_apply_nonneg choiceMatrix_nonneg hpos)).1
      (one_le_ownHeight choiceMatrix_nonneg hpos)
    obtain ⟨hCl, hrad⟩ := (isCriticalClass_inv_smul_iff choiceMatrix_nonneg hpos C).1 hC
    rw [(eq_singleton_of_isClass hCl hc).2, realRadius_blockOn_singleton] at hrad
    rw [← hrad]
    exact (choiceMatrix_self_mem (eq_singleton_of_isClass hCl hc).1).2
  · exact (not_lt.1 hpos).trans (by norm_num)

/-- The mean matrix of `choice` has radius `3/2`. -/
theorem realRadius_choiceMatrix : choiceMatrix.realRadius = 3 / 2 := by
  have hu : choiceMatrix.blockOn Set.univ = choiceMatrix := by
    ext i j
    exact Matrix.blockOn_of_mem (Set.mem_univ i) (Set.mem_univ j)
  refine le_antisymm ?_ ?_
  · rw [← hu]
    exact realRadius_blockOn_le_of_ownRate_le choiceMatrix_nonneg (by norm_num)
      (fun R _ S hS => absurd (Set.mem_univ S) hS) fun R _ => ownRate_le R
  · have h := Matrix.realRadius_mono (Matrix.blockOn_nonneg choiceMatrix_nonneg {1})
      (Matrix.blockOn_le choiceMatrix_nonneg _)
    rw [realRadius_blockOn_singleton] at h
    refine le_trans (le_of_eq ?_) h
    norm_num [choiceMatrix_entries]

/-- One is a common multiple of the periods of the mean matrix of `choice` at every positive rate.
-/
theorem isPeriodMultiple_one {ρ : ℝ} (hρ : 0 < ρ) : IsPeriodMultiple (ρ⁻¹ • choiceMatrix) 1 :=
  isPeriodMultiple_of_loop (inv_smul_apply_nonneg choiceMatrix_nonneg hρ) fun C hC c hc => by
    rw [pow_one, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hρ) (choiceMatrix_self_pos (eq_singleton_of_isClass
      ((isCriticalClass_inv_smul_iff choiceMatrix_nonneg hρ C).1 hC).1 hc).1)

/-! ### The runs -/

/-- The offspring laws of `choice` at its law. -/
noncomputable abbrev offspring : Fin 4 → Measure (Fin 4 → ℕ) :=
  (choice.offspringSystem law isProperLaw_law.1).offspringMeasure

/-- They are probability measures. -/
instance isProbabilityMeasure_offspring (R : Fin 4) : IsProbabilityMeasure (offspring R) :=
  MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
    (Skeleton.isProbabilistic_offspringSystem isProperLaw_law) R

/-- The mean matrix of the offspring laws of `choice`. -/
theorem meanMatrix_offspringSystem_law :
    (choice.offspringSystem law isProperLaw_law.1).meanMatrix = choiceMatrix :=
  (Skeleton.meanMatrix_offspringSystem law isProperLaw_law.1).trans meanMatrix_law

/-- **Each choice of rule `0` of `choice` is followed, with positive probability, by a run that
never dies.** -/
theorem measure_choice_survives_pos {c : Fin 4} (hc : c ≠ 0) :
    0 < offspringArrayLaw offspring {ω | generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 ∧
      ∀ n, generationVector (Pi.single 0 1) n ω ≠ 0} := by
  refine measure_generationVector_eq_and_survives_pos _ _ 1 ?_ ?_
  · have h1 : {ω : ℕ → Fin 4 × ℕ → Fin 4 → ℕ | generationVector (Pi.single 0 1) 1 ω =
        Pi.single c 1} = (fun ω => ω 0 (0, 0)) ⁻¹' {Pi.single c 1} := by
      ext ω
      have h2 : generationVector (Pi.single 0 1) 1 ω = ω 0 (0, 0) := by
        funext S
        rw [generationVector_succ, generationVector_zero, Fin.sum_univ_four]
        simp
      exact iff_of_eq (congrArg (· = Pi.single c 1) h2)
    have hmeas : Measurable fun ω : ℕ → Fin 4 × ℕ → Fin 4 → ℕ => ω 0 (0, 0) :=
      (measurable_pi_apply (0, 0)).comp (measurable_pi_apply 0)
    rw [h1, ← Measure.map_apply hmeas (measurableSet_singleton _), map_offspring]
    intro h
    have h2 : ∀ᵐ x ∂offspring 0, x ≠ Pi.single c 1 := measure_eq_zero_iff_ae_notMem.1 h
    rw [MonotonePolySystem.ae_offspringMeasure_iff] at h2
    have h3 : ∃ p : Fin 3, refs 0 p = Pi.single c 1 := by
      clear h h1 h2
      revert c
      decide
    obtain ⟨p, hp⟩ := h3
    refine h2 p ?_ hp
    change 0 < prob 0 p
    fin_cases p <;> norm_num [prob]
  · rw [Fintype.prod_pow_pi_single_one]
    refine extinctionVector_lt_one_of_lt_mulVec (M := choiceMatrix) (v := ![1 / 2, 1, 1, 1]) ?_ ?_
      ?_ c
    · rw [← meanMatrix_offspringSystem_law]
      exact MonotonePolySystem.hasMeanMatrix_offspringMeasure _
    · intro i; fin_cases i <;> norm_num
    · intro i
      fin_cases i <;>
        simp [choiceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- Almost surely, after rule `0` of `choice` chooses the rule `c`, `c = 2` or `c = 3`, no other
rule is ever present. -/
theorem ae_eq_of_choice : ∀ᵐ ω ∂offspringArrayLaw offspring, ∀ c : Fin 4, c = 2 ∨ c = 3 →
    generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 →
      ∀ n S, generationVector (Pi.single 0 1) (1 + n) ω S ≠ 0 → S = c := by
  filter_upwards
    [ae_forall_generationVector_dropRows (fun z => ae_pow_pos_of_generationVector_ne_zero
    (choice.offspringSystem law isProperLaw_law.1) z) (Pi.single 0 1)] with ω hω c hc h n S hS
  rw [generationVector_dropRows] at hS
  obtain ⟨R, hR, hp⟩ := hω 1 n S hS
  rw [meanMatrix_offspringSystem_law] at hp
  have e : R = c := by
    by_contra hne
    rw [h] at hR
    exact hR (Pi.single_eq_of_ne hne 1)
  subst e
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Matrix.one_apply] at hp
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hp
    exact lt_irrefl _ hp
  · have h1 := of_reachable ⟨n, hn, hp⟩
    clear hω h hS hR hp
    revert R S
    decide

/-- Almost surely a run of `choice` from rule `0` that holds a rule other than `0` in every
generation after the start grows at some order. -/
theorem ae_exists_growsAtOrder : ∀ᵐ ω ∂offspringArrayLaw offspring,
    (∀ n, ∃ S, S ≠ 0 ∧ generationVector (Pi.single 0 1) (1 + n) ω S ≠ 0) →
      ∃ ρ j, GrowsAtOrder choiceMatrix 1 (fun n => generationVector (Pi.single 0 1) n ω) ρ j := by
  have h := ae_slow_or_growsAtOrder (F := choice.offspringSystem law isProperLaw_law.1) one_pos
    (by rw [meanMatrix_offspringSystem_law]; exact fun ρ hρ => isPeriodMultiple_one hρ)
      (Pi.single 0 1)
  rw [meanMatrix_offspringSystem_law] at h
  filter_upwards [h] with ω hω hne
  rcases hω with ⟨h1, -⟩ | ⟨ρ, -, j, h1⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    obtain ⟨S, hS, hS'⟩ := hne N
    have h2 := hN (1 + N) (Nat.le_add_left N 1) S hS'
    rw [ownRate_eq hS] at h2
    exact absurd h2 (choiceMatrix_self_mem hS).1.not_ge
  · exact ⟨ρ, j, h1⟩

/-- **The rate and the power of a run are random.** From rule `0` of `choice` at its law, with the
period one: with positive probability a run grows at the order `n (3/2) ^ n`; with positive
probability at the order `(3/2) ^ n`; and with positive probability at the order `(6/5) ^ n`. In
each case the counts over the order converge to a limit that is not zero (`GrowsAtOrder`). -/
theorem growsAtOrder_three_orders_pos :
    0 < offspringArrayLaw offspring {ω | GrowsAtOrder (choice.meanMatrix law) 1
      (fun n => generationVector (Pi.single 0 1) n ω) (3 / 2) 1} ∧
    0 < offspringArrayLaw offspring {ω | GrowsAtOrder (choice.meanMatrix law) 1
      (fun n => generationVector (Pi.single 0 1) n ω) (3 / 2) 0} ∧
    0 < offspringArrayLaw offspring {ω | GrowsAtOrder (choice.meanMatrix law) 1
      (fun n => generationVector (Pi.single 0 1) n ω) (6 / 5) 0} := by
  rw [meanMatrix_law]
  obtain ⟨⟨h1r, h1h⟩, ⟨h2r, h2h⟩, h3r, h3h⟩ := ownRate_and_ownHeight
  -- a run that keeps one rule alone grows at the own order of that rule
  have key : ∀ c : Fin 4, c = 2 ∨ c = 3 → ∀ ρ, ownRate choiceMatrix c = ρ →
    ownHeight choiceMatrix c = 1 →
      0 < offspringArrayLaw offspring {ω | GrowsAtOrder choiceMatrix 1
        (fun n => generationVector (Pi.single 0 1) n ω) ρ 0} := fun c hc ρ hρ hh => by
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
    refine (measure_choice_survives_pos hc0).trans_le (measure_mono_ae ?_)
    filter_upwards [ae_eq_of_choice, ae_exists_growsAtOrder] with ω h1 h2 hω
    have h3 := h1 c hc hω.1
    have h4 : ∀ n, ∃ S, S ≠ 0 ∧ generationVector (Pi.single 0 1) (1 + n) ω S ≠ 0 := fun n => by
      obtain ⟨S, hS⟩ := Function.ne_iff.1 (hω.2 (1 + n))
      exact ⟨S, h3 n S hS ▸ hc0, hS⟩
    obtain ⟨ρ', j, h5⟩ := h2 h4
    obtain ⟨N, hN⟩ := eventually_atTop.1 h5.1
    obtain ⟨S, hS, hSr, hSh⟩ := (hN (1 + N) (Nat.le_add_left N 1)).2
    rw [h3 N S hS] at hSr hSh
    obtain rfl : ρ = ρ' := hρ.symm.trans hSr
    obtain rfl : j = 0 := by omega
    exact h5
  refine ⟨?_, key 2 (Or.inl rfl) _ h2r h2h, key 3 (Or.inr rfl) _ h3r h3h⟩
  -- a run that keeps a rule of critical height two at the rate `3/2`
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hT := Skeleton.hasGrowthAt_of_periodMultiple law isProperLaw_law
    (by rw [meanMatrix_law, realRadius_choiceMatrix]; norm_num) one_pos
    (by rw [meanMatrix_law, realRadius_choiceMatrix]; exact isPeriodMultiple_one h32) (R := 0)
      (j := 1)
    (by rw [meanMatrix_law, realRadius_choiceMatrix]; exact ruleHeight_eq_two (Or.inl rfl)) 0
  rw [meanMatrix_law, realRadius_choiceMatrix] at hT
  have hpos : offspringArrayLaw offspring {ω | ∃ S, growthLimit choiceMatrix (3 / 2) 1 1 0
      (Pi.single 0 1) ω S ≠ 0} ≠ 0 := fun h0 => by
    have h1 := hT.means_pos
    rw [Finset.sum_eq_zero fun S _ => ?_] at h1
    · exact lt_irrefl _ h1
    · rw [← hT.mean S]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
      by_contra hne
      exact hω ⟨S, hne⟩
  rw [measure_congr hT.zero] at hpos
  refine (pos_iff_ne_zero.2 hpos).trans_le (measure_mono_ae ?_)
  have hgen0 :=
    ae_pow_pos_of_generationVector_ne_zero (choice.offspringSystem law isProperLaw_law.1)
    (Pi.single 0 1)
  rw [meanMatrix_offspringSystem_law] at hgen0
  filter_upwards [ae_exists_growsAtOrder, hgen0] with ω h2 h6 hω
  have h7 : ∀ n S, generationVector (Pi.single 0 1) (1 + n) ω S ≠ 0 → S ≠ 0 := fun n S hS => by
    obtain ⟨R, -, hp⟩ := h6 (1 + n) S hS
    exact (of_reachable ⟨1 + n, by omega, hp⟩).1
  obtain ⟨ρ', j, h5⟩ := h2 fun n => by
    obtain ⟨S, -, hS⟩ := hω (1 + n)
    exact ⟨S, h7 n S hS, hS⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h5.1
  obtain ⟨hle, T, hT0, hTr, hTh⟩ := hN (1 + N) (Nat.le_add_left N 1)
  obtain ⟨S, hSh, hS⟩ := hω (1 + N)
  have hS32 := (one_le_ruleHeight_iff_ownRate choiceMatrix_nonneg h32 (ownRate_le S)).1 (by omega)
  have hTle : ownHeight choiceMatrix T ≤ 2 := (ruleHeight_le (by
    rw [ownRate_eq (h7 N T hT0)]; exact choiceMatrix_self_pos (h7 N T hT0)) T).1
  have hTr' := ownRate_le T
  have hSH : 2 ≤ ownHeight choiceMatrix S := by unfold ownHeight; rw [hS32]; exact hSh
  rcases hle S hS with h8 | ⟨h8, h9⟩
  · rw [hS32] at h8
    linarith
  · obtain rfl : 3 / 2 = ρ' := hS32.symm.trans h8
    obtain rfl : j = 1 := by omega
    exact h5

/-- **No one order serves for almost every run**: from rule `0` of `choice` at its law, for no rate
and power is it almost sure that a run dies out or grows at that order. -/
theorem not_ae_growsAtOrder (ρ : ℝ) (j : ℕ) : ¬ ∀ᵐ ω ∂offspringArrayLaw offspring,
    (∃ n, generationVector (Pi.single 0 1) n ω = 0) ∨
      GrowsAtOrder (choice.meanMatrix law) 1 (fun n => generationVector (Pi.single 0 1) n ω) ρ j :=
        by
  intro h
  have key : ∀ ρ' j', 0 < offspringArrayLaw offspring {ω | GrowsAtOrder (choice.meanMatrix law) 1
      (fun n => generationVector (Pi.single 0 1) n ω) ρ' j'} → ρ = ρ' ∧ j = j' := fun ρ' j' hp => by
    obtain ⟨ω, hω, h1⟩ := ((frequently_ae_iff.2 hp.ne').and_eventually h).exists
    rcases h1 with ⟨n, hn⟩ | h1
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hω.1
      obtain ⟨S, hS, -⟩ := (hN (max N n) (le_max_left _ _)).2
      refine absurd ?_ hS
      have h2 : generationVector (Pi.single 0 1) (max N n) ω = 0 :=
        monotone_setOf_generationVector_eq_zero (Pi.single 0 1) (le_max_right N n) hn
      exact congrFun h2 S
    · exact h1.unique hω
  have h1 := (key _ _ growsAtOrder_three_orders_pos.1).2
  have h2 := (key _ _ growsAtOrder_three_orders_pos.2.1).2
  omega

end PricedGrammars.RandomOrderWitness
