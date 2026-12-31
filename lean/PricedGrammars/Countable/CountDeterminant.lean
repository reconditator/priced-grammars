/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.IntegerCounts
import PricedGrammars.Classical.LinearAlgebra.LeaveOneOutDeterminant
import PricedGrammars.Classical.NonnegMatrix.SubinvariantDeterminant
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.PlugInConsistency

/-!
# The count system of an integer count vector, by determinants

On a finite set `F` of rules the count system of an integer count vector `N` has the matrix
`1 - M_N`, `M_N` the count kernel, and the charge per node for its right-hand side. This module
defines the determinant of that matrix and Cramer's numerator at a rule, and relates them to the
least solution of the count system. It proves what happens to both when one use of a production is
taken off at a root, the production drawn in proportion to its count: the average of the
determinants is the determinant, and the average of the numerators at a rule `R₀` is at most the
numerator.

## Main definitions

* `CountableSkeleton.IntegerCounts.countDet`, `CountableSkeleton.IntegerCounts.countNumerator` —
  the determinant of `1 - M_N` on `F` and Cramer's numerator at a rule.

## Main results

* `CountableSkeleton.IntegerCounts.sum_mul_countDet_sub_single` — the averaged determinants at a
  rule of `F` that is a root, for a count vector that conserves its roots.
* `CountableSkeleton.IntegerCounts.sum_mul_countNumerator_sub_single_le` — the averaged numerators
  are at most the numerator, at a root of a count vector that conserves its roots, where `F` holds
  the visited rules, at any charge.
* `CountableSkeleton.IntegerCounts.countDet_nonneg`,
  `CountableSkeleton.IntegerCounts.countNumerator_nonneg` — both are nonnegative for a count vector
  that conserves its roots, where `F` holds the visited rules.
* `CountableSkeleton.IntegerCounts.countDet_mul_countSystemSolution` — the determinant times the
  least solution is the numerator, where the count vector conserves and is anchored at its roots and
  `F` holds the visited rules.

## Modeling decisions

* The finite set `F` is any; a statement that needs it asks that `F` holds the visited rules. A rule
  of `F` without a visit has a zero row in the count kernel, so `F` stays fixed while uses are taken
  off.

## Scope

* Only the inequality is proved for the averaged numerators.
* Nothing here is said about random draws.

## Tags

count vector, count system, determinant, Cramer's rule, conservation of flow
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

namespace IntegerCounts

variable {G : CountableSkeleton V}

/-! ### Matrices with averaged rows -/

section Averaged

variable {F : Finset V}

/-- The matrix whose row at `T` is the row of `κ` plus the average of the vectors `b T p` over the
uses `p` at `T`; the average is `0` at a rule without a visit. -/
def averagedMatrix (κ : Matrix F F ℝ) (b : ∀ T, G.Production T → F → ℝ) (N : G.IntegerCounts) :
    Matrix F F ℝ :=
  fun T S => κ T S + (N.visits T : ℝ)⁻¹ * N.statisticSumAt T fun p => b T p S

variable [DecidableEq F] (κ : Matrix F F ℝ) (b : ∀ T, G.Production T → F → ℝ) {N : G.IntegerCounts}

omit [DecidableEq F] in
/-- Taking off one use of a production of `R` changes the row at `R` only. -/
theorem averagedMatrix_sub_single_of_ne {R : V} {p : G.Production R} (hp : N ⟨R, p⟩ ≠ 0)
    {T : F} (hT : (T : V) ≠ R) :
    averagedMatrix κ b (N - oneUse p) T = averagedMatrix κ b N T := by
  funext S
  have hv := visits_add (N - oneUse p) (oneUse p) T
  have hr := statisticSumAt_add (N - oneUse p) (oneUse p) T
    fun p => b T p S
  rw [sub_single_add_single hp, visits_single_of_ne hT, add_zero] at hv
  rw [sub_single_add_single hp, statisticSumAt_single_of_ne hT, add_zero] at hr
  rw [averagedMatrix, averagedMatrix, hv, hr]

/-- **The averaged determinants of the averaged matrix**: at a rule `R` of the finite set `F` with
two visits or more, with one use taken off at `R`, drawn in proportion to the counts, the average of
the determinants is the determinant. -/
theorem sum_mul_det_averagedMatrix_of_ne_one {R : V} (hR : R ∈ F) (h0 : N.visits R ≠ 0)
    (h1 : N.visits R ≠ 1) :
    ∑ p ∈ (N.split R).support,
        (N ⟨R, p⟩ : ℝ) * (averagedMatrix κ b (N - oneUse p)).det =
      N.visits R * (averagedMatrix κ b N).det := by
  have hrow : ∀ M : G.IntegerCounts, averagedMatrix κ b M ⟨R, hR⟩ =
      κ ⟨R, hR⟩ + (M.visits R : ℝ)⁻¹ • ∑ p ∈ (M.split R).support, (M ⟨R, p⟩ : ℝ) • b R p := by
    intro M
    funext S
    rw [averagedMatrix, statisticSumAt_eq_sum]
    simp
  have key := sum_mul_det_updateRow_leaveOneOut (averagedMatrix κ b N) ⟨R, hR⟩ (κ ⟨R, hR⟩)
    (N.split R).support (fun p => (N ⟨R, p⟩ : ℝ)) (b R) (N.sum_split_eq_visits R)
    (by exact_mod_cast h0) (by exact_mod_cast h1)
  rw [← hrow N, updateRow_eq_self] at key
  rw [← key]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_support_split] at hp
  congr 2
  ext T S
  by_cases hT : T = ⟨R, hR⟩
  · subst hT
    have hv := visits_add (N - oneUse p) (oneUse p) R
    have hr := statisticSumAt_add (N - oneUse p) (oneUse p) R
      fun p => b R p S
    rw [sub_single_add_single hp, visits_single_self] at hv
    rw [sub_single_add_single hp, statisticSumAt_single_self] at hr
    rw [updateRow_self, averagedMatrix, hv, eq_sub_of_add_eq hr.symm, statisticSumAt_eq_sum]
    simp
  · rw [updateRow_ne hT, averagedMatrix_sub_single_of_ne κ b hp fun h => hT (Subtype.ext h)]

/-- **The averaged determinants at a rule whose column is the unit column**: for a rule of the
finite set `F` whose column of the averaged matrix is the unit column before and after one use of it
is taken off, drawn in proportion to the counts, the average of the determinants of the averaged
matrix is its determinant. -/
theorem sum_mul_det_averagedMatrix_of_col {R : V} (hR : R ∈ F)
    (hcol : ∀ T, averagedMatrix κ b N T ⟨R, hR⟩ = Pi.single (M := fun _ => ℝ) ⟨R, hR⟩ 1 T)
    (hcol' : ∀ p, N ⟨R, p⟩ ≠ 0 → ∀ T, averagedMatrix κ b (N - oneUse p) T ⟨R, hR⟩ =
      Pi.single (M := fun _ => ℝ) ⟨R, hR⟩ 1 T) :
    ∑ p ∈ (N.split R).support,
        (N ⟨R, p⟩ : ℝ) * (averagedMatrix κ b (N - oneUse p)).det =
      N.visits R * (averagedMatrix κ b N).det := by
  rw [← sum_split_eq_visits, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_support_split] at hp
  rw [det_eq_of_row_of_col_eq_single (R := ⟨R, hR⟩) (fun T hT => ?_) (hcol' p hp) hcol]
  exact averagedMatrix_sub_single_of_ne κ b hp fun h => hT (Subtype.ext h)

end Averaged

/-! ### The determinant and the numerators of the count system -/

section CountSystem

variable (F : Finset V)

/-- The count kernel of an integer count vector on `F`, as a real matrix; the row of a rule without
a visit is zero. -/
def countMatrix (N : G.IntegerCounts) : Matrix F F ℝ :=
  fun T S => (N.visits T : ℝ)⁻¹ * N.statisticSumAt T fun p => (G.mult T p S : ℝ)

/-- The charge per node of an integer count vector on `F`, as a real vector; it is `0` at a rule
without a visit. -/
def countCharge (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) : F → ℝ :=
  fun T => (N.visits T : ℝ)⁻¹ * N.statisticSumAt T fun p => (γ T p : ℝ)

open Classical in
/-- **The determinant of the count system** on `F`: the determinant of `1 - M_N`. -/
def countDet (N : G.IntegerCounts) : ℝ := (1 - N.countMatrix F).det

open Classical in
/-- **Cramer's numerator of the count system** at a rule of `F`: the determinant of `1 - M_N` with
the column of the rule replaced by the charge per node. -/
def countNumerator (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) (R₀ : F) : ℝ :=
  cramer (1 - N.countMatrix F) (N.countCharge F γ) R₀

variable {F}

open Classical in
theorem one_sub_countMatrix_eq (N : G.IntegerCounts) :
    1 - N.countMatrix F = averagedMatrix 1 (fun T p S => -(G.mult T p S : ℝ)) N := by
  ext T S
  rw [Matrix.sub_apply, averagedMatrix, countMatrix, sub_eq_add_neg, ← mul_neg]
  simp only [statisticSumAt, Finsupp.sum, mul_neg, Finset.sum_neg_distrib]

open Classical in
theorem updateCol_countMatrix_eq (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) (R₀ : F) :
    (1 - N.countMatrix F).updateCol R₀ (N.countCharge F γ) =
      averagedMatrix ((1 : Matrix F F ℝ).updateCol R₀ 0)
        (fun T p => Function.update (fun S : F => -(G.mult T p S : ℝ)) R₀ (γ T p : ℝ)) N := by
  ext T S
  by_cases hS : S = R₀
  · subst hS
    simp [averagedMatrix, countCharge]
  · rw [updateCol_ne hS, one_sub_countMatrix_eq]
    simp [averagedMatrix, hS]

variable {N : G.IntegerCounts} {ρ : V →₀ ℕ} {R : V}

open Classical in
/-- The column of `1 - M_N` at a rule without counted references is the unit column. -/
theorem one_sub_countMatrix_col {S : F} (h : N.inflow S = 0) (T : F) :
    (1 - N.countMatrix F) T S = Pi.single (M := fun _ => ℝ) S 1 T := by
  rw [Matrix.sub_apply, countMatrix, statisticSumAt_mult_eq_zero h, mul_zero, sub_zero, one_apply,
    Pi.single_apply]

/-- **The determinant is the average of the determinants** with one use taken off at a root of `F`,
the production drawn in proportion to its count, for a count vector that conserves its roots. -/
theorem sum_mul_countDet_sub_single (h : N.ConservesRoots (Finsupp.single R 1 + ρ)) (hR : R ∈ F) :
    ∑ p ∈ (N.split R).support,
        (N ⟨R, p⟩ : ℝ) * (N - oneUse p).countDet F =
      N.visits R * N.countDet F := by
  classical
  simp only [countDet, one_sub_countMatrix_eq]
  by_cases h1 : N.visits R = 1
  · refine sum_mul_det_averagedMatrix_of_col _ _ hR (fun T => ?_) fun p hp T => ?_
    · rw [← one_sub_countMatrix_eq]
      exact one_sub_countMatrix_col (S := ⟨R, hR⟩) (h.inflow_eq_zero h1) T
    · rw [← one_sub_countMatrix_eq]
      refine one_sub_countMatrix_col (S := ⟨R, hR⟩) ?_ T
      exact Nat.le_zero.1 ((inflow_sub_single_le hp R).trans (h.inflow_eq_zero h1).le)
  · exact sum_mul_det_averagedMatrix_of_ne_one _ _ hR h.visits_ne_zero h1

/-! ### Signs -/

theorem countMatrix_nonneg (N : G.IntegerCounts) (T S : F) : 0 ≤ N.countMatrix F T S :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (N.statisticSumAt_nonneg fun _ => Nat.cast_nonneg _)

theorem countCharge_nonneg (γ : ∀ R, G.Production R → ℝ≥0) (N : G.IntegerCounts) (T : F) :
    0 ≤ N.countCharge F γ T :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (N.statisticSumAt_nonneg fun _ => NNReal.coe_nonneg
      _)

/-- The visits, read as `1` at an unvisited rule: a positive vector. -/
def visitsOrOne (F : Finset V) (N : G.IntegerCounts) : F → ℝ :=
  fun T => if N.visits T = 0 then 1 else N.visits T

theorem visitsOrOne_pos (N : G.IntegerCounts) (T : F) : 0 < N.visitsOrOne F T := by
  rw [visitsOrOne]
  split_ifs with h
  · exact one_pos
  · exact_mod_cast Nat.pos_of_ne_zero h

/-- The visits times the count kernel are the counted references, on a set that holds the visited
rules. -/
theorem vecMul_countMatrix_eq (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) {u : F → ℝ}
    (hu : ∀ T : F, N.visits T ≠ 0 → u T = N.visits T) (S : F) :
    (u ᵥ* N.countMatrix F) S = N.inflow S := by
  have hterm : ∀ T : F,
      u T * N.countMatrix F T S = N.statisticSumAt T fun p => (G.mult T p S : ℝ) := by
    intro T
    rw [countMatrix]
    by_cases h0 : N.visits T = 0
    · rw [h0, statisticSumAt, split_eq_zero_of_visits_eq_zero h0]
      simp
    · rw [hu T h0, mul_inv_cancel_left₀ (by exact_mod_cast h0)]
  rw [vecMul, dotProduct, Finset.sum_congr rfl fun T _ => hterm T,
    Finset.sum_coe_sort F fun T => N.statisticSumAt T fun p => (G.mult T p S : ℝ),
    sum_statisticSumAt_eq_sum hF fun q => (G.mult q.1 q.2 S : ℝ), cast_inflow]

/-- The vector of the visits, read as `1` at an unvisited rule, times the count kernel is at most
that vector, for a count vector that conserves its roots, on a finite set of rules that holds the
visited ones. -/
theorem vecMul_countMatrix_le (h : N.ConservesRoots ρ) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) (S : F) :
    (N.visitsOrOne F ᵥ* N.countMatrix F) S ≤ N.visitsOrOne F S := by
  have hle : N.inflow S ≤ N.visits S := by
    rw [h S]
    exact Nat.le_add_left _ _
  rw [vecMul_countMatrix_eq (u := N.visitsOrOne F) hF fun T h0 => if_neg h0, visitsOrOne]
  split_ifs with h0
  · rw [h0, Nat.le_zero] at hle
    rw [hle]
    simp
  · exact_mod_cast hle

/-- **Without roots the determinant vanishes** at a nonzero count vector that conserves its roots,
on a set that holds the visited rules: the visits are a left null vector of `1 - M_N`. -/
theorem countDet_eq_zero_of_no_roots (h : N.ConservesRoots 0) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F)
    (hN : N ≠ 0) : N.countDet F = 0 := by
  classical
  refine exists_vecMul_eq_zero_iff.1 ⟨fun T : F => (N.visits T : ℝ), ?_, ?_⟩
  · obtain ⟨⟨T, p⟩, hp⟩ := Finsupp.ne_iff.1 hN
    have hT : N.visits T ≠ 0 := fun h0 => hp (by
      rw [← Finsupp.split_apply, split_eq_zero_of_visits_eq_zero h0]
      rfl)
    exact fun h0 => hT (Nat.cast_eq_zero.1 (congrFun h0 ⟨T, hF T hT⟩))
  · funext S
    rw [vecMul_sub, vecMul_one, Pi.sub_apply, vecMul_countMatrix_eq hF fun _ _ => rfl, h S]
    simp

/-- The determinant of the zero count vector is one. -/
theorem countDet_zero : (0 : G.IntegerCounts).countDet F = 1 := by
  classical
  have h : (0 : G.IntegerCounts).countMatrix F = 0 := by
    ext T S
    simp [countMatrix, visits, split_zero]
  rw [countDet, h, sub_zero, det_one]

/-- **The determinant of the count system is nonnegative** for a count vector that conserves its
roots, on a set that holds the visited rules. -/
theorem countDet_nonneg (h : N.ConservesRoots ρ) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) :
    0 ≤ N.countDet F := by
  classical
  exact det_one_sub_nonneg_of_vecMul_le N.countMatrix_nonneg N.visitsOrOne_pos
    (vecMul_countMatrix_le h hF)

/-- **Cramer's numerators of the count system are nonnegative** for a count vector that conserves
its roots, on a set that holds the visited rules. -/
theorem countNumerator_nonneg (γ : ∀ R, G.Production R → ℝ≥0) (h : N.ConservesRoots ρ)
    (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) (R₀ : F) : 0 ≤ N.countNumerator F γ R₀ := by
  classical
  exact cramer_one_sub_nonneg_of_vecMul_le N.countMatrix_nonneg N.visitsOrOne_pos
    (vecMul_countMatrix_le h hF) (N.countCharge_nonneg γ) R₀

/-- **The numerators do not grow on average** when one use is taken off at a root, the production
drawn in proportion to its count, for a count vector that conserves its roots, on a set that holds
the visited rules. -/
theorem sum_mul_countNumerator_sub_single_le (γ : ∀ R, G.Production R → ℝ≥0)
    (h : N.ConservesRoots (Finsupp.single R 1 + ρ)) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) (R₀ : F) :
    ∑ p ∈ (N.split R).support,
        (N ⟨R, p⟩ : ℝ) * (N - oneUse p).countNumerator F γ R₀ ≤
      N.visits R * N.countNumerator F γ R₀ := by
  classical
  have hR : R ∈ F := hF R h.visits_ne_zero
  by_cases h1 : N.visits R = 1
  · by_cases hR₀ : (⟨R, hR⟩ : F) = R₀
    · have hz : ∀ p ∈ (N.split R).support,
          (N ⟨R, p⟩ : ℝ) * (N - oneUse p).countNumerator F γ R₀ = 0 := by
        intro p hp
        rw [mem_support_split] at hp
        have hv := visits_add (N - oneUse p) (oneUse p) R
        rw [sub_single_add_single hp, visits_single_self, h1] at hv
        have hv0 : (N - oneUse p).visits R = 0 := by omega
        rw [countNumerator, cramer_apply, updateCol_countMatrix_eq,
          det_eq_zero_of_row_eq_zero ⟨R, hR⟩ fun S => ?_, mul_zero]
        rw [averagedMatrix, hv0, statisticSumAt, split_eq_zero_of_visits_eq_zero hv0,
          Finsupp.sum_zero_index, mul_zero, add_zero]
        by_cases hS : S = R₀
        · subst hS
          simp
        · rw [updateCol_ne hS, one_apply_ne fun he => hS (he.symm.trans hR₀)]
      rw [Finset.sum_eq_zero hz]
      exact mul_nonneg (Nat.cast_nonneg _) (countNumerator_nonneg γ h hF R₀)
    · refine le_of_eq ?_
      simp only [countNumerator, cramer_apply, updateCol_countMatrix_eq]
      refine sum_mul_det_averagedMatrix_of_col _ _ hR (fun T => ?_) fun p hp T => ?_
      · rw [← updateCol_countMatrix_eq, updateCol_ne hR₀]
        exact one_sub_countMatrix_col (S := ⟨R, hR⟩) (h.inflow_eq_zero h1) T
      · rw [← updateCol_countMatrix_eq, updateCol_ne hR₀]
        refine one_sub_countMatrix_col (S := ⟨R, hR⟩) ?_ T
        exact Nat.le_zero.1 ((inflow_sub_single_le hp R).trans (h.inflow_eq_zero h1).le)
  · refine le_of_eq ?_
    simp only [countNumerator, cramer_apply, updateCol_countMatrix_eq]
    exact sum_mul_det_averagedMatrix_of_ne_one _ _ hR h.visits_ne_zero h1

/-! ### The least solution of the count system -/

/-- **The least solution of the count system is finite** at every rule, for an integer count vector
that conserves its roots and is anchored at them. -/
theorem countSystemSolution_toCounts_ne_top (γ : ∀ R, G.Production R → ℝ≥0)
    (h : N.ConservesRoots ρ) (ha : G.IsAnchored N.toCounts fun S => (ρ S : ℝ≥0∞)) (R : V) :
    G.countSystemSolution γ N.toCounts R ≠ ⊤ := by
  by_cases hR : G.ruleMass N.toCounts R = 0
  · rw [countSystemSolution_eq_zero hR]
    exact ENNReal.zero_ne_top
  obtain ⟨T, hT, hTR⟩ := ha R hR
  have hTfin : G.countSystemSolution γ N.toCounts T ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.div_ne_top ?_ hT)
      (countSystemSolution_le_tsum_div γ hT (ENNReal.natCast_ne_top _) h.conservesFlow)
    rw [tsum_tsum_toCounts_mul N fun R p => (γ R p : ℝ≥0∞)]
    exact ENNReal.sum_ne_top.2 fun q _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hv : G.treeLawVisitation (G.countFreq N.toCounts) T R ≠ 0 := by
    clear hR
    induction hTR with
    | refl => exact treeLawVisitation_self_ne_zero _ _
    | @tail U S _ hUS ih =>
      refine treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih (countKernel_ne_zero ?_ hUS)
      rw [ruleMass_toCounts]
      exact ENNReal.natCast_ne_top _
  exact expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ _ hTfin hv

/-- **The determinant times the least solution is Cramer's numerator**, for an integer count vector
that conserves its roots and is anchored at them, on a finite set of rules that holds the visited
ones. -/
theorem countDet_mul_countSystemSolution (γ : ∀ R, G.Production R → ℝ≥0)
    (h : N.ConservesRoots ρ) (ha : G.IsAnchored N.toCounts fun S => (ρ S : ℝ≥0∞))
    (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) (R₀ : F) :
    N.countDet F * (G.countSystemSolution γ N.toCounts R₀).toReal = N.countNumerator F γ R₀ := by
  classical
  set x := G.countSystemSolution γ N.toCounts with hx
  have hfin : ∀ R, x R ≠ ⊤ := countSystemSolution_toCounts_ne_top γ h ha
  have hker : ∀ T S : V, G.countKernel N.toCounts T S =
      ENNReal.ofReal ((N.visits T : ℝ)⁻¹ * N.statisticSumAt T fun p => (G.mult T p S : ℝ)) :=
    fun T S => by
    have := N.tsum_countFreq_mul T fun p => (G.mult T p S : ℝ≥0)
    simpa [countKernel, meanMatrix_apply] using this
  have hout : ∀ T S : V, S ∉ F → G.countKernel N.toCounts T S = 0 := fun T S hS => by
    have h0 : N.inflow S = 0 := by
      have h1 := h S
      have h2 : N.visits S = 0 := by
        by_contra h3
        exact hS (hF S h3)
      omega
    rw [hker, statisticSumAt_mult_eq_zero h0, mul_zero, ENNReal.ofReal_zero]
  have hsys : (1 - N.countMatrix F) *ᵥ (fun T : F => (x T).toReal) = N.countCharge F γ := by
    funext T
    have heq : x T = G.chargePerNode γ (G.countFreq N.toCounts) T +
        ∑ S ∈ F, G.countKernel N.toCounts T S * x S := by
      have h1 := congrFun (expectedCharge_eq γ (G.countFreq N.toCounts)) T
      rw [Pi.add_apply, NonnegKernel.smul_apply, tsum_eq_sum (s := F) fun S hS => by
        rw [← countKernel, hout T S hS, zero_mul]] at h1
      exact h1
    have hch : (G.chargePerNode γ (G.countFreq N.toCounts) T).toReal = N.countCharge F γ T := by
      rw [chargePerNode_apply, tsum_countFreq_mul]
      exact ENNReal.toReal_ofReal (N.countCharge_nonneg γ T)
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (by
        rw [chargePerNode_apply, tsum_countFreq_mul]
        exact ENNReal.ofReal_ne_top) (ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top (by
        rw [hker]
        exact ENNReal.ofReal_ne_top) (hfin S)), hch, ENNReal.toReal_sum fun S _ =>
        ENNReal.mul_ne_top (by rw [hker]; exact ENNReal.ofReal_ne_top) (hfin S)] at hreal
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, hreal, mulVec, dotProduct,
      ← Finset.sum_coe_sort F fun S => (G.countKernel N.toCounts T S * x S).toReal]
    rw [add_sub_assoc, add_eq_left, sub_eq_zero]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.toReal_mul, hker]
    exact congrArg (· * (x S).toReal) (ENNReal.toReal_ofReal (N.countMatrix_nonneg T S))
  rw [countNumerator, ← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, countDet]

end CountSystem

end IntegerCounts

end CountableSkeleton

end PricedGrammars
