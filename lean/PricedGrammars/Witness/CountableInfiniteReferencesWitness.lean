/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# Witness: infinitely many referenced rules outside the finite sum

The start has the production `⟨R⟩⟨H⟩`; `R` references `S_k` once and `H` references it `4^k` times
with probability `2^{-(k+1)}`, `k = 0, 1, 2, …`; the `S_k` are terminal and every charge is one. The
expected visits to the `S_k` from the start times their expected charges have an infinite sum, while
`R` is visited and has a finite expected charge, no `S_k` leads to another rule or back to itself,
and the square roots of the expected references from `R` times the expected charges have a finite
sum.

## Main results

* `CountableSkeleton.InfiniteReferencesWitness.readings` — the readings above.

## Modeling decisions

* The rules are natural numbers, `0` the start, `1` the rule `R`, `2` the rule `H`, `k + 3` the rule
  `S_k`; every rule has the productions `0, 1, 2, …`, those of the start alike, those of `S_k` too.

## Scope

* One grammar at one law and the unit charge.

## Tags

witness, infinitely many references, pooled estimate, expected visits
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteReferencesWitness

/-- The references: `0` is the start, `1` the rule `R`, `2` the rule `H` and `k + 3` the rule
`S_k`. -/
def body : ℕ → ℕ → (ℕ →₀ ℕ)
  | 0, _ => Finsupp.single 1 1 + Finsupp.single 2 1
  | 1, p => Finsupp.single (p + 3) 1
  | 2, p => Finsupp.single (p + 3) (4 ^ p)
  | _ + 3, _ => 0

/-- The skeleton: every rule has productions `0, 1, 2, …`. -/
@[reducible] def skeleton : CountableSkeleton ℕ where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult := body

/-- The law: production `p` has probability `2^{-(p+1)}` at every rule. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fun p : ℕ => (2⁻¹ : ℝ≥0∞) ^ (p + 1), by
    have := (ENNReal.summable (f := fun p : ℕ => (2⁻¹ : ℝ≥0∞) ^ (p + 1))).hasSum
    rwa [ENNReal.tsum_inv_two_pow_add_one] at this⟩

theorem rows_apply (R p : ℕ) : law.rows R p = (2⁻¹ : ℝ≥0∞) ^ (p + 1) := rfl

theorem finishes : skeleton.extinctionVector law.rows 0 = 1 := by
  have h := fun R => (congrFun (generatingMap_extinctionVector (G := skeleton) law.rows) R).symm
  simp only [generatingMap_apply, rows_apply] at h
  have h3 : ∀ k, skeleton.extinctionVector law.rows (k + 3) = 1 := fun k => by
    rw [h]; simpa [body] using ENNReal.tsum_inv_two_pow_add_one
  have h1 : skeleton.extinctionVector law.rows 1 = 1 := by
    rw [h]; simpa [body, h3] using ENNReal.tsum_inv_two_pow_add_one
  have h2 : skeleton.extinctionVector law.rows 2 = 1 := by
    rw [h]; simpa [body, h3] using ENNReal.tsum_inv_two_pow_add_one
  rw [h]
  have : ∀ p : ℕ, ((body 0 p).prod fun S k => skeleton.extinctionVector law.rows S ^ k) = 1 := by
    intro p
    refine Finset.prod_eq_one fun S hS => ?_
    have : S = 1 ∨ S = 2 := by
      by_contra hc
      push Not at hc
      simp [body, hc.1.symm, hc.2.symm] at hS
    rcases this with rfl | rfl <;> simp [h1, h2]
  simpa [this] using ENNReal.tsum_inv_two_pow_add_one

theorem meanMatrix_leaf (k T : ℕ) : skeleton.meanMatrix law.rows (k + 3) T = 0 := by
  simp [meanMatrix_apply, body]

theorem treeLawVisitation_leaf (k T : ℕ) (h : k + 3 ≠ T) :
    skeleton.treeLawVisitation law.rows (k + 3) T = 0 := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head ((NonnegKernel.green_apply_ne_zero_iff _ _ _).1 hne) with
    h1 | ⟨c, hc, _⟩
  · exact h h1
  · exact hc (meanMatrix_leaf k c)

theorem treeLawVisitation_leaf_self (k : ℕ) :
    skeleton.treeLawVisitation law.rows (k + 3) (k + 3) = 1 := by
  rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same,
    NonnegKernel.smul_apply, ENNReal.tsum_eq_zero.2, add_zero]
  intro T
  by_cases h : k + 3 = T
  · subst h; rw [NonnegKernel.transpose_apply, meanMatrix_leaf, zero_mul]
  · rw [treeLawVisitation_leaf k T h, mul_zero]

theorem treeLawVisitation_mul_meanMatrix_le (R S T : ℕ) :
    skeleton.treeLawVisitation law.rows R S * skeleton.meanMatrix law.rows S T ≤
    skeleton.treeLawVisitation law.rows R T := by
  conv_rhs => rw [treeLawVisitation_eq_single_add]
  rw [Pi.add_apply, NonnegKernel.smul_apply]
  refine le_trans ?_ le_add_self
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum S)
  rw [NonnegKernel.transpose_apply, mul_comm]

theorem one_le_treeLawVisitation_start : 1 ≤ skeleton.treeLawVisitation law.rows 0 0 := by
  rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same]
  exact le_self_add

theorem meanMatrix_start (j : ℕ) (hj : j = 1 ∨ j = 2) : skeleton.meanMatrix law.rows 0 j = 1 := by
  rcases hj with rfl | rfl <;>
    simp [meanMatrix_apply, body]

theorem one_le_treeLawVisitation (j : ℕ) (hj : j = 1 ∨ j = 2) :
    1 ≤ skeleton.treeLawVisitation law.rows 0 j := by
  refine le_trans ?_ (treeLawVisitation_mul_meanMatrix_le 0 0 j)
  rw [meanMatrix_start j hj, mul_one]; exact one_le_treeLawVisitation_start

theorem visited : skeleton.treeLawVisitation law.rows 0 1 ≠ 0 :=
  (zero_lt_one.trans_le (one_le_treeLawVisitation 1 (Or.inl rfl))).ne'

theorem meanMatrix_one (k : ℕ) : skeleton.meanMatrix law.rows 1 (k + 3) = 2⁻¹ ^ (k + 1) := by
  rw [meanMatrix_apply, tsum_eq_single k]
  · simp [body]; rfl
  · intro p hp; simp [body, hp]

theorem meanMatrix_two (k : ℕ) :
    skeleton.meanMatrix law.rows 2 (k + 3) = 2⁻¹ ^ (k + 1) * 4 ^ k := by
  rw [meanMatrix_apply, tsum_eq_single k]
  · simp [body]; rfl
  · intro p hp; simp [body, hp]

theorem chargePerNode_eq_one (R : ℕ) :
    skeleton.chargePerNode skeleton.unitCharge law.rows R = 1 := by
  simp [unitCharge, chargePerNode_apply]

theorem expectedCharge_leaf (k : ℕ) :
    skeleton.expectedCharge skeleton.unitCharge law.rows (k + 3) = 1 := by
  rw [expectedCharge_eq, Pi.add_apply, chargePerNode_eq_one, NonnegKernel.smul_apply]
  simp [meanMatrix_leaf]

theorem expectedCharge_one_ne_top : skeleton.expectedCharge skeleton.unitCharge law.rows 1 ≠ ⊤ := by
  rw [expectedCharge_eq, Pi.add_apply, chargePerNode_eq_one, NonnegKernel.smul_apply]
  have : ∀ S, skeleton.meanMatrix law.rows 1 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S =
      ∑' p : ℕ, if p + 3 = S then (2⁻¹ : ℝ≥0∞) ^ (p + 1) else 0 := fun S => by
    rw [meanMatrix_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    split_ifs with h
    · subst h; simp [body, expectedCharge_leaf]; rfl
    · simp [body, h]
  simp_rw [this]
  rw [ENNReal.tsum_comm]
  have h2 : ∀ p : ℕ, (∑' S : ℕ, if p + 3 = S then (2⁻¹ : ℝ≥0∞) ^ (p + 1) else 0) =
      2⁻¹ ^ (p + 1) := fun p =>
    (tsum_eq_single (p + 3) fun S hS => if_neg hS.symm).trans (if_pos rfl)
  simp_rw [h2]
  rw [ENNReal.tsum_inv_two_pow_add_one]; simp

/-- The rules `S_k`. -/
def leafRules : Set ℕ := {S | 3 ≤ S}

theorem infinite_leaves : leafRules.Infinite := Set.infinite_of_injective_forall_mem
  (f := fun k => k + 3) (fun a b h => by simpa using h) fun k => Nat.le_add_left 3 k

theorem tsum_leaves_eq (f : ℕ → ℝ≥0∞) : ∑' S : leafRules, f S = ∑' k, f (k + 3) := by
  let e : ℕ ≃ leafRules := ⟨fun k => ⟨k + 3, Nat.le_add_left 3 k⟩, fun S => S.1 - 3,
    fun k => by simp, fun S => Subtype.ext (Nat.sub_add_cancel S.2)⟩
  exact (e.tsum_eq fun S : leafRules => f S).symm

/-- The expected visits from the start times the expected charges of the `S_k` have an infinite sum.
Here the charge is the unit charge and production `p` of every rule has probability `2^{-(p+1)}`. -/
theorem tsum_treeLawVisitation_mul_eq_top :
    ∑' S : leafRules, skeleton.treeLawVisitation law.rows 0 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S = ⊤ := by
  rw [tsum_leaves_eq fun S => skeleton.treeLawVisitation law.rows 0 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S]
  refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (c := 2⁻¹) (by simp)).ge.trans (ENNReal.tsum_le_tsum fun k => ?_))
  rw [expectedCharge_leaf, mul_one]
  refine le_trans ?_ ((mul_le_mul_left (one_le_treeLawVisitation 2 (Or.inr rfl)) _).trans
    (treeLawVisitation_mul_meanMatrix_le 0 2 (k + 3)))
  rw [one_mul, meanMatrix_two, pow_succ, mul_right_comm, ← mul_pow]
  refine le_mul_of_one_le_left' (one_le_pow₀ ?_)
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  exact one_le_two

/-- The square roots of the expected references from `R` times the expected charges have a finite
sum. Here the charge is the unit charge and production `p` of every rule has probability
`2^{-(p+1)}`. -/
theorem tsum_sqrt_ne_top :
    ∑' S : leafRules, (skeleton.meanMatrix law.rows 1 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S) ^ (1 / 2 : ℝ) ≠ ⊤ := by
  rw [tsum_leaves_eq fun S => (skeleton.meanMatrix law.rows 1 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S) ^ (1 / 2 : ℝ)]
  have h : ∀ k : ℕ, (skeleton.meanMatrix law.rows 1 (k + 3) *
        skeleton.expectedCharge skeleton.unitCharge law.rows (k + 3)) ^
      (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ (k + 1) := fun k => by
    rw [meanMatrix_one, expectedCharge_leaf, mul_one, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_comm]
  simp_rw [h]
  rw [ENNReal.tsum_geometric_add_one]
  have hlt : (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) < 1 := ENNReal.rpow_lt_one (by simp) (by norm_num)
  exact ENNReal.mul_ne_top hlt.ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne')

/-- **The conditions of the pooled estimate at infinitely many references**: a positive charge and a
law that finishes from the start; the visited rule `R` of finite expected charge references every
rule of the infinite set of the `S_k`; the expected visits times the expected charges have an
infinite sum over it; none of its rules leads to another rule or back to itself; and the square
roots of the expected references times the expected charges have a finite sum. Here the charge is
the unit charge and production `p` of every rule has probability `2^{-(p+1)}`. -/
theorem readings :
    skeleton.IsPositiveCharge skeleton.unitCharge ∧ skeleton.extinctionVector law.rows 0 = 1 ∧
      skeleton.treeLawVisitation law.rows 0 1 ≠ 0 ∧
      skeleton.expectedCharge skeleton.unitCharge law.rows 1 ≠ ⊤ ∧
      leafRules.Infinite ∧ (∀ S, skeleton.meanMatrix law.rows 1 S ≠ 0 ↔ S ∈ leafRules) ∧
      ∑' S : leafRules, skeleton.treeLawVisitation law.rows 0 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S = ⊤ ∧
      (∀ S ∈ leafRules, ∀ T, S ≠ T → skeleton.treeLawVisitation law.rows S T = 0) ∧
      (∀ S ∈ leafRules, skeleton.treeLawVisitation law.rows S S = 1) ∧
      ∑' S : leafRules, (skeleton.meanMatrix law.rows 1 S *
        skeleton.expectedCharge skeleton.unitCharge law.rows S) ^ (1 / 2 : ℝ) ≠ ⊤ := by
  refine ⟨skeleton.isPositiveCharge_unitCharge, finishes, visited, expectedCharge_one_ne_top,
      infinite_leaves, fun S => ?_,
    tsum_treeLawVisitation_mul_eq_top, fun S hS T h => ?_, fun S hS => ?_, tsum_sqrt_ne_top⟩
  · constructor
    · intro h
      by_contra hS
      refine h ?_
      rw [meanMatrix_apply]
      refine ENNReal.tsum_eq_zero.2 fun p => ?_
      have hp : p + 3 ≠ S := fun hp => hS (hp ▸ Nat.le_add_left 3 p)
      simp [body, hp]
    · intro hS
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
      rw [meanMatrix_one]
      exact pow_ne_zero _ (by simp)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
    exact treeLawVisitation_leaf k T h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
    exact treeLawVisitation_leaf_self k

end InfiniteReferencesWitness

end CountableSkeleton

end PricedGrammars
