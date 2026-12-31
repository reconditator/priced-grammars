/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.Finishing

/-!
# Class D without a bounded density

`R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε` at `(1/4, 1/4, 1/2)` (`i ≥ 0`): the mean matrix has
`M(i, i+1) = M(i, 0) = 1/2`, every row of mean one. The law is strictly positive and irreducible,
with `v^pf ≡ 1` at `ρ_pf = 1` (T1), at most two references per production, `ε` at probability `1/2`
(a finishing floor) and `R_0` a hub at one step with `c′ = 1/2` (the Doeblin condition (Dn)): it is
in class D. The left eigenvector is `u^pf(i) = 2^{−(i+1)}`, a probability. The climb gives `M^t(i,
i+t) ≥ 2^{−t}`, so `M^t(i, i+t)/u^pf(i+t) ≥ 2^{i+1}` is unbounded in `i` at every `t`: no power of
the mean matrix has a bounded density with respect to `u^pf`. Every rule draws a production with two
references with probability `1/2`, so the law is lumpable with one class, of mean one.

## Main definitions

* `CountableSkeleton.DoublingResetWitness.doublingReset` — the skeleton on `ℕ`.
* `CountableSkeleton.DoublingResetWitness.doublingResetRow`,
  `CountableSkeleton.DoublingResetWitness.doublingResetLaw` — the row and the law.
* `CountableSkeleton.DoublingResetWitness.boundedPerronVector` — `v^pf ≡ 1` at `ρ_pf = 1`.
* `CountableSkeleton.DoublingResetWitness.leftVector` — `u^pf(i) = 2^{−(i+1)}`.

## Main results

* `CountableSkeleton.DoublingResetWitness.isClassD` — class D (from
  `CountableSkeleton.DoublingResetWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.DoublingResetWitness.refsBoundedBy_two`,
  `CountableSkeleton.DoublingResetWitness.hasFinishingFloor`,
  `CountableSkeleton.DoublingResetWitness.isHub`).
* `CountableSkeleton.DoublingResetWitness.tsum_leftVector_mul_meanMatrix`,
  `CountableSkeleton.DoublingResetWitness.tsum_leftVector` — `u^pf M = u^pf`, `Σ u^pf = 1`.
* `CountableSkeleton.DoublingResetWitness.inv_two_pow_le_pow_apply` — `M^t(i, i+t) ≥ 2^{−t}`.
* `CountableSkeleton.DoublingResetWitness.not_exists_bounded_density` — no `C < ∞` with
  `M^t(i, j) ≤ C u^pf(j)` at every `i`, `j`, at any `t`.
* `CountableSkeleton.DoublingResetWitness.isLumpable`,
  `CountableSkeleton.DoublingResetWitness.lumpedMeanMatrix_eq_one` — lumpable with one class, of
  mean one.

## Modeling decisions

* A bounded density of `M^t` with respect to `u^pf` is read as `M^t(i, j) ≤ C u^pf(j)` for a
  finite `C`.

## Scope

A witness at one law.

## Tags

witness, countable skeleton, class D, Perron vector, left eigenvector, bounded density, lumpable
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoublingResetWitness

/-- **Doubling up or resetting**: rule `i` is `R_i`, with the productions `⟨R_{i+1}⟩⟨R_{i+1}⟩`,
`⟨R_0⟩⟨R_0⟩` and `ε`. -/
abbrev doublingReset : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult i := ![Finsupp.single (i + 1) 2, Finsupp.single 0 2, 0]

/-- The real row `(1/4, 1/4, 1/2)`, the same at every rule. -/
def doublingResetRow : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

theorem doublingResetRow_pos (p : Fin 3) : 0 < doublingResetRow p := by
  fin_cases p <;> norm_num [doublingResetRow]

/-- **The law**: `(1/4, 1/4, 1/2)` at every rule. -/
def doublingResetLaw : doublingReset.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun p => ENNReal.ofReal (doublingResetRow p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (doublingResetRow_pos p).le,
      Fin.sum_univ_three]
    change ENNReal.ofReal (1 / 4 + 1 / 4 + 1 / 2) = 1
    norm_num)

theorem doublingResetLaw_rows (i : ℕ) (p : Fin 3) :
    doublingResetLaw.rows i p = ENNReal.ofReal (doublingResetRow p) := rfl

/-- **Every production has positive probability** under the doubling-reset law. -/
theorem isPositiveLaw_doublingResetLaw : IsPositiveLaw doublingResetLaw := fun _ p =>
  ENNReal.ofReal_pos.2 (doublingResetRow_pos p)

/-- **At most two references per production** of the doubling-reset skeleton. -/
theorem refsBoundedBy_two : doublingReset.RefsBoundedBy 2 := by
  intro i p
  change ((![Finsupp.single (i + 1) 2, Finsupp.single 0 2, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
  fin_cases p <;> simp

theorem refs_zero (i : ℕ) : doublingReset.Refs i 0 := ⟨(1 : Fin 3), by simp⟩

theorem reach_zero (S : ℕ) : doublingReset.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail ⟨(0 : Fin 3), by simp⟩

/-- **The mean matrix of the doubling-reset law is irreducible.** -/
theorem isIrreducible_meanMatrix :
    (doublingReset.meanMatrix doublingResetLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_doublingResetLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-! ### The mean matrix -/

theorem four_inv_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

theorem ofReal_quarter_mul_two : ENNReal.ofReal (1 / 4) * 2 = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **The mean matrix of the doubling-reset law acting on a vector**:
`(M y)(i) = y(i+1)/2 + y(0)/2`. -/
theorem meanMatrix_smul_apply' (y : ℕ → ℝ≥0∞) (i : ℕ) :
    (doublingReset.meanMatrix doublingResetLaw.rows • y) i = 2⁻¹ * y (i + 1) + 2⁻¹ * y 0 := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_three, doublingResetLaw_rows,
    doublingResetLaw_rows, doublingResetLaw_rows]
  simp [doublingResetRow, ← ofReal_quarter_mul_two, mul_assoc]

theorem meanMatrix_apply_eq_smul (i j : ℕ) :
    doublingReset.meanMatrix doublingResetLaw.rows i j =
      (doublingReset.meanMatrix doublingResetLaw.rows • fun x => if x = j then 1 else 0) i := by
  rw [NonnegKernel.smul_apply]
  simp

theorem meanMatrix_apply_succ (i j : ℕ) :
    doublingReset.meanMatrix doublingResetLaw.rows i (j + 1) = if i = j then 2⁻¹ else 0 := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_apply']
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem meanMatrix_apply_zero (i : ℕ) :
    doublingReset.meanMatrix doublingResetLaw.rows i 0 = 2⁻¹ := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_apply']
  simp

theorem meanMatrix_apply_succ_self (i : ℕ) :
    doublingReset.meanMatrix doublingResetLaw.rows i (i + 1) = 2⁻¹ := by
  rw [meanMatrix_apply_succ, if_pos rfl]

/-! ### Class D -/

/-- **T1 at `ρ_pf = 1` with `v^pf ≡ 1`**: every row of the mean matrix of the doubling-reset law has
mean one. -/
def boundedPerronVector : (doublingReset.meanMatrix doublingResetLaw.rows).BoundedPerronVector where
  radius := 1
  vec := fun _ => 1
  eq := by
    funext i
    rw [meanMatrix_smul_apply', one_smul, mul_one, ENNReal.inv_two_add_inv_two]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **The doubling-reset law has the Doeblin condition (Dn) at `n_{Dn} = 1` with the hub `R_0`**,
`c′ = 1/2`: `M(R_i, R_0) ≥ 1/2` at every rule. -/
theorem isHub : doublingReset.IsHub doublingResetLaw.rows 1 0 2⁻¹ := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨le_rfl, by simp, fun i => ?_⟩
  rw [pow_one, meanMatrix_apply_eq_smul, meanMatrix_smul_apply']
  simp

/-- **The doubling-reset law has a finishing floor**: `ε` has probability `1/2` at every rule. -/
theorem hasFinishingFloor : doublingReset.HasFinishingFloor doublingResetLaw.rows := by
  refine ⟨1, ENNReal.ofReal (1 / 2), by simp, fun i => ?_⟩
  rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
  refine le_trans ?_ (ENNReal.le_tsum (2 : Fin 3))
  change ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (doublingResetRow 2) *
    (0 : ℕ →₀ ℕ).prod (fun S k => (0 : ℕ → ℝ≥0∞) S ^ k)
  rw [Finsupp.prod_zero_index, mul_one]
  rfl

/-- **The doubling-reset law is in class D**: irreducible, T1, at most two references per
production, a finishing floor, and the Doeblin condition (Dn). -/
theorem isClassD : doublingReset.IsClassD doublingResetLaw.rows :=
  ⟨isIrreducible_meanMatrix, ⟨boundedPerronVector⟩, ⟨2, refsBoundedBy_two⟩, hasFinishingFloor,
    1, 2⁻¹, PMF.pure 0, isHub⟩

/-! ### The left eigenvector and no bounded density -/

/-- The left eigenvector `u^pf(i) = 2^{−(i+1)}` of the mean matrix of the doubling-reset law. -/
def leftVector (i : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (i + 1)

/-- **The left eigenvector is a probability**: `Σ_i u^pf(i) = 1 = ⟨u^pf, v^pf⟩`. -/
theorem tsum_leftVector : ∑' i, leftVector i = 1 := by
  simp only [leftVector, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **`u^pf` is a left eigenvector at `ρ_pf = 1`** of the mean matrix of the doubling-reset law:
`Σ_i u(i) M(i, j) = u(j)`. -/
theorem tsum_leftVector_mul_meanMatrix (j : ℕ) :
    ∑' i, leftVector i * doublingReset.meanMatrix doublingResetLaw.rows i j = leftVector j := by
  rcases j with _ | j
  · simp_rw [meanMatrix_apply_zero]
    rw [ENNReal.tsum_mul_right, tsum_leftVector, one_mul, leftVector, zero_add, pow_one]
  · simp_rw [meanMatrix_apply_succ, mul_ite, mul_zero]
    rw [tsum_ite_eq, leftVector, leftVector, pow_succ _ (j + 1)]

/-- The climb `R_i → R_{i+1} → ⋯ → R_{i+t}` has mean at least `2^{−t}` under the doubling-reset law.
-/
theorem inv_two_pow_le_pow_apply (t i : ℕ) :
    2⁻¹ ^ t ≤ (doublingReset.meanMatrix doublingResetLaw.rows ^ t) i (i + t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [show doublingReset.meanMatrix doublingResetLaw.rows ^ (t + 1) =
      doublingReset.meanMatrix doublingResetLaw.rows *
        doublingReset.meanMatrix doublingResetLaw.rows ^ t from pow_succ' _ _,
      NonnegKernel.mul_apply]
    refine le_trans ?_ (ENNReal.le_tsum (i + 1))
    rw [meanMatrix_apply_succ_self, pow_succ' (2⁻¹ : ℝ≥0∞), show i + (t + 1) = i + 1 + t by omega]
    exact mul_le_mul' le_rfl (ih (i + 1))

/-- **No power of the mean matrix of the doubling-reset law has a bounded density with respect to
`u^pf`**: `M^t(i, i+t)/u^pf(i+t) ≥ 2^{i+1}` is unbounded in `i`, at every `t`. -/
theorem not_exists_bounded_density (t : ℕ) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i j,
      (doublingReset.meanMatrix doublingResetLaw.rows ^ t) i j ≤ C * leftVector j := by
  rintro ⟨C, hC, h⟩
  have key : ∀ i : ℕ, (2 : ℝ≥0∞) ^ (i + 1) ≤ C := by
    intro i
    have h1 := (inv_two_pow_le_pow_apply t i).trans (h i (i + t))
    rw [leftVector] at h1
    have h2 : (2 : ℝ≥0∞) ^ (i + t + 1) * 2⁻¹ ^ (i + t + 1) = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc (2 : ℝ≥0∞) ^ (i + 1) = 2 ^ (i + t + 1) * 2⁻¹ ^ t := by
          rw [show i + t + 1 = (i + 1) + t by omega, pow_add (2 : ℝ≥0∞) (i + 1) t, mul_assoc,
            ← mul_pow,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
      _ ≤ 2 ^ (i + t + 1) * (C * 2⁻¹ ^ (i + t + 1)) := by gcongr
      _ = C := by rw [mul_comm C, ← mul_assoc, h2, one_mul]
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC
  have := key n
  have h2 : (n : ℝ≥0∞) < 2 ^ (n + 1) := by
    have : (n : ℝ≥0∞) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact this.trans_le (pow_le_pow_right₀ one_le_two (by omega))
  exact absurd (hn.trans (h2.trans_le this)) (lt_irrefl _)

/-! ### Lumpable with one class -/

/-- **The doubling-reset law is lumpable with one class**: every rule draws a production with two
references with probability `1/2` and a production with no references with probability `1/2`. -/
theorem isLumpable : doublingReset.IsLumpable doublingResetLaw.rows (fun _ => ()) := by
  intro R R' _ c
  have hrow : ∀ p, doublingResetLaw.rows R p = doublingResetLaw.rows R' p := fun _ => rfl
  simp only [hrow]
  refine tsum_congr fun p => ?_
  fin_cases p <;> simp [Finsupp.mapDomain_single]

/-- **The lumped mean of the doubling-reset law is one**: the generation sizes have mean one per
node (a critical binary branching of the class counts). -/
theorem lumpedMeanMatrix_eq_one :
    doublingReset.lumpedMeanMatrix doublingResetLaw.rows (fun _ => ()) () () = 1 := by
  unfold lumpedMeanMatrix classCountMean
  rw [dif_pos ⟨0, rfl⟩, tsum_fintype, Fin.sum_univ_three, doublingResetLaw_rows,
    doublingResetLaw_rows, doublingResetLaw_rows]
  simpa [doublingResetRow, Finsupp.mapDomain_single, four_inv_mul_two] using
    ENNReal.inv_two_add_inv_two

end DoublingResetWitness

end CountableSkeleton

end PricedGrammars
