/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.DoeblinObstruction
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.Finishing

/-!
# The Doeblin condition is not closed under assembly

One skeleton: `o → ⟨o⟩ | ⟨A_0⟩ | ε`, `A_n → ⟨B_n⟩ | ⟨o⟩ | ⟨A_{n+1}⟩ | ε`,
`B_n → ⟨o⟩ | ⟨A_n⟩ | ε` (`n ≥ 0`), with `lk_n = 2^{−(n+3)}`. Both laws give `o` the row
`(1/2, 1/4, 1/4)`. The law `Q` has `A_n` at `(1/2, lk_n, lk_n, rest)` and `B_n` at
`(1/2, lk_n, rest)`; the law `Q′` has `A_n` at `(lk_n, 1/2, lk_n, rest)` and `B_n` at
`(lk_n, 1/2, rest)`. Every row is strictly positive. Each law is irreducible and has (Dn) in hub
form at `o` with `n_{Dn} = 2`, `c′ = 1/4` (`Q`: `A_n → B_n → o`, `B_n → o → o`; `Q′`:
`A_n → o → o`, `B_n → A_n → o`, each at `1/2·1/2`). The assembly takes `A_n` from `Q` and `B_n`
from `Q′`: it is irreducible, but from `A_n` the mass leaves the pair `{A_n, B_n}` only through a
step of mean `lk_n`, so after `m` steps at most `2m·lk_n` of it lies off the rules `A_j`, `B_j`
(`j ≥ n`). Every entry `M^m(A_n, S)` tends to zero as `n → ∞`, and (Dn) fails.

## Main definitions

* `CountableSkeleton.DoeblinAssemblyWitness.assembly` — the skeleton on `Option (Bool × ℕ)`.
* `CountableSkeleton.DoeblinAssemblyWitness.leak` — `lk_n = 2^{−(n+3)}`.
* `CountableSkeleton.DoeblinAssemblyWitness.hubRowO`,
  `CountableSkeleton.DoeblinAssemblyWitness.rowA`,
  `CountableSkeleton.DoeblinAssemblyWitness.rowB`, `CountableSkeleton.DoeblinAssemblyWitness.law`
  — the rows and the family of laws; `CountableSkeleton.DoeblinAssemblyWitness.firstLaw` (`Q`),
  `CountableSkeleton.DoeblinAssemblyWitness.secondLaw` (`Q′`),
  `CountableSkeleton.DoeblinAssemblyWitness.assemblyLaw` (the assembly).

## Main results

* `CountableSkeleton.DoeblinAssemblyWitness.assemblyLaw_rows` — the assembly takes its rows from
  `Q` at `A_n` and from `Q′` at `B_n`.
* `CountableSkeleton.DoeblinAssemblyWitness.isPositiveLaw_law`,
  `CountableSkeleton.DoeblinAssemblyWitness.isIrreducible_meanMatrix` — every law of the family is
  strictly positive and irreducible.
* `CountableSkeleton.DoeblinAssemblyWitness.isHub_law`,
  `CountableSkeleton.DoeblinAssemblyWitness.isDoeblin_law` — (Dn) in hub form under `Q` and `Q′`.
* `CountableSkeleton.DoeblinAssemblyWitness.pow_smul_le`,
  `CountableSkeleton.DoeblinAssemblyWitness.tendsto_meanMatrix_pow` — under the assembly
  `M^m(A_n, S) → 0` as `n → ∞`, at every `m` and `S`.
* `CountableSkeleton.DoeblinAssemblyWitness.not_isDoeblin_assemblyLaw`,
  `CountableSkeleton.DoeblinAssemblyWitness.doeblin_not_closed_under_assembly` — (Dn) fails for the
  assembly; the conjunction.

## Modeling decisions

* `none` is `o`, `some (false, n)` is `A_n`, `some (true, n)` is `B_n`. The three laws are one
  family `law sA sB` indexed by which form each of the rows of `A_n` and `B_n` takes.
* The bound after `m` steps is `2m·lk_n`, enough for the limit.

## Scope

A witness. The charge plays no part.

## Tags

witness, countable skeleton, Doeblin condition, hub, assembly
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoeblinAssemblyWitness

/-- **The skeleton**: `none` is `o`, `some (false, n)` is `A_n`, `some (true, n)` is `B_n`;
`o → ⟨o⟩ | ⟨A_0⟩ | ε`, `A_n → ⟨B_n⟩ | ⟨o⟩ | ⟨A_{n+1}⟩ | ε`, `B_n → ⟨o⟩ | ⟨A_n⟩ | ε`. -/
abbrev assembly : CountableSkeleton (Option (Bool × ℕ)) where
  Production r := match r with
    | none => Fin 3
    | some (false, _) => Fin 4
    | some (true, _) => Fin 3
  countable r := match r with
    | none => inferInstance
    | some (false, _) => inferInstance
    | some (true, _) => inferInstance
  nonempty r := match r with
    | none => inferInstance
    | some (false, _) => inferInstance
    | some (true, _) => inferInstance
  mult r := match r with
    | none => ![Finsupp.single none 1, Finsupp.single (some (false, 0)) 1, 0]
    | some (false, n) => ![Finsupp.single (some (true, n)) 1, Finsupp.single none 1,
        Finsupp.single (some (false, n + 1)) 1, 0]
    | some (true, n) => ![Finsupp.single none 1, Finsupp.single (some (false, n)) 1, 0]

/-- The leak `lk_n = 2^{−(n+3)}`. -/
def leak (n : ℕ) : ℝ := (1 / 2) ^ (n + 3)

theorem leak_pos (n : ℕ) : 0 < leak n := by unfold leak; positivity

theorem leak_le (n : ℕ) : leak n ≤ 1 / 8 := by
  unfold leak
  calc (1 / 2 : ℝ) ^ (n + 3) ≤ (1 / 2) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 8 := by norm_num

/-- The row of `o`: `(1/2, 1/4, 1/4)`. -/
def hubRowO : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- The row of `A_n`: `(1/2, lk_n, lk_n, rest)` (the first law), `(lk_n, 1/2, lk_n, rest)` (the
second law, `swap = true`). -/
def rowA (swap : Bool) (n : ℕ) : Fin 4 → ℝ :=
  if swap then ![leak n, 1 / 2, leak n, 1 / 2 - 2 * leak n]
  else ![1 / 2, leak n, leak n, 1 / 2 - 2 * leak n]

/-- The row of `B_n`: `(1/2, lk_n, rest)` (the first law), `(lk_n, 1/2, rest)` (the second law,
`swap = true`). -/
def rowB (swap : Bool) (n : ℕ) : Fin 3 → ℝ :=
  if swap then ![leak n, 1 / 2, 1 / 2 - leak n] else ![1 / 2, leak n, 1 / 2 - leak n]

theorem hubRowO_pos (p : Fin 3) : 0 < hubRowO p := by fin_cases p <;> norm_num [hubRowO]

theorem rowA_pos (swap : Bool) (n : ℕ) (p : Fin 4) : 0 < rowA swap n p := by
  have h1 := leak_pos n
  have h2 := leak_le n
  cases swap <;> fin_cases p <;> simp [rowA] <;> linarith

theorem rowB_pos (swap : Bool) (n : ℕ) (p : Fin 3) : 0 < rowB swap n p := by
  have h1 := leak_pos n
  have h2 := leak_le n
  cases swap <;> fin_cases p <;> simp [rowB] <;> linarith

/-- **The laws**: `law sA sB` takes the rows of `A_n` with `swap = sA` and of `B_n` with
`swap = sB`; `law false false` is `Q`, `law true true` is `Q′`, and `law false true` is their
assembly (`A_n` from `Q`, `B_n` from `Q′`). -/
def law (sA sB : Bool) : assembly.ProperLaw where
  productionLaw r := match r with
    | none => PMF.ofFintype (fun p => ENNReal.ofReal (hubRowO p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hubRowO_pos p).le]
        simp [hubRowO, Fin.sum_univ_three]; norm_num)
    | some (false, n) => PMF.ofFintype (fun p => ENNReal.ofReal (rowA sA n p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (rowA_pos sA n p).le]
        cases sA <;> simp [rowA, Fin.sum_univ_four] <;> ring_nf)
    | some (true, n) => PMF.ofFintype (fun p => ENNReal.ofReal (rowB sB n p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (rowB_pos sB n p).le]
        cases sB <;> simp [rowB, Fin.sum_univ_three] <;> ring_nf)

/-- `Q`: both rows unswapped. -/
abbrev firstLaw : assembly.ProperLaw := law false false

/-- `Q′`: both rows swapped. -/
abbrev secondLaw : assembly.ProperLaw := law true true

/-- **The assembly**: `A_n` from `Q`, `B_n` from `Q′`. -/
abbrev assemblyLaw : assembly.ProperLaw := law false true

/-- The assembly takes its rows at `A_n` from `Q` and at `B_n` from `Q′`, and the common row at
`o`. -/
theorem assemblyLaw_rows :
    (∀ n, assemblyLaw.productionLaw (some (false, n)) = firstLaw.productionLaw (some (false, n)))
      ∧ (∀ n, assemblyLaw.productionLaw (some (true, n)) =
        secondLaw.productionLaw (some (true, n))) ∧
      assemblyLaw.productionLaw none = firstLaw.productionLaw none ∧
      firstLaw.productionLaw none = secondLaw.productionLaw none :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- **Every production has positive probability**, under every law of the family. -/
theorem isPositiveLaw_law (sA sB : Bool) : IsPositiveLaw (law sA sB) := by
  intro r p
  match r with
  | none => exact ENNReal.ofReal_pos.2 (hubRowO_pos p)
  | some (false, n) => exact ENNReal.ofReal_pos.2 (rowA_pos sA n p)
  | some (true, n) => exact ENNReal.ofReal_pos.2 (rowB_pos sB n p)

/-! ### Irreducibility -/

theorem refs_none (r : Option (Bool × ℕ)) : assembly.Refs r none := by
  match r with
  | none => exact ⟨(0 : Fin 3), by simp⟩
  | some (false, n) => exact ⟨(1 : Fin 4), by simp⟩
  | some (true, n) => exact ⟨(0 : Fin 3), by simp⟩

theorem reach_none (r : Option (Bool × ℕ)) : assembly.Reach none r := by
  have hA : ∀ n, assembly.Reach none (some (false, n)) := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.single ⟨(1 : Fin 3), by simp⟩
    | succ n ih => exact ih.tail ⟨(2 : Fin 4), by simp⟩
  match r with
  | none => exact Relation.ReflTransGen.refl
  | some (false, n) => exact hA n
  | some (true, n) => exact (hA n).tail ⟨(0 : Fin 4), by simp⟩

/-- **Every law of the family on the skeleton `assembly` is irreducible**, the assembly of `Q` and
`Q′` included. -/
theorem isIrreducible_meanMatrix (sA sB : Bool) :
    (assembly.meanMatrix (law sA sB).rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff (isPositiveLaw_law sA sB)).2 fun R S =>
    Relation.TransGen.head' (refs_none R) (reach_none S)

/-! ### The mean matrix acting on vectors -/

theorem smul_none (sA sB : Bool) (y : Option (Bool × ℕ) → ℝ≥0∞) :
    (assembly.meanMatrix (law sA sB).rows • y) none =
      ENNReal.ofReal (1 / 2) * y none + ENNReal.ofReal (1 / 4) * y (some (false, 0)) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (hubRowO p) * ∑ S ∈ ((![Finsupp.single none 1,
    Finsupp.single (some (false, 0)) 1, 0] : Fin 3 → _ →₀ ℕ) p).support,
      (((![Finsupp.single none 1, Finsupp.single (some (false, 0)) 1, 0] :
        Fin 3 → _ →₀ ℕ) p) S : ℝ≥0∞) * y S = _
  simp [Fin.sum_univ_three, hubRowO]

theorem smul_A (sA sB : Bool) (n : ℕ) (y : Option (Bool × ℕ) → ℝ≥0∞) :
    (assembly.meanMatrix (law sA sB).rows • y) (some (false, n)) =
      ENNReal.ofReal (rowA sA n 0) * y (some (true, n)) +
        ENNReal.ofReal (rowA sA n 1) * y none +
          ENNReal.ofReal (rowA sA n 2) * y (some (false, n + 1)) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 4, ENNReal.ofReal (rowA sA n p) * ∑ S ∈ ((![Finsupp.single (some (true, n)) 1,
    Finsupp.single none 1, Finsupp.single (some (false, n + 1)) 1, 0] : Fin 4 → _ →₀ ℕ) p).support,
      (((![Finsupp.single (some (true, n)) 1, Finsupp.single none 1,
        Finsupp.single (some (false, n + 1)) 1, 0] : Fin 4 → _ →₀ ℕ) p) S : ℝ≥0∞) * y S = _
  simp [Fin.sum_univ_four]

theorem smul_B (sA sB : Bool) (n : ℕ) (y : Option (Bool × ℕ) → ℝ≥0∞) :
    (assembly.meanMatrix (law sA sB).rows • y) (some (true, n)) =
      ENNReal.ofReal (rowB sB n 0) * y none +
        ENNReal.ofReal (rowB sB n 1) * y (some (false, n)) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (rowB sB n p) * ∑ S ∈ ((![Finsupp.single none 1,
    Finsupp.single (some (false, n)) 1, 0] : Fin 3 → _ →₀ ℕ) p).support,
      (((![Finsupp.single none 1, Finsupp.single (some (false, n)) 1, 0] :
        Fin 3 → _ →₀ ℕ) p) S : ℝ≥0∞) * y S = _
  simp [Fin.sum_univ_three]

theorem meanMatrix_eq_smul (sA sB : Bool) (i j : Option (Bool × ℕ)) :
    assembly.meanMatrix (law sA sB).rows i j =
      (assembly.meanMatrix (law sA sB).rows • fun x => if x = j then 1 else 0) i := by
  rw [NonnegKernel.smul_apply]
  simp

theorem ofReal_half_mul_half : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) =
    ENNReal.ofReal (1 / 4) := by
  rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

theorem four_inv_le : (4 : ℝ≥0∞)⁻¹ ≤ 2⁻¹ * 2⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-! ### The two laws: a hub at two steps -/

/-- **`Q` and `Q′` have the hub form of the Doeblin condition (Dn)** at `o` with `n_{Dn} = 2`, `c′ =
1/4`: `Q`: `A_n → B_n → o`, `B_n → o → o`; `Q′`: `A_n → o → o`, `B_n → A_n → o`, each at `1/2·1/2`.
-/
theorem isHub_law (b : Bool) :
    assembly.IsHub (law b b).rows 2 none (ENNReal.ofReal (1 / 4)) := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨by norm_num, by simp, fun i => ?_⟩
  rw [pow_two, NonnegKernel.mul_apply]
  have hoo : assembly.meanMatrix (law b b).rows none none = ENNReal.ofReal (1 / 2) := by
    rw [meanMatrix_eq_smul, smul_none]; simp
  match i, b with
  | none, _ =>
    refine le_trans ?_ (ENNReal.le_tsum none)
    rw [hoo, ofReal_half_mul_half]
  | some (false, n), false =>
    refine le_trans ?_ (ENNReal.le_tsum (some (true, n)))
    rw [meanMatrix_eq_smul, smul_A, meanMatrix_eq_smul _ _ (some (true, n)), smul_B]
    simpa [rowA, rowB] using four_inv_le
  | some (false, n), true =>
    refine le_trans ?_ (ENNReal.le_tsum none)
    rw [hoo, meanMatrix_eq_smul, smul_A]
    simpa [rowA] using four_inv_le
  | some (true, n), false =>
    refine le_trans ?_ (ENNReal.le_tsum none)
    rw [hoo, meanMatrix_eq_smul, smul_B]
    simpa [rowB] using four_inv_le
  | some (true, n), true =>
    refine le_trans ?_ (ENNReal.le_tsum (some (false, n)))
    rw [meanMatrix_eq_smul, smul_B, meanMatrix_eq_smul _ _ (some (false, n)), smul_A]
    simpa [rowA, rowB] using four_inv_le

/-- **The Doeblin condition (Dn) holds under `Q` and under `Q′`**, two laws on the skeleton
`assembly`, at `n_{Dn} = 2`, `c_{Dn} = 1/4` and `𝔡` the point mass at `o`. -/
theorem isDoeblin_law (b : Bool) :
    (assembly.meanMatrix (law b b).rows).IsDoeblin 2 (ENNReal.ofReal (1 / 4)) (PMF.pure none) :=
  isHub_law b

/-! ### The assembly: the Doeblin condition (Dn) fails -/

/-- The row sums of the mean matrix are at most one under the assembly of the laws `Q` and `Q′` on
the skeleton `assembly`. -/
theorem smul_one_le :
    assembly.meanMatrix assemblyLaw.rows • (fun _ : Option (Bool × ℕ) => (1 : ℝ≥0∞)) ≤ 1 := by
  intro r
  match r with
  | none =>
    rw [smul_none, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  | some (false, n) =>
    rw [smul_A, mul_one, mul_one, mul_one,
      ← ENNReal.ofReal_add (rowA_pos _ _ _).le (rowA_pos _ _ _).le,
      ← ENNReal.ofReal_add (by linarith [rowA_pos false n 0, rowA_pos false n 1])
        (rowA_pos _ _ _).le]
    refine ENNReal.ofReal_le_one.2 ?_
    simp [rowA]
    linarith [leak_le n]
  | some (true, n) =>
    rw [smul_B, mul_one, mul_one, ← ENNReal.ofReal_add (rowB_pos _ _ _).le (rowB_pos _ _ _).le]
    refine ENNReal.ofReal_le_one.2 ?_
    simp [rowB]
    linarith [leak_le n]

theorem pow_smul_le_one {y : Option (Bool × ℕ) → ℝ≥0∞} (hy : y ≤ 1) (m : ℕ) :
    assembly.meanMatrix assemblyLaw.rows ^ m • y ≤ 1 := by
  have h := NonnegKernel.pow_smul_le_pow_smul_of_smul_le
    (K := assembly.meanMatrix assemblyLaw.rows) (r := 1)
    (x := fun _ : Option (Bool × ℕ) => (1 : ℝ≥0∞)) (by rw [one_smul]; exact smul_one_le) m
  rw [one_pow, one_smul] at h
  exact (NonnegKernel.smul_mono_right _ hy).trans h

/-- **From `A_n` and `B_n` the mass reaches a vector vanishing at every `A_j`, `B_j` (`j ≥ n`) only
through a leak**: under the assembly, for such a vector `y ≤ 1`, after `m` steps it is at most
`2m·lk_n`. -/
theorem pow_smul_le {y : Option (Bool × ℕ) → ℝ≥0∞} (hy1 : y ≤ 1) (m : ℕ) :
    ∀ n, (∀ j, n ≤ j → y (some (false, j)) = 0 ∧ y (some (true, j)) = 0) →
      (assembly.meanMatrix assemblyLaw.rows ^ m • y) (some (false, n)) ≤
          2 * m * ENNReal.ofReal (leak n) ∧
        (assembly.meanMatrix assemblyLaw.rows ^ m • y) (some (true, n)) ≤
          2 * m * ENNReal.ofReal (leak n) := by
  induction m with
  | zero =>
    intro n hy
    simp [(hy n le_rfl).1, (hy n le_rfl).2]
  | succ m ih =>
    intro n hy
    have hA := (ih n hy).1
    have h1 := pow_smul_le_one hy1 m
    rw [(NonnegKernel.pow_succ_smul _ m y).2, smul_A, smul_B]
    simp only [rowA, rowB, Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hl : ENNReal.ofReal (1 / 2) * (2 * m * ENNReal.ofReal (leak n)) =
        m * ENNReal.ofReal (leak n) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    constructor
    · calc ENNReal.ofReal (1 / 2) *
            (assembly.meanMatrix assemblyLaw.rows ^ m • y) (some (true, n)) +
          ENNReal.ofReal (leak n) * (assembly.meanMatrix assemblyLaw.rows ^ m • y) none +
          ENNReal.ofReal (leak n) *
            (assembly.meanMatrix assemblyLaw.rows ^ m • y) (some (false, n + 1))
          ≤ ENNReal.ofReal (1 / 2) * (2 * m * ENNReal.ofReal (leak n)) +
              ENNReal.ofReal (leak n) * 1 + ENNReal.ofReal (leak n) * 1 := by
            gcongr
            · exact (ih n hy).2
            · exact h1 _
            · exact h1 _
        _ ≤ 2 * (m + 1 : ℕ) * ENNReal.ofReal (leak n) := by
            rw [hl, mul_one, add_assoc, ← two_mul]
            push_cast
            have : (m : ℝ≥0∞) ≤ 2 * m := by
              calc (m : ℝ≥0∞) = 1 * m := (one_mul _).symm
                _ ≤ 2 * m := by gcongr; norm_num
            calc (m : ℝ≥0∞) * ENNReal.ofReal (leak n) + 2 * ENNReal.ofReal (leak n)
                ≤ 2 * m * ENNReal.ofReal (leak n) + 2 * ENNReal.ofReal (leak n) := by gcongr
              _ = 2 * (m + 1) * ENNReal.ofReal (leak n) := by ring
    · calc ENNReal.ofReal (leak n) * (assembly.meanMatrix assemblyLaw.rows ^ m • y) none +
          ENNReal.ofReal (1 / 2) *
            (assembly.meanMatrix assemblyLaw.rows ^ m • y) (some (false, n))
          ≤ ENNReal.ofReal (leak n) * 1 + ENNReal.ofReal (1 / 2) *
              (2 * m * ENNReal.ofReal (leak n)) := by
            gcongr
            exact h1 _
        _ ≤ 2 * (m + 1 : ℕ) * ENNReal.ofReal (leak n) := by
            rw [hl, mul_one]
            push_cast
            calc ENNReal.ofReal (leak n) + m * ENNReal.ofReal (leak n)
                ≤ 2 * ENNReal.ofReal (leak n) + 2 * m * ENNReal.ofReal (leak n) := by
                  gcongr
                  · calc ENNReal.ofReal (leak n) = 1 * ENNReal.ofReal (leak n) :=
                          (one_mul _).symm
                      _ ≤ 2 * ENNReal.ofReal (leak n) := by gcongr; norm_num
                  · calc (m : ℝ≥0∞) = 1 * m := (one_mul _).symm
                      _ ≤ 2 * m := by gcongr; norm_num
              _ = 2 * (m + 1) * ENNReal.ofReal (leak n) := by ring

/-- **The assembly forgets every rule along the `A`-chain**: at every power `m` and every rule
`S`, `M^m(A_n, S) → 0` as `n → ∞`. -/
theorem tendsto_meanMatrix_pow (m : ℕ) (S : Option (Bool × ℕ)) :
    Tendsto (fun n => (assembly.meanMatrix assemblyLaw.rows ^ m) (some (false, n)) S) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun n => 2 * (m : ℝ≥0∞) * ENNReal.ofReal (leak n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ENNReal.ofReal (leak n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 3)
    simpa using ENNReal.Tendsto.const_mul h
      (Or.inr (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top m)))
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∀ j, n ≤ j →
      S ≠ some (false, j) ∧ S ≠ some (true, j) := by
    match S with
    | none => exact ⟨0, fun _ _ _ _ => ⟨by simp, by simp⟩⟩
    | some (b, k) =>
      refine ⟨k + 1, fun n hn j hj => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      · have := congrArg (fun x => x.map Prod.snd) h
        simp at this
        omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hy1 : (fun x => if x = S then (1 : ℝ≥0∞) else 0) ≤ 1 := fun x => by
    dsimp only; split_ifs <;> simp
  have hvan : ∀ j, n ≤ j → (fun x => if x = S then (1 : ℝ≥0∞) else 0) (some (false, j)) = 0 ∧
      (fun x => if x = S then (1 : ℝ≥0∞) else 0) (some (true, j)) = 0 := fun j hj =>
    ⟨if_neg (Ne.symm (hN n hn j hj).1), if_neg (Ne.symm (hN n hn j hj).2)⟩
  have h := (pow_smul_le hy1 m n hvan).1
  rw [NonnegKernel.smul_apply] at h
  simpa using h

/-- **The assembly of the laws `Q` and `Q′` fails (Dn)** on the skeleton `assembly`: no `n_{Dn}`,
`c_{Dn}`, `𝔡` satisfy the Doeblin condition. -/
theorem not_isDoeblin_assemblyLaw (m : ℕ) (c : ℝ≥0∞) (𝔡 : PMF (Option (Bool × ℕ))) :
    ¬ (assembly.meanMatrix assemblyLaw.rows).IsDoeblin m c 𝔡 :=
  NonnegKernel.not_isDoeblin_of_tendsto
    (fun S => ⟨fun n => some (false, n), tendsto_meanMatrix_pow m S⟩) c 𝔡

/-- **The Doeblin condition (Dn) is not closed under assembly**: `Q` and `Q′` are irreducible with
(Dn) in hub form at `o` (`n_{Dn} = 2`, `c′ = 1/4`); their assembly (`A_n` from `Q`, `B_n` from `Q′`)
is irreducible and satisfies (Dn) at no `n_{Dn}`, `c_{Dn}`, `𝔡`. -/
theorem doeblin_not_closed_under_assembly :
    (∀ b, (assembly.meanMatrix (law b b).rows).IsIrreducible ∧
        (assembly.meanMatrix (law b b).rows).IsDoeblin 2 (ENNReal.ofReal (1 / 4))
          (PMF.pure none)) ∧
      (assembly.meanMatrix assemblyLaw.rows).IsIrreducible ∧
      ∀ m c 𝔡, ¬ (assembly.meanMatrix assemblyLaw.rows).IsDoeblin m c 𝔡 :=
  ⟨fun b => ⟨isIrreducible_meanMatrix b b, isDoeblin_law b⟩, isIrreducible_meanMatrix false true,
    not_isDoeblin_assemblyLaw⟩

end DoeblinAssemblyWitness

end CountableSkeleton

end PricedGrammars
