/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.Finishing

/-!
# A climb whose finished derivations always return: a law of local rate at most one that no
safe law approaches

Rules `R_0` and `R_m` (`m ≥ 1`) with the productions `R_0 → a | ⟨R_1⟩` and
`R_m → ⟨R_{m+1}⟩ | ⟨R_0⟩⟨R_0⟩`. A derivation from `R_1` that finishes leaves the climb by the
return production, so it carries exactly two copies of `R_0`. At a law giving `⟨R_1⟩` the
probability `a > 1/2` at `R_0`, the tree system has the fixed point `x = (1 − a)/a < 1` at `R_0`
and `x²` above it, so the law does not finish: no law with `a > 1/2` finishes, and none is safe.

The law `R_0 → a | ⟨R_1⟩` at `(1/4, 3/4)`, `R_m → ⟨R_{m+1}⟩ | ⟨R_0⟩⟨R_0⟩` at
`(m(m+2)/(m+1)², 1/(m+1)²)` is strictly positive, its skeleton is productive and its mean matrix
is irreducible; the vector `1` at `R_0`, `2/(m+1)` at `R_m` is excessive, so its local rate is at
most one at every rule. Every family of laws converging to it row by row eventually gives
`⟨R_1⟩` a probability above one half, so it is not a row-by-row limit of safe laws: among
irreducible strictly positive laws on productive skeletons, the closure of the safe laws in the
product topology is a proper part of `{ρ_loc ≤ 1}`. The climb escapes: the law itself does not
finish, and its finished derivations are what the safe laws cannot imitate.

## Main definitions

* `CountableSkeleton.ForcedReturnWitness.returnSkeleton` — the skeleton, rules `ℕ`, productions
  `Fin 2`.
* `CountableSkeleton.ForcedReturnWitness.returnRow`,
  `CountableSkeleton.ForcedReturnWitness.returnLaw` — the rows and the law.

## Main results

* `CountableSkeleton.ForcedReturnWitness.extinctionVector_zero_lt_one` — every law on the
  skeleton giving `⟨R_1⟩` a probability above one half at `R_0` survives from `R_0` with positive
  probability; `CountableSkeleton.ForcedReturnWitness.not_isSafeLaw` — no such law is safe.
* `CountableSkeleton.ForcedReturnWitness.productive`,
  `CountableSkeleton.ForcedReturnWitness.isPositiveLaw_returnLaw`,
  `CountableSkeleton.ForcedReturnWitness.isIrreducible_meanMatrix` — the hypotheses.
* `CountableSkeleton.ForcedReturnWitness.localRate_le_one` — the local rate of the law is at most
  one at every rule; `CountableSkeleton.ForcedReturnWitness.not_isFinishing_returnLaw` — the law
  does not finish.
* `CountableSkeleton.ForcedReturnWitness.not_eventually_isSafeLaw` — along any nontrivial filter,
  laws converging to the law row by row are frequently not safe; so no family of safe laws converges
  to it row by row.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* Survival is read through a supersolution of the tree system
  (`CountableSkeleton.extinctionVector_le_of_generatingMap_le`); the local rate through an
  excessive vector (`NonnegKernel.convergenceNorm_le_one_of_isExcessive`).
* Row-by-row convergence is along a filter, as in
  `CountableSkeleton.localRate_le_one_of_tendsto_rows_of_isSafeLaw`.

## Scope

* A witness: one skeleton with infinitely many rules, one law. With finitely many rules the
  closure of the safe laws is not treated here.

## Tags

witness, countable skeleton, safe law, closure, product topology, local rate, survival
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ForcedReturnWitness

/-- **The climb with forced returns**: rules `R_m = m`; at `R_0` the productions `a`, `⟨R_1⟩`; at
`R_m` (`m ≥ 1`) the productions `⟨R_{m+1}⟩`, `⟨R_0⟩⟨R_0⟩`. -/
abbrev returnSkeleton : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult
    | 0 => ![0, Finsupp.single 1 1]
    | m + 1 => ![Finsupp.single (m + 2) 1, Finsupp.single 0 2]

theorem mult_zero_zero : returnSkeleton.mult 0 0 = 0 := rfl

theorem mult_zero_one : returnSkeleton.mult 0 1 = Finsupp.single 1 1 := rfl

theorem mult_succ_zero (m : ℕ) : returnSkeleton.mult (m + 1) 0 = Finsupp.single (m + 2) 1 := rfl

theorem mult_succ_one (m : ℕ) : returnSkeleton.mult (m + 1) 1 = Finsupp.single 0 2 := rfl

/-- The tree system of any row function on the climb with forced returns, at the rule `R_0`. -/
theorem generatingMap_zero (Q : ∀ R, returnSkeleton.Production R → ℝ≥0∞) (s : ℕ → ℝ≥0∞) :
    returnSkeleton.generatingMap Q s 0 = Q 0 0 + Q 0 1 * s 1 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, mult_zero_zero, mult_zero_one,
    Finsupp.prod_zero_index, Finsupp.prod_single_index (by simp), pow_one, mul_one]

/-- The tree system of any row function on the climb with forced returns, at the rule `R_{m+1}`. -/
theorem generatingMap_succ (Q : ∀ R, returnSkeleton.Production R → ℝ≥0∞) (s : ℕ → ℝ≥0∞)
    (m : ℕ) :
    returnSkeleton.generatingMap Q s (m + 1) = Q (m + 1) 0 * s (m + 2) + Q (m + 1) 1 * s 0 ^ 2 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, mult_succ_zero, mult_succ_one,
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one]

/-- **No law giving `⟨R_1⟩` more than one half finishes from `R_0`** on the climb with forced
returns: for a proper law `Q` with `a = Q(⟨R_1⟩|R_0)`, `a > 1/2`, the vector `(1 − a)/a` at `R_0`
and its square elsewhere is a fixed point of the tree system, so the finishing probability from
`R_0` is at most `(1 − a)/a < 1`. -/
theorem extinctionVector_zero_lt_one (Q : returnSkeleton.ProperLaw) (ha : 1 / 2 < Q.rows 0 1) :
    returnSkeleton.extinctionVector Q.rows 0 < 1 := by
  have hsum : ∀ R, Q.rows R 0 + Q.rows R 1 = 1 := fun R => by
    have h := (Q.productionLaw R).tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two] at h
    exact h
  have hne : ∀ R p, Q.rows R p ≠ ⊤ := fun R p => (Q.productionLaw R).apply_ne_top p
  set a := (Q.rows 0 1).toReal with ha_def
  have ha1 : Q.rows 0 1 = ENNReal.ofReal a := (ENNReal.ofReal_toReal (hne 0 1)).symm
  have ha0 : Q.rows 0 0 = ENNReal.ofReal (1 - a) := by
    have h := hsum 0
    rw [ha1] at h
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  have hapos : 1 / 2 < a := by
    rw [ha1, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp] at ha
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 ha
  have hale : a ≤ 1 := by
    have h := hsum 0
    have : Q.rows 0 1 ≤ 1 := h ▸ le_add_self
    rw [ha1, ENNReal.ofReal_le_one] at this
    exact this
  set x : ℝ := (1 - a) / a with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  let s : ℕ → ℝ≥0∞ := fun n => if n = 0 then ENNReal.ofReal x else ENNReal.ofReal (x ^ 2)
  have hT : returnSkeleton.generatingMap Q.rows s ≤ s := by
    intro n
    rcases n with _ | m
    · rw [generatingMap_zero]
      simp only [s, if_pos rfl, one_ne_zero, if_false, ha0, ha1]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by linarith)
        (mul_nonneg (by linarith) (pow_nonneg hx0 2))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hx]
      field_simp
      ring
    · rw [generatingMap_succ]
      simp only [s, Nat.add_one_ne_zero, if_false, if_pos rfl]
      rw [← ENNReal.ofReal_pow hx0, ← add_mul, hsum, one_mul]
  have h := extinctionVector_le_of_generatingMap_le hT 0
  simp only [s, if_pos rfl] at h
  exact h.trans_lt (ENNReal.ofReal_lt_one.2 hx1)

/-- **No law giving `⟨R_1⟩` more than one half at `R_0` is safe.** Here the law is a proper law on
the climb with forced returns. -/
theorem not_isSafeLaw (Q : returnSkeleton.ProperLaw) (ha : 1 / 2 < Q.rows 0 1) :
    ¬ returnSkeleton.IsSafeLaw Q := fun h =>
  (extinctionVector_zero_lt_one Q ha).ne (extinctionVector_eq_one_of_expectedSize_ne_top Q (h.2 0))

/-! ### The law -/

/-- The rows of the law: `(1/4, 3/4)` at `R_0`, `(m(m+2)/(m+1)², 1/(m+1)²)` at `R_m`. -/
def returnRow : ℕ → Fin 2 → ℝ
  | 0 => ![1 / 4, 3 / 4]
  | m + 1 => ![((m : ℝ) + 1) * ((m : ℝ) + 3) / ((m : ℝ) + 2) ^ 2, 1 / ((m : ℝ) + 2) ^ 2]

theorem returnRow_pos (n : ℕ) (p : Fin 2) : 0 < returnRow n p := by
  rcases n with _ | m <;> fin_cases p <;>
    simp only [returnRow, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> positivity

theorem sum_returnRow (n : ℕ) : ∑ p, returnRow n p = 1 := by
  rw [Fin.sum_univ_two]
  rcases n with _ | m
  · simp [returnRow]; norm_num
  · simp only [returnRow, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- **The law** of the witness. -/
def returnLaw : returnSkeleton.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (returnRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (returnRow_pos n p).le, sum_returnRow n,
      ENNReal.ofReal_one])

theorem returnLaw_rows (n : ℕ) (p : Fin 2) :
    returnLaw.rows n p = ENNReal.ofReal (returnRow n p) := rfl

/-- **The law of the climb with forced returns is strictly positive.** -/
theorem isPositiveLaw_returnLaw : IsPositiveLaw returnLaw := fun n p =>
  ENNReal.ofReal_pos.2 (returnRow_pos n p)

/-- **The climb with forced returns is productive**: `R_0` finishes by `a`, and `R_m` by
`⟨R_0⟩⟨R_0⟩`. -/
theorem productive : returnSkeleton.Productive := by
  have h0 : returnSkeleton.IsProductive 0 := .step (0 : Fin 2) fun S hS => by
    simp at hS
  intro n
  rcases n with _ | m
  · exact h0
  · refine .step (1 : Fin 2) fun S hS => ?_
    rw [mult_succ_one, Finsupp.single_apply] at hS
    rw [show S = 0 by by_contra h; exact hS (if_neg (Ne.symm h))]
    exact h0

theorem refs_zero_one : returnSkeleton.Refs 0 1 := ⟨(1 : Fin 2), by simp⟩

theorem refs_succ (m : ℕ) : returnSkeleton.Refs (m + 1) (m + 2) :=
  ⟨(0 : Fin 2), by simp⟩

theorem refs_zero (m : ℕ) : returnSkeleton.Refs (m + 1) 0 := ⟨(1 : Fin 2), by simp⟩

theorem reach_zero (S : ℕ) : returnSkeleton.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rcases k with _ | k
    · exact Relation.ReflTransGen.single refs_zero_one
    · exact ih.tail (refs_succ k)

/-- **The mean matrix is irreducible**: `R_0` climbs to every rule and every rule returns to `R_0`.
Here the law is that of the climb with forced returns. -/
theorem isIrreducible_meanMatrix : (returnSkeleton.meanMatrix returnLaw.rows).IsIrreducible := by
  refine (isIrreducible_meanMatrix_iff isPositiveLaw_returnLaw).2 fun R S => ?_
  rcases R with _ | m
  · exact Relation.TransGen.head' refs_zero_one
      (Relation.ReflTransGen.single (refs_zero 0) |>.trans (reach_zero S))
  · exact Relation.TransGen.head' (refs_zero m) (reach_zero S)

/-- The mean matrix acting on a vector, at `R_0`. Here the law is that of the climb with forced
returns. -/
theorem meanMatrix_smul_zero (y : ℕ → ℝ≥0∞) :
    (returnSkeleton.meanMatrix returnLaw.rows • y) 0 = returnLaw.rows 0 1 * y 1 := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_two]
  change returnLaw.rows 0 0 * ∑ S ∈ (0 : ℕ →₀ ℕ).support, _ +
    returnLaw.rows 0 1 * ∑ S ∈ (Finsupp.single 1 1 : ℕ →₀ ℕ).support,
      ((Finsupp.single 1 1 : ℕ →₀ ℕ) S : ℝ≥0∞) * y S = _
  simp

/-- The mean matrix acting on a vector, at `R_{m+1}`. Here the law is that of the climb with forced
returns. -/
theorem meanMatrix_smul_succ (y : ℕ → ℝ≥0∞) (m : ℕ) :
    (returnSkeleton.meanMatrix returnLaw.rows • y) (m + 1) =
      returnLaw.rows (m + 1) 0 * y (m + 2) + returnLaw.rows (m + 1) 1 * (2 * y 0) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_two]
  change returnLaw.rows (m + 1) 0 * ∑ S ∈ (Finsupp.single (m + 2) 1 : ℕ →₀ ℕ).support,
      ((Finsupp.single (m + 2) 1 : ℕ →₀ ℕ) S : ℝ≥0∞) * y S +
    returnLaw.rows (m + 1) 1 * ∑ S ∈ (Finsupp.single 0 2 : ℕ →₀ ℕ).support,
      ((Finsupp.single 0 2 : ℕ →₀ ℕ) S : ℝ≥0∞) * y S = _
  simp

/-- The excessive vector: `1` at `R_0`, `2/(m+1)` at `R_m`. -/
def excessiveVector (n : ℕ) : ℝ := if n = 0 then 1 else 2 / ((n : ℝ) + 1)

theorem excessiveVector_pos (n : ℕ) : 0 < excessiveVector n := by
  unfold excessiveVector; split_ifs <;> positivity

/-- **The vector `1, 2/(m+1)` is excessive** for the mean matrix (harmonic at every `R_m`, `m ≥ 1`).
Here the law is that of the climb with forced returns. -/
theorem isExcessive :
    (returnSkeleton.meanMatrix returnLaw.rows).IsExcessive
      fun n => ENNReal.ofReal (excessiveVector n) := by
  intro n
  rcases n with _ | m
  · rw [meanMatrix_smul_zero, returnLaw_rows, ← ENNReal.ofReal_mul (returnRow_pos 0 1).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [returnRow, excessiveVector, Matrix.cons_val_one, Matrix.cons_val_zero,
      one_ne_zero, if_false, if_true]
    norm_num
  · rw [meanMatrix_smul_succ, returnLaw_rows, returnLaw_rows, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (returnRow_pos _ 0).le,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      ← ENNReal.ofReal_mul (returnRow_pos _ 1).le,
      ← ENNReal.ofReal_add (mul_nonneg (returnRow_pos _ 0).le (excessiveVector_pos _).le)
        (mul_nonneg (returnRow_pos _ 1).le (by linarith [excessiveVector_pos 0]))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [returnRow, excessiveVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.add_one_ne_zero, if_false, if_true]
    push_cast
    field_simp
    ring

/-- **The local rate is at most one at every rule.** Here the law is that of the climb with forced
returns. -/
theorem localRate_le_one (n : ℕ) : returnSkeleton.localRate returnLaw.rows n ≤ 1 :=
  NonnegKernel.convergenceNorm_le_one_of_isExcessive isExcessive
    (ENNReal.ofReal_pos.2 (excessiveVector_pos n)).ne' ENNReal.ofReal_ne_top

/-- The law of the climb with forced returns gives `⟨R_1⟩` the probability `3/4 > 1/2` at `R_0`. -/
theorem half_lt_returnLaw_rows : 1 / 2 < returnLaw.rows 0 1 := by
  rw [returnLaw_rows, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by
      simp [returnRow])]
  simp [returnRow]
  norm_num

/-- **The law of the climb with forced returns does not finish**: from `R_0` it survives with
positive probability. -/
theorem not_isFinishing_returnLaw : ¬ returnSkeleton.IsFinishing returnLaw.rows := fun h =>
  (extinctionVector_zero_lt_one returnLaw half_lt_returnLaw_rows).ne (congrFun h 0)

/-- **No safe laws approach the law row by row**: along any nontrivial filter, laws converging row
by row to the law of the climb with forced returns are frequently not safe. -/
theorem not_eventually_isSafeLaw {β : Type*} {l : Filter β} [l.NeBot]
    {Qt : β → returnSkeleton.ProperLaw}
    (h : ∀ R p, Tendsto (fun t => (Qt t).rows R p) l (𝓝 (returnLaw.rows R p))) :
    ¬ ∀ᶠ t in l, returnSkeleton.IsSafeLaw (Qt t) := by
  intro hs
  obtain ⟨t, ht, hts⟩ :=
    ((h 0 1).eventually (lt_mem_nhds half_lt_returnLaw_rows)).and hs |>.exists
  exact not_isSafeLaw (Qt t) ht hts

end ForcedReturnWitness

end CountableSkeleton

end PricedGrammars

end
