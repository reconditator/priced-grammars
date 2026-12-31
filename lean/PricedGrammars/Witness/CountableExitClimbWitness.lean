/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
public import PricedGrammars.Witness.CountableBlockClimbWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealOfRealDiv
import PricedGrammars.Classical.Analysis.GeometricLimit
import PricedGrammars.Classical.Analysis.SqrtExponentBounds
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.PointMassAction
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The block climb with its exits sent up a climb

Rules `R_0`, `G_j` (`j ≥ 1`), `D_{j,i}` (`0 ≤ i ≤ j²`) and `C_n` (`n ≥ 1`), with the law
`R_0 → ⟨G_1⟩ | a` at `(3/4, 1/4)`, `G_j → ⟨D_{j,0}⟩ | ⟨G_{j+1}⟩ | a` at `(1/2, 1/4, 1/4)`,
`D_{j,i} → ⟨D_{j,i+1}⟩⟨D_{j,i+1}⟩ | a` at `(3/4, 1/4)` for `i < j²`, `D_{j,j²} → ⟨C_{j²}⟩ | a` at
`(1/2, 1/2)`, and `C_n → ⟨C_{n+1}⟩ | ⟨R_0⟩ | a` at `(1 − 2e_n, e_n, e_n)`, `e_n = 2^{−(n+3)}`.
The block exits of the block climb are sent up an endless climb `C_1 → C_2 → …` whose returns to
`R_0` are rare.

The law is strictly positive, its rows are finite, its productions have at most two references, the
skeleton is productive and the mean matrix is irreducible. The vector
`1, 1/3, (1/3)·2^{−i}, 2^{−(n+1)}` is shrunk by `3/4` and the returns through block `j` and one step
of the exit climb have mass about `(3/4)^{j²}`, so the local rate is `3/4`; the first-return series
at `R_0` at `4/3` is at most `1/3`, so the mean matrix is R-transient. As on the block climb the
liminf rate, the global rate and the bounded spectral radius are `3/2`, and a dial vector of the
unit charge at `3/2` makes the global rate attained. The exit climb survives, so the law does not
finish: it lies in cell 6. The vector `1 − 2^{−(n+1)}` at `C_n` gives the bounded Collatz–Wielandt
number one from below, and no bounded nonzero vector grows by a factor above one. Every
path-divergent charge sums to `∞` along the exit climb, which the blocks feed at growth `3/2`, so no
path-divergent charge has a dial vector below `3/2`: the least share scale at path-divergent charges
is `3/2`, attained at the unit charge, strictly above the bounded Collatz–Wielandt number.

## Main definitions

* `CountableSkeleton.ExitClimbWitness.ExitRule` — the rules: `root` is `R_0`, `gate j` is
  `G_{j+1}`, `block j i` is `D_{j+1,i}`, `climb n` is `C_{n+1}`.
* `CountableSkeleton.ExitClimbWitness.exitSkeleton` — the skeleton;
  `CountableSkeleton.ExitClimbWitness.escapeShare` — `e_{n+1} = 2^{−(n+4)}`;
  `CountableSkeleton.ExitClimbWitness.exitLaw` — the law.
* `CountableSkeleton.ExitClimbWitness.rateBound`, `CountableSkeleton.ExitClimbWitness.unitDial`,
  `CountableSkeleton.ExitClimbWitness.survivalBound`,
  `CountableSkeleton.ExitClimbWitness.climbVector` — the vectors behind the bounds.

## Main results

* `CountableSkeleton.ExitClimbWitness.isPositiveLaw_exitLaw`,
  `CountableSkeleton.ExitClimbWitness.productive`,
  `CountableSkeleton.ExitClimbWitness.hasFiniteProductions`,
  `CountableSkeleton.ExitClimbWitness.refsBoundedBy_two`,
  `CountableSkeleton.ExitClimbWitness.isIrreducible_meanMatrix` — strictly positive, productive,
  finitely many productions at every rule, at most two references per production, irreducible.
* `CountableSkeleton.ExitClimbWitness.localRate_eq`,
  `CountableSkeleton.ExitClimbWitness.evalENNReal_firstReturnSeries_le`,
  `CountableSkeleton.ExitClimbWitness.isRTransient` — the local rate is `3/4` at every rule, the
  first-return series at `R_0` at `4/3` is at most `1/3`, the mean matrix is R-transient at every
  rule.
* `CountableSkeleton.ExitClimbWitness.rates_eq_three_halves`,
  `CountableSkeleton.ExitClimbWitness.isGlobalRateAttained` — the liminf rate, the global rate and
  the bounded spectral radius are `3/2`; the global rate is attained at every rule.
* `CountableSkeleton.ExitClimbWitness.isSurviving_climb_zero`,
  `CountableSkeleton.ExitClimbWitness.not_isFinishing`, `CountableSkeleton.ExitClimbWitness.isCell6`
  — the exit climb survives; the law lies in cell 6.
* `CountableSkeleton.ExitClimbWitness.boundedCollatzWielandt_eq_one` — the bounded
  Collatz–Wielandt number is one at every rule.
* `CountableSkeleton.ExitClimbWitness.leastShareScale_pathDivergentChargeClass`,
  `CountableSkeleton.ExitClimbWitness.isLeastShareScaleAttained_pathDivergentChargeClass`,
  `CountableSkeleton.ExitClimbWitness.boundedCollatzWielandt_lt_leastShareScale_eq_globalRate` — the
  least share scale at path-divergent charges is `3/2`, attained, and `ρ_1c = 1 < 3/2 = 𝔰*_{PD} =
  ρ_glob` at every rule.

## Modeling decisions

* The rule type carries the block bound (`block j i` has `i : Fin ((j + 1)^2 + 1)`) and shifts the
  indices by one (`gate j` is `G_{j+1}`, `climb n` is `C_{n+1}`), so the exit of block `j` is
  `climb (j·(j+2))`.
* Row values are real numbers read through `ENNReal.ofReal`.
* Lower bounds on the powers of the mean matrix are read along explicit paths; the rates follow
  because a loss `A^{⌊√n⌋}` is subexponential (`Real.eventually_pow_sqrt_le_pow`,
  `Real.summable_pow_mul_pow_sqrt`). Upper bounds come from vectors: the rate bound, the row sums,
  dial vectors (the discounted expected charge is the least supersolution) and a supersolution of
  the tree system (survival).

## Scope

A witness: one grammar and one law. The value of the first-return series at `4/3` and the value
of `Σ_k (2/3)^k (M_Q^k 𝟙)(R_0)` are not computed: only the bound `1/3` and finiteness are proved.

## Tags

witness, countable skeleton, global rate, local rate, R-transience, Collatz–Wielandt, threshold
rate, path divergence, least share scale, survival
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ExitClimbWitness

/-- The rules of the block climb with its exits sent up a climb. -/
inductive ExitRule where
  /-- The bottom rule `R_0`. -/
  | root
  /-- The climb rule `G_{j+1}`. -/
  | gate (j : ℕ)
  /-- The block rule `D_{j+1,i}`, `i ≤ (j+1)²`. -/
  | block (j : ℕ) (i : Fin ((j + 1) ^ 2 + 1))
  /-- The exit-climb rule `C_{n+1}`. -/
  | climb (n : ℕ)
  deriving DecidableEq

open ExitRule

open BlockClimbWitness (lastLevel)

/-- **The block climb with exits up a climb**: `R_0 → ⟨G_1⟩ | a`,
`G_j → ⟨D_{j,0}⟩ | ⟨G_{j+1}⟩ | a`, `D_{j,i} → ⟨D_{j,i+1}⟩⟨D_{j,i+1}⟩ | a` below the last level,
`D_{j,j²} → ⟨C_{j²}⟩ | a`, `C_n → ⟨C_{n+1}⟩ | ⟨R_0⟩ | a`. -/
abbrev exitSkeleton : CountableSkeleton ExitRule where
  Production R := match R with
    | root => Fin 2
    | gate _ => Fin 3
    | block _ _ => Fin 2
    | climb _ => Fin 3
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult R := match R with
    | root => ![Finsupp.single (gate 0) 1, 0]
    | gate j => ![Finsupp.single (block j 0) 1, Finsupp.single (gate (j + 1)) 1, 0]
    | block j i =>
      if h : (i : ℕ) < (j + 1) ^ 2 then ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0]
      else ![Finsupp.single (climb (j * (j + 2))) 1, 0]
    | climb n => ![Finsupp.single (climb (n + 1)) 1, Finsupp.single root 1, 0]

section Bodies

theorem mult_root_zero : exitSkeleton.mult root 0 = Finsupp.single (gate 0) 1 := rfl
theorem mult_root_one : exitSkeleton.mult root 1 = 0 := rfl
theorem mult_gate_zero (j : ℕ) : exitSkeleton.mult (gate j) 0 = Finsupp.single (block j 0) 1 := rfl
theorem mult_gate_one (j : ℕ) : exitSkeleton.mult (gate j) 1 = Finsupp.single (gate (j + 1)) 1 :=
  rfl
theorem mult_gate_two (j : ℕ) : exitSkeleton.mult (gate j) 2 = 0 := rfl
theorem mult_climb_zero (n : ℕ) : exitSkeleton.mult (climb n) 0 = Finsupp.single (climb (n + 1)) 1
    :=
  rfl
theorem mult_climb_one (n : ℕ) : exitSkeleton.mult (climb n) 1 = Finsupp.single root 1 := rfl
theorem mult_climb_two (n : ℕ) : exitSkeleton.mult (climb n) 2 = 0 := rfl

theorem mult_block_lt {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)} (h : (i : ℕ) < (j + 1) ^ 2) :
    exitSkeleton.mult (block j i) 0 = Finsupp.single (block j ⟨i + 1, by omega⟩) 2 ∧
      exitSkeleton.mult (block j i) 1 = 0 := by
  have e : exitSkeleton.mult (block j i) = (if h : (i : ℕ) < (j + 1) ^ 2 then
      ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0] else
        ![Finsupp.single (climb (j * (j + 2))) 1, 0] : Fin 2 → ExitRule →₀ ℕ) := rfl
  rw [e, dif_pos h]
  exact ⟨rfl, rfl⟩

theorem mult_block_last {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)} (h : ¬ (i : ℕ) < (j + 1) ^ 2) :
    exitSkeleton.mult (block j i) 0 = Finsupp.single (climb (j * (j + 2))) 1 ∧
      exitSkeleton.mult (block j i) 1 = 0 := by
  have e : exitSkeleton.mult (block j i) = (if h : (i : ℕ) < (j + 1) ^ 2 then
      ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0] else
        ![Finsupp.single (climb (j * (j + 2))) 1, 0] : Fin 2 → ExitRule →₀ ℕ) := rfl
  rw [e, dif_neg h]
  exact ⟨rfl, rfl⟩

end Bodies

/-- **The escape share** `e_{n+1} = 2^{−(n+4)}` of `C_{n+1}`. -/
def escapeShare (n : ℕ) : ℝ := (1 / 2) ^ (n + 4)

theorem escapeShare_pos (n : ℕ) : 0 < escapeShare n := by unfold escapeShare; positivity

theorem escapeShare_le (n : ℕ) : escapeShare n ≤ 1 / 16 := by
  unfold escapeShare
  calc (1 / 2 : ℝ) ^ (n + 4) ≤ (1 / 2) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

/-- The rows of the law of the block climb with exits up a climb. -/
def exitRows : ∀ R, exitSkeleton.Production R → ℝ≥0∞
  | root => ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
  | gate _ => ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 4), ENNReal.ofReal (1 / 4)]
  | block j i =>
    if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
    else ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)]
  | climb n => ![ENNReal.ofReal (1 - 2 * escapeShare n), ENNReal.ofReal (escapeShare n),
      ENNReal.ofReal (escapeShare n)]

theorem tsum_exitRows (R : ExitRule) : ∑' p, exitRows R p = 1 := by
  cases R with
  | root =>
    change ∑' p : Fin 2, exitRows root p = 1
    rw [tsum_fintype, Fin.sum_univ_two]
    change ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  | gate j =>
    change ∑' p : Fin 3, exitRows (gate j) p = 1
    rw [tsum_fintype, Fin.sum_univ_three]
    change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  | block j i =>
    change ∑' p : Fin 2, exitRows (block j i) p = 1
    rw [tsum_fintype, Fin.sum_univ_two]
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · change (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)]) 0 +
        (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)]) 1 = 1
      rw [if_pos h]
      change ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · change (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)]) 0 +
        (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)]) 1 = 1
      rw [if_neg h]
      change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  | climb n =>
    change ∑' p : Fin 3, exitRows (climb n) p = 1
    rw [tsum_fintype, Fin.sum_univ_three]
    change ENNReal.ofReal (1 - 2 * escapeShare n) + ENNReal.ofReal (escapeShare n) +
      ENNReal.ofReal (escapeShare n) = 1
    have := escapeShare_le n
    have := escapeShare_pos n
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf; simp

/-- **The law** of the block climb with exits up a climb. -/
def exitLaw : exitSkeleton.ProperLaw where
  productionLaw R := ⟨exitRows R, ENNReal.summable.hasSum_iff.mpr (tsum_exitRows R)⟩

/-- **The law of the block climb with exits up a climb is strictly positive.** -/
theorem isPositiveLaw_exitLaw : IsPositiveLaw exitLaw := by
  intro R p
  change 0 < exitRows R p
  cases R with
  | root => fin_cases p <;> simp [exitRows]
  | gate j => fin_cases p <;> simp [exitRows]
  | block j i => by_cases h : (i : ℕ) < (j + 1) ^ 2 <;> fin_cases p <;> simp [exitRows, h]
  | climb n =>
    have h1 := escapeShare_pos n
    have h2 := escapeShare_le n
    fin_cases p <;> simp [exitRows] <;> linarith

/-! ### The mean matrix acting on a vector -/

theorem sum_single_support (X : ExitRule) (k : ℕ) (y : ExitRule → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single X k).support, ((Finsupp.single X k S : ℕ) : ℝ≥0∞) * y S = k * y X :=
  Finsupp.sum_single_index (h := fun S c => ((c : ℕ) : ℝ≥0∞) * y S) (by simp)

theorem smul_apply_root (y : ExitRule → ℝ≥0∞) :
    (exitSkeleton.meanMatrix exitLaw.rows • y) root = ENNReal.ofReal (3 / 4) * y (gate 0) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, exitRows root p * _ = _
  rw [tsum_fintype, Fin.sum_univ_two, mult_root_zero, mult_root_one]
  change ENNReal.ofReal (3 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    Nat.cast_one, one_mul]

theorem smul_apply_gate (y : ExitRule → ℝ≥0∞) (j : ℕ) :
    (exitSkeleton.meanMatrix exitLaw.rows • y) (gate j) =
      ENNReal.ofReal (1 / 2) * y (block j 0) + ENNReal.ofReal (1 / 4) * y (gate (j + 1)) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 3, exitRows (gate j) p * _ = _
  rw [tsum_fintype, Fin.sum_univ_three, mult_gate_zero, mult_gate_one, mult_gate_two]
  change ENNReal.ofReal (1 / 2) * _ + ENNReal.ofReal (1 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero,
    add_zero, Nat.cast_one, one_mul, one_mul]

theorem smul_apply_block_lt (y : ExitRule → ℝ≥0∞) {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)}
    (h : (i : ℕ) < (j + 1) ^ 2) :
    (exitSkeleton.meanMatrix exitLaw.rows • y) (block j i) =
      ENNReal.ofReal (3 / 2) * y (block j ⟨i + 1, by omega⟩) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, exitRows (block j i) p * ∑ S ∈ (exitSkeleton.mult (block j i) p).support,
    _ = _
  rw [tsum_fintype, Fin.sum_univ_two, (mult_block_lt h).1, (mult_block_lt h).2]
  have hr : exitRows (block j i) = ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)] := by
    change (if (i : ℕ) < (j + 1) ^ 2 then _ else _) = _
    rw [if_pos h]
  rw [hr]
  change ENNReal.ofReal (3 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    ← mul_assoc, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem smul_apply_block_last (y : ExitRule → ℝ≥0∞) (j : ℕ) :
    (exitSkeleton.meanMatrix exitLaw.rows • y) (block j (lastLevel j)) =
      ENNReal.ofReal (1 / 2) * y (climb (j * (j + 2))) := by
  have h : ¬ ((lastLevel j : ℕ) < (j + 1) ^ 2) := by simp [lastLevel]
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, exitRows (block j (lastLevel j)) p *
    ∑ S ∈ (exitSkeleton.mult (block j (lastLevel j)) p).support, _ = _
  rw [tsum_fintype, Fin.sum_univ_two, (mult_block_last h).1, (mult_block_last h).2]
  have hr : exitRows (block j (lastLevel j)) =
      ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2)] := by
    change (if ((lastLevel j : ℕ)) < (j + 1) ^ 2 then _ else _) = _
    rw [if_neg h]
  rw [hr]
  change ENNReal.ofReal (1 / 2) * _ + ENNReal.ofReal (1 / 2) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    Nat.cast_one, one_mul]

theorem smul_apply_climb (y : ExitRule → ℝ≥0∞) (n : ℕ) :
    (exitSkeleton.meanMatrix exitLaw.rows • y) (climb n) =
      ENNReal.ofReal (1 - 2 * escapeShare n) * y (climb (n + 1)) +
        ENNReal.ofReal (escapeShare n) * y root := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 3, exitRows (climb n) p * _ = _
  rw [tsum_fintype, Fin.sum_univ_three, mult_climb_zero, mult_climb_one, mult_climb_two]
  change ENNReal.ofReal (1 - 2 * escapeShare n) * _ + ENNReal.ofReal (escapeShare n) * _ +
    ENNReal.ofReal (escapeShare n) * _ = _
  rw [sum_single_support, sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero,
    add_zero, Nat.cast_one, one_mul, one_mul]

/-! ### The skeleton: productive, finitely many productions at every rule, at most two references
per production, one class -/

/-- Every rule of the block climb with exits up a climb is productive: it has a terminal production.
-/
theorem productive : exitSkeleton.Productive := by
  intro R
  cases R with
  | root => exact .step (1 : Fin 2) fun S h => absurd h (by rw [mult_root_one]; simp)
  | gate j => exact .step (2 : Fin 3) fun S h => absurd h (by rw [mult_gate_two]; simp)
  | block j i =>
    refine .step (1 : Fin 2) fun S h => absurd h ?_
    by_cases hi : (i : ℕ) < (j + 1) ^ 2
    · rw [(mult_block_lt hi).2]; simp
    · rw [(mult_block_last hi).2]; simp
  | climb n => exact .step (2 : Fin 3) fun S h => absurd h (by rw [mult_climb_two]; simp)

/-- Every rule of the block climb with exits up a climb has finitely many productions. -/
theorem hasFiniteProductions : exitSkeleton.HasFiniteProductions := fun R => by
  cases R <;> exact inferInstanceAs (Finite (Fin _))

/-- Every production of the block climb with exits up a climb has at most two references. -/
theorem refsBoundedBy_two : exitSkeleton.RefsBoundedBy 2 := by
  intro R p
  have h2 : ∀ (X : ExitRule) (k : ℕ), k ≤ 2 → (Finsupp.single X k).degree ≤ 2 :=
    fun X k hk => by rw [Finsupp.degree_single]; exact hk
  have h0 : (0 : ExitRule →₀ ℕ).degree ≤ 2 := by simp
  unfold refCount
  cases R with
  | root =>
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    rcases hp with rfl | rfl
    · rw [mult_root_zero]; exact h2 _ _ (by norm_num)
    · rw [mult_root_one]; exact h0
  | gate j =>
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    rcases hp with rfl | rfl | rfl
    · rw [mult_gate_zero]; exact h2 _ _ (by norm_num)
    · rw [mult_gate_one]; exact h2 _ _ (by norm_num)
    · rw [mult_gate_two]; exact h0
  | block j i =>
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rcases hp with rfl | rfl
      · rw [(mult_block_lt h).1]; exact h2 _ _ le_rfl
      · rw [(mult_block_lt h).2]; exact h0
    · rcases hp with rfl | rfl
      · rw [(mult_block_last h).1]; exact h2 _ _ (by norm_num)
      · rw [(mult_block_last h).2]; exact h0
  | climb n =>
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    rcases hp with rfl | rfl | rfl
    · rw [mult_climb_zero]; exact h2 _ _ (by norm_num)
    · rw [mult_climb_one]; exact h2 _ _ (by norm_num)
    · rw [mult_climb_two]; exact h0

theorem refs_single {R S : ExitRule} {p : exitSkeleton.Production R} {k : ℕ} (hk : k ≠ 0)
    (h : exitSkeleton.mult R p = Finsupp.single S k) : exitSkeleton.Refs R S :=
  ⟨p, by rw [h]; simpa using hk⟩

/-- **One mean matrix class**: the mean matrix of the law of the block climb with exits up a climb
is irreducible. -/
theorem isIrreducible_meanMatrix : (exitSkeleton.meanMatrix exitLaw.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_exitLaw]
  have hgate : ∀ j, exitSkeleton.Reach root (gate j) := by
    intro j
    induction j with
    | zero => exact .single (refs_single one_ne_zero (mult_root_zero))
    | succ k ih => exact ih.tail (refs_single one_ne_zero (mult_gate_one k))
  have hup : ∀ j (i : ℕ) (hi : i < (j + 1) ^ 2 + 1),
      exitSkeleton.Reach (gate j) (block j ⟨i, hi⟩) := by
    intro j i
    induction i with
    | zero => intro _; exact .single (refs_single one_ne_zero (mult_gate_zero j))
    | succ k ih =>
      intro hi
      have hk : ((⟨k, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change k < _; omega
      exact (ih (by omega)).tail (refs_single two_ne_zero (mult_block_lt hk).1)
  have hclimb : ∀ n k, exitSkeleton.Reach (climb n) (climb (n + k)) := by
    intro n k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (refs_single one_ne_zero (mult_climb_zero (n + k)))
  have hdown : ∀ j (k i : ℕ) (hi : i + k = (j + 1) ^ 2),
      Relation.TransGen exitSkeleton.Refs (block j ⟨i, by omega⟩) root := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have h : ¬ ((⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change ¬ i < _; omega
      exact .tail (.single (refs_single one_ne_zero (mult_block_last h).1))
        (refs_single one_ne_zero (mult_climb_one _))
    | succ k ih =>
      intro i hi
      have hk : ((⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change i < _; omega
      exact .head (refs_single two_ne_zero (mult_block_lt hk).1) (ih (i + 1) (by omega))
  have hto : ∀ R, Relation.TransGen exitSkeleton.Refs R root := by
    intro R
    cases R with
    | root =>
      exact .head (refs_single one_ne_zero mult_root_zero)
        (.head (refs_single one_ne_zero (mult_gate_zero 0)) (hdown 0 1 0 (by norm_num)))
    | gate j =>
      exact .head (refs_single one_ne_zero (mult_gate_zero j)) (hdown j ((j + 1) ^ 2) 0 (by omega))
    | block j i => exact hdown j ((j + 1) ^ 2 - i) i (by omega)
    | climb n => exact .single (refs_single one_ne_zero (mult_climb_one n))
  have hfrom : ∀ S, exitSkeleton.Reach root S := by
    intro S
    cases S with
    | root => exact .refl
    | gate j => exact hgate j
    | block j i => exact (hgate j).trans (hup j i i.2)
    | climb n =>
      have h01 : exitSkeleton.Reach root (block 0 ⟨1, by norm_num⟩) := (hgate 0).trans (hup 0 1 _)
      have hl : ¬ (((⟨1, by norm_num⟩ : Fin ((0 + 1) ^ 2 + 1)) : ℕ) < (0 + 1) ^ 2) := by
        simp
      have hc0 : exitSkeleton.Reach root (climb 0) :=
        h01.tail (refs_single one_ne_zero (mult_block_last hl).1)
      have := hc0.trans (hclimb 0 n)
      rwa [zero_add] at this
  intro R S
  exact (hto R).trans_left (hfrom S)

/-! ### Powers of the mean matrix, one step at a time -/

section Steps

variable (y : ExitRule → ℝ≥0∞)

theorem pow_succ_smul_root (n : ℕ) :
    (exitSkeleton.meanMatrix exitLaw.rows ^ (n + 1) • y) root =
      ENNReal.ofReal (3 / 4) * (exitSkeleton.meanMatrix exitLaw.rows ^ n • y) (gate 0) := by
  rw [(NonnegKernel.pow_succ_smul _ n y).2, smul_apply_root]

theorem pow_succ_smul_gate (n j : ℕ) :
    (exitSkeleton.meanMatrix exitLaw.rows ^ (n + 1) • y) (gate j) =
      ENNReal.ofReal (1 / 2) * (exitSkeleton.meanMatrix exitLaw.rows ^ n • y) (block j 0) +
        ENNReal.ofReal (1 / 4) * (exitSkeleton.meanMatrix exitLaw.rows ^ n • y) (gate (j + 1)) := by
  rw [(NonnegKernel.pow_succ_smul _ n y).2, smul_apply_gate]

/-- Inside a block the powers of the mean matrix multiply by `3/2` per level. Here the law is that
of the block climb with exits up a climb. -/
theorem pow_smul_block (j m : ℕ) : ∀ (i : ℕ) (h : i + m ≤ (j + 1) ^ 2),
    (exitSkeleton.meanMatrix exitLaw.rows ^ m • y) (block j ⟨i, by omega⟩) =
      ENNReal.ofReal ((3 / 2) ^ m) * y (block j ⟨i + m, by omega⟩) := by
  induction m with
  | zero => intro i h; simp
  | succ m ih =>
    intro i h
    rw [(NonnegKernel.pow_succ_smul _ m y).2,
      smul_apply_block_lt _ (show ((⟨i, by omega⟩ : Fin _) : ℕ) < (j + 1) ^ 2 by
        change i < _; omega)]
    have e := ih (i + 1) (by omega)
    have hfin : (⟨i + 1 + m, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = ⟨i + (m + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    change ENNReal.ofReal (3 / 2) * (exitSkeleton.meanMatrix exitLaw.rows ^ m • y)
      (block j ⟨i + 1, by omega⟩) = _
    rw [e, hfin, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ' (3 / 2 : ℝ) m]

/-- Along the climb of the `G_j` the powers of the mean matrix lose at most a factor `1/4` per rule.
Here the law is that of the block climb with exits up a climb. -/
theorem pow_smul_gate_ge (m : ℕ) : ∀ (k j : ℕ),
    ENNReal.ofReal ((1 / 4) ^ k) * (exitSkeleton.meanMatrix exitLaw.rows ^ m • y) (gate (j + k)) ≤
      (exitSkeleton.meanMatrix exitLaw.rows ^ (m + k) • y) (gate j) := by
  intro k
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    rw [show m + (k + 1) = m + k + 1 from rfl, pow_succ_smul_gate]
    refine le_trans ?_ le_add_self
    calc ENNReal.ofReal ((1 / 4) ^ (k + 1)) *
          (exitSkeleton.meanMatrix exitLaw.rows ^ m • y) (gate (j + (k + 1)))
        = ENNReal.ofReal (1 / 4) * (ENNReal.ofReal ((1 / 4) ^ k) *
          (exitSkeleton.meanMatrix exitLaw.rows ^ m • y) (gate (j + 1 + k))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← pow_succ',
            show j + 1 + k = j + (k + 1) by omega]
      _ ≤ _ := mul_le_mul_right (ih (j + 1)) _

/-- **A path into a block**: on the `j + 2` steps from `R_0` up the climb to `G_{j+1}` and into its
block the powers of the mean matrix lose at most the factor `(3/8)·4^{−j}`, whatever the number `i`
of steps after them. Here the law is that of the block climb with exits up a climb. -/
theorem pow_smul_root_ge (i j : ℕ) :
    ENNReal.ofReal (3 / 8 * (1 / 4) ^ j) * (exitSkeleton.meanMatrix exitLaw.rows ^ i • y) (block j
        0) ≤
      (exitSkeleton.meanMatrix exitLaw.rows ^ (i + 1 + j + 1) • y) root := by
  rw [pow_succ_smul_root]
  have h1 := pow_smul_gate_ge y (i + 1) j 0
  rw [zero_add, pow_succ_smul_gate] at h1
  calc ENNReal.ofReal (3 / 8 * (1 / 4) ^ j) *
        (exitSkeleton.meanMatrix exitLaw.rows ^ i • y) (block j 0)
      = ENNReal.ofReal (3 / 4) * (ENNReal.ofReal ((1 / 4) ^ j) * (ENNReal.ofReal (1 / 2) *
          (exitSkeleton.meanMatrix exitLaw.rows ^ i • y) (block j 0))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ _ := mul_le_mul_right ((mul_le_mul_right le_self_add _).trans h1) _

end Steps

/-! ### The local rate is `3/4`, and the mean matrix is R-transient -/

/-- **A first return through block `j` and one step of the exit climb**:
`M^{(j+1)² + j + 4}(R_0, R_0) ≥ (3/8)·4^{−j}·(3/2)^{(j+1)²}·(1/2)·2^{−((j+1)²+3)}`. -/
theorem pow_apply_root_root_ge (j : ℕ) :
    ENNReal.ofReal (3 / 8 * (1 / 4) ^ j * ((3 / 2) ^ ((j + 1) ^ 2) * (1 / 2) *
        escapeShare (j * (j + 2)))) ≤
      (exitSkeleton.meanMatrix exitLaw.rows ^ ((j + 1) ^ 2 + 1 + 1 + 1 + j + 1)) root root := by
  set e : ExitRule → ℝ≥0∞ := fun T => if T = root then 1 else 0
  have hblock : (exitSkeleton.meanMatrix exitLaw.rows ^ ((j + 1) ^ 2 + 1 + 1) • e) (block j 0) =
      ENNReal.ofReal ((3 / 2) ^ ((j + 1) ^ 2) * (1 / 2) * escapeShare (j * (j + 2))) := by
    rw [(NonnegKernel.pow_succ_smul _ _ e).1, (NonnegKernel.pow_succ_smul _ _ _).1]
    have h := pow_smul_block (exitSkeleton.meanMatrix exitLaw.rows •
      exitSkeleton.meanMatrix exitLaw.rows • e) j ((j + 1) ^ 2) 0 (by omega)
    have hl : (⟨0 + (j + 1) ^ 2, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j :=
      Fin.ext (by simp [lastLevel])
    change (exitSkeleton.meanMatrix exitLaw.rows ^ ((j + 1) ^ 2) •
      (exitSkeleton.meanMatrix exitLaw.rows • exitSkeleton.meanMatrix exitLaw.rows • e))
        (block j ⟨0, by omega⟩) = _
    rw [h, hl, smul_apply_block_last, smul_apply_climb]
    simp only [e, if_pos rfl, mul_one, reduceCtorEq, if_false, mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have := pow_smul_root_ge e ((j + 1) ^ 2 + 1 + 1) j
  rwa [hblock, ← ENNReal.ofReal_mul (by positivity), NonnegKernel.smul_ite_eq_apply] at this

/-- **The local rate at `R_0` is at least `3/4`.** Here the law is that of the block climb with
exits up a climb. -/
theorem three_quarters_le_localRate_root :
    ENNReal.ofReal (3 / 4) ≤ exitSkeleton.localRate exitLaw.rows root := by
  rw [localRate_eq, NonnegKernel.convergenceNorm]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · exact bot_le
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set c := b.toReal with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hb0 hbt
  have hc34 : c < 3 / 4 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  set a := (3 / 4) / c with ha_def
  have ha : 1 < a := by rw [ha_def, one_lt_div hc0]; exact hc34
  have hca : c * a = 3 / 4 := by rw [ha_def]; field_simp
  obtain ⟨K0, hK0⟩ := eventually_atTop.1
    (Real.eventually_pow_sqrt_le_pow (A := 256) (by norm_num) ha)
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun N => ?_)
    (by isBoundedDefault)
  set j := N + K0 with hj
  set L := (j + 1) ^ 2 with hL
  have hjL : j ≤ L := by rw [hL]; nlinarith
  have hjj : j * (j + 2) + 4 = L + 3 := by rw [hL]; ring
  refine ⟨L + 1 + 1 + 1 + j + 1, by omega, ?_⟩
  have hreal : c ^ (L + 1 + 1 + 1 + j + 1) ≤
      3 / 8 * (1 / 4) ^ j * ((3 / 2) ^ L * (1 / 2) * escapeShare (j * (j + 2))) := by
    have h256 := hK0 L (by omega)
    rw [hL, Nat.sqrt_eq'] at h256
    have h1 : c ^ (L + 1 + 1 + 1 + j + 1) ≤ c ^ L :=
      pow_le_pow_of_le_one hc0.le (by linarith) (by omega)
    have h3 : c ^ L * 256 ^ (j + 1) ≤ (3 / 4) ^ L := by
      rw [← hca, mul_pow]; exact mul_le_mul_of_nonneg_left h256 (pow_nonneg hc0.le _)
    have h4 : (3 / 8 * (1 / 4) ^ j * ((3 / 2) ^ L * (1 / 2) * escapeShare (j * (j + 2))) : ℝ) *
        256 ^ (j + 1) = 6 * ((1 / 4) ^ j * 256 ^ j) * ((3 / 2) ^ L * (1 / 2) ^ L) := by
      rw [escapeShare, hjj, pow_add, pow_succ]; ring
    have h5 : ((1 / 4 : ℝ) ^ j * 256 ^ j) = 64 ^ j := by rw [← mul_pow]; norm_num
    have h6 : ((3 / 2 : ℝ) ^ L * (1 / 2) ^ L) = (3 / 4) ^ L := by rw [← mul_pow]; norm_num
    have h7 : (1 : ℝ) ≤ 6 * 64 ^ j := by
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 64 by norm_num) (n := j)]
    refine h1.trans (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 256 ^ (j + 1) by positivity))
    rw [h4, h5, h6]
    calc c ^ L * 256 ^ (j + 1) ≤ (3 / 4) ^ L := h3
      _ ≤ 6 * 64 ^ j * (3 / 4) ^ L := le_mul_of_one_le_left (by positivity) h7
  have hpath := pow_apply_root_root_ge j
  calc b = ENNReal.ofReal c := (ENNReal.ofReal_toReal hbt).symm
    _ = (ENNReal.ofReal c ^ (L + 1 + 1 + 1 + j + 1)) ^
          (1 / ((L + 1 + 1 + 1 + j + 1 : ℕ) : ℝ)) := by
        rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
    _ ≤ _ := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_pow hc0.le]
        exact (ENNReal.ofReal_le_ofReal hreal).trans hpath) (by positivity)

/-- **The rate bound**: `1` at `R_0`, `1/3` on the climb of the `G_j`, `(1/3)·2^{−i}` at
`D_{j,i}`, `2^{−(n+2)}` at `C_{n+1}`; the mean matrix shrinks it by `3/4`. -/
def rateBound : ExitRule → ℝ≥0∞
  | root => 1
  | gate _ => ENNReal.ofReal (1 / 3)
  | block _ i => ENNReal.ofReal (1 / 3 * (1 / 2) ^ (i : ℕ))
  | climb n => ENNReal.ofReal ((1 / 2) ^ (n + 2))

theorem rateBound_ne_top (R : ExitRule) : rateBound R ≠ ⊤ := by
  cases R <;> first | exact ENNReal.one_ne_top | exact ENNReal.ofReal_ne_top

theorem smul_rateBound_le (R : ExitRule) :
    (exitSkeleton.meanMatrix exitLaw.rows • rateBound) R ≤ ENNReal.ofReal (3 / 4) * rateBound R
        := by
  cases R with
  | root =>
    rw [smul_apply_root]
    simp only [rateBound, mul_one]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | gate j =>
    rw [smul_apply_gate]
    simp only [rateBound, Fin.val_zero, pow_zero, mul_one]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | block j i =>
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h]
      simp only [rateBound]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_succ]; ring))
    · have hi : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hi
      rw [smul_apply_block_last]
      simp only [rateBound, lastLevel, Fin.val_last]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [show j * (j + 2) + 2 = (j + 1) ^ 2 + 1 by ring, pow_succ]; ring
  | climb n =>
    rw [smul_apply_climb]
    simp only [rateBound, mul_one]
    have := escapeShare_pos n
    have := escapeShare_le n
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [escapeShare]
    rw [show n + 4 = n + 2 + 1 + 1 by ring, show n + 1 + 2 = n + 2 + 1 by ring]
    have e2 : (1 / 2 : ℝ) ^ (n + 2 + 1 + 1) = (1 / 2) ^ (n + 2) * (1 / 2) * (1 / 2) := by
      rw [pow_succ, pow_succ]
    have e1 : (1 / 2 : ℝ) ^ (n + 2 + 1) = (1 / 2) ^ (n + 2) * (1 / 2) := pow_succ _ _
    rw [e2, e1]
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 2)]

/-- **The local rate is `3/4` at every rule.** Here the law is that of the block climb with exits up
a climb. -/
theorem localRate_eq (R : ExitRule) : exitSkeleton.localRate exitLaw.rows R = 3 / 4 := by
  rw [CountableSkeleton.localRate_eq, isIrreducible_meanMatrix.convergenceNorm_eq R root,
    ← CountableSkeleton.localRate_eq, ← (ENNReal.ofReal_ofNat_div_ofNat 3 4)]
  refine le_antisymm ?_ three_quarters_le_localRate_root
  exact NonnegKernel.convergenceNorm_le_of_smul_le (x := rateBound) smul_rateBound_le
    (by simp [rateBound]) (rateBound_ne_top root)

/-- **The first-return series at `R_0` at `4/3`, the inverse local rate, is at most `1/3`.** Here
the law is that of the block climb with exits up a climb. -/
theorem evalENNReal_firstReturnSeries_le :
    evalENNReal ((exitSkeleton.meanMatrix exitLaw.rows).firstReturnSeries root)
      (ENNReal.ofReal (4 / 3)) ≤ ENNReal.ofReal (1 / 3) := by
  set K := exitSkeleton.meanMatrix exitLaw.rows
  have hy : ∀ i, ENNReal.ofReal (4 / 3) * (K • rateBound) i ≤ rateBound i := fun i => by
    calc ENNReal.ofReal (4 / 3) * (K • rateBound) i
        ≤ ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) * rateBound i) :=
          mul_le_mul_right (smul_rateBound_le i) _
      _ = rateBound i := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h := NonnegKernel.evalENNReal_firstPassageSeries_mul_le K root hy (gate 0)
  simp only [rateBound, mul_one] at h
  rw [NonnegKernel.firstReturnSeries, ← NonnegKernel.mul_smul_firstPassageVector,
    smul_apply_root, NonnegKernel.firstPassageVector_of_ne K (show gate 0 ≠ root by simp),
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
  exact h

/-- **The mean matrix is R-transient at every rule**: the first-return series at `R_0`, at the
inverse local rate `4/3`, is at most `1/3`. Here the law is that of the block climb with exits up a
climb. -/
theorem isRTransient (R : ExitRule) : (exitSkeleton.meanMatrix exitLaw.rows).IsRTransient R := by
  rw [isIrreducible_meanMatrix.isRTransient_iff R root, NonnegKernel.isRTransient_iff,
    ← CountableSkeleton.localRate_eq, localRate_eq, ← (ENNReal.ofReal_ofNat_div_ofNat 3 4),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  refine (show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num) ▸ evalENNReal_firstReturnSeries_le.trans_lt ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-! ### The global rate, the liminf rate and the bounded spectral radius are `3/2` -/

theorem tsum_meanMatrix_apply_le (R : ExitRule) :
    ∑' S, exitSkeleton.meanMatrix exitLaw.rows R S ≤ ENNReal.ofReal (3 / 2) := by
  have e : ∑' S, exitSkeleton.meanMatrix exitLaw.rows R S =
      (exitSkeleton.meanMatrix exitLaw.rows • fun _ => (1 : ℝ≥0∞)) R := by
    simp [NonnegKernel.smul_apply]
  rw [e]
  cases R with
  | root => rw [smul_apply_root, mul_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  | gate j =>
    rw [smul_apply_gate, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | block j i =>
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h, mul_one]
    · have hi : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hi
      rw [smul_apply_block_last, mul_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  | climb n =>
    have := escapeShare_pos n
    have := escapeShare_le n
    rw [smul_apply_climb, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The rows of the mean matrix sum to at most `3/2`.** Here the law is that of the block climb
with exits up a climb. -/
theorem linftyNorm_meanMatrix_le : (exitSkeleton.meanMatrix exitLaw.rows).linftyNorm ≤ 3 / 2 :=
  (ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ iSup_le tsum_meanMatrix_apply_le

theorem boundedSpectralRadius_le : exitSkeleton.boundedSpectralRadius exitLaw.rows ≤ 3 / 2 := by
  have hne : (exitSkeleton.meanMatrix exitLaw.rows).linftyNorm ≠ ⊤ :=
    ne_top_of_le_ne_top ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top)
      linftyNorm_meanMatrix_le
  rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius hne]
  exact (NonnegKernel.linftySpectralRadius_le_linftyNorm _).trans linftyNorm_meanMatrix_le

/-- **The generation means from `R_0` grow at least at rate `3/2` on the liminf scale**, through the
paths up the climb of the `G_j` and into a block. Here the law is that of the block climb with exits
up a climb. -/
theorem three_halves_le_lowerGlobalRate_root :
    3 / 2 ≤ exitSkeleton.lowerGlobalRate exitLaw.rows root := by
  rw [lowerGlobalRate_eq, NonnegKernel.lowerRowGrowthRate, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2)]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set c := max b.toReal 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  have hc32 : c < 3 / 2 := max_lt (by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this) (by norm_num)
  set a := (3 / 2) / c with ha_def
  have ha : 1 < a := by rw [ha_def, one_lt_div hc0]; exact hc32
  have hca : c * a = 3 / 2 := by rw [ha_def]; field_simp
  have hbc : b ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hbt]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine hbc.trans (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop 4,
    Real.eventually_pow_sqrt_le_pow (A := 36) (by norm_num) ha] with n hn4 hA
  set s := Nat.sqrt n with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hns : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  set i := n - s - 2 with hi
  have hn : n = i + 1 + s + 1 := by
    have : s + 2 ≤ n := by nlinarith
    omega
  have hreal : c ^ n ≤ 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i := by
    have h6 : (6 : ℝ) * 6 ^ s ≤ 36 ^ s := by
      rw [show (36 : ℝ) = 6 * 6 by norm_num, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    have hkey : c ^ n * (6 * 6 ^ s) ≤ 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i * (6 * 6 ^ s) := by
      calc c ^ n * (6 * 6 ^ s) ≤ c ^ n * a ^ n :=
            mul_le_mul_of_nonneg_left (h6.trans hA) (pow_nonneg hc0.le _)
        _ = (3 / 2) ^ n := by rw [← mul_pow, hca]
        _ = 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i * (6 * 6 ^ s) := by
            rw [hn, pow_add, pow_add, pow_add, show (6 : ℝ) ^ s = 4 ^ s * (3 / 2) ^ s by
              rw [← mul_pow]; norm_num, one_div, inv_pow]
            field_simp; ring
    exact le_of_mul_le_mul_right hkey (by positivity)
  have hpath : ENNReal.ofReal (3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i) ≤
      (exitSkeleton.meanMatrix exitLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) root := by
    have h1 := pow_smul_root_ge (fun _ => (1 : ℝ≥0∞)) i s
    have h2 : (exitSkeleton.meanMatrix exitLaw.rows ^ i • fun _ => (1 : ℝ≥0∞)) (block s 0) =
        ENNReal.ofReal ((3 / 2) ^ i) * 1 :=
      pow_smul_block (fun _ => (1 : ℝ≥0∞)) s i 0 (by nlinarith)
    rw [h2, mul_one, ← ENNReal.ofReal_mul (by positivity), ← hn] at h1
    exact h1
  calc ENNReal.ofReal c = (ENNReal.ofReal c ^ n) ^ (1 / (n : ℝ)) := by
        rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
    _ ≤ _ := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_pow hc0.le]
        exact (ENNReal.ofReal_le_ofReal hreal).trans hpath) (by positivity)

/-- **The liminf rate, the global rate and the bounded spectral radius are all `3/2`**, at every
rule. Here the law is that of the block climb with exits up a climb. -/
theorem rates_eq_three_halves (R : ExitRule) :
    exitSkeleton.lowerGlobalRate exitLaw.rows R = 3 / 2 ∧ exitSkeleton.globalRate exitLaw.rows R = 3
        / 2 ∧
      exitSkeleton.boundedSpectralRadius exitLaw.rows = 3 / 2 := by
  have h1 := three_halves_le_lowerGlobalRate_root
  have h2 : exitSkeleton.lowerGlobalRate exitLaw.rows root ≤ exitSkeleton.globalRate exitLaw.rows
      root :=
    NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate _ _
  have h3 : exitSkeleton.globalRate exitLaw.rows root ≤ exitSkeleton.boundedSpectralRadius
      exitLaw.rows :=
    NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ _
  have h4 := boundedSpectralRadius_le
  refine ⟨?_, ?_, le_antisymm h4 (h1.trans (h2.trans h3))⟩
  · rw [lowerGlobalRate_eq, isIrreducible_meanMatrix.lowerRowGrowthRate_eq R root,
      ← lowerGlobalRate_eq]
    exact le_antisymm (h2.trans (h3.trans h4)) h1
  · rw [globalRate_eq, isIrreducible_meanMatrix.rowGrowthRate_eq R root, ← globalRate_eq]
    exact le_antisymm (h3.trans h4) (h1.trans h2)

/-! ### The unit charge at share scale `3/2`: the global rate is attained -/

/-- **A dial vector of the unit charge at share scale `3/2`**: `3` at `R_0` and on the exit climb,
`(2/3)·(j+1)² + 2` at `G_{j+1}` and `(2/3)·((j+1)² − i) + 2` at `D_{j+1,i}`. -/
def unitDial : ExitRule → ℝ≥0∞
  | root => ENNReal.ofReal 3
  | gate j => ENNReal.ofReal (2 / 3 * ((j : ℝ) + 1) ^ 2 + 2)
  | block j i => ENNReal.ofReal (2 / 3 * (((j : ℝ) + 1) ^ 2 - (i : ℕ)) + 2)
  | climb _ => ENNReal.ofReal 3

theorem isDialVector_unitDial :
    exitSkeleton.IsDialVector exitSkeleton.unitCharge exitLaw.rows (3 / 2) unitDial := by
  refine ⟨fun R => ?_, fun R => by cases R <;> exact ENNReal.ofReal_ne_top, fun R => ?_⟩
  · cases R with
    | root => simp [unitDial]
    | gate j => simp only [unitDial]; exact ENNReal.ofReal_pos.2 (by positivity)
    | block j i =>
      simp only [unitDial]
      have hi : ((i : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by exact_mod_cast i.is_le
      exact ENNReal.ofReal_pos.2 (by nlinarith)
    | climb n => simp [unitDial]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chargePerNode_unitCharge, Pi.one_apply]
  rw [← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
  cases R with
  | root =>
    rw [smul_apply_root]
    simp only [unitDial]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | gate j =>
    rw [smul_apply_gate]
    simp only [unitDial, Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((j : ℝ) + 1)])
  | block j i =>
    have hi := (show ((i : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 by exact_mod_cast i.is_le)
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h]
      simp only [unitDial]
      have hi1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (i : ℕ) + 1 ≤ (j + 1) ^ 2 := h
        exact_mod_cast this
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; ring
    · have hl : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hl
      rw [smul_apply_block_last]
      simp only [unitDial, lastLevel, Fin.val_last]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith
  | climb n =>
    have := escapeShare_pos n
    have := escapeShare_le n
    rw [smul_apply_climb]
    simp only [unitDial]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
      ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The global rate is attained at every rule `R`**: `Σ_k (2/3)^k (M_Q^k 𝟙)(R) < ∞`. Here `M_Q` is
the mean matrix of the law `Q` of the block climb with exits up a climb. -/
theorem isGlobalRateAttained (R : ExitRule) : exitSkeleton.IsGlobalRateAttained exitLaw.rows R := by
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, ← globalRate_eq,
    (rates_eq_three_halves R).2.1]
  have hle := (isLeast_discountedExpectedCharge_of_le exitSkeleton.unitCharge exitLaw.rows
    (s := 3 / 2) (by norm_num) ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top)).2
    isDialVector_unitDial.2.2 R
  rw [discountedExpectedCharge_unitCharge_apply] at hle
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2
    ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top))]
    at hle
  exact (show unitDial R ≠ ⊤ by cases R <;> exact ENNReal.ofReal_ne_top) (top_le_iff.1 hle)

/-! ### The exit climb survives -/

/-- **A supersolution of the tree system**: `2^{−(n+2)}` at `C_{n+1}`, `1` elsewhere. -/
def survivalBound : ExitRule → ℝ≥0∞
  | climb n => ENNReal.ofReal ((1 / 2) ^ (n + 2))
  | _ => 1

theorem survivalBound_le_one (R : ExitRule) : survivalBound R ≤ 1 := by
  cases R <;> first | exact le_rfl | exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num)
    (by norm_num))

theorem generatingMap_survivalBound_le :
    exitSkeleton.generatingMap exitLaw.rows survivalBound ≤ survivalBound := by
  have hle : ∀ R, exitSkeleton.generatingMap exitLaw.rows survivalBound R ≤ 1 := fun R =>
    ((exitSkeleton.generatingMap exitLaw.rows).monotone
      (show survivalBound ≤ 1 from survivalBound_le_one) R).trans
      (le_of_eq (congrFun (generatingMap_one exitLaw) R))
  intro R
  cases R with
  | climb n =>
    rw [generatingMap_apply]
    change ∑' p : Fin 3, exitRows (climb n) p * _ ≤ _
    rw [tsum_fintype, Fin.sum_univ_three, mult_climb_zero, mult_climb_one, mult_climb_two]
    change ENNReal.ofReal (1 - 2 * escapeShare n) * _ + ENNReal.ofReal (escapeShare n) * _ +
      ENNReal.ofReal (escapeShare n) * _ ≤ _
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_zero_index]
    simp only [survivalBound, pow_one, mul_one]
    have := escapeShare_pos n
    have := escapeShare_le n
    have h0 : 0 ≤ (1 - 2 * escapeShare n) * (1 / 2) ^ (n + 1 + 2) :=
      mul_nonneg (by linarith) (by positivity)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add h0 (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [escapeShare]
    have e2 : (1 / 2 : ℝ) ^ (n + 4) = (1 / 2) ^ (n + 2) * (1 / 2) * (1 / 2) := by
      rw [show n + 4 = n + 2 + 1 + 1 by ring, pow_succ, pow_succ]
    have e1 : (1 / 2 : ℝ) ^ (n + 1 + 2) = (1 / 2) ^ (n + 2) * (1 / 2) := by
      rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ]
    rw [e2, e1]
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 2)]
  | root => exact hle root
  | gate j => exact hle (gate j)
  | block j i => exact hle (block j i)

/-- **The exit climb survives**: the finishing probability at `C_1` is at most `1/4`. -/
theorem extinctionVector_climb_zero_le :
    exitSkeleton.extinctionVector exitLaw.rows (climb 0) ≤ ENNReal.ofReal (1 / 4) := by
  have := extinctionVector_le_of_generatingMap_le generatingMap_survivalBound_le (climb 0)
  simp only [survivalBound] at this
  norm_num at this ⊢
  exact this

/-- **The law does not finish**: it survives at `C_1`. Here the law is that of the block climb with
exits up a climb. -/
theorem not_isFinishing : ¬ exitSkeleton.IsFinishing exitLaw.rows := by
  intro h
  have h1 := extinctionVector_climb_zero_le
  rw [show exitSkeleton.extinctionVector exitLaw.rows = 1 from h, Pi.one_apply] at h1
  exact absurd (h1.trans_lt (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)))
    (lt_irrefl 1)

/-- **The exit climb survives**: under the law of the block climb with exits up a climb the
derivation from `C_1` survives with positive probability. -/
theorem isSurviving_climb_zero : exitSkeleton.IsSurviving exitLaw.rows (climb 0) :=
  extinctionVector_climb_zero_le.trans_lt (show ENNReal.ofReal (1 / 4) < 1 by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

/-! ### The bounded Collatz–Wielandt number is one -/

theorem escapeShare_succ (n : ℕ) : escapeShare (n + 1) = escapeShare n / 2 := by
  unfold escapeShare; rw [show n + 1 + 4 = n + 4 + 1 by ring, pow_succ]; ring

/-- **The climb carries a bounded subharmonic vector**: `1 − 2^{−(n+2)}` at `C_{n+1}`, zero
elsewhere, is at most its image under the mean matrix. -/
def climbVector : ExitRule → ℝ≥0∞
  | climb n => ENNReal.ofReal (1 - (1 / 2) ^ (n + 2))
  | _ => 0

theorem climbVector_le_smul :
    climbVector ≤ exitSkeleton.meanMatrix exitLaw.rows • climbVector := by
  intro R
  cases R with
  | climb n =>
    have := escapeShare_pos n
    have := escapeShare_le n
    rw [smul_apply_climb]
    simp only [climbVector, mul_zero, add_zero]
    have ha : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [escapeShare]
    have e2 : (1 / 2 : ℝ) ^ (n + 4) = (1 / 2) ^ (n + 2) * (1 / 2) * (1 / 2) := by
      rw [show n + 4 = n + 2 + 1 + 1 by ring, pow_succ, pow_succ]
    have e1 : (1 / 2 : ℝ) ^ (n + 1 + 2) = (1 / 2) ^ (n + 2) * (1 / 2) := by
      rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ]
    rw [e2, e1]
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 2)]
  | root => exact bot_le
  | gate j => exact bot_le
  | block j i => exact bot_le

/-- A sequence `x` with values in `[0, B]` satisfying
`r·x(n) ≤ (1 − 2e_n)·x(n+1) + e_n·U` for every `n`, with `r > 1` and `e_n` the escape
share, satisfies `x(n) ≤ 2e_n·U` for every `n`. -/
private theorem le_two_mul_escapeShare_mul_of_climb_le {x : ℕ → ℝ} {B U r : ℝ} (hr : 1 < r)
    (hx0 : ∀ n, 0 ≤ x n) (hxB : ∀ n, x n ≤ B)
    (h : ∀ n, r * x n ≤ (1 - 2 * escapeShare n) * x (n + 1) + escapeShare n * U) (n : ℕ) :
    x n ≤ 2 * escapeShare n * U := by
  have hr0 : 0 < r := by linarith
  wlog hU : 0 ≤ U generalizing U n
  · have h1 := fun n => this (U := 0) (fun n => (h n).trans (by
      nlinarith [escapeShare_pos n, not_le.1 hU])) n le_rfl
    have h2 := h n
    have h3 := h1 n
    have h4 := h1 (n + 1)
    have h5 := hx0 n
    have h6 := hx0 (n + 1)
    have h7 : x (n + 1) = 0 := by linarith
    have h8 : x n = 0 := by linarith
    rw [h7, h8] at h2
    nlinarith [escapeShare_pos n, not_le.1 hU]
  have hck : ∀ k n, x n ≤ 2 * escapeShare n * U + B * r⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      have := escapeShare_pos n
      simp only [pow_zero, mul_one]
      nlinarith [hxB n]
    | succ k ih =>
      intro n
      have h1 := h n
      have h2 := ih (n + 1)
      have he := escapeShare_succ n
      have hep := escapeShare_pos n
      have hvc : x (n + 1) * (1 - 2 * escapeShare n) ≤ x (n + 1) :=
        mul_le_of_le_one_right (hx0 _) (by linarith)
      have h3 : r * x n ≤ 2 * escapeShare n * U + B * r⁻¹ ^ k := by
        rw [he] at h2; nlinarith
      have hrinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
      have h4 : x n ≤ r⁻¹ * (2 * escapeShare n * U + B * r⁻¹ ^ k) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hr0]; linarith
      calc x n ≤ r⁻¹ * (2 * escapeShare n * U + B * r⁻¹ ^ k) := h4
        _ = r⁻¹ * (2 * escapeShare n * U) + B * r⁻¹ ^ (k + 1) := by ring
        _ ≤ 2 * escapeShare n * U + B * r⁻¹ ^ (k + 1) := by
          have := mul_le_of_le_one_left (b := 2 * escapeShare n * U) (by positivity) hrinv
          linarith
  exact le_of_forall_le_add_mul_pow (inv_nonneg.2 hr0.le) (inv_lt_one_of_one_lt₀ hr)
    fun k => hck k n

/-- **No bounded nonzero vector grows by a factor above one**: a bounded `u` with `r·u ≤ M_Q u`,
`r > 1`, vanishes. Here `M_Q` is the mean matrix of the law `Q` of the block climb with exits up a
climb. -/
theorem eq_zero_of_smul_le {u : ExitRule → ℝ≥0∞} (hb : (⨆ R, u R) ≠ ⊤) {r : ℝ} (hr : 1 < r)
    (hsub : ENNReal.ofReal r • u ≤ exitSkeleton.meanMatrix exitLaw.rows • u) : u = 0 := by
  have hfin : ∀ R, u R ≠ ⊤ := fun R => ne_top_of_le_ne_top hb (le_iSup u R)
  set B := (⨆ R, u R).toReal
  set v : ExitRule → ℝ := fun R => (u R).toReal with hv
  have hv0 : ∀ R, 0 ≤ v R := fun R => ENNReal.toReal_nonneg
  have hvB : ∀ R, v R ≤ B := fun R => ENNReal.toReal_mono hb (le_iSup u R)
  have hr0 : 0 < r := by linarith
  have hfm : ∀ (a : ℝ) (S : ExitRule), ENNReal.ofReal a * u S ≠ ⊤ := fun a S =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin S)
  have toR : ∀ (R : ExitRule) {X : ℝ≥0∞}, X ≠ ⊤ → (ENNReal.ofReal r • u) R ≤ X →
      r * v R ≤ X.toReal := fun R X hX h => by
    have := ENNReal.toReal_mono hX h
    rwa [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0.le] at this
  have tm : ∀ {a : ℝ} (ha : 0 ≤ a) (S : ExitRule), (ENNReal.ofReal a * u S).toReal = a * v S :=
    fun ha S => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  have hroot : r * v root ≤ 3 / 4 * v (gate 0) := by
    have h := hsub root
    rw [smul_apply_root] at h
    have h' := toR root (hfm _ _) h
    rwa [tm (by norm_num)] at h'
  have hgate : ∀ j, r * v (gate j) ≤ 1 / 2 * v (block j 0) + 1 / 4 * v (gate (j + 1)) := by
    intro j
    have h := hsub (gate j)
    rw [smul_apply_gate] at h
    have h' := toR (gate j) (ENNReal.add_ne_top.2 ⟨hfm _ _, hfm _ _⟩) h
    rwa [ENNReal.toReal_add (hfm _ _) (hfm _ _), tm (by norm_num), tm (by norm_num)] at h'
  have hblk : ∀ (j : ℕ) (i : Fin ((j + 1) ^ 2 + 1)) (h : (i : ℕ) < (j + 1) ^ 2),
      r * v (block j i) ≤ 3 / 2 * v (block j ⟨i + 1, by omega⟩) := by
    intro j i h
    have h1 := hsub (block j i)
    rw [smul_apply_block_lt _ h] at h1
    have h' := toR (block j i) (hfm _ _) h1
    rwa [tm (by norm_num)] at h'
  have hlast : ∀ j, r * v (block j (lastLevel j)) ≤ 1 / 2 * v (climb (j * (j + 2))) := by
    intro j
    have h := hsub (block j (lastLevel j))
    rw [smul_apply_block_last] at h
    have h' := toR _ (hfm _ _) h
    rwa [tm (by norm_num)] at h'
  have hclimb : ∀ n, r * v (climb n) ≤
      (1 - 2 * escapeShare n) * v (climb (n + 1)) + escapeShare n * v root := by
    intro n
    have := escapeShare_pos n
    have := escapeShare_le n
    have h := hsub (climb n)
    rw [smul_apply_climb] at h
    have h' := toR (climb n) (ENNReal.add_ne_top.2 ⟨hfm _ _, hfm _ _⟩) h
    rwa [ENNReal.toReal_add (hfm _ _) (hfm _ _), tm (by linarith), tm (by linarith)] at h'
  set U := v root
  have hU0 : 0 ≤ U := hv0 root
  -- the exit climb
  have hc : ∀ n, v (climb n) ≤ 2 * escapeShare n * U :=
    le_two_mul_escapeShare_mul_of_climb_le hr (fun n => hv0 _) (fun n => hvB _) hclimb
  -- the blocks
  have hle : ∀ R, v R ≤ r * v R := fun R => le_mul_of_one_le_left (hv0 R) hr.le
  have hL : ∀ j, v (block j (lastLevel j)) ≤ escapeShare (j * (j + 2)) * U := by
    intro j
    have := hc (j * (j + 2))
    linarith [hle (block j (lastLevel j)), hlast j]
  have hblock : ∀ j k (i : ℕ) (hi : i + k = (j + 1) ^ 2),
      v (block j ⟨i, by omega⟩) ≤ (3 / 2) ^ k * escapeShare (j * (j + 2)) * U := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have : (⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j := by
        ext; simp [lastLevel]; omega
      rw [this, pow_zero, one_mul]
      exact hL j
    | succ k ih =>
      intro i hi
      have h := hblk j ⟨i, by omega⟩ (by change i < _; omega)
      have h2 := ih (i + 1) (by omega)
      have h3 := hle (block j ⟨i, by omega⟩)
      calc v (block j ⟨i, _⟩) ≤ 3 / 2 * v (block j ⟨i + 1, _⟩) := h3.trans h
        _ ≤ 3 / 2 * ((3 / 2) ^ k * escapeShare (j * (j + 2)) * U) := by gcongr
        _ = (3 / 2) ^ (k + 1) * escapeShare (j * (j + 2)) * U := by ring
  have hblock0 : ∀ j, v (block j 0) ≤ U / 8 := by
    intro j
    have h := hblock j ((j + 1) ^ 2) 0 (by omega)
    have hk : (3 / 2 : ℝ) ^ ((j + 1) ^ 2) * escapeShare (j * (j + 2)) ≤ 1 / 8 := by
      rw [escapeShare, show j * (j + 2) + 4 = (j + 1) ^ 2 + 3 by ring, pow_add, ← mul_assoc,
        ← mul_pow]
      have : (3 / 2 * (1 / 2) : ℝ) ^ ((j + 1) ^ 2) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    calc v (block j 0) ≤ (3 / 2) ^ ((j + 1) ^ 2) * escapeShare (j * (j + 2)) * U := h
      _ ≤ 1 / 8 * U := by gcongr
      _ = U / 8 := by ring
  -- the climb of the gates
  have hgN : ∀ N j, v (gate j) ≤ U / 12 + B * (1 / 4) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one]; linarith [hvB (gate j)]
    | succ N ih =>
      intro j
      have := hgate j
      have := hblock0 j
      have := ih (j + 1)
      have := hle (gate j)
      rw [pow_succ]
      nlinarith
  have hg : ∀ j, v (gate j) ≤ U / 12 := fun j =>
    le_of_forall_le_add_mul_pow (B := B) (by norm_num) (by norm_num) fun N => hgN N j
  have hU : U = 0 := by
    have := hg 0
    have := hle root
    linarith
  have hzero : ∀ R, v R = 0 := by
    intro R
    cases R with
    | root => exact hU
    | gate j => exact le_antisymm (by linarith [hg j]) (hv0 _)
    | block j i =>
      have := hblock j ((j + 1) ^ 2 - i) i (by omega)
      rw [hU, mul_zero] at this
      exact le_antisymm (by simpa using this) (hv0 _)
    | climb n =>
      have := hc n
      rw [hU, mul_zero] at this
      exact le_antisymm this (hv0 _)
  funext R
  rw [← ENNReal.ofReal_toReal (hfin R)]
  change ENNReal.ofReal (v R) = 0
  rw [hzero R, ENNReal.ofReal_zero]

/-- **The bounded Collatz–Wielandt number is one at every rule**: the climb vector gives one from
below, and no bounded nonzero vector grows by a factor above one. Here the law is that of the block
climb with exits up a climb. -/
theorem boundedCollatzWielandt_eq_one (R : ExitRule) :
    exitSkeleton.boundedCollatzWielandt exitLaw.rows R = 1 := by
  refine le_antisymm (NonnegKernel.boundedCollatzWielandt_le fun ρ u hu hui h => ?_) ?_
  · by_contra hρ
    push Not at hρ
    obtain ⟨t, h1t, htρ⟩ := exists_between hρ
    have htt : t ≠ ⊤ := ne_top_of_lt htρ
    have hr : 1 < t.toReal := by
      have := ENNReal.toReal_strict_mono htt h1t; simpa using this
    refine hui (congrFun (eq_zero_of_smul_le hu hr fun S => ?_) R)
    rw [ENNReal.ofReal_toReal htt]
    calc (t • u) S = t * u S := rfl
      _ ≤ ρ * u S := mul_le_mul_left htρ.le _
      _ ≤ _ := h S
  · rw [boundedCollatzWielandt_eq, isIrreducible_meanMatrix.boundedCollatzWielandt_eq R (climb 0)]
    refine NonnegKernel.le_boundedCollatzWielandt (u := climbVector) ?_ ?_ (by
      rw [one_smul]; exact climbVector_le_smul)
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun S => ?_)
      cases S with
      | climb n => exact ENNReal.ofReal_le_one.2 (by
          linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 2)])
      | _ => exact bot_le
    · simp only [climbVector]; norm_num

/-! ### The least share scale at path-divergent charges is the global rate -/

/-- For `0 ≤ r ≤ 3/2` and `k ≤ 2(j+1)`:
`(2r)³·(2r)^k·(2r/3)^{(j+1)²}·(4r)^j ≤ 27·(2r/3)^{(j+1)²+k}·54^{j+1}`. -/
private theorem climb_product_le_pow_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr32 : r ≤ 3 / 2) {j k : ℕ}
    (hk : k ≤ 2 * (j + 1)) :
    (2 * r) ^ 3 * (2 * r) ^ k * (2 * r / 3) ^ ((j + 1) ^ 2) * (4 * r) ^ j ≤
      27 * (2 * r / 3) ^ ((j + 1) ^ 2 + k) * 54 ^ (j + 1) := by
  have e1 : (2 * r) ^ k = (2 * r / 3) ^ k * 3 ^ k := by rw [← mul_pow]; congr 1; ring
  have h27 : (2 * r) ^ 3 ≤ 27 := by
    calc (2 * r) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 27 := by norm_num
  have h9 : (3 : ℝ) ^ k ≤ 9 ^ (j + 1) := by
    calc (3 : ℝ) ^ k ≤ 3 ^ (2 * (j + 1)) := pow_le_pow_right₀ (by norm_num) hk
      _ = 9 ^ (j + 1) := by rw [pow_mul]; norm_num
  have h6 : (4 * r) ^ j ≤ 6 ^ (j + 1) := by
    calc (4 * r) ^ j ≤ 6 ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ ≤ 6 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 * r) ^ 3 * (2 * r) ^ k * (2 * r / 3) ^ ((j + 1) ^ 2) * (4 * r) ^ j
      = (2 * r) ^ 3 * (((2 * r / 3) ^ ((j + 1) ^ 2 + k) * 3 ^ k) * (4 * r) ^ j) := by
        rw [pow_add, e1]; ring
    _ ≤ 27 * (((2 * r / 3) ^ ((j + 1) ^ 2 + k) * 9 ^ (j + 1)) * 6 ^ (j + 1)) := by gcongr
    _ = 27 * (2 * r / 3) ^ ((j + 1) ^ 2 + k) * 54 ^ (j + 1) := by
        rw [show (54 : ℝ) ^ (j + 1) = 9 ^ (j + 1) * 6 ^ (j + 1) by rw [← mul_pow]; norm_num]
        ring

/-- **Below `3/2` no path-divergent charge has a dial vector**: a dial vector at `𝔰 < 3/2` bounds
the charge of the step `C_{K+1} → ⟨C_{K+2}⟩` by a constant times `ρ^{K+1}·54^{⌊√(K+1)⌋}`,
`ρ = 2·max(𝔰, 1)/3 < 1` (reach `C_{K+1}` through the block whose exit lies just below it), a
summable sequence, against path divergence along the exit climb. -/
theorem three_halves_le_of_isDialVector {s : ℝ≥0∞} (hst : s ≠ ⊤)
    {γ : ∀ R, exitSkeleton.Production R → ℝ≥0} {y : ExitRule → ℝ≥0∞}
    (hC : exitSkeleton.pathDivergentChargeClass γ y) (hy : exitSkeleton.IsDialVector γ exitLaw.rows
        s y) :
    3 / 2 ≤ s := by
  by_contra hlt
  push Not at hlt
  set t := max s 1 with ht
  have hyt := hy.mono (le_max_left s 1)
  have htt : t ≠ ⊤ := max_ne_top hst ENNReal.one_ne_top
  set r := t.toReal with hr
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono htt (le_max_right s 1); simpa using this
  have ht32 : t < 3 / 2 :=
    max_lt hlt (by
      rw [← (ENNReal.ofReal_ofNat_div_ofNat 3 2)]; exact ENNReal.one_lt_ofReal.2 (by norm_num))
  have hr32 : r < 3 / 2 := by
    have h := ENNReal.toReal_strict_mono
      (ENNReal.ofReal_ofNat_div_ofNat 3 2 ▸ ENNReal.ofReal_ne_top) ht32
    rwa [← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ENNReal.toReal_ofReal (by norm_num)] at h
  have hr0 : 0 < r := by linarith
  have hfin : ∀ R, y R ≠ ⊤ := hyt.2.1
  set v : ExitRule → ℝ := fun R => (y R).toReal with hv
  have hv0 : ∀ R, 0 ≤ v R := fun R => ENNReal.toReal_nonneg
  have hfm : ∀ (a : ℝ) (S : ExitRule), ENNReal.ofReal a * y S ≠ ⊤ := fun a S =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin S)
  have tm : ∀ {a : ℝ} (ha : 0 ≤ a) (S : ExitRule), (ENNReal.ofReal a * y S).toReal = a * v S :=
    fun ha S => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  have hdial : ∀ R, exitSkeleton.chargePerNode γ exitLaw.rows R +
      (exitSkeleton.meanMatrix exitLaw.rows • y) R ≤ t * y R := fun R => hyt.2.2 R
  have toR : ∀ (R : ExitRule) {X : ℝ≥0∞}, X ≤ t * y R → X.toReal ≤ r * v R := fun R X h => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top htt (hfin R)) h
    rwa [ENNReal.toReal_mul] at this
  have hM : ∀ R, ((exitSkeleton.meanMatrix exitLaw.rows • y) R).toReal ≤ r * v R := fun R =>
    toR R (le_add_self.trans (hdial R))
  -- the climb of the gates
  have hgate : ∀ j, 1 / 4 * v (gate (j + 1)) ≤ r * v (gate j) := by
    intro j
    have h := hM (gate j)
    rw [smul_apply_gate, ENNReal.toReal_add (hfm _ _) (hfm _ _), tm (by norm_num),
      tm (by norm_num)] at h
    nlinarith [hv0 (block j 0)]
  have hgb : ∀ j, 1 / 2 * v (block j 0) ≤ r * v (gate j) := by
    intro j
    have h := hM (gate j)
    rw [smul_apply_gate, ENNReal.toReal_add (hfm _ _) (hfm _ _), tm (by norm_num),
      tm (by norm_num)] at h
    nlinarith [hv0 (gate (j + 1))]
  set V := v (gate 0)
  have hg : ∀ j, v (gate j) ≤ (4 * r) ^ j * V := by
    intro j
    induction j with
    | zero => simp [V]
    | succ j ih =>
      calc v (gate (j + 1)) ≤ 4 * r * v (gate j) := by linarith [hgate j]
        _ ≤ 4 * r * ((4 * r) ^ j * V) := by gcongr
        _ = (4 * r) ^ (j + 1) * V := by ring
  -- along a block
  have hbi : ∀ j (i : ℕ) (hi : i < (j + 1) ^ 2 + 1),
      v (block j ⟨i, hi⟩) ≤ (2 * r / 3) ^ i * v (block j 0) := by
    intro j i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hlt : ((⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change i < _; omega
      have h := hM (block j ⟨i, by omega⟩)
      rw [smul_apply_block_lt _ hlt, tm (by norm_num)] at h
      have h2 := ih (by omega)
      calc v (block j ⟨i + 1, hi⟩) ≤ 2 * r / 3 * v (block j ⟨i, by omega⟩) := by
            change 3 / 2 * v (block j ⟨i + 1, _⟩) ≤ _ at h; linarith
        _ ≤ 2 * r / 3 * ((2 * r / 3) ^ i * v (block j 0)) := by gcongr
        _ = (2 * r / 3) ^ (i + 1) * v (block j 0) := by ring
  have hbL : ∀ j, v (block j (lastLevel j)) ≤ (2 * r / 3) ^ ((j + 1) ^ 2) * v (block j 0) :=
    fun j => hbi j ((j + 1) ^ 2) (by omega)
  have hcL : ∀ j, v (climb (j * (j + 2))) ≤ 2 * r * v (block j (lastLevel j)) := by
    intro j
    have h := hM (block j (lastLevel j))
    rw [smul_apply_block_last, tm (by norm_num)] at h
    linarith
  -- along the exit climb
  have hcl : ∀ n, 1 / 2 * escapeShare n * 0 + (1 / 2) * v (climb (n + 1)) ≤ r * v (climb n) ∧
      1 / 2 * (γ (climb n) 0 : ℝ) ≤ r * v (climb n) := by
    intro n
    have he := escapeShare_le n
    have hep := escapeShare_pos n
    have hd : ENNReal.ofReal (1 - 2 * escapeShare n) * (γ (climb n) 0 : ℝ≥0∞) ≤
        exitSkeleton.chargePerNode γ exitLaw.rows (climb n) := by
      rw [chargePerNode_apply]
      exact ENNReal.le_tsum (f := fun p => exitLaw.rows (climb n) p * γ (climb n) p) (0 : Fin 3)
    have h : ENNReal.ofReal (1 - 2 * escapeShare n) * (γ (climb n) 0 : ℝ≥0∞) +
        (exitSkeleton.meanMatrix exitLaw.rows • y) (climb n) ≤ t * y (climb n) :=
      le_trans (by gcongr) (hdial (climb n))
    rw [smul_apply_climb] at h
    have hγt : ENNReal.ofReal (1 - 2 * escapeShare n) * (γ (climb n) 0 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    have h' := toR (climb n) h
    rw [ENNReal.toReal_add hγt (ENNReal.add_ne_top.2 ⟨hfm _ _, hfm _ _⟩),
      ENNReal.toReal_add (hfm _ _) (hfm _ _), tm (by linarith), tm (by linarith),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal] at h'
    have hγ0 : (0 : ℝ) ≤ γ (climb n) 0 := NNReal.coe_nonneg _
    constructor
    · nlinarith [hv0 (climb (n + 1)), hv0 root]
    · nlinarith [hv0 (climb (n + 1)), hv0 root]
  have hck : ∀ n k, v (climb (n + k)) ≤ (2 * r) ^ k * v (climb n) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      calc v (climb (n + (k + 1))) ≤ 2 * r * v (climb (n + k)) := by
            have := (hcl (n + k)).1; simp only [mul_zero, zero_add] at this
            rw [← Nat.add_assoc]; linarith
        _ ≤ 2 * r * ((2 * r) ^ k * v (climb n)) := by gcongr
        _ = (2 * r) ^ (k + 1) * v (climb n) := by ring
  -- the bound on the charge of `C_{K+1} → ⟨C_{K+2}⟩`
  set ρ := 2 * r / 3 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hbound : ∀ K : ℕ, (γ (climb K) 0 : ℝ) ≤ 27 * V * (ρ ^ (K + 1) * 54 ^ Nat.sqrt (K + 1)) := by
    intro K
    set J := Nat.sqrt (K + 1) with hJ
    have hJ1 : 1 ≤ J := Nat.le_sqrt.2 (by omega)
    have hJK : J * J ≤ K + 1 := Nat.sqrt_le (K + 1)
    have hKJ : K + 1 < (J + 1) ^ 2 := Nat.lt_succ_sqrt' (K + 1)
    set j := J - 1 with hj
    have hjJ : j + 1 = J := by omega
    have hjj : j * (j + 2) + 1 = (j + 1) ^ 2 := by ring
    have hLK : j * (j + 2) ≤ K := by
      have : (j + 1) ^ 2 ≤ K + 1 := by rw [hjJ, sq]; exact hJK
      omega
    set k := K - j * (j + 2) with hk
    have hKk : j * (j + 2) + k = K := by omega
    have hk2 : k ≤ 2 * J := by
      have : K + 1 < (j + 1) ^ 2 + 2 * J + 1 := by rw [hjJ]; nlinarith
      omega
    have hchain : (γ (climb K) 0 : ℝ) ≤
        2 * r * ((2 * r) ^ k * (2 * r * ((2 * r / 3) ^ ((j + 1) ^ 2) *
          (2 * r * ((4 * r) ^ j * V))))) := by
      have h1 := (hcl K).2
      have h2 := hck (j * (j + 2)) k
      rw [hKk] at h2
      have h3 := hcL j
      have h4 := hbL j
      have h5 := hgb j
      have h6 := hg j
      have hr2 : 0 ≤ 2 * r := by positivity
      calc (γ (climb K) 0 : ℝ) ≤ 2 * r * v (climb K) := by linarith
        _ ≤ 2 * r * ((2 * r) ^ k * v (climb (j * (j + 2)))) := by gcongr
        _ ≤ 2 * r * ((2 * r) ^ k * (2 * r * v (block j (lastLevel j)))) := by gcongr
        _ ≤ 2 * r * ((2 * r) ^ k * (2 * r * ((2 * r / 3) ^ ((j + 1) ^ 2) *
              v (block j 0)))) := by gcongr
        _ ≤ 2 * r * ((2 * r) ^ k * (2 * r * ((2 * r / 3) ^ ((j + 1) ^ 2) *
              (2 * r * v (gate j))))) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have hV : 0 ≤ V := hv0 (gate 0)
    calc (γ (climb K) 0 : ℝ) ≤ _ := hchain
      _ = (2 * r) ^ 3 * (2 * r) ^ k * (2 * r / 3) ^ ((j + 1) ^ 2) * (4 * r) ^ j * V := by ring
      _ ≤ 27 * (2 * r / 3) ^ ((j + 1) ^ 2 + k) * 54 ^ (j + 1) * V :=
          mul_le_mul_of_nonneg_right
            (climb_product_le_pow_mul_pow hr0.le hr32.le (by omega)) hV
      _ = 27 * V * (ρ ^ (K + 1) * 54 ^ J) := by
          rw [show (j + 1) ^ 2 + k = K + 1 by omega, hjJ, hρ]; ring
  have hsum : Summable fun K : ℕ => (γ (climb K) 0 : ℝ) := by
    have h := ((summable_nat_add_iff 1).2
      (Real.summable_pow_mul_pow_sqrt hρ0 hρ1 (by norm_num : (0 : ℝ) ≤ 54))).mul_left (27 * V)
    exact Summable.of_nonneg_of_le (fun K => NNReal.coe_nonneg _) hbound h
  have hpath : exitSkeleton.IsProductionPath (fun n => climb n) (fun _ => (0 : Fin 3)) := fun n
      => by
    change exitSkeleton.mult (climb n) 0 (climb (n + 1)) ≠ 0
    rw [mult_climb_zero]; simp
  have htop := hC.2 _ _ hpath
  exact (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum)) htop

/-- **The least share scale at path-divergent charges is `3/2`**: every path-divergent charge sums
to `∞` along the exit climb, which the blocks feed at growth `3/2`, so no dial vector exists below
`3/2`; at `3/2` the unit charge has one. -/
theorem leastShareScale_pathDivergentChargeClass :
    exitSkeleton.leastShareScale exitSkeleton.pathDivergentChargeClass exitLaw.rows = 3 / 2 :=
  le_antisymm (leastShareScale_le (by norm_num)
      (ENNReal.ofReal_ofNat_div_ofNat 3 2 ▸ ENNReal.ofReal_ne_top)
      (pathDivergentChargeClass_unitCharge _) isDialVector_unitDial)
    (le_leastShareScale fun _ _ hst _ _ hC hy => three_halves_le_of_isDialVector hst hC hy)

/-- **The least share scale at path-divergent charges is attained** for the law of the block climb
with exits up a climb. -/
theorem isLeastShareScaleAttained_pathDivergentChargeClass :
    exitSkeleton.IsLeastShareScaleAttained exitSkeleton.pathDivergentChargeClass exitLaw.rows := by
  refine ⟨?_, ?_, exitSkeleton.unitCharge, unitDial, pathDivergentChargeClass_unitCharge _, ?_⟩ <;>
    rw [leastShareScale_pathDivergentChargeClass]
  · norm_num
  · exact (ENNReal.ofReal_ofNat_div_ofNat 3 2 ▸ ENNReal.ofReal_ne_top)
  · exact isDialVector_unitDial

/-- **The threshold rate lies strictly below the path-divergent least share scale, which is the
global rate**: at every rule `ρ_1c = 1 < 3/2 = 𝔰*_{PD} = ρ_glob` (the value `1` by
`CountableSkeleton.ExitClimbWitness.boundedCollatzWielandt_eq_one`, `3/2` by
`CountableSkeleton.ExitClimbWitness.leastShareScale_pathDivergentChargeClass`). Here the law is that
of the block climb with exits up a climb. -/
theorem boundedCollatzWielandt_lt_leastShareScale_eq_globalRate (R : ExitRule) :
    exitSkeleton.boundedCollatzWielandt exitLaw.rows R <
        exitSkeleton.leastShareScale exitSkeleton.pathDivergentChargeClass exitLaw.rows ∧
      exitSkeleton.leastShareScale exitSkeleton.pathDivergentChargeClass exitLaw.rows =
        exitSkeleton.globalRate exitLaw.rows R := by
  rw [boundedCollatzWielandt_eq_one, leastShareScale_pathDivergentChargeClass,
    (rates_eq_three_halves R).2.1, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num), rfl⟩

/-- **Cell 6**: the global rate exceeds one at every rule, the law does not finish, and the local
rate is at most one at every rule. Here the law is that of the block climb with exits up a climb. -/
theorem isCell6 : exitSkeleton.IsCell6 exitLaw.rows := by
  refine ⟨fun R => ?_, not_isFinishing, fun R => ?_⟩
  · rw [(rates_eq_three_halves R).2.1, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  · rw [localRate_eq, ← (ENNReal.ofReal_ofNat_div_ofNat 3 4), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end ExitClimbWitness

end CountableSkeleton

end PricedGrammars

end
