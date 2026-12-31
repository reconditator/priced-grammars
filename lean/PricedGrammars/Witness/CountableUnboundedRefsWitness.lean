/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FirstMomentFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.WalkSkeleton

/-!
# One mean matrix with unboundedly many references per production, two fates: a climb with returns

Rules `R_n` (`n ≥ 0`) with the productions `R_n → ε | ⟨R_{n+1}⟩^{3·4^n} | ⟨R_{n+1}⟩^4 | ⟨R_0⟩`, so
the number of references per production is unbounded. With `t_n = 4^{−n}` and the return probability
`rt_n = t_n/100`, the law `Q₁` has the rows `(1 − rt_n)·(5/8 − t_n/2, t_n/2, 3/8)` followed by
`rt_n`, and the law `Q₂` the rows `(1 − rt_n)·(1 − a_n − t_n/8, a_n, t_n/8)` followed by `rt_n`,
where `a_n = t_n − t_n²/6` (so that `a_n·3·4^n = 3 − t_n/2`). Both are strictly positive and have
the same mean matrix, `M(R_n, R_{n+1}) = 3(1 − rt_n)` and `M(R_n, R_0) = rt_n`, which is
irreducible; at the unit charge they have the same charge per node. The local rate is at most `19/25
< 1`, and the global rate, the liminf rate, the bounded Collatz–Wielandt number and the bounded
spectral radius are all `3`. Yet `Q₁` does not finish (cell 6: it has an open block at `{R_0}`) and
`Q₂` finishes (cell 5: no open block). The open-block bit is not a function of the mean matrix and
the charge per node.

Without the returns (the chain `R_n → ε | ⟨R_{n+1}⟩^{3·4^n} | ⟨R_{n+1}⟩^4` with the rows
`(5/8 − t_n/2, t_n/2, 3/8)` and `(1 − a_n − t_n/8, a_n, t_n/8)`) both laws have mean `3` at every
rule, the bounded Perron vector `1` with eigenvalue `3` and stop probability at least `1/24`; `Q₁`
does not finish and `Q₂` does, although its eigenvalue is `3 > 1`: the second moment of the number
of references is unbounded.

## Main definitions

* `CountableSkeleton.UnboundedRefsWitness.returnClimb` — the skeleton, rules `ℕ`, productions
  `Fin 4`.
* `CountableSkeleton.UnboundedRefsWitness.level`,
  `CountableSkeleton.UnboundedRefsWitness.returnMass` — `t_n = 4^{−n}` and `rt_n = t_n/100`.
* `CountableSkeleton.UnboundedRefsWitness.survivingLaw`,
  `CountableSkeleton.UnboundedRefsWitness.finishingLaw` — the laws `Q₁` and `Q₂`.
* `CountableSkeleton.UnboundedRefsWitness.unboundedChain`,
  `CountableSkeleton.UnboundedRefsWitness.chainSurvivingLaw`,
  `CountableSkeleton.UnboundedRefsWitness.chainFinishingLaw` — the variant without returns.

## Main results

* `CountableSkeleton.UnboundedRefsWitness.meanMatrix_apply` — the common mean matrix;
  `CountableSkeleton.UnboundedRefsWitness.meanMatrix_finishingLaw_eq` — `Q₁` and `Q₂` share it.
* `CountableSkeleton.UnboundedRefsWitness.isIrreducible_meanMatrix` — it is irreducible.
* `CountableSkeleton.UnboundedRefsWitness.not_hasBoundedRefs` — the number of references per
  production is unbounded.
* `CountableSkeleton.UnboundedRefsWitness.localRate_le` — `ρ_loc ≤ 19/25` at every rule.
* `CountableSkeleton.UnboundedRefsWitness.rates_eq_three` — `ρ_1c`, the liminf rate and the
  global rate are `3` at every rule, and `ρ_∞ = 3`.
* `CountableSkeleton.UnboundedRefsWitness.not_isFinishing_survivingLaw` — `Q₁` does not finish
  (its finishing probability is at most `9/10` at every rule);
  `CountableSkeleton.UnboundedRefsWitness.isFinishing_finishingLaw` — `Q₂` finishes.
* `CountableSkeleton.UnboundedRefsWitness.hasOpenBlock_survivingLaw`,
  `CountableSkeleton.UnboundedRefsWitness.not_hasOpenBlock_finishingLaw` — the open-block bit at
  `{R_0}` is one for `Q₁` and zero for `Q₂`.
* `CountableSkeleton.UnboundedRefsWitness.isCell6_survivingLaw`,
  `CountableSkeleton.UnboundedRefsWitness.isCell5_finishingLaw` — the cells.
* `CountableSkeleton.UnboundedRefsWitness.oneMeanMatrix_twoOpenBlockBits` — all at once: two
  strictly positive laws, one irreducible mean matrix, one charge per node at the unit charge (so
  one share scale along their families at every point), unboundedly many references per production,
  `ρ_loc < 1 < ρ_1c = ρ_glob = 3`, `Q₁` in cell 6 with an open block, `Q₂` in cell 5 without one.
* `CountableSkeleton.UnboundedRefsWitness.withoutReturns_needs_secondMoment` — without returns: one
  mean matrix (`3` at every rule), bounded Perron vector `1` with eigenvalue `3`, global rate `3`, a
  finishing floor for `Q₂`, neither boundedly many references per production nor a bounded second
  moment, `Q₂` finishes and `Q₁` does not.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; a law is assembled by
  `PMF.ofFintype` from positive rows that sum to one. Nothing is priced here: the laws are read.
* Non-finishing of `Q₁` is the supersolution `9/10` of its tree system. Finishing of `Q₂` reads the
  killed region at `{R_0}`: there a node at `R_n` has a child with probability at most
  `(9/8)·4^{−n}` and `M(R_n, R_{n+1}) ≤ 3`, so by `one_sub_extinctionVector_le_meanMatrix_pow_smul`
  the piece below `R_0` fails to close with probability at most `(9/8)·(3/4)^m` for every `m`; the
  row mass at `{R_0}` is one, and at local rate at most one that is finishing
  (`CountableSkeleton.isFinishing_iff_not_hasOpenBlock`).

## Scope

* A witness: one grammar with infinitely many rules and two laws. The local rate is bounded above by
  `19/25`; its exact value, the R-class of the mean matrix and the finishing probability of `Q₁`
  beyond the bound `9/10` are not computed. Without returns the grammar is a chain, so the mean
  matrix is not irreducible (`CountableSkeleton.chain_meanMatrix_apply`).

## Tags

witness, countable skeleton, unboundedly many references per production, open-block bit, mean
matrix, finishing, cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedRefsWitness

/-! ### The skeleton and the laws -/

/-- **The climb with returns and unboundedly many references per production**: rules `R_n = n`, four
productions at every rule, in the order `ε`, `⟨R_{n+1}⟩^{3·4^n}`, `⟨R_{n+1}⟩^4`, `⟨R_0⟩`. -/
abbrev returnClimb : CountableSkeleton ℕ where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![0, Finsupp.single (n + 1) (3 * 4 ^ n), Finsupp.single (n + 1) 4, Finsupp.single 0 1]

section Bodies

variable (n : ℕ)

theorem mult_zero : returnClimb.mult n 0 = 0 := rfl
theorem mult_one : returnClimb.mult n 1 = Finsupp.single (n + 1) (3 * 4 ^ n) := rfl
theorem mult_two : returnClimb.mult n 2 = Finsupp.single (n + 1) 4 := rfl
theorem mult_three : returnClimb.mult n 3 = Finsupp.single 0 1 := rfl

end Bodies

/-- **The level scale** `t_n = 4^{−n}`. -/
def level (n : ℕ) : ℝ := (1 / 4) ^ n

/-- **The return probability** `rt_n = 4^{−n}/100`. -/
def returnMass (n : ℕ) : ℝ := level n / 100

/-- The share `a_n = t_n − t_n²/6` of the production with many references under `Q₂`. -/
def largeShare (n : ℕ) : ℝ := level n - level n ^ 2 / 6

theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

theorem level_le_one (n : ℕ) : level n ≤ 1 := by
  unfold level
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem level_mul_four_pow (n : ℕ) : level n * 4 ^ n = 1 := by
  unfold level
  rw [← mul_pow]
  norm_num

theorem level_succ (n : ℕ) : level (n + 1) = level n / 4 := by
  unfold level
  rw [pow_succ]
  ring

theorem level_anti {m n : ℕ} (h : m ≤ n) : level n ≤ level m := by
  unfold level
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem returnMass_pos (n : ℕ) : 0 < returnMass n := by
  unfold returnMass; linarith [level_pos n]

theorem returnMass_le (n : ℕ) : returnMass n ≤ 1 / 100 := by
  unfold returnMass; linarith [level_le_one n]

/-- The rows of `Q₁`: `(1 − rt_n)·(5/8 − t_n/2, t_n/2, 3/8)` and `rt_n`, where `t_n = 4^{−n}` and
`rt_n = t_n/100`. -/
def survivingRow (n : ℕ) : Fin 4 → ℝ :=
  ![(1 - returnMass n) * (5 / 8 - level n / 2), (1 - returnMass n) * (level n / 2),
    (1 - returnMass n) * (3 / 8), returnMass n]

/-- The rows of `Q₂`: `(1 − rt_n)·(1 − a_n − t_n/8, a_n, t_n/8)` and `rt_n`, where `t_n = 4^{−n}`,
`rt_n = t_n/100` and `a_n = t_n − t_n²/6`. -/
def finishingRow (n : ℕ) : Fin 4 → ℝ :=
  ![(1 - returnMass n) * (1 - largeShare n - level n / 8), (1 - returnMass n) * largeShare n,
    (1 - returnMass n) * (level n / 8), returnMass n]

theorem survivingRow_pos (n : ℕ) (p : Fin 4) : 0 < survivingRow n p := by
  have h1 := level_pos n
  have h2 := level_le_one n
  have h3 := returnMass_pos n
  have h4 := returnMass_le n
  have h5 : 0 < 1 - returnMass n := by linarith
  fin_cases p <;> simp only [survivingRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> nlinarith

theorem finishingRow_pos (n : ℕ) (p : Fin 4) : 0 < finishingRow n p := by
  have h1 := level_pos n
  have h2 := level_le_one n
  have h3 := returnMass_pos n
  have h4 := returnMass_le n
  have h5 : 0 < 1 - returnMass n := by linarith
  fin_cases p <;> simp only [finishingRow, largeShare, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val] <;> nlinarith [mul_pos h1 h1]

theorem sum_survivingRow (n : ℕ) : ∑ p, survivingRow n p = 1 := by
  simp only [Fin.sum_univ_four, survivingRow, Matrix.cons_val]
  ring

theorem sum_finishingRow (n : ℕ) : ∑ p, finishingRow n p = 1 := by
  simp only [Fin.sum_univ_four, finishingRow, Matrix.cons_val]
  ring

/-- The law on the climb with returns whose rows are the given positive real rows summing to one. -/
def rowLaw (r : ℕ → Fin 4 → ℝ) (hr : ∀ n p, 0 < r n p) (h1 : ∀ n, ∑ p, r n p = 1) :
    returnClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (r n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hr n p).le, h1 n, ENNReal.ofReal_one])

/-- **The law `Q₁`** on the climb with returns, with the rows `survivingRow`. -/
def survivingLaw : returnClimb.ProperLaw := rowLaw survivingRow survivingRow_pos sum_survivingRow

/-- **The law `Q₂`** on the climb with returns, with the rows `finishingRow`. -/
def finishingLaw : returnClimb.ProperLaw := rowLaw finishingRow finishingRow_pos sum_finishingRow

variable {r : ℕ → Fin 4 → ℝ} {hr : ∀ n p, 0 < r n p} {h1 : ∀ n, ∑ p, r n p = 1}

theorem rowLaw_rows (n : ℕ) (p : Fin 4) :
    (rowLaw r hr h1).rows n p = ENNReal.ofReal (r n p) := rfl

theorem isPositiveLaw_rowLaw : IsPositiveLaw (rowLaw r hr h1) := fun n p => by
  change 0 < ENNReal.ofReal (r n p)
  exact ENNReal.ofReal_pos.mpr (hr n p)

/-- **The climb with returns is productive**: every rule has the terminal production. -/
theorem productive_returnClimb : returnClimb.Productive := fun n =>
  IsProductive.step (G := returnClimb) (R := n) (0 : Fin 4) fun S h => by simp at h

/-- **The number of references per production of the climb with returns is unbounded**:
`⟨R_{n+1}⟩^{3·4^n}` has `3·4^n` references. -/
theorem not_hasBoundedRefs : ¬ returnClimb.HasBoundedRefs := by
  rintro ⟨bd, hbd⟩
  have h := hbd bd 1
  rw [refCount, mult_one, Finsupp.degree_single] at h
  have : bd < 4 ^ bd := Nat.lt_pow_self (by norm_num)
  omega

/-! ### The common mean matrix -/

/-- The condition on rows under which the mean matrix is the climb's: the mean number of
references to the next rule is `3(1 − rt_n)`, the return probability `rt_n`. -/
def HasClimbMeans (r : ℕ → Fin 4 → ℝ) : Prop :=
  ∀ n, r n 1 * (3 * 4 ^ n) + r n 2 * 4 = 3 * (1 - returnMass n) ∧ r n 3 = returnMass n

theorem hasClimbMeans_survivingRow : HasClimbMeans survivingRow := fun n => by
  refine ⟨?_, rfl⟩
  simp only [survivingRow, Matrix.cons_val]
  have h := level_mul_four_pow n
  linear_combination (3 / 2 * (1 - returnMass n)) * h

theorem hasClimbMeans_finishingRow : HasClimbMeans finishingRow := fun n => by
  refine ⟨?_, rfl⟩
  simp only [finishingRow, largeShare, Matrix.cons_val]
  have h := level_mul_four_pow n
  linear_combination (3 * (1 - returnMass n) * (1 - level n / 6)) * h

/-- **The mean matrix of a law on the climb with returns** with positive rows and the climb's means
(`HasClimbMeans`): `M(R_n, R_{n+1}) = 3(1 − rt_n)`, `M(R_n, R_0) = rt_n`, and `0` elsewhere, with
`rt_n = 4^{−n}/100`. -/
theorem meanMatrix_rowLaw_apply (hm : HasClimbMeans r) (n S : ℕ) :
    returnClimb.meanMatrix (rowLaw r hr h1).rows n S =
      (if S = n + 1 then ENNReal.ofReal (3 * (1 - returnMass n)) else 0) +
        (if S = 0 then ENNReal.ofReal (returnMass n) else 0) := by
  have hp := fun p => (hr n p).le
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_four, mult_zero, mult_one, mult_two,
    mult_three]
  simp only [rowLaw_rows, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
    Finsupp.single_apply]
  by_cases hS : S = n + 1
  · subst hS
    have h0 : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
    simp only [if_true, h0, if_false, Nat.succ_ne_zero, Nat.cast_zero, mul_zero, add_zero]
    rw [← (hm n).1, ENNReal.ofReal_add (by positivity [hp 1]) (by positivity [hp 2]),
      ENNReal.ofReal_mul (hp 1), ENNReal.ofReal_mul (hp 2),
      show ((3 : ℝ) * 4 ^ n) = ((3 * 4 ^ n : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  · have h' : n + 1 ≠ S := Ne.symm hS
    simp only [h', if_false, hS, Nat.cast_zero, mul_zero, zero_add]
    rw [(hm n).2]
    by_cases h0 : S = 0
    · subst h0; simp
    · simp [Ne.symm h0, h0]

/-- **The mean matrix**: `Q₁` and `Q₂` both have `M(R_n, R_{n+1}) = 3(1 − rt_n)`,
`M(R_n, R_0) = rt_n`, with `rt_n = 4^{−n}/100`. -/
theorem meanMatrix_apply {Q : returnClimb.ProperLaw} (hQ : Q = survivingLaw ∨ Q = finishingLaw)
    (n S : ℕ) :
    returnClimb.meanMatrix Q.rows n S =
      (if S = n + 1 then ENNReal.ofReal (3 * (1 - returnMass n)) else 0) +
        (if S = 0 then ENNReal.ofReal (returnMass n) else 0) := by
  rcases hQ with rfl | rfl
  · exact meanMatrix_rowLaw_apply hasClimbMeans_survivingRow n S
  · exact meanMatrix_rowLaw_apply hasClimbMeans_finishingRow n S

/-- **One mean matrix**: `Q₁` and `Q₂` have the same mean matrix. -/
theorem meanMatrix_finishingLaw_eq :
    returnClimb.meanMatrix finishingLaw.rows = returnClimb.meanMatrix survivingLaw.rows := by
  funext n S
  rw [meanMatrix_apply (Or.inr rfl), meanMatrix_apply (Or.inl rfl)]

/-- **The mean matrix of `Q₁` or of `Q₂` acting on a vector**:
`(M y)(R_n) = 3(1 − rt_n)·y(R_{n+1}) + rt_n·y(R_0)`, with `rt_n = 4^{−n}/100`. -/
theorem meanMatrix_smul_apply' {Q : returnClimb.ProperLaw}
    (hQ : Q = survivingLaw ∨ Q = finishingLaw) (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (returnClimb.meanMatrix Q.rows • y) n =
      ENNReal.ofReal (3 * (1 - returnMass n)) * y (n + 1) +
        ENNReal.ofReal (returnMass n) * y 0 := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_apply hQ, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

/-- **The mean matrix of `Q₁`, and that of `Q₂`, is irreducible**: every rule returns to `R_0`, and
`R_0` climbs to every rule. -/
theorem isIrreducible_meanMatrix {Q : returnClimb.ProperLaw}
    (hQ : Q = survivingLaw ∨ Q = finishingLaw) :
    (returnClimb.meanMatrix Q.rows).IsIrreducible := by
  have hret : ∀ n, returnClimb.meanMatrix Q.rows n 0 ≠ 0 := fun n => by
    rw [meanMatrix_apply hQ]
    simp [returnMass_pos n]
  have hup : ∀ n, returnClimb.meanMatrix Q.rows n (n + 1) ≠ 0 := fun n => by
    rw [meanMatrix_apply hQ]
    simp [show returnMass n < 1 by linarith [returnMass_le n]]
  have hclimb : ∀ k : ℕ, Relation.TransGen
      (fun a b => returnClimb.meanMatrix Q.rows a b ≠ 0) 0 (k + 1) := by
    intro k
    induction k with
    | zero => exact Relation.TransGen.single (hup 0)
    | succ k ih => exact ih.tail (hup (k + 1))
  intro i j
  rcases j with _ | j
  · exact Relation.TransGen.single (hret i)
  · exact Relation.TransGen.head (hret i) (hclimb j)

/-! ### The rates -/

/-- **The local rate is at most `19/25`** at every rule, for `Q₁` and `Q₂`: the vector `4^{−n}` has
`M x ≤ (19/25)·x`. -/
theorem localRate_le {Q : returnClimb.ProperLaw} (hQ : Q = survivingLaw ∨ Q = finishingLaw)
    (R : ℕ) : returnClimb.localRate Q.rows R ≤ ENNReal.ofReal (19 / 25) := by
  rw [localRate_eq]
  refine NonnegKernel.convergenceNorm_le_of_smul_le (x := fun n => ENNReal.ofReal (level n))
    (fun n => ?_) (by simpa using level_pos R) ENNReal.ofReal_ne_top
  rw [meanMatrix_smul_apply' hQ, Pi.smul_apply, smul_eq_mul]
  have hl := level_pos n
  have hr0 := returnMass_pos n
  have hr1 := returnMass_le n
  have h3 : 0 ≤ 3 * (1 - returnMass n) := by linarith
  rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_add
    (mul_nonneg h3 (level_pos (n + 1)).le) (mul_nonneg hr0.le (level_pos 0).le),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [level_succ, returnMass, show level 0 = 1 by simp [level]]
  unfold returnMass at hr0 hr1
  nlinarith

/-- `ρ_∞ ≤ 3`: every row sum of the mean matrix of either law, surviving or finishing, is `3 − 2rt_n
≤ 3`. -/
theorem boundedSpectralRadius_le {Q : returnClimb.ProperLaw}
    (hQ : Q = survivingLaw ∨ Q = finishingLaw) :
    returnClimb.boundedSpectralRadius Q.rows ≤ 3 := by
  have hnorm : NonnegKernel.linftyNorm (returnClimb.meanMatrix Q.rows) ≤ 3 := by
    refine iSup_le fun n => ?_
    have h := meanMatrix_smul_apply' hQ (fun _ => 1) n
    rw [NonnegKernel.smul_apply] at h
    simp only [mul_one] at h
    change ∑' S, returnClimb.meanMatrix Q.rows n S ≤ 3
    rw [h, ← ENNReal.ofReal_add (by linarith [returnMass_le n]) (returnMass_pos n).le]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith [returnMass_pos n])
  rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius
    (ne_top_of_le_ne_top (by simp) hnorm)]
  exact (NonnegKernel.linftySpectralRadius_le_linftyNorm _).trans hnorm

/-- `ρ_1c ≥ 3` at every rule under `Q₁` and under `Q₂`: the indicator of `{n ≥ N}` has
`M u ≥ 3(1 − rt_N)·u`. -/
theorem three_le_boundedCollatzWielandt {Q : returnClimb.ProperLaw}
    (hQ : Q = survivingLaw ∨ Q = finishingLaw) (R : ℕ) :
    3 ≤ returnClimb.boundedCollatzWielandt Q.rows R := by
  have hstep : ∀ N : ℕ, ENNReal.ofReal (3 * (1 - returnMass N)) ≤
      returnClimb.boundedCollatzWielandt Q.rows R := fun N => by
    rw [boundedCollatzWielandt_eq, (isIrreducible_meanMatrix hQ).boundedCollatzWielandt_eq R N]
    refine NonnegKernel.le_boundedCollatzWielandt (u := fun n => if N ≤ n then 1 else 0)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun n => by split_ifs <;> simp))
      (by simp) fun n => ?_
    rw [Pi.smul_apply, smul_eq_mul, meanMatrix_smul_apply' hQ]
    by_cases hn : N ≤ n
    · have hn1 : N ≤ n + 1 := by omega
      rw [if_pos hn, if_pos hn1, mul_one, mul_one]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have := level_anti hn
      unfold returnMass
      linarith
    · rw [if_neg hn, mul_zero]
      exact zero_le
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (3 * (1 - returnMass N))) atTop (𝓝 3) := by
    have h0 : Tendsto (fun N : ℕ => returnMass N) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).div_const 100
      simpa [returnMass, level] using this
    have := ENNReal.tendsto_ofReal ((h0.const_sub 1).const_mul 3)
    simpa using this
  exact le_of_tendsto' hlim hstep

/-- **The rates are three**: at every rule `ρ_1c`, the liminf rate and the global rate are `3`, and
`ρ_∞ = 3`, for `Q₁` and `Q₂`. -/
theorem rates_eq_three {Q : returnClimb.ProperLaw} (hQ : Q = survivingLaw ∨ Q = finishingLaw)
    (R : ℕ) :
    returnClimb.boundedCollatzWielandt Q.rows R = 3 ∧ returnClimb.lowerGlobalRate Q.rows R = 3 ∧
      returnClimb.globalRate Q.rows R = 3 ∧ returnClimb.boundedSpectralRadius Q.rows = 3 := by
  set K := returnClimb.meanMatrix Q.rows
  have h1 := three_le_boundedCollatzWielandt hQ R
  have h2 : returnClimb.boundedCollatzWielandt Q.rows R ≤ returnClimb.lowerGlobalRate Q.rows R :=
    K.boundedCollatzWielandt_le_lowerRowGrowthRate R
  have h3 : returnClimb.lowerGlobalRate Q.rows R ≤ returnClimb.globalRate Q.rows R :=
    K.lowerRowGrowthRate_le_rowGrowthRate R
  have h4 : returnClimb.globalRate Q.rows R ≤ returnClimb.boundedSpectralRadius Q.rows :=
    K.rowGrowthRate_le_boundedSpectralRadius R
  have h5 := boundedSpectralRadius_le hQ
  refine ⟨le_antisymm (h2.trans (h3.trans (h4.trans h5))) h1, le_antisymm (h3.trans (h4.trans h5))
    (h1.trans h2), le_antisymm (h4.trans h5) (h1.trans (h2.trans h3)),
    le_antisymm h5 (h1.trans (h2.trans (h3.trans h4)))⟩

/-! ### `Q₁` does not finish -/

/-- The tree system of `Q₁` at the constant `9/10` is at most `9/10`. -/
theorem generatingMap_survivingLaw_le :
    returnClimb.generatingMap survivingLaw.rows (fun _ => ENNReal.ofReal (9 / 10)) ≤
      fun _ => ENNReal.ofReal (9 / 10) := by
  intro n
  have hp := fun p => (survivingRow_pos n p).le
  have hx : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have e : returnClimb.generatingMap survivingLaw.rows (fun _ => ENNReal.ofReal (9 / 10)) n =
      ENNReal.ofReal (survivingRow n 0 + survivingRow n 1 * (9 / 10) ^ (3 * 4 ^ n) +
        survivingRow n 2 * (9 / 10) ^ 4 + survivingRow n 3 * (9 / 10)) := by
    rw [generatingMap_const_apply, tsum_fintype, Fin.sum_univ_four, refCount, refCount, refCount,
      refCount, mult_zero, mult_one, mult_two, mult_three, Finsupp.degree_single,
      Finsupp.degree_single, Finsupp.degree_single,
      show Finsupp.degree (0 : ℕ →₀ ℕ) = 0 from rfl,
      ENNReal.ofReal_add (by positivity [hp 0, hp 1, hp 2]) (by positivity [hp 3]),
      ENNReal.ofReal_add (by positivity [hp 0, hp 1]) (by positivity [hp 2]),
      ENNReal.ofReal_add (hp 0) (by positivity [hp 1]),
      ENNReal.ofReal_mul (hp 1), ENNReal.ofReal_mul (hp 2), ENNReal.ofReal_mul (hp 3),
      ENNReal.ofReal_pow hx, ENNReal.ofReal_pow hx]
    simp [survivingLaw, rowLaw, PMF.ofFintype_apply]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : ((9 : ℝ) / 10) ^ (3 * 4 ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK0 : 0 ≤ ((9 : ℝ) / 10) ^ (3 * 4 ^ n) := by positivity
  simp only [survivingRow, Matrix.cons_val] at hp ⊢
  have hl := level_pos n
  have hr0 := returnMass_pos n
  have hr1 := returnMass_le n
  have hx : 0 ≤ (1 - returnMass n) * (level n / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hK hx]

/-- **`Q₁` finishes with probability at most `9/10`** from every rule. -/
theorem extinctionVector_survivingLaw_le (n : ℕ) :
    returnClimb.extinctionVector survivingLaw.rows n ≤ ENNReal.ofReal (9 / 10) :=
  extinctionVector_le_of_generatingMap_le generatingMap_survivingLaw_le n

/-- **`Q₁` does not finish.** -/
theorem not_isFinishing_survivingLaw : ¬ returnClimb.IsFinishing survivingLaw.rows := by
  intro h
  have h0 := extinctionVector_survivingLaw_le 0
  rw [show returnClimb.extinctionVector survivingLaw.rows 0 = 1 from congrFun h 0] at h0
  have : ENNReal.ofReal (9 / 10) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  exact absurd h0 (not_le.mpr this)

/-! ### `Q₂` finishes -/

/-- The killed region at `{R_0}` of `Q = Q₁` or `Q = Q₂` moves only up:
`((M_Q)_{taboo R_0} y)(R_n) = 3(1 − rt_n)·y(R_{n+1})`, with `rt_n = 4^{−n}/100`. -/
theorem taboo_smul_apply {Q : returnClimb.ProperLaw} (hQ : Q = survivingLaw ∨ Q = finishingLaw)
    (y : ℕ → ℝ≥0∞) (n : ℕ) :
    ((returnClimb.meanMatrix Q.rows).taboo {0} • y) n =
      ENNReal.ofReal (3 * (1 - returnMass n)) * y (n + 1) := by
  have h : ∀ S, (returnClimb.meanMatrix Q.rows).taboo {0} n S =
      if S = n + 1 then ENNReal.ofReal (3 * (1 - returnMass n)) else 0 := fun S => by
    by_cases h0 : S = 0
    · subst h0
      rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0)]
      simp
    · rw [NonnegKernel.taboo, Set.indicator_of_mem (by simpa using h0), meanMatrix_apply hQ]
      simp [h0]
  rw [NonnegKernel.smul_apply]
  simp only [h, ite_mul, zero_mul]
  rw [tsum_ite_eq]

/-- Powers of the kernel `K` of the killed region at `{R_0}` climb: `(K^m y)(R_n) ≤ 3^m·y(R_{n+m})`
for a nonnegative real vector `y`, under `Q₁` and under `Q₂`. -/
theorem taboo_pow_smul_ofReal_le {Q : returnClimb.ProperLaw}
    (hQ : Q = survivingLaw ∨ Q = finishingLaw) (m : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    (((returnClimb.meanMatrix Q.rows).taboo {0}) ^ m • fun k => ENNReal.ofReal (f k)) n ≤
      ENNReal.ofReal (3 ^ m * f (n + m)) := by
  induction m generalizing f n with
  | zero => simp
  | succ m ih =>
    rw [(NonnegKernel.pow_succ_smul _ m _).1]
    have hstep : ((returnClimb.meanMatrix Q.rows).taboo {0} • fun k => ENNReal.ofReal (f k)) ≤
        fun k => ENNReal.ofReal (3 * f (k + 1)) := fun k => by
      rw [taboo_smul_apply hQ, ← ENNReal.ofReal_mul (by linarith [returnMass_le k])]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by linarith [returnMass_pos k]) (hf _))
    refine (NonnegKernel.smul_mono_right _ hstep n).trans ?_
    refine (ih (fun k => 3 * f (k + 1)) (fun k => by linarith [hf (k + 1)]) n).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_succ, add_assoc]; ring))

/-- **In the killed region of `Q₂` at `{R_0}` a node at `R_n` has a child with probability at most
`(9/8)·4^{−n}`.** -/
theorem one_sub_generatingMap_killedRegion_le (n : ℕ) :
    1 - (returnClimb.killedRegion {0}).generatingMap finishingLaw.rows 0 n ≤
      ENNReal.ofReal (9 / 8 * level n) := by
  have hp := fun p => (finishingRow_pos n p).le
  have hT : (returnClimb.killedRegion {0}).generatingMap finishingLaw.rows 0 n =
      ENNReal.ofReal (finishingRow n 0) + ENNReal.ofReal (finishingRow n 3) := by
    have k0 : (returnClimb.killedRegion {0}).mult n 0 = 0 := by
      ext S; rw [killedRegion_mult_apply, mult_zero]; simp
    have k1 : (returnClimb.killedRegion {0}).mult n 1 = Finsupp.single (n + 1) (3 * 4 ^ n) := by
      ext S; rw [killedRegion_mult_apply, mult_one]
      split_ifs with h <;> simp_all [Finsupp.single_apply]
    have k2 : (returnClimb.killedRegion {0}).mult n 2 = Finsupp.single (n + 1) 4 := by
      ext S; rw [killedRegion_mult_apply, mult_two]
      split_ifs with h <;> simp_all [Finsupp.single_apply]
    have k3 : (returnClimb.killedRegion {0}).mult n 3 = 0 := by
      ext S; rw [killedRegion_mult_apply, mult_three]
      split_ifs with h <;> simp_all
    rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four, k0, k1, k2, k3,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_zero_index]
    simp [finishingLaw, rowLaw, PMF.ofFintype_apply]
  rw [hT]
  have hsum : ENNReal.ofReal (finishingRow n 0) + ENNReal.ofReal (finishingRow n 3) +
      ENNReal.ofReal (finishingRow n 1 + finishingRow n 2) = 1 := by
    rw [← ENNReal.ofReal_add (hp 0) (hp 3), ← ENNReal.ofReal_add (by positivity [hp 0, hp 3])
      (by positivity [hp 1, hp 2]), ← ENNReal.ofReal_one]
    congr 1
    have := sum_finishingRow n
    rw [Fin.sum_univ_four] at this
    linarith
  rw [← hsum, ENNReal.add_sub_cancel_left (by simp)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [finishingRow, largeShare, Matrix.cons_val]
  have hl := level_pos n
  have hr0 := returnMass_pos n
  have hr1 := returnMass_le n
  nlinarith [mul_pos hl hl, mul_pos hr0 hl]

/-- **The row mass of `Q₂` at `{R_0}` is one**: the piece below an `R_0`-node cut at `R_0` closes
almost surely, since it fails to close with probability at most `(9/8)·(3/4)^m` for every `m`. -/
theorem rowMass_finishingLaw : returnClimb.rowMass finishingLaw.rows {0} 0 = 1 := by
  have hQ : finishingLaw = survivingLaw ∨ finishingLaw = finishingLaw := Or.inr rfl
  have hbound : ∀ m : ℕ, 1 - returnClimb.rowMass finishingLaw.rows {0} 0 ≤
      ENNReal.ofReal (9 / 8 * (3 / 4) ^ m) := fun m => by
    rw [rowMass_eq_extinctionVector]
    have h := one_sub_extinctionVector_le_meanMatrix_pow_smul (finishingLaw.toKilledRegion {0}) m 0
    rw [ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion] at h
    refine h.trans ?_
    have hle : (fun S => 1 - (returnClimb.killedRegion {0}).generatingMap finishingLaw.rows 0 S) ≤
        fun S => ENNReal.ofReal (9 / 8 * level S) := one_sub_generatingMap_killedRegion_le
    refine (NonnegKernel.smul_mono_right _ hle 0).trans ?_
    refine (taboo_pow_smul_ofReal_le hQ m _ (fun k => by positivity [level_pos k]) 0).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [zero_add, level, div_pow, one_pow]
    ring
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (9 / 8 * (3 / 4) ^ m)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)).const_mul (9 / 8))
    simpa using this
  have h0 : 1 - returnClimb.rowMass finishingLaw.rows {0} 0 = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  exact le_antisymm (rowMass_le_one finishingLaw {0} 0)
    (tsub_eq_zero_iff_le.1 h0)

/-! ### The open-block bit and the cells -/

theorem isPositiveLaw_survivingLaw : IsPositiveLaw survivingLaw := isPositiveLaw_rowLaw

theorem isPositiveLaw_finishingLaw : IsPositiveLaw finishingLaw := isPositiveLaw_rowLaw

theorem localRate_le_one {Q : returnClimb.ProperLaw} (hQ : Q = survivingLaw ∨ Q = finishingLaw)
    (R : ℕ) : returnClimb.localRate Q.rows R ≤ 1 :=
  (localRate_le hQ R).trans (by rw [ENNReal.ofReal_le_one]; norm_num)

/-- **`Q₂` finishes**: its row mass at `{R_0}` is one and its local rate is at most one. -/
theorem isFinishing_finishingLaw : returnClimb.IsFinishing finishingLaw.rows := by
  have hQ : finishingLaw = survivingLaw ∨ finishingLaw = finishingLaw := Or.inr rfl
  rw [isFinishing_iff_not_hasOpenBlock productive_returnClimb isPositiveLaw_finishingLaw
    (isIrreducible_meanMatrix hQ) (localRate_le_one hQ 0)
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩,
    hasOpenBlock_iff_exists_unfinishedMass_ne_zero (isIrreducible_meanMatrix hQ)
      (localRate_le_one hQ 0)]
  rintro ⟨R, hR, hne⟩
  rw [Set.mem_singleton_iff] at hR
  subst hR
  exact hne (by rw [unfinishedMass, rowMass_finishingLaw, tsub_self])

/-- **`Q₂` has no open block at `{R_0}`.** -/
theorem not_hasOpenBlock_finishingLaw : ¬ returnClimb.HasOpenBlock finishingLaw.rows {0} :=
  (isFinishing_iff_not_hasOpenBlock productive_returnClimb isPositiveLaw_finishingLaw
    (isIrreducible_meanMatrix (Or.inr rfl)) (localRate_le_one (Or.inr rfl) 0)
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩).1 isFinishing_finishingLaw

/-- **`Q₁` has an open block at `{R_0}`.** -/
theorem hasOpenBlock_survivingLaw : returnClimb.HasOpenBlock survivingLaw.rows {0} := by
  by_contra h
  exact not_isFinishing_survivingLaw ((isFinishing_iff_not_hasOpenBlock productive_returnClimb
    isPositiveLaw_survivingLaw (isIrreducible_meanMatrix (Or.inl rfl))
    (localRate_le_one (Or.inl rfl) 0) ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩).2 h)

/-- **`Q₁` is in cell 6**: global rate `3 > 1`, it does not finish, local rate at most one. -/
theorem isCell6_survivingLaw : returnClimb.IsCell6 survivingLaw.rows :=
  ⟨fun R => by rw [(rates_eq_three (Or.inl rfl) R).2.2.1]; norm_num, not_isFinishing_survivingLaw,
    localRate_le_one (Or.inl rfl)⟩

/-- **`Q₂` is in cell 5**: global rate `3 > 1`, and it finishes. -/
theorem isCell5_finishingLaw : returnClimb.IsCell5 finishingLaw.rows :=
  ⟨fun R => by rw [(rates_eq_three (Or.inr rfl) R).2.2.1]; norm_num, isFinishing_finishingLaw⟩

/-- **One mean matrix and one charge per node with unboundedly many references per production, two
open-block bits**: `Q₁` and `Q₂` are strictly positive on a productive skeleton with unboundedly
many references per production; they have the same irreducible mean matrix and, at the unit charge,
the same charge per node, so the same share scale along their families at every point and every
rule; the local rate is at most `19/25` and `ρ_1c`, the global rate and `ρ_∞` are `3`; `Q₁` has an
open block at `{R_0}` and is in cell 6, `Q₂` has none and is in cell 5. -/
theorem oneMeanMatrix_twoOpenBlockBits :
    returnClimb.Productive ∧ ¬ returnClimb.HasBoundedRefs ∧
      IsPositiveLaw survivingLaw ∧ IsPositiveLaw finishingLaw ∧
      returnClimb.meanMatrix finishingLaw.rows = returnClimb.meanMatrix survivingLaw.rows ∧
      returnClimb.chargePerNode returnClimb.unitCharge finishingLaw.rows =
        returnClimb.chargePerNode returnClimb.unitCharge survivingLaw.rows ∧
      (∀ (y : ℕ → ℝ≥0∞) (n : ℕ),
        returnClimb.shareScale (returnClimb.lawFamily returnClimb.unitCharge finishingLaw y) n =
          returnClimb.shareScale (returnClimb.lawFamily returnClimb.unitCharge survivingLaw y) n) ∧
      (returnClimb.meanMatrix survivingLaw.rows).IsIrreducible ∧
      (∀ R, returnClimb.localRate survivingLaw.rows R ≤ ENNReal.ofReal (19 / 25)) ∧
      (∀ R, returnClimb.boundedCollatzWielandt survivingLaw.rows R = 3 ∧
        returnClimb.globalRate survivingLaw.rows R = 3) ∧
      returnClimb.boundedSpectralRadius survivingLaw.rows = 3 ∧
      returnClimb.HasOpenBlock survivingLaw.rows {0} ∧
      ¬ returnClimb.HasOpenBlock finishingLaw.rows {0} ∧
      returnClimb.IsCell6 survivingLaw.rows ∧ returnClimb.IsCell5 finishingLaw.rows := by
  have hd : returnClimb.chargePerNode returnClimb.unitCharge finishingLaw.rows =
      returnClimb.chargePerNode returnClimb.unitCharge survivingLaw.rows := by
    rw [chargePerNode_unitCharge, chargePerNode_unitCharge]
  refine ⟨productive_returnClimb, not_hasBoundedRefs, isPositiveLaw_survivingLaw,
    isPositiveLaw_finishingLaw, meanMatrix_finishingLaw_eq, hd, fun y n => by
      rw [shareScale_lawFamily, shareScale_lawFamily, hd, meanMatrix_finishingLaw_eq],
    isIrreducible_meanMatrix (Or.inl rfl), localRate_le (Or.inl rfl), fun R =>
      ⟨(rates_eq_three (Or.inl rfl) R).1, (rates_eq_three (Or.inl rfl) R).2.2.1⟩,
    (rates_eq_three (Or.inl rfl) 0).2.2.2, hasOpenBlock_survivingLaw,
    not_hasOpenBlock_finishingLaw, isCell6_survivingLaw, isCell5_finishingLaw⟩

/-! ### Without returns: the chain -/

/-- The numbers of references of the productions of the climb without returns: `ε`,
`⟨R_{n+1}⟩^{3·4^n}`, `⟨R_{n+1}⟩^4`. -/
def chainLength (n : ℕ) : Fin 3 → ℕ := ![0, 3 * 4 ^ n, 4]

/-- **The climb without returns**: the chain `R_n → ε | ⟨R_{n+1}⟩^{3·4^n} | ⟨R_{n+1}⟩^4`. -/
abbrev unboundedChain : CountableSkeleton ℕ := chain (fun _ => Fin 3) chainLength

/-- The rows of `Q₁` without returns: `(5/8 − t_n/2, t_n/2, 3/8)`, where `t_n = 4^{−n}`. -/
def chainSurvivingRow (n : ℕ) : Fin 3 → ℝ := ![5 / 8 - level n / 2, level n / 2, 3 / 8]

/-- The rows of `Q₂` without returns: `(1 − a_n − t_n/8, a_n, t_n/8)`, where `t_n = 4^{−n}` and
`a_n = t_n − t_n²/6`. -/
def chainFinishingRow (n : ℕ) : Fin 3 → ℝ :=
  ![1 - largeShare n - level n / 8, largeShare n, level n / 8]

theorem chainSurvivingRow_pos (n : ℕ) (p : Fin 3) : 0 < chainSurvivingRow n p := by
  have h1 := level_pos n
  have h2 := level_le_one n
  fin_cases p <;> simp only [chainSurvivingRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val] <;> linarith

theorem chainFinishingRow_pos (n : ℕ) (p : Fin 3) : 0 < chainFinishingRow n p := by
  have h1 := level_pos n
  have h2 := level_le_one n
  fin_cases p <;> simp only [chainFinishingRow, largeShare, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] <;> nlinarith [mul_pos h1 h1]

/-- **The stop probability is at least `1/24`** at every rule under `Q₁` and `Q₂` without returns.
-/
theorem one_div_twentyFour_le_chainRow (n : ℕ) :
    1 / 24 ≤ chainSurvivingRow n 0 ∧ 1 / 24 ≤ chainFinishingRow n 0 := by
  have h1 := level_pos n
  have h2 := level_le_one n
  simp only [chainSurvivingRow, chainFinishingRow, largeShare, Matrix.cons_val_zero]
  constructor <;> nlinarith

/-- The law on the climb without returns whose rows are the given positive real rows summing to one.
-/
def chainRowLaw (r : ℕ → Fin 3 → ℝ) (hr : ∀ n p, 0 < r n p) (h1 : ∀ n, ∑ p, r n p = 1) :
    unboundedChain.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (r n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hr n p).le, h1 n, ENNReal.ofReal_one])

/-- **The law `Q₁` without returns**: on the climb without returns, with the rows
`chainSurvivingRow`. -/
def chainSurvivingLaw : unboundedChain.ProperLaw :=
  chainRowLaw chainSurvivingRow chainSurvivingRow_pos fun n => by
    simp only [Fin.sum_univ_three, chainSurvivingRow, Matrix.cons_val]; ring

/-- **The law `Q₂` without returns**: on the climb without returns, with the rows
`chainFinishingRow`. -/
def chainFinishingLaw : unboundedChain.ProperLaw :=
  chainRowLaw chainFinishingRow chainFinishingRow_pos fun n => by
    simp only [Fin.sum_univ_three, chainFinishingRow, Matrix.cons_val]; ring

theorem isPositiveLaw_chainRowLaw {r : ℕ → Fin 3 → ℝ} {hr : ∀ n p, 0 < r n p}
    {h1 : ∀ n, ∑ p, r n p = 1} : IsPositiveLaw (chainRowLaw r hr h1) := fun n p => by
  change 0 < ENNReal.ofReal (r n p)
  exact ENNReal.ofReal_pos.mpr (hr n p)

/-- **The mean is `3`** at every rule for the law on the climb without returns with positive rows
`r` when `r_1·3·4^n + r_2·4 = 3` at every `n`. -/
theorem chainMean_chainRowLaw {r : ℕ → Fin 3 → ℝ} {hr : ∀ n p, 0 < r n p}
    {h1 : ∀ n, ∑ p, r n p = 1} (hm : ∀ n, r n 1 * (3 * 4 ^ n) + r n 2 * 4 = 3) (n : ℕ) :
    chainMean chainLength (chainRowLaw r hr h1).rows n = 3 := by
  have hp := fun p => (hr n p).le
  rw [chainMean, tsum_fintype, Fin.sum_univ_three]
  change ENNReal.ofReal (r n 0) * ((chainLength n 0 : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (r n 1) * ((chainLength n 1 : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (r n 2) * ((chainLength n 2 : ℕ) : ℝ≥0∞) = 3
  simp only [chainLength, Matrix.cons_val, Nat.cast_zero, mul_zero, zero_add]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hp 1),
    ← ENNReal.ofReal_mul (hp 2), ← ENNReal.ofReal_add (by positivity [hp 1])
      (by positivity [hp 2])]
  push_cast
  rw [hm n]
  simp

theorem chainMean_chainSurvivingLaw (n : ℕ) :
    chainMean chainLength chainSurvivingLaw.rows n = 3 :=
  chainMean_chainRowLaw (fun n => by
    simp only [chainSurvivingRow, Matrix.cons_val]
    linear_combination (3 / 2) * level_mul_four_pow n) n

theorem chainMean_chainFinishingLaw (n : ℕ) :
    chainMean chainLength chainFinishingLaw.rows n = 3 :=
  chainMean_chainRowLaw (fun n => by
    simp only [chainFinishingRow, largeShare, Matrix.cons_val]
    linear_combination (3 * (1 - level n / 6)) * level_mul_four_pow n) n

/-- **One mean matrix on the climb without returns**: `M(R_n, R_{n+1}) = 3` under the laws `Q₁` and
`Q₂` (`chainMean_chainSurvivingLaw`, `chainMean_chainFinishingLaw`). -/
theorem meanMatrix_chainFinishingLaw_eq :
    unboundedChain.meanMatrix chainFinishingLaw.rows =
      unboundedChain.meanMatrix chainSurvivingLaw.rows := by
  funext n S
  rw [chain_meanMatrix_apply, chain_meanMatrix_apply, chainMean_chainSurvivingLaw,
    chainMean_chainFinishingLaw]

/-- **The bounded Perron vector `v^pf ≡ 1`, `ρ_pf = 3`**, of a law on the climb without returns with
mean `3` at every rule. -/
def chainPerronVector {Q : unboundedChain.ProperLaw}
    (hQ : ∀ n, chainMean chainLength Q.rows n = 3) :
    (unboundedChain.meanMatrix Q.rows).BoundedPerronVector where
  radius := 3
  vec := fun _ => 1
  eq := funext fun n => by rw [chain_meanMatrix_smul_apply, hQ, Pi.smul_apply, smul_eq_mul]
  lower := ⟨1, one_pos, fun _ => le_rfl⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **The global rate is `3`** at every rule under every law on the climb without returns with mean
`3` at every rule, and `ρ_∞ = 3`. -/
theorem globalRate_unboundedChain {Q : unboundedChain.ProperLaw}
    (hQ : ∀ n, chainMean chainLength Q.rows n = 3) (R : ℕ) :
    unboundedChain.globalRate Q.rows R = 3 ∧ unboundedChain.boundedSpectralRadius Q.rows = 3 :=
  ⟨(chainPerronVector hQ).rowGrowthRate_eq R, (chainPerronVector hQ).boundedSpectralRadius_eq⟩

/-- **A finishing floor** for a law on the climb without returns with positive rows and stop
probability at least `1/24` at every rule: at height one the mass is the stop probability. -/
theorem hasFinishingFloor_chainRowLaw {r : ℕ → Fin 3 → ℝ} {hr : ∀ n p, 0 < r n p}
    {h1 : ∀ n, ∑ p, r n p = 1} (hstop : ∀ n, 1 / 24 ≤ r n 0) :
    unboundedChain.HasFinishingFloor (chainRowLaw r hr h1).rows := by
  refine ⟨1, ENNReal.ofReal (1 / 24), by simp, fun n => ?_⟩
  rw [heightMass_eq_iterate, Function.iterate_one, chain_generatingMap_apply, tsum_fintype,
    Fin.sum_univ_three]
  simp only [Pi.zero_apply, chainLength, Matrix.cons_val, pow_zero, mul_one]
  rw [zero_pow (by positivity), zero_pow (by norm_num), mul_zero, mul_zero, add_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal (hstop n)

/-- **The number of references per production of the climb without returns is unbounded.** -/
theorem not_hasBoundedRefs_unboundedChain : ¬ unboundedChain.HasBoundedRefs := by
  rintro ⟨bd, hbd⟩
  have h := hbd bd 1
  simp only [refCount, Finsupp.degree_single, chainLength, Matrix.cons_val] at h
  have : bd < 4 ^ bd := Nat.lt_pow_self (by norm_num)
  omega

/-- **The second moment of the number of references is unbounded** for a law with positive rows on
the climb without returns when the production with many references has probability at least
`4^{−n}/2` at every `R_n`: `Σ_p Q(p|R_n)|p|² ≥ (9/2)·4^n`. -/
theorem not_hasBoundedRefCountSecondMoment_chainRowLaw {r : ℕ → Fin 3 → ℝ} {hr : ∀ n p, 0 < r n p}
    {h1 : ∀ n, ∑ p, r n p = 1} (hbig : ∀ n, level n / 2 ≤ r n 1) :
    ¬ unboundedChain.HasBoundedRefCountSecondMoment (chainRowLaw r hr h1).rows := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (c : ℝ) < 4 ^ n := pow_unbounded_of_one_lt _ (by norm_num)
  have h := (ENNReal.le_tsum (f := fun p => (chainRowLaw r hr h1).rows n p *
    (unboundedChain.refCount p : ℝ≥0∞) ^ 2) (1 : Fin 3)).trans (hc n)
  change ENNReal.ofReal (r n 1) * ((Finsupp.single (n + 1) (chainLength n 1)).degree : ℝ≥0∞) ^ 2
    ≤ c at h
  simp only [Finsupp.degree_single, chainLength, Matrix.cons_val] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (hr n 1).le, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff c.coe_nonneg] at h
  push_cast at h
  have hl := level_mul_four_pow n
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have : r n 1 * (3 * 4 ^ n) ^ 2 ≥ 9 / 2 * 4 ^ n := by
    have := hbig n
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (3 * 4 ^ n) ^ 2)]
  linarith

/-- **On the climb without returns the law `Q₁` does not finish**: `9/10` is a supersolution of its
tree system. -/
theorem not_isFinishing_chainSurvivingLaw :
    ¬ unboundedChain.IsFinishing chainSurvivingLaw.rows := by
  have hsup : unboundedChain.generatingMap chainSurvivingLaw.rows
      (fun _ => ENNReal.ofReal (9 / 10)) ≤ fun _ => ENNReal.ofReal (9 / 10) := fun n => by
    have hp := fun p => (chainSurvivingRow_pos n p).le
    have hx : (0 : ℝ) ≤ 9 / 10 := by norm_num
    rw [chain_generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
    change ENNReal.ofReal (chainSurvivingRow n 0) * _ + ENNReal.ofReal (chainSurvivingRow n 1) * _ +
      ENNReal.ofReal (chainSurvivingRow n 2) * _ ≤ _
    simp only [chainLength, Matrix.cons_val, pow_zero, mul_one]
    rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul (hp 1),
      ← ENNReal.ofReal_mul (hp 2), ← ENNReal.ofReal_add (hp 0) (by positivity [hp 1]),
      ← ENNReal.ofReal_add (by positivity [hp 0, hp 1]) (by positivity [hp 2])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK : ((9 : ℝ) / 10) ^ (3 * 4 ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hl := level_pos n
    simp only [chainSurvivingRow, Matrix.cons_val]
    nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ level n / 2)]
  intro h
  have h0 := extinctionVector_le_of_generatingMap_le hsup 0
  rw [show unboundedChain.extinctionVector chainSurvivingLaw.rows 0 = 1 from congrFun h 0] at h0
  have : ENNReal.ofReal (9 / 10) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  exact absurd h0 (not_le.mpr this)

/-- **On the climb without returns the law `Q₂` finishes**: a node at `R_n` has a child with
probability at most `(9/8)·4^{−n}` and `M(R_n, R_{n+1}) = 3`, so the mass that does not finish from
`R_n` is at most `(9/8)·4^{−n}·(3/4)^m` for every `m`. -/
theorem isFinishing_chainFinishingLaw : unboundedChain.IsFinishing chainFinishingLaw.rows := by
  funext n
  have hchild : ∀ k, 1 - unboundedChain.generatingMap chainFinishingLaw.rows 0 k ≤
      ENNReal.ofReal (9 / 8 * level k) := fun k => by
    have hp := fun p => (chainFinishingRow_pos k p).le
    rw [chain_generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
    change 1 - (ENNReal.ofReal (chainFinishingRow k 0) * _ +
      ENNReal.ofReal (chainFinishingRow k 1) * _ + ENNReal.ofReal (chainFinishingRow k 2) * _) ≤ _
    simp only [chainLength, Matrix.cons_val, Pi.zero_apply, pow_zero, mul_one]
    rw [zero_pow (by positivity), zero_pow (by norm_num), mul_zero, mul_zero, add_zero, add_zero]
    have hsum : ENNReal.ofReal (chainFinishingRow k 0) +
        ENNReal.ofReal (chainFinishingRow k 1 + chainFinishingRow k 2) = 1 := by
      rw [← ENNReal.ofReal_add (hp 0) (by positivity [hp 1, hp 2]), ← ENNReal.ofReal_one]
      congr 1
      simp only [chainFinishingRow, Matrix.cons_val]; ring
    rw [← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [chainFinishingRow, largeShare, Matrix.cons_val]
    nlinarith [mul_pos (level_pos k) (level_pos k)]
  have hbound : ∀ m : ℕ, 1 - unboundedChain.extinctionVector chainFinishingLaw.rows n ≤
      ENNReal.ofReal (9 / 8 * level n * (3 / 4) ^ m) := fun m => by
    refine (one_sub_extinctionVector_le_meanMatrix_pow_smul chainFinishingLaw m n).trans ?_
    rw [chain_meanMatrix_pow_smul_apply]
    simp only [chainMean_chainFinishingLaw, Finset.prod_const, Finset.card_range]
    refine (mul_le_mul' le_rfl (hchild (n + m))).trans (le_of_eq ?_)
    rw [show (3 : ℝ≥0∞) ^ m = ENNReal.ofReal (3 ^ m) by simp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [level, div_pow, one_pow, pow_add]
    field_simp
  have hlim : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (9 / 8 * level n * (3 / 4) ^ m))
      Filter.atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)).const_mul (9 / 8 * level n))
    simpa using this
  have h0 : 1 - unboundedChain.extinctionVector chainFinishingLaw.rows n = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  exact le_antisymm (extinctionVector_le_one chainFinishingLaw n) (tsub_eq_zero_iff_le.1 h0)

/-- **On the climb without returns the mean matrix does not decide finishing**: the laws `Q₁` and
`Q₂` are strictly positive with one mean matrix, `M(R_n, R_{n+1}) = 3`; the bounded Perron vector
`1` has eigenvalue `3`, the global rate is `3`; `Q₂` has a finishing floor (`1/24` at height one, by
`one_div_twentyFour_le_chainRow`) but neither boundedly many references per production nor a bounded
second moment of the number of references, and it finishes, while `Q₁` does not. -/
theorem withoutReturns_needs_secondMoment :
    IsPositiveLaw chainSurvivingLaw ∧ IsPositiveLaw chainFinishingLaw ∧
      unboundedChain.meanMatrix chainFinishingLaw.rows =
        unboundedChain.meanMatrix chainSurvivingLaw.rows ∧
      (∃ P : (unboundedChain.meanMatrix chainFinishingLaw.rows).BoundedPerronVector,
        P.radius = 3 ∧ P.vec = fun _ => 1) ∧
      (∀ R, unboundedChain.globalRate chainFinishingLaw.rows R = 3) ∧
      unboundedChain.HasFinishingFloor chainFinishingLaw.rows ∧
      ¬ unboundedChain.HasBoundedRefs ∧
      ¬ unboundedChain.HasBoundedRefCountSecondMoment chainFinishingLaw.rows ∧
      unboundedChain.IsFinishing chainFinishingLaw.rows ∧
      ¬ unboundedChain.IsFinishing chainSurvivingLaw.rows :=
  ⟨isPositiveLaw_chainRowLaw, isPositiveLaw_chainRowLaw, meanMatrix_chainFinishingLaw_eq,
    ⟨chainPerronVector chainMean_chainFinishingLaw, rfl, rfl⟩,
    fun R => (globalRate_unboundedChain chainMean_chainFinishingLaw R).1,
    hasFinishingFloor_chainRowLaw fun n => (one_div_twentyFour_le_chainRow n).2,
    not_hasBoundedRefs_unboundedChain,
    not_hasBoundedRefCountSecondMoment_chainRowLaw fun n => by
      simp only [chainFinishingRow, largeShare, Matrix.cons_val]
      nlinarith [level_pos n, level_le_one n],
    isFinishing_chainFinishingLaw, not_isFinishing_chainSurvivingLaw⟩

end UnboundedRefsWitness

end CountableSkeleton

end PricedGrammars
