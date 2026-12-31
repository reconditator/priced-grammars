/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.QuadraticIncrement
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.RuleConstantChargePerNode
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness

/-!
# One mean matrix and one charge per node above local rate one: the open-block bit differs

A core rule `C` and a climb `R_n` (`n ≥ 1`) with the productions `C → ⟨C⟩⟨C⟩ | ⟨C⟩⟨R_1⟩ | c` and
`R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨C⟩⟨C⟩ | ⟨C⟩ | a`, `e_n = 2^{−(n+3)}`. Both laws give `C`
the row `(3/5, 1/20, 7/20)`; at `R_n` the first law has the rows
`TwoFatesClimbWitness.finishingRow` and the second the rows `TwoFatesClimbWitness.survivingRow` of
the two-fates climb (its productions with `⟨R_0⟩` read as `⟨C⟩`). Both are strictly positive, have
the mean matrix `M(C, C) = 5/4`, `M(C, R_1) = 1/20`, `M(R_n, R_{n+1}) = 1 − 2e_n`,
`M(R_n, C) = e_n`, irreducible with at most two references per production, and the same charge per
node at every rule-constant charge (`1` at the unit charge); the local rate is at least `5/4` at
every rule. Yet the open-block bit at `{C}` differs:
under the first law the climb killed at `C` finishes, so every block at `C` is finite; under the
second it is infinite with positive probability while its core-rule leaves have finite mean, so
some block at `C` is infinite with finitely many core-rule leaves.

## Main definitions

* `CountableSkeleton.TwoFatesCoreClimbWitness.coreClimb` — the skeleton, rules `ℕ` (`0` is `C`),
  productions `Fin 3` at `C` and `Fin 5` on the climb.
* `CountableSkeleton.TwoFatesCoreClimbWitness.coreRow`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.coreClimbLaw` — the core row and the law built from
  climbing rows.
* `CountableSkeleton.TwoFatesCoreClimbWitness.finishingRowLaw`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.survivingRowLaw` — the two laws.

## Main results

* `CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_survivingRowLaw_eq` — one mean matrix;
  `CountableSkeleton.TwoFatesCoreClimbWitness.chargePerNode_finishingRowLaw_eq` — one charge per
  node at every rule-constant charge.
* `CountableSkeleton.TwoFatesCoreClimbWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.refsBoundedBy_two` — irreducible, at most two
  references per production.
* `CountableSkeleton.TwoFatesCoreClimbWitness.le_localRate`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.isCell7` — under both laws the local rate is at least
  `5/4` at every rule: both are in cell 7.
* `CountableSkeleton.TwoFatesCoreClimbWitness.rowMass_finishingRowLaw`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.not_hasOpenBlock_finishingRowLaw` — under the first
  law `rm_{{C}}(C) = 1` and there is no open block at `{C}`.
* `CountableSkeleton.TwoFatesCoreClimbWitness.rowMass_survivingRowLaw_le`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.hasOpenBlock_survivingRowLaw` — under the second law
  `rm_{{C}}(C) ≤ 309/320` and there is an open block at `{C}`.
* `CountableSkeleton.TwoFatesCoreClimbWitness.oneMeanMatrix_oneChargePerNode_openBlock` — the facts
  above together.

## Modeling decisions

* The productions depend on the rule (three at `C`, five on the climb); the law is assembled rule
  by rule by `PMF.ofFintype` from real rows read through `ENNReal.ofReal`.
* The block facts are read on the killed region at `{C}`: its finishing probabilities equal the row
  mass (`CountableSkeleton.rowMass_eq_extinctionVector`); the first law's is one by the quadratic
  increment criterion `eq_zero_of_add_mul_sq_le_of_le`, the second law's is bounded by a
  supersolution. Finitely many core-rule leaves follow from the finite potential of the killed
  mean matrix (`CountableSkeleton.infiniteLeafUnfinishedMass_eq_zero`).

## Scope

A witness: one grammar with infinitely many rules, at two laws. The open-block bit is stated at
`{C}` only. Strong and non-strong local survival (the cells 7s and 7n) are not stated here;
`PricedGrammars.Witness.CountableTwoFatesCoreClimbCellsWitness` states them. The row mass under the
second law is bounded, not computed.

## Tags

witness, countable skeleton, core rule, open block, killed region, mean matrix, local rate
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesCoreClimbWitness

open TwoFatesClimbWitness

/-- **The core rule and the climb**: rule `0` is the core rule `C` with the productions
`⟨C⟩⟨C⟩`, `⟨C⟩⟨R_1⟩`, `c`; rule `n ≥ 1` is `R_n` with the productions `⟨R_{n+1}⟩⟨R_{n+1}⟩`,
`⟨R_{n+1}⟩`, `⟨C⟩⟨C⟩`, `⟨C⟩`, `a`. -/
abbrev coreClimb : CountableSkeleton ℕ where
  Production n := match n with
    | 0 => Fin 3
    | _ + 1 => Fin 5
  countable n := match n with
    | 0 => inferInstanceAs (Countable (Fin 3))
    | _ + 1 => inferInstanceAs (Countable (Fin 5))
  nonempty n := match n with
    | 0 => inferInstanceAs (Nonempty (Fin 3))
    | _ + 1 => inferInstanceAs (Nonempty (Fin 5))
  mult n := match n with
    | 0 => ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, 0]
    | k + 1 => ![Finsupp.single (k + 2) 2, Finsupp.single (k + 2) 1, Finsupp.single 0 2,
        Finsupp.single 0 1, 0]

/-- The row of the core rule: `(3/5, 1/20, 7/20)`. -/
def coreRow : Fin 3 → ℝ := ![3 / 5, 1 / 20, 7 / 20]

theorem coreRow_pos (p : Fin 3) : 0 < coreRow p := by
  fin_cases p <;> norm_num [coreRow]

theorem sum_coreRow : ∑ p, coreRow p = 1 := by
  rw [Fin.sum_univ_three]
  change (3 / 5 : ℝ) + 1 / 20 + 7 / 20 = 1
  norm_num

/-- The law on the core climb with the core row at `C` and the given positive rows summing to one at
the climbing rules. -/
def coreClimbLaw (r : ℕ → Fin 5 → ℝ) (hr : ∀ n p, 0 < r n p) (h1 : ∀ n, ∑ p, r n p = 1) :
    coreClimb.ProperLaw where
  productionLaw n := match n with
    | 0 => PMF.ofFintype (fun p : Fin 3 => ENNReal.ofReal (coreRow p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (coreRow_pos p).le, sum_coreRow,
          ENNReal.ofReal_one])
    | k + 1 => PMF.ofFintype (fun p : Fin 5 => ENNReal.ofReal (r (k + 1) p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hr (k + 1) p).le, h1 (k + 1),
          ENNReal.ofReal_one])

variable {r : ℕ → Fin 5 → ℝ} {hr : ∀ n p, 0 < r n p} {h1 : ∀ n, ∑ p, r n p = 1}

theorem rows_zero (p : Fin 3) : (coreClimbLaw r hr h1).rows 0 p = ENNReal.ofReal (coreRow p) :=
  rfl

theorem rows_succ (k : ℕ) (p : Fin 5) :
    (coreClimbLaw r hr h1).rows (k + 1) p = ENNReal.ofReal (r (k + 1) p) := rfl

theorem isPositiveLaw_coreClimbLaw : IsPositiveLaw (coreClimbLaw r hr h1) := by
  intro n p
  cases n with
  | zero => exact ENNReal.ofReal_pos.2 (coreRow_pos p)
  | succ k => exact ENNReal.ofReal_pos.2 (hr (k + 1) p)

/-! ### The mean matrix -/

theorem meanMatrix_zero_apply (S : ℕ) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows 0 S =
      ENNReal.ofReal (3 / 5) * (Finsupp.single 0 2 S : ℕ) +
        ENNReal.ofReal (1 / 20) * (Finsupp.single 0 1 S + Finsupp.single 1 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (coreRow p) *
    (((![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, 0] : Fin 3 → ℕ →₀ ℕ)
      p S : ℕ) : ℝ≥0∞) = _
  rw [Fin.sum_univ_three]
  simp [coreRow]

theorem meanMatrix_zero_zero :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows 0 0 = ENNReal.ofReal (5 / 4) := by
  rw [meanMatrix_zero_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, if_false, add_zero,
    Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem meanMatrix_zero_one :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows 0 1 = ENNReal.ofReal (1 / 20) := by
  rw [meanMatrix_zero_apply]
  simp

theorem meanMatrix_zero_of {S : ℕ} (h0 : S ≠ 0) (h1' : S ≠ 1) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows 0 S = 0 := by
  rw [meanMatrix_zero_apply]
  simp [Ne.symm h0, Ne.symm h1']

theorem meanMatrix_succ_apply (k S : ℕ) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows (k + 1) S =
      ENNReal.ofReal (r (k + 1) 0) * (Finsupp.single (k + 2) 2 S : ℕ) +
        ENNReal.ofReal (r (k + 1) 1) * (Finsupp.single (k + 2) 1 S : ℕ) +
        ENNReal.ofReal (r (k + 1) 2) * (Finsupp.single 0 2 S : ℕ) +
        ENNReal.ofReal (r (k + 1) 3) * (Finsupp.single 0 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 5, ENNReal.ofReal (r (k + 1) p) *
    (((![Finsupp.single (k + 2) 2, Finsupp.single (k + 2) 1, Finsupp.single 0 2,
      Finsupp.single 0 1, 0] : Fin 5 → ℕ →₀ ℕ) p S : ℕ) : ℝ≥0∞) = _
  rw [Fin.sum_univ_five]
  simp

theorem meanMatrix_succ_succ (k : ℕ) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows (k + 1) (k + 2) =
      ENNReal.ofReal (2 * r (k + 1) 0 + r (k + 1) 1) := by
  have hne : (0 : ℕ) ≠ k + 2 := by omega
  rw [meanMatrix_succ_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, add_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [ENNReal.ofReal_add (by linarith [hr (k + 1) 0]) (hr (k + 1) 1).le,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]

theorem meanMatrix_succ_zero (k : ℕ) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows (k + 1) 0 =
      ENNReal.ofReal (2 * r (k + 1) 2 + r (k + 1) 3) := by
  have hne : k + 2 ≠ 0 := by omega
  rw [meanMatrix_succ_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, zero_add, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [ENNReal.ofReal_add (by linarith [hr (k + 1) 2]) (hr (k + 1) 3).le,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]

theorem meanMatrix_succ_of {k S : ℕ} (h2 : S ≠ k + 2) (h0 : S ≠ 0) :
    coreClimb.meanMatrix (coreClimbLaw r hr h1).rows (k + 1) S = 0 := by
  rw [meanMatrix_succ_apply]
  simp [Ne.symm h2, Ne.symm h0]

/-- **The first law** on the core climb: the core row `coreRow` at `C` and the rows
`TwoFatesClimbWitness.finishingRow` on the climb. -/
def finishingRowLaw : coreClimb.ProperLaw :=
  coreClimbLaw finishingRow finishingRow_pos sum_finishingRow

/-- **The second law** on the core climb: the core row `coreRow` at `C` and the rows
`TwoFatesClimbWitness.survivingRow` on the climb. -/
def survivingRowLaw : coreClimb.ProperLaw :=
  coreClimbLaw survivingRow survivingRow_pos sum_survivingRow

/-- **One mean matrix**: the first law and the second law have the same mean matrix,
`M(C, C) = 5/4`, `M(C, R_1) = 1/20`, `M(R_n, R_{n+1}) = 1 − 2e_n`, `M(R_n, C) = e_n` with
`e_n = 2^{−(n+3)}`, and `0` elsewhere (by
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_zero_zero`,
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_zero_one`,
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_zero_of`,
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_succ_succ_eq`,
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_succ_zero_eq` and
`CountableSkeleton.TwoFatesCoreClimbWitness.meanMatrix_succ_of`). Here the grammar is the core
climb. -/
theorem meanMatrix_survivingRowLaw_eq :
    coreClimb.meanMatrix survivingRowLaw.rows = coreClimb.meanMatrix finishingRowLaw.rows := by
  funext n S
  cases n with
  | zero => rw [survivingRowLaw, finishingRowLaw, meanMatrix_zero_apply, meanMatrix_zero_apply]
  | succ k =>
    by_cases hs : S = k + 2
    · subst hs
      rw [survivingRowLaw, finishingRowLaw, meanMatrix_succ_succ, meanMatrix_succ_succ]
      congr 1
      rw [finishingRow_zero, finishingRow_one, survivingRow_zero, survivingRow_one]
      ring
    by_cases h0 : S = 0
    · subst h0
      rw [survivingRowLaw, finishingRowLaw, meanMatrix_succ_zero, meanMatrix_succ_zero]
      congr 1
      rw [finishingRow_two, finishingRow_three, survivingRow_two, survivingRow_three]
      ring
    rw [survivingRowLaw, finishingRowLaw, meanMatrix_succ_of hs h0, meanMatrix_succ_of hs h0]

theorem meanMatrix_succ_succ_eq (k : ℕ) :
    coreClimb.meanMatrix finishingRowLaw.rows (k + 1) (k + 2) =
      ENNReal.ofReal (1 - 2 * returnMass (k + 1)) := by
  rw [finishingRowLaw, meanMatrix_succ_succ, finishingRow_zero, finishingRow_one]
  congr 1
  ring

theorem meanMatrix_succ_zero_eq (k : ℕ) :
    coreClimb.meanMatrix finishingRowLaw.rows (k + 1) 0 = ENNReal.ofReal (returnMass (k + 1)) := by
  rw [finishingRowLaw, meanMatrix_succ_zero, finishingRow_two, finishingRow_three]
  congr 1
  ring

/-- **One charge per node at every rule-constant charge**: the first law and the second law have the
same charge per node at every charge that takes one value on the productions of each rule; at the
unit charge it is `1` (`CountableSkeleton.chargePerNode_unitCharge`). Here the grammar is the core
climb. -/
theorem chargePerNode_finishingRowLaw_eq {γ : ∀ R, coreClimb.Production R → ℝ≥0}
    (hγ : ∀ R (p q : coreClimb.Production R), γ R p = γ R q) :
    coreClimb.chargePerNode γ finishingRowLaw.rows =
      coreClimb.chargePerNode γ survivingRowLaw.rows :=
  chargePerNode_eq_chargePerNode_of_ruleConstant finishingRowLaw survivingRowLaw hγ

/-! ### Irreducibility, references per production, the local rate -/

theorem refs_zero (n : ℕ) : coreClimb.Refs n 0 := by
  cases n with
  | zero => exact ⟨(0 : Fin 3), by simp⟩
  | succ k => exact ⟨(3 : Fin 5), by simp⟩

theorem reach_zero (S : ℕ) : coreClimb.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ?_
    cases k with
    | zero => exact ⟨(1 : Fin 3), by simp⟩
    | succ j => exact ⟨(1 : Fin 5), by simp⟩

/-- **The mean matrix of the first law on the core climb is irreducible**: every rule references
`C`, which reaches every rule. -/
theorem isIrreducible_meanMatrix : (coreClimb.meanMatrix finishingRowLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_coreClimbLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-- **At most two references per production** of the core climb. -/
theorem refsBoundedBy_two : coreClimb.RefsBoundedBy 2 := by
  intro n p
  cases n with
  | zero =>
    change (((![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, 0] :
      Fin 3 → ℕ →₀ ℕ) p).degree) ≤ 2
    fin_cases p <;> simp [map_add]
  | succ k =>
    change (((![Finsupp.single (k + 2) 2, Finsupp.single (k + 2) 1, Finsupp.single 0 2,
      Finsupp.single 0 1, 0] : Fin 5 → ℕ →₀ ℕ) p).degree) ≤ 2
    fin_cases p <;> simp

/-- **The local rate is at least `5/4`** at every rule of the core climb for all rows `Q` with the
mean matrix of the first law, hence under both laws: `M(C, C) = 5/4`. -/
theorem le_localRate (Q : ∀ R, coreClimb.Production R → ℝ≥0∞)
    (hM : coreClimb.meanMatrix Q = coreClimb.meanMatrix finishingRowLaw.rows) (R : ℕ) :
    ENNReal.ofReal (5 / 4) ≤ coreClimb.localRate Q R := by
  rw [localRate_eq, hM, isIrreducible_meanMatrix.convergenceNorm_eq R 0]
  have h := NonnegKernel.pow_apply_self_rpow_le_convergenceNorm
    (coreClimb.meanMatrix finishingRowLaw.rows) 0 one_ne_zero
  rwa [pow_one, Nat.cast_one, div_one, ENNReal.rpow_one, finishingRowLaw,
    meanMatrix_zero_zero] at h

/-- **All rows `Q` with the mean matrix of the first law on the core climb are in cell 7**, hence
both laws are: the local rate exceeds one at every rule. -/
theorem isCell7 (Q : ∀ R, coreClimb.Production R → ℝ≥0∞)
    (hM : coreClimb.meanMatrix Q = coreClimb.meanMatrix finishingRowLaw.rows) :
    coreClimb.IsCell7 Q := by
  have h : (1 : ℝ≥0∞) < ENNReal.ofReal (5 / 4) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact fun R => h.trans_le (le_localRate Q hM R)

/-! ### The climb killed at `C` -/

theorem killedMult_zero (p : Fin 3) :
    (coreClimb.killedRegion {0}).mult 0 p = (![0, Finsupp.single 1 1, 0] : Fin 3 → ℕ →₀ ℕ) p := by
  fin_cases p <;> ext S <;> simp [Finsupp.filter_apply, Finsupp.single_apply]

theorem killedMult_succ (k : ℕ) (p : Fin 5) :
    (coreClimb.killedRegion {0}).mult (k + 1) p =
      (![Finsupp.single (k + 2) 2, Finsupp.single (k + 2) 1, 0, 0, 0] : Fin 5 → ℕ →₀ ℕ) p := by
  fin_cases p <;> ext S <;> simp [Finsupp.filter_apply, Finsupp.single_apply]

/-- The tree system of the killed region at `C`: `T(x)(C) = 3/5 + x(R_1)/20 + 7/20`. Here, on the
core climb, the law has the core row at `C` and positive rows summing to one on the climb. -/
theorem killed_generatingMap_zero (x : ℕ → ℝ≥0∞) :
    (coreClimb.killedRegion {0}).generatingMap (coreClimbLaw r hr h1).rows x 0 =
      ENNReal.ofReal (3 / 5) + ENNReal.ofReal (1 / 20) * x 1 + ENNReal.ofReal (7 / 20) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (coreRow p) *
    ((coreClimb.killedRegion {0}).mult 0 p).prod (fun S k => x S ^ k) = _
  rw [Fin.sum_univ_three, killedMult_zero, killedMult_zero, killedMult_zero]
  simp [coreRow, Finsupp.prod_single_index]

/-- The tree system of the killed region at `R_{k+1}`: the references to `C` are cut, so
`T(x)(R_{k+1}) = r_0·x(R_{k+2})² + r_1·x(R_{k+2}) + r_2 + r_3 + r_4` with `r` the row there. Here,
on the core climb, the law has the core row at `C` and positive rows summing to one on the climb. -/
theorem killed_generatingMap_succ (x : ℕ → ℝ≥0∞) (k : ℕ) :
    (coreClimb.killedRegion {0}).generatingMap (coreClimbLaw r hr h1).rows x (k + 1) =
      ENNReal.ofReal (r (k + 1) 0) * x (k + 2) ^ 2 + ENNReal.ofReal (r (k + 1) 1) * x (k + 2) +
        ENNReal.ofReal (r (k + 1) 2) + ENNReal.ofReal (r (k + 1) 3) +
        ENNReal.ofReal (r (k + 1) 4) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 5, ENNReal.ofReal (r (k + 1) p) *
    ((coreClimb.killedRegion {0}).mult (k + 1) p).prod (fun S k => x S ^ k) = _
  rw [Fin.sum_univ_five, killedMult_succ, killedMult_succ, killedMult_succ, killedMult_succ,
    killedMult_succ]
  simp [Finsupp.prod_single_index]

/-- **Under the first law the climb killed at `C` finishes**, so the blocks at `C` are proper:
`rm_{{C}}(C) = 1`. At the climbing rules `u = 1 − q`, with `q` the finishing probability of the
killed climb, grows by at least `u²/3` per level. Here the grammar is the core climb. -/
theorem rowMass_finishingRowLaw : coreClimb.rowMass finishingRowLaw.rows {0} 0 = 1 := by
  rw [rowMass_eq_extinctionVector]
  set q := (coreClimb.killedRegion {0}).extinctionVector finishingRowLaw.rows with hq
  have hle : ∀ n, q n ≤ 1 := fun n => extinctionVector_le_one (finishingRowLaw.toKilledRegion {0}) n
  have hne : ∀ n, q n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hle n)
  have hfix := generatingMap_extinctionVector (G := coreClimb.killedRegion {0})
    finishingRowLaw.rows
  rw [← hq] at hfix
  set a : ℕ → ℝ := fun n => (q n).toReal with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have ha1 : ∀ n, a n ≤ 1 := fun n =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle n)
  have hqa : ∀ n, q n = ENNReal.ofReal (a n) := fun n => (ENNReal.ofReal_toReal (hne n)).symm
  have hclimb : ∀ k, a (k + 1) = finishingRow (k + 1) 0 * a (k + 2) ^ 2 +
      finishingRow (k + 1) 1 * a (k + 2) + finishingRow (k + 1) 2 + finishingRow (k + 1) 3 +
      finishingRow (k + 1) 4 := by
    intro k
    have h := congrFun hfix (k + 1)
    have hp := fun p => (finishingRow_pos (k + 1) p).le
    rw [finishingRowLaw, killed_generatingMap_succ, hqa (k + 2), hqa (k + 1),
      ← ENNReal.ofReal_pow (ha0 _), ← ENNReal.ofReal_mul (hp 0), ← ENNReal.ofReal_mul (hp 1),
      ← ENNReal.ofReal_add (by positivity [hp 0, ha0 (k + 2)]) (by positivity [hp 1, ha0 (k + 2)]),
      ← ENNReal.ofReal_add (by positivity [hp 0, hp 1, ha0 (k + 2)]) (hp 2),
      ← ENNReal.ofReal_add (by positivity [hp 0, hp 1, hp 2, ha0 (k + 2)]) (hp 3),
      ← ENNReal.ofReal_add (by positivity [hp 0, hp 1, hp 2, hp 3, ha0 (k + 2)]) (hp 4)] at h
    have hnn : 0 ≤ finishingRow (k + 1) 0 * a (k + 2) ^ 2 + finishingRow (k + 1) 1 * a (k + 2) +
        finishingRow (k + 1) 2 + finishingRow (k + 1) 3 + finishingRow (k + 1) 4 := by
      have := ha0 (k + 2)
      positivity [hp 0, hp 1, hp 2, hp 3, hp 4]
    exact ((ENNReal.ofReal_eq_ofReal_iff hnn (ha0 _)).1 h).symm
  have hzero := eq_zero_of_add_mul_sq_le_of_le (v := fun k => 1 - a (k + 1)) (c := 1 / 3)
    (B := 1) (by norm_num) (by linarith [ha1 1]) (fun k => by
      have hf := hclimb k
      have he := returnMass_le (k + 1)
      have hep := returnMass_pos (k + 1)
      rw [finishingRow_zero, finishingRow_one, finishingRow_two, finishingRow_three,
        finishingRow_four] at hf
      have hc : 0 ≤ 1 / 2 - 9 / 8 * returnMass (k + 1) - 1 / 3 := by linarith
      have k1 := mul_nonneg hc (sq_nonneg (1 - a (k + 2)))
      have k2 := mul_nonneg hep.le (sub_nonneg.2 (ha1 (k + 2)))
      nlinarith)
    (fun k => by linarith [ha0 (k + 1)])
  have h1' : q 1 = 1 := by
    rw [hqa, show a 1 = 1 by linarith [hzero 0], ENNReal.ofReal_one]
  have h0 := congrFun hfix 0
  rw [finishingRowLaw, killed_generatingMap_zero, h1', mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h0
  rw [← h0]
  norm_num

/-- **The first law has no open block at `{C}`** on the core climb. -/
theorem not_hasOpenBlock_finishingRowLaw :
    ¬ coreClimb.HasOpenBlock finishingRowLaw.rows {0} := by
  rintro ⟨R, hR, h⟩
  rw [Set.mem_singleton_iff] at hR
  subst hR
  refine h ?_
  rw [finiteLeafUnfinishedMass, rowMass_finishingRowLaw]
  exact tsub_eq_zero_of_le (finiteLeafMass_le_one _ _ _)

/-- **Under the second law the climb killed at `C` is infinite with positive probability**:
`rm_{{C}}(C) ≤ 309/320`, by the supersolution `5/8 · 2^{−n}` of the killed tree system at `R_n`.
Here the grammar is the core climb. -/
theorem rowMass_survivingRowLaw_le :
    coreClimb.rowMass survivingRowLaw.rows {0} 0 ≤ ENNReal.ofReal (309 / 320) := by
  rw [rowMass_eq_extinctionVector]
  set z : ℕ → ℝ := fun m => if m = 0 then 309 / 320 else 5 / 8 * (1 / 2) ^ m with hz
  have hsup : (coreClimb.killedRegion {0}).generatingMap survivingRowLaw.rows
      (fun m => ENNReal.ofReal (z m)) ≤ fun m => ENNReal.ofReal (z m) := by
    intro m
    cases m with
    | zero =>
      rw [survivingRowLaw, killed_generatingMap_zero]
      simp only [hz, if_true, Nat.one_ne_zero, if_false]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    | succ k =>
      rw [survivingRowLaw, killed_generatingMap_succ]
      have hp := fun p => (survivingRow_pos (k + 1) p).le
      have hz2 : z (k + 2) = 5 / 8 * (1 / 2) ^ (k + 2) := by simp [hz]
      have hz1 : z (k + 1) = 5 / 8 * (1 / 2) ^ (k + 1) := by simp [hz]
      have hz2n : 0 ≤ z (k + 2) := by rw [hz2]; positivity
      change _ ≤ ENNReal.ofReal (z (k + 1))
      set w : ℝ := 5 / 8 * (1 / 2) ^ (k + 2) with hw
      have hw0 : 0 ≤ w := by positivity
      have t0 := mul_nonneg (hp 0) (pow_nonneg hw0 2)
      have t1 := mul_nonneg (hp 1) hw0
      rw [hz2, hz1, ← ENNReal.ofReal_pow hw0, ← ENNReal.ofReal_mul (hp 0),
        ← ENNReal.ofReal_mul (hp 1), ← ENNReal.ofReal_add t0 t1,
        ← ENNReal.ofReal_add (add_nonneg t0 t1) (hp 2),
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg t0 t1) (hp 2)) (hp 3),
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg t0 t1) (hp 2)) (hp 3)) (hp 4)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [survivingRow_zero, survivingRow_one, survivingRow_two, survivingRow_three,
        survivingRow_four, returnMass_eq]
      set x : ℝ := (1 / 2) ^ (k + 1) with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have e1 : ((1 : ℝ) / 2) ^ (k + 2) = x / 2 := by rw [hx, pow_succ]; ring
      rw [hw, e1]
      nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0,
        mul_nonneg (mul_nonneg hx0 hx0) (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  exact extinctionVector_le_of_generatingMap_le hsup 0

/-! ### Finitely many core-rule leaves -/

theorem taboo_apply_le (k j : ℕ) :
    (coreClimb.meanMatrix finishingRowLaw.rows).taboo {0} k j ≤ if j = k + 1 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0)]
    exact zero_le
  rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
  cases k with
  | zero =>
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [finishingRowLaw, meanMatrix_zero_one, if_pos rfl]
      exact ENNReal.ofReal_le_one.2 (by norm_num)
    · rw [finishingRowLaw, meanMatrix_zero_of hj0 hj1]
      exact zero_le
  | succ m =>
    rcases eq_or_ne j (m + 2) with rfl | hj
    · rw [meanMatrix_succ_succ_eq, if_pos rfl]
      exact ENNReal.ofReal_le_one.2 (by linarith [returnMass_pos (m + 1)])
    · rw [finishingRowLaw, meanMatrix_succ_of hj hj0]
      exact zero_le

theorem taboo_pow_le (k j : ℕ) :
    ((coreClimb.meanMatrix finishingRowLaw.rows).taboo {0} ^ k) 0 j ≤
      if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_zero, NonnegKernel.one_apply_self, if_pos rfl]
    · rw [pow_zero, NonnegKernel.one_apply_of_ne (Ne.symm hj), if_neg hj]
  | succ k ih =>
    rw [pow_succ, NonnegKernel.mul_apply]
    calc _ ≤ ∑' i, (if i = k then (1 : ℝ≥0∞) else 0) *
          (coreClimb.meanMatrix finishingRowLaw.rows).taboo {0} i j :=
          ENNReal.tsum_le_tsum fun i => by gcongr; exact ih i
      _ = (coreClimb.meanMatrix finishingRowLaw.rows).taboo {0} k j := by
          rw [tsum_eq_single k fun i hi => by rw [if_neg hi, zero_mul], if_pos rfl, one_mul]
      _ ≤ _ := taboo_apply_le k j

/-- **The core-rule leaves of a block at `C` have finite mean** (under the first law on the core
climb, and so under the second, which has the same mean matrix by `meanMatrix_survivingRowLaw_eq`).
-/
theorem potential_ne_top :
    ((coreClimb.meanMatrix finishingRowLaw.rows).taboo {0}).potential
      (coreClimb.meanMatrix finishingRowLaw.rows • ({0} : Set ℕ).indicator 1) 0 ≠ ⊤ := by
  set M := coreClimb.meanMatrix finishingRowLaw.rows
  have hf : ∀ j, (M • ({0} : Set ℕ).indicator 1) j = M j 0 := fun j => by
    rw [NonnegKernel.smul_apply, tsum_eq_single 0 fun i hi => by
      rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hi), mul_zero],
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one]
  have hk : ∀ k, ((M.taboo {0} ^ k) • (M • ({0} : Set ℕ).indicator 1)) 0 ≤ M k 0 := fun k => by
    rw [NonnegKernel.smul_apply]
    calc _ ≤ ∑' j, (if j = k then (1 : ℝ≥0∞) else 0) * (M • ({0} : Set ℕ).indicator 1) j :=
          ENNReal.tsum_le_tsum fun j => by gcongr; exact taboo_pow_le k j
      _ = M k 0 := by
          rw [tsum_eq_single k fun i hi => by rw [if_neg hi, zero_mul], if_pos rfl, one_mul, hf]
  have hs : Summable fun k : ℕ => returnMass (k + 1) := by
    refine (summable_nat_add_iff 1).2 ?_
    rw [show returnMass = fun n => 1 / 8 * (1 / 2 : ℝ) ^ n from funext returnMass_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum hk).trans_eq rfl)
  have h0 : M 0 0 = ENNReal.ofReal (5 / 4) := meanMatrix_zero_zero
  rw [tsum_eq_zero_add' ENNReal.summable, h0,
    show (fun k : ℕ => M (k + 1) 0) = fun k => ENNReal.ofReal (returnMass (k + 1)) from
      funext meanMatrix_succ_zero_eq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => (returnMass_pos (k + 1)).le) hs]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- **The second law has an open block at `{C}`**: the blocks at `C` are not proper
(`rm_{{C}}(C) ≤ 309/320`), while the core-rule leaves have finite mean, so no mass sits on pieces
with infinitely many core-rule leaves. Here the grammar is the core climb. -/
theorem hasOpenBlock_survivingRowLaw : coreClimb.HasOpenBlock survivingRowLaw.rows {0} := by
  have hinf : coreClimb.infiniteLeafUnfinishedMass survivingRowLaw.rows {0} 0 = 0 := by
    refine infiniteLeafUnfinishedMass_eq_zero survivingRowLaw {0} ?_
    rw [meanMatrix_survivingRowLaw_eq]
    exact potential_ne_top
  have hfl : coreClimb.finiteLeafMass survivingRowLaw.rows {0} 0 = 1 :=
    le_antisymm (finiteLeafMass_le_one _ _ _) (tsub_eq_zero_iff_le.1 hinf)
  refine ⟨0, rfl, ?_⟩
  rw [finiteLeafUnfinishedMass, hfl]
  refine (tsub_pos_of_lt (rowMass_survivingRowLaw_le.trans_lt ?_)).ne'
  rw [ENNReal.ofReal_lt_one]
  norm_num

/-- **One mean matrix and one charge per node, two open-block bits, above local rate one**: the
first law and the second law are strictly positive, have the same mean matrix (irreducible, at most
two references per production) and the same charge per node at every rule-constant charge, local
rate at least `5/4` at every rule, and the open-block bit at `{C}` is zero under the first law and
one under the second. Here the grammar is the core climb. -/
theorem oneMeanMatrix_oneChargePerNode_openBlock :
    IsPositiveLaw finishingRowLaw ∧ IsPositiveLaw survivingRowLaw ∧
      coreClimb.meanMatrix finishingRowLaw.rows = coreClimb.meanMatrix survivingRowLaw.rows ∧
      (∀ γ : ∀ R, coreClimb.Production R → ℝ≥0, (∀ R (p q : coreClimb.Production R),
        γ R p = γ R q) →
        coreClimb.chargePerNode γ finishingRowLaw.rows =
          coreClimb.chargePerNode γ survivingRowLaw.rows) ∧
      (coreClimb.meanMatrix finishingRowLaw.rows).IsIrreducible ∧ coreClimb.RefsBoundedBy 2 ∧
      (∀ R, ENNReal.ofReal (5 / 4) ≤ coreClimb.localRate finishingRowLaw.rows R ∧
        ENNReal.ofReal (5 / 4) ≤ coreClimb.localRate survivingRowLaw.rows R) ∧
      ¬ coreClimb.HasOpenBlock finishingRowLaw.rows {0} ∧
        coreClimb.HasOpenBlock survivingRowLaw.rows {0} :=
  ⟨isPositiveLaw_coreClimbLaw, isPositiveLaw_coreClimbLaw, meanMatrix_survivingRowLaw_eq.symm,
    fun _ hγ => chargePerNode_finishingRowLaw_eq hγ, isIrreducible_meanMatrix, refsBoundedBy_two,
    fun R => ⟨le_localRate _ rfl R, le_localRate _ meanMatrix_survivingRowLaw_eq R⟩,
    not_hasOpenBlock_finishingRowLaw, hasOpenBlock_survivingRowLaw⟩

end TwoFatesCoreClimbWitness

end CountableSkeleton

end PricedGrammars
