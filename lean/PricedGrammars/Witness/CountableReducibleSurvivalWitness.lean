/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Star.Real

/-!
# A surviving law at local rate at most one with a core rule set of zero unfinished mass

The grammar on the rules `s`, `a_n` (`n ≥ 1`) and `b`: `s → ⟨a_1⟩ | ⟨b⟩` at `1/2` each, the chain
`a_n → ⟨a_{n+1}⟩ | ε` at `(1 − 2^{−(n+1)}, 2^{−(n+1)})`, and `b → ⟨b⟩ | ε` at `1/2` each. It is
productive with finitely many productions at every rule, every rule is reachable from `s`, and the
law is proper and strictly positive. The chain survives with positive probability, so the law does
not finish from `s`; the local rate is at most one at every rule (the mean matrix has row sums at
most one). Yet at the core rule set `{b}` the unfinished mass is zero: every block at `b` is a
one-node block. The mean matrix is not irreducible (nothing returns to `s`), so without
irreducibility a surviving law at local rate at most one can have a core rule set with no unfinished
mass. With an irreducible mean matrix, a productive skeleton and a strictly positive law there is
none (`CountableSkeleton.exists_unfinishedMass_ne_zero_of_not_isFinishing`).

## Main definitions

* `reducibleSkeleton` — the rules `ℕ`: `0 = s`, `1 = b`, `n + 2 = a_{n+1}`; productions `Bool`
  (`true` the reference, `false` the other production).
* `reducibleLaw` — the law above.

## Main results

* `productive_reducibleSkeleton`, `hasFiniteProductions_reducibleSkeleton`,
  `reach_reducibleSkeleton`, `isPositiveLaw_reducibleLaw` — the hypotheses.
* `extinctionVector_reducibleLaw_zero_le`, `not_isFinishing_reducibleLaw` — the law finishes from
  `s` with probability at most `7/8`.
* `localRate_reducibleLaw_le_one` — the local rate is at most one at every rule.
* `unfinishedMass_reducibleLaw_b`, `not_exists_unfinishedMass_ne_zero` — the core rule set `{b}`
  has unfinished mass zero.
* `not_isIrreducible_meanMatrix` — the mean matrix is not irreducible.
(All names are in this module's witness namespace.)

## Modeling decisions

* **Rules on `ℕ`**, with `s`, `b` first and the chain after; the law is written in reals and read
  in `[0, ∞]` through `ENNReal.ofReal`.
* **The bound on finishing** is a supersolution of the tree system: `7/8` at `s`, `1` at `b`,
  `1/2 + 2^{−(n+1)}` at `a_n`.

## Scope

This module is a witness: one hand-built grammar with infinitely many rules and one law; nothing
here is a result about every admissible grammar.

## Tags

witness, countable skeleton, core rule set, unfinished mass, local rate, irreducibility
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReducibleSurvivalWitness

/-- **The skeleton**: rules `0 = s`, `1 = b`, `n + 2 = a_{n+1}`; at `s` the productions `⟨a_1⟩`
(`true`) and `⟨b⟩` (`false`); at `b` the productions `⟨b⟩` and `ε`; at `a_{n+1}` the productions
`⟨a_{n+2}⟩` and `ε`. -/
abbrev reducibleSkeleton : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult r b := match r with
    | 0 => if b then Finsupp.single 2 1 else Finsupp.single 1 1
    | 1 => if b then Finsupp.single 1 1 else 0
    | n + 2 => if b then Finsupp.single (n + 3) 1 else 0

/-- The rows in reals: `1/2` at `s` and `b`, `(1 − 2^{−(n+2)}, 2^{−(n+2)})` at `a_{n+1}`. -/
def realRow : ℕ → Bool → ℝ
  | 0, _ => 2⁻¹
  | 1, _ => 2⁻¹
  | n + 2, b => if b then 1 - (2 ^ (n + 2))⁻¹ else (2 ^ (n + 2))⁻¹

theorem realRow_pos (r : ℕ) (b : Bool) : 0 < realRow r b := by
  rcases r with _ | _ | n
  · norm_num [realRow]
  · norm_num [realRow]
  · cases b
    · simp only [realRow, Bool.false_eq_true, if_false]; positivity
    · simp only [realRow, if_true, sub_pos]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))

theorem realRow_add (r : ℕ) : realRow r false + realRow r true = 1 := by
  rcases r with _ | _ | n <;> simp [realRow] <;> norm_num

/-- **The law**: `1/2` on each production at `s` and `b`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on
`⟨a_{n+1}⟩ | ε` at `a_n`. -/
def reducibleLaw : reducibleSkeleton.ProperLaw where
  productionLaw r := ⟨fun b => ENNReal.ofReal (realRow r b), ENNReal.summable.hasSum_iff.mpr (by
    change ∑' b : Bool, ENNReal.ofReal (realRow r b) = 1
    rw [tsum_bool, ← ENNReal.ofReal_add (realRow_pos r false).le (realRow_pos r true).le,
      realRow_add, ENNReal.ofReal_one])⟩

theorem reducibleLaw_rows (r : ℕ) (b : reducibleSkeleton.Production r) :
    reducibleLaw.rows r b = ENNReal.ofReal (realRow r b) := rfl

/-- The law is strictly positive. Here the rows are `1/2` each on `s → ⟨a_1⟩ | ⟨b⟩` and
`b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem isPositiveLaw_reducibleLaw : IsPositiveLaw reducibleLaw := fun r b =>
  ENNReal.ofReal_pos.mpr (realRow_pos r b)

/-- Two productions per rule. Here the grammar is `s → ⟨a_1⟩ | ⟨b⟩`, the chain `a_n → ⟨a_{n+1}⟩ | ε`
and `b → ⟨b⟩ | ε`. -/
theorem hasFiniteProductions_reducibleSkeleton : reducibleSkeleton.HasFiniteProductions := fun _ =>
  inferInstanceAs (Finite Bool)

/-- **Productive**: `b` and every `a_n` have `ε`, and `s → ⟨b⟩`. -/
theorem productive_reducibleSkeleton : reducibleSkeleton.Productive := by
  have hb : reducibleSkeleton.IsProductive 1 := .step false fun S hS => absurd hS (by simp)
  intro r
  rcases r with _ | _ | n
  · refine .step false fun S hS => ?_
    have : S = 1 := by by_contra h; exact hS (by simp [Ne.symm h])
    exact this ▸ hb
  · exact hb
  · exact .step false fun S hS => absurd hS (by simp)

/-- **Every rule is reachable from `s`.** Here the grammar is `s → ⟨a_1⟩ | ⟨b⟩`, the chain
`a_n → ⟨a_{n+1}⟩ | ε` and `b → ⟨b⟩ | ε`. -/
theorem reach_reducibleSkeleton (r : ℕ) : reducibleSkeleton.Reach 0 r := by
  have h2 : ∀ n, reducibleSkeleton.Reach 0 (n + 2) := by
    intro n
    induction n with
    | zero => exact .single ⟨true, by simp⟩
    | succ n ih => exact .tail ih ⟨true, by simp⟩
  rcases r with _ | _ | n
  · exact .refl
  · exact .single ⟨false, by simp⟩
  · exact h2 n

/-- The supersolution: `7/8` at `s`, `1` at `b`, `1/2 + 2^{−(n+2)}` at `a_{n+1}`. -/
def superVec : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (7 / 8)
  | 1 => 1
  | n + 2 => ENNReal.ofReal (2⁻¹ + (2 ^ (n + 2))⁻¹)

theorem generatingMap_superVec_le :
    reducibleSkeleton.generatingMap reducibleLaw.rows superVec ≤ superVec := by
  intro r
  rw [generatingMap_apply, tsum_bool]
  rcases r with _ | _ | n
  · simp only [reducibleLaw_rows, realRow, Bool.false_eq_true, if_false, if_true,
      Finsupp.prod_single_index, pow_zero, pow_one, superVec]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
  · simp only [reducibleLaw_rows, realRow, Bool.false_eq_true, if_false, if_true,
      Finsupp.prod_single_index, Finsupp.prod_zero_index, pow_zero, pow_one, superVec, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [reducibleLaw_rows, realRow, Bool.false_eq_true, if_false, if_true,
      Finsupp.prod_single_index, Finsupp.prod_zero_index, pow_zero, pow_one, superVec, mul_one]
    have he : (0 : ℝ) < (2 ^ (n + 2))⁻¹ := by positivity
    have he1 : (2 ^ (n + 2) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add he.le (mul_nonneg (by linarith) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2 : ℝ) ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) by ring, mul_inv]
    nlinarith

/-- **The law finishes from `s` with probability at most `7/8`.** Here the rows are `1/2` each on
`s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem extinctionVector_reducibleLaw_zero_le :
    reducibleSkeleton.extinctionVector reducibleLaw.rows 0 ≤ ENNReal.ofReal (7 / 8) :=
  extinctionVector_le_of_generatingMap_le generatingMap_superVec_le 0

/-- **The law does not finish.** Here the rows are `1/2` each on `s → ⟨a_1⟩ | ⟨b⟩` and
`b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem not_isFinishing_reducibleLaw : ¬ reducibleSkeleton.IsFinishing reducibleLaw.rows := by
  intro h
  have := extinctionVector_reducibleLaw_zero_le
  rw [show reducibleSkeleton.extinctionVector reducibleLaw.rows 0 = 1 from congrFun h 0,
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-- The references of a production are at most one. Here the grammar is `s → ⟨a_1⟩ | ⟨b⟩`, the chain
`a_n → ⟨a_{n+1}⟩ | ε` and `b → ⟨b⟩ | ε`. -/
theorem tsum_mult_le_one (r : ℕ) (b : Bool) :
    ∑' j, ((reducibleSkeleton.mult r b j : ℕ) : ℝ≥0∞) ≤ 1 := by
  rcases r with _ | _ | n <;> cases b <;> simp [Finsupp.single_apply]

/-- The row sums of the mean matrix are at most one. Here the rows are `1/2` each on
`s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem tsum_meanMatrix_le_one (r : ℕ) :
    ∑' j, reducibleSkeleton.meanMatrix reducibleLaw.rows r j ≤ 1 := by
  simp_rw [meanMatrix_apply]
  rw [ENNReal.tsum_comm]
  calc ∑' b, ∑' j, reducibleLaw.rows r b * (reducibleSkeleton.mult r b j : ℝ≥0∞)
      ≤ ∑' b, reducibleLaw.rows r b := ENNReal.tsum_le_tsum fun b => by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_of_le_one_right' (tsum_mult_le_one r b)
    _ = 1 := reducibleLaw.tsum_rows r

/-- **The local rate is at most one at every rule.** Here the rows are `1/2` each on
`s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem localRate_reducibleLaw_le_one (r : ℕ) :
    reducibleSkeleton.localRate reducibleLaw.rows r ≤ 1 := by
  set K := reducibleSkeleton.meanMatrix reducibleLaw.rows
  have hK : K.linftyNorm ≤ 1 := iSup_le tsum_meanMatrix_le_one
  refine NonnegKernel.convergenceNorm_le_one fun n => ?_
  calc (K ^ n) r r ≤ ∑' j, (K ^ n) r j := ENNReal.le_tsum r
    _ ≤ (K ^ n).linftyNorm := NonnegKernel.tsum_le_linftyNorm _ r
    _ ≤ K.linftyNorm ^ n := NonnegKernel.linftyNorm_pow_le K n
    _ ≤ 1 := pow_le_one₀ zero_le hK

/-- **The unfinished mass at the core rule set `{b}` is zero at `b`**: every block at `b` is a
one-node block. Here the rows are `1/2` each on `s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and
`(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem unfinishedMass_reducibleLaw_b :
    reducibleSkeleton.unfinishedMass reducibleLaw.rows {1} 1 = 0 := by
  have h := congrFun (generatingMap_extinctionVector (G := reducibleSkeleton.killedRegion {1})
    reducibleLaw.rows) 1
  rw [generatingMap_apply, tsum_bool] at h
  have hb : ∀ b, (reducibleSkeleton.killedRegion {1}).mult 1 b = 0 := by
    intro b
    ext S
    rw [killedRegion_mult_apply]
    by_cases hS : S = 1
    · simp [hS]
    · cases b <;> simp [hS]
  rw [hb, hb, Finsupp.prod_zero_index, mul_one, mul_one] at h
  rw [unfinishedMass, rowMass_eq_extinctionVector, ← h]
  simp only [reducibleLaw_rows, realRow]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Without irreducibility a surviving law at local rate at most one can have a core rule set with
no unfinished mass**, here `{b}`: no rule of `{b}` carries unfinished mass, while the law is
strictly positive (`isPositiveLaw_reducibleLaw`) on a productive skeleton
(`productive_reducibleSkeleton`), does not finish (`not_isFinishing_reducibleLaw`) and has local
rate at most one (`localRate_reducibleLaw_le_one`). Here the rows are `1/2` each on
`s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on `a_n → ⟨a_{n+1}⟩ | ε`.
-/
theorem not_exists_unfinishedMass_ne_zero :
    ¬ ∃ R ∈ ({1} : Set ℕ), reducibleSkeleton.unfinishedMass reducibleLaw.rows {1} R ≠ 0 := by
  rintro ⟨R, hR, hne⟩
  rw [Set.mem_singleton_iff.mp hR] at hne
  exact hne unfinishedMass_reducibleLaw_b

/-- **The mean matrix is not irreducible**: from `b` only `b` is reached. Here the rows are `1/2`
each on `s → ⟨a_1⟩ | ⟨b⟩` and `b → ⟨b⟩ | ε`, and `(1 − 2^{−(n+1)}, 2^{−(n+1)})` on
`a_n → ⟨a_{n+1}⟩ | ε`. -/
theorem not_isIrreducible_meanMatrix :
    ¬ (reducibleSkeleton.meanMatrix reducibleLaw.rows).IsIrreducible := by
  intro h
  have hstep : ∀ d, reducibleSkeleton.meanMatrix reducibleLaw.rows 1 d ≠ 0 → d = 1 := by
    intro d hd
    by_contra hd1
    apply hd
    rw [meanMatrix_apply, tsum_bool]
    simp [Ne.symm hd1]
  have hstay : ∀ c, Relation.TransGen
      (fun a b => reducibleSkeleton.meanMatrix reducibleLaw.rows a b ≠ 0) 1 c → c = 1 := by
    intro c hc
    induction hc with
    | single hab => exact hstep _ hab
    | tail _ hbc ih => exact hstep _ (ih ▸ hbc)
  exact absurd (hstay 0 (h 1 0)) (by norm_num)

end ReducibleSurvivalWitness

end CountableSkeleton

end PricedGrammars

end
