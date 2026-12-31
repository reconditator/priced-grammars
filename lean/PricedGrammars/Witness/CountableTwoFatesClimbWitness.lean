/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.QuadraticIncrement
import PricedGrammars.Countable.FamilyOfALaw

/-!
# One mean matrix, two fates: a climb with returns to the bottom rule

Rules `R_n` (`n ≥ 0`) with the productions
`R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ⟨R_0⟩ | a`, and `e_n = 2^{−(n+3)}`. The law
A has the rows `(1/2 − 9e_n/8, e_n/4, 3e_n/8, e_n/4, 1/2 + e_n/4)`, the law B the rows
`(e_n/4, 1 − 5e_n/2, e_n/4, e_n/2, 3e_n/2)`. Both have the mean matrix `M(R_n, R_{n+1}) = 1 − 2e_n`,
`M(R_n, R_0) = e_n`, and at the unit charge the same charge per node, so the share scale along their
families is the same at every point; yet A finishes and B does not: from `R_0`, B fails to finish
with probability at least `1/2`. Finishing is not a function of the first moments.

## Main definitions

* `CountableSkeleton.TwoFatesClimbWitness.climbSkeleton` — the skeleton, rules `ℕ`, productions `Fin
  5`.
* `CountableSkeleton.TwoFatesClimbWitness.returnMass` — `e_n = 2^{−(n+3)}`.
* `CountableSkeleton.TwoFatesClimbWitness.finishingLaw`,
  `CountableSkeleton.TwoFatesClimbWitness.survivingLaw` — the laws A and B.

## Main results

* `CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_succ`,
  `CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_zero`,
  `CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_of_ne` — the mean matrix of a law of this
  family of rows; `meanMatrix_finishingLaw_eq` — A and B have the same mean matrix.
* `CountableSkeleton.TwoFatesClimbWitness.isFinishing_finishingLaw` — A finishes.
* `CountableSkeleton.TwoFatesClimbWitness.extinctionVector_survivingLaw_le` — under B the
  finishing probability from `R_n` is at most `2^{−(n+1)}`;
  `CountableSkeleton.TwoFatesClimbWitness.not_isFinishing_survivingLaw` — B does not finish.
* `CountableSkeleton.TwoFatesClimbWitness.oneMeanMatrix_twoFates` — both laws strictly positive,
  one mean matrix, one charge per node and one share scale along the family at every point at the
  unit charge, A finishing and B not.
* `CountableSkeleton.TwoFatesClimbWitness.mem_component` — every rule is in the component of every
  rule: one infinite component.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; a law is assembled by
  `PMF.ofFintype` from rows that sum to one.
* Finishing of A is read from the tree system's least fixed point: `u = 1 − q` satisfies, rule by
  rule, an increment inequality whose vanishing criterion is
  `eq_zero_of_add_mul_sq_le_of_le`. Non-finishing of B is a supersolution `2^{−(n+1)}` of its tree
  system (`CountableSkeleton.extinctionVector_le_of_generatingMap_le`).

## Scope

A witness: one grammar with infinitely many rules. Its rates (local rate, global rate, the
bounded Collatz–Wielandt number), its R-class and the value of B's finishing probability beyond
the bound `1/2` at `R_0` are not proved.

## Tags

witness, countable skeleton, mean matrix, finishing, extinction, climb with returns
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesClimbWitness

/-- **The climb with returns**: rules `R_n = n`, five productions at every rule, in the order
`⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_{n+1}⟩`, `⟨R_0⟩⟨R_0⟩`, `⟨R_0⟩`, `a`. -/
abbrev climbSkeleton : CountableSkeleton ℕ where
  Production _ := Fin 5
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![Finsupp.single (n + 1) 2, Finsupp.single (n + 1) 1, Finsupp.single 0 2,
    Finsupp.single 0 1, 0]

/-- **The return mass** `e_n = 2^{−(n+3)}`. -/
def returnMass (n : ℕ) : ℝ := (1 / 2) ^ (n + 3)

theorem returnMass_pos (n : ℕ) : 0 < returnMass n := by unfold returnMass; positivity

theorem returnMass_le (n : ℕ) : returnMass n ≤ 1 / 8 := by
  unfold returnMass
  calc (1 / 2 : ℝ) ^ (n + 3) ≤ (1 / 2) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 8 := by norm_num

/-- The rows of the law A: `(1/2 − 9e_n/8, e_n/4, 3e_n/8, e_n/4, 1/2 + e_n/4)`. -/
def finishingRow (n : ℕ) : Fin 5 → ℝ :=
  ![1 / 2 - 9 / 8 * returnMass n, returnMass n / 4, 3 / 8 * returnMass n, returnMass n / 4,
    1 / 2 + returnMass n / 4]

/-- The rows of the law B: `(e_n/4, 1 − 5e_n/2, e_n/4, e_n/2, 3e_n/2)`. -/
def survivingRow (n : ℕ) : Fin 5 → ℝ :=
  ![returnMass n / 4, 1 - 5 / 2 * returnMass n, returnMass n / 4, returnMass n / 2,
    3 / 2 * returnMass n]

section Entries

variable (n : ℕ)

theorem finishingRow_zero : finishingRow n 0 = 1 / 2 - 9 / 8 * returnMass n := rfl
theorem finishingRow_one : finishingRow n 1 = returnMass n / 4 := rfl
theorem finishingRow_two : finishingRow n 2 = 3 / 8 * returnMass n := rfl
theorem finishingRow_three : finishingRow n 3 = returnMass n / 4 := rfl
theorem finishingRow_four : finishingRow n 4 = 1 / 2 + returnMass n / 4 := rfl
theorem survivingRow_zero : survivingRow n 0 = returnMass n / 4 := rfl
theorem survivingRow_one : survivingRow n 1 = 1 - 5 / 2 * returnMass n := rfl
theorem survivingRow_two : survivingRow n 2 = returnMass n / 4 := rfl
theorem survivingRow_three : survivingRow n 3 = returnMass n / 2 := rfl
theorem survivingRow_four : survivingRow n 4 = 3 / 2 * returnMass n := rfl
theorem mult_zero : climbSkeleton.mult n 0 = Finsupp.single (n + 1) 2 := rfl
theorem mult_one : climbSkeleton.mult n 1 = Finsupp.single (n + 1) 1 := rfl
theorem mult_two : climbSkeleton.mult n 2 = Finsupp.single 0 2 := rfl
theorem mult_three : climbSkeleton.mult n 3 = Finsupp.single 0 1 := rfl
theorem mult_four : climbSkeleton.mult n 4 = 0 := rfl

end Entries

theorem finishingRow_pos (n : ℕ) (p : Fin 5) : 0 < finishingRow n p := by
  have h1 := returnMass_pos n
  have h2 := returnMass_le n
  fin_cases p
  · rw [show ((⟨0, by norm_num⟩ : Fin 5)) = 0 from rfl, finishingRow_zero]; linarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 5)) = 1 from rfl, finishingRow_one]; linarith
  · rw [show ((⟨2, by norm_num⟩ : Fin 5)) = 2 from rfl, finishingRow_two]; linarith
  · rw [show ((⟨3, by norm_num⟩ : Fin 5)) = 3 from rfl, finishingRow_three]; linarith
  · rw [show ((⟨4, by norm_num⟩ : Fin 5)) = 4 from rfl, finishingRow_four]; linarith

theorem survivingRow_pos (n : ℕ) (p : Fin 5) : 0 < survivingRow n p := by
  have h1 := returnMass_pos n
  have h2 := returnMass_le n
  fin_cases p
  · rw [show ((⟨0, by norm_num⟩ : Fin 5)) = 0 from rfl, survivingRow_zero]; linarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 5)) = 1 from rfl, survivingRow_one]; linarith
  · rw [show ((⟨2, by norm_num⟩ : Fin 5)) = 2 from rfl, survivingRow_two]; linarith
  · rw [show ((⟨3, by norm_num⟩ : Fin 5)) = 3 from rfl, survivingRow_three]; linarith
  · rw [show ((⟨4, by norm_num⟩ : Fin 5)) = 4 from rfl, survivingRow_four]; linarith

theorem sum_finishingRow (n : ℕ) : ∑ p, finishingRow n p = 1 := by
  rw [Fin.sum_univ_five, finishingRow_zero, finishingRow_one, finishingRow_two,
    finishingRow_three, finishingRow_four]
  ring

theorem sum_survivingRow (n : ℕ) : ∑ p, survivingRow n p = 1 := by
  rw [Fin.sum_univ_five, survivingRow_zero, survivingRow_one, survivingRow_two,
    survivingRow_three, survivingRow_four]
  ring

/-- The law on the climb with returns whose rows are the given positive real rows summing to one. -/
def rowLaw (r : ℕ → Fin 5 → ℝ) (hr : ∀ n p, 0 < r n p) (h1 : ∀ n, ∑ p, r n p = 1) :
    climbSkeleton.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (r n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hr n p).le, h1 n, ENNReal.ofReal_one])

/-- **The law A** on the climb with returns, with the rows `finishingRow`. -/
def finishingLaw : climbSkeleton.ProperLaw := rowLaw finishingRow finishingRow_pos sum_finishingRow

/-- **The law B** on the climb with returns, with the rows `survivingRow`. -/
def survivingLaw : climbSkeleton.ProperLaw := rowLaw survivingRow survivingRow_pos sum_survivingRow

variable {r : ℕ → Fin 5 → ℝ} {hr : ∀ n p, 0 < r n p} {h1 : ∀ n, ∑ p, r n p = 1}

theorem rowLaw_rows (n : ℕ) (p : Fin 5) :
    (rowLaw r hr h1).rows n p = ENNReal.ofReal (r n p) := rfl

theorem isPositiveLaw_rowLaw : IsPositiveLaw (rowLaw r hr h1) := fun n p => by
  change 0 < ENNReal.ofReal (r n p)
  exact ENNReal.ofReal_pos.mpr (hr n p)

/-! ### The mean matrix -/

theorem meanMatrix_rowLaw_apply (n S : ℕ) :
    climbSkeleton.meanMatrix (rowLaw r hr h1).rows n S =
      ENNReal.ofReal (r n 0) * (Finsupp.single (n + 1) 2 S : ℕ) +
        ENNReal.ofReal (r n 1) * (Finsupp.single (n + 1) 1 S : ℕ) +
        ENNReal.ofReal (r n 2) * (Finsupp.single 0 2 S : ℕ) +
        ENNReal.ofReal (r n 3) * (Finsupp.single 0 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_five, mult_zero, mult_one, mult_two,
    mult_three, mult_four, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
  rfl

/-- The mean matrix towards the next rule: `M(R_n, R_{n+1}) = 2Q(p₀) + Q(p₁)`. Here `Q` is a law on
the climb with returns with positive rows summing to one. -/
theorem meanMatrix_apply_succ (n : ℕ) :
    climbSkeleton.meanMatrix (rowLaw r hr h1).rows n (n + 1) =
      ENNReal.ofReal (2 * r n 0 + r n 1) := by
  have hne : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
  rw [meanMatrix_rowLaw_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, add_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [ENNReal.ofReal_add (by linarith [hr n 0]) (hr n 1).le, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, mul_comm]

/-- The mean matrix towards the bottom rule: `M(R_n, R_0) = 2Q(p₂) + Q(p₃)`. Here `Q` is a law on
the climb with returns with positive rows summing to one. -/
theorem meanMatrix_apply_zero (n : ℕ) :
    climbSkeleton.meanMatrix (rowLaw r hr h1).rows n 0 = ENNReal.ofReal (2 * r n 2 + r n 3) := by
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [meanMatrix_rowLaw_apply]
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, if_false, Nat.cast_zero,
    mul_zero, zero_add, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rw [ENNReal.ofReal_add (by linarith [hr n 2]) (hr n 3).le, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, mul_comm]

/-- **The mean matrix vanishes elsewhere**: `M(R_n, S) = 0` for a rule `S` other than `R_{n+1}` and
`R_0`, under a law on the climb with returns with positive rows summing to one. -/
theorem meanMatrix_apply_of_ne {n S : ℕ} (h1' : S ≠ n + 1) (h0 : S ≠ 0) :
    climbSkeleton.meanMatrix (rowLaw r hr h1).rows n S = 0 := by
  rw [meanMatrix_rowLaw_apply]
  simp [Ne.symm h1', Ne.symm h0]

/-- **One mean matrix**: A and B have the same mean matrix, `M(R_n, R_{n+1}) = 1 − 2e_n`,
`M(R_n, R_0) = e_n`, and `0` elsewhere (by
`CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_succ`,
`CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_zero` and
`CountableSkeleton.TwoFatesClimbWitness.meanMatrix_apply_of_ne`). Here the grammar is the climb with
returns. -/
theorem meanMatrix_finishingLaw_eq :
    climbSkeleton.meanMatrix finishingLaw.rows = climbSkeleton.meanMatrix survivingLaw.rows := by
  funext n S
  by_cases hs : S = n + 1
  · subst hs
    rw [finishingLaw, survivingLaw, meanMatrix_apply_succ, meanMatrix_apply_succ]
    congr 1
    rw [finishingRow_zero, finishingRow_one, survivingRow_zero, survivingRow_one]
    ring
  by_cases h0 : S = 0
  · subst h0
    rw [finishingLaw, survivingLaw, meanMatrix_apply_zero, meanMatrix_apply_zero]
    congr 1
    rw [finishingRow_two, finishingRow_three, survivingRow_two, survivingRow_three]
    ring
  rw [finishingLaw, survivingLaw, meanMatrix_apply_of_ne hs h0, meanMatrix_apply_of_ne hs h0]

/-! ### The tree system -/

/-- The tree system of a law on the climb with returns with positive rows summing to one, at a
vector with nonnegative real values. -/
theorem generatingMap_rowLaw_ofReal (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (n : ℕ) :
    climbSkeleton.generatingMap (rowLaw r hr h1).rows (fun m => ENNReal.ofReal (σ m)) n =
      ENNReal.ofReal (r n 0 * σ (n + 1) ^ 2 + r n 1 * σ (n + 1) + r n 2 * σ 0 ^ 2 +
        r n 3 * σ 0 + r n 4) := by
  have h := fun p => (hr n p).le
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_five, mult_zero, mult_one, mult_two,
    mult_three, mult_four]
  simp only [rowLaw_rows]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_zero_index, pow_one, pow_one, mul_one]
  rw [ENNReal.ofReal_add (by positivity [h 0, h 1, h 2, h 3, hσ 0, hσ (n + 1)]) (h 4),
    ENNReal.ofReal_add (by positivity [h 0, h 1, h 2, hσ 0, hσ (n + 1)])
      (mul_nonneg (h 3) (hσ 0)),
    ENNReal.ofReal_add (by positivity [h 0, h 1, hσ (n + 1)])
      (mul_nonneg (h 2) (pow_nonneg (hσ 0) 2)),
    ENNReal.ofReal_add (mul_nonneg (h 0) (pow_nonneg (hσ (n + 1)) 2))
      (mul_nonneg (h 1) (hσ (n + 1))),
    ENNReal.ofReal_mul (h 0), ENNReal.ofReal_mul (h 1), ENNReal.ofReal_mul (h 2),
    ENNReal.ofReal_mul (h 3), ENNReal.ofReal_pow (hσ _), ENNReal.ofReal_pow (hσ _)]

/-- **Under the law B on the climb with returns, the finishing probability from `R_n` is at most
`2^{−(n+1)}`**: the vector `2^{−(n+1)}` is a supersolution of B's tree system. -/
theorem extinctionVector_survivingLaw_le (n : ℕ) :
    climbSkeleton.extinctionVector survivingLaw.rows n ≤ ENNReal.ofReal ((1 / 2) ^ (n + 1)) := by
  have hsup : climbSkeleton.generatingMap survivingLaw.rows
      (fun m => ENNReal.ofReal ((1 / 2) ^ (m + 1))) ≤
        fun m => ENNReal.ofReal ((1 / 2) ^ (m + 1)) := by
    intro m
    rw [survivingLaw, generatingMap_rowLaw_ofReal _ (fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
    have hx2 : ((1 : ℝ) / 2) ^ (m + 1) ≤ 1 / 2 := by
      calc ((1 : ℝ) / 2) ^ (m + 1) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have he : returnMass m = (1 / 2) ^ (m + 1) / 4 := by
      unfold returnMass; rw [pow_add, pow_add]; ring
    have hs : ((1 : ℝ) / 2) ^ (m + 1 + 1) = (1 / 2) ^ (m + 1) / 2 := by rw [pow_succ]; ring
    simp only [survivingRow_zero, survivingRow_one, survivingRow_two, survivingRow_three,
      survivingRow_four, zero_add, pow_one, he, hs]
    set x : ℝ := (1 / 2) ^ (m + 1)
    nlinarith [sq_nonneg x, mul_pos hx hx]
  exact extinctionVector_le_of_generatingMap_le hsup n

/-- **The law B does not finish** on the climb with returns. -/
theorem not_isFinishing_survivingLaw : ¬ climbSkeleton.IsFinishing survivingLaw.rows := by
  intro h
  have h0 := extinctionVector_survivingLaw_le 0
  rw [show climbSkeleton.extinctionVector survivingLaw.rows 0 = 1 from congrFun h 0] at h0
  have : ENNReal.ofReal ((1 / 2) ^ (0 + 1)) < 1 := by
    rw [ENNReal.ofReal_lt_one]; norm_num
  exact absurd h0 (not_le.mpr this)

/-- **The law A finishes** on the climb with returns: its tree system has least fixed point `1` at
every rule. -/
theorem isFinishing_finishingLaw : climbSkeleton.IsFinishing finishingLaw.rows := by
  set q := climbSkeleton.extinctionVector finishingLaw.rows with hq
  have hle : ∀ n, q n ≤ 1 := fun n => extinctionVector_le_one finishingLaw n
  have hne : ∀ n, q n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hle n)
  set a : ℕ → ℝ := fun n => (q n).toReal with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have ha1 : ∀ n, a n ≤ 1 := fun n =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle n)
  have hqa : q = fun n => ENNReal.ofReal (a n) := by
    funext n; exact (ENNReal.ofReal_toReal (hne n)).symm
  have hfix : ∀ n, a n = finishingRow n 0 * a (n + 1) ^ 2 + finishingRow n 1 * a (n + 1) +
      finishingRow n 2 * a 0 ^ 2 + finishingRow n 3 * a 0 + finishingRow n 4 := by
    intro n
    have h := congrFun (generatingMap_extinctionVector finishingLaw.rows) n
    rw [← hq, hqa, finishingLaw, generatingMap_rowLaw_ofReal _ ha0] at h
    have hnn : 0 ≤ finishingRow n 0 * a (n + 1) ^ 2 + finishingRow n 1 * a (n + 1) +
        finishingRow n 2 * a 0 ^ 2 + finishingRow n 3 * a 0 + finishingRow n 4 := by
      have := fun p => (finishingRow_pos n p).le
      positivity [this 0, this 1, this 2, this 3, this 4, ha0 0, ha0 (n + 1)]
    exact ((ENNReal.ofReal_eq_ofReal_iff hnn (ha0 n)).mp h).symm
  -- `u = 1 − a`, and `w n = u n − u 0 · 2 e_n`
  set w : ℕ → ℝ := fun n => (1 - a n) - (1 - a 0) * (2 * returnMass n) with hw
  have hstep : ∀ n, w n + 1 / 3 * (1 - a (n + 1)) ^ 2 ≤ w (n + 1) ∧ w n ≤ w (n + 1) := by
    intro n
    have hf := hfix n
    have he := returnMass_le n
    have hep := returnMass_pos n
    have hsucc : returnMass (n + 1) = returnMass n / 2 := by
      unfold returnMass; rw [show n + 1 + 3 = n + 3 + 1 by ring, pow_succ]; ring
    rw [finishingRow_zero, finishingRow_one, finishingRow_two, finishingRow_three,
      finishingRow_four] at hf
    simp only [hw, hsucc]
    have h0 := ha0 0
    have h01 := ha1 0
    have hn1 := ha0 (n + 1)
    have hn11 := ha1 (n + 1)
    have hc : 0 ≤ 1 / 6 - 9 / 8 * returnMass n := by linarith
    have hc' : 0 ≤ 1 / 2 - 9 / 8 * returnMass n := by linarith
    have k1 := mul_nonneg hc (sq_nonneg (1 - a (n + 1)))
    have k1' := mul_nonneg hc' (sq_nonneg (1 - a (n + 1)))
    have k2 := mul_nonneg hep.le (sq_nonneg (1 - a 0))
    have k3 := mul_nonneg hep.le (sub_nonneg.mpr hn11)
    constructor <;> nlinarith
  have hw0 : 0 ≤ w 0 := by
    simp only [hw, returnMass]
    nlinarith [ha1 0]
  have hwnn : ∀ n, 0 ≤ w n := by
    intro n
    induction n with
    | zero => exact hw0
    | succ k ih => exact ih.trans (hstep k).2
  have hwu : ∀ n, w n ≤ 1 - a n := fun n => by
    simp only [hw]
    nlinarith [returnMass_pos n, ha1 0]
  have hzero := eq_zero_of_add_mul_sq_le_of_le (v := w) (c := 1 / 3) (B := 1) (by norm_num) hw0
    (fun n => by
      have h1' := (hstep n).1
      have h2' : w (n + 1) ^ 2 ≤ (1 - a (n + 1)) ^ 2 :=
        pow_le_pow_left₀ (hwnn (n + 1)) (hwu (n + 1)) 2
      nlinarith)
    (fun n => (hwu n).trans (by linarith [ha0 n]))
  have hu0 : a 0 = 1 := by
    have := hzero 0
    simp only [hw, returnMass] at this
    nlinarith [ha1 0]
  change climbSkeleton.extinctionVector finishingLaw.rows = 1
  rw [← hq, hqa]
  funext n
  have := hzero n
  simp only [hw, hu0, sub_self, zero_mul, sub_zero] at this
  rw [Pi.one_apply, show a n = 1 by linarith, ENNReal.ofReal_one]

/-! ### The two fates under one mean matrix -/

/-- **One mean matrix, one charge per node, two fates**: A and B are strictly positive, have the
same mean matrix, the same charge per node at the unit charge, and the same share scale along their
families at every point and every rule; A finishes and B does not. Here the grammar is the climb
with returns and the families are taken at the unit charge. -/
theorem oneMeanMatrix_twoFates :
    IsPositiveLaw finishingLaw ∧ IsPositiveLaw survivingLaw ∧
      climbSkeleton.meanMatrix finishingLaw.rows = climbSkeleton.meanMatrix survivingLaw.rows ∧
      climbSkeleton.chargePerNode climbSkeleton.unitCharge finishingLaw.rows =
        climbSkeleton.chargePerNode climbSkeleton.unitCharge survivingLaw.rows ∧
      (∀ (y : ℕ → ℝ≥0∞) (n : ℕ),
        climbSkeleton.shareScale (climbSkeleton.lawFamily climbSkeleton.unitCharge finishingLaw y) n
            =
          climbSkeleton.shareScale (climbSkeleton.lawFamily climbSkeleton.unitCharge survivingLaw y)
              n) ∧
      climbSkeleton.IsFinishing finishingLaw.rows ∧ ¬ climbSkeleton.IsFinishing survivingLaw.rows
          := by
  have hd : climbSkeleton.chargePerNode climbSkeleton.unitCharge finishingLaw.rows =
      climbSkeleton.chargePerNode climbSkeleton.unitCharge survivingLaw.rows := by
    rw [chargePerNode_unitCharge, chargePerNode_unitCharge]
  refine ⟨isPositiveLaw_rowLaw, isPositiveLaw_rowLaw, meanMatrix_finishingLaw_eq, hd,
    fun y n => ?_, isFinishing_finishingLaw, not_isFinishing_survivingLaw⟩
  rw [shareScale_lawFamily, shareScale_lawFamily, hd, meanMatrix_finishingLaw_eq]

/-! ### One infinite component -/

/-- **One component**: every rule of the climb with returns reaches every rule (each rule references
the next and the bottom rule). -/
theorem mem_component (R S : ℕ) : S ∈ climbSkeleton.component R := by
  have hup : ∀ n, climbSkeleton.Refs n (n + 1) := fun n =>
    ⟨(1 : Fin 5), by simp⟩
  have hdown : ∀ n, climbSkeleton.Refs n 0 := fun n => ⟨(3 : Fin 5), by simp⟩
  have hreach0 : ∀ n, climbSkeleton.Reach 0 n := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih => exact ih.tail (hup k)
  have hreach : ∀ R S, climbSkeleton.Reach R S := fun R S =>
    (Relation.ReflTransGen.single (hdown R)).trans (hreach0 S)
  exact ⟨hreach R S, hreach S R⟩

end TwoFatesClimbWitness

end CountableSkeleton

end PricedGrammars

end
