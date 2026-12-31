/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# Global rate one, attained, at finite expected size: a binary walk with a boundary rule

Rules `R_n` (`n ≥ 0`). The interior rules `R_n` (`n ≥ 1`) have the productions
`R_n → ⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | a`, the boundary rule `R_0 → a | ⟨R_1⟩`. The law
`Q_β` has the interior rows `(1/2, 1/8, 3/8)` and the boundary row `(1 − β, β)`; the witness law is
`β = 1/10`. The mean matrix has `M(R_n, R_{n−1}) = 1`, `M(R_n, R_{n+1}) = 1/4` in the interior and
`M(R_0, R_1) = β`; for `β > 0` it is irreducible. The expected size `E` solves
`E(R_n) = 1 + E(R_{n−1}) + E(R_{n+1})/4` in the interior, a recurrence whose characteristic root `2`
is double, and `E(R_0) = 1 + β·E(R_1)` at the boundary. At `β = 1/10` the expected size from `R_n`
is at most `−4 + (23/4)·2^n` (`CountableSkeleton.FiniteSizeRateOneWitness.expectedSize_law_le`), and
from `R_0` it is exactly `7/4`; the global rate is `1` and attained (cell 2), the local rate is `1`
and the mean matrix is R-transient, and the law finishes. At `β = 1/2` the expected size from `R_0`
is infinite.

## Main definitions

* `CountableSkeleton.FiniteSizeRateOneWitness.binaryBoundaryWalk` — the skeleton.
* `CountableSkeleton.FiniteSizeRateOneWitness.lawAt` — the law `Q_β`;
  `CountableSkeleton.FiniteSizeRateOneWitness.law` — `Q_{1/10}`;
  `CountableSkeleton.FiniteSizeRateOneWitness.heavyBoundaryLaw` — `Q_{1/2}`.

## Main results

* `CountableSkeleton.FiniteSizeRateOneWitness.isIrreducible_meanMatrix` — the mean matrix of every
  `Q_β` with `β > 0` is irreducible.
* `CountableSkeleton.FiniteSizeRateOneWitness.expectedSize_law_zero` — `E(R_0) = 7/4` under
  `Q_{1/10}`.
* `CountableSkeleton.FiniteSizeRateOneWitness.hasFiniteExpectedCharge_law` — finite expected
  charge at the unit charge, at every rule.
* `CountableSkeleton.FiniteSizeRateOneWitness.expectedSize_heavyBoundaryLaw_zero` — `E(R_0) = ∞`
  under `Q_{1/2}`.
* `CountableSkeleton.FiniteSizeRateOneWitness.globalRate_law`,
  `CountableSkeleton.FiniteSizeRateOneWitness.isGlobalRateAttained_law`,
  `CountableSkeleton.FiniteSizeRateOneWitness.isCell2_law` — under `Q_{1/10}` the global rate is
  `1` and attained at every rule.
* `CountableSkeleton.FiniteSizeRateOneWitness.localRate_law`,
  `CountableSkeleton.FiniteSizeRateOneWitness.isRTransient_law` — the local rate is `1`, and the
  mean matrix is R-transient.
* `CountableSkeleton.FiniteSizeRateOneWitness.isFinishing_law` — `Q_{1/10}` finishes.
* `CountableSkeleton.FiniteSizeRateOneWitness.leastShareScale_flooredChargeClass_law` — the least
  share scale of `Q_{1/10}` over floored charges is `1`, attained.
* `CountableSkeleton.FiniteSizeRateOneWitness.boundedSpectralRadius_law` — `ρ_∞ = 5/4` under
  `Q_{1/10}`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; nothing is priced here (a
  read law).
* The upper bound `E ≤ −4 + (23/4)·2^n` is the minimal-solution theorem for the potential
  (`NonnegKernel.potential_le_of_le`). The lower bound reads the exact equations of a finite `E`:
  `w = E + 4` satisfies `w(n+2) = 4w(n+1) − 4w(n)`, so `w(n) = 2^n·(w(0) + n·δ/2)` with
  `δ = w(1) − 2w(0)`, and `w ≥ 0` forces `δ ≥ 0`, which with the boundary equation gives
  `(1 − 2β)·E(R_0) ≥ 1 + 4β`.
* The lower bound `1` on the local rate counts the up-down paths of the interior
  (`NonnegKernel.mul_le_convergenceNorm_sq`); the upper bound on the global rate is the finite
  expected size.

## Scope

* A witness: one skeleton and two boundary rows. The first-return mass and the block generating
  function at `R_0` are not computed separately (the expected size is
  `bg_{R_0}(1)/(1 − frm_{R_0}(1))`, `CountableSkeleton.expectedSize_eq`).

## Tags

witness, countable skeleton, walk, boundary, expected size, global rate, attained, R-transient,
cell 2
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteSizeRateOneWitness

/-! ### The skeleton -/

/-- The productions: two at the boundary rule, three at an interior rule. -/
abbrev RuleProd : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Fin 3

theorem countable_ruleProd (n : ℕ) : Countable (RuleProd n) := by
  cases n <;> infer_instance

theorem nonempty_ruleProd (n : ℕ) : Nonempty (RuleProd n) := by
  cases n <;> infer_instance

/-- The reference multisets: `a | ⟨R_1⟩` at `R_0`, `⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | a` at
`R_n`. -/
def mult : ∀ n, RuleProd n → ℕ →₀ ℕ
  | 0 => ![0, Finsupp.single 1 1]
  | n + 1 => ![Finsupp.single n 2, Finsupp.single (n + 2) 2, 0]

/-- **The binary walk with a boundary rule.** -/
abbrev binaryBoundaryWalk : CountableSkeleton ℕ where
  Production := RuleProd
  countable := countable_ruleProd
  nonempty := nonempty_ruleProd
  mult := mult

/-! ### The laws -/

/-- The boundary row `(1 − β, β)`. -/
def boundaryRow (β : ℝ) : Fin 2 → ℝ := ![1 - β, β]

/-- The interior row `(1/2, 1/8, 3/8)`. -/
def interiorRow : Fin 3 → ℝ := ![1 / 2, 1 / 8, 3 / 8]

/-- **The law `Q_β`**: the boundary row `(1 − β, β)`, the interior row `(1/2, 1/8, 3/8)`. -/
def lawAt (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : binaryBoundaryWalk.ProperLaw where
  productionLaw
    | 0 => PMF.ofFintype (fun p : Fin 2 => ENNReal.ofReal (boundaryRow β p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by
          fin_cases p <;> simp [boundaryRow, h0, h1]]
        simp [boundaryRow, Fin.sum_univ_two])
    | _ + 1 => PMF.ofFintype (fun p : Fin 3 => ENNReal.ofReal (interiorRow p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by fin_cases p <;> norm_num [interiorRow]]
        rw [Fin.sum_univ_three]
        simp only [interiorRow, Matrix.cons_val]
        norm_num)

/-- **The witness law** `Q_{1/10}`. -/
def law : binaryBoundaryWalk.ProperLaw := lawAt (1 / 10) (by norm_num) (by norm_num)

/-- **The heavy boundary law** `Q_{1/2}`. -/
def heavyBoundaryLaw : binaryBoundaryWalk.ProperLaw := lawAt (1 / 2) (by norm_num) (by norm_num)

variable {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}

theorem lawAt_rows_zero (p : Fin 2) :
    (lawAt β h0 h1).rows 0 p = ENNReal.ofReal (boundaryRow β p) := rfl

theorem lawAt_rows_succ (n : ℕ) (p : Fin 3) :
    (lawAt β h0 h1).rows (n + 1) p = ENNReal.ofReal (interiorRow p) := rfl

/-- **`Q_β` is strictly positive** for `0 < β < 1`. -/
theorem isPositiveLaw_lawAt (hβ0 : 0 < β) (hβ1 : β < 1) : IsPositiveLaw (lawAt β h0 h1) := by
  intro n p
  rcases n with _ | n
  · change Fin 2 at p
    change 0 < ENNReal.ofReal (boundaryRow β p)
    rw [ENNReal.ofReal_pos]
    fin_cases p <;> simp [boundaryRow, hβ0, hβ1]
  · change Fin 3 at p
    change 0 < ENNReal.ofReal (interiorRow p)
    rw [ENNReal.ofReal_pos]
    fin_cases p <;> norm_num [interiorRow]

/-- **The skeleton is productive**: every rule has the terminal production `a`. -/
theorem productive_binaryBoundaryWalk : binaryBoundaryWalk.Productive := fun n => by
  rcases n with _ | n
  · exact IsProductive.step (G := binaryBoundaryWalk) (R := 0) (0 : Fin 2) fun S h => by
      simp [mult] at h
  · exact IsProductive.step (G := binaryBoundaryWalk) (R := n + 1) (2 : Fin 3) fun S h => by
      simp [mult] at h

/-! ### The mean matrix -/

/-- The mean matrix at the boundary: `M(R_0, R_1) = β` for the law `Q_β`. -/
theorem meanMatrix_apply_zero (S : ℕ) :
    binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows 0 S =
      if S = 1 then ENNReal.ofReal β else 0 := by
  rw [meanMatrix_apply]
  change ∑' p : Fin 2, ENNReal.ofReal (boundaryRow β p) * (mult 0 p S : ℝ≥0∞) = _
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [mult, boundaryRow, Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.coe_zero,
    Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add, Finsupp.single_apply]
  by_cases hS : S = 1
  · simp [hS]
  · simp [hS, Ne.symm hS]

/-- The mean matrix in the interior: `M(R_{n+1}, R_n) = 1`, `M(R_{n+1}, R_{n+2}) = 1/4` for the law
`Q_β`. -/
theorem meanMatrix_apply_succ (n S : ℕ) :
    binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows (n + 1) S =
      (if S = n then 1 else 0) + (if S = n + 2 then ENNReal.ofReal (1 / 4) else 0) := by
  rw [meanMatrix_apply]
  change ∑' p : Fin 3, ENNReal.ofReal (interiorRow p) * (mult (n + 1) p S : ℝ≥0∞) = _
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [mult, interiorRow, Matrix.cons_val, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
    mul_zero, add_zero, Finsupp.single_apply]
  have e1 : ENNReal.ofReal (1 / 2) * ((2 : ℕ) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have e2 : ENNReal.ofReal (1 / 8) * ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  by_cases hS : S = n
  · subst hS
    simp only [show ¬ (S + 2 = S) by omega, show ¬ (S = S + 2) by omega, if_true, if_false,
      Nat.cast_zero, mul_zero, add_zero]
    exact e1
  · by_cases hS2 : S = n + 2
    · subst hS2
      simp only [show ¬ (n = n + 2) by omega, show ¬ (n + 2 = n) by omega, if_true, if_false,
        Nat.cast_zero, mul_zero, zero_add]
      exact e2
    · simp [hS, hS2, Ne.symm hS, Ne.symm hS2]

/-- The mean matrix at the boundary acting on a vector: `(M y)(R_0) = β·y(R_1)` for the law `Q_β`.
-/
theorem meanMatrix_smul_apply_zero (y : ℕ → ℝ≥0∞) :
    (binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows • y) 0 = ENNReal.ofReal β * y 1 := by
  rw [smul_apply]
  simp only [meanMatrix_apply_zero, ite_mul, zero_mul]
  rw [tsum_ite_eq]

/-- The mean matrix in the interior acting on a vector: `(M y)(R_{n+1}) = y(R_n) + y(R_{n+2})/4` for
the law `Q_β`. -/
theorem meanMatrix_smul_apply_succ (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows • y) (n + 1) =
      y n + ENNReal.ofReal (1 / 4) * y (n + 2) := by
  rw [smul_apply]
  simp only [meanMatrix_apply_succ, add_mul, ite_mul, one_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

/-- **The mean matrix of `Q_β` is irreducible** for `0 < β`. -/
theorem isIrreducible_meanMatrix (hβ0 : 0 < β) :
    (binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows).IsIrreducible := by
  refine isIrreducible_of_nat (fun n => ?_) (fun n => ?_)
  · rcases n with _ | n
    · rw [meanMatrix_apply_zero, if_pos rfl]
      exact (ENNReal.ofReal_pos.2 hβ0).ne'
    · rw [meanMatrix_apply_succ, if_neg (by omega), if_pos rfl, zero_add]
      exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · rw [meanMatrix_apply_succ, if_pos rfl, if_neg (by omega), add_zero]
    exact one_ne_zero

/-! ### The expected size -/

/-- **A double characteristic root and nonnegativity**: if `w(n+2) = 4w(n+1) − 4w(n)` and
`w ≥ 0`, then `2w(0) ≤ w(1)`. -/
theorem two_mul_le_of_double_root {w : ℕ → ℝ} (hrec : ∀ n, w (n + 2) = 4 * w (n + 1) - 4 * w n)
    (hpos : ∀ n, 0 ≤ w n) : 2 * w 0 ≤ w 1 := by
  set δ := w 1 - 2 * w 0 with hδ
  have hform : ∀ n : ℕ, w n = 2 ^ n * (w 0 + n * δ / 2) ∧
      w (n + 1) = 2 ^ (n + 1) * (w 0 + (n + 1) * δ / 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [hδ]
      push_cast
      ring
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [hrec, ih.2, ih.1]
      push_cast
      ring
  by_contra h
  have hδ0 : δ < 0 := by rw [hδ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (-2 * w 0 / δ)
  have hneg : w 0 + n * δ / 2 < 0 := by
    have := (div_lt_iff_of_neg hδ0).1 hn
    linarith
  have := hpos n
  rw [(hform n).1] at this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

/-- The expected size of `Q_β` solves its boundary equation: `E(R_0) = 1 + β·E(R_1)`. -/
theorem expectedSize_eq_zero :
    binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows 0 =
      1 + ENNReal.ofReal β * binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows 1 := by
  have h := congrFun (potential_eq (binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows) 1) 0
  rw [Pi.add_apply, meanMatrix_smul_apply_zero] at h
  exact h

theorem expectedSize_eq_succ (n : ℕ) :
    binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows (n + 1) =
      1 + binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows n +
        ENNReal.ofReal (1 / 4) * binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows (n + 2) := by
  have h := congrFun (potential_eq (binaryBoundaryWalk.meanMatrix (lawAt β h0 h1).rows) 1) (n + 1)
  rw [Pi.add_apply, meanMatrix_smul_apply_succ, ← add_assoc] at h
  exact h

/-- **The lower bound from the boundary**: if the expected size of `Q_β` is finite at every rule,
then `(1 − 2β)·E(R_0) ≥ 1 + 4β`. -/
theorem le_expectedSize_zero
    (hfin : ∀ n, binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows n ≠ ⊤) :
    1 + 4 * β ≤ (1 - 2 * β) * (binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows 0).toReal := by
  set e : ℕ → ℝ := fun n => (binaryBoundaryWalk.expectedSize (lawAt β h0 h1).rows n).toReal
  have he0 : e 0 = 1 + β * e 1 := by
    have h := congrArg ENNReal.toReal (expectedSize_eq_zero (h0 := h0) (h1 := h1))
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin 1)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_one] at h
  have hes : ∀ n, e (n + 1) = 1 + e n + e (n + 2) / 4 := fun n => by
    have h := congrArg ENNReal.toReal (expectedSize_eq_succ (h0 := h0) (h1 := h1) n)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hfin n⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (n + 2))),
      ENNReal.toReal_add ENNReal.one_ne_top (hfin n), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h
    change e (n + 1) = _ at h
    rw [h]
    ring
  have hnn : ∀ n, 0 ≤ e n := fun n => ENNReal.toReal_nonneg
  have h2 : 2 * (e 0 + 4) ≤ e 1 + 4 := two_mul_le_of_double_root (w := fun n => e n + 4)
    (fun n => by have := hes n; linarith) (fun n => by linarith [hnn n])
  change 1 + 4 * β ≤ (1 - 2 * β) * e 0
  rw [he0] at h2 ⊢
  nlinarith [hnn 1]

/-- The candidate solution `−4 + (23/4)·2^n`. -/
def sizeProfile (n : ℕ) : ℝ := 23 / 4 * 2 ^ n - 4

theorem sizeProfile_ge (n : ℕ) : 7 / 4 ≤ sizeProfile n := by
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  unfold sizeProfile
  linarith

/-- **The expected size of `Q_{1/10}` is at most `−4 + (23/4)·2^n`**: that vector solves the
expected-size equations. -/
theorem expectedSize_law_le (n : ℕ) :
    binaryBoundaryWalk.expectedSize law.rows n ≤ ENNReal.ofReal (sizeProfile n) := by
  refine potential_le_of_le (binaryBoundaryWalk.meanMatrix law.rows) (d := 1)
    (y := fun k => ENNReal.ofReal (sizeProfile k)) (fun m => ?_) n
  have hs : ∀ k, 0 ≤ sizeProfile k := fun k => by linarith [sizeProfile_ge k]
  rw [Pi.add_apply, Pi.one_apply]
  rcases m with _ | m
  · rw [law, meanMatrix_smul_apply_zero, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity [hs 1])]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [sizeProfile]
    norm_num
  · rw [law, meanMatrix_smul_apply_succ, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (hs m) (mul_nonneg (by norm_num) (hs (m + 2))),
      ← ENNReal.ofReal_add (by norm_num)
        (add_nonneg (hs m) (mul_nonneg (by norm_num) (hs (m + 2))))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [sizeProfile]
    ring

/-- **The expected size of `Q_{1/10}` is finite at every rule.** -/
theorem expectedSize_law_ne_top (n : ℕ) : binaryBoundaryWalk.expectedSize law.rows n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (expectedSize_law_le n)

/-- **`Q_{1/10}` has finite expected charge at the unit charge**: the expected charge at the unit
charge is the expected size. -/
theorem hasFiniteExpectedCharge_law :
    binaryBoundaryWalk.HasFiniteExpectedCharge binaryBoundaryWalk.unitCharge law.rows := fun R => by
  rw [expectedCharge_unitCharge]
  exact expectedSize_law_ne_top R

/-- **The expected size from `R_0` under `Q_{1/10}` is exactly `7/4`.** -/
theorem expectedSize_law_zero :
    binaryBoundaryWalk.expectedSize law.rows 0 = ENNReal.ofReal (7 / 4) := by
  refine le_antisymm ((expectedSize_law_le 0).trans (le_of_eq ?_)) ?_
  · simp [sizeProfile]; norm_num
  · have h := le_expectedSize_zero (β := 1 / 10) (h0 := by norm_num) (h1 := by norm_num)
      expectedSize_law_ne_top
    rw [← ENNReal.ofReal_toReal (expectedSize_law_ne_top 0)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold law at h ⊢
    linarith

/-- **With the boundary row at `(1/2, 1/2)` the expected size from `R_0` is infinite.** -/
theorem expectedSize_heavyBoundaryLaw_zero :
    binaryBoundaryWalk.expectedSize heavyBoundaryLaw.rows 0 = ⊤ := by
  by_contra h
  have hirr := isIrreducible_meanMatrix (β := 1 / 2) (h0 := by norm_num) (h1 := by norm_num)
    (by norm_num)
  have hall : ∀ n, binaryBoundaryWalk.expectedSize heavyBoundaryLaw.rows n ≠ ⊤ := fun n =>
    (expectedSize_ne_top_iff_of_isIrreducible hirr 0 n).1 h
  have := le_expectedSize_zero (β := 1 / 2) (h0 := by norm_num) (h1 := by norm_num) hall
  norm_num at this

/-! ### The rates under `Q_{1/10}` -/

theorem isIrreducible_meanMatrix_law : (binaryBoundaryWalk.meanMatrix law.rows).IsIrreducible :=
  isIrreducible_meanMatrix (by norm_num)

/-- **The local rate of `Q_{1/10}` is at least one**: the interior up-down paths of length `2k`
return with mass at least `C(2k, k)·4^{−k}`. -/
theorem one_le_localRate_law (R : ℕ) : 1 ≤ binaryBoundaryWalk.localRate law.rows R := by
  have he : Function.Injective fun j : ℕ => j + 1 := fun a b h => by simpa using h
  have h := mul_le_convergenceNorm_sq isIrreducible_meanMatrix_law
    (c := ENNReal.ofReal (1 / 4)) (fun k => ⟨_, by
      have := choose_mul_pow_le_pow_apply he (K := binaryBoundaryWalk.meanMatrix law.rows)
        (a := ENNReal.ofReal (1 / 4)) (b := 1)
        (fun j => by rw [law, meanMatrix_apply_succ, if_neg (by omega), if_pos rfl, zero_add])
        (fun j => by rw [law, meanMatrix_apply_succ, if_pos rfl, if_neg (by omega), add_zero])
        (2 * k) 0 k
      rwa [one_pow, mul_one] at this⟩) R
  rw [show (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h
  rw [localRate_eq]
  by_contra hlt
  rw [not_le] at hlt
  have : convergenceNorm (binaryBoundaryWalk.meanMatrix law.rows) R ^ 2 < 1 :=
    pow_lt_one₀ zero_le hlt two_ne_zero
  exact absurd h (not_le.2 this)

/-- **The global rate of `Q_{1/10}` is at most one**: the expected size from every rule is finite.
-/
theorem globalRate_law_le (R : ℕ) : binaryBoundaryWalk.globalRate law.rows R ≤ 1 := by
  have h := PowerSeries.le_radiusENNReal_of_evalENNReal_ne_top (z := 1)
    (a := rowSumSeries (binaryBoundaryWalk.meanMatrix law.rows) R) (by
      rw [← potential_one_eq_evalENNReal_rowSumSeries]
      exact expectedSize_law_ne_top R)
  rw [PowerSeries.radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.one_le_inv] at h
  exact h

/-- **The global rate of `Q_{1/10}` is one** at every rule. -/
theorem globalRate_law (R : ℕ) : binaryBoundaryWalk.globalRate law.rows R = 1 :=
  le_antisymm (globalRate_law_le R)
    ((one_le_localRate_law R).trans (convergenceNorm_le_rowGrowthRate _ R))

/-- **The local rate of `Q_{1/10}` is one** at every rule. -/
theorem localRate_law (R : ℕ) : binaryBoundaryWalk.localRate law.rows R = 1 :=
  le_antisymm ((convergenceNorm_le_rowGrowthRate _ R).trans (globalRate_law_le R))
    (one_le_localRate_law R)

/-- **The global rate of `Q_{1/10}` is attained** at every rule: `Σ_k (M^k 𝟙)(R)` is the finite
expected size. -/
theorem isGlobalRateAttained_law (R : ℕ) : binaryBoundaryWalk.IsGlobalRateAttained law.rows R := by
  rw [isGlobalRateAttained_iff, isRowGrowthRateAttained_iff, ← globalRate_eq, globalRate_law,
    inv_one, ← potential_one_eq_evalENNReal_rowSumSeries]
  exact expectedSize_law_ne_top R

/-- **`Q_{1/10}` is in cell 2**: global rate one, attained, at every rule. -/
theorem isCell2_law : binaryBoundaryWalk.IsCell2 law.rows := fun R =>
  ⟨globalRate_law R, isGlobalRateAttained_law R⟩

/-- **The mean matrix of `Q_{1/10}` is R-transient** at every rule: the return series converges
at the radius `1`, being at most the expected size. -/
theorem isRTransient_law (R : ℕ) : (binaryBoundaryWalk.meanMatrix law.rows).IsRTransient R := by
  have hg : green (binaryBoundaryWalk.meanMatrix law.rows) R R ≠ ⊤ := by
    refine ne_top_of_le_ne_top (expectedSize_law_ne_top R) ?_
    rw [green_apply, expectedSize, potential_apply]
    exact ENNReal.tsum_le_tsum fun n => pow_apply_self_le_pow_smul_one _ n R
  rcases (green_apply_self_ne_top_iff _ R).1 hg with h | h
  · rw [← localRate_eq, localRate_law] at h
    exact absurd h (lt_irrefl 1)
  · exact h.2

/-- **`Q_{1/10}` finishes**: finite expected size from every rule. -/
theorem isFinishing_law : binaryBoundaryWalk.IsFinishing law.rows :=
  funext fun R => extinctionVector_eq_one_of_expectedSize_ne_top law (expectedSize_law_ne_top R)

/-- Every rule has finitely many productions. -/
theorem hasFiniteProductions_binaryBoundaryWalk : binaryBoundaryWalk.HasFiniteProductions := fun n
    => by
  cases n <;> infer_instance

/-- **The least share scale over floored charges of `Q_{1/10}` is one, and it is attained**:
the law is read off exactly at share scale one at a floored charge. -/
theorem leastShareScale_flooredChargeClass_law :
    binaryBoundaryWalk.leastShareScale binaryBoundaryWalk.flooredChargeClass law.rows = 1 ∧
      binaryBoundaryWalk.IsLeastShareScaleAttained binaryBoundaryWalk.flooredChargeClass
        law.rows := by
  refine ⟨by rw [leastShareScale_flooredChargeClass_eq_globalRate
      hasFiniteProductions_binaryBoundaryWalk
    law isIrreducible_meanMatrix_law 0, globalRate_law], ?_⟩
  rw [isLeastShareScaleAttained_flooredChargeClass_iff hasFiniteProductions_binaryBoundaryWalk law
    isIrreducible_meanMatrix_law (o := 0) (by rw [globalRate_law]; exact ENNReal.one_ne_top)]
  exact isGlobalRateAttained_law 0

/-! ### The bounded spectral radius -/

/-- The generation means of `Q_{1/10}`: `(M^n 𝟙)(R_s) ≤ (5/4)^n` at every rule, with equality for
`s ≥ n`. -/
theorem pow_smul_one_law (n : ℕ) :
    (∀ s, (binaryBoundaryWalk.meanMatrix law.rows ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) s ≤
      ENNReal.ofReal (5 / 4) ^ n) ∧
    ∀ s, n ≤ s → (binaryBoundaryWalk.meanMatrix law.rows ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) s =
      ENNReal.ofReal (5 / 4) ^ n := by
  induction n with
  | zero => exact ⟨fun s => by simp, fun s _ => by simp⟩
  | succ n ih =>
    have h54 : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (5 / 4) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · rw [(pow_succ_smul _ n _).2]
      rcases s with _ | s
      · rw [law, meanMatrix_smul_apply_zero, ← law, pow_succ]
        calc ENNReal.ofReal (1 / 10) * _ ≤ 1 * (ENNReal.ofReal (5 / 4) ^ n * 1) := by
              gcongr
              · exact ENNReal.ofReal_le_one.2 (by norm_num)
              · rw [mul_one]; exact ih.1 1
          _ ≤ _ := by
              rw [one_mul]
              gcongr
              exact ENNReal.one_le_ofReal.2 (by norm_num)
      · rw [law, meanMatrix_smul_apply_succ, ← law]
        calc _ ≤ ENNReal.ofReal (5 / 4) ^ n + ENNReal.ofReal (1 / 4) * ENNReal.ofReal (5 / 4) ^ n :=
              add_le_add (ih.1 s) (mul_le_mul' le_rfl (ih.1 (s + 2)))
          _ = _ := by rw [pow_succ, ← h54]; ring
    · obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [(pow_succ_smul _ n _).2, law, meanMatrix_smul_apply_succ, ← law, ih.2 s (by omega),
        ih.2 (s + 2) (by omega), pow_succ, ← h54]
      ring

/-- **`ρ_∞ = 5/4`**: the generation means of `Q_{1/10}` far from the boundary are `(5/4)^n`. -/
theorem boundedSpectralRadius_law :
    binaryBoundaryWalk.boundedSpectralRadius law.rows = ENNReal.ofReal (5 / 4) := by
  have hnorm : ∀ n, linftyNorm (binaryBoundaryWalk.meanMatrix law.rows ^ n) =
      ENNReal.ofReal (5 / 4) ^ n := fun n => by
    rw [linftyNorm_pow_eq_iSup]
    exact le_antisymm (iSup_le (pow_smul_one_law n).1)
      (le_of_eq_of_le ((pow_smul_one_law n).2 n le_rfl).symm (le_iSup (fun i => _) n))
  have h1 : linftyNorm (binaryBoundaryWalk.meanMatrix law.rows) ≠ ⊤ := by
    rw [← pow_one (binaryBoundaryWalk.meanMatrix law.rows), hnorm, pow_one]
    exact ENNReal.ofReal_ne_top
  rw [boundedSpectralRadius_eq, boundedSpectralRadius_eq_linftySpectralRadius h1]
  refine linftySpectralRadius_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [hnorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity),
    ENNReal.rpow_one]

end FiniteSizeRateOneWitness

end CountableSkeleton

end PricedGrammars
