/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawFamily
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.LocalSurvivalIrreducible
import PricedGrammars.Countable.ThresholdRate

/-!
# An irreducible chain with doubling and returns indexed by an event sequence: the local rate

An *event sequence* `ev : ℕ → Bool` marks the stages `t` at which something happens. The local
chain `R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ | ⟨R_0⟩` carries the local law: the doubling has
probability `9/10` at a stage with an event and `2^{−(t+3)}` otherwise, the return to `R_0`
probability `2^{−(t+5)}`, and the pass and `a` share the rest equally. Every rule returns to `R_0`
and `R_0` reaches every rule, so the mean matrix is irreducible and the local rate is the same at
every rule. At an event the doubling has mean `9/5`, so the local rate is at least `9/5`; with no
event every row sum of the mean matrix is at most `4/5`, so the local rate is at most one. Hence
the local rate is at most one exactly when no stage carries an event, and the law survives locally
exactly when some stage does.

## Main definitions

* `CountableSkeleton.EventChainWitness.localChain` — the local chain.
* `CountableSkeleton.EventChainWitness.localLaw` — the local law of an event sequence.

## Main results

* `EventChainWitness.isIrreducible_meanMatrix_localLaw` — the mean matrix is irreducible.
* `EventChainWitness.forall_localRate_localLaw_le_one_iff`,
  `EventChainWitness.localRate_localLaw_le_one_iff` — the local rate is at most one at every
  rule, resp. at any one rule, iff no stage carries an event.
* `EventChainWitness.hasLocalSurvival_localLaw_iff` — local survival at any rule iff some stage
  carries an event.
* `EventChainWitness.meanMatrix_smul_one_le`, `EventChainWitness.le_meanMatrix_self_of_event` —
  row sums at most `4/5` at a stage without event, a diagonal entry at least `9/5` at an event.
* `EventChainWitness.isPositiveLaw_localLaw`, `productive_localChain`,
  `refsBoundedBy_two_localChain` — the law is strictly positive, every rule is productive and
  every production has at most two references.

## Modeling decisions

* **Productions `Fin 4`.** `0` the pass, `1` the terminal `a`, `2` the doubling, `3` the return;
  the skeleton does not depend on the event sequence, only the law does.
* **Probabilities as reals.** The rows are `ENNReal.ofReal` of real expressions.

## Scope

One skeleton and one family of laws; the event sequence is arbitrary. Nothing here formalises
computability or the arithmetical hierarchy: no degree and no completeness is claimed. The local
rate is bounded, not computed.

## Tags

witness, countable skeleton, event sequence, local rate, convergence norm, irreducible kernel,
local survival
-/

@[expose] public section

noncomputable section

open Finset Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

/-- The reference multisets of the local chain at `R_t`: `0` the pass `⟨R_{t+1}⟩`, `1` the terminal
`a`, `2` the doubling `⟨R_t⟩⟨R_t⟩`, `3` the return `⟨R_0⟩`. -/
def localMult (t : ℕ) : Fin 4 → ℕ →₀ ℕ
  | 0 => Finsupp.single (t + 1) 1
  | 1 => 0
  | 2 => Finsupp.single t 2
  | 3 => Finsupp.single 0 1

/-- **The local chain**: `R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ | ⟨R_0⟩` on rules `ℕ`, productions
`Fin 4` in this order. -/
abbrev localChain : CountableSkeleton ℕ where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := ⟨0⟩
  mult t p := localMult t p

/-- The probability of the doubling at stage `t`: `9/10` at an event, `2^{−(t+3)}` otherwise. -/
def localDouble (ev : ℕ → Bool) (t : ℕ) : ℝ := if ev t then 9 / 10 else ((2 : ℝ) ^ (t + 3))⁻¹

/-- The probability of the return at stage `t`: `2^{−(t+5)}`. -/
def localReturn (t : ℕ) : ℝ := ((2 : ℝ) ^ (t + 5))⁻¹

theorem localReturn_pos (t : ℕ) : 0 < localReturn t := by unfold localReturn; positivity

theorem localReturn_le (t : ℕ) : localReturn t ≤ 1 / 32 := by
  unfold localReturn
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  calc (1 / 32 : ℝ)⁻¹ = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ (t + 5) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem localDouble_pos (ev : ℕ → Bool) (t : ℕ) : 0 < localDouble ev t := by
  unfold localDouble; split_ifs <;> positivity

theorem localDouble_le (ev : ℕ → Bool) (t : ℕ) : localDouble ev t ≤ 9 / 10 := by
  unfold localDouble
  split_ifs
  · exact le_rfl
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (9 / 10 : ℝ)⁻¹ ≤ 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem localDouble_le_of_false (ev : ℕ → Bool) {t : ℕ} (h : ev t = false) :
    localDouble ev t ≤ 1 / 8 := by
  unfold localDouble
  rw [if_neg (by simp [h]), inv_le_comm₀ (by positivity) (by norm_num)]
  calc (1 / 8 : ℝ)⁻¹ = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (t + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The probabilities of the local law at `R_t`: the doubling and the return as above, the pass
and `a` sharing the rest equally. -/
def localProb (ev : ℕ → Bool) (t : ℕ) : Fin 4 → ℝ
  | 0 => (1 - localDouble ev t - localReturn t) / 2
  | 1 => (1 - localDouble ev t - localReturn t) / 2
  | 2 => localDouble ev t
  | 3 => localReturn t

theorem localProb_pos (ev : ℕ → Bool) (t : ℕ) (p : Fin 4) : 0 < localProb ev t p := by
  have h1 := localDouble_le ev t
  have h2 := localReturn_le t
  fin_cases p <;> simp only [localProb] <;>
    linarith [localDouble_pos ev t, localReturn_pos t]

/-- **The local law** of an event sequence on the local chain. -/
def localLaw (ev : ℕ → Bool) : localChain.ProperLaw where
  productionLaw t := (⟨fun p : Fin 4 => ENNReal.ofReal (localProb ev t p),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => (localProb_pos ev t p).le,
        Fin.sum_univ_four]
      simp only [localProb]
      rw [← ENNReal.ofReal_one]
      congr 1
      ring)⟩ : PMF (Fin 4))

theorem localLaw_rows (ev : ℕ → Bool) (t : ℕ) (p : Fin 4) :
    (localLaw ev).rows t p = ENNReal.ofReal (localProb ev t p) := rfl

/-- The local law is strictly positive. -/
theorem isPositiveLaw_localLaw (ev : ℕ → Bool) : IsPositiveLaw (localLaw ev) := fun t p =>
  ENNReal.ofReal_pos.mpr (localProb_pos ev t p)

/-- Every rule of the local chain is productive (each has the terminal production). -/
theorem productive_localChain : localChain.Productive := fun _ =>
  IsProductive.step (G := localChain) (1 : Fin 4) fun _ h => absurd rfl h

/-- Every production of the local chain has at most two references. -/
theorem refsBoundedBy_two_localChain : localChain.RefsBoundedBy 2 := by
  intro t p
  fin_cases p <;> simp [refCount, localMult, Finsupp.degree_single]

/-- A production contributes its own term to the mean matrix of the local law. -/
theorem le_meanMatrix_localLaw (ev : ℕ → Bool) (t S : ℕ) (p : Fin 4) :
    ENNReal.ofReal (localProb ev t p) * (localMult t p S : ℝ≥0∞) ≤
      localChain.meanMatrix (localLaw ev).rows t S :=
  ENNReal.le_tsum (f := fun p : Fin 4 => (localLaw ev).rows t p * (localMult t p S : ℝ≥0∞)) p

theorem meanMatrix_localLaw_ne_zero (ev : ℕ → Bool) (t S : ℕ) (p : Fin 4)
    (h : localMult t p S ≠ 0) : localChain.meanMatrix (localLaw ev).rows t S ≠ 0 := by
  refine (lt_of_lt_of_le ?_ (le_meanMatrix_localLaw ev t S p)).ne'
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (localProb_pos ev t p)).ne'
    (by exact_mod_cast h)

/-- **The mean matrix of the local law is irreducible**: every rule returns to `R_0`, which reaches
every rule along the passes. -/
theorem isIrreducible_meanMatrix_localLaw (ev : ℕ → Bool) :
    (localChain.meanMatrix (localLaw ev).rows).IsIrreducible := by
  set K := localChain.meanMatrix (localLaw ev).rows
  have hret : ∀ i, K i 0 ≠ 0 := fun i =>
    meanMatrix_localLaw_ne_zero ev i 0 3 (by simp [localMult])
  have hpass : ∀ j, Relation.ReflTransGen (fun a b => K a b ≠ 0) 0 j := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      exact ih.tail (meanMatrix_localLaw_ne_zero ev j (j + 1) 0 (by simp [localMult]))
  exact fun i j =>
    (Relation.TransGen.single (r := fun a b => K a b ≠ 0) (hret i)).trans_left (hpass j)

theorem tsum_localMult (t : ℕ) (p : Fin 4) :
    ∑' S, (localMult t p S : ℝ≥0∞) = ((localMult t p).degree : ℝ≥0∞) := by
  fin_cases p <;> simp only [localMult]
  · rw [tsum_eq_single (t + 1) fun S hS => by simp [Ne.symm hS]]; simp
  · simp
  · rw [tsum_eq_single t fun S hS => by simp [Ne.symm hS]]; simp
  · rw [tsum_eq_single 0 fun S hS => by simp [Ne.symm hS]]; simp

/-- **The row sums of the local law**: `(M𝟙)(R_t) = 1/2 + (3 dbl_t + rt_t)/2`, with `dbl_t` and
`rt_t` the probabilities of the doubling and the return at `R_t`. -/
theorem meanMatrix_smul_one_localLaw (ev : ℕ → Bool) (t : ℕ) :
    (localChain.meanMatrix (localLaw ev).rows • (1 : ℕ → ℝ≥0∞)) t =
      ENNReal.ofReal (1 / 2 + (3 * localDouble ev t + localReturn t) / 2) := by
  rw [meanMatrix_smul_apply_eq_tsum_tsum]
  simp_rw [Pi.one_apply, mul_one, ENNReal.tsum_mul_left]
  change ∑' p : Fin 4, (localLaw ev).rows t p * ∑' S, (localMult t p S : ℝ≥0∞) = _
  simp_rw [tsum_localMult, localLaw_rows]
  rw [tsum_fintype, Fin.sum_univ_four]
  simp only [localMult, Fin.isValue, Finsupp.degree_single, map_zero, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, mul_one, mul_zero, add_zero]
  have h1 := localProb_pos ev t
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (h1 2).le,
    ← ENNReal.ofReal_add (h1 0).le (by nlinarith [h1 2]),
    ← ENNReal.ofReal_add (by nlinarith [h1 0, h1 2]) (h1 3).le]
  congr 1
  simp only [localProb]
  ring

/-- **At a stage without event the row sum of the mean matrix of the local law is at most `4/5`.**
-/
theorem meanMatrix_smul_one_le (ev : ℕ → Bool) {t : ℕ} (h : ev t = false) :
    (localChain.meanMatrix (localLaw ev).rows • (1 : ℕ → ℝ≥0∞)) t ≤ ENNReal.ofReal (4 / 5) := by
  rw [meanMatrix_smul_one_localLaw]
  exact ENNReal.ofReal_le_ofReal (by linarith [localDouble_le_of_false ev h, localReturn_le t])

/-- **At a stage with an event the doubling has mean `9/5`**: `M(R_t, R_t) ≥ 9/5` for the mean
matrix `M` of the local law. -/
theorem le_meanMatrix_self_of_event (ev : ℕ → Bool) {t : ℕ} (h : ev t = true) :
    ENNReal.ofReal (9 / 5) ≤ localChain.meanMatrix (localLaw ev).rows t t := by
  refine le_trans (le_of_eq ?_) (le_meanMatrix_localLaw ev t t 2)
  simp only [localProb, localDouble, h, if_true, localMult, Finsupp.single_eq_same,
    Nat.cast_ofNat]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **The local law has local rate at most one at every rule iff no stage carries an event.** -/
theorem forall_localRate_localLaw_le_one_iff (ev : ℕ → Bool) :
    (∀ R, localChain.localRate (localLaw ev).rows R ≤ 1) ↔ ∀ t, ev t = false := by
  constructor
  · intro hle t
    by_contra hne
    have hev : ev t = true := by simpa using hne
    have hge : ENNReal.ofReal (9 / 5) ≤ localChain.localRate (localLaw ev).rows t :=
      NonnegKernel.le_convergenceNorm_of_frequently one_ne_zero ENNReal.one_ne_top
        (Eventually.frequently (Eventually.of_forall fun n => by
          rw [one_mul]
          exact le_trans (pow_le_pow_left₀ (by positivity) (le_meanMatrix_self_of_event ev hev) n)
            (NonnegKernel.apply_self_pow_le_pow_apply _ t n)))
    have := (hge.trans (hle t))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
    norm_num at this
  · intro hno R
    refine NonnegKernel.convergenceNorm_le_of_smul_le (x := 1) (fun t => ?_) one_ne_zero
      ENNReal.one_ne_top
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (meanMatrix_smul_one_le ev (hno t)).trans
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))

/-- **The local rate of the local law at any one rule is at most one iff no stage carries an
event**: the kernel is irreducible, so the local rate is the same at every rule. -/
theorem localRate_localLaw_le_one_iff (ev : ℕ → Bool) (R : ℕ) :
    localChain.localRate (localLaw ev).rows R ≤ 1 ↔ ∀ t, ev t = false := by
  rw [← forall_localRate_localLaw_le_one_iff]
  refine ⟨fun h S => ?_, fun h => h R⟩
  rwa [localRate, (isIrreducible_meanMatrix_localLaw ev).convergenceNorm_eq S R]

/-- **Local survival of the local law at any one rule iff some stage carries an event.** -/
theorem hasLocalSurvival_localLaw_iff (ev : ℕ → Bool) (R : ℕ) :
    localChain.HasLocalSurvival (localLaw ev).rows R ↔ ∃ t, ev t = true := by
  rw [hasLocalSurvival_iff_one_lt_localRate productive_localChain (isPositiveLaw_localLaw ev)
    (isIrreducible_meanMatrix_localLaw ev), ← not_le, localRate_localLaw_le_one_iff]
  simp

end EventChainWitness

end CountableSkeleton

end PricedGrammars
