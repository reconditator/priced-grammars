/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Pricing.PoleOrder
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar

/-!
# A witness: at a reducible subcritical law the depth tail need not be of order `ρ^n`

On the linear skeleton `A → ⟨A⟩ | ⟨B⟩ | a`, `B → ⟨B⟩ | b` (rule `0` is `A`), the law read at
`(1/2, 1/4, 1/4)` on `A` and `(β, 1 − β)` on `B` has mean matrix `[[1/2, 1/4], [0, β]]`: `B` never
reaches `A`, so the mean matrix is not irreducible, and for `0 ≤ β ≤ 1/2` its spectral radius is
`ρ = 1/2`. Two values of `β` locate where the exact exponential rate of the depth tail stops.

* At `β = 1/2` the two components `{A}` and `{B}` have the same radius and sit in a chain. The
  probability that a derivation from `A` has a node at depth `n` is exactly `(1/2)^n (1 + n/2)`:
  no constant multiple of `ρ^n` bounds it from above. No strictly positive left vector of the mean
  matrix at `ρ` exists.
* At `β = 1/4` the vector `(1, 1)` is a strictly positive left vector at `ρ`, so every hypothesis
  of the two-sided bound except irreducibility holds. The probability that a derivation from `B`
  has a node at depth `n` is exactly `(1/4)^n = ρ^{2n}`: no positive constant multiple of `ρ^n`
  bounds it from below.

## Main definitions

* `ReducibleSurvivalRateWitness.chainPair` — the skeleton `A → ⟨A⟩ | ⟨B⟩ | a`, `B → ⟨B⟩ | b`.
* `ReducibleSurvivalRateWitness.chainPairLaw` — the law `(1/2, 1/4, 1/4)`, `(β, 1 − β)` on it.

## Main results

* `ReducibleSurvivalRateWitness.realRadius_chainPairLaw` — `ρ = 1/2` for `0 ≤ β ≤ 1/2`.
* `ReducibleSurvivalRateWitness.not_isIrreducible_chainPairLaw` — the mean matrix is not
  irreducible, at every `β`.
* `ReducibleSurvivalRateWitness.tail_start_eq` — at `β = 1/2`, the depth tail is
  `(1/2)^n (1 + n/2)` from `A` and `(1/2)^n` from `B`, at every `n`.
* `ReducibleSurvivalRateWitness.tail_second_eq` — at `β = 1/4`, the depth tail is
  `2 (1/2)^n − (1/4)^n` from `A` and `(1/4)^n` from `B`, at every `n`.
* `ReducibleSurvivalRateWitness.leftVector_slower` — at `β = 1/4`, `(1, 1) M_Q = (1/2)(1, 1)`.
* `ReducibleSurvivalRateWitness.not_exists_leftVector_half` — at `β = 1/2`, no strictly positive
  `u` has `u M_Q = (1/2) u`.
* `ReducibleSurvivalRateWitness.poleOrder_chainPairLaw` — the pole order at `A` is `2` at
  `β = 1/2` and `1` at `β = 1/4`; the components are `{A}` and `{B}`, with `B` strictly below `A`
  (`ReducibleSurvivalRateWitness.component_chainPair`).
* `ReducibleSurvivalRateWitness.not_twoSided` — at `β = 1/2` and at `β = 1/4`, at a proper law,
  `ρ = 1/2`, the mean matrix is not irreducible, and no constants `c₁ > 0` and `c₂` give
  `c₁ ρ^n ≤ Q_R(a node at depth n) ≤ c₂ ρ^n` at both rules for all large `n`.

## Modeling decisions

* The laws here are laws that are read on the skeleton: both are subcritical (`ρ = 1/2`), and
  `β` is the probability that `B` stays.
* "A node at depth `n`" is `n < DerivationLaw.height τ`, and its probability is the mass of those
  derivations under `Skeleton.rowsLaw`, as in `Skeleton.tsum_lt_height_rowsLaw_le_and_isTheta`.
  The tails are read through `Skeleton.toReal_tsum_lt_height_rowsLaw` as the survival vector
  `𝟙 − 𝔉_Q^n(0)` of the generating map, whose orbit is solved in closed form.
* The spectral radius is bounded below by the radius `1/2` of the component `{A}`
  (`Matrix.componentRadius_singleton`) and above by `Matrix.realRadius_le_of_mulVec_le` at the
  vectors `(1, 4(c − 1/2))` for every `c > 1/2`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

This module is a witness: one hand-built skeleton with two laws read on it; nothing here is a
result about every grammar. It bounds `Skeleton.tsum_lt_height_rowsLaw_le_and_isTheta`, whose
hypotheses are: a proper law, `0 < ρ < 1`, and a strictly positive `u` with
`u M_Q = ρ u`; its two-sided clause adds irreducibility of `M_Q`.
* At `β = 1/2` (`not_twoSided`, `tail_start_eq`): a proper and strictly positive law,
  `0 < ρ < 1` hold; irreducibility fails and no strictly positive left vector exists
  (`not_exists_leftVector_half`), so the witness refutes the two-sided clause with irreducibility
  dropped, not the statement with only irreducibility dropped.
* At `β = 1/4` (`not_twoSided`, `tail_second_eq`, `leftVector_slower`): a proper and
  strictly positive law, `0 < ρ < 1` and `u = (1, 1)` all hold; only irreducibility fails, and
  the lower side of the two-sided clause fails at `B`. The upper side holds there, as the
  one-sided clause of that statement gives.
* No statement is made about laws other than these two. The pole order `2` at `β = 1/2` and the
  factor `1 + n/2` of the tail are proved side by side; no theorem here derives one from the
  other.

## Tags

witness, subcritical branching, reducible mean matrix, derivation height
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.ReducibleSurvivalRateWitness

open Skeleton

/-- **The skeleton** `A → ⟨A⟩ | ⟨B⟩ | a`, `B → ⟨B⟩ | b` on `Fin 2` (`A = 0`, `B = 1`): at `A`
production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is `a`; at `B` production `0` is `⟨B⟩`, `1` is `b`. -/
def chainPair : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 ∧ p.val = 0 ∧ S = 0 then 1 else if R = 0 ∧ p.val = 1 ∧ S = 1 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law read on `chainPair`: `(1/2, 1/4, 1/4)` at `A` and `(β, 1 − β)` at `B`, where `β` is
the probability that `B` stays. -/
def chainPairLaw (β : ℝ) : chainPair.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 1 / 2 else 1 / 4) else (if p.val = 0 then β else 1 - β)

/-- A sum over the productions of `A` in the skeleton `chainPair`. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : chainPair.Production 0 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three (f := f)

/-- A sum over the productions of `B` in the skeleton `chainPair`. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : chainPair.Production 1 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

/-- The mean matrix of the law `chainPairLaw` on the skeleton `chainPair`: `A` stays with mean `1/2`
and moves to `B` with mean `1/4`; `B` stays with mean `β` and never reaches `A`. -/
theorem meanMatrix_chainPairLaw (β : ℝ) :
    chainPair.meanMatrix (chainPairLaw β) = !![1 / 2, 1 / 4; 0, β] := by
  ext R S
  rw [meanMatrix_apply]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · rw [sum_production_zero]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> simp [chainPair, chainPairLaw]
  · rw [sum_production_one]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> simp [chainPair, chainPairLaw]

/-- The entries of the mean matrix of the law `chainPairLaw` on the skeleton `chainPair` are
nonnegative when `0 ≤ β`. -/
theorem meanMatrix_chainPairLaw_nonneg {β : ℝ} (hβ : 0 ≤ β) (i j : Fin 2) :
    0 ≤ chainPair.meanMatrix (chainPairLaw β) i j := by
  rw [meanMatrix_chainPairLaw]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> norm_num [hβ]

/-- Every rule of the skeleton `chainPair` is productive: each has a terminal production. -/
theorem productive_chainPair : chainPair.Productive := fun R => by
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · exact IsProductive.step (G := chainPair) (R := 0) ⟨2, by decide⟩ fun S hS => by
      simp [chainPair] at hS
  · exact IsProductive.step (G := chainPair) (R := 1) ⟨1, by decide⟩ fun S hS => by
      simp [chainPair] at hS

/-- The law `chainPairLaw` on the skeleton `chainPair` is proper for `0 ≤ β ≤ 1`. -/
theorem isProperLaw_chainPairLaw {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    chainPair.IsProperLaw (chainPairLaw β) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold chainPairLaw
    split <;> split <;> linarith
  · rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
    · rw [sum_production_zero]
      simp [chainPairLaw]
      norm_num
    · rw [sum_production_one]
      simp [chainPairLaw]

/-- The law `chainPairLaw` on the skeleton `chainPair` is strictly positive for `0 < β < 1`. -/
theorem isPositiveLaw_chainPairLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    chainPair.IsPositiveLaw (chainPairLaw β) := fun R p => by
  unfold chainPairLaw
  split <;> split <;> linarith

/-- The generating map of the law `chainPairLaw` on the skeleton `chainPair`, at every `β` where its
entries are nonnegative: `𝔉(x) = (x_A/2 + x_B/4 + 1/4, β x_B + 1 − β)`. -/
theorem evalReal_chainPairLaw {β : ℝ} (hQ : ∀ R p, 0 ≤ chainPairLaw β R p) (x : Fin 2 → ℝ) :
    (chainPair.offspringSystem (chainPairLaw β) hQ).evalReal x =
      ![1 / 2 * x 0 + 1 / 4 * x 1 + 1 / 4, β * x 1 + (1 - β)] := by
  ext R
  rw [MonotonePolySystem.evalReal]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · refine (Fin.sum_univ_three _).trans ?_
    simp [offspringSystem, chainPair, chainPairLaw]
  · refine (Fin.sum_univ_two _).trans ?_
    simp [offspringSystem, chainPair, chainPairLaw]

/-- **The spectral radius is `1/2`** for the law `chainPairLaw` on the skeleton `chainPair` at
`0 ≤ β ≤ 1/2`: the component `{A}` has radius `1/2`, the component `{B}` has radius `β`. -/
theorem realRadius_chainPairLaw {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) :
    (chainPair.meanMatrix (chainPairLaw β)).realRadius = 1 / 2 := by
  have hnn := meanMatrix_chainPairLaw_nonneg hβ0
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) ?_
  · refine Matrix.realRadius_le_of_mulVec_le (v := ![1, 4 * (c - 1 / 2)]) hnn (fun i => ?_)
      (by linarith) fun i => ?_
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · simp
      · simp
        linarith
    · rw [meanMatrix_chainPairLaw]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith
  · have h := Matrix.componentRadius_le_realRadius hnn {0}
    rw [Matrix.componentRadius_singleton hnn, meanMatrix_chainPairLaw] at h
    rw [meanMatrix_chainPairLaw]
    simpa using h

/-- **The mean matrix is not irreducible**, at every `β`: `B` never reaches `A`. -/
theorem not_isIrreducible_chainPairLaw (β : ℝ) :
    ¬ (chainPair.meanMatrix (chainPairLaw β)).IsIrreducible := by
  intro h
  have hpow : ∀ k : ℕ, (chainPair.meanMatrix (chainPairLaw β) ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, meanMatrix_chainPairLaw]
      simp
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).1 h 1 0
  rw [hpow k] at hk
  exact lt_irrefl 0 hk

/-- The survival vector `𝟙 − 𝔉^n(0)` of the law `chainPairLaw` on the skeleton `chainPair` at
`β = 1/2`: `((1/2)^n (1 + n/2), (1/2)^n)`. -/
theorem one_sub_iterate_evalReal_half (hQ : ∀ R p, 0 ≤ chainPairLaw (1 / 2) R p) (n : ℕ) :
    1 - (chainPair.offspringSystem (chainPairLaw (1 / 2)) hQ).evalReal^[n] 0 =
      ![(1 / 2 : ℝ) ^ n * (1 + n / 2), (1 / 2 : ℝ) ^ n] := by
  induction n with
  | zero => ext R; rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp
  | succ n ih =>
    have h : (chainPair.offspringSystem (chainPairLaw (1 / 2)) hQ).evalReal^[n] 0 =
        ![1 - (1 / 2 : ℝ) ^ n * (1 + n / 2), 1 - (1 / 2 : ℝ) ^ n] := by
      ext R
      have hR := congrFun ih R
      rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp at hR ⊢ <;> linarith
    rw [Function.iterate_succ_apply', h, evalReal_chainPairLaw]
    ext R
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp <;> ring

/-- The survival vector `𝟙 − 𝔉^n(0)` of the law `chainPairLaw` on the skeleton `chainPair` at
`β = 1/4`: `(2 (1/2)^n − (1/4)^n, (1/4)^n)`. -/
theorem one_sub_iterate_evalReal_quarter (hQ : ∀ R p, 0 ≤ chainPairLaw (1 / 4) R p) (n : ℕ) :
    1 - (chainPair.offspringSystem (chainPairLaw (1 / 4)) hQ).evalReal^[n] 0 =
      ![2 * (1 / 2 : ℝ) ^ n - (1 / 4 : ℝ) ^ n, (1 / 4 : ℝ) ^ n] := by
  induction n with
  | zero => ext R; rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> norm_num
  | succ n ih =>
    have h : (chainPair.offspringSystem (chainPairLaw (1 / 4)) hQ).evalReal^[n] 0 =
        ![1 - (2 * (1 / 2 : ℝ) ^ n - (1 / 4 : ℝ) ^ n), 1 - (1 / 4 : ℝ) ^ n] := by
      ext R
      have hR := congrFun ih R
      rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp at hR ⊢ <;> linarith
    rw [Function.iterate_succ_apply', h, evalReal_chainPairLaw]
    ext R
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp <;> ring

/-- **The depth tail at `β = 1/2`**: under the law `chainPairLaw` on the skeleton `chainPair`, from
`A` a derivation has a node at depth `n` with probability exactly `(1/2)^n (1 + n/2)`, and from `B`
with probability `(1/2)^n`. -/
theorem tail_start_eq (hQ : chainPair.IsProperLaw (chainPairLaw (1 / 2))) (n : ℕ) :
    (∑' τ : chainPair.Derivation 0, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 2)) hQ) τ else 0).toReal =
      (1 / 2 : ℝ) ^ n * (1 + n / 2) ∧
    (∑' τ : chainPair.Derivation 1, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 2)) hQ) τ else 0).toReal =
      (1 / 2 : ℝ) ^ n := by
  have hρ : (chainPair.meanMatrix (chainPairLaw (1 / 2))).realRadius < 1 := by
    rw [realRadius_chainPairLaw (by norm_num) le_rfl]
    norm_num
  rw [toReal_tsum_lt_height_rowsLaw hQ hρ,
    toReal_tsum_lt_height_rowsLaw hQ hρ, one_sub_iterate_evalReal_half]
  simp

/-- **The depth tail at `β = 1/4`**: under the law `chainPairLaw` on the skeleton `chainPair`, from
`A` a derivation has a node at depth `n` with probability exactly `2 (1/2)^n − (1/4)^n`, and from
`B` with probability `(1/4)^n`. -/
theorem tail_second_eq (hQ : chainPair.IsProperLaw (chainPairLaw (1 / 4))) (n : ℕ) :
    (∑' τ : chainPair.Derivation 0, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 4)) hQ) τ else 0).toReal =
      2 * (1 / 2 : ℝ) ^ n - (1 / 4 : ℝ) ^ n ∧
    (∑' τ : chainPair.Derivation 1, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 4)) hQ) τ else 0).toReal =
      (1 / 4 : ℝ) ^ n := by
  have hρ : (chainPair.meanMatrix (chainPairLaw (1 / 4))).realRadius < 1 := by
    rw [realRadius_chainPairLaw (by norm_num) (by norm_num)]
    norm_num
  rw [toReal_tsum_lt_height_rowsLaw hQ hρ,
    toReal_tsum_lt_height_rowsLaw hQ hρ, one_sub_iterate_evalReal_quarter]
  simp

/-- **A positive left vector at `β = 1/4`**: `(1, 1) M_Q = (1/2)(1, 1)`. Here `M_Q` is the mean
matrix of the law `chainPairLaw` on the skeleton `chainPair`. -/
theorem leftVector_slower : (![1, 1] : Fin 2 → ℝ) ᵥ* chainPair.meanMatrix (chainPairLaw (1 / 4)) =
    (1 / 2 : ℝ) • ![1, 1] := by
  rw [meanMatrix_chainPairLaw]
  ext j
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- **No positive left vector at `β = 1/2`**: no strictly positive `u` has `u M_Q = (1/2) u`, `M_Q`
the mean matrix of the law `chainPairLaw` on the skeleton `chainPair`. -/
theorem not_exists_leftVector_half :
    ¬ ∃ u : Fin 2 → ℝ, (∀ R, 0 < u R) ∧
      u ᵥ* chainPair.meanMatrix (chainPairLaw (1 / 2)) = (1 / 2 : ℝ) • u := by
  rintro ⟨u, hu, hum⟩
  have h := congrFun hum 1
  rw [meanMatrix_chainPairLaw] at h
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
  linarith [hu 0]

/-- **The two-sided bound fails without irreducibility.** At `β = 1/2` and at `β = 1/4` the law
`chainPairLaw` on the skeleton `chainPair` is proper with spectral radius `1/2` and a mean matrix
that is not irreducible, and there are no constants `c₁ > 0` and `c₂` with
`c₁ ρ^n ≤ Q_R(a node at depth n) ≤ c₂ ρ^n` at both rules for all large `n`: at `β = 1/2` the tail
from `A` is `ρ^n (1 + n/2)`, above every `c₂ ρ^n`; at `β = 1/4` the tail from `B` is `ρ^{2n}`, below
every `c₁ ρ^n`. -/
theorem not_twoSided (β : ℝ) (hβ : β = 1 / 2 ∨ β = 1 / 4)
    (hQ : chainPair.IsProperLaw (chainPairLaw β)) :
    let ρ := (chainPair.meanMatrix (chainPairLaw β)).realRadius
    let surv : Fin 2 → ℕ → ℝ := fun R n => (∑' τ : chainPair.Derivation R,
      if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw β) hQ) τ else 0).toReal
    ρ = 1 / 2 ∧ ¬ (chainPair.meanMatrix (chainPairLaw β)).IsIrreducible ∧
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
      ∀ᶠ n in atTop, ∀ R, c₁ * ρ ^ n ≤ surv R n ∧ surv R n ≤ c₂ * ρ ^ n := by
  intro ρ surv
  have hρ : ρ = 1 / 2 := by
    rcases hβ with rfl | rfl
    · exact realRadius_chainPairLaw (by norm_num) le_rfl
    · exact realRadius_chainPairLaw (by norm_num) (by norm_num)
  refine ⟨hρ, not_isIrreducible_chainPairLaw β, ?_⟩
  rintro ⟨c₁, c₂, hc₁, h⟩
  rcases hβ with rfl | rfl
  · obtain ⟨n, hn, hn2⟩ :=
      (h.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * c₂))).exists
    have hle : surv 0 n ≤ c₂ * ρ ^ n := (hn 0).2
    rw [show surv 0 n = _ from (tail_start_eq hQ n).1, hρ, mul_comm c₂] at hle
    have := le_of_mul_le_mul_left hle (pow_pos (by norm_num) n)
    linarith
  · obtain ⟨n, hn, hn2⟩ := (h.and ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually (gt_mem_nhds hc₁))).exists
    have hle : c₁ * ρ ^ n ≤ surv 1 n := (hn 1).1
    rw [show surv 1 n = _ from (tail_second_eq hQ n).2, hρ,
      show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow] at hle
    have := lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hn2 (pow_pos (by norm_num) n))
    exact lt_irrefl _ this

/-- In the dependency graph of `chainPair`, `B` reaches only `B`. -/
theorem reach_one {S : Fin 2} (h : Condensation.ReachByStep chainPair 1 S) : S = 1 := by
  have hstep : ∀ T U : Fin 2, T = 1 → Condensation.Refs chainPair T U → U = 1 := by
    rintro T U rfl ⟨p, hp⟩
    by_contra hU
    exact hp (by simp [chainPair, hU])
  induction h with
  | single h => exact hstep 1 _ rfl h
  | tail _ h ih => exact hstep _ _ ih h

open Classical in
/-- The components of `chainPair` are `{A}` and `{B}`, and `B` alone lies strictly below `A`. -/
theorem component_chainPair :
    Condensation.component chainPair 0 = {0} ∧ Condensation.component chainPair 1 = {1} ∧
    (Finset.univ.filter fun S => Condensation.StrictlyBelow chainPair S 0) = {1} ∧
    (Finset.univ.filter fun S => Condensation.StrictlyBelow chainPair S 1) = ∅ := by
  have h01 : Condensation.ReachByStep chainPair 0 1 :=
    Relation.TransGen.single ⟨⟨1, by decide⟩, by simp [chainPair]⟩
  have h10 : ¬ Condensation.ReachByStep chainPair 1 0 := fun h => by
    have := reach_one h
    exact absurd this (by decide)
  have hc0 : Condensation.component chainPair 0 = {0} := by
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
    · simp
    · simp [h10]
  have hc1 : Condensation.component chainPair 1 = {1} := by
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
    · simp [h10]
    · simp
  refine ⟨hc0, hc1, ?_, ?_⟩
  · ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Condensation.StrictlyBelow, hc0]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
    · simp
    · simp [h01]
  · ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      Condensation.StrictlyBelow, hc1, iff_false, not_and, Finset.mem_singleton]
    exact fun h => not_not.2 (reach_one h)

/-- **The pole order at `A`** of the law `chainPairLaw` on the skeleton `chainPair` is `2` at
`β = 1/2`, where both components have radius `ρ = 1/2`, and `1` at `β = 1/4`, where only `{A}` does.
-/
theorem poleOrder_chainPairLaw :
    chainPair.poleOrder (chainPairLaw (1 / 2)) 0 = 2 ∧
      chainPair.poleOrder (chainPairLaw (1 / 4)) 0 = 1 := by
  obtain ⟨hc0, hc1, hb0, hb1⟩ := component_chainPair
  have hbr : ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 →
      chainPair.radiusBracket (chainPairLaw β) {0} = 1 ∧
      chainPair.radiusBracket (chainPairLaw β) {1} = if β = 1 / 2 then 1 else 0 := by
    intro β hβ0 hβ
    have hnn := meanMatrix_chainPairLaw_nonneg hβ0
    unfold radiusBracket
    rw [Matrix.componentRadius_singleton hnn, Matrix.componentRadius_singleton hnn,
      realRadius_chainPairLaw hβ0 hβ, meanMatrix_chainPairLaw]
    simp
  have hpo : ∀ β : ℝ, chainPair.poleOrder (chainPairLaw β) 0 =
      chainPair.radiusBracket (chainPairLaw β) {0} +
        chainPair.radiusBracket (chainPairLaw β) {1} := by
    intro β
    rw [poleOrder_eq, hc0]
    simp only [hb0, Finset.sup_singleton]
    rw [poleOrder_eq, hc1, hb1, Finset.sup_empty]
    rfl
  constructor
  · rw [hpo, (hbr _ (by norm_num) le_rfl).1, (hbr _ (by norm_num) le_rfl).2]
    simp
  · rw [hpo, (hbr _ (by norm_num) (by norm_num)).1, (hbr _ (by norm_num) (by norm_num)).2]
    norm_num

end PricedGrammars.ReducibleSurvivalRateWitness
