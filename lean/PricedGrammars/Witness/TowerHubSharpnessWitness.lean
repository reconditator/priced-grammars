/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Witness.ClusterFamilyWitness

/-!
# The tower hub: the Newton overshoot constant `μ/(2μ+1)` is attained in the limit

The tower hub `towerHub k` is a two-rule skeleton on `Fin 2`. Rule `0` (the hub) has `k + 3`
productions: the first `k + 2` reference the hub once each, the last references rule `1` (the leaf)
`k² + 3k + 1` times. Rule `1` has `k + 3` productions, none of which references anything. At the
unit charge and equal shares the leaf has solved charge `1`, so the last production of the hub has
the fixed production charge `(k+1)(k+2)` — a large terminal — and the hub has solved charge
`(k+1)(k+3)`.

From the state `x` equal to `(1+μ)·Γ̄` at the hub and to `Γ̄` at the leaf, `μ ≥ 0`, one Newton step
lands at the hub at exactly `Γ̄·(1 + μ²P/((2μ+1)P + E))`, with `P = (k+3)²(k+1)³` and `E` a
polynomial of degree `4` in `k + 1` with nonnegative coefficients. Its relative overshoot therefore
tends to `μ²/(2μ+1)` as `k → ∞`, which is the upper envelope of a Newton step at any charge: the
constant `μ/(2μ+1)` of that envelope cannot be lowered.

## Main results

* `TowerHubSharpness.towerHub_isAdmissibleGrammar` — the tower hub is admissible at the hub at the
  unit charge.
* `TowerHubSharpness.towerHub_isNonnegFixedPoint` — `towerSolvedCharge k` is its solved charge at
  the unit charge and equal shares.
* `TowerHubSharpness.towerHub_isSupersolution` — `towerX k μ` is a supersolution for `μ ≥ 0`.
* `TowerHubSharpness.errorNorm_towerX` — its error norm is then `μ`.
* `TowerHubSharpness.newtonStep_towerX_zero` — the closed form of the Newton step at the hub.
* `TowerHubSharpness.exists_sharp_overshoot` — for every `μ > 0` and `ε > 0` an admissible grammar
  at the unit charge and equal shares, with a supersolution at error norm `μ`, whose Newton step
  has error norm at least `(μ/(2μ+1) − ε)·μ`.

## Modeling decisions

* **Both rules have `k + 3` productions**, indexed by `Fin (k + 2 + 1)`, so that every sum over
  productions is a block sum of the same shape. The leaf's productions reference nothing, so the
  charged operator gives it the value `1` at every state.
* **The terminal production charge is not a charge.** The large terminal of the hub is produced by a
  reference to the leaf with multiplicity `k² + 3k + 1`, so the grammar is at the unit charge
  throughout; the `cost` field is identically `0` and never read.
* **The overshoot state leaves the leaf at its solved charge.** The state is `(1+μ)·Γ̄` at the hub
  only. Scaling the leaf too would scale the terminal with it and destroy the effect.
* **The multiplicity is tuned so the solved charge is rational.** With `k² + 3k + 1` references
  the harmonic equation of the hub has the root `(k+1)(k+3)`; no square root appears.
* **The size is an explicit function of `μ` and `ε`**: `k = ⌈9(μ+2)²/ε⌉₊`. The lower bound is
  proved by direct algebra on the closed form, not by a limit.

## Scope

One family of concrete skeletons, at the unit charge and equal shares only. The Newton step is
computed at one rule; at the leaf it is exact. No statement about other charges, other shares or
other states is made here, and the exact supremum of the overshoot over the family is not
computed — only the lower bound that tends to the envelope.

This module is a sharpness witness: a hand-built family of grammars showing that the constant
`μ/(2μ+1)` of the Newton-step bound `Skeleton.newtonStep_sub_le_onebitEnvelope` cannot be
lowered; nothing here is a result about every admissible grammar.

## Tags

witness, Newton step, overshoot, sharpness, one-bit envelope, hub
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace TowerHubSharpness

open Skeleton

/-- The multiplicity `k² + 3k + 1` with which the last production of the hub references the
leaf. -/
def towerMult (k : ℕ) : ℕ := k * k + 3 * k + 1

/-- **The tower hub.** Rule `0`, the hub, has `k + 3` productions: production `p` references rule
`0` once when `p < k + 2`, and the last production references rule `1` `towerMult k` times. Rule
`1`, the leaf, has `k + 3` productions referencing nothing. -/
@[reducible] def towerHub (k : ℕ) : Skeleton (Fin 2) where
  Production _ := Fin (k + 2 + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if (p : ℕ) < k + 2 then (if S = 0 then 1 else 0)
      else (if S = 1 then towerMult k else 0)) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The solved charge of the tower hub at the unit charge and equal shares: `(k+1)(k+3)` at the hub
and `1` at the leaf. -/
def towerSolvedCharge (k : ℕ) : Fin 2 → ℝ := fun R =>
    if R = 0 then ((k : ℝ) + 1) * ((k : ℝ) + 3) else 1

/-- The overshooting state of the tower hub: `(1+μ)·(k+1)(k+3)` at the hub and `1` at the leaf. -/
def towerX (k : ℕ) (μ : ℝ) : Fin 2 → ℝ :=
  fun R => if R = 0 then (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) else 1

/-- The solved charge of the tower hub at its hub. -/
theorem towerSolvedCharge_zero (k : ℕ) : towerSolvedCharge k 0 = ((k : ℝ) + 1)
    * ((k : ℝ) + 3) := rfl

/-- The solved charge of the tower hub at its leaf. -/
theorem towerSolvedCharge_one (k : ℕ) : towerSolvedCharge k 1 = 1 := rfl

/-- The overshooting state of the tower hub at its hub. -/
theorem towerX_zero (k : ℕ) (μ : ℝ) : towerX k μ 0 = (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) :=
  rfl

/-- The overshooting state of the tower hub at its leaf. -/
theorem towerX_one (k : ℕ) (μ : ℝ) : towerX k μ 1 = 1 := rfl

/-- Every rule of the tower hub has `k + 3` productions. -/
theorem towerHub_n (k : ℕ) (R : Fin 2) : (towerHub k).n R = k + 2 + 1 :=
  Fintype.card_fin (k + 2 + 1)

/-- The leaf of the tower hub references nothing. -/
theorem towerHub_mult_one (k : ℕ) (p : (towerHub k).Production 1) (S : Fin 2) :
    (towerHub k).mult 1 p S = 0 := by
  simp

/-- The last production of the tower hub's rule `0` references the leaf `k² + 3k + 1` times. -/
theorem towerHub_mult_last (k : ℕ) :
    (towerHub k).mult 0 (Fin.last (k + 2)) 1 = towerMult k := by
  simp

/-- The last production of the tower hub's rule `0` references only the leaf. -/
theorem towerHub_mult_last_eq (k : ℕ) (S : Fin 2)
    (h : (towerHub k).mult 0 (Fin.last (k + 2)) S ≠ 0) : S = 1 := by
  by_contra hS
  simp [hS] at h

/-- The leaf of the tower hub is productive. -/
theorem towerHub_isProductive_one (k : ℕ) : (towerHub k).IsProductive 1 :=
  IsProductive.step (0 : Fin (k + 2 + 1)) fun S hS => absurd (towerHub_mult_one k _ S) hS

/-- **The tower hub is productive.** -/
theorem towerHub_productive (k : ℕ) : (towerHub k).Productive := by
  intro R
  fin_cases R
  · exact IsProductive.step (Fin.last (k + 2)) fun S hS =>
      towerHub_mult_last_eq k S hS ▸ towerHub_isProductive_one k
  · exact towerHub_isProductive_one k

/-- **The tower hub is preconditioned** at the hub. -/
theorem towerHub_isPreconditioned (k : ℕ) : (towerHub k).IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · refine CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (Fin.last (k + 2)) trivial ?_
    change (towerHub k).mult 0 (Fin.last (k + 2)) 1 ≠ 0
    rw [towerHub_mult_last, towerMult]
    exact Nat.succ_ne_zero _

/-- **The tower hub is an admissible grammar** at the hub and the unit charge. -/
theorem towerHub_isAdmissibleGrammar (k : ℕ) :
    (towerHub k).IsAdmissibleGrammar 0 (towerHub k).unitCharge where
  preconditioned := towerHub_isPreconditioned k
  productive := towerHub_productive k
  activeCharge := fun _ _ _ => one_pos

/-- The production charges of the tower hub's rule `0` at the unit charge: `1 + x₀` on a
self-reference and `1 + (k² + 3k + 1)·x₁` on the last production. -/
theorem towerHub_prodCharge_zero (k : ℕ) (x : Fin 2 → ℝ) (p : (towerHub k).Production 0) :
    (towerHub k).prodCharge (towerHub k).unitCharge x p
      = if (p : ℕ) < k + 2 then 1 + x 0 else 1 + ((k : ℝ) * k + 3 * k + 1) * x 1 := by
  rw [prodCharge, Fin.sum_univ_two]
  split_ifs with h <;> simp [unitCharge, h, towerMult]

/-- The production charges of the tower hub's leaf at the unit charge are `1`. -/
theorem towerHub_prodCharge_one (k : ℕ) (x : Fin 2 → ℝ) (p : (towerHub k).Production 1) :
    (towerHub k).prodCharge (towerHub k).unitCharge x p = 1 := by
  rw [prodCharge, Fin.sum_univ_two]
  simp [unitCharge]

/-- The charged operator of the tower hub at the unit charge and equal shares gives the leaf the
value `1` at every state. -/
theorem towerHub_chargedPhiAtShares_one (k : ℕ) (x : Fin 2 → ℝ) :
    (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares x 1 = 1 := by
  rw [chargedPhiAtShares_apply, towerHub_n]
  simp only [towerHub_prodCharge_one, equalShares, unitCharge, inv_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The charged operator of the tower hub at the unit charge and equal shares, at the hub:
`(k+3)/((k+2)/(1 + x₀) + 1/(1 + (k² + 3k + 1)·x₁))`. -/
theorem towerHub_chargedPhiAtShares_zero (k : ℕ) (x : Fin 2 → ℝ) :
    (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares x 0
      = ((k : ℝ) + 3) /
          (((k : ℝ) + 2) * (1 + x 0)⁻¹ + (1 + ((k : ℝ) * k + 3 * k + 1) * x 1)⁻¹) := by
  have hterm : ∀ p : (towerHub k).Production 0, (towerHub k).equalShares 0 p *
      ((towerHub k).prodCharge (towerHub k).unitCharge x p)⁻¹
      = if (p : ℕ) < k + 2 then (1 + x 0)⁻¹ else (1 + ((k : ℝ) * k + 3 * k + 1) * x 1)⁻¹ := by
    intro p
    rw [towerHub_prodCharge_zero]
    split_ifs <;> simp [equalShares, unitCharge]
  rw [chargedPhiAtShares_apply, towerHub_n,
    ClusterFamilyWitness.sum_block (k + 2) _ _ _ hterm]
  push_cast
  ring_nf

/-- The solved charge of the tower hub is positive. -/
theorem towerSolvedCharge_pos (k : ℕ) (R : Fin 2) : 0 < towerSolvedCharge k R := by
  unfold towerSolvedCharge
  split_ifs <;> positivity

/-- **The solved charge of the tower hub** at the unit charge and equal shares is
`towerSolvedCharge k`. -/
theorem towerHub_isNonnegFixedPoint (k : ℕ) :
    (towerHub k).IsNonnegFixedPoint (towerHub k).unitCharge (towerHub k).equalShares
      (towerSolvedCharge k) := by
  refine ⟨fun R => (towerSolvedCharge_pos k R).le, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [towerHub_chargedPhiAtShares_zero]
    rw [towerSolvedCharge_zero, towerSolvedCharge_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  · exact towerHub_chargedPhiAtShares_one k _

/-- The overshooting state of the tower hub is `(1+μ)·Γ̄` at the hub and `Γ̄` at the leaf, `Γ̄` its
solved charge. -/
theorem towerX_eq (k : ℕ) (μ : ℝ) (R : Fin 2) :
    towerX k μ R = if R = 0 then (1 + μ)
        * towerSolvedCharge k R else towerSolvedCharge k R := by
  unfold towerX towerSolvedCharge
  split_ifs <;> rfl

/-- **The overshooting state is a supersolution** on the tower hub at the unit charge and equal
shares, for `μ ≥ 0`. -/
theorem towerHub_isSupersolution (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (towerHub k).IsSupersolution (towerHub k).unitCharge (towerHub k).equalShares
      (towerX k μ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨fun R => ?_, fun R => ?_⟩
  · unfold towerX
    split_ifs <;> positivity
  revert R
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [towerHub_chargedPhiAtShares_zero]
    rw [towerX_zero, towerX_one]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg hμ hk, mul_nonneg (mul_nonneg hμ hk) hk,
      mul_nonneg (mul_nonneg (mul_nonneg hμ hk) hk) hk, mul_nonneg hμ hμ,
      mul_nonneg (mul_nonneg hμ hμ) hk, mul_nonneg (mul_nonneg (mul_nonneg hμ hμ) hk) hk]
  · exact (towerHub_chargedPhiAtShares_one k _).le

/-- **The error norm of the overshooting state of the tower hub is `μ`** against its solved charge,
for `μ ≥ 0`. -/
theorem errorNorm_towerX (k : ℕ) {μ : ℝ} (hμ : 0
    ≤ μ) : errorNorm (towerSolvedCharge k) (towerX k μ) = μ := by
  refine errorNorm_eq_of_le_of_eq (towerSolvedCharge_pos k) (fun R => ?_) hμ (fun R => ?_) ⟨0, ?_⟩
  · rw [towerX_eq]
    split_ifs
    · nlinarith [towerSolvedCharge_pos k R]
    · exact le_rfl
  · rw [towerX_eq]
    split_ifs
    · linarith
    · nlinarith [towerSolvedCharge_pos k R]
  · rw [towerX_eq, if_pos rfl]
    ring

/-- The diagonal entry of the tangent map at the hub. -/
theorem towerHub_tangentMap_zero_zero (k : ℕ) (x : Fin 2 → ℝ) :
    (towerHub k).tangentMap (towerHub k).unitCharge (towerHub k).equalShares x 0 0
      = (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares x 0 ^ 2 /
          ((k : ℝ) + 3) * (((k : ℝ) + 2) / (1 + x 0) ^ 2) := by
  have hterm : ∀ p : (towerHub k).Production 0, (towerHub k).equalShares 0 p *
      ((towerHub k).mult 0 p 0 : ℝ) / ((towerHub k).prodCharge (towerHub k).unitCharge x p) ^ 2
      = if (p : ℕ) < k + 2 then 1 / (1 + x 0) ^ 2 else 0 := by
    intro p
    rw [towerHub_prodCharge_zero]
    split_ifs with h <;> simp [equalShares, unitCharge, h]
  rw [tangentMap_apply, towerHub_n, ClusterFamilyWitness.sum_block (k + 2) _ _ _ hterm]
  push_cast
  ring

/-- The affine tangent map of the tower hub at the unit charge and equal shares is `1` at the leaf.
-/
theorem towerHub_tangentAffine_one (k : ℕ) (x z : Fin 2 → ℝ) :
    (towerHub k).tangentAffine (towerHub k).unitCharge (towerHub k).equalShares x z 1 = 1 := by
  rw [tangentAffine_apply, towerHub_chargedPhiAtShares_one, towerHub_n]
  simp only [towerHub_prodCharge_one, equalShares, unitCharge]
  simp only [one_pow, div_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- The affine tangent map of the tower hub at the unit charge and equal shares, at the hub. -/
theorem towerHub_tangentAffine_zero (k : ℕ) (x z : Fin 2 → ℝ) :
    (towerHub k).tangentAffine (towerHub k).unitCharge (towerHub k).equalShares x z 0
      = (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares x 0 ^ 2 /
          ((k : ℝ) + 3) * (((k : ℝ) + 2) * ((1 + z 0) / (1 + x 0) ^ 2) +
            (1 + ((k : ℝ) * k + 3 * k + 1) * z 1) /
              (1 + ((k : ℝ) * k + 3 * k + 1) * x 1) ^ 2) := by
  have hterm : ∀ p : (towerHub k).Production 0, (towerHub k).equalShares 0 p *
      (towerHub k).prodCharge (towerHub k).unitCharge z p /
        ((towerHub k).prodCharge (towerHub k).unitCharge x p) ^ 2
      = if (p : ℕ) < k + 2 then (1 + z 0) / (1 + x 0) ^ 2 else
          (1 + ((k : ℝ) * k + 3 * k + 1) * z 1) / (1 + ((k : ℝ) * k + 3 * k + 1) * x 1) ^ 2 := by
    intro p
    rw [towerHub_prodCharge_zero, towerHub_prodCharge_zero]
    split_ifs with h <;> simp [equalShares, unitCharge]
  rw [tangentAffine_apply, towerHub_n, ClusterFamilyWitness.sum_block (k + 2) _ _ _ hterm]
  push_cast
  ring

/-- The determinant of `1 − D_x` on the tower hub at the unit charge and equal shares is
`1 − D_x[0,0]`, `D_x` the tangent map at the state `x`. -/
theorem towerHub_det_one_sub_tangentMap (k : ℕ) (x : Fin 2 → ℝ) :
    (1 - (towerHub k).tangentMap (towerHub k).unitCharge (towerHub k).equalShares x).det
      = 1 - (towerHub k).tangentMap (towerHub k).unitCharge (towerHub k).equalShares x 0 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- The leading part `(k+3)²(k+1)³` of the overshoot at the hub. -/
def towerP (k : ℕ) : ℝ := ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1) ^ 3

/-- The correction part of the overshoot at the hub: a polynomial of degree `4` in `k + 1` with
nonnegative coefficients in `μ`. -/
def towerE (k : ℕ) (μ : ℝ) : ℝ :=
  ((k : ℝ) + 1) ^ 4 * (μ ^ 2 + 2 * μ + 2) + ((k : ℝ) + 1) ^ 3 * (4 * μ ^ 2 + 10 * μ + 9) +
    ((k : ℝ) + 1) ^ 2 * (4 * μ ^ 2 + 14 * μ + 13) + ((k : ℝ) + 1) * (4 * μ + 6) + 1

/-- The charged operator of the tower hub at the unit charge and equal shares, at the hub and the
overshooting state, in closed form, for `μ ≥ 0`. -/
theorem towerHub_chargedPhiAtShares_towerX_zero (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares (towerX k μ) 0
      = ((k : ℝ) + 3) * (1 + (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3))) *
          (((k : ℝ) + 1) * ((k : ℝ) + 2)) /
        (((k : ℝ) + 2) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
          (1 + (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)))) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [towerHub_chargedPhiAtShares_zero, towerX_zero, towerX_one]
  field_simp
  ring

/-- The diagonal entry of the tangent map at the hub, at the overshooting state, is below `1`, on
the tower hub at the unit charge and equal shares, for `μ ≥ 0`. -/
theorem towerHub_tangentMap_towerX_lt_one (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (towerHub k).tangentMap (towerHub k).unitCharge (towerHub k).equalShares (towerX k μ) 0 0
      < 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [towerHub_tangentMap_zero_zero, towerHub_chargedPhiAtShares_towerX_zero k hμ, towerX_zero]
  rw [div_pow, div_div, div_mul_div_comm, div_lt_one (by positivity)]
  set c : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) with hc
  set u : ℝ := 1 + (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) with hu
  have hc0 : 0 < c := by positivity
  have hcu : c ≤ u := by nlinarith [mul_nonneg hμ (mul_nonneg hk hk), mul_nonneg hμ hk]
  have hA : ((k : ℝ) + 3) * c ≤ ((k : ℝ) + 2) * c + u := by linarith
  have key : ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2 < (((k : ℝ) + 2) * c + u) ^ 2 := by
    nlinarith [mul_le_mul hA hA (by positivity) (by positivity)]
  have hpos : 0 < ((k : ℝ) + 3) * u ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left key hpos]

/-- `1 − D_x`, with `D_x` the tangent map at the overshooting state `x`, is invertible on the tower
hub at the unit charge and equal shares, for `μ ≥ 0`. -/
theorem towerHub_isUnit_det_towerX (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsUnit (1 - (towerHub k).tangentMap (towerHub k).unitCharge (towerHub k).equalShares
      (towerX k μ)).det := by
  rw [towerHub_det_one_sub_tangentMap]
  exact (sub_pos.2 (towerHub_tangentMap_towerX_lt_one k hμ)).ne'.isUnit

/-- **The Newton step at the hub**, in closed form: from the overshooting state it lands at
`Γ̄₀·(1 + μ²P/((2μ+1)P + E))`, `Γ̄₀` the solved charge there, `P = (k+3)²(k+1)³` and `E` the
correction part `towerE k μ`. Here the grammar is the tower hub at the unit charge and equal shares,
and `μ ≥ 0`. -/
theorem newtonStep_towerX_zero (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (towerHub k).newtonStep (towerHub k).unitCharge (towerHub k).equalShares (towerX k μ) 0
      = towerSolvedCharge k 0 * (1 + μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k
          + towerE k μ)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfix := newtonStep_eq_tangentAffine (towerHub k) (towerHub_isUnit_det_towerX k hμ)
  have h1 := (congrFun hfix 1).trans (towerHub_tangentAffine_one k _ _)
  have h0 := congrFun hfix 0
  have hlt := towerHub_tangentMap_towerX_lt_one k hμ
  rw [towerHub_tangentAffine_zero, h1] at h0
  rw [towerHub_tangentMap_zero_zero] at hlt
  set N := (towerHub k).newtonStep (towerHub k).unitCharge (towerHub k).equalShares
    (towerX k μ) 0 with hN
  set F := (towerHub k).chargedPhiAtShares (towerHub k).unitCharge (towerHub k).equalShares
    (towerX k μ) 0 with hF
  set a := F ^ 2 / ((k : ℝ) + 3) * (((k : ℝ) + 2) / (1 + towerX k μ 0) ^ 2) with ha
  set b := F ^ 2 / ((k : ℝ) + 3) * ((1 + ((k : ℝ) * k + 3 * k + 1) * 1) /
    (1 + ((k : ℝ) * k + 3 * k + 1) * towerX k μ 1) ^ 2) with hb
  have key : N * (1 - a) = a + b := by linear_combination h0
  rw [eq_div_of_mul_eq (sub_pos.2 hlt).ne' key, ha, hb, hF,
    towerHub_chargedPhiAtShares_towerX_zero k hμ, towerX_zero, towerX_one, towerSolvedCharge_zero,
        towerP, towerE]
  have hc : (1 + ((k : ℝ) * k + 3 * k + 1) * 1) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
  rw [hc]
  set c : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) with hcdef
  set u : ℝ := 1 + (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) with hudef
  have hc0 : 0 < c := by positivity
  have hu0 : 0 < u := by positivity
  have hA0 : 0 < ((k : ℝ) + 2) * c + u := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hsimp : ∀ F : ℝ, F ^ 2 / ((k : ℝ) + 3) * ((k + 2) / u ^ 2) + F ^ 2 / ((k : ℝ) + 3) *
      (c / c ^ 2) = F ^ 2 / ((k : ℝ) + 3) * (((k : ℝ) + 2) * c + u ^ 2) / (u ^ 2 * c) := by
    intro F
    field_simp
  rw [hsimp]
  have hD : 1 - ((k + 3) * u * c / ((k + 2) * c + u)) ^ 2 / (k + 3) * ((k + 2) / u ^ 2) =
      ((((k : ℝ) + 2) * c + u) ^ 2 - ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2) /
        (((k : ℝ) + 2) * c + u) ^ 2 := by
    field_simp
  have hlow : ((k : ℝ) + 3) * c ≤ ((k : ℝ) + 2) * c + u := by
    nlinarith [mul_nonneg hμ (mul_nonneg hk hk), mul_nonneg hμ hk]
  have hDen : 0 < (((k : ℝ) + 2) * c + u) ^ 2 - ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2 := by
    nlinarith [mul_le_mul hlow hlow (by positivity) (by positivity)]
  have hE : 0 < (2 * μ + 1) * (((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1) ^ 3) +
      (((k : ℝ) + 1) ^ 4 * (μ ^ 2 + 2 * μ + 2) + ((k : ℝ) + 1) ^ 3 * (4 * μ ^ 2 + 10 * μ + 9) +
        ((k : ℝ) + 1) ^ 2 * (4 * μ ^ 2 + 14 * μ + 13) + ((k : ℝ) + 1) * (4 * μ + 6) + 1) := by
    positivity
  have hDE : (((k : ℝ) + 2) * c + u) ^ 2 - ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2 =
      (2 * μ + 1) * (((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1) ^ 3) +
      (((k : ℝ) + 1) ^ 4 * (μ ^ 2 + 2 * μ + 2) + ((k : ℝ) + 1) ^ 3 * (4 * μ ^ 2 + 10 * μ + 9) +
        ((k : ℝ) + 1) ^ 2 * (4 * μ ^ 2 + 14 * μ + 13) + ((k : ℝ) + 1) * (4 * μ + 6) + 1) := by
    rw [hcdef, hudef]
    ring
  have hL : ((k + 3) * u * c / ((k + 2) * c + u)) ^ 2 / (k + 3) * ((k + 2) * c + u ^ 2) /
        (u ^ 2 * c) /
      (((((k : ℝ) + 2) * c + u) ^ 2 - ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2) /
        (((k : ℝ) + 2) * c + u) ^ 2) =
      ((k : ℝ) + 3) * c * (((k : ℝ) + 2) * c + u ^ 2) /
        ((((k : ℝ) + 2) * c + u) ^ 2 - ((k : ℝ) + 3) * ((k : ℝ) + 2) * c ^ 2) := by
    field_simp
  rw [hD, hL, hDE, div_eq_iff hE.ne']
  field_simp
  rw [hcdef, hudef]
  ring

/-- The correction part is at most `9(μ+2)²·(k+1)⁴`, for `μ ≥ 0`. -/
theorem towerE_le (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    towerE k μ ≤ 9 * (μ + 2) ^ 2 * ((k : ℝ) + 1) ^ 4 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h3 : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have h2 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have h1 : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 4 := by
    simpa using pow_le_pow_right₀ hm (show 1 ≤ 4 by norm_num)
  have h0 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ hm
  unfold towerE
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2 + 10 * μ + 9),
    mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2 + 14 * μ + 13),
    mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * μ + 6),
    mul_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4) (by positivity : (0 : ℝ) ≤ 6 * μ + 5)]

/-- `(k+1)⁵ ≤ P`, with `P = (k+3)²(k+1)³` the leading part of the overshoot at the hub. -/
theorem pow_five_le_towerP (k : ℕ) : ((k : ℝ) + 1) ^ 5 ≤ towerP k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold towerP
  have h : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3)]

/-- **The overshoot bound.** Once `9(μ+2)²/ε ≤ k`, the relative overshoot `μ²P/((2μ+1)P + E)` of the
Newton step at the hub is at least `(μ/(2μ+1) − ε)·μ`. Here `μ > 0`, `ε > 0`, `P = (k+3)²(k+1)³` and
`E` is the correction part `towerE k μ`. -/
theorem le_overshoot (k : ℕ) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hk : 9 * (μ + 2) ^ 2 / ε ≤ k) :
    (μ / (2 * μ + 1) - ε) * μ ≤ μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k + towerE k μ) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP5 := pow_five_le_towerP k
  have hP : 0 < towerP k := lt_of_lt_of_le (by positivity) hP5
  have hE0 : 0 ≤ towerE k μ := by unfold towerE; positivity
  have hkε : 9 * (μ + 2) ^ 2 ≤ ε * ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hε] at hk
    nlinarith
  have hEP : towerE k μ ≤ ε * towerP k := by
    calc towerE k μ ≤ 9 * (μ + 2) ^ 2 * ((k : ℝ) + 1) ^ 4 := towerE_le k hμ.le
      _ ≤ ε * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 4 :=
          mul_le_mul_of_nonneg_right hkε (by positivity)
      _ = ε * ((k : ℝ) + 1) ^ 5 := by ring
      _ ≤ ε * towerP k := mul_le_mul_of_nonneg_left hP5 hε.le
  have h2μ : 0 < 2 * μ + 1 := by linarith
  calc (μ / (2 * μ + 1) - ε) * μ ≤ μ ^ 2 / (2 * μ + 1 + ε) := by
        rw [le_div_iff₀ (by linarith)]
        set t := μ / (2 * μ + 1) with ht
        have htμ : t * (2 * μ + 1) = μ := by rw [ht]; field_simp
        have ht1 : t ≤ 1 := by rw [ht, div_le_one h2μ]; linarith
        nlinarith [mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ μ * ε),
          mul_pos hμ hε, mul_pos (mul_pos hμ hε) hε, mul_pos (mul_pos hμ hε) hμ]
    _ ≤ μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k + towerE k μ) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hEP (by positivity : (0 : ℝ) ≤ μ ^ 2)]

/-- The error norm of the Newton step from the overshooting state is at least its relative overshoot
at the hub. Here the grammar is the tower hub at the unit charge and equal shares, and `μ ≥ 0`. -/
theorem overshoot_le_errorNorm_newtonStep (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k + towerE k μ) ≤
      errorNorm (towerSolvedCharge k)
        ((towerHub k).newtonStep (towerHub k).unitCharge (towerHub k).equalShares
          (towerX k μ)) := by
  have hW := towerSolvedCharge_pos k 0
  have hP : 0 ≤ towerP k := by unfold towerP; positivity
  have hE0 : 0 ≤ towerE k μ := by unfold towerE; positivity
  have hr : 0 ≤ μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k + towerE k μ) := by positivity
  have h :=
      Matrix.div_le_weightedSupNorm (towerSolvedCharge k) (errorVec (towerSolvedCharge k)
          ((towerHub
          k).newtonStep
    (towerHub k).unitCharge (towerHub k).equalShares (towerX k μ))) 0
  rw [← errorNorm_eq] at h
  refine le_trans (le_of_eq ?_) h
  rw [errorVec_apply, newtonStep_towerX_zero k hμ]
  rw [show towerSolvedCharge k 0 * (1 + μ ^ 2 * towerP k / ((2 * μ + 1) * towerP k
      + towerE k μ)) -
      towerSolvedCharge k 0 = towerSolvedCharge k 0 * (μ ^ 2 * towerP k / ((2 * μ + 1)
          * towerP k + towerE k μ)) by
    ring, abs_of_nonneg (mul_nonneg hW.le hr)]
  field_simp

/-- **The Newton overshoot constant `μ/(2μ+1)` is sharp at the unit charge and equal shares.** For
every `μ > 0` and `ε > 0` there are an admissible grammar, its solved charge `Γ` and a
supersolution `x` with `‖x − Γ‖_Γ = μ` whose Newton step satisfies `‖x⁺ − Γ‖_Γ ≥ (μ/(2μ+1) − ε)·μ`.
-/
theorem exists_sharp_overshoot :
    ∀ μ ε : ℝ, 0 < μ → 0 < ε →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
        (Γ x : V → ℝ),
        G.IsAdmissibleGrammar s G.unitCharge ∧
        G.IsNonnegFixedPoint G.unitCharge G.equalShares Γ ∧
        G.IsSupersolution G.unitCharge G.equalShares x ∧ errorNorm Γ x = μ ∧
        (μ / (2 * μ + 1) - ε) * μ ≤
          errorNorm Γ (G.newtonStep G.unitCharge G.equalShares x) := by
  intro μ ε hμ hε
  set k := ⌈9 * (μ + 2) ^ 2 / ε⌉₊
  exact ⟨Fin 2, inferInstance, inferInstance, towerHub k, 0, towerSolvedCharge k, towerX k μ,
    towerHub_isAdmissibleGrammar k, towerHub_isNonnegFixedPoint k,
    towerHub_isSupersolution k hμ.le, errorNorm_towerX k hμ.le,
    (le_overshoot k hμ hε (Nat.le_ceil _)).trans (overshoot_le_errorNorm_newtonStep k hμ.le)⟩

end TowerHubSharpness

end PricedGrammars
