/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtSharesSchedules
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.Divergence
import PricedGrammars.ChargedOperator.StepAtSharesPersistence
import PricedGrammars.ChargedOperator.StepProductionChargeBounds
import PricedGrammars.Classical.Convex.HarmonicSum

/-!
# Uniqueness and global convergence of the operator at shares

The operator at shares `Φ_m` (unnormalised shares `m_p > 0`, production charges at the step charge
`γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)` with traversal costs `κ_p ≥ 0`) has AT MOST ONE fixed
point in `[0,∞)^V`, and whenever a nonnegative fixed point exists, the asynchronous iteration
under every fair schedule converges to it from every nonnegative start.
For the plain operator (`m ≡ 1`), a nonnegative fixed point exists exactly when the skeleton is
productive (`exists_nonneg_fixedPoint_iff_productive`).

## Main definitions

* `Skeleton.asyncIterAtSharesFrom` — the asynchronous iteration of `Φ_m` from
  an arbitrary start (`asyncIterAtShares` is the case `x₀ = 0`).
* `Skeleton.descLimitAtShares` — the coordinatewise infimum of a trajectory.

## Main results

* `Skeleton.PhiAtShares_smul_concave` — **Lemma B** (concavity through `0`): for
  `m > 0`, `t ∈ [0,1]` and `x ≥ 0`, `t·Φ_m(x)(R) + (1−t)·Φ_m(0)(R) ≤ Φ_m(t·x)(R)`, using that
  the production charge is affine along scaling (`stepProdCharge_smul_eq_smul_add_smul`).
* `Skeleton.fixedPointAtShares_unique` — **uniqueness**: for `m > 0`, `Φ_m` has at
  most one fixed point in the nonnegative orthant. No productivity hypothesis.
  The scaling step is the classical Krasnosel'skii concave-operator
  argument; only its application to `Φ_m` is claimed.
* `Skeleton.PhiAtShares_smul_fixedPoint_le` — **Lemma C**: for `m > 0`,
  `Φ_m(s·y) ≤ s·y` for any nonnegative fixed point `y` and `s ≥ 1`.
* `Skeleton.asyncIterAtSharesFrom_antitone`,
  `Skeleton.isFixedPointAtShares_descLimitAtShares` — from a nonnegative post-fixed start
  (`Φ_m(x₀) ≤ x₀`) the trajectory is antitone, and under a fair schedule its limit is a
  fixed point.
* `Skeleton.tendsto_asyncIterAtSharesFrom_of_fixedPointAtShares` — **global
  convergence**: for `m > 0`, if a fixed point `Y ≥ 0` exists, then for every fair schedule
  and every start `x₀ ≥ 0`, the asynchronous trajectory from `x₀`
  converges coordinatewise to `Y`, by squeezing between the trajectories from `0` and from
  `s·Y ≥ x₀` under the same schedule.
* `Skeleton.PhiAtShares_one_eq_Phi` — the plain operator `Φ` is `Φ_m` at `m ≡ 1`, so the
  results above apply to it.
* `Skeleton.exists_nonneg_fixedPoint_iff_productive` — `Φ` has a nonnegative fixed point
  iff the skeleton is productive.

## Modeling decisions

* **The charge.** Every operator here is built on `stepProdCharge`, the step-charge
  production charge `1 + κ_p + Σ_S c_p(S)·x(S)` with `κ_p = cost R p ≥ 0` (a field of
  `Skeleton`). The results are therefore at the step charge `1 + cost`; the
  zero-cost case is `κ = 0`. Lemma B (for `x ≥ 0`, `t ∈ [0,1]`) rests on `m > 0`, on
  `γ_0(p) = 1 + κ_p > 0`, and on the production charge being affine along scaling
  (`stepProdCharge_smul_eq_smul_add_smul`).
* **Unnormalised shares.** `m` is any family of positive reals on the productions; no normalisation
  (`Σ_p m_p = 1` or similar) is assumed anywhere in this file.
* **Orthant.** Everything is over `ℝ` with nonnegativity as explicit hypotheses.
* **Schedules.** A schedule is `U : ℕ → Finset V`, step `t` recomputing exactly the
  coordinates in `U t`; fairness (`IsFair`) asks every rule to be scheduled at arbitrarily
  late times.
* **Existence is a hypothesis.** Global convergence assumes a nonnegative fixed point
  exists; the zero start is the case `x₀ = 0`, where the trajectory is `asyncIterAtShares`
  (`asyncIterAtSharesFrom_zero`).

## Scope

* Results are at the step charge `1 + cost`, through the fixed production charge
  `stepProdCharge`; a general charge is not covered by this file.
* The existence of a nonnegative fixed point is characterised here only for the plain
  operator (`exists_nonneg_fixedPoint_iff_productive`); for general unnormalised shares
  existence is an input.
* Only concavity along segments through `0` (Lemma B) is proved for `Φ_m`; joint concavity
  of `Φ_m` is not stated. Convergence is qualitative: no rate is given.

## References

* M. A. Krasnosel'skii, *Positive Solutions of Operator Equations*, Noordhoff, Groningen,
  1964

## Tags

skeleton, weighted harmonic mean, concavity, uniqueness, fixed point
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

/-! ### Lemma A — the Cauchy–Schwarz lower bound -/

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (m : ∀ R, G.Production R → ℝ)

/-! ### Positivity at every rule -/

/-- `Φ_m(x)(R) > 0` at every rule, for every nonnegative `x` — in particular `Φ_m(0)(R) > 0`, the
strict floor the uniqueness argument leans on. Here the shares `m` are positive. -/
lemma PhiAtShares_pos (hm : ∀ R p, 0 < m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    {R : V} : 0 < G.PhiAtShares m x R := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (G.Production R))
  have hsum : 0 < ∑ p : G.Production R, m R p := by
    have := G.nonempty R
    exact Finset.sum_pos (fun p _ => hm R p) Finset.univ_nonempty
  exact lt_of_lt_of_le (div_pos hn hsum) (G.n_div_sum_le_PhiAtShares m hm hx)

/-- Every nonnegative fixed point of `Φ_m` is strictly positive at every rule. Here the shares `m`
are positive. -/
lemma fixedPointAtShares_pos (hm : ∀ R p, 0 < m R p) {y : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hyfix : ∀ R, G.PhiAtShares m y R = y R) {R : V}
    : 0 < y R := by
  rw [← hyfix R]
  exact G.PhiAtShares_pos m hm hy

/-! ### Lemma B — concavity through `0` -/

/-- The production charge is affine along scaling: `γ_{t·x}(p) = t·γ_x(p) + (1−t)·γ_0(p)`. -/
lemma stepProdCharge_smul_eq_smul_add_smul (t : ℝ) (x : V → ℝ) {R : V} (p : G.Production R)
    :
    G.stepProdCharge (fun S =>
        t * x S) p = t * G.stepProdCharge x p + (1 - t) * G.stepProdCharge (0 : V
            → ℝ) p := by
  simp only [stepProdCharge, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [show ∑ S, (G.mult R p S : ℝ) * (t * x S)
      = t * ∑ S, (G.mult R p S : ℝ) * x S by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring]
  ring

/-- **Lemma B (concavity through `0`)** — for `t ∈ [0,1]` and `x ≥ 0`,

    `t·Φ_m(x)(R) + (1−t)·Φ_m(0)(R) ≤ Φ_m(t·x)(R)`.

By a Cauchy–Schwarz lower bound on the harmonic mean, applied to the two affine parts of the
production charge. Only concavity along segments through `0` is stated. Here the shares `m` are
positive. -/
theorem PhiAtShares_smul_concave (hm : ∀ R p, 0 < m R p) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (R : V) :
    t * G.PhiAtShares m x R + (1 - t) * G.PhiAtShares m (0 : V → ℝ) R
      ≤ G.PhiAtShares m (fun S => t * x S) R := by
  have hn : G.n R ≠ 0 := Fintype.card_ne_zero
  have := G.nonempty R
  have hxt : ∀ S, 0 ≤ t * x S := fun S => mul_nonneg ht0 (hx S)
  have h0 : ∀ S, (0 : ℝ) ≤ (0 : V → ℝ) S := fun _ => le_rfl
  -- the three positive production charge families
  have hwx : ∀ p : G.Production R, 0 < G.stepProdCharge x p := fun p =>
      G.stepProdCharge_pos hx p
  have hw0 : ∀ p : G.Production R, 0 < G.stepProdCharge (0 : V → ℝ) p := fun p =>
      G.stepProdCharge_pos h0 p
  have hwt : ∀ p : G.Production R, 0 < G.stepProdCharge (fun S => t * x S) p :=
    fun p => G.stepProdCharge_pos hxt p
  -- the denominator at `t·x`, and the minimizing coefficients
  set D : ℝ := ∑ p : G.Production R, m R p * (G.stepProdCharge (fun S => t * x S) p)⁻¹
      with hD
  have hDpos : 0 < D := G.sum_mul_inv_stepProdCharge_pos m hm hxt
  set lam : G.Production R → ℝ :=
    fun p => D⁻¹ * (G.stepProdCharge (fun S => t * x S) p)⁻¹ with hlam
  have hlam0 : ∀ p, 0 ≤ lam p := fun p =>
    mul_nonneg (inv_nonneg.mpr hDpos.le) (inv_nonneg.mpr (hwt p).le)
  have hnorm : ∑ p : G.Production R, m R p * lam p = 1 := by
    have : ∑ p : G.Production R, m R p * lam p
        = D⁻¹ * ∑ p : G.Production R, m R p * (G.stepProdCharge (fun S => t * x S) p)⁻¹
            := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hlam]; ring
    rw [this, ← hD, inv_mul_cancel₀ hDpos.ne']
  -- exactness at the minimizer: `Σ m·λ²·γ_{t·x} = D⁻¹`
  have hexact : ∑ p : G.Production R, m R p * lam p ^ 2
      * G.stepProdCharge (fun S => t * x S) p = D⁻¹ := by
    have hterm : ∀ p : G.Production R, m R p * lam p ^ 2
        * G.stepProdCharge (fun S => t * x S) p
        = D⁻¹ * (D⁻¹ * (m R p * (G.stepProdCharge (fun S => t * x S) p)⁻¹)) := by
      intro p
      have hwp : G.stepProdCharge (fun S => t * x S) p ≠ 0 := (hwt p).ne'
      rw [hlam]
      field_simp
    rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hD, inv_mul_cancel₀ hDpos.ne', mul_one]
  -- split the affine production charge under the exact form
  have hsplit : ∑ p : G.Production R, m R p * lam p ^ 2
      * G.stepProdCharge (fun S => t * x S) p
      = t * ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge x p
        + (1 - t) * ∑ p : G.Production R, m R p * lam p ^ 2
            * G.stepProdCharge (0 : V → ℝ) p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
        rw [G.stepProdCharge_smul_eq_smul_add_smul t x p]; ring
  -- Lemma A at `u = γ_x` and `u = γ_0`
  have hA1 : (∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹)⁻¹
      ≤ ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge x p :=
    Finset.inv_sum_le_sum_sq_mul Finset.univ Finset.univ_nonempty
      (fun p _ => hm R p) (fun p _ => hwx p) hnorm
  have hA0 : (∑ p : G.Production R, m R p * (G.stepProdCharge (0 : V → ℝ) p)⁻¹)⁻¹
      ≤ ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge (0 : V → ℝ) p :=
    Finset.inv_sum_le_sum_sq_mul Finset.univ Finset.univ_nonempty
      (fun p _ => hm R p) (fun p _ => hw0 p) hnorm
  -- assemble
  have hnR : (0 : ℝ) ≤ (G.n R : ℝ) := Nat.cast_nonneg _
  have hgoal : t * ((G.n R : ℝ)
        * (∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹)⁻¹)
      + (1 - t) * ((G.n R : ℝ)
        * (∑ p : G.Production R, m R p * (G.stepProdCharge (0 : V → ℝ) p)⁻¹)⁻¹)
      ≤ (G.n R : ℝ) * D⁻¹ := by
    rw [← hexact, hsplit]
    have h1 : t * ((G.n R : ℝ)
          * (∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹)⁻¹)
        ≤ t * ((G.n R : ℝ)
          * ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge x p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hnR) ht0
    have h0' : (1 - t) * ((G.n R : ℝ)
          * (∑ p : G.Production R, m R p * (G.stepProdCharge (0 : V → ℝ) p)⁻¹)⁻¹)
        ≤ (1 - t) * ((G.n R : ℝ)
          * ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge (0 : V → ℝ) p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA0 hnR)
        (by linarith)
    calc t * ((G.n R : ℝ) * (∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹)⁻¹)
          + (1 - t) * ((G.n R : ℝ)
            * (∑ p : G.Production R, m R p * (G.stepProdCharge (0 : V → ℝ) p)⁻¹)⁻¹)
        ≤ t * ((G.n R : ℝ)
            * ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge x p)
          + (1 - t) * ((G.n R : ℝ)
            * ∑ p : G.Production R, m R p * lam p ^ 2
                * G.stepProdCharge (0 : V → ℝ) p) := add_le_add h1 h0'
      _ = (G.n R : ℝ)
            * (t * ∑ p : G.Production R, m R p * lam p ^ 2 * G.stepProdCharge x p
              + (1 - t) * ∑ p : G.Production R, m R p * lam p ^ 2
                  * G.stepProdCharge (0 : V → ℝ) p) := by ring
  -- rewrite the three `PhiAtShares` values as `n * (…)⁻¹`
  have hPx : G.PhiAtShares m x R
      = (G.n R : ℝ) * (∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹)⁻¹ := by
    rw [PhiAtShares, div_eq_mul_inv]
  have hP0 : G.PhiAtShares m (0 : V → ℝ) R
      = (G.n R : ℝ)
        * (∑ p : G.Production R, m R p * (G.stepProdCharge (0 : V → ℝ) p)⁻¹)⁻¹ := by
    rw [PhiAtShares, div_eq_mul_inv]
  have hPt : G.PhiAtShares m (fun S => t * x S) R = (G.n R : ℝ) * D⁻¹ := by
    rw [PhiAtShares, div_eq_mul_inv, hD]
  rw [hPx, hP0, hPt]
  exact hgoal

/-! ### Uniqueness -/

/-- One direction of uniqueness: for any two nonnegative fixed points `x, y` of `Φ_m`, `y ≤ x`, by
Krasnosel'skii scaling. Here the shares `m` are positive. -/
theorem fixedPointAtShares_le (hm : ∀ R p, 0 < m R p) {x y : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (hy : ∀ S, 0 ≤ y S)
    (hxfix : ∀ R, G.PhiAtShares m x R = x R) (hyfix : ∀ R, G.PhiAtShares m y R = y R) :
    ∀ R, y R ≤ x R := by
  classical
  intro R
  have hL : (Finset.univ : Finset V).Nonempty := ⟨R, Finset.mem_univ _⟩
  obtain ⟨R₀, hR₀mem, hR₀min⟩ := Finset.exists_min_image Finset.univ
    (fun S => x S / y S) hL
  have hyR₀ : 0 < y R₀ := G.fixedPointAtShares_pos m hm hy hyfix
  have hxR₀ : 0 < x R₀ := G.fixedPointAtShares_pos m hm hx hxfix
  set t : ℝ := x R₀ / y R₀ with ht
  have htpos : 0 < t := div_pos hxR₀ hyR₀
  by_cases h1 : 1 ≤ t
  · -- `t ≥ 1`: the minimum ratio is at least 1, so `y ≤ x` at every rule
    have hge : 1 ≤ x R / y R := le_trans h1 (hR₀min R (Finset.mem_univ _))
    have hyR : 0 < y R := G.fixedPointAtShares_pos m hm hy hyfix
    have := (le_div_iff₀ hyR).mp hge
    linarith
  · -- `t < 1`: contradiction at the attaining rule
    exfalso
    rw [not_le] at h1
    have hle : ∀ S, t * y S ≤ x S := by
      intro S
      have hyS : 0 < y S := G.fixedPointAtShares_pos m hm hy hyfix
      exact (le_div_iff₀ hyS).mp (hR₀min S (Finset.mem_univ _))
    have h0le : ∀ S, 0 ≤ t * y S := fun S => mul_nonneg htpos.le (hy S)
    -- the strict inequality at R₀
    have hchain : t * y R₀ < x R₀ := by
      have hmono : G.PhiAtShares m (fun S => t * y S) R₀ ≤ G.PhiAtShares m x R₀ :=
        G.PhiAtShares_mono m hm h0le hle R₀
      have hconc : t * G.PhiAtShares m y R₀ + (1 - t) * G.PhiAtShares m (0 : V → ℝ) R₀
          ≤ G.PhiAtShares m (fun S => t * y S) R₀ :=
        G.PhiAtShares_smul_concave m hm hy htpos.le h1.le R₀
      have hfloor : 0 < G.PhiAtShares m (0 : V → ℝ) R₀ :=
        G.PhiAtShares_pos m hm (fun _ => le_rfl)
      have hyfixR₀ : G.PhiAtShares m y R₀ = y R₀ := hyfix R₀
      have hxfixR₀ : G.PhiAtShares m x R₀ = x R₀ := hxfix R₀
      nlinarith
    have hattain : t * y R₀ = x R₀ := by
      rw [ht, div_mul_cancel₀ _ hyR₀.ne']
    linarith

/-- **Uniqueness** — for positive unnormalised shares, `Φ_m` has at most one fixed point
in `[0,∞)^V`. No productivity hypothesis:
non-productive skeletons are covered. -/
theorem fixedPointAtShares_unique (hm : ∀ R p, 0 < m R p) {x y : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (hy : ∀ S, 0 ≤ y S)
    (hxfix : ∀ R, G.PhiAtShares m x R = x R) (hyfix : ∀ R, G.PhiAtShares m y R = y R) :
    x = y :=
  funext fun R => le_antisymm
    (G.fixedPointAtShares_le m hm hy hx hyfix hxfix R)
    (G.fixedPointAtShares_le m hm hx hy hxfix hyfix R)

/-! ### Lemma C — scaled post-fixed points -/

/-- **Lemma C** — if `y` is a nonnegative fixed point and `s ≥ 1`, then `Φ_m(s·y) ≤ s·y`: every
scalar multiple above a fixed point is a post-fixed point. (Lemma B at `t = 1/s`.) Here the shares
`m` are positive. -/
theorem PhiAtShares_smul_fixedPoint_le (hm : ∀ R p, 0 < m R p) {y : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hyfix : ∀ R, G.PhiAtShares m y R = y R) {s : ℝ}
    (hs : 1 ≤ s) (R : V) : G.PhiAtShares m (fun S => s * y S) R ≤ s * y R := by
  have hspos : 0 < s := lt_of_lt_of_le one_pos hs
  have hsy : ∀ S, 0 ≤ s * y S := fun S => mul_nonneg hspos.le (hy S)
  have ht0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hspos.le
  have ht1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hconc := G.PhiAtShares_smul_concave m hm hsy ht0 ht1 R
  have hcollapse : (fun S => s⁻¹ * (s * y S)) = y := by
    funext S
    rw [inv_mul_cancel_left₀ hspos.ne']
  rw [hcollapse, hyfix R] at hconc
  have hfloor : 0 ≤ G.PhiAtShares m (0 : V → ℝ) R :=
    G.PhiAtShares_nonneg m hm (fun _ => le_rfl) R
  have h1t : 0 ≤ 1 - s⁻¹ := by linarith
  -- `s⁻¹·Φ(s·y)(R) ≤ y(R)`, then scale by `s`
  have hkey : s⁻¹ * G.PhiAtShares m (fun S => s * y S) R ≤ y R := by
    nlinarith
  calc G.PhiAtShares m (fun S => s * y S) R
      = s * (s⁻¹ * G.PhiAtShares m (fun S => s * y S) R) := by
        rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
    _ ≤ s * y R := mul_le_mul_of_nonneg_left hkey hspos.le

/-! ### The asynchronous iteration from an arbitrary start, and descent -/

section AsyncFrom

variable [DecidableEq V]

/-- The asynchronous iteration of `Φ_m` from an arbitrary start `x₀`: step
`t` recomputes exactly the coordinates scheduled in `U t`. The library's
`asyncIterAtShares` is the case `x₀ = 0` (`asyncIterAtSharesFrom_zero`). -/
noncomputable def asyncIterAtSharesFrom (x₀ : V → ℝ) (U : ℕ → Finset V) :
    ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => fun R =>
      if R ∈ U t then G.PhiAtShares m (asyncIterAtSharesFrom x₀ U t) R
      else asyncIterAtSharesFrom x₀ U t R

/-- From the zero start, `asyncIterAtSharesFrom` IS the library's `asyncIterAtShares`. -/
lemma asyncIterAtSharesFrom_zero (U : ℕ → Finset V) (t : ℕ) :
    G.asyncIterAtSharesFrom m (0 : V → ℝ) U t = G.asyncIterAtShares m U t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext R
      simp only [asyncIterAtSharesFrom, asyncIterAtShares, ih]

/-- Iterates from a nonnegative start are nonnegative. Here the shares `m` are positive. -/
lemma asyncIterAtSharesFrom_nonneg (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    0 ≤ G.asyncIterAtSharesFrom m x₀ U t R := by
  induction t generalizing R with
  | zero => exact hx₀ R
  | succ t ih =>
      simp only [asyncIterAtSharesFrom]
      split_ifs
      · exact G.PhiAtShares_nonneg m hm (fun S => ih S) R
      · exact ih R

/-- **Stepwise domination** — the same schedule preserves coordinatewise order between two
trajectories: untouched coordinates keep it, and updated coordinates keep it by per-coordinate
monotonicity of `Φ_m` in the full state. Here the shares `m` are positive and the lower start is
nonnegative. -/
lemma asyncIterAtSharesFrom_start_mono (hm : ∀ R p, 0 < m R p) {a b : V → ℝ}
    (ha : ∀ S, 0 ≤ a S) (hab : ∀ S, a S ≤ b S) (U : ℕ → Finset V) (t : ℕ)
    (R : V) :
    G.asyncIterAtSharesFrom m a U t R ≤ G.asyncIterAtSharesFrom m b U t R := by
  induction t generalizing R with
  | zero => exact hab R
  | succ t ih =>
      simp only [asyncIterAtSharesFrom]
      split_ifs
      · exact G.PhiAtShares_mono m hm
          (fun S => G.asyncIterAtSharesFrom_nonneg m hm ha U t S) (fun S => ih S) R
      · exact ih R

/-- **The mirrored driving invariant** — from a post-fixed start the trajectory is contractive:
`Φ_m(x_t) ≤ x_t`. (The descent mirror of the library's expansive invariant
`asyncIterAtShares_le_PhiAtShares`.) Here the shares `m` are positive and the start `x₀` is
nonnegative and post-fixed, `Φ_m(x₀) ≤ x₀`. -/
lemma PhiAtShares_asyncIterAtSharesFrom_le (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hpre : ∀ R, G.PhiAtShares m x₀ R ≤ x₀ R)
    (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.PhiAtShares m (G.asyncIterAtSharesFrom m x₀ U t) R ≤ G.asyncIterAtSharesFrom m x₀ U t R := by
  induction t generalizing R with
  | zero => exact hpre R
  | succ t ih =>
      have hstep : ∀ S, G.asyncIterAtSharesFrom m x₀ U (t + 1) S
          ≤ G.asyncIterAtSharesFrom m x₀ U t S := by
        intro S
        simp only [asyncIterAtSharesFrom]
        split_ifs
        · exact ih S
        · exact le_rfl
      have hmono := G.PhiAtShares_mono m hm
        (fun S => G.asyncIterAtSharesFrom_nonneg m hm hx₀ U (t + 1) S) hstep
      simp only [asyncIterAtSharesFrom]
      split_ifs with hmem
      · exact hmono R
      · exact le_trans (hmono R) (ih R)

/-- **One-step descent** — from a post-fixed start, one step never increases any coordinate. (Mirror
of the library's ascent step `asyncIterAtShares_le_succ`.) Here the shares `m` are positive and the
start `x₀` is nonnegative and post-fixed, `Φ_m(x₀) ≤ x₀`. -/
lemma asyncIterAtSharesFrom_succ_le (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hpre : ∀ R, G.PhiAtShares m x₀ R ≤ x₀ R)
    (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.asyncIterAtSharesFrom m x₀ U (t + 1) R ≤ G.asyncIterAtSharesFrom m x₀ U t R := by
  simp only [asyncIterAtSharesFrom]
  split_ifs
  · exact G.PhiAtShares_asyncIterAtSharesFrom_le m hm hx₀ hpre U t R
  · exact le_rfl

/-- From a post-fixed start the trajectory is antitone at every coordinate. Here the shares `m` are
positive and the start `x₀` is nonnegative and post-fixed, `Φ_m(x₀) ≤ x₀`. -/
lemma asyncIterAtSharesFrom_antitone (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hpre : ∀ R, G.PhiAtShares m x₀ R ≤ x₀ R)
    (U : ℕ → Finset V) (R : V) :
    Antitone fun t => G.asyncIterAtSharesFrom m x₀ U t R :=
  antitone_nat_of_succ_le fun t =>
    G.asyncIterAtSharesFrom_succ_le m hm hx₀ hpre U t R

/-- The descending limit: coordinatewise infimum of the trajectory. JUNK VALUE: `0` where the
trajectory is unbounded below. -/
noncomputable def descLimitAtShares (x₀ : V → ℝ) (U : ℕ → Finset V) (R : V) : ℝ :=
  ⨅ t, G.asyncIterAtSharesFrom m x₀ U t R

/-- A nonnegative trajectory of `Φ_m` is bounded below (by `0`) at every
coordinate. -/
lemma bddBelow_asyncIterAtSharesFrom (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (U : ℕ → Finset V) (R : V) :
    BddBelow (Set.range fun t => G.asyncIterAtSharesFrom m x₀ U t R) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact G.asyncIterAtSharesFrom_nonneg m hm hx₀ U t R

/-- From a post-fixed start the trajectory converges coordinatewise, to its infimum (antitone +
bounded below by `0`). Here the shares `m` are positive and the start `x₀` is nonnegative and
post-fixed, `Φ_m(x₀) ≤ x₀`. -/
lemma tendsto_asyncIterAtSharesFrom_desc (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hpre : ∀ R, G.PhiAtShares m x₀ R ≤ x₀ R)
    (U : ℕ → Finset V) (R : V) :
    Tendsto (fun t => G.asyncIterAtSharesFrom m x₀ U t R) atTop
      (𝓝 (G.descLimitAtShares m x₀ U R)) :=
  tendsto_atTop_ciInf (G.asyncIterAtSharesFrom_antitone m hm hx₀ hpre U R)
    (G.bddBelow_asyncIterAtSharesFrom m hm hx₀ U R)

/-- The descending limit is nonnegative. Here the shares `m` are positive and the start is
nonnegative. -/
lemma zero_le_descLimitAtShares (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (U : ℕ → Finset V) (R : V) :
    0 ≤ G.descLimitAtShares m x₀ U R :=
  le_ciInf fun t => G.asyncIterAtSharesFrom_nonneg m hm hx₀ U t R

/-- **The descending limit is a fixed point** (fair schedules). Mirror of the ascent argument:
`Φ(L) ≤ L` from the contractive invariant, and `L ≤ Φ(L)` from fairness (a later update realizes a
value at most `Φ(x_t)`) plus continuity of `Φ_m` on pointwise-convergent nonnegative sequences. Here
the shares `m` are positive and the start `x₀` is nonnegative and post-fixed, `Φ_m(x₀) ≤ x₀`. -/
lemma isFixedPointAtShares_descLimitAtShares (hm : ∀ R p, 0 < m R p) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hpre : ∀ R, G.PhiAtShares m x₀ R ≤ x₀ R)
    {U : ℕ → Finset V} (hfair : IsFair U) :
    ∀ R, G.PhiAtShares m (G.descLimitAtShares m x₀ U) R = G.descLimitAtShares m x₀ U R := by
  intro R
  have hL0 : ∀ S, 0 ≤ G.descLimitAtShares m x₀ U S :=
    fun S => G.zero_le_descLimitAtShares m hm hx₀ U S
  have hLle : ∀ t S, G.descLimitAtShares m x₀ U S ≤ G.asyncIterAtSharesFrom m x₀ U t S :=
    fun t S => ciInf_le (G.bddBelow_asyncIterAtSharesFrom m hm hx₀ U S) t
  refine le_antisymm ?_ ?_
  · -- `Φ(L) ≤ L`: `Φ(L) ≤ Φ(x_t) ≤ x_t` for every `t`, then pass to the inf
    refine le_ciInf fun t => ?_
    refine le_trans ?_ (G.PhiAtShares_asyncIterAtSharesFrom_le m hm hx₀ hpre U t R)
    exact G.PhiAtShares_mono m hm hL0 (fun S => hLle t S) R
  · -- `L ≤ Φ(L)`: fairness + continuity
    have hcont : Tendsto (fun t => G.PhiAtShares m (G.asyncIterAtSharesFrom m x₀ U t) R)
        atTop (𝓝 (G.PhiAtShares m (G.descLimitAtShares m x₀ U) R)) :=
      G.tendsto_PhiAtShares_apply m hm
        (fun S => G.tendsto_asyncIterAtSharesFrom_desc m hm hx₀ hpre U S) hL0 R
    refine ge_of_tendsto hcont (Eventually.of_forall fun t => ?_)
    obtain ⟨u, htu, hmem⟩ := hfair R t
    have hupd : G.asyncIterAtSharesFrom m x₀ U (u + 1) R
        = G.PhiAtShares m (G.asyncIterAtSharesFrom m x₀ U u) R := by
      simp only [asyncIterAtSharesFrom, if_pos hmem]
    have h1 : G.descLimitAtShares m x₀ U R ≤ G.asyncIterAtSharesFrom m x₀ U (u + 1) R :=
      hLle (u + 1) R
    have h2 : G.PhiAtShares m (G.asyncIterAtSharesFrom m x₀ U u) R
        ≤ G.PhiAtShares m (G.asyncIterAtSharesFrom m x₀ U t) R :=
      G.PhiAtShares_mono m hm (fun S => G.asyncIterAtSharesFrom_nonneg m hm hx₀ U u S)
        (fun S => G.asyncIterAtSharesFrom_antitone m hm hx₀ hpre U S htu) R
    rw [hupd] at h1
    exact le_trans h1 h2

end AsyncFrom

/-! ### Global convergence -/

section GlobalConvergence

variable [DecidableEq V]

/-- **Global convergence (every fair schedule).** Suppose a nonnegative fixed point `Y` of `Φ_m`
exists. Then for every fair schedule `U` and every start `x₀ ≥ 0`, the asynchronous trajectory from
`x₀` converges coordinatewise to `Y` — which, by `fixedPointAtShares_unique`, is the only
nonnegative fixed point; by squeezing the trajectory between the runs from `0` and from a multiple
`s·Y` with `s ≥ 1`. Here the shares `m` are positive. -/
theorem tendsto_asyncIterAtSharesFrom_of_fixedPointAtShares (hm : ∀ R p, 0 < m R p)
    {Y : V → ℝ} (hY : ∀ S, 0 ≤ Y S) (hYfix : ∀ R, G.PhiAtShares m Y R = Y R)
    {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S)
    {U : ℕ → Finset V} (hfair : IsFair U) (R : V) :
    Tendsto (fun t => G.asyncIterAtSharesFrom m x₀ U t R) atTop (𝓝 (Y R)) := by
  classical
  have hYpost : ∀ R, G.PhiAtShares m Y R ≤ Y R := fun R => le_of_eq (hYfix R)
  -- choose the scale `s ≥ 1` with `x₀ ≤ s·Y`
  obtain ⟨s, hs1, hsle⟩ : ∃ s : ℝ, 1 ≤ s ∧ ∀ S, x₀ S ≤ s * Y S := by
    by_cases hL : (Finset.univ : Finset V).Nonempty
    · refine ⟨max 1 ((Finset.univ : Finset V).sup' hL fun S => x₀ S / Y S), le_max_left _ _,
        fun S => ?_⟩
      have hYS : 0 < Y S := G.fixedPointAtShares_pos m hm hY hYfix
      have h1 : x₀ S / Y S ≤
          max 1 ((Finset.univ : Finset V).sup' hL fun S => x₀ S / Y S) :=
        le_trans (Finset.le_sup' (fun S => x₀ S / Y S) (Finset.mem_univ S))
          (le_max_right _ _)
      calc x₀ S = (x₀ S / Y S) * Y S := (div_mul_cancel₀ _ hYS.ne').symm
        _ ≤ max 1 ((Finset.univ : Finset V).sup' hL fun S => x₀ S / Y S) * Y S :=
            mul_le_mul_of_nonneg_right h1 hYS.le
    · refine ⟨1, le_rfl, fun S => ?_⟩
      exact (hL ⟨S, Finset.mem_univ S⟩).elim
  have hspos : 0 < s := lt_of_lt_of_le one_pos hs1
  have hu₀ : ∀ S, 0 ≤ s * Y S := fun S => mul_nonneg hspos.le (hY S)
  have hpre : ∀ R, G.PhiAtShares m (fun S => s * Y S) R ≤ s * Y R :=
    G.PhiAtShares_smul_fixedPoint_le m hm hY hYfix hs1
  -- the upper trajectory descends to a fixed point, which is `Y`
  have hLfix := G.isFixedPointAtShares_descLimitAtShares m hm hu₀ hpre hfair
  have hL0 := fun S => G.zero_le_descLimitAtShares m hm hu₀ U S
  have hLY : G.descLimitAtShares m (fun S => s * Y S) U = Y :=
    G.fixedPointAtShares_unique m hm hL0 hY hLfix hYfix
  have hupper : Tendsto (fun t => G.asyncIterAtSharesFrom m (fun S => s * Y S) U t R)
      atTop (𝓝 (Y R)) := by
    have h := G.tendsto_asyncIterAtSharesFrom_desc m hm hu₀ hpre U R
    rwa [congrFun hLY R] at h
  -- the lower trajectory ascends to the least fixed point, which is `Y`
  have hW0 : ∀ S, 0 ≤ G.asyncChargedLfpAtShares m U S :=
    fun S => G.zero_le_asyncChargedLfpAtShares m hm hY hYpost U S
  have hWfix : ∀ R,
      G.PhiAtShares m (G.asyncChargedLfpAtShares m U) R = G.asyncChargedLfpAtShares m U R :=
    G.isFixedPointAtShares_asyncChargedLfpAtShares m hm hY hYpost hfair
  have hWY : G.asyncChargedLfpAtShares m U = Y :=
      G.fixedPointAtShares_unique m hm hW0 hY hWfix hYfix
  have hlower : Tendsto (fun t => G.asyncIterAtSharesFrom m (0 : V → ℝ) U t R)
      atTop (𝓝 (Y R)) := by
    have h := G.tendsto_asyncIterAtShares m hm hY hYpost U R
    rw [congrFun hWY R] at h
    have heq : ∀ t, G.asyncIterAtSharesFrom m (0 : V → ℝ) U t R
        = G.asyncIterAtShares m U t R :=
      fun t => congrFun (G.asyncIterAtSharesFrom_zero m U t) R
    exact h.congr fun t => (heq t).symm
  -- squeeze the middle trajectory
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
    (fun t => ?_) (fun t => ?_)
  · exact G.asyncIterAtSharesFrom_start_mono m hm (fun _ => le_rfl) hx₀ U t R
  · exact G.asyncIterAtSharesFrom_start_mono m hm hx₀ hsle U t R

end GlobalConvergence

/-! ### Consequences — the plain operator, masks -/

/-- The plain operator is the operator at shares at `m ≡ 1`. -/
lemma PhiAtShares_one_eq_Phi (x : V → ℝ) (R : V) :
    G.PhiAtShares (fun _ _ => (1 : ℝ)) x R = G.Φ x R := by
  simp only [PhiAtShares, Φ, one_mul]

/-- **The existence side, plain operator** — `Φ` admits a nonnegative fixed
point iff `G` is productive: a fixed point traps the iteration from `0`
below it, so the iteration converges everywhere and productivity follows
(`productive_iff_forall_exists_lim`);
conversely `Γ̄` is a fixed point on productive skeletons. With uniqueness
(`fixedPointAtShares_unique` at `m ≡ 1`, through `PhiAtShares_one_eq_Phi`), productive skeletons
have exactly one nonnegative fixed point and non-productive skeletons none. -/
theorem exists_nonneg_fixedPoint_iff_productive :
    (∃ Y : V → ℝ, (∀ S, 0 ≤ Y S) ∧ ∀ R, G.Φ Y R = Y R) ↔ G.Productive := by
  constructor
  · rintro ⟨Y, hY, hYfix⟩
    rw [G.productive_iff_forall_exists_lim]
    intro R
    have hpost : ∀ R, G.Φ Y R ≤ Y R := fun R => le_of_eq (hYfix R)
    have hbdd : BddAbove (Set.range fun k => (G.Φ^[k] (0 : V → ℝ)) R) := by
      refine ⟨Y R, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact G.iter_le_postfixed hY hpost k R
    exact ⟨⨆ k, (G.Φ^[k] (0 : V → ℝ)) R,
      tendsto_atTop_ciSup (G.iter_monotone R) hbdd⟩
  · intro hG
    exact ⟨G.stepChargedLfp, fun S => G.zero_le_stepChargedLfp S,
      G.isFixedPoint_stepChargedLfp hG⟩

end Skeleton

end PricedGrammars
