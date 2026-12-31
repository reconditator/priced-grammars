/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionChargePositive -- shake: keep (name)
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.ThomsonMatrices
public import PricedGrammars.Solver.StateLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# Newton's step from below, in the reciprocal of the solved charge

In the coordinate `u = 1/x` the pricing equation reads `u = G(u)` with
`G(u)(R) = Σ_p (m_p/n_R)/(γ_p + Σ_S c_p(S)/u(S))`. Newton's step for this equation at a subsolution
`x` of the pricing equation stays below the solved charge, as Newton's step for the pricing
equation itself at a supersolution stays above it. The step is `x⁻ = 1/v`, where `v` is the
conductance of the policy of descents read at `x`: stop at a production `p` with probability
`γ_p/γ_x(p)`, descend to a reference of `S` with probability `x(S)/γ_x(p)`. On the other side, the
Newton step from above is the energy of the law read at the state.

## Main definitions

* `Skeleton.reciprocalPhi` — the map `G`, `G(u) = 1/Φ(1/u)`.
* `Skeleton.reciprocalTangentMap`, `Skeleton.reciprocalTangentConst` — the matrix
  `K_x(R,S) = n_R⁻¹·Σ_p m_p·c_p(S)·x(S)²/γ_x(p)²` and the vector
  `b_x(R) = n_R⁻¹·Σ_p m_p·γ_p/γ_x(p)²`.
* `Skeleton.newtonStepBelow` — `x⁻ = 1/((1 − K_x)⁻¹·b_x)`, read where `1 − K_x` is invertible.
* `Skeleton.statePolicy` — the policy of descents read at a nonnegative state.

## Main results

At a positive charge and positive unnormalised shares, for a subsolution `x` (`0 ≤ x ≤ Φ(x)`, the
state `0` included):

* `Skeleton.realRadius_reciprocalTangentMap_lt_one` — `ρ(K_x) < 1`.
* `Skeleton.chargedPhiAtShares_le_newtonStepBelow`, `Skeleton.isSubsolution_newtonStepBelow`,
  `Skeleton.newtonStepBelow_le` — `x ≤ Φ(x) ≤ x⁻ ≤ Γ`, and `x⁻` is again a subsolution, `Γ` a
  nonnegative fixed point.
* `Skeleton.conductance_statePolicy` — the conductance of the policy read at `x` is `1/x⁻`.
* `Skeleton.hasFDerivAt_reciprocalPhi`, `Skeleton.inv_newtonStepBelow_eq_sub` — for `x > 0` the
  matrix `K_x` is the derivative of `G` at `1/x`, and at every subsolution
  `1/x⁻ = u − (1 − K_x)⁻¹·(u − G(u))` at `u = 1/x`.
* `Skeleton.reciprocalTangentMap_eq` — `K_x(R,S) = Φ(x)(R)⁻²·D_x(R,S)·x(S)²`, `D_x` the tangent map
  of the pricing map, so `K_x` is read off the matrix of the step from above.
* `Skeleton.newtonStepBelow_eq_self_iff` — `x⁻ = x` exactly at the solved charge.

At a positive charge and positive unnormalised shares, at every nonnegative state `x` with
`ρ(K_x) < 1`, subsolution or not:

* `Skeleton.isSubsolution_newtonStepBelow_of_realRadius_lt_one`,
  `Skeleton.newtonStepBelow_le_of_realRadius_lt_one` — `x⁻` is a subsolution and `x⁻ ≤ Γ`.
* `Skeleton.realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one`,
  `Skeleton.isSubsolution_newtonStepBelow_and_le_of_shareScale_le_one` — at share scale at most one,
  share vectors included, `ρ(K_x) < 1` holds at every nonnegative state, so no test is needed.

At a positive charge and positive unnormalised shares, at a nonnegative state `x` whose tangent map
has spectral radius below one:

* `Skeleton.energy_stateLaw` — the energy of the law read at `x` is the Newton step from above `x⁺`.

## Modeling decisions

* The matrix and the vector are defined at every state; the policy of descents and the law are the
  readings of the same numbers at a nonnegative state.
* The solved charge enters as a hypothesised nonnegative fixed point `Γ`; there is at most one.
* Conductance and energy are least solutions in `[0, ∞]`; both are finite here.
* The law read at a state is `Skeleton.stateLaw`, `Q_x(p|R) = m_p·Φ(x)(R)/(n_R·γ_x(p))`.
* Shares are positive and need not be normalised.

## Scope

* The rate of the step and the iteration are not treated here.
* At a state that is not a subsolution the step is a subsolution where `ρ(K_x) < 1`, which holds at
  share scale at most one. Above it `ρ(K_x) < 1` can fail, and the step can be negative
  (`NewtonFromBelowWitness.newtonStepBelow_neg`).
* The energy is read where `ρ(D_x) < 1`.

## Tags

Newton step, conductance, energy, subsolution, solved charge
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The reciprocal equation -/

/-- **The pricing map in the reciprocal coordinate**: `G(u) = 1/Φ(1/u)`, entrywise. JUNK VALUE:
`1/0 = 0`, so an entry `u(S) = 0` reads as a state entry `0`. -/
noncomputable def reciprocalPhi (γ m : G.ProdFun) (u : V → ℝ) : V → ℝ :=
  fun R => (G.chargedPhiAtShares γ m (fun S => (u S)⁻¹) R)⁻¹

/-- **The reciprocal pricing map `G`, entry by entry**:
`G(u)(R) = n_R⁻¹·Σ_p m_p/(γ_p + Σ_S c_p(S)/u(S))`. -/
theorem reciprocalPhi_apply (u : V → ℝ) (R : V) :
    reciprocalPhi γ m u R =
      (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ (fun S => (u S)⁻¹) p)⁻¹ := by
  rw [reciprocalPhi, chargedPhiAtShares_apply, inv_div, div_eq_inv_mul]

/-- **The reciprocal tangent map** at a state `x`, the matrix
`K_x(R,S) = n_R⁻¹·Σ_p m_p·c_p(S)·x(S)²/γ_x(p)²`. -/
noncomputable def reciprocalTangentMap (γ m : G.ProdFun) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => (G.n R : ℝ)⁻¹ *
    ∑ p : G.Production R, m R p * ((G.mult R p S : ℝ) * x S ^ 2) / (G.prodCharge γ x p) ^ 2

/-- **The constant that goes with the reciprocal tangent map** at a state `x`:
`b_x(R) = n_R⁻¹·Σ_p m_p·γ_p/γ_x(p)²`. -/
noncomputable def reciprocalTangentConst (γ m : G.ProdFun) (x : V → ℝ) : V → ℝ :=
  fun R => (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * γ R p / (G.prodCharge γ x p) ^ 2

/-- The reciprocal tangent map with its constant, in one sum over the productions:
`b_x + K_x·z = n_R⁻¹·Σ_p m_p·(γ_p + Σ_S c_p(S)·x(S)²·z(S))/γ_x(p)²`. -/
theorem reciprocalTangentConst_add_mulVec (γ m : G.ProdFun) (x z : V → ℝ) (R : V) :
    reciprocalTangentConst γ m x R + (reciprocalTangentMap γ m x *ᵥ z) R =
      (G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
        m R p * G.prodCharge γ (fun S => x S ^ 2 * z S) p / (G.prodCharge γ x p) ^ 2 := by
  simp only [reciprocalTangentConst, reciprocalTangentMap, Matrix.mulVec, dotProduct,
    Matrix.of_apply, prodCharge]
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun S _ => by ring

section Nonneg

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)

include hm in
/-- The reciprocal tangent map is nonnegative at every state, at positive unnormalised shares. -/
theorem reciprocalTangentMap_nonneg (x : V → ℝ) (R S : V) : 0 ≤ reciprocalTangentMap γ m x R S :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun p _ =>
    div_nonneg (mul_nonneg (hm R p).le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
      (sq_nonneg _))

include hγ hm in
/-- The constant `b_x` that goes with the reciprocal tangent map is positive at every rule and every
nonnegative state `x`, at a positive charge and positive unnormalised shares. -/
theorem reciprocalTangentConst_pos {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    0 < reciprocalTangentConst γ m x R := by
  have hne : Nonempty (G.Production R) := G.nonempty _
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  exact mul_pos (inv_pos.2 hn) (Finset.sum_pos (fun p _ => div_pos (mul_pos (hm R p) (hγ R p))
    (pow_pos (prodCharge_pos_of_pos_charge hγ hx p) 2)) Finset.univ_nonempty)

include hγ in
/-- **The affine tangent map agrees with the reciprocal pricing map at the state**:
`b_x + K_x·(1/x) = 1/Φ(x)` at every nonnegative state `x`, zero entries included, at a positive
charge. Here `K_x` is the reciprocal tangent map and `b_x` its constant. -/
theorem reciprocalTangentConst_add_mulVec_inv {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    reciprocalTangentConst γ m x R + (reciprocalTangentMap γ m x *ᵥ fun S => (x S)⁻¹) R =
      (G.chargedPhiAtShares γ m x R)⁻¹ := by
  rw [reciprocalTangentConst_add_mulVec, chargedPhiAtShares_apply, inv_div, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : (fun S => x S ^ 2 * (x S)⁻¹) = x := by
    funext S
    by_cases h : x S = 0
    · simp [h]
    · field_simp
  rw [h]
  have := (prodCharge_pos_of_pos_charge hγ hx p).ne'
  field_simp

/-- A column of the reciprocal tangent map at a zero entry of the state vanishes, so the matrix
takes the same value on two vectors that agree at the nonzero entries of the state. -/
theorem reciprocalTangentMap_mulVec_congr {x z z' : V → ℝ} (h : ∀ S, x S ≠ 0 → z S = z' S) :
    reciprocalTangentMap γ m x *ᵥ z = reciprocalTangentMap γ m x *ᵥ z' := by
  funext R
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : x S = 0
  · simp [reciprocalTangentMap, hS]
  · rw [h S hS]

include hγ in
/-- A supersolution of the tangent equation at a subsolution: `1/x`, with `1/Φ(x)` in place of the
infinite entries, at a positive charge. -/
theorem reciprocalTangent_affine_le {x : V → ℝ} (hx : G.IsSubsolution γ m x) (R : V) :
    reciprocalTangentConst γ m x R + (reciprocalTangentMap γ m x *ᵥ fun S =>
        if x S = 0 then (G.chargedPhiAtShares γ m x S)⁻¹ else (x S)⁻¹) R ≤
      if x R = 0 then (G.chargedPhiAtShares γ m x R)⁻¹ else (x R)⁻¹ := by
  rw [reciprocalTangentMap_mulVec_congr (z' := fun S => (x S)⁻¹) fun S hS => by simp [hS],
    reciprocalTangentConst_add_mulVec_inv hγ hx.1 R]
  split_ifs with h
  · exact le_rfl
  · exact inv_anti₀ (lt_of_le_of_ne (hx.1 R) (Ne.symm h)) (hx.2 R)

end Nonneg

/-! ### The step from below -/

section Step

variable [DecidableEq V]

/-- **Newton's step from below** `x⁻ = 1/v`, with `v = (1 − K_x)⁻¹·b_x` the solution of the tangent
equation `v = b_x + K_x·v` of the reciprocal pricing map. Here `K_x` is the reciprocal tangent map
and `b_x` its constant. JUNK VALUE: `0` where `1 − K_x` is not invertible, and at a rule where `v`
is `0`. -/
noncomputable def newtonStepBelow (γ m : G.ProdFun) (x : V → ℝ) : V → ℝ :=
  fun R => (((1 - reciprocalTangentMap γ m x)⁻¹ *ᵥ reciprocalTangentConst γ m x) R)⁻¹

/-! At a nonnegative state the step from below needs only `ρ(K_x) < 1`. -/

section AnyState

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}

include hγ hm in
/-- **At share scale at most one the reciprocal tangent map is subcritical at every nonnegative
state**, subsolution or not: `ρ(K_x) < 1` for `x ≥ 0`, at a positive charge and positive shares
whose scale is at most one at every rule. The matrix lowers the constant vector `1` at every
rule. -/
theorem realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one
    (hms : ∀ R, G.shareScale m R ≤ 1) (hx0 : ∀ S, 0 ≤ x S) :
    Matrix.realRadius (reciprocalTangentMap γ m x) < 1 := by
  -- one row at the constant vector `1`
  have hrow : ∀ R, (reciprocalTangentMap γ m x *ᵥ fun _ => (1 : ℝ)) R < 1 := by
    intro R
    have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    have h1 := reciprocalTangentConst_add_mulVec γ m x (fun _ => (1 : ℝ)) R
    have hterm : ∀ p : G.Production R, m R p * (∑ S, (G.mult R p S : ℝ) * x S ^ 2) /
        G.prodCharge γ x p ^ 2 < m R p := by
      intro p
      have hA : 0 < G.prodCharge γ x p := prodCharge_pos_of_pos_charge hγ hx0 p
      have hle : ∑ S, (G.mult R p S : ℝ) * x S ^ 2 < G.prodCharge γ x p ^ 2 := by
        have h2 : ∑ S, (G.mult R p S : ℝ) * x S ^ 2 ≤ (∑ S, (G.mult R p S : ℝ) * x S) ^ 2 := by
          refine le_trans (Finset.sum_le_sum fun S _ => ?_)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S))
          have : (G.mult R p S : ℝ) ≤ (G.mult R p S : ℝ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero _
          nlinarith [sq_nonneg (x S)]
        have h3 : 0 ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
          Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S)
        refine h2.trans_lt ?_
        rw [prodCharge]
        have := hγ R p
        nlinarith
      rw [div_lt_iff₀ (pow_pos hA 2)]
      exact mul_lt_mul_of_pos_left hle (hm R p)
    have hK : (reciprocalTangentMap γ m x *ᵥ fun _ => (1 : ℝ)) R =
        (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p * (∑ S, (G.mult R p S : ℝ) * x S ^ 2) /
          G.prodCharge γ x p ^ 2 := by
      have h4 : reciprocalTangentConst γ m x R = (G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
          m R p * γ R p / G.prodCharge γ x p ^ 2 := rfl
      have h5 := h1
      rw [h4] at h5
      have h6 : ∑ p : G.Production R, m R p * G.prodCharge γ (fun S => x S ^ 2 * 1) p /
          G.prodCharge γ x p ^ 2 = (∑ p : G.Production R, m R p * γ R p / G.prodCharge γ x p ^ 2) +
          ∑ p : G.Production R, m R p * (∑ S, (G.mult R p S : ℝ) * x S ^ 2) /
            G.prodCharge γ x p ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [prodCharge, mul_one]
        ring
      rw [h6, mul_add] at h5
      linarith
    rw [hK]
    calc _ < (G.n R : ℝ)⁻¹ * ∑ p : G.Production R, m R p :=
          mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hterm p)
            (inv_pos.2 hn)
      _ = G.shareScale m R := by rw [shareScale_apply]; ring
      _ ≤ 1 := hms R
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ i, c ≤ 1 - (reciprocalTangentMap γ m x *ᵥ fun _ => (1 : ℝ)) i :=
    Finite.exists_pos_le_of_forall_pos fun i => sub_pos.2 (hrow i)
  exact Matrix.realRadius_lt_one_of_affine_le (reciprocalTangentMap_nonneg hm x) hc hcb
    (z := fun _ => 1) (fun _ => zero_le_one) fun i => by linarith

variable (hx0 : ∀ S, 0 ≤ x S) (hρ : Matrix.realRadius (reciprocalTangentMap γ m x) < 1)

include hρ in
/-- Where the reciprocal tangent map `K_x` at a state `x` has `ρ(K_x) < 1`, the reciprocal of
Newton's step from below `x⁻` solves the tangent equation `1/x⁻ = b_x + K_x·(1/x⁻)`, with `b_x` the
constant of `K_x`. -/
theorem inv_newtonStepBelow_eq_of_realRadius_lt_one (R : V) :
    (newtonStepBelow γ m x R)⁻¹ = reciprocalTangentConst γ m x R +
      (reciprocalTangentMap γ m x *ᵥ fun S => (newtonStepBelow γ m x S)⁻¹) R := by
  simp only [newtonStepBelow, inv_inv]
  exact congrFun (Matrix.inv_one_sub_mulVec_eq_add
    (Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ) _) R

include hγ hm hx0 hρ in
/-- At a nonnegative state `x` whose reciprocal tangent map `K_x` has `ρ(K_x) < 1`, the step from
below is positive at every rule, at a positive charge and positive unnormalised shares. -/
theorem newtonStepBelow_pos_of_realRadius_lt_one (R : V) : 0 < newtonStepBelow γ m x R := by
  have hK := reciprocalTangentMap_nonneg (γ := γ) hm x
  have hb := fun S => reciprocalTangentConst_pos hγ hm hx0 S
  have h0 : ∀ S, 0 ≤ ((1 - reciprocalTangentMap γ m x)⁻¹ *ᵥ reciprocalTangentConst γ m x) S :=
    Matrix.mulVec_nonneg (Matrix.inv_one_sub_nonneg hK
      (Matrix.summable_pow_apply_of_realRadius_lt_one hρ)) fun S => (hb S).le
  refine inv_pos.2 ?_
  rw [Matrix.inv_one_sub_mulVec_eq_add (Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ)]
  exact add_pos_of_pos_of_nonneg (hb R) (Matrix.mulVec_nonneg hK h0 R)

include hγ hm hx0 hρ in
/-- **Newton's step from below is a subsolution** at every nonnegative state `x` whose reciprocal
tangent map `K_x` has `ρ(K_x) < 1`, at a positive charge and positive unnormalised shares. The state
itself need not be a subsolution. -/
theorem isSubsolution_newtonStepBelow_of_realRadius_lt_one :
    G.IsSubsolution γ m (newtonStepBelow γ m x) := by
  have hy := newtonStepBelow_pos_of_realRadius_lt_one hγ hm hx0 hρ
  refine ⟨fun R => (hy R).le, fun R => ?_⟩
  set y := newtonStepBelow γ m x with hydef
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΦ : 0 < G.chargedPhiAtShares γ m y R :=
    chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ (fun S => (hy S).le) p
  refine (inv_le_inv₀ hΦ (hy R)).1 ?_
  rw [inv_newtonStepBelow_eq_of_realRadius_lt_one hρ R, reciprocalTangentConst_add_mulVec,
    chargedPhiAtShares_apply, inv_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (inv_nonneg.2 hn.le)
  have hB : 0 < G.prodCharge γ y p := prodCharge_pos_of_pos_charge hγ (fun S => (hy S).le) p
  have hA : 0 < G.prodCharge γ x p := prodCharge_pos_of_pos_charge hγ hx0 p
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hm R p).le
  -- the inequality of Cauchy and Schwarz between the charge and the references of `p`
  have key : ∀ t : ℝ, 2 * t * G.prodCharge γ x p ≤
      t ^ 2 * G.prodCharge γ (fun S => x S ^ 2 * (y S)⁻¹) p + G.prodCharge γ y p := by
    intro t
    have h1 : 2 * t * γ R p ≤ t ^ 2 * γ R p + γ R p := by
      nlinarith [mul_nonneg (hγ R p).le (sq_nonneg (t - 1))]
    have h2 : ∀ S, 2 * t * ((G.mult R p S : ℝ) * x S) ≤
        t ^ 2 * ((G.mult R p S : ℝ) * (x S ^ 2 * (y S)⁻¹)) + (G.mult R p S : ℝ) * y S := by
      intro S
      have h3 : 0 ≤ (G.mult R p S : ℝ) * ((t * x S - y S) ^ 2 * (y S)⁻¹) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hy S).le))
      have h4 : (t * x S - y S) ^ 2 * (y S)⁻¹ =
          t ^ 2 * (x S ^ 2 * (y S)⁻¹) - 2 * t * x S + y S := by
        have := (hy S).ne'
        field_simp
        ring
      rw [h4] at h3
      linarith
    simp only [prodCharge]
    calc 2 * t * (γ R p + ∑ S, (G.mult R p S : ℝ) * x S)
        = 2 * t * γ R p + ∑ S, 2 * t * ((G.mult R p S : ℝ) * x S) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ (t ^ 2 * γ R p + γ R p) + ∑ S, (t ^ 2 * ((G.mult R p S : ℝ) * (x S ^ 2 * (y S)⁻¹)) +
            (G.mult R p S : ℝ) * y S) := add_le_add h1 (Finset.sum_le_sum fun S _ => h2 S)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have h := key (G.prodCharge γ y p / G.prodCharge γ x p)
  have h5 : 2 * (G.prodCharge γ y p / G.prodCharge γ x p) * G.prodCharge γ x p =
      2 * G.prodCharge γ y p := by field_simp
  rw [h5] at h
  rw [inv_eq_one_div, div_le_div_iff₀ hB (pow_pos hA 2)]
  have h6 : G.prodCharge γ y p * G.prodCharge γ x p ^ 2 ≤ G.prodCharge γ y p ^ 2 *
      G.prodCharge γ (fun S => x S ^ 2 * (y S)⁻¹) p := by
    have := mul_le_mul_of_nonneg_right (show G.prodCharge γ y p ≤
      (G.prodCharge γ y p / G.prodCharge γ x p) ^ 2 *
        G.prodCharge γ (fun S => x S ^ 2 * (y S)⁻¹) p by linarith) (pow_pos hA 2).le
    refine this.trans (le_of_eq ?_)
    field_simp
  have h7 := le_of_mul_le_mul_left (show G.prodCharge γ y p * G.prodCharge γ x p ^ 2 ≤
    G.prodCharge γ y p * (G.prodCharge γ y p *
      G.prodCharge γ (fun S => x S ^ 2 * (y S)⁻¹) p) by rw [← mul_assoc, ← sq]; exact h6) hB
  linarith

include hγ hm hx0 hρ in
/-- **Newton's step from below stays below the solved charge** from every nonnegative state `x`
whose reciprocal tangent map `K_x` has `ρ(K_x) < 1`, at a positive charge and positive unnormalised
shares. -/
theorem newtonStepBelow_le_of_realRadius_lt_one {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (R : V) :
    newtonStepBelow γ m x R ≤ Γ R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
    (isSubsolution_newtonStepBelow_of_realRadius_lt_one hγ hm hx0 hρ) hΓ.isSupersolution R

include hγ hm hx0 in
/-- **At share scale at most one no test is needed.** At a positive charge and positive shares whose
scale is at most one at every rule, share vectors included, Newton's step from below takes every
nonnegative state to a subsolution at most the solved charge. -/
theorem isSubsolution_newtonStepBelow_and_le_of_shareScale_le_one
    (hms : ∀ R, G.shareScale m R ≤ 1) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.IsSubsolution γ m (newtonStepBelow γ m x) ∧ ∀ R, newtonStepBelow γ m x R ≤ Γ R := by
  have hρ := realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one hγ hm hms hx0
  exact ⟨isSubsolution_newtonStepBelow_of_realRadius_lt_one hγ hm hx0 hρ,
    newtonStepBelow_le_of_realRadius_lt_one hγ hm hx0 hρ hΓ⟩

end AnyState

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
  (hx : G.IsSubsolution γ m x)

include hγ hm hx in
/-- **The reciprocal tangent map at a subsolution is subcritical**: `ρ(K_x) < 1` whenever
`0 ≤ x ≤ Φ(x)`, at a positive charge and positive unnormalised shares. -/
theorem realRadius_reciprocalTangentMap_lt_one :
    Matrix.realRadius (reciprocalTangentMap γ m x) < 1 := by
  obtain ⟨c, hc, hcb⟩ :=
    Finite.exists_pos_le_of_forall_pos (reciprocalTangentConst_pos hγ hm hx.1)
  refine Matrix.realRadius_lt_one_of_affine_le (reciprocalTangentMap_nonneg hm x) hc hcb
    (fun i => ?_) (reciprocalTangent_affine_le hγ hx)
  split_ifs
  · exact inv_nonneg.2 (chargedPhiAtShares_nonneg (fun R p => (hm R p).le)
      (fun R p => (hγ R p).le) hx.1 i)
  · exact inv_nonneg.2 (hx.1 i)

include hγ hm hx in
/-- At a subsolution `x`, the reciprocal of Newton's step from below `x⁻` solves the tangent
equation `1/x⁻ = b_x + K_x·(1/x⁻)`, at a positive charge and positive unnormalised shares. Here
`K_x` is the reciprocal tangent map and `b_x` its constant. -/
theorem inv_newtonStepBelow_eq (R : V) :
    (newtonStepBelow γ m x R)⁻¹ = reciprocalTangentConst γ m x R +
      (reciprocalTangentMap γ m x *ᵥ fun S => (newtonStepBelow γ m x S)⁻¹) R :=
  inv_newtonStepBelow_eq_of_realRadius_lt_one (realRadius_reciprocalTangentMap_lt_one hγ hm hx) R

include hγ hm hx in
/-- The step from below is positive at every rule, at every subsolution, at a positive charge and
positive unnormalised shares. -/
theorem newtonStepBelow_pos (R : V) : 0 < newtonStepBelow γ m x R :=
  newtonStepBelow_pos_of_realRadius_lt_one hγ hm hx.1
    (realRadius_reciprocalTangentMap_lt_one hγ hm hx) R

include hγ hm hx in
/-- **One operator step lands below Newton's step from below**: `Φ(x) ≤ x⁻` at every subsolution
`x`, at a positive charge and positive unnormalised shares. -/
theorem chargedPhiAtShares_le_newtonStepBelow (R : V) :
    G.chargedPhiAtShares γ m x R ≤ newtonStepBelow γ m x R := by
  have hρ := realRadius_reciprocalTangentMap_lt_one hγ hm hx
  have hK := reciprocalTangentMap_nonneg (γ := γ) hm x
  have hle := Matrix.inv_one_sub_mulVec_le_of_affine_le hK hρ (reciprocalTangent_affine_le hγ hx)
  have hΦ : 0 < G.chargedPhiAtShares γ m x R :=
    chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ hx.1 p
  refine (le_inv_comm₀ hΦ (inv_pos.1 (newtonStepBelow_pos hγ hm hx R))).2 ?_
  rw [Matrix.inv_one_sub_mulVec_eq_add (Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ),
    ← reciprocalTangentConst_add_mulVec_inv hγ hx.1 R]
  refine (add_le_add_right (Matrix.mulVec_mono hK hle R) _).trans (le_of_eq ?_)
  exact congrArg (reciprocalTangentConst γ m x R + ·) (congrFun
    (reciprocalTangentMap_mulVec_congr fun S hS => by simp [hS]) R)

include hγ hm hx in
/-- **Newton's step from below does not decrease a subsolution**: `x ≤ x⁻`, at a positive charge and
positive unnormalised shares. -/
theorem le_newtonStepBelow (R : V) : x R ≤ newtonStepBelow γ m x R :=
  (hx.2 R).trans (chargedPhiAtShares_le_newtonStepBelow hγ hm hx R)

include hγ hm hx in
/-- **Newton's step from below is again a subsolution**, at every subsolution, at a positive charge
and positive unnormalised shares. -/
theorem isSubsolution_newtonStepBelow : G.IsSubsolution γ m (newtonStepBelow γ m x) :=
  isSubsolution_newtonStepBelow_of_realRadius_lt_one hγ hm hx.1
    (realRadius_reciprocalTangentMap_lt_one hγ hm hx)

variable {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hx hΓ in
/-- **Newton's step from below stays below the solved charge**: `x⁻ ≤ Γ`, for a nonnegative fixed
point `Γ`, at every subsolution `x`, at a positive charge and positive unnormalised shares. -/
theorem newtonStepBelow_le (R : V) : newtonStepBelow γ m x R ≤ Γ R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
    (isSubsolution_newtonStepBelow hγ hm hx) hΓ.isSupersolution R

include hγ hm hx hΓ in
/-- **A subsolution is fixed by the step exactly when it is the solved charge**, at a positive
charge and positive unnormalised shares. -/
theorem newtonStepBelow_eq_self_iff : newtonStepBelow γ m x = x ↔ x = Γ := by
  constructor
  · intro h
    have hfix : G.IsNonnegFixedPoint γ m x := ⟨hx.1, fun R => le_antisymm
      ((chargedPhiAtShares_le_newtonStepBelow hγ hm hx R).trans (congrFun h R).le) (hx.2 R)⟩
    exact (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hfix).symm.trans
      (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hΓ)
  · rintro rfl
    exact funext fun R => le_antisymm (newtonStepBelow_le hγ hm hx hΓ R)
      (le_newtonStepBelow hγ hm hx R)

/-! ### The step is Newton's step for the reciprocal equation -/

include hγ in
omit [DecidableEq V] in
/-- **The reciprocal tangent map `K_x` is the derivative of the reciprocal pricing map** at `1/x`,
for a positive state `x` and a positive charge. -/
theorem hasFDerivAt_reciprocalPhi (hx0 : ∀ S, 0 < x S) :
    HasFDerivAt (reciprocalPhi γ m)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (reciprocalTangentMap γ m x)))
      (fun S => (x S)⁻¹) := by
  rw [show reciprocalPhi γ m = fun u R => (G.n R : ℝ)⁻¹ * ∑ p : G.Production R,
    m R p * (G.prodCharge γ (fun S => (u S)⁻¹) p)⁻¹ from
      funext fun u => funext fun R => reciprocalPhi_apply u R]
  refine hasFDerivAt_pi'' fun R => ?_
  have h1 : ∀ S : V, HasFDerivAt (fun u : V → ℝ => (u S)⁻¹)
      ((-((x S)⁻¹ ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) S)
      (fun S => (x S)⁻¹) := fun S =>
    HasDerivAt.comp_hasFDerivAt (f := fun u : V → ℝ => u S) (fun S => (x S)⁻¹)
      (hasDerivAt_inv (inv_ne_zero (hx0 S).ne')) (hasFDerivAt_apply S (fun S => (x S)⁻¹))
  have h2 : ∀ p : G.Production R, HasFDerivAt
      (fun u : V → ℝ => G.prodCharge γ (fun S => (u S)⁻¹) p)
      (∑ S, (G.mult R p S : ℝ) • ((-((x S)⁻¹ ^ 2)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) S))
      (fun S => (x S)⁻¹) := fun p =>
    (HasFDerivAt.fun_sum fun S _ => (h1 S).const_mul (G.mult R p S : ℝ)).const_add (γ R p)
  have hxx : (fun S => ((x S)⁻¹)⁻¹) = x := funext fun S => inv_inv _
  have hpc : ∀ p : G.Production R, G.prodCharge γ (fun S => ((x S)⁻¹)⁻¹) p ≠ 0 := fun p => by
    rw [hxx]
    exact (prodCharge_pos_of_pos_charge hγ (fun S => (hx0 S).le) p).ne'
  have h3 := (HasFDerivAt.fun_sum fun (p : G.Production R) (_ : p ∈ Finset.univ) =>
    (HasDerivAt.comp_hasFDerivAt (f := fun u : V → ℝ => G.prodCharge γ (fun S => (u S)⁻¹) p)
      (fun S => (x S)⁻¹) (hasDerivAt_inv (hpc p)) (h2 p)).const_mul (m R p)).const_mul
        (G.n R : ℝ)⁻¹
  refine h3.congr_fderiv ?_
  ext v
  simp only [hxx, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    reciprocalTangentMap, Matrix.of_apply]
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have := (hx0 S).ne'
  field_simp

include hγ hm hx in
/-- **The Newton form.** At a subsolution `x`, with `u = 1/x` (an entry `x(S) = 0` read as
`u(S) = 0`): `1/x⁻ = u − (1 − K_x)⁻¹·(u − G(u))`, `x⁻` Newton's step from below, `G` the reciprocal
pricing map and `K_x` the reciprocal tangent map, at a positive charge and positive unnormalised
shares. -/
theorem inv_newtonStepBelow_eq_sub (R : V) :
    (newtonStepBelow γ m x R)⁻¹ = (x R)⁻¹ - ((1 - reciprocalTangentMap γ m x)⁻¹ *ᵥ
      fun S => (x S)⁻¹ - reciprocalPhi γ m (fun T => (x T)⁻¹) S) R := by
  have h := congrFun (Matrix.inv_one_sub_mulVec_eq_sub_inv_one_sub_mulVec_defect
    (realRadius_reciprocalTangentMap_lt_one hγ hm hx) (reciprocalTangentConst γ m x)
    (fun S => (x S)⁻¹)) R
  rw [newtonStepBelow, inv_inv, h, Pi.sub_apply]
  congr 2
  refine funext fun S => ?_
  have h2 := reciprocalTangentConst_add_mulVec_inv (m := m) hγ hx.1 S
  simp only [Pi.sub_apply, reciprocalPhi, inv_inv]
  linarith

include hγ hm in
omit [DecidableEq V] in
/-- **The two tangent maps differ by diagonal factors**: `K_x(R,S) = Φ(x)(R)⁻²·D_x(R,S)·x(S)²`, with
`K_x` the reciprocal tangent map and `D_x` the tangent map of the pricing map at a nonnegative state
`x`, at a positive charge and positive unnormalised shares. -/
theorem reciprocalTangentMap_eq (hx0 : ∀ S, 0 ≤ x S) (R S : V) :
    reciprocalTangentMap γ m x R S =
      (G.chargedPhiAtShares γ m x R ^ 2)⁻¹ * G.tangentMap γ m x R S * x S ^ 2 := by
  have hΦ : G.chargedPhiAtShares γ m x R ≠ 0 :=
    (chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ hx0 p).ne'
  rw [tangentMap_apply, reciprocalTangentMap, Matrix.of_apply]
  have h : ∑ p : G.Production R, m R p * ((G.mult R p S : ℝ) * x S ^ 2) / G.prodCharge γ x p ^ 2 =
      (∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ x p ^ 2) * x S ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h]
  field_simp

end Step

/-! ### The policy of descents read at a state -/

/-- **The policy of descents read at a nonnegative state** `x`, at a positive charge `γ`: stop at
the production `p` with probability `γ_p/γ_x(p)`, descend to a reference of `S` with probability
`x(S)/γ_x(p)`. At a nonnegative fixed point it is the solved policy
(`Skeleton.statePolicy_eq_solvedPolicy`). -/
noncomputable def statePolicy (hγ : G.IsPositiveCharge γ) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    G.ConductancePolicy where
  stop R p := γ R p / G.prodCharge γ x p
  step R p o := x o.1 / G.prodCharge γ x p
  stop_nonneg R p := div_nonneg (hγ R p).le (prodCharge_pos_of_pos_charge hγ hx p).le
  step_nonneg R p o := div_nonneg (hx _) (prodCharge_pos_of_pos_charge hγ hx p).le
  sum_eq_one R p := by
    have hp := (prodCharge_pos_of_pos_charge hγ hx p).ne'
    rw [← Finset.sum_div, Finset.sum_sigma_eq_sum_nsmul _ x, ← add_div]
    exact div_self hp

/-- At a nonnegative fixed point the policy of descents read at the state is the solved policy, at a
positive charge. -/
theorem statePolicy_eq_solvedPolicy (hγ : G.IsPositiveCharge γ) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : statePolicy hγ hΓ.1 = solvedPolicy γ hγ hΓ := rfl

section Policy

variable [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}

/-- The matrix of the conductance system of the policy of descents read at a nonnegative state `x`
is the reciprocal tangent map `K_x`, at a positive charge. -/
theorem conductanceMatrix_statePolicy (hx : ∀ S, 0 ≤ x S) :
    G.conductanceMatrix (statePolicy hγ hx) m = reciprocalTangentMap γ m x := by
  ext R S
  have hsum : ∀ p : G.Production R,
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        (if o.1 = S then (statePolicy hγ hx).step R p o ^ 2 else 0) =
      (G.mult R p S : ℝ) * (x S / G.prodCharge γ x p) ^ 2 := by
    intro p
    rw [Fintype.sum_sigma]
    simp only [statePolicy]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  simp only [conductanceMatrix, reciprocalTangentMap, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hsum p]
  ring

include hm in
/-- **The step from below is the reciprocal of a conductance**: at a subsolution `x`, the
conductance of the policy of descents read at `x` is `1/x⁻`, at a positive charge and positive
unnormalised shares. -/
theorem conductance_statePolicy (hx : G.IsSubsolution γ m x) (R : V) :
    G.conductance γ m (statePolicy hγ hx.1) R =
      ENNReal.ofReal ((newtonStepBelow γ m x R)⁻¹) := by
  have hρ := realRadius_reciprocalTangentMap_lt_one hγ hm hx
  have hK := reciprocalTangentMap_nonneg (γ := γ) hm x
  have hb := fun S => (reciprocalTangentConst_pos hγ hm hx.1 S).le
  have hstep : ∀ (C : V → ℝ≥0∞) (S : V), G.conductanceStep (statePolicy hγ hx.1) γ m C S =
      ENNReal.ofReal (reciprocalTangentConst γ m x S) +
        ∑ T, ENNReal.ofReal (reciprocalTangentMap γ m x S T) * C T := by
    intro C S
    have hn : (0 : ℝ) < G.n S := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero S)
    rw [conductanceStep_eq_matrix hm, conductanceMatrix_statePolicy]
    congr 1
    rw [reciprocalTangentConst, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (inv_nonneg.2 hn.le) (div_nonneg (mul_nonneg (hm S p).le (hγ S p).le)
        (sq_nonneg _))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hm S p).le hn.le)]
    congr 1
    have := (hγ S p).ne'
    have := (prodCharge_pos_of_pos_charge hγ hx.1 p).ne'
    simp only [statePolicy]
    field_simp
  have hsol : G.conductance γ m (statePolicy hγ hx.1) ≤
      fun S => ENNReal.ofReal ((newtonStepBelow γ m x S)⁻¹) := by
    refine conductance_le_of_conductanceStep_le _ fun S => ?_
    have hy : ∀ T, 0 ≤ (newtonStepBelow γ m x T)⁻¹ := fun T =>
      (inv_pos.2 (newtonStepBelow_pos hγ hm hx T)).le
    rw [hstep, inv_newtonStepBelow_eq hγ hm hx S, ENNReal.ofReal_add (hb S)
      (Matrix.mulVec_nonneg hK hy S), Matrix.mulVec, dotProduct,
      ENNReal.ofReal_sum_of_nonneg fun T _ => mul_nonneg (hK S T) (hy T)]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun T _ =>
      (ENNReal.ofReal_mul (hK S T)).symm))
  rw [newtonStepBelow, inv_inv]
  refine Matrix.eq_ofReal_inv_one_sub_mulVec hK hb hρ
    (fun S => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsol S)) (fun S => ?_) R
  rw [← hstep, conductanceStep_conductance]

end Policy

/-! ### The law read at a state, and the step from above -/

section Law

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
  (hx : ∀ S, 0 ≤ x S)

include hγ hm hx in
/-- The energy system of the law read at a nonnegative state `x` is the affine tangent map
`z ↦ Φ^lin_x(0) + D_x·z`, with `Φ^lin_x(0)` the tangent constant and `D_x` the tangent map at `x`,
at a positive charge and positive unnormalised shares. -/
theorem energyStep_stateLaw (e : V → ℝ≥0∞) (R : V) :
    G.energyStep (stateLaw γ m x) γ m e R = ENNReal.ofReal (G.tangentConst γ m x R) +
      ∑ S, ENNReal.ofReal (G.tangentMap γ m x R S) * e S := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  set φ := G.chargedPhiAtShares γ m x R with hφ
  have hc : ∀ p : G.Production R, stateLaw γ m x R p ^ 2 * (G.n R : ℝ) / m R p =
      φ ^ 2 / (G.n R : ℝ) * (m R p / G.prodCharge γ x p ^ 2) := fun p => by
    have := (prodCharge_pos_of_pos_charge hγ hx p).ne'
    have := (hm R p).ne'
    rw [stateLaw, ← hφ]
    field_simp
  have hc0 : ∀ p : G.Production R, 0 ≤ φ ^ 2 / (G.n R : ℝ) * (m R p / G.prodCharge γ x p ^ 2) :=
    fun p => mul_nonneg (div_nonneg (sq_nonneg _) hn.le) (div_nonneg (hm R p).le (sq_nonneg _))
  have h1 : ENNReal.ofReal (G.tangentConst γ m x R) = ∑ p : G.Production R,
      ENNReal.ofReal (φ ^ 2 / (G.n R : ℝ) * (m R p / G.prodCharge γ x p ^ 2)) *
        ENNReal.ofReal (γ R p) := by
    rw [tangentConst_apply, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) hn.le)
        (div_nonneg (mul_nonneg (hm R p).le (hγ R p).le) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ENNReal.ofReal_mul (hc0 p)]
    congr 1
    ring
  have h2 : ∀ S, ENNReal.ofReal (G.tangentMap γ m x R S) = ∑ p : G.Production R,
      ENNReal.ofReal (φ ^ 2 / (G.n R : ℝ) * (m R p / G.prodCharge γ x p ^ 2)) *
        (G.mult R p S : ℝ≥0∞) := by
    intro S
    rw [tangentMap_apply, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) hn.le)
        (div_nonneg (mul_nonneg (hm R p).le (Nat.cast_nonneg _)) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hc0 p)]
    congr 1
    ring
  rw [h1]
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hc p, mul_add, Finset.mul_sum]
  simp_rw [mul_assoc]

include hγ hm hx in
/-- **The Newton step from above is an energy**: at a nonnegative state `x` whose tangent map has
spectral radius below one, the energy of the law read at `x` is `x⁺`, at a positive charge and
positive unnormalised shares. -/
theorem energy_stateLaw [DecidableEq V] (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (R : V) :
    G.energy (stateLaw γ m x) γ m R = ENNReal.ofReal (G.newtonStep γ m x R) := by
  have hD : ∀ S T, 0 ≤ G.tangentMap γ m x S T := fun S T =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun U q => (hm U q).le) x S T
  have hk : ∀ S, 0 ≤ G.tangentConst γ m x S := fun S => (tangentConst_pos hγ hm hx).le
  have hx' : ∀ S, 0 ≤ G.newtonStep γ m x S :=
    newtonStep_nonneg (fun U q => (hγ U q).le) (fun U q => (hm U q).le) hρ
  have hle : G.energy (stateLaw γ m x) γ m ≤ fun S => ENNReal.ofReal (G.newtonStep γ m x S) := by
    refine energy_le_of_energyStep_le fun S => ?_
    have h := congrFun (G.newtonStep_eq_tangentAffine (isUnit_det_one_sub_tangentMap hρ)) S
    rw [energyStep_stateLaw hγ hm hx]
    conv_rhs => rw [h, tangentAffine_eq, Pi.add_apply, ENNReal.ofReal_add (hk S)
      (Matrix.mulVec_nonneg hD hx' S), Matrix.mulVec, dotProduct,
      ENNReal.ofReal_sum_of_nonneg fun T _ => mul_nonneg (hD S T) (hx' T)]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun T _ =>
      (ENNReal.ofReal_mul (hD S T)).symm))
  refine Matrix.eq_ofReal_inv_one_sub_mulVec hD hk hρ
    (fun S => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle S)) (fun S => ?_) R
  rw [← energyStep_stateLaw hγ hm hx, energyStep_energy]

end Law

end Skeleton

end PricedGrammars
