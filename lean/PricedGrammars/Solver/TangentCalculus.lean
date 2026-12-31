/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionChargeDerivative
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# The affine tangent map of the charged operator at shares: domination, the exact gap, and the
  fixed-point form

The charged operator at shares `Φ_{γ,m}` carries, at every state `y`, an affine tangent map
`Φ^lin_y(z) = Φ^lin_y(0) + D_y·z` with constant `Φ^lin_y(0)` and matrix `D_y`. This module
establishes the structural facts that hold at *every* nonnegative state, not only at a fixed point:

* the tangent map is exact on its own base point, `Φ^lin_y(y) = Φ_{γ,m}(y)`, and dominates the
  operator everywhere, `Φ_{γ,m}(z) ≤ Φ^lin_y(z)`; the domination comes from the Cauchy–Schwarz
  inequality in Engel form over the productions of the rule, and together the two make
  `Φ_{γ,m}(z)(R)` the least value of `Φ^lin_y(z)(R)` over nonnegative states `y`;
* the gap is computed exactly: it is a share-weighted sum of squares over the productions of the
  rule,
  `Φ^lin_y(z)(R) − Φ_{γ,m}(z)(R)` equals
  `(1/n_R)·Σ_p m_p·γ_z(p)·(Φ_{γ,m}(y)(R)/γ_y(p) − Φ_{γ,m}(z)(R)/γ_z(p))²`, at every pair of
  nonnegative states;
* evaluating the domination at the zero state turns the lower bound on the operator at the origin
  into a lower bound on the tangent constant: at a share vector, `Φ^lin_y(0)(R)` is at least the
  least charge, uniformly in `y` and `R`.

Substituting a fixed point `Γ̄` for one of the two arguments of the gap gives two specialisations:
evaluating the tangent map at the fixed point produces the error source, and evaluating the
tangent map *of* the fixed point at an arbitrary state produces the exact second-order expansion
of the operator around the fixed point, with the remainder as the quadratic term. At a fixed
point the exactness reads `Γ̄ = Φ^lin_{Γ̄}(0) + D_{Γ̄}·Γ̄`: the tangent matrix moves `Γ̄` down by
exactly the tangent constant. The module also identifies the tangent matrix at equal shares with
the share-free Jacobian matrix.

## Main results

### Exactness and domination

* `Skeleton.tangentAffine_self` — `Φ^lin_y(y) = Φ_{γ,m}(y)` at every state.
* `Skeleton.tangentMap_mulVec_eq_sub` — equivalently `D_y·y = Φ_{γ,m}(y) − Φ^lin_y(0)`.
* `Skeleton.chargedPhiAtShares_le_tangentAffine` — `Φ_{γ,m}(z)(R) ≤ Φ^lin_y(z)(R)` at all
  nonnegative `y`, `z`: every tangent map is an upper envelope of the operator.
* `Skeleton.isLeast_tangentAffine` — at nonnegative `z`, `Φ_{γ,m}(z)(R)` is the least value
  of `Φ^lin_y(z)(R)` over nonnegative `y`, attained at `y = z`.
* `Skeleton.leastCharge_le_tangentConst` — at a share vector,
  `γ_min ≤ Φ^lin_y(0)(R)` at every nonnegative state and every rule, where `γ_min` is the
  least charge.
* `Skeleton.tangentMap_equalShares` — at equal shares the tangent matrix is the charged
  Jacobian matrix.

### The fixed-point form

* `Skeleton.eq_tangentConst_add_tangentMap_mulVec` — `Γ̄ = Φ^lin_{Γ̄}(0) + D_{Γ̄}·Γ̄` at a
  nonnegative fixed point. The rate `ρ(D_{Γ̄}) ≤ 1 − γ_min/max_R Γ̄(R)` read off it, at a positive
  charge and a share vector, is the fixed-point instance of the supersolution rate
  `Skeleton.realRadius_tangentMap_le_one_sub_leastCharge_div` (module `TangentSpectralMargin`), a
  fixed point being a supersolution.

### The exact gap

* `Skeleton.tangentAffine_sub_chargedPhiAtShares_eq` — the exact gap as a sum of squares.
* `Skeleton.tangentAffine_sub_eq_errorSource` — `Φ^lin_x(Γ̄) − Γ̄ = src_x` at a fixed point
  `Γ̄`.
* `Skeleton.errorSource_nonneg` — the error source is entrywise nonnegative at a nonnegative
  reference state.
* `Skeleton.remainder_nonneg` — the remainder is entrywise nonnegative at a nonnegative state.
* `Skeleton.chargedPhiAtShares_eq_add_mulVec_sub_remainder` — the expansion around a fixed
  point, `Φ_{γ,m}(x) = Γ̄ + J·(x − Γ̄) − rem_x` with `J` the tangent matrix at `Γ̄`.
* `Skeleton.remainder_nonneg_of_isPositiveCharge` — the second-order remainder is nonnegative
  at a trial state.

## Modeling decisions

* **Everything is stated at arbitrary nonnegative states.** No statement except the fixed-point
  form and the two specialisations of the gap assumes a fixed point, a supersolution or a
  subsolution, and each of those adds exactly one fixed-point hypothesis; the hypotheses are
  otherwise a positive charge, positive unnormalised shares and nonnegative states (plus share
  normalisation and a production at every rule where the least charge appears).
* **The envelope is proved by Engel-form Cauchy–Schwarz** on the production index, comparing the
  sums `Σ_p m_p/γ_y(p)`, `Σ_p m_p/γ_z(p)` and `Σ_p m_p·γ_z(p)/γ_y(p)²`; no matrix norm, no
  convexity API and no derivative appears.
* **The squares are share-weighted by the *second* state.** The gap at `(y, z)` weights the square
  by `m_p·γ_z(p)`; weighting by `m_p·γ_y(p)` instead is `remainder`, and the two specialisations
  differ exactly by which of the two states is the fixed point.
* **Unnormalised shares are never normalised.** The share vector enters only through the
  least-charge lower bound on the operator at the origin; no unnormalised share, share row or output
  row is edited here.

## Scope

* Nothing here differentiates `Φ_{γ,m}`, identifies `D_y` as a derivative, bounds the spectral
  radius of `D_y`, compares the gap across states, or asserts that the envelope is attained, or
  the gap vanishes, only at `y = z`. The nonnegativity statements are the trivial consequence of
  the identity's sum-of-squares shape, not a strict positivity.
* The tangent constant at equal shares is not identified with the charged Jacobian's affine
  constant here.
* The fixed-point form is at a *given* nonnegative fixed point; existence and uniqueness of that
  fixed point are not addressed.

## Tags

tangent map, affine envelope, Cauchy–Schwarz, harmonic mean, least charge, fixed point, error
source, remainder
-/

@[expose] public section
section TangentDomination

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The affine tangent map is exact on its own base point**: `Φ^lin_y(y) = Φ_{γ,m}(y)` at every
real `γ`, `m` and `y` (a division by zero reads `0`, as in Lean). -/
theorem tangentAffine_self (γ m : G.ProdFun) (y : V → ℝ) :
    G.tangentAffine γ m y y = G.chargedPhiAtShares γ m y := by
  funext R
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hsum : ∑ p : G.Production R, m R p * G.prodCharge γ y p / (G.prodCharge γ y p) ^ 2
      = ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ :=
    Finset.sum_congr rfl fun p _ => by
      rcases eq_or_ne (G.prodCharge γ y p) 0 with h | h
      · simp [h]
      · field_simp
  rw [tangentAffine_apply, chargedPhiAtShares_apply, hsum]
  rcases eq_or_ne (∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) 0 with h | h
  · simp [h]
  · field_simp

/-- **The tangent matrix moves its own base point by the operator minus the tangent constant**:
`D_y·y = Φ_{γ,m}(y) − Φ^lin_y(0)` at every real `γ`, `m` and `y` (a division by zero reads `0`, as
in Lean). -/
theorem tangentMap_mulVec_eq_sub (γ m : G.ProdFun) (y : V → ℝ) :
    (G.tangentMap γ m y).mulVec y = G.chargedPhiAtShares γ m y - G.tangentConst γ m y :=
  eq_sub_of_add_eq' ((G.tangentAffine_eq γ m y y).symm.trans (tangentAffine_self γ m y))

/-- **Every affine tangent map dominates the operator**: `Φ_{γ,m}(z)(R) ≤ Φ^lin_y(z)(R)` at all
nonnegative states `y` and `z`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem chargedPhiAtShares_le_tangentAffine {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y z : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hz : ∀ S, 0 ≤ z S) (R : V) :
    G.chargedPhiAtShares γ m z R ≤ G.tangentAffine γ m y z R := by
  have hwy : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hy p
  have hwz : ∀ p : G.Production R, 0 < G.prodCharge γ z p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hz p
  have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hApos : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm R p) (inv_pos.2 (hwy p))) Finset.univ_nonempty
  have hBpos : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm R p) (inv_pos.2 (hwz p))) Finset.univ_nonempty
  have hCS : (∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2
        / ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹
      ≤ ∑ p : G.Production R, m R p * G.prodCharge γ z p / (G.prodCharge γ y p) ^ 2 := by
    refine (Finset.sq_sum_div_le_sum_sq_div Finset.univ
      (fun p : G.Production R => m R p * (G.prodCharge γ y p)⁻¹)
      (fun p _ => mul_pos (hm R p) (inv_pos.2 (hwz p)))).trans_eq
      (Finset.sum_congr rfl fun p _ => ?_)
    have h1 := (hwy p).ne'
    have h2 := (hwz p).ne'
    have h3 := (hm R p).ne'
    field_simp
  rw [tangentAffine_apply, chargedPhiAtShares_apply,
      chargedPhiAtShares_apply]
  set A := ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹
  set B := ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹
  set C := ∑ p : G.Production R, m R p * G.prodCharge γ z p / (G.prodCharge γ y p) ^ 2
  calc (G.n R : ℝ) / B = (G.n R : ℝ) * (A ^ 2 / B) / A ^ 2 := by field_simp
    _ ≤ (G.n R : ℝ) * C / A ^ 2 := by gcongr
    _ = ((G.n R : ℝ) / A) ^ 2 / (G.n R : ℝ) * C := by field_simp

/-- **The tangent constant is bounded below by the least charge**, uniformly in the state and the
rule: at a positive charge and a share vector,
`γ_min ≤ Φ^lin_y(0)(R)` for every nonnegative `y`. -/
theorem leastCharge_le_tangentConst [Nonempty ((R : V) × G.Production R)] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {y : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (R : V) : G.leastCharge γ ≤ G.tangentConst γ m y R := by
  have hzero : G.tangentAffine γ m y 0 = G.tangentConst γ m y := by
    rw [tangentAffine_eq, Matrix.mulVec_zero, add_zero]
  have hlow : G.leastCharge γ ≤ G.chargedPhiAtShares γ m 0 R :=
    Skeleton.leastCharge_le_chargedPhiAtShares hγ hm (fun _ => le_rfl)
  have henv : G.chargedPhiAtShares γ m 0 R ≤ G.tangentAffine γ m y 0 R :=
    chargedPhiAtShares_le_tangentAffine hγ hm.1 hy (fun _ => le_rfl) R
  rw [hzero] at henv
  exact hlow.trans henv

/-- **At equal shares the tangent matrix is the charged Jacobian matrix.** -/
theorem tangentMap_equalShares (γ : G.ProdFun) (y : V → ℝ) :
    G.tangentMap γ G.equalShares y = G.chargedJacMatrix γ y := by
  ext R S
  have hR : 0 < G.n R := G.n_pos R
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hone : G.chargedPhiAtShares γ G.equalShares y R = G.chargedPhi γ y R :=
    congrFun (congrFun (G.chargedPhiAtShares_one γ) y) R
  have hsh : ∀ (T : V) (q : G.Production T), G.equalShares T q = 1 := fun _ _ => rfl
  rw [tangentMap_apply, chargedJacMatrix_apply, hone, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hsh, chargedHq, div_pow, mul_pow]
  field_simp

/-- **The operator is the lower envelope of its affine tangent maps**: at a positive charge and
positive unnormalised shares, for every nonnegative state `z` and rule `R`, `Φ_{γ,m}(z)(R)` is the
least value of `Φ^lin_y(z)(R)` over nonnegative states `y`, attained at `y = z`. -/
theorem isLeast_tangentAffine {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {z : V → ℝ}
    (hz : PricedGrammars.IsTrialState z) (R : V) : IsLeast {t | ∃ y,
    PricedGrammars.IsTrialState y ∧ G.tangentAffine γ m y z R = t}
    (G.chargedPhiAtShares γ m z R) := by
  refine ⟨⟨z, hz, by rw [tangentAffine_self γ m z]⟩, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  exact chargedPhiAtShares_le_tangentAffine hγ hm hy hz R

end Skeleton

end PricedGrammars

end TangentDomination

section TangentFixedPointForm

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The exact affine form at a nonnegative fixed point**: `Γ = Φ^lin_Γ(0) + D_Γ·Γ`. -/
theorem eq_tangentConst_add_tangentMap_mulVec {γ m : G.ProdFun}
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    Γ = G.tangentConst γ m Γ + (G.tangentMap γ m Γ).mulVec Γ :=
  (((G.tangentAffine_eq γ m Γ Γ).symm.trans (tangentAffine_self γ m Γ)).trans
    (funext hΓ.2)).symm

end Skeleton

end PricedGrammars

end TangentFixedPointForm

section TangentExactGap

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The exact gap between an affine tangent map and the operator**: at every pair of nonnegative
states `y`, `z`, the difference `Φ^lin_y(z)(R) − Φ_{γ,m}(z)(R)` is the share-weighted sum of squares
`(1/n_R)·Σ_p m_p·γ_z(p)·(Φ_{γ,m}(y)(R)/γ_y(p) − Φ_{γ,m}(z)(R)/γ_z(p))²`. Here `γ` is a positive
charge and `m` is a vector of unnormalised shares. -/
theorem tangentAffine_sub_chargedPhiAtShares_eq {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y z : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hz : ∀ S, 0 ≤ z S) (R : V) :
    G.tangentAffine γ m y z R - G.chargedPhiAtShares γ m z R =
      1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ z p *
        (G.chargedPhiAtShares γ m y R / G.prodCharge γ y p
          - G.chargedPhiAtShares γ m z R / G.prodCharge γ z p) ^ 2 := by
  have hwy : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hy p
  have hwz : ∀ p : G.Production R, 0 < G.prodCharge γ z p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hz p
  have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hSy : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm R p) (inv_pos.2 (hwy p))) Finset.univ_nonempty
  have hSz : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹ :=
    Finset.sum_pos (fun p _ => mul_pos (hm R p) (inv_pos.2 (hwz p))) Finset.univ_nonempty
  have hAy : G.chargedPhiAtShares γ m y R * (∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹)
      = (G.n R : ℝ) := by
    rw [chargedPhiAtShares_apply, div_mul_cancel₀ _ hSy.ne']
  have hAz : G.chargedPhiAtShares γ m z R * (∑ p : G.Production R, m R p * (G.prodCharge γ z p)⁻¹)
      = (G.n R : ℝ) := by
    rw [chargedPhiAtShares_apply, div_mul_cancel₀ _ hSz.ne']
  have hexp : ∀ p : G.Production R, m R p * G.prodCharge γ z p *
        (G.chargedPhiAtShares γ m y R / G.prodCharge γ y p
          - G.chargedPhiAtShares γ m z R / G.prodCharge γ z p) ^ 2
      = (G.chargedPhiAtShares γ m y R) ^ 2 * (m R p * G.prodCharge γ z p / (G.prodCharge γ y p) ^
          2)
        - 2 * G.chargedPhiAtShares γ m z R * (G.chargedPhiAtShares γ m y R * (m R p
            * (G.prodCharge γ y p)⁻¹))
        + G.chargedPhiAtShares γ m z R * (G.chargedPhiAtShares γ m z R * (m R p
            * (G.prodCharge γ z p)⁻¹)) := by
    intro p
    have h1 := (hwy p).ne'
    have h2 := (hwz p).ne'
    field_simp
    ring
  rw [tangentAffine_apply, Finset.sum_congr rfl fun p _ => hexp p]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hAy, hAz]
  field_simp
  ring

/-- **The tangent map at a trial state, evaluated at a fixed point, exceeds the fixed point by the
error source**: `Φ^lin_x(Γ) − Γ = src_x`. Here `γ` is a positive charge, `m` unnormalised shares,
and the fixed point `Γ` and the trial state `x` are nonnegative. -/
theorem tangentAffine_sub_eq_errorSource {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : ∀ S, 0 ≤ x S) : G.tangentAffine γ m x Γ - Γ = G.errorSource γ m Γ x := by
  funext R
  have h := tangentAffine_sub_chargedPhiAtShares_eq hγ hm hx hΓ.1 R
  rw [hΓ.2 R] at h
  simpa [errorSource_apply] using h

/-- **The error source is entrywise nonnegative** at a nonnegative function in place of the
charge, nonnegative unnormalised shares and a nonnegative reference state. -/
theorem errorSource_nonneg {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {Γ : V → ℝ} (hΓ : ∀ S, 0 ≤ Γ S) (x : V → ℝ) (R : V) :
    0 ≤ G.errorSource γ m Γ x R := by
  rw [errorSource_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  exact mul_nonneg (mul_nonneg (hm R p) (G.prodCharge_nonneg hγ hΓ p)) (sq_nonneg _)

/-- **The remainder is entrywise nonnegative** at a nonnegative function in place of the charge,
nonnegative unnormalised shares and a nonnegative state. -/
theorem remainder_nonneg {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (Γ : V → ℝ) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    0 ≤ G.remainder γ m Γ x R := by
  rw [remainder_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  exact mul_nonneg (mul_nonneg (hm R p) (G.prodCharge_nonneg hγ hx p)) (sq_nonneg _)

/-- **The exact expansion of the operator around a fixed point**: `Φ_{γ,m}(x) = Γ + J·(x − Γ) −
rem_x`, where `J` is the tangent matrix at `Γ` and `rem_x` the remainder. Here `γ` is a positive
charge, `m` unnormalised shares, and the fixed point `Γ` and the trial state `x` are nonnegative. -/
theorem chargedPhiAtShares_eq_add_mulVec_sub_remainder {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : ∀ S, 0 ≤ x S) :
    G.chargedPhiAtShares γ m x
      = Γ + (G.tangentMap γ m Γ).mulVec (x - Γ) - G.remainder γ m Γ x := by
  have hconst : (G.tangentMap γ m Γ).mulVec Γ = Γ - G.tangentConst γ m Γ := by
    rw [tangentMap_mulVec_eq_sub γ m Γ]
    funext R
    rw [Pi.sub_apply, Pi.sub_apply, hΓ.2 R]
  funext R
  have h := tangentAffine_sub_chargedPhiAtShares_eq hγ hm hΓ.1 hx R
  rw [hΓ.2 R] at h
  have hrem : G.remainder γ m Γ x R
      = 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ x p *
        (Γ R / G.prodCharge γ Γ p - G.chargedPhiAtShares γ m x R / G.prodCharge γ x p) ^ 2 := by
    rw [remainder_apply]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [← neg_sub (Γ R / G.prodCharge γ Γ p) (G.chargedPhiAtShares γ m x R
        / G.prodCharge γ x p), neg_sq]
  rw [Matrix.mulVec_sub, hconst]
  have haff : G.tangentAffine γ m Γ x R
      = G.tangentConst γ m Γ R + (G.tangentMap γ m Γ).mulVec x R := rfl
  rw [← hrem] at h
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [haff] at h
  linarith [h]

open scoped Matrix in
/-- At a positive charge and a share vector, the second-order remainder at a trial state is
nonnegative. -/
theorem remainder_nonneg_of_isPositiveCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (Γ : V → ℝ) {x : V → ℝ} (hx : PricedGrammars.IsTrialState x)
    (R : V) : (0 : ℝ) ≤ G.remainder γ m Γ x R :=
  remainder_nonneg (fun R p => (hγ R p).le) (fun R p => (hm.1 R p).le) Γ hx R

end Skeleton

end PricedGrammars

end TangentExactGap
