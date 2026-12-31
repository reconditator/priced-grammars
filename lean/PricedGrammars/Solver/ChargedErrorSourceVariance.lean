/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.Moments.ProductionVarianceBound
import PricedGrammars.Solver.TangentCalculus

/-!
# The error source as a priced variance, at a general charge and a share vector

Fix a skeleton, a positive charge `γ`, a share vector `m` and a nonnegative fixed point
`Γ̄` of the charged operator at shares `Φ_{γ,m}`. Around `Γ̄` the operator expands exactly as
`Φ_{γ,m}(x) = Γ̄ + J·(x − Γ̄) − rem_x` with a nonnegative remainder `rem_x`, at every nonnegative
state `x`. At a supersolution `x` the file compares the remainder with the error source `src_x`,
rewrites `src_x(R)` as `Γ̄(R)` times the priced variance of the ratio product `υ_R·t_p` (the priced
average taken against the pricing output of `(γ, m, Γ̄)`), shows that this product has priced
average one and lies in `[1/(1 + ξ^rel_∞), 1 + ξ^rel_∞]` with `ξ^rel_∞ = ‖x − Γ̄‖_{Γ̄}`, and
concludes the Bhatia–Davis bound `‖src_x‖_{Γ̄} ≤ (ξ^rel_∞)²/(1 + ξ^rel_∞)`.

## Main results

* `Skeleton.residual_eq_errorVec_sub_add_remainder` — at a positive charge, a share vector
  and a nonnegative fixed point `Γ̄`, the residual split `e_x = ξ − J·ξ + rem_x` at every
  supersolution (the expansion and the nonnegativity of the remainder at every nonnegative state are
  `Skeleton.chargedPhiAtShares_eq_add_mulVec_sub_remainder` and
  `Skeleton.remainder_nonneg`).
* `Skeleton.errorSource_le_remainder`,
  `Skeleton.remainder_le_one_add_errorNorm_mul_errorSource`,
  `Skeleton.errorSource_eq_mul_pricedAvg_sq`,
  `Skeleton.pricedAvg_ruleRatio_mul_prodRatio_eq_one`,
  `Skeleton.ruleRatio_mul_prodRatio_mem_window`,
  `Skeleton.weightedSupNorm_errorSource_le` — on a skeleton, at every
  supersolution `x`: the comparison `src_x ≤ rem_x ≤ (1 + ξ^rel_∞)·src_x`, the variance form of
  `src_x`, the unit priced average of `υ_R·t_p`, its window `[1/(1 + ξ^rel_∞), 1 + ξ^rel_∞]`, and
  `‖src_x‖_{Γ̄} ≤ (ξ^rel_∞)²/(1 + ξ^rel_∞)`.

## Modeling decisions

* **Every object is the one**: the remainder `Skeleton.remainder`, the error source
  `Skeleton.errorSource`, the ratios `Skeleton.ruleRatio` and
  `Skeleton.prodRatio`, the error `errorVec`, its norm `errorNorm`, and the priced average
  `Skeleton.pricedAvg` against `Skeleton.pricingOutput`. The law of that average is
  the pricing output of the charge, the shares and the fixed point.
* **The charge is general**: only positivity of `γ` on every production is used, so the result
  covers every charge family whose charge is positive.

## Scope

The comparison, variance and window statements are proved at supersolutions only; at a general
nonnegative state only the expansion and the nonnegativity of the remainder are proved, in another
module (`Skeleton.chargedPhiAtShares_eq_add_mulVec_sub_remainder`, `Skeleton.remainder_nonneg`). The
variance bound is the Bhatia–Davis ceiling for a statistic of mean one in the window; no statement
here says when it is attained. The fixed point is assumed, not constructed.

## Tags

error source, remainder, Bhatia–Davis, priced variance, solved-charge norm
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The expansion around the fixed point.** At a positive charge, a share vector and a nonnegative
fixed point `Γ`, every nonnegative state `x` satisfies `Φ_{γ,m}(x) = Γ + J·ξ − rem_x`
(`Skeleton.chargedPhiAtShares_eq_add_mulVec_sub_remainder`) with `rem_x ≥ 0`
(`Skeleton.remainder_nonneg`); at a supersolution the residual splits as `e_x = ξ − J·ξ + rem_x`.
Here `ξ = x − Γ` is the error, `J` the tangent map at `Γ` and `rem_x` the remainder. -/
theorem residual_eq_errorVec_sub_add_remainder {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) :
    G.residual γ m x = errorVec Γ x - G.tangentMap γ m Γ *ᵥ errorVec Γ x +
      G.remainder γ m Γ x := by
  have hexp : G.chargedPhiAtShares γ m x =
      Γ + G.tangentMap γ m Γ *ᵥ errorVec Γ x - G.remainder γ m Γ x :=
    chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm.1 hΓ hx.1
  ext R
  have h := congrFun hexp R
  simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
  rw [residual_apply, h, errorVec_apply]
  ring

/-- At a supersolution `x`, on a skeleton, at a positive charge, a share vector and a
nonnegative fixed point `Γ`, the operator at `x` dominates `Γ` at every rule. -/
theorem le_chargedPhiAtShares_of_isSupersolution {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    Γ R ≤ G.chargedPhiAtShares γ m x R := by
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have h := chargedPhiAtShares_mono_of_nonneg hγ hm.1 hΓ.1 hΓx R
  rwa [hΓ.2 R] at h

/-- At a supersolution `x`, on a skeleton, at a positive charge, a share vector and a nonnegative
fixed point `Γ`, every production charge at `x` is at most `1 + ξ^rel_∞` times the production charge
at `Γ`, with `ξ^rel_∞ = ‖x − Γ‖_Γ`. -/
theorem prodCharge_le_one_add_errorNorm_mul {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) {R : V}
    (p : G.Production R) :
    G.prodCharge γ x p ≤ (1 + errorNorm Γ x) * G.prodCharge γ Γ p := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hm0 : ∀ R (p : G.Production R), 0 ≤ m R p := fun R p => (hm.1 R p).le
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  obtain ⟨μ, hμ⟩ : ∃ μ, errorNorm Γ x = μ := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := hμ ▸ Matrix.weightedSupNorm_nonneg _ _
  have hxμ : ∀ S, x S - Γ S ≤ μ * Γ S :=
    (Matrix.weightedSupNorm_sub_le_iff hΓpos hμ0 hΓx).1 (le_of_eq hμ)
  rw [hμ]
  simp only [prodCharge]
  have h1 : ∑ S, (G.mult R p S : ℝ) * x S ≤ ∑ S, (G.mult R p S : ℝ) * ((1 + μ) * Γ S) :=
    Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (by linarith [hxμ S]) (Nat.cast_nonneg _)
  have h2 : ∑ S, (G.mult R p S : ℝ) * ((1 + μ) * Γ S) =
      (1 + μ) * ∑ S, (G.mult R p S : ℝ) * Γ S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  have h3 := mul_nonneg hμ0 (hγ0 R p)
  nlinarith

/-- **The error source is at most the remainder** at a supersolution, on a skeleton, at a positive
charge, a share vector and a nonnegative fixed point. -/
theorem errorSource_le_remainder {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    G.errorSource γ m Γ x R ≤ G.remainder γ m Γ x R := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hm0 : ∀ R (p : G.Production R), 0 ≤ m R p := fun R p => (hm.1 R p).le
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have hba : ∀ {R} (p : G.Production R), G.prodCharge γ Γ p ≤ G.prodCharge γ x p :=
    fun p => prodCharge_mono hΓx p
  rw [errorSource_apply, remainder_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hba p) (hm0 R p))
    (sq_nonneg _)

/-- **The remainder is at most `1 + ξ^rel_∞` times the error source** at a supersolution `x`, at a
positive charge, a share vector and a nonnegative fixed point `Γ`, with `ξ^rel_∞ = ‖x − Γ‖_Γ`. -/
theorem remainder_le_one_add_errorNorm_mul_errorSource {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    G.remainder γ m Γ x R ≤ (1 + errorNorm Γ x) * G.errorSource γ m Γ x R := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hm0 : ∀ R (p : G.Production R), 0 ≤ m R p := fun R p => (hm.1 R p).le
  have hab : ∀ {R} (p : G.Production R),
      G.prodCharge γ x p ≤ (1 + errorNorm Γ x) * G.prodCharge γ Γ p :=
    fun p => prodCharge_le_one_add_errorNorm_mul hγ hm hΓ hx p
  set μ := errorNorm Γ x with hμ
  rw [errorSource_apply, remainder_apply, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  calc _ ≤ m R p * ((1 + μ) * G.prodCharge γ Γ p) *
        (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hab p) (hm0 R p))
          (sq_nonneg _)
    _ = _ := by ring

/-- **The error source is a priced variance.** At a supersolution `x`, on a skeleton, at a positive
charge, a share vector and a nonnegative fixed point `Γ`, `src_x(R) = Γ(R)·⟨(υ_R·t − 1)²⟩_R`, the
priced average taken against the pricing output at `Γ`. Here `src_x` is the error source, `υ_R` the
rule ratio and `t` the production ratio. -/
theorem errorSource_eq_mul_pricedAvg_sq {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    G.errorSource γ m Γ x R = Γ R * G.pricedAvg (G.pricingOutput γ m Γ) R
      (fun p => (G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p - 1) ^ 2) := by
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have hbpos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ Γ p :=
    fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hapos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ x p :=
    fun p => prodCharge_pos_of_pos_charge hγ hx.1 p
  have hba : ∀ {R} (p : G.Production R), G.prodCharge γ Γ p ≤ G.prodCharge γ x p :=
    fun p => prodCharge_mono hΓx p
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hΦW : ∀ R, Γ R ≤ G.chargedPhiAtShares γ m x R :=
    le_chargedPhiAtShares_of_isSupersolution hγ hm hΓ hx
  rw [errorSource_apply, pricedAvg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb := (hbpos p).ne'
  have ha := (hapos p).ne'
  have hw := (hΓpos R).ne'
  simp only [pricingOutput_apply, ruleRatio_apply, prodRatio_apply]
  field_simp [hn R]

/-- **The product of the rule ratio and the production ratio has priced average one** under the
pricing output at the fixed point, at a supersolution, at a positive charge, a share vector and a
nonnegative fixed point. -/
theorem pricedAvg_ruleRatio_mul_prodRatio_eq_one {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    G.pricedAvg (G.pricingOutput γ m Γ) R (fun p => G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p) =
      1 := by
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have hbpos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ Γ p :=
    fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hapos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ x p :=
    fun p => prodCharge_pos_of_pos_charge hγ hx.1 p
  have hba : ∀ {R} (p : G.Production R), G.prodCharge γ Γ p ≤ G.prodCharge γ x p :=
    fun p => prodCharge_mono hΓx p
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hΦW : ∀ R, Γ R ≤ G.chargedPhiAtShares γ m x R :=
    le_chargedPhiAtShares_of_isSupersolution hγ hm hΓ hx
  have hw := (hΓpos R).ne'
  have hterm : ∀ p : G.Production R, G.pricingOutput γ m Γ R p *
      (G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p) =
      G.chargedPhiAtShares γ m x R / (G.n R : ℝ) * (m R p * (G.prodCharge γ x p)⁻¹) := by
    intro p
    have hb := (hbpos p).ne'
    have ha := (hapos p).ne'
    simp only [pricingOutput_apply, ruleRatio_apply, prodRatio_apply]
    field_simp [hn R]
  have hΦpos : 0 < G.chargedPhiAtShares γ m x R := lt_of_lt_of_le (hΓpos R) (hΦW R)
  have hΦeq := chargedPhiAtShares_apply (R := R) (γ := γ) (m := m) (x := x)
  have hs : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≠ 0 := by
    intro hs
    rw [hΦeq, hs, div_zero] at hΦpos
    exact lt_irrefl _ hΦpos
  set s := ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ with hsdef
  rw [pricedAvg, Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum, hΦeq,
    div_right_comm, div_self (hn R), one_div, inv_mul_cancel₀ hs]

/-- **The window of the ratio product.** At a supersolution `x`, on a skeleton, at a positive
charge, a share vector and a nonnegative fixed point `Γ`, the product `υ_R·t_p` of the rule ratio
and the production ratio lies in `[1/(1 + ξ^rel_∞), 1 + ξ^rel_∞]`, with `ξ^rel_∞ = ‖x − Γ‖_Γ`. -/
theorem ruleRatio_mul_prodRatio_mem_window {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V)
    (p : G.Production R) :
    1 / (1 + errorNorm Γ x) ≤ G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p ∧
      G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p ≤ 1 + errorNorm Γ x := by
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have hbpos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ Γ p :=
    fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hapos : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ x p :=
    fun p => prodCharge_pos_of_pos_charge hγ hx.1 p
  have hba : ∀ {R} (p : G.Production R), G.prodCharge γ Γ p ≤ G.prodCharge γ x p :=
    fun p => prodCharge_mono hΓx p
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hΦW : ∀ R, Γ R ≤ G.chargedPhiAtShares γ m x R :=
    le_chargedPhiAtShares_of_isSupersolution hγ hm hΓ hx
  have hab : ∀ {R} (p : G.Production R),
      G.prodCharge γ x p ≤ (1 + errorNorm Γ x) * G.prodCharge γ Γ p :=
    fun p => prodCharge_le_one_add_errorNorm_mul hγ hm hΓ hx p
  obtain ⟨μ, hμ⟩ : ∃ μ, errorNorm Γ x = μ := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := hμ ▸ Matrix.weightedSupNorm_nonneg _ _
  have hxμ : ∀ S, x S - Γ S ≤ μ * Γ S :=
    (Matrix.weightedSupNorm_sub_le_iff hΓpos hμ0 hΓx).1 (le_of_eq hμ)
  rw [hμ]
  rw [hμ] at hab
  rw [ruleRatio_apply, prodRatio_apply]
  have hαlo : 1 ≤ G.chargedPhiAtShares γ m x R / Γ R := (one_le_div (hΓpos R)).2 (hΦW R)
  have hαhi : G.chargedPhiAtShares γ m x R / Γ R ≤ 1 + μ :=
    (div_le_iff₀ (hΓpos R)).2 (by linarith [hx.2 R, hxμ R])
  have htlo : 1 / (1 + μ) ≤ G.prodCharge γ Γ p / G.prodCharge γ x p := by
    rw [div_le_div_iff₀ (by linarith) (hapos p)]
    linarith [hab p]
  have hthi : G.prodCharge γ Γ p / G.prodCharge γ x p ≤ 1 := (div_le_one (hapos p)).2 (hba p)
  refine ⟨?_, ?_⟩
  · calc 1 / (1 + μ) = 1 * (1 / (1 + μ)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul hαlo htlo (by positivity) (by linarith)
  · calc _ ≤ (1 + μ) * 1 :=
          mul_le_mul hαhi hthi (div_nonneg (hbpos p).le (hapos p).le) (by linarith)
      _ = 1 + μ := mul_one _

/-- **The Bhatia–Davis bound on the error source.** At a supersolution `x`, at a positive charge, a
share vector and a nonnegative fixed point `Γ`, `‖src_x‖_Γ ≤ (ξ^rel_∞)²/(1 + ξ^rel_∞)`, with `src_x`
the error source and `ξ^rel_∞ = ‖x − Γ‖_Γ`. -/
theorem weightedSupNorm_errorSource_le {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    Matrix.weightedSupNorm Γ (G.errorSource γ m Γ x) ≤
      errorNorm Γ x ^ 2 / (1 + errorNorm Γ x) := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hm0 : ∀ R (p : G.Production R), 0 ≤ m R p := fun R p => (hm.1 R p).le
  have hΓpos : ∀ S, 0 < Γ S := fun S => by
    rw [← hΓ.2 S]
    exact chargedPhiAtShares_pos hm.1 fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hΓx : ∀ S, Γ S ≤ x S :=
    fun S => ChargedSolveDynamics.le_of_isSupersolution hγ hm.1 hΓ hx S
  have hvar := errorSource_eq_mul_pricedAvg_sq hγ hm hΓ hx
  have hmean := pricedAvg_ruleRatio_mul_prodRatio_eq_one hγ hm hΓ hx
  have hwin := ruleRatio_mul_prodRatio_mem_window hγ hm hΓ hx
  obtain ⟨μ, hμ⟩ : ∃ μ, errorNorm Γ x = μ := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := hμ ▸ Matrix.weightedSupNorm_nonneg _ _
  have hxμ : ∀ S, x S - Γ S ≤ μ * Γ S :=
    (Matrix.weightedSupNorm_sub_le_iff hΓpos hμ0 hΓx).1 (le_of_eq hμ)
  rw [hμ]
  rw [hμ] at hwin
  refine (Matrix.weightedSupNorm_le_iff_div (div_nonneg (sq_nonneg μ) (by linarith))).2 fun R
      => ?_
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hΓ
  set P := G.pricingOutput γ m Γ with hPdef
  set f : G.Production R → ℝ := fun p => G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p with hfdef
  have hnorm : ∑ p : G.Production R, P R p = 1 := hP.2 R
  have hcov := G.pricedCov_self_le_of_bounded P R f (hP.1 R) hnorm
    (fun p => (hwin R p).1) (fun p => (hwin R p).2)
  have hmean' : G.pricedAvg P R f = 1 := hmean R
  have hsq : G.pricedAvg P R (fun p => (f p - 1) ^ 2) = G.pricedCov P R f f := by
    rw [pricedCov, hmean']
    simp only [pricedAvg] at hmean' ⊢
    have : ∑ p, P R p * (f p - 1) ^ 2 =
        ∑ p, P R p * (f p * f p) - 2 * ∑ p, P R p * f p + ∑ p, P R p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this, hmean', hnorm]
    ring
  have hbd : G.pricedAvg P R (fun p => (f p - 1) ^ 2) ≤ μ ^ 2 / (1 + μ) := by
    rw [hsq]
    refine hcov.trans (le_of_eq ?_)
    rw [hmean']
    field_simp
    ring
  rw [abs_of_nonneg (errorSource_nonneg hγ0 hm0 hΓ.1 x R), div_le_iff₀ (hΓpos R), hvar R]
  calc Γ R * G.pricedAvg P R (fun p => (f p - 1) ^ 2) ≤ Γ R * (μ ^ 2 / (1 + μ)) :=
        mul_le_mul_of_nonneg_left hbd (hΓpos R).le
    _ = _ := mul_comm _ _

end Skeleton

end PricedGrammars
