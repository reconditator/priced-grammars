/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.LinearComponentLimit
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Pricing.UnitChargePositive

/-!
# Witness: a production with two references is seen in the limit even when its share vanishes

One rule `S` with the productions `S → ⟨S⟩`, `S → ⟨S⟩⟨S⟩` and a terminal production, at the unit
charge and the normalised shares `1 − e − e³`, `e` and `e³`. As `e → 0` the share of the branching
production `S → ⟨S⟩⟨S⟩` vanishes and the normalised share of the loop `S → ⟨S⟩` tends to one. Where
every production has at most one reference to the component, and the limit shares vanish at the
productions with none and have an irreducible matrix, the square of the solved charge times the
share of the exit, here the terminal production, tends to a constant
(`Skeleton.tendsto_sq_chargedLfp_mul_of_linear_component`). Here that product tends to infinity,
since `1 + 2Γ̄(S) > 1/e²`. So the theorem does not extend to a component in which the share of a
production with two references tends to zero.

## Main definitions

* `VanishingBranchWitness.skeleton` — the grammar `S → ⟨S⟩ | ⟨S⟩⟨S⟩ | a`.
* `VanishingBranchWitness.shares` — the shares above, three times the normalised ones;
  `VanishingBranchWitness.limitShares` — their limit, `3` at the loop and `0` elsewhere.

## Main results

* `VanishingBranchWitness.pricing_eq` — the pricing equation in the form
  `1/Γ̄² + e/(1 + 2Γ̄) = e³`.
* `VanishingBranchWitness.lt_two_mul_chargedLfp` — `1/e² < 1 + 2Γ̄(S)`.
* `VanishingBranchWitness.tendsto_sq_chargedLfp_mul_exitShare` — `Γ̄(S)²·e³ → ∞` as `e → 0`.
* `VanishingBranchWitness.limitShares_hypotheses` — of the hypotheses of
  `Skeleton.tendsto_sq_chargedLfp_mul_of_linear_component` on the limit: the exit has limit share
  zero, the matrix of the limit shares is irreducible and its stationary law is the constant one.
* `VanishingBranchWitness.tendsto_shares` — the shares tend to these limit shares.

## Modeling decisions

* The productions are numbered by the references: `0` is the loop, `1` the branching production and
  `2` the terminal one; the surcharges are zero.

## Scope

* The parameter `e` is in `(0, 1/2)`; the solved charge is not computed in closed form.

## Tags

witness, loop, branching production, wall, asymptotic constant
-/

@[expose] public section

open Filter Topology Matrix

namespace PricedGrammars

namespace VanishingBranchWitness

open Skeleton

/-- The grammar `S → ⟨S⟩ | ⟨S⟩⟨S⟩ | a`. -/
@[reducible] def skeleton : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := ![1, 2, 0] p
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The shares `3(1 − e − e³)`, `3e` and `3e³` on the grammar `skeleton`. -/
def shares (e : ℝ) : skeleton.ProdFun := fun _ p => ![3 * (1 - e - e ^ 3), 3 * e, 3 * e ^ 3] p

/-- The limit shares on the grammar `skeleton`: `3` at the loop and `0` at the other two
productions. -/
def limitShares : skeleton.ProdFun := fun _ p => ![3, 0, 0] p

/-- The grammar `skeleton` is productive. -/
theorem productive_skeleton : skeleton.Productive := fun _ =>
  .step (2 : Fin 3) fun _ h => absurd rfl h

/-- For `0 < e < 1/2` the shares `shares e` are a share vector on the grammar `skeleton`. -/
theorem isShareVector_shares {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2) :
    skeleton.IsShareVector (shares e) := by
  have h3 : e ^ 3 < e := by nlinarith [mul_pos he he]
  refine ⟨fun _ p => ?_, fun _ => ?_⟩
  · change 0 < ![3 * (1 - e - e ^ 3), 3 * e, 3 * e ^ 3] p
    fin_cases p
    · change 0 < 3 * (1 - e - e ^ 3)
      linarith
    · change 0 < 3 * e
      linarith
    · change 0 < 3 * e ^ 3
      positivity
  · change ∑ p : Fin 3, ![3 * (1 - e - e ^ 3), 3 * e, 3 * e ^ 3] p =
      ((Fintype.card (Fin 3) : ℕ) : ℝ)
    rw [Fin.sum_univ_three, Fintype.card_fin]
    simp only [Matrix.cons_val]
    push_cast
    ring

/-- As `e → 0` from above the shares `shares e` on the grammar `skeleton` tend to `3` at the loop
and to `0` at the other two productions. -/
theorem tendsto_shares : Tendsto shares (𝓝[>] 0) (𝓝 limitShares) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun p => ?_
  fin_cases p
  · have := ((h.const_sub 1).sub (h.pow 3)).const_mul 3
    simpa [shares, limitShares] using this
  · simpa [shares, limitShares] using h.const_mul 3
  · simpa [shares, limitShares] using (h.pow 3).const_mul 3

/-- The productions have `1`, `2` and `0` references to the rule of the grammar `skeleton`. -/
theorem inComponentChildren_eq (p : Fin 3) :
    Laps.inComponentChildren skeleton Finset.univ () p = ![1, 2, 0] p := by
  rw [Laps.inComponentChildren, Finset.univ_unique, Finset.sum_singleton]

/-- **The hypotheses of the limit constant on the limit shares `limitShares` of the grammar
`skeleton` hold**: the limit share vanishes at the production with no reference to the rule; the
matrix of the limit shares is the one-by-one matrix with entry `1`; it is irreducible; and its
stationary law is the constant `1`. -/
theorem limitShares_hypotheses :
    limitShares () (2 : Fin 3) = 0 ∧
      componentShareMatrix (G := skeleton) Finset.univ limitShares = Matrix.of (fun _ _ => 1) ∧
      (componentShareMatrix (G := skeleton) Finset.univ limitShares).IsIrreducible ∧
      (fun _ => 1) ᵥ* componentShareMatrix (G := skeleton) Finset.univ limitShares =
        fun _ => 1 := by
  have h : componentShareMatrix (G := skeleton) Finset.univ limitShares =
      Matrix.of fun _ _ => 1 := by
    funext R S
    change ∑ p : Fin 3, ![(3 : ℝ), 0, 0] p / ((Fintype.card (Fin 3) : ℕ) : ℝ) *
      ((![1, 2, 0] p : ℕ) : ℝ) = 1
    rw [Fin.sum_univ_three, Fintype.card_fin]
    simp only [Matrix.cons_val]
    norm_num
  refine ⟨rfl, h, ?_, ?_⟩
  swap
  · rw [h]
    funext S
    simp [vecMul, dotProduct]
  rw [h]
  have h0 : ∀ R S : (Finset.univ : Finset Unit),
      0 < (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Finset.univ : Finset Unit) _ ℝ) R S :=
    fun _ _ => one_pos
  refine (isIrreducible_iff_exists_pow_pos fun R S => (h0 R S).le).2 fun R S => ⟨1, one_pos, ?_⟩
  rw [pow_one]
  exact h0 R S

/-- **The pricing equation**: for `0 < e < 1/2` the solved charge `Γ̄` of `S` is positive and
`1/Γ̄² + e/(1 + 2Γ̄) = e³`. Here the charge is the unit charge and the shares are `shares e` on the
grammar `skeleton`. -/
theorem pricing_eq {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2) :
    0 < skeleton.chargedLfp skeleton.unitCharge (shares e) () ∧
      ((skeleton.chargedLfp skeleton.unitCharge (shares e) ()) ^ 2)⁻¹ +
        e / (1 + 2 * skeleton.chargedLfp skeleton.unitCharge (shares e) ()) = e ^ 3 := by
  have hm := isShareVector_shares he he2
  have hγ := skeleton.isPositiveCharge_unitCharge
  have hpos := chargedLfp_pos productive_skeleton hγ hm.1 ()
  refine ⟨hpos, ?_⟩
  have h := sum_mul_inv_prodCharge_fixed
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 productive_skeleton) ()
  set y := skeleton.chargedLfp skeleton.unitCharge (shares e) ()
  have hc : ∀ p : Fin 3, skeleton.prodCharge skeleton.unitCharge
      (skeleton.chargedLfp skeleton.unitCharge (shares e)) (R := ()) p =
        1 + (![1, 2, 0] p : ℕ) * y := fun p => by
    simp [prodCharge, unitCharge, y]
  have h2 : ∑ p : Fin 3, ![3 * (1 - e - e ^ 3), 3 * e, 3 * e ^ 3] p *
      (1 + (![1, 2, 0] p : ℕ) * y)⁻¹ = 3 / y := by
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
    rw [hc p]
    rfl
  rw [Fin.sum_univ_three] at h2
  simp only [Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_mul, one_mul,
    add_zero, inv_one, mul_one] at h2
  have h3 : 1 + y ≠ 0 := by positivity
  have h4 : 1 + 2 * y ≠ 0 := by positivity
  field_simp at h2 ⊢
  linear_combination -h2

/-- The solved charge is of the size `1/e²` at least: `1/e² < 1 + 2Γ̄(S)`. Here `0 < e < 1/2`, the
charge is the unit charge and the shares are `shares e` on the grammar `skeleton`. -/
theorem lt_two_mul_chargedLfp {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2) :
    (e ^ 2)⁻¹ < 1 + 2 * skeleton.chargedLfp skeleton.unitCharge (shares e) () := by
  obtain ⟨hpos, h⟩ := pricing_eq he he2
  set y := skeleton.chargedLfp skeleton.unitCharge (shares e) ()
  have h1 : e / (1 + 2 * y) < e ^ 3 := by
    have : 0 < (y ^ 2)⁻¹ := by positivity
    linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  have h2 : e * 1 < e * ((1 + 2 * y) * e ^ 2) := by linarith
  exact lt_of_mul_lt_mul_left h2 he.le

/-- **The product of the limit theorem tends to infinity here**: `Γ̄(S)²·e³ → ∞` as `e → 0` from
above, `e³` the normalised share of the only production without a reference. Here the charge is the
unit charge and the shares are `shares e` on the grammar `skeleton`. -/
theorem tendsto_sq_chargedLfp_mul_exitShare :
    Tendsto (fun e => skeleton.chargedLfp skeleton.unitCharge (shares e) () ^ 2 * e ^ 3) (𝓝[>] 0)
      atTop := by
  have h1 : Tendsto (fun e : ℝ => 9 / 64 * e⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e he
  have h2 := lt_two_mul_chargedLfp he.1 he.2
  have he0 := he.1
  set y := skeleton.chargedLfp skeleton.unitCharge (shares e) ()
  have h3 : 4 < (e ^ 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith [he.2]
  have h4 : 3 / 8 * (e ^ 2)⁻¹ ≤ y := by linarith
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 2)
    (by positivity : 0 ≤ e ^ 3)
  refine le_trans (le_of_eq ?_) h5
  field_simp
  norm_num

end VanishingBranchWitness

end PricedGrammars
