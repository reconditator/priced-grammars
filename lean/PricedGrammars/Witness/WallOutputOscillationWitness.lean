/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: pricing outputs along shares tending to a face need not converge

Take share vectors that tend to a closed share vector whose support is not productive. At an
admissible grammar every limit point of their pricing outputs is a critical table
(`Skeleton.realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart`). The outputs themselves need
not converge, and a limit point may give probability zero to a production. On `S → ⟨A⟩ | ⟨B⟩`,
`A → ⟨A⟩ | a`, `B → ⟨B⟩ | b` at the unit charge, let the shares of `a` and `b` tend to zero. The
probabilities at `S` read the ratio of the solved charges of `A` and `B`, that is the rates at which
the two shares vanish, and the shares keep no record of that ratio in the limit. Alternating between
two rates gives one limit of the shares and two limit points of the outputs. In both limit points
`a` and `b` have probability zero.

## Main results

* `WallOutputOscillationWitness.chart_shares` — the pricing outputs in closed form.
* `WallOutputOscillationWitness.exists_shares_tendsto_and_not_tendsto_chart` — share vectors that
  tend to a closed share vector of non-productive support, whose pricing outputs do not converge,
  with limit points `(1/2, 1/2)` and `(1/3, 2/3)` at `S` along the even and the odd indices and the
  probability of `a` tending to zero.

## Modeling decisions

* The shares are parametrised by the solved charges `x` of `A` and `y` of `B`: the share of `a` is
  `2/x²`, and that of `b` is `2/y²`.
* The outputs are read under the full arm (no cut) at the unit charge.

## Scope

* One grammar; one sequence of share vectors.

## Tags

witness, wall, closed share vector, pricing output, critical table, convergence
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace WallOutputOscillationWitness

open Skeleton

/-- The two-loop skeleton `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | a`, `B → ⟨B⟩ | b`, with `S, A, B` the rules
`0, 1, 2`. At `S` the production `true` references `A` and `false` references `B`; at `A` and `B`
the production `true` is the self-reference. -/
abbrev twoLoopSkeleton : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R (p : Bool) T := if T = (if R = 0 then (if p = true then 1 else 2) else R) ∧
    (R = 0 ∨ p = true) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The share vector of the two-loop skeleton at which, at the unit charge and for `x, y > 1`, `A`
has solved charge `x` and `B` has solved charge `y`: equal shares at `S`, `(2 − 2/x², 2/x²)` at `A`
and `(2 − 2/y², 2/y²)` at `B`. -/
noncomputable def shares (x y : ℝ) : twoLoopSkeleton.ProdFun := fun R p =>
  if R = 0 then 1
  else if p = (true : Bool) then 2 - 2 / (if R = 1 then x else y) ^ 2
  else 2 / (if R = 1 then x else y) ^ 2

/-- The closed share vector of the two-loop skeleton on the face: equal shares at `S` and `(2, 0)`
at `A` and `B`. -/
noncomputable def faceShares : twoLoopSkeleton.ProdFun := fun R p =>
  if R = 0 then 1 else if p = (true : Bool) then 2 else 0

/-- A sum over the productions of a rule of the two-loop skeleton has two terms. -/
theorem sum_production (R : Fin 3) (f : twoLoopSkeleton.Production R → ℝ) :
    ∑ p, f p = f (true : Bool) + f (false : Bool) :=
  Fintype.sum_bool f

/-- Every rule of the two-loop skeleton has two productions. -/
theorem n_eq (R : Fin 3) : twoLoopSkeleton.n R = 2 := Fintype.card_bool

/-- The production charges of the two-loop skeleton at the unit charge and a vector `(w, x, y)`. -/
theorem prodCharge_eq (w x y : ℝ) (R : Fin 3) (p : twoLoopSkeleton.Production R) :
    twoLoopSkeleton.prodCharge twoLoopSkeleton.unitCharge ![w, x, y] p =
      if R = 0 then (if p = (true : Bool) then 1 + x else 1 + y)
      else if p = (true : Bool) then 1 + (if R = 1 then x else y) else 1 := by
  change (1 : ℝ) + ∑ T : Fin 3, ((if T = (if R = 0 then (if p = (true : Bool) then 1 else 2) else R)
    ∧ (R = 0 ∨ p = (true : Bool)) then 1 else 0 : ℕ) : ℝ) * ![w, x, y] T = _
  rw [Fin.sum_univ_three]
  fin_cases R <;> cases p <;> simp

/-- The vector `faceShares` on the face is a closed share vector of the two-loop skeleton. -/
theorem isClosedShare_faceShares : twoLoopSkeleton.IsClosedShare faceShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [faceShares]
    split_ifs <;> norm_num
  · rw [sum_production, n_eq]
    simp only [faceShares]
    split_ifs <;> norm_num at *

/-- The shares of parameters `x, y > 1` are a share vector of the two-loop skeleton. -/
theorem isShareVector_shares {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    twoLoopSkeleton.IsShareVector (shares x y) := by
  have h : ∀ z : ℝ, 1 < z → 0 < 2 / z ^ 2 ∧ 2 / z ^ 2 < 2 := fun z hz => by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 := h x hx
  have h2 := h y hy
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [shares]
    split_ifs <;> linarith
  · rw [sum_production, n_eq]
    simp only [shares]
    split_ifs <;> norm_num at *

/-- **The solved charges** at the unit charge and the shares of parameters `x, y > 1` on the
two-loop skeleton: `2(1 + x)(1 + y)/(2 + x + y)` at `S`, `x` at `A` and `y` at `B`. -/
theorem chargedLfp_shares {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    twoLoopSkeleton.chargedLfp twoLoopSkeleton.unitCharge (shares x y) =
      ![2 * (1 + x) * (1 + y) / (2 + x + y), x, y] := by
  have hz : ∀ z : ℝ, 1 < z → 2 / ((2 - 2 / z ^ 2) * (1 + z)⁻¹ + 2 / z ^ 2 * 1⁻¹) = z :=
    fun z hz => by
      have : (0 : ℝ) < z := by linarith
      have h2 : (2 - 2 / z ^ 2) * (1 + z)⁻¹ + 2 / z ^ 2 * 1⁻¹ = 2 / z := by
        field_simp
        ring
      rw [h2]
      field_simp
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (γ := twoLoopSkeleton.unitCharge)
    (fun _ _ => one_pos) (isShareVector_shares hx hy).1 ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change (0 : ℝ) ≤ 2 * (1 + x) * (1 + y) / (2 + x + y)
      positivity
    · exact hx0.le
    · exact hy0.le
  · rw [chargedPhiAtShares, n_eq, sum_production, prodCharge_eq, prodCharge_eq]
    fin_cases R
    · simp only [shares]
      simp
      field_simp
      ring
    · simpa [shares] using hz x hx
    · simpa [shares] using hz y hy

/-- **The pricing outputs of the two-loop skeleton in closed form**: at the unit charge and the
shares of parameters `x, y > 1`, `S → ⟨A⟩` has probability `(1 + y)/(2 + x + y)`, `S → ⟨B⟩` has
`(1 + x)/(2 + x + y)`, `a` has `1/x` and `b` has `1/y`. -/
theorem chart_shares {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 0 (true : Bool) =
        (1 + y) / (2 + x + y) ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 0 (false : Bool) =
        (1 + x) / (2 + x + y) ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 1 (false : Bool) = 1 / x ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 2 (false : Bool) = 1 / y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h : ∀ (R : Fin 3) (p : twoLoopSkeleton.Production R),
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) R p =
        shares x y R p * ![2 * (1 + x) * (1 + y) / (2 + x + y), x, y] R /
          (2 * twoLoopSkeleton.prodCharge twoLoopSkeleton.unitCharge
            ![2 * (1 + x) * (1 + y) / (2 + x + y), x, y] p) := fun R p => by
    rw [chart_eq, chargedLfp_shares hx hy, pricingOutput_apply, n_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h, prodCharge_eq]
    simp [shares]
    field_simp
  · rw [h, prodCharge_eq]
    simp [shares]
    field_simp
  · rw [h, prodCharge_eq]
    simp [shares]
    field_simp
  · rw [h, prodCharge_eq]
    simp [shares]
    field_simp

/-- The support of the closed share vector on the face is not productive on the two-loop skeleton:
at `A` it keeps the self-reference alone. -/
theorem not_productive_face :
    ¬ (twoLoopSkeleton.maskSub isClosedShare_faceShares.support).Productive := by
  intro h
  have key : ∀ R, (twoLoopSkeleton.maskSub isClosedShare_faceShares.support).IsProductive R →
      R = 1 → False := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      rintro rfl
      obtain ⟨q, hq⟩ := p
      rw [coe_supportOf, mem_supportMask] at hq
      refine ih 1 ?_ rfl
      change twoLoopSkeleton.mult 1 q 1 ≠ 0
      cases q
      · exact absurd hq (by simp [faceShares])
      · exact one_ne_zero
  exact key 1 (h 1) rfl

/-- The solved charge given to `A` at step `t`: `t + 2` at even `t` and `2(t + 2)` at odd `t`. -/
noncomputable def chargeA (t : ℕ) : ℝ := if Even t then (t : ℝ) + 2 else 2 * ((t : ℝ) + 2)

/-- The solved charge given to `A` at step `t` is at least `t + 2`. -/
theorem le_chargeA (t : ℕ) : (t : ℝ) + 2 ≤ chargeA t := by
  have : (0 : ℝ) ≤ t := t.cast_nonneg
  unfold chargeA
  split_ifs <;> linarith

/-- The sequence `t + 2` tends to infinity. -/
theorem tendsto_add_two : Tendsto (fun t : ℕ => (t : ℝ) + 2) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The shares of parameters `chargeA t` and `t + 2` on the two-loop skeleton tend, as `t → ∞`, to
the closed share vector on the face. -/
theorem tendsto_shares :
    Tendsto (fun t : ℕ => shares (chargeA t) (t + 2)) atTop (𝓝 faceShares) := by
  have hA : Tendsto chargeA atTop atTop := tendsto_atTop_mono le_chargeA tendsto_add_two
  have hz : ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      Tendsto (fun t => 2 / f t ^ 2) atTop (𝓝 0) := fun f hf =>
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hf)
  have h1 := hz _ hA
  have h2 := hz _ tendsto_add_two
  have h3 := (tendsto_const_nhds (x := (2 : ℝ))).sub h1
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).sub h2
  rw [sub_zero] at h3 h4
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  fin_cases R
  · exact tendsto_const_nhds
  · cases p
    · exact h1
    · exact h3
  · cases p
    · exact h2
    · exact h4

/-- **Shares that converge, outputs that do not.** At the unit charge on the two-loop skeleton
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | a`, `B → ⟨B⟩ | b` there are a closed share vector with a support that is
not productive and share vectors tending to it such that the pricing outputs converge to no table:
the probability of `S → ⟨A⟩` tends to `1/2` along the even indices and to `1/3` along the odd ones.
The probabilities of `a` and `b` tend to zero. -/
theorem exists_shares_tendsto_and_not_tendsto_chart :
    ∃ (mbar : twoLoopSkeleton.ProdFun) (hmbar : twoLoopSkeleton.IsClosedShare mbar)
      (m : ℕ → twoLoopSkeleton.ProdFun),
      ¬ (twoLoopSkeleton.maskSub hmbar.support).Productive ∧
      (∀ t, twoLoopSkeleton.IsShareVector (m t)) ∧ Tendsto m atTop (𝓝 mbar) ∧
      Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m (2 * k)) 0
        (true : Bool)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m (2 * k + 1)) 0
        (true : Bool)) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t) 1
        (false : Bool)) atTop (𝓝 0) ∧
      Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t) 2
        (false : Bool)) atTop (𝓝 0) ∧
      ¬ ∃ Q : twoLoopSkeleton.ProdFun,
        Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t)) atTop
          (𝓝 Q) := by
  have hy : ∀ t : ℕ, (1 : ℝ) < (t : ℝ) + 2 := fun t => by
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  have hx : ∀ t : ℕ, 1 < chargeA t := fun t => (hy t).trans_le (le_chargeA t)
  have he : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have ho : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp he
  have hev : Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge
      (shares (chargeA (2 * k)) ((2 * k : ℕ) + 2)) 0 (true : Bool)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr fun k => ?_
    refine Eq.trans ?_ (chart_shares (hx (2 * k)) (hy (2 * k))).1.symm
    have h0 := hy (2 * k)
    rw [chargeA, if_pos (even_two_mul k)]
    rw [div_eq_div_iff two_ne_zero (by positivity)]
    ring
  have hod : Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge
      (shares (chargeA (2 * k + 1)) ((2 * k + 1 : ℕ) + 2)) 0 (true : Bool)) atTop
      (𝓝 (1 / 3)) := by
    have h : Tendsto (fun k : ℕ => (1 / 3 : ℝ) + (1 / 3) / (2 + 3 * (((2 * k + 1 : ℕ) : ℝ) + 2)))
        atTop (𝓝 (1 / 3 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
        ((tendsto_add_two.comp ho).const_mul_atTop three_pos)))
    rw [add_zero] at h
    refine h.congr fun k => ?_
    refine Eq.trans ?_ (chart_shares (hx (2 * k + 1)) (hy (2 * k + 1))).1.symm
    have h0 := hy (2 * k + 1)
    rw [chargeA, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
    generalize ((2 * k + 1 : ℕ) : ℝ) + 2 = z at h0 ⊢
    have hz : 0 < z := by linarith
    field_simp
    ring
  refine ⟨faceShares, isClosedShare_faceShares, fun t => shares (chargeA t) (t + 2),
    not_productive_face, fun t => isShareVector_shares (hx t) (hy t), tendsto_shares, hev, hod,
    ?_, ?_, ?_⟩
  · exact (tendsto_const_nhds.div_atTop (tendsto_atTop_mono le_chargeA tendsto_add_two)).congr
      fun t => (chart_shares (hx t) (hy t)).2.2.1.symm
  · exact (tendsto_const_nhds.div_atTop tendsto_add_two).congr
      fun t => (chart_shares (hx t) (hy t)).2.2.2.symm
  · rintro ⟨Q, hQ⟩
    have hQ' := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQ 0) (true : Bool)
    have h1 := tendsto_nhds_unique hev (hQ'.comp he)
    have h2 := tendsto_nhds_unique hod (hQ'.comp ho)
    norm_num [← h2] at h1

end WallOutputOscillationWitness

end PricedGrammars
