/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The rate of the solve on a countable skeleton: two geometric envelopes

At a charge `γ` and unnormalised shares `m`, let `x` be a fixed point of the charged operator
`Φ = Φ_{γ,m}` finite at every rule, and let `υ = ⨅_R Φ(0)(R)/x(R)` be its floor modulus. The charged
operator is concave through `0`, so the iterates from `0` and from a finite multiple `a·x`, `a ≥ 1`,
close on `x` within two geometric envelopes: `x − Φ^j(0) ≤ (1 − υ)^j·x` and
`Φ^j(a·x) − x ≤ (1 − υ)^j·(a − 1)·x`, at every rule and every step `j`. At the least fixed point
`Γ̄` of the shares this is the rate of the solve from below and from above. The modulus is positive
on finitely many rules under the positive rule floor, and at shares of share scale at most one,
under a charge floor at a point of bounded value, it is at least `γ_min/sup_R x(R)`.

## Main definitions

* `CountableSkeleton.chargedFloorModulus` — the floor modulus `υ = ⨅_R Φ(0)(R)/x(R)` in `[0, ∞]`.

## Main results

* `CountableSkeleton.chargedFloorModulus_mul_le`,
  `CountableSkeleton.chargedFloorModulus_le_one` — `υ·x(R) ≤ Φ(0)(R)` at a vector finite at every
  rule; `υ ≤ 1` at a fixed point on a nonempty rule set.
* `CountableSkeleton.iterate_envelopes_of_fixed` — the two envelopes at any fixed point finite at
  every rule, at unnormalised shares.
* `CountableSkeleton.iterate_envelopes` — the two envelopes at `Γ̄`, at unnormalised shares where
  `Γ̄` is finite at every rule; no productivity, no floor.
* `CountableSkeleton.chargedFloorModulus_pos_of_finite` — on finitely many rules, under the
  positive rule floor, `υ > 0` at every vector finite at every rule.
* `CountableSkeleton.leastCharge_div_iSup_le_chargedFloorModulus`,
  `CountableSkeleton.chargedFloorModulus_pos_of_hasChargeFloor` — at share scale at most one,
  `γ_min/sup_R x(R) ≤ υ`; so `υ > 0` under a charge floor at a vector with finite supremum, on
  any countable skeleton.

## Modeling decisions

* **The modulus is the finite library's floor modulus** read on `[0, ∞]`: at a rule with
  `x(R) = 0` the ratio is `Φ(0)(R)/0`, which is `0` at a fixed point (there `Φ(0)(R) = 0`). On an
  empty rule set it is `⊤` and the envelopes are empty statements.
* **Subtraction is truncated** in `[0, ∞]`; with `x` finite the envelopes read as the two-sided
  bounds `Φ^j(0) ≥ (1 − (1 − υ)^j)·x` and `Φ^j(a·x) ≤ (1 + (1 − υ)^j·(a − 1))·x`.
* **Concavity through `0`** (`CountableSkeleton.chargedPhiAtShares_smul_concave`) is the one
  property of the charged operator used, with its monotonicity; the envelopes hold at any
  nonnegative function `γ` in place of the charge (positivity is not used).

## Scope

* The envelopes give a geometric rate only where `υ > 0`; where `υ = 0` (possible only with
  infinitely many rules or without the positive rule floor, by
  `CountableSkeleton.chargedFloorModulus_pos_of_finite`) nothing here bounds the rate.
* The positivity of the modulus is proved on finitely many rules under the positive rule floor, and
  on any countable skeleton, at share scale at most one, under a charge floor at a vector of finite
  supremum; at other points nothing is claimed.
* The envelopes are stated at a fixed point finite at every rule; whether that fixed point is the
  least one is not used.

## Tags

countable skeleton, charged operator, value iteration, geometric rate, floor modulus, concavity,
solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

variable (G) in
/-- **The floor modulus** `υ = ⨅_R Φ_{γ,m}(0)(R)/x(R)` of a vector `x` at a charge and shares, in
`[0, ∞]`: for `x` positive and finite at every rule, the largest factor by which the charged
operator at `0` dominates `x` at every rule. At a rule with `x(R) = 0` the ratio is `0` if
`Φ(0)(R) = 0` and `∞` otherwise; on an empty rule set `υ = ∞`. -/
def chargedFloorModulus (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ R, G.chargedPhiAtShares γ m 0 R / x R

/-- The floor modulus is at most every per-rule ratio `Φ(0)(R)/x(R)`. -/
theorem chargedFloorModulus_le_div (x : V → ℝ≥0∞) (R : V) :
    G.chargedFloorModulus γ m x ≤ G.chargedPhiAtShares γ m 0 R / x R :=
  iInf_le _ R

/-- **The modulus scales `x` below the charged operator at `0`**: `υ·x(R) ≤ Φ(0)(R)` at a vector
finite at every rule. -/
theorem chargedFloorModulus_mul_le {x : V → ℝ≥0∞} (hx : ∀ R, x R ≠ ⊤) (R : V) :
    G.chargedFloorModulus γ m x * x R ≤ G.chargedPhiAtShares γ m 0 R := by
  by_cases h0 : x R = 0
  · simp [h0]
  · exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (hx R))).mp
      (chargedFloorModulus_le_div x R)

/-- **The modulus is at most one at a fixed point** on a nonempty rule set. -/
theorem chargedFloorModulus_le_one [Nonempty V] {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) : G.chargedFloorModulus γ m x ≤ 1 := by
  obtain ⟨R⟩ := ‹Nonempty V›
  calc G.chargedFloorModulus γ m x ≤ G.chargedPhiAtShares γ m 0 R / x R :=
        chargedFloorModulus_le_div x R
    _ ≤ x R / x R := by
        gcongr
        calc G.chargedPhiAtShares γ m 0 R ≤ G.chargedPhiAtShares γ m x R :=
              (G.chargedPhiAtShares γ m).monotone (zero_le : 0 ≤ x) R
          _ = x R := congrFun hfix R
    _ ≤ 1 := ENNReal.div_self_le_one

/-- **The step from above**: at unnormalised shares, at a fixed point `x` and a finite `d`,
`Φ((1 + d)·x)(R) + d·Φ(0)(R) ≤ (1 + d)·x(R)`, by concavity through `0`. -/
theorem chargedPhiAtShares_one_add_smul_add_le (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) {d : ℝ≥0∞} (hd : d ≠ ⊤) (R : V) :
    G.chargedPhiAtShares γ m ((1 + d) • x) R + d * G.chargedPhiAtShares γ m 0 R ≤
      (1 + d) * x R := by
  set b := 1 + d with hb
  have hb0 : b ≠ 0 := by simp [hb]
  have hbt : b ≠ ⊤ := by simp [hb, hd]
  have hconc := chargedPhiAtShares_smul_concave γ hm (a := b⁻¹)
    (ENNReal.inv_le_one.mpr le_self_add) (b • x) R
  rw [smul_smul, ENNReal.inv_mul_cancel hb0 hbt, one_smul, hfix] at hconc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc
  have hsub : b * (1 - b⁻¹) = d := by
    rw [ENNReal.mul_sub (fun _ _ => hbt), mul_one, ENNReal.mul_inv_cancel hb0 hbt, hb,
      ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
  calc G.chargedPhiAtShares γ m (b • x) R + d * G.chargedPhiAtShares γ m 0 R
      = b * (b⁻¹ * G.chargedPhiAtShares γ m (b • x) R +
          (1 - b⁻¹) * G.chargedPhiAtShares γ m 0 R) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hb0 hbt, one_mul, hsub]
    _ ≤ b * x R := by gcongr

/-- **The two geometric envelopes at a fixed point**: at unnormalised shares and a fixed point `x`
of the charged operator finite at every rule, with `υ` its floor modulus,
`x(R) − Φ^j(0)(R) ≤ (1 − υ)^j·x(R)` and, for finite `a ≥ 1`,
`Φ^j(a·x)(R) − x(R) ≤ (1 − υ)^j·(a − 1)·x(R)`, at every rule and step. -/
theorem iterate_envelopes_of_fixed (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) (hx : ∀ R, x R ≠ ⊤) :
    (∀ j R, x R - (G.chargedPhiAtShares γ m)^[j] 0 R ≤
      (1 - G.chargedFloorModulus γ m x) ^ j * x R) ∧
    ∀ a : ℝ≥0∞, 1 ≤ a → a ≠ ⊤ → ∀ j R,
      (G.chargedPhiAtShares γ m)^[j] (a • x) R - x R ≤
        (1 - G.chargedFloorModulus γ m x) ^ j * (a - 1) * x R := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  set u := G.chargedFloorModulus γ m x with hu
  have hux : ∀ R, u * x R ≤ Φ 0 R := chargedFloorModulus_mul_le hx
  refine ⟨fun j R => ?_, fun a ha hat j R => ?_⟩
  · have : Nonempty V := ⟨R⟩
    have hu1 : u ≤ 1 := chargedFloorModulus_le_one hfix
    have e2 : u + (1 - u) = 1 := add_tsub_cancel_of_le hu1
    suffices H : ∀ j R, x R ≤ Φ^[j] 0 R + (1 - u) ^ j * x R from
      tsub_le_iff_right.mpr ((H j R).trans_eq (add_comm _ _))
    intro j
    induction j with
    | zero => intro R; simp
    | succ j ih =>
      intro R
      set c := (1 - u) ^ j with hc
      have hc1 : c ≤ 1 := pow_le_one₀ bot_le tsub_le_self
      have e1 : (1 - c) + c = 1 := tsub_add_cancel_of_le hc1
      have hlow : (1 - c) • x ≤ Φ^[j] 0 := fun S => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [ENNReal.sub_mul (fun _ _ => hx S), one_mul]
        exact tsub_le_iff_right.mpr (ih S)
      have hstep : (1 - c) * x R + c * (u * x R) ≤ Φ^[j + 1] 0 R := by
        have hconc := chargedPhiAtShares_smul_concave γ hm (a := 1 - c) tsub_le_self x R
        rw [← hΦ, hfix, ENNReal.sub_sub_cancel ENNReal.one_ne_top hc1] at hconc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc
        rw [Function.iterate_succ_apply']
        calc (1 - c) * x R + c * (u * x R) ≤ (1 - c) * x R + c * Φ 0 R := by
              gcongr; exact hux R
          _ ≤ Φ ((1 - c) • x) R := hconc
          _ ≤ Φ (Φ^[j] 0) R := Φ.monotone hlow R
      calc x R = (1 - c) * x R + c * (u + (1 - u)) * x R := by
            rw [e2, mul_one, ← add_mul, e1, one_mul]
        _ = ((1 - c) * x R + c * (u * x R)) + c * (1 - u) * x R := by ring
        _ ≤ Φ^[j + 1] 0 R + (1 - u) ^ (j + 1) * x R := by
            rw [pow_succ]; gcongr
  · by_cases hV : u ≤ 1
    swap
    · -- an empty-ratio case cannot occur: some rule exists, so `u ≤ 1`
      have : Nonempty V := ⟨R⟩
      exact absurd (chargedFloorModulus_le_one hfix) hV
    have e2 : u + (1 - u) = 1 := add_tsub_cancel_of_le hV
    suffices H : ∀ j R, Φ^[j] (a • x) R ≤ (1 + (1 - u) ^ j * (a - 1)) * x R by
      refine tsub_le_iff_left.mpr ((H j R).trans_eq ?_)
      rw [add_mul, one_mul]
    have ha1 : a - 1 ≠ ⊤ := ne_top_of_le_ne_top hat tsub_le_self
    intro j
    induction j with
    | zero =>
      intro S
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le ha]
    | succ j ih =>
      intro S
      set d := (1 - u) ^ j * (a - 1) with hd
      have hdt : d ≠ ⊤ := ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) ha1
      have hup : Φ^[j] (a • x) ≤ (1 + d) • x := fun T => by
        simpa only [Pi.smul_apply, smul_eq_mul] using ih T
      have hkey := chargedPhiAtShares_one_add_smul_add_le hm hfix hdt S
      rw [← hΦ] at hkey
      have hdu : d * (u * x S) ≠ ⊤ :=
        ENNReal.mul_ne_top hdt (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hV)
          (hx S))
      refine ENNReal.le_of_add_le_add_right hdu ?_
      calc Φ^[j + 1] (a • x) S + d * (u * x S)
          ≤ Φ ((1 + d) • x) S + d * Φ 0 S := by
            rw [Function.iterate_succ_apply']
            gcongr
            · exact Φ.monotone hup S
            · exact hux S
        _ ≤ (1 + d) * x S := hkey
        _ = (1 + d * (u + (1 - u))) * x S := by rw [e2, mul_one]
        _ = (1 + (1 - u) ^ (j + 1) * (a - 1)) * x S + d * (u * x S) := by
            rw [hd, pow_succ]; ring

/-- **The two geometric envelopes of the solve**: at unnormalised shares where the least fixed
point `Γ̄` is finite at every rule, with `υ` its floor modulus,
`Γ̄(R) − Φ^j(0)(R) ≤ (1 − υ)^j·Γ̄(R)` and, for finite `a ≥ 1`,
`Φ^j(a·Γ̄)(R) − Γ̄(R) ≤ (1 − υ)^j·(a − 1)·Γ̄(R)`. -/
theorem iterate_envelopes (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    (∀ j R, G.chargedLfp γ m R - (G.chargedPhiAtShares γ m)^[j] 0 R ≤
      (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^ j *
        G.chargedLfp γ m R) ∧
    ∀ a : ℝ≥0∞, 1 ≤ a → a ≠ ⊤ → ∀ j R,
      (G.chargedPhiAtShares γ m)^[j] (a • G.chargedLfp γ m) R -
          G.chargedLfp γ m R ≤
        (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^ j * (a - 1) *
          G.chargedLfp γ m R :=
  iterate_envelopes_of_fixed hm (chargedPhiAtShares_chargedLfp γ m) hfin

/-- **The modulus is positive on finitely many rules under the positive rule floor**, at every
vector finite at every rule. -/
theorem chargedFloorModulus_pos_of_finite [Finite V] (hRF : G.HasPositiveRuleFloor γ m)
    {x : V → ℝ≥0∞} (hx : ∀ R, x R ≠ ⊤) : 0 < G.chargedFloorModulus γ m x := by
  cases isEmpty_or_nonempty V with
  | inl hV => simp [chargedFloorModulus, iInf_of_empty]
  | inr hV =>
    obtain ⟨R, hR⟩ := exists_eq_ciInf_of_finite
      (f := fun R => G.chargedPhiAtShares γ m 0 R / x R)
    rw [chargedFloorModulus, ← hR, ENNReal.div_pos_iff, chargedPhiAtShares_zero_apply]
    exact ⟨ENNReal.inv_ne_zero.mpr (hRF R), hx R⟩

/-- **The modulus under a charge floor**: at shares of share scale at most one at every rule,
`γ_min/sup_R x(R) ≤ υ` at every vector `x`. -/
theorem leastCharge_div_iSup_le_chargedFloorModulus (hms : ∀ R, G.shareScale m R ≤ 1)
    (x : V → ℝ≥0∞) : G.leastCharge γ / ⨆ R, x R ≤ G.chargedFloorModulus γ m x :=
  le_iInf fun R => ENNReal.div_le_div (leastCharge_le_chargedPhiAtShares γ (hms R) 0)
    (le_iSup x R)

/-- **The modulus is positive under a charge floor at a bounded vector**: at shares of share
scale at most one at every rule, a charge with a charge floor and a vector of finite supremum,
`υ > 0`, on any countable skeleton. -/
theorem chargedFloorModulus_pos_of_hasChargeFloor (hms : ∀ R, G.shareScale m R ≤ 1)
    (hfl : G.HasChargeFloor γ) {x : V → ℝ≥0∞} (hx : ⨆ R, x R ≠ ⊤) :
    0 < G.chargedFloorModulus γ m x :=
  (ENNReal.div_pos_iff.mpr ⟨((hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne', hx⟩).trans_le
    (leastCharge_div_iSup_le_chargedFloorModulus hms x)

end CountableSkeleton

end PricedGrammars

end
