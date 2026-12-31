/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NewtonPolicy
import Mathlib.Algebra.Order.Star.Real

/-!
# One bit per Newton step, at any number of rules

Let `Γ` be a solved charge of the shares `m` at a positive charge, and `x` a supersolution between
`Γ` and `c·Γ` at every rule, `c ≥ 1` a real number. The Newton step from `x` lies below
`(2c·x − x²/Γ)/(2c − 1)` at every rule. With `c = 1 + ξ` the relative error `ξ` is therefore at most
`ξ²/(2ξ + 1)` after one step, which is at most `ξ/2` and at most `ξ²`; and where `Γ` is the least
fixed point, the shares are unnormalised shares and `ξ > 0`, it is at most `((1 + 1/ξ)^{2^j} − 1)⁻¹`
after `j` steps: the bounds known for finitely many rules hold on every countable skeleton, with
finite or infinite rows. No charge floor is asked.

## Main results

* `CountableSkeleton.newtonStep_le_envelope` — the envelope at one rule.
* `CountableSkeleton.newtonStep_le_one_add_sq_div_smul` — the relative error after one step.
* `CountableSkeleton.newtonIter_le_one_add_inv_pow_sub_one_smul` — after `j` steps.

## Modeling decisions

* The relative error is written as a multiple: `x ≤ (1 + ξ)·Γ` at every rule, `ξ ≥ 0` real, read in
  `[0, ∞]`. Where no finite multiple of `Γ` lies above `x` nothing is said.
* In the one-step statements `Γ` is any solved charge below `x`; the statement on `j` steps takes
  `Γ` to be the least fixed point where that is a solved charge.

## Scope

* No count of arithmetic operations is made: one step solves a linear system over all the rules.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The production charge at finite values, as a real number. -/
theorem toReal_prodCharge {y : V → ℝ≥0∞} (hy : ∀ S, y S ≠ ⊤) {R : V} (p : G.Production R) :
    (G.prodCharge γ y p).toReal =
      γ R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * (y S).toReal := by
  rw [prodCharge, ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hy S)), ENNReal.toReal_sum fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hy S)]
  simp

/-- The envelope `(2c·x − x²/Γ)/(2c − 1)` at one rule, computed on real numbers: an infinite value
of `Γ` or `x` is read as `0`, a quotient by zero as `0`, and a negative result gives `0`. -/
def newtonEnvelope (Γ x : V → ℝ≥0∞) (c : ℝ) (R : V) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * c * (x R).toReal - (x R).toReal ^ 2 / (Γ R).toReal) / (2 * c - 1))

/-- For `g > 0` and `0 ≤ u ≤ c g` with `c ≥ 1`, the number `(2c u - u² / g) / (2c - 1)` is
nonnegative. -/
private theorem two_mul_sub_sq_div_div_nonneg {g u c : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (huc : u ≤ c * g) (hc : 1 ≤ c) : 0 ≤ (2 * c * u - u ^ 2 / g) / (2 * c - 1) := by
  refine div_nonneg ?_ (by linarith)
  have : u ^ 2 / g ≤ c * u := by
    rw [div_le_iff₀ hg, sq]
    nlinarith
  nlinarith

/-- **The envelope at one production**: for `Γ` positive and finite, `x ≤ c·Γ` with `c ≥ 1`, `W`
the envelope `(2c·x − x²/Γ)/(2c − 1)` and a production `p` of positive charge,
`(2c − 1) c_p(W) + c_p(x)² / c_p(Γ) ≤ 2c c_p(x)`. -/
private theorem prodCharge_newtonEnvelope_add_le {Γ x : V → ℝ≥0∞} (hΓ0 : ∀ S, Γ S ≠ 0)
    (hΓt : ∀ S, Γ S ≠ ⊤) {c : ℝ} (hc : 1 ≤ c) (hxc : x ≤ ENNReal.ofReal c • Γ) {R : V}
    (p : G.Production R) (hγp0 : 0 < γ R p) :
    ENNReal.ofReal (2 * c - 1) * G.prodCharge γ (newtonEnvelope Γ x c) p +
        G.prodCharge γ x p ^ 2 / G.prodCharge γ Γ p ≤
      ENNReal.ofReal (2 * c) * G.prodCharge γ x p := by
  have hxf : ∀ S, x S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓt S)) (hxc S)
  set g : V → ℝ := fun S => (Γ S).toReal with hg
  set u : V → ℝ := fun S => (x S).toReal with hu
  have hg0 : ∀ S, 0 < g S := fun S => ENNReal.toReal_pos (hΓ0 S) (hΓt S)
  have huc : ∀ S, u S ≤ c * g S := fun S => by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓt S)) (hxc S)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hc)] at h
  have h2c : 0 < 2 * c - 1 := by linarith
  -- the envelope in real numbers
  set w : V → ℝ := fun S => (2 * c * u S - u S ^ 2 / g S) / (2 * c - 1) with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S =>
    two_mul_sub_sq_div_div_nonneg (hg0 S) ENNReal.toReal_nonneg (huc S) hc
  have hWf : ∀ S, newtonEnvelope Γ x c S ≠ ⊤ := fun S => ENNReal.ofReal_ne_top
  have hWr : ∀ S, (newtonEnvelope Γ x c S).toReal = w S := fun S => ENNReal.toReal_ofReal (hw0 S)
  -- the inequality in real numbers
  have hprod :
      (2 * c - 1) * (G.prodCharge γ (newtonEnvelope Γ x c) p).toReal +
        (G.prodCharge γ x p).toReal ^ 2 / (G.prodCharge γ Γ p).toReal ≤
          2 * c * (G.prodCharge γ x p).toReal := by
    rw [toReal_prodCharge hWf, toReal_prodCharge hxf, toReal_prodCharge hΓt]
    simp only [hWr]
    set A := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * g S with hA
    set B := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * u S with hB
    have hγp : (0 : ℝ) < γ R p := hγp0
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hg0 S).le
    set l := (γ R p + B) / (γ R p + A) with hl
    have hsum : (2 * c - 1) * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * w S ≤
        (2 * c - 2 * l) * B + l ^ 2 * A := by
      rw [hA, hB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have hS : (2 * c - 1) * w S = 2 * c * u S - u S ^ 2 / g S := by
        rw [hw]
        field_simp
      have hsq : 2 * l * u S ≤ u S ^ 2 / g S + l ^ 2 * g S := by
        have h := div_nonneg (sq_nonneg (u S - l * g S)) (hg0 S).le
        have h' : (u S - l * g S) ^ 2 / g S = u S ^ 2 / g S - 2 * l * u S + l ^ 2 * g S := by
          field_simp [(hg0 S).ne']
          ring
        linarith
      calc (2 * c - 1) * ((G.mult R p S : ℝ) * w S) =
            (G.mult R p S : ℝ) * ((2 * c - 1) * w S) := by ring
        _ ≤ (G.mult R p S : ℝ) * ((2 * c - 2 * l) * u S + l ^ 2 * g S) := by
            rw [hS]
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hlA : l * (γ R p + A) = γ R p + B := div_mul_cancel₀ _ (by positivity)
    have hq : (γ R p + B) ^ 2 / (γ R p + A) = l * (γ R p + B) := by
      rw [hl]
      ring
    rw [hq]
    nlinarith [sq_nonneg (l - 1)]
  have hWp := prodCharge_ne_top γ hWf p
  have hxp := prodCharge_ne_top γ hxf p
  have hΓp := (prodCharge_pos Γ hγp0).ne'
  have h1 : ENNReal.ofReal (2 * c - 1) * G.prodCharge γ (newtonEnvelope Γ x c) p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWp
  have h2 : G.prodCharge γ x p ^ 2 / G.prodCharge γ Γ p ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hxp) hΓp
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxp)).1 ?_
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h2c.le, ENNReal.toReal_ofReal (by linarith)]
  exact hprod

/-- **The envelope summed against the shares**: for a solved charge `Γ` at a positive charge,
`x ≤ c·Γ` with `c ≥ 1` and `W` the envelope,
`(2c − 1) Σ_p m(p) c_p(W) / c_p(x)² + 1 / Γ(R) ≤ 2c / Φ(x)(R)`, `Φ` the charged pricing map at the
shares `m`. -/
private theorem tsum_div_sq_mul_newtonEnvelope_add_inv_le (hγ : G.IsPositiveCharge γ)
    {Γ x : V → ℝ≥0∞} (hΓ : G.IsSolvedCharge γ m Γ) {c : ℝ} (hc : 1 ≤ c)
    (hxc : x ≤ ENNReal.ofReal c • Γ) (R : V) :
    ENNReal.ofReal (2 * c - 1) * ∑' p, m R p / G.prodCharge γ x p ^ 2 *
          G.prodCharge γ (newtonEnvelope Γ x c) p + (Γ R)⁻¹ ≤
      ENNReal.ofReal (2 * c) * (G.chargedPhiAtShares γ m x R)⁻¹ := by
  have hxf : ∀ S, x S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓ.ne_top S)) (hxc S)
  set W := newtonEnvelope Γ x c with hWdef
  set φ := G.chargedPhiAtShares γ m x R with hφ
  have hpE : ∀ p : G.Production R, ENNReal.ofReal (2 * c - 1) * G.prodCharge γ W p +
      G.prodCharge γ x p ^ 2 / G.prodCharge γ Γ p ≤
        ENNReal.ofReal (2 * c) * G.prodCharge γ x p := fun p =>
    prodCharge_newtonEnvelope_add_le (fun S => (hΓ.pos S).ne') hΓ.ne_top hc hxc p (hγ R p)
  have hΓi : (Γ R)⁻¹ = ∑' p, m R p / G.prodCharge γ Γ p := by
    rw [← congrFun hΓ.fixed R, chargedPhiAtShares_apply, inv_inv]
  have hφi : φ⁻¹ = ∑' p, m R p / G.prodCharge γ x p := by
    rw [hφ, chargedPhiAtShares_apply, inv_inv]
  rw [hΓi, hφi, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have ha0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ R p)).ne'
  have hat : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hxf p
  have hcancel : (G.prodCharge γ x p ^ 2)⁻¹ * G.prodCharge γ x p ^ 2 = 1 :=
    ENNReal.inv_mul_cancel (pow_ne_zero _ ha0) (ENNReal.pow_ne_top hat)
  have hcancel' : (G.prodCharge γ x p ^ 2)⁻¹ * G.prodCharge γ x p = (G.prodCharge γ x p)⁻¹ := by
    rw [sq, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_assoc,
      ENNReal.inv_mul_cancel ha0 hat, mul_one]
  calc ENNReal.ofReal (2 * c - 1) *
          (m R p / G.prodCharge γ x p ^ 2 * G.prodCharge γ W p) + m R p / G.prodCharge γ Γ p
      = m R p * (G.prodCharge γ x p ^ 2)⁻¹ * (ENNReal.ofReal (2 * c - 1) * G.prodCharge γ W p) +
          m R p * ((G.prodCharge γ x p ^ 2)⁻¹ * G.prodCharge γ x p ^ 2) *
            (G.prodCharge γ Γ p)⁻¹ := by
        rw [hcancel, mul_one, div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ = m R p * (G.prodCharge γ x p ^ 2)⁻¹ * (ENNReal.ofReal (2 * c - 1) * G.prodCharge γ W p +
          G.prodCharge γ x p ^ 2 / G.prodCharge γ Γ p) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ m R p * (G.prodCharge γ x p ^ 2)⁻¹ * (ENNReal.ofReal (2 * c) * G.prodCharge γ x p) :=
        mul_le_mul_right (hpE p) _
    _ = ENNReal.ofReal (2 * c) *
          (m R p * ((G.prodCharge γ x p ^ 2)⁻¹ * G.prodCharge γ x p)) := by ring
    _ = ENNReal.ofReal (2 * c) * (m R p / G.prodCharge γ x p) := by
        rw [hcancel', div_eq_mul_inv]

/-- **The Newton step lies below the envelope**, at every rule: at a positive charge, `Γ` a solved
charge, `x` a supersolution with `Γ ≤ x ≤ c·Γ`, `c ≥ 1`. -/
theorem newtonStep_le_envelope (hγ : G.IsPositiveCharge γ) {Γ x : V → ℝ≥0∞}
    (hΓ : G.IsSolvedCharge γ m Γ) (hx : G.IsSupersolution γ m x) (hΓx : Γ ≤ x) {c : ℝ}
    (hc : 1 ≤ c) (hxc : x ≤ ENNReal.ofReal c • Γ) :
    G.newtonStep γ m x ≤ newtonEnvelope Γ x c := by
  have hxf : ∀ S, x S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓ.ne_top S)) (hxc S)
  set g : V → ℝ := fun S => (Γ S).toReal with hg
  set u : V → ℝ := fun S => (x S).toReal with hu
  have hg0 : ∀ S, 0 < g S := fun S => ENNReal.toReal_pos (hΓ.pos S).ne' (hΓ.ne_top S)
  have huc : ∀ S, u S ≤ c * g S := fun S => by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓ.ne_top S)) (hxc S)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hc)] at h
  have h2c : 0 < 2 * c - 1 := by linarith
  have hw0 : ∀ S, 0 ≤ (2 * c * u S - u S ^ 2 / g S) / (2 * c - 1) := fun S =>
    two_mul_sub_sq_div_div_nonneg (hg0 S) ENNReal.toReal_nonneg (huc S) hc
  -- the envelope is a supersolution of the tangent map at `x`
  refine NonnegKernel.potential_le_of_le _ fun R => ?_
  set W := newtonEnvelope Γ x c with hWdef
  set φ := G.chargedPhiAtShares γ m x R with hφ
  have hφle : φ ≤ x R := hx R
  have hφf : φ ≠ ⊤ := ne_top_of_le_ne_top (hxf R) hφle
  have hφ0 : φ ≠ 0 := ((hΓ.pos R).trans_le
    ((congrFun hΓ.fixed R).symm.trans_le ((G.chargedPhiAtShares γ m).monotone hΓx R))).ne'
  have hsum : ENNReal.ofReal (2 * c - 1) *
      ∑' p, m R p / G.prodCharge γ x p ^ 2 * G.prodCharge γ W p + (Γ R)⁻¹ ≤
        ENNReal.ofReal (2 * c) * φ⁻¹ :=
    tsum_div_sq_mul_newtonEnvelope_add_inv_le hγ hΓ hc hxc R
  have hT : (G.tangentConst γ m x + G.tangentMap γ m x • W) R =
      φ ^ 2 * ∑' p, m R p / G.prodCharge γ x p ^ 2 * G.prodCharge γ W p := by
    rw [← tangentAffine_apply, tangentAffine_apply_eq_tsum, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => mul_assoc _ _ _
  rw [hT]
  set Q := ∑' p, m R p / G.prodCharge γ x p ^ 2 * G.prodCharge γ W p
  have hfin2 : ENNReal.ofReal (2 * c) * φ⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hφ0)
  have hQ1 : ENNReal.ofReal (2 * c - 1) * Q ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 (le_self_add.trans hsum)
  have hQ : Q ≠ ⊤ := fun h => hQ1 (by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 h2c).ne'])
  have hre := ENNReal.toReal_mono hfin2 hsum
  rw [ENNReal.toReal_add hQ1 (ENNReal.inv_ne_top.2 (hΓ.pos R).ne'), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2c.le,
    ENNReal.toReal_ofReal (by linarith)] at hre
  refine (ENNReal.le_ofReal_iff_toReal_le (ENNReal.mul_ne_top (ENNReal.pow_ne_top hφf) hQ)
    (hw0 R)).2 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hf0 : 0 < φ.toReal := ENNReal.toReal_pos hφ0 hφf
  have hfu : φ.toReal ≤ u R := ENNReal.toReal_mono (hxf R) hφle
  rw [le_div_iff₀ h2c]
  have h1 : φ.toReal ^ 2 * Q.toReal * (2 * c - 1) ≤
      2 * c * φ.toReal - φ.toReal ^ 2 / g R := by
    have h := mul_le_mul_of_nonneg_left hre (sq_nonneg φ.toReal)
    have e1 : φ.toReal ^ 2 * (2 * c * φ.toReal⁻¹) = 2 * c * φ.toReal := by
      field_simp
    rw [e1, mul_add] at h
    rw [div_eq_mul_inv]
    change _ ≤ 2 * c * φ.toReal - φ.toReal ^ 2 * (Γ R).toReal⁻¹
    linarith
  refine h1.trans ?_
  have h2 : (u R ^ 2 - φ.toReal ^ 2) / g R ≤ 2 * c * (u R - φ.toReal) := by
    rw [div_le_iff₀ (hg0 R)]
    nlinarith [huc R, hg0 R, mul_nonneg (sub_nonneg.2 hfu) (sub_nonneg.2 (huc R)),
      mul_nonneg (sub_nonneg.2 hfu) (sub_nonneg.2 (hfu.trans (huc R)))]
  rw [sub_div] at h2
  linarith

/-- **One bit per Newton step**: at a positive charge, for a solved charge `Γ` and a supersolution
`x` with `Γ ≤ x ≤ (1 + ξ)·Γ` at every rule, `ξ ≥ 0`, the Newton step `x⁺` from `x` satisfies
`x⁺ ≤ (1 + ξ²/(2ξ + 1))·Γ`. -/
theorem newtonStep_le_one_add_sq_div_smul (hγ : G.IsPositiveCharge γ) {Γ x : V → ℝ≥0∞}
    (hΓ : G.IsSolvedCharge γ m Γ) (hx : G.IsSupersolution γ m x) (hΓx : Γ ≤ x) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hxξ : x ≤ ENNReal.ofReal (1 + ξ) • Γ) :
    G.newtonStep γ m x ≤ ENNReal.ofReal (1 + ξ ^ 2 / (2 * ξ + 1)) • Γ := fun R => by
  refine (newtonStep_le_envelope hγ hΓ hx hΓx (by linarith) hxξ R).trans ?_
  have hg : 0 < (Γ R).toReal := ENNReal.toReal_pos (hΓ.pos R).ne' (hΓ.ne_top R)
  have hux : (x R).toReal ≤ (1 + ξ) * (Γ R).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓ.ne_top R)) (hxξ R)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
  have h2 : 0 < 2 * ξ + 1 := by linarith
  change _ ≤ ENNReal.ofReal (1 + ξ ^ 2 / (2 * ξ + 1)) * Γ R
  conv_rhs => rw [← ENNReal.ofReal_toReal (hΓ.ne_top R)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by linarith)]
  have e : (1 + ξ ^ 2 / (2 * ξ + 1)) * (Γ R).toReal * (2 * (1 + ξ) - 1) =
      (1 + ξ) ^ 2 * (Γ R).toReal := by
    field_simp
    ring
  rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hg]
  nlinarith [sq_nonneg ((1 + ξ) * (Γ R).toReal - (x R).toReal)]

/-- **The relative error after `j` Newton steps**: at a positive charge and unnormalised shares
whose least fixed point `Γ` is a solved charge, from a supersolution `x₀ ≤ (1 + ξ)·Γ`, `ξ > 0`, the
`j`-th iterate lies below `(1 + ((1 + 1/ξ)^{2^j} − 1)⁻¹)·Γ`. -/
theorem newtonIter_le_one_add_inv_pow_sub_one_smul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x₀ : V → ℝ≥0∞} (hx : G.IsSupersolution γ m x₀) {ξ : ℝ} (hξ : 0 < ξ)
    (hxξ : x₀ ≤ ENNReal.ofReal (1 + ξ) • G.chargedLfp γ m) (j : ℕ) :
    G.newtonIter γ m x₀ j ≤
      ENNReal.ofReal (1 + ((1 + 1 / ξ) ^ 2 ^ j - 1)⁻¹) • G.chargedLfp γ m := by
  have hfin : ∀ S, x₀ S ≠ ⊤ := fun S => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΓ.ne_top S)) (hxξ S)
  have hone : ∀ k : ℕ, 1 < (1 + 1 / ξ) ^ 2 ^ k := fun k =>
    one_lt_pow₀ (by linarith [one_div_pos.2 hξ]) (pow_ne_zero _ two_ne_zero)
  induction j with
  | zero =>
    refine hxξ.trans_eq ?_
    simp
  | succ j ih =>
    have hs := isSupersolution_newtonIter hm hx hfin j
    set b := (1 + 1 / ξ) ^ 2 ^ j with hb
    have hb1 : 1 < b := hone j
    have h := newtonStep_le_one_add_sq_div_smul hγ hΓ hs.1
      (chargedLfp_le_of_isSupersolution hs.1) (inv_pos.2 (sub_pos.2 hb1)).le ih
    rw [newtonIter_succ]
    refine h.trans_eq ?_
    congr 3
    rw [show (1 + 1 / ξ) ^ 2 ^ (j + 1) = b ^ 2 by rw [hb, ← pow_mul, pow_succ]]
    have h1 : b - 1 ≠ 0 := (sub_pos.2 hb1).ne'
    have h2 : b + 1 ≠ 0 := by linarith
    have h3 : 2 * (b - 1)⁻¹ + 1 = (b + 1) * (b - 1)⁻¹ := by
      field_simp
      ring
    rw [h3, show b ^ 2 - 1 = (b - 1) * (b + 1) by ring, sq, mul_inv,
      mul_div_mul_right _ _ (inv_ne_zero h1), div_eq_mul_inv]

end CountableSkeleton

end PricedGrammars
