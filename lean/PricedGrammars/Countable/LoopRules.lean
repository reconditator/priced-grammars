/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NewtonPolicy
import Mathlib.Algebra.CharP.Defs

/-!
# Loop rules

A rule `R → a | ⟨R⟩` at the unit charge, with the share `t` on `a` and `1 − t` on the loop, has the
solved charge `1/√t`, whatever the rest of the skeleton is. One Newton step from a finite
supersolution `z` with `t·z(R) ≤ 1` takes away at most two thirds of the value at such a rule.

## Main definitions

* `CountableSkeleton.IsLoopRule` — the rule `R → a | ⟨R⟩` of a skeleton.

## Main results

* `CountableSkeleton.chargedLfp_eq_of_loop` — the solved charge, in closed form.
* `CountableSkeleton.chargedLfp_eq_top_of_loop` — it is infinite at the share zero on `a`.
* `CountableSkeleton.le_three_mul_newtonStep_of_loop`,
  `CountableSkeleton.le_three_pow_mul_newtonIter_of_loop` — one and `j` Newton steps.

## Modeling decisions

* A loop rule is a rule of any skeleton with exactly two productions, a terminal one and one whose
  only reference is one reference to the rule itself.
* The share of the terminal is written `(N²)⁻¹`, so that the solved charge is `N`.

## Scope

* One loop rule at the unit charge; the other rules of the skeleton are arbitrary.

## Tags

countable skeleton, solved charge, loop, Newton iteration, supersolution
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A loop rule** `R → a | ⟨R⟩`: the productions of `R` are the terminal `p` and the production
`q`, whose only reference is one reference to `R`. -/
structure IsLoopRule (G : CountableSkeleton V) (R : V) (p q : G.Production R) : Prop where
  /-- The two productions differ. -/
  ne : p ≠ q
  /-- There are no others. -/
  eq_or : ∀ r, r = p ∨ r = q
  /-- The first is terminal. -/
  mult_stop : G.mult R p = 0
  /-- The second references the rule once. -/
  mult_loop : G.mult R q = Finsupp.single R 1

namespace IsLoopRule

variable {R : V} {p q : G.Production R}

/-- A sum over the productions of a loop rule has two terms. -/
theorem tsum_eq (h : G.IsLoopRule R p q) (f : G.Production R → ℝ≥0∞) :
    ∑' r, f r = f p + f q := by
  classical
  rw [tsum_eq_sum (s := {p, q}) fun r hr => ?_, Finset.sum_pair h.ne]
  rcases h.eq_or r with rfl | rfl <;> simp at hr

/-- At the unit charge the terminal of a loop rule costs `1`. -/
theorem prodCharge_stop (h : G.IsLoopRule R p q) (x : V → ℝ≥0∞) :
    G.prodCharge G.unitCharge x p = 1 := by
  rw [prodCharge_eq_tsum, h.mult_stop]
  simp [unitCharge]

/-- At the unit charge the loop production costs `1 + x(R)`. -/
theorem prodCharge_loop (h : G.IsLoopRule R p q) (x : V → ℝ≥0∞) :
    G.prodCharge G.unitCharge x q = 1 + x R := by
  rw [prodCharge_eq_tsum, h.mult_loop,
    tsum_eq_single R fun T hT => by rw [Finsupp.single_eq_of_ne hT]; simp]
  simp [unitCharge]

/-- The charged operator at a loop rule at the unit charge: `Φ(x)(R) = (t + s/(1 + x(R)))⁻¹`, with
`t` the share of the terminal and `s` that of the loop. -/
theorem chargedPhiAtShares_eq (h : G.IsLoopRule R p q) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares G.unitCharge m x R = (m R p + m R q / (1 + x R))⁻¹ := by
  rw [chargedPhiAtShares_apply, h.tsum_eq, h.prodCharge_stop, h.prodCharge_loop, div_one]

end IsLoopRule

/-- For `t + s = 1` and `x < ∞`: `(t + s/(1 + x))·(x(1 + x)) = t x² + x`. -/
theorem loop_mul_eq {t s x : ℝ≥0∞} (hts : t + s = 1) (hx : x ≠ ⊤) :
    (t + s / (1 + x)) * (x * (1 + x)) = t * x ^ 2 + x := by
  have h1 : s / (1 + x) * (1 + x) = s :=
    ENNReal.div_mul_cancel (by simp) (by simp [hx])
  calc (t + s / (1 + x)) * (x * (1 + x)) = t * x ^ 2 + (t * x + s / (1 + x) * (1 + x) * x) := by
        ring
    _ = t * x ^ 2 + x := by rw [h1, ← add_mul, hts, one_mul]

/-- For `t + s = 1` and `0 < x < ∞`, `(t + s/(1 + x))⁻¹ = x` gives `t x² = 1`. -/
theorem mul_sq_eq_one_of_loop_fixed {t s x : ℝ≥0∞} (hts : t + s = 1) (h0 : x ≠ 0) (hx : x ≠ ⊤)
    (h : (t + s / (1 + x))⁻¹ = x) : t * x ^ 2 = 1 := by
  have h1 := loop_mul_eq hts hx
  rw [← inv_inv (t + s / (1 + x)), h, ← mul_assoc, ENNReal.inv_mul_cancel h0 hx, one_mul] at h1
  exact ((ENNReal.add_left_inj hx).mp h1).symm

/-- For `t + s = 1`, `0 < x < ∞` and `t x² ≥ 1`, `(t + s/(1 + x))⁻¹ ≤ x`. -/
theorem loop_inv_le_of_one_le {t s x : ℝ≥0∞} (hts : t + s = 1) (h0 : x ≠ 0) (hx : x ≠ ⊤)
    (h : 1 ≤ t * x ^ 2) : (t + s / (1 + x))⁻¹ ≤ x := by
  rw [ENNReal.inv_le_iff_inv_le]
  have hb0 : x * (1 + x) ≠ 0 := mul_ne_zero h0 (by simp)
  have hbt : x * (1 + x) ≠ ⊤ := ENNReal.mul_ne_top hx (by simp [hx])
  refine (ENNReal.mul_le_mul_iff_left hb0 hbt).mp ?_
  rw [loop_mul_eq hts hx, ← mul_assoc, ENNReal.inv_mul_cancel h0 hx, one_mul]
  exact add_le_add h le_rfl

/-- At a loop rule with shares `t` on the terminal and `s` on the loop, `t + s = 1`, a finite value
of the least fixed point at the unit charge solves `t·x² = 1`. -/
theorem IsLoopRule.mul_chargedLfp_sq {R : V} {p q : G.Production R} (h : G.IsLoopRule R p q)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m R p + m R q = 1)
    (hfin : G.chargedLfp G.unitCharge m R ≠ ⊤) :
    m R p * G.chargedLfp G.unitCharge m R ^ 2 = 1 := by
  have hfix : (m R p + m R q / (1 + G.chargedLfp G.unitCharge m R))⁻¹ =
      G.chargedLfp G.unitCharge m R := by
    rw [← h.chargedPhiAtShares_eq, chargedPhiAtShares_chargedLfp]
  refine mul_sq_eq_one_of_loop_fixed hm (fun h0 => ?_) hfin hfix
  rw [h0, ENNReal.inv_eq_zero, add_zero, div_one, hm] at hfix
  exact ENNReal.one_ne_top hfix

/-- **The solved charge of a loop rule**: on any skeleton, at the unit charge and unnormalised
shares, a rule with one terminal of share `(N²)⁻¹` and one production referencing the rule itself
once, of share `1 − (N²)⁻¹`, has the least fixed point `N`, `1 ≤ N < ∞`. -/
theorem chargedLfp_eq_of_loop {R : V} {p q : G.Production R} (h : G.IsLoopRule R p q)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hms : m R p + m R q = 1)
    {N : ℝ≥0∞} (h0 : N ≠ 0) (htop : N ≠ ⊤) (hN : m R p = (N ^ 2)⁻¹) :
    G.chargedLfp G.unitCharge m R = N := by
  have hprod : G.IsProductive R := .step p fun S hS => absurd (by rw [h.mult_stop]; rfl) hS
  have h1 := h.mul_chargedLfp_sq hms (chargedLfp_ne_top_of_isProductive _ hm hprod)
  have h20 : N ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have h2t : N ^ 2 ≠ ⊤ := ENNReal.pow_ne_top htop
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [hN] at h1
  calc G.chargedLfp G.unitCharge m R ^ 2
      = N ^ 2 * ((N ^ 2)⁻¹ * G.chargedLfp G.unitCharge m R ^ 2) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h20 h2t, one_mul]
    _ = N ^ 2 := by rw [h1, mul_one]

/-- At a loop rule whose terminal has share `0` and whose loop has share `1`, the least fixed point
at the unit charge is infinite. -/
theorem chargedLfp_eq_top_of_loop {R : V} {p q : G.Production R} (h : G.IsLoopRule R p q)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hp : m R p = 0) (hq : m R q = 1) :
    G.chargedLfp G.unitCharge m R = ⊤ := by
  by_contra hfin
  have h1 := h.mul_chargedLfp_sq (by rw [hp, hq, zero_add]) hfin
  rw [hp, zero_mul] at h1
  exact zero_ne_one h1

/-! ### A limit of rows is a row -/

/-- The arithmetic of a Newton step at a loop rule: if `t + s = 1`, `t > 0`, `t z ≤ 1` and
`(1 + tz)²·X = t(1 + z)² + s + sX`, all finite, then `z ≤ 3X`. -/
theorem le_three_mul_of_newton_eq {t s z X : ℝ≥0∞} (hts : t + s = 1) (ht : t ≠ 0) (hz : z ≠ ⊤)
    (hX : X ≠ ⊤) (htz : t * z ≤ 1)
    (h : (1 + t * z) ^ 2 * X = t * (1 + z) ^ 2 + s + s * X) : z ≤ 3 * X := by
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hts.le)
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hts.le)
  lift t to ℝ≥0 using htt
  lift s to ℝ≥0 using hst
  lift z to ℝ≥0 using hz
  lift X to ℝ≥0 using hX
  norm_cast at hts h htz ⊢
  have ht' : (0 : ℝ) < t := by
    have : t ≠ 0 := fun h0 => ht (by rw [h0]; rfl)
    exact_mod_cast pos_iff_ne_zero.mpr this
  have h1 : (t : ℝ) + s = 1 := by exact_mod_cast congrArg NNReal.toReal hts
  have h2 : (1 + (t : ℝ) * z) ^ 2 * X = t * (1 + z) ^ 2 + s + s * X := by
    exact_mod_cast congrArg NNReal.toReal h
  have h3 : (t : ℝ) * z ≤ 1 := by exact_mod_cast htz
  have hz0 : (0 : ℝ) ≤ z := z.2
  have hX0 : (0 : ℝ) ≤ X := X.2
  have h4 : (z : ℝ) ≤ 3 * X := by
    have hs : (s : ℝ) = 1 - t := by linarith
    rw [hs] at h2
    have h5 : (X : ℝ) * (2 * (t * z) + (t * z) ^ 2 + t) = 1 + 2 * (t * z) + t * z ^ 2 := by
      linarith [h2]
    have hd : (0 : ℝ) < 2 * (t * z) + (t * z) ^ 2 + t := by positivity
    have h6 : (z : ℝ) * (2 * (t * z) + (t * z) ^ 2 + t) ≤
        3 * (1 + 2 * (t * z) + t * z ^ 2) := by
      have h7 : (z : ℝ) * (t * z) ^ 2 ≤ t * z ^ 2 := by
        have : (0 : ℝ) ≤ t * z ^ 2 * (1 - t * z) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      have h8 : (0 : ℝ) ≤ t * z := by positivity
      nlinarith
    rw [← h5] at h6
    refine le_of_mul_le_mul_right ?_ hd
    linarith
  exact_mod_cast h4

/-- **One Newton step at a loop rule loses at most a factor three**: on any skeleton, at the unit
charge and unnormalised shares, at a loop rule `R` whose shares sum to one, from a finite
supersolution `z` with `t·z(R) ≤ 1`, `t` the share of the terminal, the Newton step is at least
`z(R)/3`. -/
theorem le_three_mul_newtonStep_of_loop {R : V} {p q : G.Production R} (h : G.IsLoopRule R p q)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hms : m R p + m R q = 1)
    {z : V → ℝ≥0∞} (hz : G.IsSupersolution G.unitCharge m z) (hfin : ∀ S, z S ≠ ⊤)
    (htz : m R p * z R ≤ 1) : z R ≤ 3 * G.newtonStep G.unitCharge m z R := by
  set X := G.newtonStep G.unitCharge m z with hX
  set φ := G.chargedPhiAtShares G.unitCharge m z R with hφ
  have hXt : X R ≠ ⊤ := newtonStep_ne_top hm hz hfin R
  have ha0 : 1 + z R ≠ 0 := by simp
  have hat : 1 + z R ≠ ⊤ := by simp [hfin R]
  -- the affine equation at `R`
  have hK : (G.tangentMap G.unitCharge m z • X) R = φ ^ 2 * (m R q / (1 + z R) ^ 2) * X R := by
    rw [NonnegKernel.smul_apply, tsum_eq_single R fun S hS => ?_]
    · rw [tangentMap, meanMatrix_apply, h.tsum_eq, h.mult_stop, h.mult_loop, h.prodCharge_loop]
      simp [hφ]
    · rw [tangentMap, meanMatrix_apply, h.tsum_eq, h.mult_stop, h.mult_loop,
        Finsupp.single_eq_of_ne hS]
      simp
  have hc : G.tangentConst G.unitCharge m z R =
      φ ^ 2 * m R p + φ ^ 2 * (m R q / (1 + z R) ^ 2) := by
    rw [tangentConst, chargePerNode_apply, h.tsum_eq, h.prodCharge_stop, h.prodCharge_loop]
    simp [hφ, unitCharge]
  have heq : φ ^ 2 * m R p + φ ^ 2 * (m R q / (1 + z R) ^ 2) +
      φ ^ 2 * (m R q / (1 + z R) ^ 2) * X R = X R := by
    rw [← hc, ← hK]
    exact congrFun (tangentAffine_newtonStep G.unitCharge m z) R
  -- `φ·(1 + tz) = 1 + z`
  have hden : (m R p + m R q / (1 + z R)) * (1 + z R) = 1 + m R p * z R := by
    rw [add_mul, ENNReal.div_mul_cancel ha0 hat]
    calc m R p * (1 + z R) + m R q = (m R p + m R q) + m R p * z R := by ring
      _ = 1 + m R p * z R := by rw [hms]
  have hφ1 : φ * (1 + m R p * z R) = 1 + z R := by
    have hA0 : m R p + m R q / (1 + z R) ≠ 0 := fun h0 => (hm R p).1.ne' (by
      simpa using (add_eq_zero.mp h0).1)
    have hAt : m R p + m R q / (1 + z R) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨(hm R p).2, ENNReal.div_ne_top (hm R q).2 ha0⟩
    rw [hφ, h.chargedPhiAtShares_eq, ← hden, ← mul_assoc, ENNReal.inv_mul_cancel hA0 hAt, one_mul]
  refine le_three_mul_of_newton_eq hms (hm R p).1.ne' (hfin R) hXt htz ?_
  have hsq : m R q / (1 + z R) ^ 2 * (1 + z R) ^ 2 = m R q :=
    ENNReal.div_mul_cancel (pow_ne_zero 2 ha0) (ENNReal.pow_ne_top hat)
  calc (1 + m R p * z R) ^ 2 * X R
      = (φ * (1 + m R p * z R)) ^ 2 * m R p +
          (φ * (1 + m R p * z R)) ^ 2 * (m R q / (1 + z R) ^ 2) +
          (φ * (1 + m R p * z R)) ^ 2 * (m R q / (1 + z R) ^ 2) * X R := by
        conv_lhs => rw [← heq]
        ring
    _ = m R p * (1 + z R) ^ 2 + m R q / (1 + z R) ^ 2 * (1 + z R) ^ 2 +
          m R q / (1 + z R) ^ 2 * (1 + z R) ^ 2 * X R := by rw [hφ1]; ring
    _ = m R p * (1 + z R) ^ 2 + m R q + m R q * X R := by rw [hsq]

/-- **`j` Newton steps at a loop rule lose at most a factor `3^j`**, at the unit charge and
unnormalised shares, at a loop rule `R` whose shares sum to one, from a finite supersolution `z`
with `t·z(R) ≤ 1`, `t` the share of the terminal. -/
theorem le_three_pow_mul_newtonIter_of_loop {R : V} {p q : G.Production R}
    (h : G.IsLoopRule R p q) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hms : m R p + m R q = 1) {z : V → ℝ≥0∞} (hz : G.IsSupersolution G.unitCharge m z)
    (hfin : ∀ S, z S ≠ ⊤) (htz : m R p * z R ≤ 1) (j : ℕ) :
    z R ≤ 3 ^ j * G.newtonIter G.unitCharge m z j R := by
  induction j with
  | zero => rw [pow_zero, one_mul, newtonIter_zero]
  | succ j ih =>
    have hle : G.newtonIter G.unitCharge m z j ≤ z :=
      (antitone_newtonIter hm hz hfin (Nat.zero_le j)).trans_eq (newtonIter_zero _ _ _)
    have h1 := le_three_mul_newtonStep_of_loop h hm hms
      (isSupersolution_newtonIter hm hz hfin j).1
      (fun S => ne_top_of_le_ne_top (hfin S) (hle S))
      ((mul_le_mul' le_rfl (hle R)).trans htz)
    rw [← newtonIter_succ] at h1
    calc z R ≤ 3 ^ j * G.newtonIter G.unitCharge m z j R := ih
      _ ≤ 3 ^ j * (3 * G.newtonIter G.unitCharge m z (j + 1) R) := mul_le_mul' le_rfl h1
      _ = 3 ^ (j + 1) * G.newtonIter G.unitCharge m z (j + 1) R := by ring

end CountableSkeleton

end PricedGrammars

end

end
