/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.WalkSkeleton

/-!
# A non-generic row: one rule, cubic tail, safe, with no exponential moment of the size

On the one-rule skeleton `R → ε | ⟨R⟩^k` (`k ≥ 1`) of
`PricedGrammars.Witness.CountableFamilyOfALawWitness` (`FamilyOfALawWitness.powerSkeleton`), the law
`Q(⟨R⟩^k) = (k+1)^{−3}`, `Q(ε) = 2 − ζ(3)`, with `ζ(3) = Σ_{n≥1} n^{−3}`. Its mean is
`Σ_k k/(k+1)³ = ζ(2) − ζ(3) = π²/6 − ζ(3)`, which lies in `(0, 1/2)`; so the law is safe, with
expected size `1/(1 − ζ(2) + ζ(3))`. The size has no exponential moment: at every `x > 1` the size
transform `L_x = 𝔼[x^{size}]` is infinite, since `L_x ≥ L_1 = 1`, then `L_x ≥ x`, and the references
of the root's production alone give `L_x ≥ Σ_k (k+1)^{−3}·x^{k+1} = ∞`. At `x = 1` the size
transform is one and the charge tilt is `Q` itself, whose mean is not one. Every exponent `β < 1`
gives `Σ_p Q(p)^β > 1`.

## Main definitions

* `CountableSkeleton.NonGenericRuleWitness.zetaThree` — `ζ(3) = Σ_{n≥0} (n+1)^{−3}`.
* `CountableSkeleton.NonGenericRuleWitness.cubeTailRow`,
  `CountableSkeleton.NonGenericRuleWitness.cubeTailLaw` — the row and the law.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.NonGenericRuleWitness`.

* `meanMatrix_cubeTailLaw` — the mean is `π²/6 − ζ(3)`; `meanValue_pos`, `meanValue_lt_half` —
  it lies in `(0, 1/2)`.
* `expectedSize_cubeTailLaw`, `isSafeLaw_cubeTailLaw` — expected size `1/(1 − (π²/6 − ζ(3)))`;
  the law is safe.
* `chargeTransform_cubeTailLaw_eq_top` — at the unit charge and every `x > 1`, `L_x = ∞`: the
  size has no exponential moment (the size series has radius one).
* `chargeTransform_cubeTailLaw_one`, `chargeTiltRows_cubeTailLaw_one` — at `x = 1` the size
  transform is one and the charge tilt is the law itself.
* `one_lt_tsum_rpow_cubeTailLaw` — `Σ_p Q(p)^β > 1` for every `β < 1`.

## Modeling decisions

* `ζ(3)` is the real series `zetaThree`; `ζ(2) = π²/6` is Mathlib's `hasSum_zeta_two`.
* The size transform is `CountableSkeleton.chargeTransform` at the unit charge, the sum over the
  finite derivations of their mass times `x^{size}`; the charge tilt is
  `CountableSkeleton.chargeTiltRows`.

## Scope

A witness: one rule with infinitely many productions, at one law. The decimal values of the mean
(about `0.443`) and of the expected size are not asserted; the mean is bracketed in `(0, 1/2)`. The
condensation of a derivation conditioned on its size, and the limit of the tilts' expected size as
`x ↑ 1`, are not proved here.

## Tags

witness, countable skeleton, rule with infinitely many productions, zeta, safe law, exponential
moment, size tilt
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace NonGenericRuleWitness

open FamilyOfALawWitness

theorem summable_inv_cube : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  exact h.congr fun n => by push_cast; rfl

theorem hasSum_inv_sq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  exact h.congr_fun fun n => by push_cast; rfl

/-- **`ζ(3)`** as the series `Σ_{n≥0} (n+1)^{−3}`. -/
def zetaThree : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

theorem zetaThree_eq : zetaThree = 1 + ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 3 := by
  rw [zetaThree, summable_inv_cube.tsum_eq_zero_add]
  norm_num
  exact tsum_congr fun n => by ring_nf

theorem summable_inv_cube_succ : Summable fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 3 :=
  ((summable_nat_add_iff 1).2 summable_inv_cube).congr fun n => by push_cast; ring_nf

theorem zetaThree_le : zetaThree ≤ Real.pi ^ 2 / 6 := by
  rw [← hasSum_inv_sq.tsum_eq]
  refine summable_inv_cube.tsum_le_tsum (fun n => ?_) hasSum_inv_sq.summable
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)])

theorem zetaThree_lt_two : zetaThree < 2 := by
  have := Real.pi_lt_d2
  have hπ := Real.pi_pos
  nlinarith [zetaThree_le]

/-- `ζ(3) ≥ 1 + 1/8 + 1/27`. -/
theorem le_zetaThree : 1 + 1 / 8 + 1 / 27 ≤ zetaThree := by
  have h := summable_inv_cube.sum_le_tsum (Finset.range 3) (fun n _ => by positivity)
  rw [← zetaThree, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h ⊢
  linarith

/-- **The row**: `2 − ζ(3)` at `ε` (`k = 0`), `(k+1)^{−3}` at `⟨R⟩^k`. -/
def cubeTailRow (k : ℕ) : ℝ := if k = 0 then 2 - zetaThree else 1 / ((k : ℝ) + 1) ^ 3

theorem cubeTailRow_pos (k : ℕ) : 0 < cubeTailRow k := by
  unfold cubeTailRow
  split_ifs
  · linarith [zetaThree_lt_two]
  · positivity

theorem hasSum_cubeTailRow : HasSum cubeTailRow 1 := by
  have hs : HasSum (fun n : ℕ => cubeTailRow (n + 1)) (zetaThree - 1) := by
    have := summable_inv_cube_succ.hasSum
    rw [show ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 3 = zetaThree - 1 by rw [zetaThree_eq]; ring] at this
    exact this.congr_fun fun n => by simp [cubeTailRow]; ring_nf
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [Finset.sum_range_one, cubeTailRow, if_pos rfl, show (1 : ℝ) - (2 - zetaThree) =
    zetaThree - 1 by ring]
  exact hs

/-- **The law** `Q(ε) = 2 − ζ(3)`, `Q(⟨R⟩^k) = (k+1)^{−3}` on `R → ε | ⟨R⟩^k`. -/
def cubeTailLaw : powerSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun k : ℕ => ENNReal.ofReal (cubeTailRow k), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (cubeTailRow_pos k).le)
      hasSum_cubeTailRow.summable, hasSum_cubeTailRow.tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem cubeTailLaw_rows (R : Unit) (k : ℕ) :
    cubeTailLaw.rows R k = ENNReal.ofReal (cubeTailRow k) := rfl

theorem isPositiveLaw_cubeTailLaw : IsPositiveLaw cubeTailLaw := fun _ k =>
  ENNReal.ofReal_pos.2 (cubeTailRow_pos k)

/-! ### The mean -/

/-- The mean `π²/6 − ζ(3)` of the cubic-tail row. -/
theorem hasSum_mul_cubeTailRow :
    HasSum (fun k : ℕ => cubeTailRow k * k) (Real.pi ^ 2 / 6 - zetaThree) := by
  refine (hasSum_inv_sq.sub summable_inv_cube.hasSum).congr_fun fun k => ?_
  unfold cubeTailRow
  split_ifs with hk
  · subst hk; norm_num
  · have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
    ring

/-- **The mean `π²/6 − ζ(3)` of the cubic-tail row is positive.** -/
theorem meanValue_pos : 0 < Real.pi ^ 2 / 6 - zetaThree := by
  have h := hasSum_mul_cubeTailRow
  have hle := h.summable.sum_le_tsum (Finset.range 2) (fun k _ =>
    mul_nonneg (cubeTailRow_pos k).le (Nat.cast_nonneg k))
  rw [h.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp [cubeTailRow] at hle
  linarith

/-- **The mean `π²/6 − ζ(3)` of the cubic-tail row is below `1/2`.** -/
theorem meanValue_lt_half : Real.pi ^ 2 / 6 - zetaThree < 1 / 2 := by
  have := Real.pi_lt_d2
  have hπ := Real.pi_pos
  nlinarith [le_zetaThree]

/-- **The mean of the cubic-tail law is `ζ(2) − ζ(3) = π²/6 − ζ(3)`.** Here the skeleton is the
power skeleton `R → ε | ⟨R⟩^k`. -/
theorem meanMatrix_cubeTailLaw (R S : Unit) :
    powerSkeleton.meanMatrix cubeTailLaw.rows R S = ENNReal.ofReal (Real.pi ^ 2 / 6 - zetaThree)
        := by
  rw [meanMatrix_apply, ← hasSum_mul_cubeTailRow.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (cubeTailRow_pos k).le (Nat.cast_nonneg k))
    hasSum_mul_cubeTailRow.summable]
  refine tsum_congr fun (k : ℕ) => ?_
  change ENNReal.ofReal (cubeTailRow k) * ((Finsupp.single () k S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_apply, if_pos (Subsingleton.elim _ _), ENNReal.ofReal_mul
    (cubeTailRow_pos k).le, ENNReal.ofReal_natCast]

/-- **The expected size of the cubic-tail law is `1/(1 − (π²/6 − ζ(3)))`.** Here the skeleton is the
power skeleton `R → ε | ⟨R⟩^k`. -/
theorem expectedSize_cubeTailLaw (R : Unit) :
    powerSkeleton.expectedSize cubeTailLaw.rows R =
      ENNReal.ofReal (1 / (1 - (Real.pi ^ 2 / 6 - zetaThree))) := by
  have hm := meanValue_lt_half
  rw [expectedSize_eq_of_tsum_mul_refCount_eq (r := ENNReal.ofReal (Real.pi ^ 2 / 6 - zetaThree))
    (fun R => ?_) R]
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ meanValue_pos.le, one_div,
      ENNReal.ofReal_inv_of_pos (by linarith)]
  · rw [← meanMatrix_cubeTailLaw R R, meanMatrix_apply]
    refine tsum_congr fun (k : ℕ) => ?_
    congr 1
    change ((Finsupp.single () k).degree : ℝ≥0∞) = ((Finsupp.single () k R : ℕ) : ℝ≥0∞)
    rw [Finsupp.degree_single, Finsupp.single_apply, if_pos (Subsingleton.elim _ _)]

/-- **The cubic-tail law is safe.** Here the skeleton is the power skeleton `R → ε | ⟨R⟩^k`. -/
theorem isSafeLaw_cubeTailLaw : powerSkeleton.IsSafeLaw cubeTailLaw :=
  ⟨isPositiveLaw_cubeTailLaw, fun R => by
    rw [expectedSize_cubeTailLaw]; exact ENNReal.ofReal_ne_top⟩

/-! ### The size transform -/

theorem extinctionVector_cubeTailLaw (R : Unit) :
    powerSkeleton.extinctionVector cubeTailLaw.rows R = 1 :=
  extinctionVector_eq_one_of_expectedSize_ne_top cubeTailLaw (isSafeLaw_cubeTailLaw.2 R)

/-- **At `x = 1` the size transform of the cubic-tail law is one**, at the unit charge. Here the
skeleton is the power skeleton `R → ε | ⟨R⟩^k`. -/
theorem chargeTransform_cubeTailLaw_one (R : Unit) :
    powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows 1 R = 1 := by
  rw [chargeTransform_eq_extinctionVector]
  simp only [ENNReal.one_rpow, mul_one]
  exact extinctionVector_cubeTailLaw R

/-- **At `x = 1` the charge tilt of the cubic-tail law at the unit charge is that law.** Here the
skeleton is the power skeleton `R → ε | ⟨R⟩^k`. -/
theorem chargeTiltRows_cubeTailLaw_one :
    powerSkeleton.chargeTiltRows powerSkeleton.unitCharge cubeTailLaw.rows 1 = cubeTailLaw.rows
        := by
  funext R k
  rw [chargeTiltRows_apply, chargeTransform_cubeTailLaw_one]
  simp [chargeTransform_cubeTailLaw_one]

/-- `Σ_k y^{k+1}/(k+2)³ = ∞` for `y > 1`: the terms tend to infinity. -/
theorem tsum_ofReal_pow_div_cube_eq_top {y : ℝ} (hy : 1 < y) :
    ∑' k : ℕ, ENNReal.ofReal (y ^ (k + 1) / ((k : ℝ) + 2) ^ 3) = ⊤ := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ y ^ (k + 1) / ((k : ℝ) + 2) ^ 3 := fun k => by positivity
  by_contra hne
  have hs := ENNReal.summable_toReal hne
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  have h0 := hs.tendsto_atTop_zero
  have hinf : Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ 3 / y ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 3 hy).comp (tendsto_add_atTop_nat 2)
    have h' := h.const_mul y
    rw [mul_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp]
    push_cast
    rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
    field_simp
    ring
  obtain ⟨k, h1, h2⟩ :=
    ((h0.eventually (gt_mem_nhds one_pos)).and (hinf.eventually (gt_mem_nhds one_pos))).exists
  have hyk : (0 : ℝ) < y ^ (k + 1) := pow_pos hy0 _
  have hk : (0 : ℝ) < ((k : ℝ) + 2) ^ 3 := by positivity
  rw [div_lt_one hyk] at h2
  rw [div_lt_one hk] at h1
  linarith

/-- **The size of the cubic-tail law has no exponential moment**: at the unit charge and every
`x > 1` the size transform `L_x(R) = Σ_τ Q(τ)·x^{size(τ)}` is infinite. Here the skeleton is the
power skeleton `R → ε | ⟨R⟩^k` and `Q` is the cubic-tail law. -/
theorem chargeTransform_cubeTailLaw_eq_top {x : ℝ≥0∞} (hx : 1 < x) (R : Unit) :
    powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x R = ⊤ := by
  have hge : 1 ≤ powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x R := by
    rw [← chargeTransform_cubeTailLaw_one R, chargeTransform_apply, chargeTransform_apply]
    refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl ?_
    rw [ENNReal.one_rpow]
    exact (ENNReal.one_rpow _).symm.le.trans (ENNReal.rpow_le_rpow hx.le ENNReal.toReal_nonneg)
  have hfix : powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x R =
      ∑' k : ℕ, ENNReal.ofReal (cubeTailRow k) * x *
        powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x R ^ k := by
    have h := congrFun (generatingMap_extinctionVector
      (G := powerSkeleton) fun R p => cubeTailLaw.rows R p * x ^ (powerSkeleton.unitCharge R p : ℝ))
          R
    rw [← chargeTransform_eq_extinctionVector] at h
    conv_lhs => rw [← h]
    rw [generatingMap_apply]
    refine tsum_congr fun (k : ℕ) => ?_
    change ENNReal.ofReal (cubeTailRow k) * x ^ ((1 : ℝ≥0) : ℝ) *
      (Finsupp.single () k).prod (fun S n =>
        powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x S ^ n) = _
    rw [Finsupp.prod_single_index (by simp), NNReal.coe_one, ENNReal.rpow_one]
  set L := powerSkeleton.chargeTransform powerSkeleton.unitCharge cubeTailLaw.rows x
  have hxL : x ≤ L R := by
    rw [hfix]
    calc x = ∑' k : ℕ, ENNReal.ofReal (cubeTailRow k) * x := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
            (fun k => (cubeTailRow_pos k).le) hasSum_cubeTailRow.summable,
            hasSum_cubeTailRow.tsum_eq, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun k => le_mul_of_one_le_right' (one_le_pow₀ hge)
  rcases eq_or_ne x ⊤ with rfl | hxt
  · exact top_unique hxL
  set y := x.toReal
  have hy : 1 < y := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hxt).2 hx
  have hxy : x = ENNReal.ofReal y := (ENNReal.ofReal_toReal hxt).symm
  rw [hfix, tsum_eq_zero_add' ENNReal.summable]
  refine top_unique (le_add_left ((tsum_ofReal_pow_div_cube_eq_top hy).symm.le.trans
    (ENNReal.tsum_le_tsum fun k => ?_)))
  have hx1 : 1 ≤ x := hx.le
  calc ENNReal.ofReal (y ^ (k + 1) / ((k : ℝ) + 2) ^ 3)
      = ENNReal.ofReal (cubeTailRow (k + 1)) * x ^ (k + 1) := by
        rw [hxy, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (cubeTailRow_pos _).le,
          cubeTailRow, if_neg (Nat.succ_ne_zero k)]
        push_cast
        ring_nf
    _ ≤ ENNReal.ofReal (cubeTailRow (k + 1)) * x * L R ^ (k + 1) := by
        rw [mul_assoc]
        refine mul_le_mul' le_rfl ?_
        calc x ^ (k + 1) = 1 * x ^ (k + 1) := (one_mul _).symm
          _ ≤ x * L R ^ (k + 1) := mul_le_mul' hx1 (pow_le_pow_left₀ zero_le hxL _)

/-! ### The discovery exponent -/

/-- **Every exponent below one inflates the cubic-tail row**: `Σ_p Q(p)^β > 1` for `β < 1`. Here the
law is `Q(ε) = 2 − ζ(3)`, `Q(⟨R⟩^k) = (k+1)^{−3}` on `R → ε | ⟨R⟩^k`. -/
theorem one_lt_tsum_rpow_cubeTailLaw {β : ℝ} (hβ : β < 1) (R : Unit) :
    1 < ∑' k : ℕ, cubeTailLaw.rows R k ^ β := by
  have hle : ∀ k, cubeTailLaw.rows R k ≤ cubeTailLaw.rows R k ^ β := fun k => by
    conv_lhs => rw [← ENNReal.rpow_one (cubeTailLaw.rows R k)]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 (by
      have := hasSum_cubeTailRow.summable.le_tsum k fun j _ => (cubeTailRow_pos j).le
      rw [hasSum_cubeTailRow.tsum_eq] at this; exact this)) hβ.le
  have h0 : cubeTailLaw.rows R 0 < cubeTailLaw.rows R 0 ^ β := by
    conv_lhs => rw [← ENNReal.rpow_one (cubeTailLaw.rows R 0)]
    refine ENNReal.rpow_lt_rpow_of_exponent_gt (isPositiveLaw_cubeTailLaw R 0)
      (ENNReal.ofReal_lt_one.2 ?_) hβ
    simp only [cubeTailRow, if_true]
    linarith [le_zetaThree]
  calc (1 : ℝ≥0∞) = ∑' k : ℕ, cubeTailLaw.rows R k := (cubeTailLaw.tsum_rows R).symm
    _ < _ := ENNReal.tsum_lt_tsum (by rw [cubeTailLaw.tsum_rows R]; exact ENNReal.one_ne_top)
      hle h0

end NonGenericRuleWitness

end CountableSkeleton

end PricedGrammars
