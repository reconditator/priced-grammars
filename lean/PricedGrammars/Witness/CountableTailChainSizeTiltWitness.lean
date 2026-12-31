/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTiltBeyondOne
public import PricedGrammars.Witness.CountableTailChainSizeLawWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Countable.Finishing

/-!
# Pass/stop chains of a given size law: where the size tilt ends

On the pass/stop chain `R_n → ⟨R_{n+1}⟩ | a`, the tail law of a weight sequence `w` (positive on
`{1, 2, …}`, of finite total) has size law `w(n)/T_0` from `R_0`, `T_k = Σ_{m > k} w(m)`. At the
unit charge the charge transform is the size generating function,
`L_x(R_k) = Σ_n x^{n+1} w(k+n+1)/T_k`, and the size tilt at `x`
(`CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop` at `CountableSkeleton.unitCharge`) exists
wherever it is positive and finite.

* With `w(n) = n^{−3}2^{−n}` the size series has radius `2`: `L_x(R_0)` is finite exactly at
  `x ≤ 2`. At `x = 2` the tilt exists, its size law from `R_0` is `n^{−3}/ζ(3)`, and it is a safe
  law (strictly positive, of finite expected size from every rule), with at most one reference per
  production: the tilt path ends at a safe law, inside.
* With `w(n) = 1/n!` the size transform is finite at every finite `x`: the tilt exists at every
  `x ∈ (0, ∞)`, and the path has no end.

## Main definitions

* `CountableSkeleton.TailChainWitness.cubeGeometricWeight` — `n^{−3}2^{−n}` on `{1, 2, …}`;
  `CountableSkeleton.TailChainWitness.cubeGeometricLaw` — its tail law.
* `CountableSkeleton.TailChainWitness.cubeGeometricTilt` — the size tilt at `2` of that law.
* `CountableSkeleton.TailChainWitness.factorialWeight` — `1/n!` on `{1, 2, …}`;
  `CountableSkeleton.TailChainWitness.factorialLaw` — its tail law.

## Main results

* `CountableSkeleton.TailChainWitness.chargeTransform_unitCharge_weightTail` — the size
  transform of a tail law from `R_k`.
* `CountableSkeleton.TailChainWitness.chargeTransform_cubeGeometricLaw_ne_top_iff` — radius `2`:
  `L_x(R_0) < ∞` iff `x ≤ 2`.
* `CountableSkeleton.TailChainWitness.sizeLaw_cubeGeometricTilt` — the size law of the tilt at
  `2` from `R_0` is `n^{−3}/Σ_m m^{−3}`.
* `CountableSkeleton.TailChainWitness.isSafeLaw_cubeGeometricTilt` — the tilt at `2` is safe
  (strictly positive, finite expected size from every rule); every production has at most one
  reference (`CountableSkeleton.PassStopChainsWitness.refsBoundedBy_one`).
* `CountableSkeleton.TailChainWitness.chargeTransform_factorialLaw_pos_ne_top` — for `1/n!` the
  size transform is positive and finite at every `x ∈ (0, ∞)`, at every rule.

## Modeling decisions

* The size tilt is the charge tilt at the unit charge, whose accumulated charge is the number of
  nodes (`CountableSkeleton.Derivation.accumulatedCharge_unitCharge`); every quantity is a sum
  over the derivations, read by size through
  `CountableSkeleton.TailChainWitness.tsum_derivMass_mul_nodeCount_weightTail`.

## Scope

A witness family on one chain grammar with infinitely many rules. The normalising constants
(`T_0`, `ζ(3)`) are left as series, not evaluated.

## Tags

witness, countable skeleton, chain grammar, size tilt, radius, safe law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TailChainWitness

open PassStopChainsWitness

variable {w : ℕ → ℝ≥0∞}

/-- **The size transform of a tail law** from `R_k`: `L_x(R_k) = (Σ_n x^{n+1} w(k+n+1))/T_k`. Here
`T_k = Σ_{m > k} w(m)`, the law is the tail law of `w`, the charge is the unit charge, and `w` has
finite total and is positive on `{1, 2, …}`. -/
theorem chargeTransform_unitCharge_weightTail (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) (x : ℝ≥0∞) (k : ℕ) :
    passStop.chargeTransform passStop.unitCharge
        (tailLaw (weightTail w) (weightTail_pos hw hfull) (weightTail_antitone hw)).rows x k =
      (∑' n : ℕ, x ^ (n + 1) * w (k + n + 1)) / ∑' m, if k < m then w m else 0 := by
  rw [chargeTransform_apply]
  simp_rw [Derivation.accumulatedCharge_unitCharge, ENNReal.toReal_natCast,
    ENNReal.rpow_natCast]
  rw [tsum_derivMass_mul_nodeCount_weightTail hw hfull (fun m => x ^ m) k, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => by rw [div_eq_mul_inv, mul_assoc]

/-- **The numerator of the expected size of a tilt, as a series** from `R_k`:
`Σ_τ Q(τ)x^{|τ|}|τ| = (Σ_n x^{n+1}(n+1) w(k+n+1))/T_k`. Here `T_k = Σ_{m > k} w(m)`, `Q` is the tail
law of `w`, `|τ|` is the accumulated unit charge, and `w` has finite total and is positive on
`{1, 2, …}`. -/
theorem tsum_derivMass_mul_pow_mul_weightTail (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) (x : ℝ≥0∞) (k : ℕ) :
    ∑' τ : passStop.Derivation k, passStop.derivMass
        (tailLaw (weightTail w) (weightTail_pos hw hfull) (weightTail_antitone hw)).rows τ *
        x ^ (τ.accumulatedCharge passStop.unitCharge).toReal *
        τ.accumulatedCharge passStop.unitCharge =
      (∑' n : ℕ, x ^ (n + 1) * (n + 1) * w (k + n + 1)) / ∑' m, if k < m then w m else 0 := by
  simp_rw [Derivation.accumulatedCharge_unitCharge, ENNReal.toReal_natCast,
    ENNReal.rpow_natCast, mul_assoc]
  rw [tsum_derivMass_mul_nodeCount_weightTail hw hfull (fun m => x ^ m * m) k, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  push_cast
  rw [div_eq_mul_inv]
  ring

theorem tailSum_ne_zero (hw : ∑' m, w m ≠ ⊤) (hfull : ∀ n, 0 < n → w n ≠ 0) (k : ℕ) :
    (∑' m, if k < m then w m else 0) ≠ 0 := by
  rw [← ofReal_weightTail hw k]
  exact ENNReal.ofReal_pos.2 (weightTail_pos hw hfull k) |>.ne'

/-! ### Two series -/

/-- `Σ_n (n + 1)^{−p}` is finite for `p ≥ 2`. -/
theorem tsum_inv_succ_pow_ne_top {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ p)⁻¹ ≠ ⊤ := by
  have hs : Summable fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹ := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 hp)
    exact h.congr fun n => by push_cast; rfl
  have heq : ∀ n : ℕ, (((n : ℝ≥0∞) + 1) ^ p)⁻¹ = ENNReal.ofReal ((((n : ℝ) + 1) ^ p)⁻¹) :=
    fun n => by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
  rw [tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-- `Σ_m x^m/m!` is finite for finite `x`. -/
theorem tsum_pow_mul_inv_factorial_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ∑' m : ℕ, x ^ m * ((m.factorial : ℝ≥0∞))⁻¹ ≠ ⊤ := by
  have heq : ∀ m : ℕ, x ^ m * ((m.factorial : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (x.toReal ^ m / m.factorial) := fun m => by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx, ENNReal.ofReal_natCast, div_eq_mul_inv]
  rw [tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (Real.summable_pow_div_factorial _)]
  exact ENNReal.ofReal_ne_top

/-! ### The weight `n^{−3}2^{−n}`: radius two, and a safe tilt at the radius -/

/-- **The weight `n^{−3}2^{−n}`** on `{1, 2, …}` (zero at `0`). -/
def cubeGeometricWeight (m : ℕ) : ℝ≥0∞ := if m = 0 then 0 else ((m : ℝ≥0∞) ^ 3 * 2 ^ m)⁻¹

theorem cubeGeometricWeight_ne_zero : ∀ n, 0 < n → cubeGeometricWeight n ≠ 0 := fun n hn => by
  rw [cubeGeometricWeight, if_neg hn.ne', ENNReal.inv_ne_zero]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem tsum_cubeGeometricWeight_ne_top : ∑' m, cubeGeometricWeight m ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' m : ℕ, 2⁻¹ ^ m) ?_ (ENNReal.tsum_le_tsum fun m => ?_)
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (by norm_num)
  · rw [cubeGeometricWeight]
    split_ifs with h
    · exact zero_le
    · rw [← ENNReal.inv_pow]
      refine ENNReal.inv_le_inv.2 (le_mul_of_one_le_left zero_le (one_le_pow₀ ?_))
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h

/-- `2^{n+1}·w(k+n+1) = ((k+n+1)^3·2^k)^{−1}` for the weight `n^{−3}2^{−n}`. -/
theorem two_pow_mul_cubeGeometricWeight (k n : ℕ) :
    2 ^ (n + 1) * cubeGeometricWeight (k + n + 1) =
      (((k + n + 1 : ℕ) : ℝ≥0∞) ^ 3 * 2 ^ k)⁻¹ := by
  rw [cubeGeometricWeight, if_neg (by omega), show k + n + 1 = k + (n + 1) by ring,
    pow_add (2 : ℝ≥0∞) k (n + 1), ← mul_assoc,
    ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (Or.inr (pow_ne_zero _ two_ne_zero)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one]

theorem inv_cube_mul_le (k n : ℕ) :
    (((k + n + 1 : ℕ) : ℝ≥0∞) ^ 3 * 2 ^ k)⁻¹ ≤ (((n : ℝ≥0∞) + 1) ^ 3)⁻¹ := by
  refine ENNReal.inv_le_inv.2 (le_mul_of_le_of_one_le ?_ (one_le_pow₀ one_le_two))
  gcongr
  push_cast
  exact le_add_of_le_add_right (by rw [add_assoc]; exact le_add_self) le_rfl


/-- `Σ_n r^{n+1}(n + 1)^{−3} = ∞` for `r > 1`. -/
theorem tsum_pow_mul_inv_succ_cube_eq_top {r : ℝ≥0∞} (hr : 1 < r) :
    ∑' n : ℕ, r ^ (n + 1) * (((n : ℝ≥0∞) + 1) ^ 3)⁻¹ = ⊤ := by
  by_contra h
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact h (ENNReal.tsum_eq_top_of_eq_top ⟨0, by simp⟩)
  have hρ : 1 < r.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt).2 hr
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 3 hρ).comp (tendsto_add_atTop_nat 1)
  have hev1 : ∀ᶠ m : ℕ in atTop, (((m + 1 : ℕ) : ℝ) ^ 3 / r.toReal ^ (m + 1)) < 1 :=
    hlim.eventually (gt_mem_nhds one_pos)
  have hev2 := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h).eventually (gt_mem_nhds one_pos)
  obtain ⟨m, h1, h2⟩ := (hev1.and hev2).exists
  refine (not_le.2 h2) ?_
  have hpos : (0 : ℝ) < r.toReal ^ (m + 1) := pow_pos (by linarith) _
  have hle : (((m : ℝ) + 1) ^ 3) ≤ r.toReal ^ (m + 1) := by
    rw [div_lt_one hpos] at h1
    push_cast at h1
    exact h1.le
  have hle' : ((m : ℝ≥0∞) + 1) ^ 3 ≤ r ^ (m + 1) := by
    have := ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hrt, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] at this
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (by finiteness)), one_mul]
  exact hle'

/-- **The tail law of `n^{−3}2^{−n}`**: its size law from `R_0` is proportional to
`n^{−3}2^{−n}`. -/
def cubeGeometricLaw : passStop.ProperLaw :=
  tailLaw (weightTail cubeGeometricWeight)
    (weightTail_pos tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero)
    (weightTail_antitone tsum_cubeGeometricWeight_ne_top)

theorem chargeTransform_cubeGeometricLaw (x : ℝ≥0∞) (k : ℕ) :
    passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows x k =
      (∑' n : ℕ, x ^ (n + 1) * cubeGeometricWeight (k + n + 1)) /
        ∑' m, if k < m then cubeGeometricWeight m else 0 :=
  chargeTransform_unitCharge_weightTail tsum_cubeGeometricWeight_ne_top
    cubeGeometricWeight_ne_zero x k

theorem tsum_derivMass_mul_nodeCount_cubeGeometricLaw (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' τ : passStop.Derivation k, passStop.derivMass cubeGeometricLaw.rows τ * f τ.nodeCount =
      ∑' n : ℕ, f (n + 1) * (cubeGeometricWeight (k + n + 1) /
        ∑' m, if k < m then cubeGeometricWeight m else 0) :=
  tsum_derivMass_mul_nodeCount_weightTail tsum_cubeGeometricWeight_ne_top
    cubeGeometricWeight_ne_zero f k

/-- At `x = 2` the size transform is finite at every rule. Here the law is the tail law of
`n^{−3}2^{−n}` and the charge is the unit charge. -/
theorem chargeTransform_cubeGeometricLaw_two_ne_top (k : ℕ) :
    passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows 2 k ≠ ⊤ := by
  rw [chargeTransform_cubeGeometricLaw]
  refine ENNReal.div_ne_top (ne_top_of_le_ne_top (tsum_inv_succ_pow_ne_top (p := 3)
    (by norm_num)) (ENNReal.tsum_le_tsum fun n => ?_))
    (tailSum_ne_zero tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero k)
  rw [two_pow_mul_cubeGeometricWeight]
  exact inv_cube_mul_le k n

/-- At `x = 2` the size transform is positive at every rule. Here the law is the tail law of
`n^{−3}2^{−n}` and the charge is the unit charge. -/
theorem chargeTransform_cubeGeometricLaw_two_pos (k : ℕ) :
    0 < passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows 2 k := by
  rw [chargeTransform_cubeGeometricLaw]
  refine ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)))
    (tailSum_ne_top tsum_cubeGeometricWeight_ne_top k)
  exact ENNReal.mul_pos (pow_ne_zero _ two_ne_zero)
    (cubeGeometricWeight_ne_zero _ (by omega)) |>.trans_le' le_rfl

/-- **The size series has radius `2`**: the size transform from `R_0` is finite exactly at `x ≤ 2`.
Here the law is the tail law of `n^{−3}2^{−n}` and the charge is the unit charge. -/
theorem chargeTransform_cubeGeometricLaw_ne_top_iff (x : ℝ≥0∞) :
    passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows x 0 ≠ ⊤ ↔ x ≤ 2 := by
  have hT0 := tailSum_ne_zero tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero 0
  have hTt := tailSum_ne_top tsum_cubeGeometricWeight_ne_top 0
  refine ⟨fun h => ?_, fun hx => ?_⟩
  · by_contra hx
    push Not at hx
    refine h ?_
    rw [chargeTransform_cubeGeometricLaw, ENNReal.div_eq_top]
    refine Or.inr ⟨?_, hTt⟩
    have hr : 1 < x / 2 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
      exact hx
    rw [← tsum_pow_mul_inv_succ_cube_eq_top hr]
    refine tsum_congr fun n => ?_
    have hk := two_pow_mul_cubeGeometricWeight 0 n
    push_cast at hk
    simp only [zero_add, pow_zero, mul_one] at hk
    rw [← hk, ← mul_assoc, ← mul_pow, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      zero_add]
  · refine ne_top_of_le_ne_top (chargeTransform_cubeGeometricLaw_two_ne_top 0) ?_
    rw [chargeTransform_cubeGeometricLaw, chargeTransform_cubeGeometricLaw]
    gcongr

/-- **The size tilt at `2`** of the tail law of `n^{−3}2^{−n}`. -/
def cubeGeometricTilt : passStop.ProperLaw :=
  cubeGeometricLaw.chargeTiltLawOfNeTop passStop.unitCharge 2
    chargeTransform_cubeGeometricLaw_two_pos chargeTransform_cubeGeometricLaw_two_ne_top

theorem tsum_two_pow_mul_cubeGeometricWeight_zero :
    ∑' n : ℕ, (2 : ℝ≥0∞) ^ (n + 1) * cubeGeometricWeight (0 + n + 1) =
      ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ 3)⁻¹ :=
  tsum_congr fun n => by rw [two_pow_mul_cubeGeometricWeight]; push_cast; simp

/-- **The size law of the tilt at `2` of the tail law of `n^{−3}2^{−n}`** from `R_0` is
`n^{−3}/Σ_m m^{−3}`: the size `n + 1` has probability `(n+1)^{−3}/Σ_m (m+1)^{−3}`. -/
theorem sizeLaw_cubeGeometricTilt (n : ℕ) :
    ∑' τ : passStop.Derivation 0,
        (if τ.nodeCount = n + 1 then passStop.derivMass cubeGeometricTilt.rows τ else 0) =
      (((n : ℝ≥0∞) + 1) ^ 3)⁻¹ / ∑' m : ℕ, (((m : ℝ≥0∞) + 1) ^ 3)⁻¹ := by
  have hL0 := (chargeTransform_cubeGeometricLaw_two_pos 0).ne'
  have hLt := chargeTransform_cubeGeometricLaw_two_ne_top 0
  have hterm : ∀ τ : passStop.Derivation 0,
      (if τ.nodeCount = n + 1 then passStop.derivMass cubeGeometricTilt.rows τ else 0) =
        passStop.derivMass cubeGeometricLaw.rows τ * (if τ.nodeCount = n + 1 then
          2 ^ τ.nodeCount / passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows 2 0
          else 0) := fun τ => by
    rw [cubeGeometricTilt, ProperLaw.chargeTiltLawOfNeTop_rows,
      derivMass_chargeTiltRows _ (fun k => (chargeTransform_cubeGeometricLaw_two_pos k).ne')
        chargeTransform_cubeGeometricLaw_two_ne_top, Derivation.accumulatedCharge_unitCharge,
      ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    split_ifs <;> simp [mul_div_assoc]
  rw [tsum_congr hterm, tsum_derivMass_mul_nodeCount_cubeGeometricLaw
    (fun m => if m = n + 1 then 2 ^ m /
      passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows 2 0 else 0),
    tsum_eq_single n fun m hm => by rw [if_neg (by omega), zero_mul], if_pos rfl,
    chargeTransform_cubeGeometricLaw, tsum_two_pow_mul_cubeGeometricWeight_zero]
  have hT0 := tailSum_ne_zero tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero 0
  have hTt := tailSum_ne_top tsum_cubeGeometricWeight_ne_top 0
  have hNt := tsum_inv_succ_pow_ne_top (p := 3) (by norm_num)
  have hN0 : ∑' m : ℕ, (((m : ℝ≥0∞) + 1) ^ 3)⁻¹ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp) (ENNReal.le_tsum 0))
  have hkey := two_pow_mul_cubeGeometricWeight 0 n
  rw [div_eq_mul_inv (2 ^ (n + 1)), ENNReal.inv_div (Or.inr hNt) (Or.inr hN0)]
  calc (2 : ℝ≥0∞) ^ (n + 1) * ((∑' m, if 0 < m then cubeGeometricWeight m else 0) /
          ∑' m : ℕ, (((m : ℝ≥0∞) + 1) ^ 3)⁻¹) * (cubeGeometricWeight (0 + n + 1) /
          ∑' m, if 0 < m then cubeGeometricWeight m else 0)
      = (2 ^ (n + 1) * cubeGeometricWeight (0 + n + 1)) *
          ((∑' m, if 0 < m then cubeGeometricWeight m else 0) *
            (∑' m, if 0 < m then cubeGeometricWeight m else 0)⁻¹) *
          (∑' m : ℕ, (((m : ℝ≥0∞) + 1) ^ 3)⁻¹)⁻¹ := by
        simp only [div_eq_mul_inv]; ring
    _ = _ := by
        rw [ENNReal.mul_inv_cancel hT0 hTt, mul_one, hkey, div_eq_mul_inv]
        push_cast
        simp

theorem succ_mul_inv_cube (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * (((n : ℝ≥0∞) + 1) ^ 3)⁻¹ = (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ := by
  have h0 : (n : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have ht : (n : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
  rw [pow_succ, ENNReal.mul_inv (Or.inr ht) (Or.inr h0), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel h0 ht, mul_one]

/-- **The tilt at `2` of the tail law of `n^{−3}2^{−n}` is a safe law**: strictly positive, and of
finite expected size from every rule. -/
theorem isSafeLaw_cubeGeometricTilt : passStop.IsSafeLaw cubeGeometricTilt := by
  refine ⟨ProperLaw.isPositiveLaw_chargeTiltLawOfNeTop _ (isPositiveLaw_weightTail
    tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero) two_ne_zero _ _, fun k => ?_⟩
  have hfin : passStop.IsFinishing cubeGeometricTilt.rows :=
    isFinishing_chargeTiltRows _ (fun k => (chargeTransform_cubeGeometricLaw_two_pos k).ne')
      chargeTransform_cubeGeometricLaw_two_ne_top
  rw [← tsum_derivMass_mul_nodeCount_eq cubeGeometricTilt (congrFun hfin k)]
  have hterm : ∀ τ : passStop.Derivation k,
      passStop.derivMass cubeGeometricTilt.rows τ * τ.nodeCount =
        passStop.derivMass cubeGeometricLaw.rows τ *
          2 ^ (τ.accumulatedCharge passStop.unitCharge).toReal *
          τ.accumulatedCharge passStop.unitCharge *
          (passStop.chargeTransform passStop.unitCharge cubeGeometricLaw.rows 2 k)⁻¹ := fun τ => by
    rw [cubeGeometricTilt, ProperLaw.chargeTiltLawOfNeTop_rows,
      derivMass_chargeTiltRows _ (fun k => (chargeTransform_cubeGeometricLaw_two_pos k).ne')
        chargeTransform_cubeGeometricLaw_two_ne_top, Derivation.accumulatedCharge_unitCharge]
    simp only [div_eq_mul_inv]
    ring
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, ← div_eq_mul_inv, cubeGeometricLaw,
    tsum_derivMass_mul_pow_mul_weightTail tsum_cubeGeometricWeight_ne_top
      cubeGeometricWeight_ne_zero, ← cubeGeometricLaw]
  refine ENNReal.div_ne_top (ENNReal.div_ne_top ?_ (tailSum_ne_zero
    tsum_cubeGeometricWeight_ne_top cubeGeometricWeight_ne_zero k))
    (chargeTransform_cubeGeometricLaw_two_pos k).ne'
  refine ne_top_of_le_ne_top (tsum_inv_succ_pow_ne_top (p := 2) (by norm_num))
    (ENNReal.tsum_le_tsum fun n => ?_)
  rw [mul_comm ((2 : ℝ≥0∞) ^ (n + 1)), mul_assoc, two_pow_mul_cubeGeometricWeight,
    ← succ_mul_inv_cube]
  exact mul_le_mul_right (inv_cube_mul_le k n) _

/-! ### The weight `1/n!`: the tilt never ends -/

/-- **The weight `1/n!`** on `{1, 2, …}` (zero at `0`). -/
def factorialWeight (m : ℕ) : ℝ≥0∞ := if m = 0 then 0 else ((m.factorial : ℝ≥0∞))⁻¹

theorem factorialWeight_ne_zero : ∀ n, 0 < n → factorialWeight n ≠ 0 := fun n hn => by
  rw [factorialWeight, if_neg hn.ne', ENNReal.inv_ne_zero]
  exact ENNReal.natCast_ne_top _

theorem factorialWeight_le (m : ℕ) : factorialWeight m ≤ ((m.factorial : ℝ≥0∞))⁻¹ := by
  rw [factorialWeight]
  split_ifs
  · exact zero_le
  · exact le_rfl

theorem tsum_factorialWeight_ne_top : ∑' m, factorialWeight m ≠ ⊤ := by
  refine ne_top_of_le_ne_top (tsum_pow_mul_inv_factorial_ne_top ENNReal.one_ne_top)
    (ENNReal.tsum_le_tsum fun m => ?_)
  rw [one_pow, one_mul]
  exact factorialWeight_le m

/-- **The tail law of `1/n!`**: its size law from `R_0` is proportional to `1/n!`. -/
def factorialLaw : passStop.ProperLaw :=
  tailLaw (weightTail factorialWeight)
    (weightTail_pos tsum_factorialWeight_ne_top factorialWeight_ne_zero)
    (weightTail_antitone tsum_factorialWeight_ne_top)

/-- **The size tilt of the tail law of `1/n!` never ends**: at every `x ∈ (0, ∞)` its size transform
is positive and finite at every rule, so the size tilt at `x` exists. Here, on the pass/stop chain,
the charge is the unit charge. -/
theorem chargeTransform_factorialLaw_pos_ne_top {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ⊤) (k : ℕ) :
    0 < passStop.chargeTransform passStop.unitCharge factorialLaw.rows x k ∧
      passStop.chargeTransform passStop.unitCharge factorialLaw.rows x k ≠ ⊤ := by
  rw [factorialLaw, chargeTransform_unitCharge_weightTail tsum_factorialWeight_ne_top
    factorialWeight_ne_zero]
  refine ⟨ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)))
    (tailSum_ne_top tsum_factorialWeight_ne_top k), ENNReal.div_ne_top ?_
    (tailSum_ne_zero tsum_factorialWeight_ne_top factorialWeight_ne_zero k)⟩
  · exact ENNReal.mul_pos (pow_ne_zero _ hx0) (factorialWeight_ne_zero _ (by omega))
  · have h := tsum_pow_mul_inv_factorial_ne_top hx
    rw [tsum_eq_zero_add' ENNReal.summable] at h
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.1 h).2 (ENNReal.tsum_le_tsum fun n => ?_)
    refine mul_le_mul_right ((factorialWeight_le _).trans (ENNReal.inv_le_inv.2 ?_)) _
    exact_mod_cast Nat.factorial_le (by omega)

end TailChainWitness

end CountableSkeleton

end PricedGrammars
