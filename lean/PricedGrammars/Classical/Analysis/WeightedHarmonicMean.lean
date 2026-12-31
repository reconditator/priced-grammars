/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# The weighted harmonic mean of a family in `[0, ∞]`

For weights `w : α → [0, ∞]` and values `u : α → [0, ∞]` on an arbitrary index type, the
weighted harmonic mean `hm w u` is `(∑' a, w a / u a)⁻¹ ∈ [0, ∞]`, with the conventions of `[0, ∞]`
(`x / 0 = ∞` for `x ≠ 0`, `x / ∞ = 0` for `x ≠ ∞`, `0 / 0 = ∞ / ∞ = 0`). This module proves its
bounds, monotonicity, homogeneity, concavity in the values, continuity along monotone sequences
and the variational form (Thomson's principle): under two index-wise conditions the mean is the
infimum of the energies `∑' a, v a ^ 2 * u a / w a` over the families `v` of total mass one.

## Main definitions

* `ENNReal.weightedHarmonicMean` — `(∑' a, w a / u a)⁻¹`.

## Main results

* `ENNReal.weightedHarmonicMean_eq_top_iff_forall` — the mean is `∞` iff at every index
  `w a = 0` or `u a = ∞`. (The mean is `0` iff the series is `∞`, and `∞` iff the series is `0`:
  Mathlib's `ENNReal.inv_eq_zero` and `ENNReal.inv_eq_top` read through the definition.)
* `ENNReal.weightedHarmonicMean_le_inv_div` — `hm ≤ (w a / u a)⁻¹` at every index, with no
  hypothesis; `ENNReal.weightedHarmonicMean_le_div` — `hm ≤ u a / w a`, under
  `w a = 0 → u a ≠ 0` and `w a = ∞ → u a ≠ ∞`.
* `ENNReal.weightedHarmonicMean_mono` — antitone in the weights, monotone in the values.
* `ENNReal.weightedHarmonicMean_smul_right`, `ENNReal.weightedHarmonicMean_smul_left` —
  homogeneous of degree one in the values and of degree minus one in the weights, for scalars
  `c ≠ 0, ∞`.
* `ENNReal.weightedHarmonicMean_le_tsum_sq_mul_div` — Thomson's inequality: under the two
  index-wise conditions above at every index, `hm ≤ ∑' a, v a ^ 2 * u a / w a` whenever
  `∑' a, v a = 1`.
* `ENNReal.tsum_div_mul_weightedHarmonicMean`, `ENNReal.tsum_sq_mul_div_eq_weightedHarmonicMean`
  — the minimiser `v a = w a / u a * hm` has total mass one when `hm ≠ 0, ∞`, and energy `hm`
  when `hm ≠ ∞`.
* `ENNReal.weightedHarmonicMean_eq_iInf` — Thomson's principle: under the two index-wise
  conditions, `hm = ⨅ v, ⨅ (_ : ∑' a, v a = 1), ∑' a, v a ^ 2 * u a / w a`.
* `ENNReal.mul_weightedHarmonicMean_add_mul_le` — concavity in the values with arbitrary
  coefficients in `[0, ∞]`: `c₁ * hm w u₁ + c₂ * hm w u₂ ≤ hm w (c₁ • u₁ + c₂ • u₂)`, under the
  index-wise conditions for `u₁` and `u₂`; `ENNReal.concaveOn_weightedHarmonicMean` — the same
  as Mathlib's `ConcaveOn` on the convex set where the conditions hold.
* `ENNReal.weightedHarmonicMean_iInf` — continuity from above: along a family of values
  decreasing in a directed order, `hm w (⨅ i, u i) = ⨅ i, hm w (u i)`, with no hypothesis.
* `ENNReal.weightedHarmonicMean_iSup` — continuity from below: along an increasing sequence of
  values, `hm w (⨆ n, u n) = ⨆ n, hm w (u n)`, under `∑' a, w a / u 0 a ≠ ∞`.

## Modeling decisions

* Weights, values and the mean live in `[0, ∞]`, so the mean is defined for every pair of
  families and no summability or positivity is assumed by the definition. The weights are not
  normalised: with `∑' a, w a = 1` this is the usual weighted harmonic mean, and in general
  `hm (c • w) u = c⁻¹ * hm w u`.
* The index-wise conditions `w a = 0 → u a ≠ 0` and `w a = ∞ → u a ≠ ∞` exclude exactly the two
  indeterminate quotients `0 / 0` and `∞ / ∞`, at which `[0, ∞]` sets both `w a / u a` and
  `u a / w a` to `0`. They hold for every `u` when the weights are finite and positive.

## Scope

* Without the index-wise conditions the bound by `u a / w a` and Thomson's inequality fail: with
  one index, `w = u = 0` gives `hm = ∞` while `u / w = 0` and the energy of `v = 1` is `0`.
* Continuity from below needs a finite series at the start: with `w a = 1` on `ℕ` and
  `u n a = ∞` for `a < n`, `u n a = 1` otherwise, every `hm w (u n)` is `0` while the limit
  values are `∞` everywhere, so `hm w (⨆ n, u n) = ∞`.
* The minimiser of Thomson's principle is given only when the mean is finite and positive; at
  `hm = 0` no minimiser is named.
* Concavity is in the values only; joint properties in weights and values are not covered. It is
  stated in `[0, ∞]`; a real-valued countable form of `Finset.inv_sum_mul_inv_concave` is not
  stated here.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.
* P. G. Doyle and J. L. Snell, *Random Walks and Electric Networks*, Mathematical Association of
  America, 1984 (Thomson's principle).

## Tags

harmonic mean, Thomson's principle, concavity, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

variable {α : Type*}

/-- The **weighted harmonic mean** `(∑' a, w a / u a)⁻¹ ∈ [0, ∞]` of the values `u` with the
weights `w`, over an arbitrary index type. -/
def weightedHarmonicMean (w u : α → ℝ≥0∞) : ℝ≥0∞ := (∑' a, w a / u a)⁻¹

variable {w u : α → ℝ≥0∞}

theorem weightedHarmonicMean_def (w u : α → ℝ≥0∞) :
    weightedHarmonicMean w u = (∑' a, w a / u a)⁻¹ := rfl

/-- The weighted harmonic mean is `∞` exactly when at every index the weight is `0` or the value
is `∞`. -/
theorem weightedHarmonicMean_eq_top_iff_forall :
    weightedHarmonicMean w u = ∞ ↔ ∀ a, w a = 0 ∨ u a = ∞ := by
  rw [weightedHarmonicMean_def, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
  simp only [ENNReal.div_eq_zero_iff]

/-- **The bound by each term**: `hm ≤ (w a / u a)⁻¹` at every index, with no hypothesis. -/
theorem weightedHarmonicMean_le_inv_div (a : α) : weightedHarmonicMean w u ≤ (w a / u a)⁻¹ :=
  ENNReal.inv_le_inv.2 (ENNReal.le_tsum a)

/-- **The bound by each term**: `hm ≤ u a / w a` at an index where the quotient is not one of
the indeterminate forms `0 / 0`, `∞ / ∞`. -/
theorem weightedHarmonicMean_le_div (a : α) (h0 : w a = 0 → u a ≠ 0)
    (htop : w a = ∞ → u a ≠ ∞) : weightedHarmonicMean w u ≤ u a / w a := by
  refine (weightedHarmonicMean_le_inv_div a).trans_eq (ENNReal.inv_div ?_ ?_)
  · by_cases hw : w a = ∞
    · exact Or.inl (htop hw)
    · exact Or.inr hw
  · by_cases hw : w a = 0
    · exact Or.inl (h0 hw)
    · exact Or.inr hw

/-- **Monotonicity**: the weighted harmonic mean decreases in the weights and increases in the
values. -/
theorem weightedHarmonicMean_mono {w₁ w₂ u₁ u₂ : α → ℝ≥0∞} (hw : w₂ ≤ w₁) (hu : u₁ ≤ u₂) :
    weightedHarmonicMean w₁ u₁ ≤ weightedHarmonicMean w₂ u₂ :=
  ENNReal.inv_le_inv.2 (ENNReal.tsum_le_tsum fun a ↦ ENNReal.div_le_div (hw a) (hu a))

/-- The weighted harmonic mean is monotone in the values. -/
theorem monotone_weightedHarmonicMean (w : α → ℝ≥0∞) : Monotone (weightedHarmonicMean w) :=
  fun _ _ hu ↦ weightedHarmonicMean_mono le_rfl hu

/-- The weighted harmonic mean is antitone in the weights. -/
theorem antitone_weightedHarmonicMean_weight (u : α → ℝ≥0∞) :
    Antitone fun w ↦ weightedHarmonicMean w u :=
  fun _ _ hw ↦ weightedHarmonicMean_mono hw le_rfl

/-- **Homogeneity in the values**: scaling the values by a scalar `c ≠ 0, ∞` scales the mean by
`c`. -/
theorem weightedHarmonicMean_smul_right {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    weightedHarmonicMean w (c • u) = c * weightedHarmonicMean w u := by
  have h : ∀ a, w a / (c • u) a = c⁻¹ * (w a / u a) := fun a ↦ by
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), mul_left_comm]
  simp only [weightedHarmonicMean_def, h, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hct)) (Or.inl (ENNReal.inv_ne_top.2 hc0)),
    inv_inv]

/-- **Homogeneity in the weights**: scaling the weights by a scalar `c ≠ 0, ∞` scales the mean
by `c⁻¹`. -/
theorem weightedHarmonicMean_smul_left {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    weightedHarmonicMean (c • w) u = c⁻¹ * weightedHarmonicMean w u := by
  have h : ∀ a, (c • w) a / u a = c * (w a / u a) := fun a ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  simp only [weightedHarmonicMean_def, h, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]

/-- The tangent inequality behind Thomson's principle, at one index: for `c ≠ ∞`,
`2 * c * v ≤ v ^ 2 * u / w + c ^ 2 * (w / u)` unless `u / w` is one of the indeterminate forms
`0 / 0`, `∞ / ∞`. -/
theorem two_mul_mul_le_sq_mul_div_add {c v u w : ℝ≥0∞} (hc : c ≠ ∞) (h0 : w = 0 → u ≠ 0)
    (htop : w = ∞ → u ≠ ∞) : 2 * c * v ≤ v ^ 2 * u / w + c ^ 2 * (w / u) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [ENNReal.div_zero fun h ↦ h0 h rfl, ENNReal.mul_top (pow_ne_zero 2 hc0), add_top]
    exact le_top
  rcases eq_or_ne u ∞ with rfl | hut
  · rw [ENNReal.mul_top (pow_ne_zero 2 hv0), ENNReal.top_div_of_ne_top fun h ↦ htop h rfl,
      top_add]
    exact le_top
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ENNReal.div_zero (mul_ne_zero (pow_ne_zero 2 hv0) hu0), top_add]
    exact le_top
  rcases eq_or_ne w ∞ with rfl | hwt
  · rw [ENNReal.top_div_of_ne_top hut, ENNReal.mul_top (pow_ne_zero 2 hc0), add_top]
    exact le_top
  rcases eq_or_ne v ∞ with rfl | hvt
  · rw [ENNReal.top_pow two_ne_zero, ENNReal.top_mul hu0, ENNReal.top_div_of_ne_top hwt, top_add]
    exact le_top
  lift c to ℝ≥0 using hc
  lift v to ℝ≥0 using hvt
  lift u to ℝ≥0 using hut
  lift w to ℝ≥0 using hwt
  have hu' : (0 : ℝ) < u := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hu0))
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hw0))
  rw [← ENNReal.coe_two, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_div (by exact_mod_cast hw0),
    ← ENNReal.coe_div (by exact_mod_cast hu0), ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [← mul_div_assoc, div_add_div _ _ hw'.ne' hu'.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((v : ℝ) * u - c * w), _root_.mul_pos hu' hw']

/-- **Thomson's inequality.** Under the index-wise conditions excluding `0 / 0` and `∞ / ∞`, the
weighted harmonic mean is at most the energy `∑' a, v a ^ 2 * u a / w a` of every family `v` of
total mass one. -/
theorem weightedHarmonicMean_le_tsum_sq_mul_div (h0 : ∀ a, w a = 0 → u a ≠ 0)
    (htop : ∀ a, w a = ∞ → u a ≠ ∞) {v : α → ℝ≥0∞} (hv : ∑' a, v a = 1) :
    weightedHarmonicMean w u ≤ ∑' a, v a ^ 2 * u a / w a := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hct : c ≠ ∞ := hc.ne_top
  have hcS : c * ∑' a, w a / u a ≤ 1 := ENNReal.le_inv_iff_mul_le.1 hc.le
  have key : 2 * c * ∑' a, v a ≤ ∑' a, v a ^ 2 * u a / w a + c ^ 2 * ∑' a, w a / u a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun a ↦ two_mul_mul_le_sq_mul_div_add hct (h0 a) (htop a)
  rw [hv, mul_one, two_mul, pow_two, mul_assoc] at key
  have hcc : c * (c * ∑' a, w a / u a) ≤ c := by
    calc c * (c * ∑' a, w a / u a) ≤ c * 1 := by gcongr
      _ = c := mul_one c
  exact ENNReal.le_of_add_le_add_right hct (key.trans (by gcongr))

/-- At an index where the quotient `w / u` is finite, `(w / u) ^ 2 * u / w = w / u`. -/
theorem div_sq_mul_div_eq {w u : ℝ≥0∞} (h : w / u ≠ ∞) : (w / u) ^ 2 * u / w = w / u := by
  rcases eq_or_ne (w / u) 0 with hq | hq
  · rw [hq]
    simp
  have hw0 : w ≠ 0 := fun hw ↦ hq (by rw [hw, ENNReal.zero_div])
  have hut : u ≠ ∞ := fun hu ↦ hq (by rw [hu, ENNReal.div_top])
  have hu0 : u ≠ 0 := fun hu ↦ h (by rw [hu, ENNReal.div_zero hw0])
  have hwt : w ≠ ∞ := fun hw ↦ h (by rw [hw, ENNReal.top_div_of_ne_top hut])
  rw [pow_two, mul_assoc, mul_div_assoc, ENNReal.div_mul_cancel hu0 hut, ENNReal.div_self hw0 hwt,
    mul_one]

/-- **Thomson's minimiser has total mass one**: when the weighted harmonic mean is finite and
positive, `∑' a, w a / u a * hm w u = 1`. -/
theorem tsum_div_mul_weightedHarmonicMean (h0 : weightedHarmonicMean w u ≠ 0)
    (htop : weightedHarmonicMean w u ≠ ∞) : ∑' a, w a / u a * weightedHarmonicMean w u = 1 := by
  rw [ENNReal.tsum_mul_right, weightedHarmonicMean_def]
  exact ENNReal.mul_inv_cancel (mt ENNReal.inv_eq_top.2 htop)
    (mt ENNReal.inv_eq_zero.2 h0)

/-- **Thomson's minimiser attains the mean**: when the weighted harmonic mean is finite, the
energy of `v a = w a / u a * hm w u` is `hm w u`. -/
theorem tsum_sq_mul_div_eq_weightedHarmonicMean (htop : weightedHarmonicMean w u ≠ ∞) :
    ∑' a, (w a / u a * weightedHarmonicMean w u) ^ 2 * u a / w a = weightedHarmonicMean w u := by
  rcases eq_or_ne (weightedHarmonicMean w u) 0 with h | h
  · rw [h]
    simp
  have hS0 : ∑' a, w a / u a ≠ 0 := mt ENNReal.inv_eq_top.2 htop
  have hSt : ∑' a, w a / u a ≠ ∞ := mt ENNReal.inv_eq_zero.2 h
  have hq : ∀ a, w a / u a ≠ ∞ := fun a ↦ (ENNReal.lt_top_of_tsum_ne_top hSt a).ne
  have hterm : ∀ a, (w a / u a * weightedHarmonicMean w u) ^ 2 * u a / w a =
      weightedHarmonicMean w u ^ 2 * ((w a / u a) ^ 2 * u a / w a) := fun a ↦ by
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hterm, div_sq_mul_div_eq (hq _)]
  rw [ENNReal.tsum_mul_left, pow_two, mul_assoc]
  nth_rw 2 [weightedHarmonicMean_def]
  rw [ENNReal.inv_mul_cancel hS0 hSt, mul_one]

/-- **The infimum of the energies is at most the mean**, with no hypothesis: the infimum of
`∑' a, v a ^ 2 * u a / w a` over the families `v` of total mass one is at most the weighted harmonic
mean. -/
theorem iInf_tsum_sq_mul_div_le_weightedHarmonicMean (w u : α → ℝ≥0∞) :
    ⨅ (v : α → ℝ≥0∞) (_ : ∑' a, v a = 1), ∑' a, v a ^ 2 * u a / w a ≤
      weightedHarmonicMean w u := by
  rcases eq_or_ne (weightedHarmonicMean w u) ∞ with htop | htop
  · rw [htop]
    exact le_top
  rcases eq_or_ne (weightedHarmonicMean w u) 0 with h0 | h0
  · classical
    rw [h0]
    have hS : ∑' a, w a / u a = ∞ := ENNReal.inv_eq_zero.1 h0
    by_cases hinf : ∃ a, w a / u a = ∞
    · obtain ⟨a, ha⟩ := hinf
      have hua : u a / w a = 0 := by
        rcases ENNReal.div_eq_top.1 ha with ⟨_, hu⟩ | ⟨hw, _⟩
        · rw [hu, ENNReal.zero_div]
        · rw [hw, ENNReal.div_top]
      refine iInf₂_le_of_le (fun b ↦ if b = a then 1 else 0) (tsum_ite_eq a 1)
        (le_of_eq (ENNReal.tsum_eq_zero.2 fun b ↦ ?_))
      by_cases hb : b = a
      · subst hb
        simpa using hua
      · simp [hb]
    push Not at hinf
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hlt : (ε : ℝ≥0∞)⁻¹ < ∑' a, w a / u a := by
      rw [hS]
      exact ENNReal.inv_lt_top.2 (by exact_mod_cast hε)
    rw [ENNReal.tsum_eq_iSup_sum] at hlt
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
    set w' : α → ℝ≥0∞ := fun a ↦ if a ∈ s then w a else 0
    have hS' : ∑' a, w' a / u a = ∑ a ∈ s, w a / u a := by
      rw [tsum_eq_sum (s := s) fun a ha ↦ by simp [w', ha]]
      exact Finset.sum_congr rfl fun a ha ↦ by simp [w', ha]
    have hpos : ∑ a ∈ s, w a / u a ≠ 0 := (lt_of_le_of_lt zero_le hs).ne'
    have hfin : ∑ a ∈ s, w a / u a ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ ↦ hinf a
    have hm0 : weightedHarmonicMean w' u ≠ 0 := by
      rw [weightedHarmonicMean_def, hS']
      exact ENNReal.inv_ne_zero.2 hfin
    have hmt : weightedHarmonicMean w' u ≠ ∞ := by
      rw [weightedHarmonicMean_def, hS']
      exact ENNReal.inv_ne_top.2 hpos
    refine iInf₂_le_of_le _ (tsum_div_mul_weightedHarmonicMean hm0 hmt) ?_
    have heq : ∀ a, (w' a / u a * weightedHarmonicMean w' u) ^ 2 * u a / w a =
        (w' a / u a * weightedHarmonicMean w' u) ^ 2 * u a / w' a := fun a ↦ by
      by_cases ha : a ∈ s <;> simp [w', ha]
    rw [tsum_congr heq, tsum_sq_mul_div_eq_weightedHarmonicMean hmt, weightedHarmonicMean_def, hS']
    exact ENNReal.inv_le_iff_inv_le.1 hs.le
  · exact iInf₂_le_of_le _ (tsum_div_mul_weightedHarmonicMean h0 htop)
      (tsum_sq_mul_div_eq_weightedHarmonicMean htop).le

/-- **Thomson's principle.** Under the index-wise conditions excluding `0 / 0` and `∞ / ∞`, the
weighted harmonic mean is the least energy `∑' a, v a ^ 2 * u a / w a` over the families `v`
of total mass one. -/
theorem weightedHarmonicMean_eq_iInf (h0 : ∀ a, w a = 0 → u a ≠ 0)
    (htop : ∀ a, w a = ∞ → u a ≠ ∞) :
    weightedHarmonicMean w u =
      ⨅ (v : α → ℝ≥0∞) (_ : ∑' a, v a = 1), ∑' a, v a ^ 2 * u a / w a :=
  le_antisymm (le_iInf₂ fun _ hv ↦ weightedHarmonicMean_le_tsum_sq_mul_div h0 htop hv)
    (iInf_tsum_sq_mul_div_le_weightedHarmonicMean w u)

/-- **Concavity in the values.** Under the index-wise conditions excluding `0 / 0` and `∞ / ∞`
for both `u₁` and `u₂`, for all coefficients `c₁ c₂ ∈ [0, ∞]`,
`c₁ * hm w u₁ + c₂ * hm w u₂ ≤ hm w (c₁ • u₁ + c₂ • u₂)`. -/
theorem mul_weightedHarmonicMean_add_mul_le {u₁ u₂ : α → ℝ≥0∞}
    (h₁0 : ∀ a, w a = 0 → u₁ a ≠ 0) (h₁t : ∀ a, w a = ∞ → u₁ a ≠ ∞)
    (h₂0 : ∀ a, w a = 0 → u₂ a ≠ 0) (h₂t : ∀ a, w a = ∞ → u₂ a ≠ ∞) (c₁ c₂ : ℝ≥0∞) :
    c₁ * weightedHarmonicMean w u₁ + c₂ * weightedHarmonicMean w u₂ ≤
      weightedHarmonicMean w (c₁ • u₁ + c₂ • u₂) := by
  refine le_trans ?_ (iInf_tsum_sq_mul_div_le_weightedHarmonicMean w _)
  refine le_iInf₂ fun v hv ↦ ?_
  have hsplit : ∑' a, v a ^ 2 * (c₁ • u₁ + c₂ • u₂) a / w a =
      c₁ * ∑' a, v a ^ 2 * u₁ a / w a + c₂ * ∑' a, v a ^ 2 * u₂ a / w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    congr 1
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hsplit]
  gcongr
  · exact weightedHarmonicMean_le_tsum_sq_mul_div h₁0 h₁t hv
  · exact weightedHarmonicMean_le_tsum_sq_mul_div h₂0 h₂t hv

/-- **Concavity in the values, as `ConcaveOn`**: the weighted harmonic mean is concave over
`[0, ∞]` on the convex set of values satisfying the index-wise conditions (all values, when the
weights are finite and positive). -/
theorem concaveOn_weightedHarmonicMean (w : α → ℝ≥0∞) :
    ConcaveOn ℝ≥0∞ {u | ∀ a, (w a = 0 → u a ≠ 0) ∧ (w a = ∞ → u a ≠ ∞)}
      (weightedHarmonicMean w) := by
  refine ⟨fun u₁ hu₁ u₂ hu₂ c₁ c₂ _ _ hc a ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩,
    fun u₁ hu₁ u₂ hu₂ c₁ c₂ _ _ _ ↦ mul_weightedHarmonicMean_add_mul_le (fun a ↦ (hu₁ a).1)
      (fun a ↦ (hu₁ a).2) (fun a ↦ (hu₂ a).1) (fun a ↦ (hu₂ a).2) c₁ c₂⟩
  · have h1 := (hu₁ a).1 hw
    have h2 := (hu₂ a).1 hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq, add_eq_zero, mul_eq_zero, h1, h2,
      or_false, not_and]
    rintro rfl rfl
    simp at hc
  · have hc₁ : c₁ ≠ ∞ := ne_top_of_le_ne_top one_ne_top (hc ▸ le_self_add)
    have hc₂ : c₂ ≠ ∞ := ne_top_of_le_ne_top one_ne_top (hc ▸ le_add_self)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hc₁ ((hu₁ a).2 hw), ENNReal.mul_ne_top hc₂ ((hu₂ a).2 hw)⟩

/-- **Continuity from above.** Along values decreasing in a directed order, the weighted harmonic
mean of the infimum is the infimum of the means, with no hypothesis. -/
theorem weightedHarmonicMean_iInf {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {u : ι → α → ℝ≥0∞} (hu : Antitone u) :
    weightedHarmonicMean w (⨅ i, u i) = ⨅ i, weightedHarmonicMean w (u i) := by
  have h : ∀ a, w a / (⨅ i, u i) a = ⨆ i, w a / u i a := fun a ↦ by
    rw [iInf_apply, div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.mul_iSup]
    simp_rw [div_eq_mul_inv]
  simp only [weightedHarmonicMean_def, h]
  rw [ENNReal.tsum_iSup_of_monotone (f := fun a i ↦ w a / u i a)
    fun a _ _ hij ↦ ENNReal.div_le_div_left (hu hij a) _,
    ENNReal.inv_iSup]

/-- **Continuity from below.** Along an increasing sequence of values whose first series
`∑' a, w a / u 0 a` is finite, the weighted harmonic mean of the supremum is the supremum of the
means. The finiteness cannot be dropped (see the module's Scope). -/
theorem weightedHarmonicMean_iSup {u : ℕ → α → ℝ≥0∞} (hu : Monotone u)
    (h0 : ∑' a, w a / u 0 a ≠ ∞) :
    weightedHarmonicMean w (⨆ n, u n) = ⨆ n, weightedHarmonicMean w (u n) := by
  have hfin : ∀ a, w a / u 0 a ≠ ∞ := fun a ↦ (ENNReal.lt_top_of_tsum_ne_top h0 a).ne
  have h : ∀ a, w a / (⨆ n, u n) a = ⨅ n, w a / u n a := fun a ↦ by
    rw [iSup_apply, div_eq_mul_inv, ENNReal.inv_iSup]
    simp_rw [div_eq_mul_inv]
    refine ENNReal.mul_iInf fun hw _ ↦ ⟨0, ?_⟩
    by_contra hne
    exact hfin a (by rw [hw, div_eq_mul_inv, ENNReal.top_mul hne])
  simp only [weightedHarmonicMean_def, h]
  rw [ENNReal.tsum_iInf_of_antitone (f := fun a n ↦ w a / u n a)
    (fun a _ _ hnm ↦ ENNReal.div_le_div_left (hu hnm a) _) h0,
    ENNReal.inv_iInf]

end ENNReal
