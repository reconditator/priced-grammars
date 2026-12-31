/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Pricing.FlatBaseMaxEntropy
import PricedGrammars.Pricing.SizeTargetParameter
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The size-tilted reading is closest to its table at its expected size

For a weight table `ω ≥ 0` on a grammar `G`, a start `s` and a parameter `x` strictly between
`0` and the radius of convergence `x_ω` of the size series (`Skeleton.sizeWall`), the size-tilted
reading `ℙ^ω_x` gives a derivation `τ` from `s` the mass `x^{|τ|} Π_τ ω / Z^x_s` (the masses of the
rows `Skeleton.sizeTiltRows ω x`). This module proves that, among the laws on the derivations
from `s` with the reading's expected size `n̄_ω(x)` (`Skeleton.sizeTiltExpectedSize`) that
charge only derivations of positive weight, the reading is the one closest to the table in
relative entropy, `D(R ‖ ω) = Σ_τ R(τ) ln (R(τ)/Π_τ ω)`, and the only one at that distance: the
Gibbs variational principle for the size tilt. Only `ω ≥ 0` is assumed of the table.

## Main results

* `Skeleton.hasSum_prob_sizeTiltRows_mul_log_div`: at a nonzero transform below the radius of
  convergence, `D(ℙ^ω_x ‖ ω) = n̄_ω(x) ln x − ln Z^x_s`, the series converging.
* `Skeleton.summable_prob_sizeTiltRows_mul_log_div`: below the radius of convergence the series
  `D(ℙ^ω_x ‖ ω)` is summable.
* `Skeleton.exists_gap_tableEntropy_sizeTiltRows`: for a law `μ` of expected size `n̄_ω(x)` charging
  only derivations of positive weight, `x` below the radius of convergence, the summand of
  `D(μ ‖ ω)` is a nonnegative gap, zero only where `μ` agrees with the reading, plus a summable
  series whose sum is `D(ℙ^ω_x ‖ ω)`.
* `Skeleton.sizeTiltRows_closest`: below the radius of convergence, `D(ℙ^ω_x ‖ ω)` is summable, and
  for every law `μ` of expected size `n̄_ω(x)` charging only derivations of positive weight the
  negative part of `D(μ ‖ ω)` is summable and, when `D(μ ‖ ω)` is a summable series,
  `D(ℙ^ω_x ‖ ω) ≤ D(μ ‖ ω)`.
* `Skeleton.sizeTiltRows_closest_unique`: such a `μ` with `D(μ ‖ ω)` summable and equal to
  `D(ℙ^ω_x ‖ ω)` has the reading's mass at every derivation.

## Modeling decisions

* **The table read as a measure.** `D(R ‖ ω)` is the real series of `R(τ) ln (R(τ)/Π_τ ω)`, with
  `Π_τ ω = Derivation.prob ω τ` the product of the table along `τ`; the table need not be
  normalisable (`Σ_τ Π_τ ω` may be infinite), so the series is not the `InformationTheory.klTerm`
  divergence, which adds `Σ_τ Π_τ ω − 1`. At the laws compared here its negative part is summable,
  so it has a value in `(−∞, ∞]`; a non-summable series is the value `∞`, where the comparison is
  trivial and is stated at summable series only.
* **A law** is a probability measure `μ` on the countable derivation type, read through its
  masses `μ {τ}`; "of expected size `n̄_ω(x)`" is `∫⁻ |τ| ∂μ = n̄_ω(x)` in `[0, ∞]`; "`μ ≪ ω`" is
  `μ {τ} ≠ 0 → Π_τ ω ≠ 0`. Equality with the reading is stated mass by mass, which determines a
  measure on a countable discrete type.
* **No liveness hypothesis.** A nonzero tree total is not assumed: a
  law charging only derivations of positive weight forces the transform `Z^x_s` to be nonzero;
  the reading at a zero transform has all masses `0`, and its series is then `0`.
* **Rows name a law.** The reading is named by its formula; nothing here installs a share vector
  or edits a probability.

## Scope

* The comparison is at the reading's own expected size `n̄_ω(x)`, for every `x` below the radius of
  convergence; which targets are met by some `x` is the parameter rule of
  `PricedGrammars.Pricing.SizeTargetParameter`, not this module.
* The inequality and the equality case are stated for laws whose series `D(μ ‖ ω)` is summable;
  for the others only the summability of the negative part is proved.
* The hypothesis `μ ≪ ω` is assumed: at a derivation of weight `0` the real convention gives
  `ln (μ(τ)/0) = ln 0 = 0`, so a law charging one is outside the claim.

## Tags

relative entropy, Gibbs variational principle, size tilt, maximum entropy, Boltzmann law
-/
@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The relative-entropy summand of the size-tilted reading against its table is the reading's mass
times `|τ| ln x − ln Z^x_s`, at every derivation, below the radius of convergence. Here the table
`ω` is nonnegative, the parameter `x` is positive and `Z^x_s` is the size transform from the start
`s`. -/
theorem prob_sizeTiltRows_mul_log_div_eq {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) (τ : G.Derivation s) :
    τ.prob (G.sizeTiltRows ω x) * Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω) =
      τ.prob (G.sizeTiltRows ω x) *
        (nodeCount τ * Real.log x - Real.log (sizeTransform G ω x s).toReal) := by
  have hp := prob_sizeTiltRows_of_ne_top hω hx.1 τ (sizeTransform_ne_top_of_lt_sizeWall hx.2)
  rw [hp]
  rcases (Derivation.prob_nonneg hω τ).eq_or_lt with hw | hw
  · rw [← hw]; simp
  rcases (ENNReal.toReal_nonneg (a := sizeTransform G ω x s)).eq_or_lt with hc | hc
  · rw [← hc]; simp
  have hxn : 0 < x ^ nodeCount τ := pow_pos hx.1 _
  congr 1
  rw [show x ^ nodeCount τ * τ.prob ω / (sizeTransform G ω x s).toReal / τ.prob ω =
      x ^ nodeCount τ / (sizeTransform G ω x s).toReal by field_simp,
    Real.log_div hxn.ne' hc.ne', Real.log_pow]

/-- Below the radius of convergence at a nonzero transform, the reading's masses sum to one. Here
the table `ω` is nonnegative and the parameter `x` is positive. -/
theorem hasSum_prob_sizeTiltRows {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s})
    (hZ : sizeTransform G ω x s ≠ 0) :
    HasSum (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows ω x)) 1 :=
  hasSum_of_tsum_ofReal_eq (fun τ => Derivation.prob_nonneg (G.sizeTiltRows_nonneg hω hx.1.le) τ)
    zero_le_one (by
      rw [ENNReal.ofReal_one]
      exact tsum_ofReal_prob_sizeTiltRows_of_ne_top hω hx.1
        (sizeTransform_ne_top_of_lt_sizeWall hx.2) hZ)

/-- Below the radius of convergence at a nonzero transform, the reading's size-weighted masses sum
to its expected size `n̄_ω(x)`. Here the table `ω` is nonnegative and the parameter `x` is positive.
-/
theorem hasSum_nodeCount_mul_prob_sizeTiltRows {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s})
    (hZ : sizeTransform G ω x s ≠ 0) :
    HasSum (fun τ : G.Derivation s => (nodeCount τ : ℝ) * τ.prob (G.sizeTiltRows ω x))
      (G.sizeTiltExpectedSize ω x s).toReal := by
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hx.2
  refine hasSum_of_tsum_ofReal_eq (fun τ => mul_nonneg (Nat.cast_nonneg _)
    (Derivation.prob_nonneg (G.sizeTiltRows_nonneg hω hx.1.le) τ)) ENNReal.toReal_nonneg ?_
  rw [ENNReal.ofReal_toReal (sizeTiltExpectedSize_ne_top_of_mem_belowWall hω hx),
    sizeTiltExpectedSize, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ hfin),
    ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (pow_nonneg hx.1.le _),
    ENNReal.ofReal_pow hx.1.le, ENNReal.div_eq_inv_mul]
  ring

/-- **The relative entropy of the reading against its table**: below the radius of convergence at a
nonzero transform, `Σ_τ ℙ^ω_x(τ) ln (ℙ^ω_x(τ)/Π_τ ω) = n̄_ω(x) ln x − ln Z^x_s`, the series
converging. -/
theorem hasSum_prob_sizeTiltRows_mul_log_div {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s})
    (hZ : sizeTransform G ω x s ≠ 0) :
    HasSum (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows ω x) *
        Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω))
      ((G.sizeTiltExpectedSize ω x s).toReal * Real.log x -
        Real.log (sizeTransform G ω x s).toReal) := by
  have : (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows ω x) *
        Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω)) =
      fun τ => (nodeCount τ : ℝ) * τ.prob (G.sizeTiltRows ω x) * Real.log x -
        τ.prob (G.sizeTiltRows ω x) * Real.log (sizeTransform G ω x s).toReal := by
    funext τ
    rw [prob_sizeTiltRows_mul_log_div_eq hω hx τ]
    ring
  rw [this]
  simpa using ((hasSum_nodeCount_mul_prob_sizeTiltRows hω hx hZ).mul_right (Real.log x)).sub
    ((hasSum_prob_sizeTiltRows hω hx hZ).mul_right (Real.log (sizeTransform G ω x s).toReal))

/-- **The relative entropy of the reading against its table is finite**, at every parameter below
the radius of convergence: the series `Σ_τ ℙ^ω_x(τ) ln (ℙ^ω_x(τ)/Π_τ ω)` is summable. Here the table
`ω` is nonnegative and the parameter `x` is positive. -/
theorem summable_prob_sizeTiltRows_mul_log_div {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) :
    Summable (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows ω x) *
        Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω)) := by
  by_cases hZ : sizeTransform G ω x s = 0
  · have h0 : ∀ τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) = 0 := fun τ => by
      rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ (sizeTransform_ne_top_of_lt_sizeWall hx.2), hZ]
      simp
    simp only [h0, zero_mul]
    exact summable_zero
  · exact (hasSum_prob_sizeTiltRows_mul_log_div hω hx hZ).summable

/-- **The gap to the reading.** Below the radius of convergence, for a law `μ` on the derivations
from `s` that charges only derivations of positive weight and has the reading's expected size, the
summand `μ(τ) ln (μ(τ)/Π_τ ω)` splits as `k τ + f τ`: `k ≥ 0`, vanishing only where `μ` agrees with
the reading, and `f` summing to the reading's own series `Σ_τ ℙ^ω_x(τ) ln (ℙ^ω_x(τ)/Π_τ ω)`. Here `k
τ = μ(τ) ln (μ(τ)/ℙ^ω_x(τ)) − μ(τ) + ℙ^ω_x(τ)`, the pointwise divergence from the reading. Here also
the table `ω` is nonnegative and `x` is positive. -/
theorem exists_gap_tableEntropy_sizeTiltRows {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s})
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (hsize : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = G.sizeTiltExpectedSize ω x s)
    (hac : ∀ τ : G.Derivation s, μ {τ} ≠ 0 → τ.prob ω ≠ 0) :
    ∃ k f : G.Derivation s → ℝ, (∀ τ, 0 ≤ k τ) ∧
      (∀ τ, k τ = 0 → μ {τ} = ENNReal.ofReal (τ.prob (G.sizeTiltRows ω x))) ∧
      HasSum f (∑' τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) *
        Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω)) ∧
      ∀ τ, (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω) = k τ + f τ := by
  set p : G.Derivation s → ℝ := fun τ => τ.prob (G.sizeTiltRows ω x) with hpdef
  set r : G.Derivation s → ℝ := fun τ => (μ {τ}).toReal with hrdef
  set c : ℝ := (sizeTransform G ω x s).toReal with hcdef
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hx.2
  have hr1 : HasSum r 1 := RepeatPenalty.hasSum_toReal_measure_singleton μ
  have hr0 : ∀ τ, 0 ≤ r τ := fun τ => ENNReal.toReal_nonneg
  -- a charged derivation, hence a nonzero transform
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, r τ ≠ 0 := by
    by_contra h
    push Not at h
    have : HasSum r 0 := by
      have : r = fun _ => 0 := funext h
      rw [this]; exact hasSum_zero
    exact zero_ne_one (this.unique hr1)
  have hμ₀ : μ {τ₀} ≠ 0 := fun h => hτ₀ (by simp [hrdef, h])
  have hZ : sizeTransform G ω x s ≠ 0 := fun h =>
    hac τ₀ hμ₀ (prob_eq_zero_of_sizeTransform_eq_zero hω hx.1 h τ₀)
  have hc : 0 < c := ENNReal.toReal_pos hZ hfin
  have hp1 : HasSum p 1 := hasSum_prob_sizeTiltRows hω hx hZ
  have hp0 : ∀ τ, 0 ≤ p τ := fun τ =>
    Derivation.prob_nonneg (G.sizeTiltRows_nonneg hω hx.1.le) τ
  have hpn := hasSum_nodeCount_mul_prob_sizeTiltRows hω hx hZ
  -- the size-weighted masses of `μ`
  have hrn : HasSum (fun τ => (nodeCount τ : ℝ) * r τ)
      (G.sizeTiltExpectedSize ω x s).toReal := by
    refine hasSum_of_tsum_ofReal_eq (fun τ => mul_nonneg (Nat.cast_nonneg _) (hr0 τ))
      ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal (sizeTiltExpectedSize_ne_top_of_mem_belowWall hω hx), ← hsize,
      lintegral_countable']
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hrdef,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  -- the reading is positive wherever `μ` charges
  have hpos : ∀ τ, 0 < r τ → 0 < p τ := by
    intro τ hτ
    have hμ : μ {τ} ≠ 0 := fun h => hτ.ne' (by simp [hrdef, h])
    have hw : 0 < τ.prob ω := lt_of_le_of_ne (Derivation.prob_nonneg hω τ) (hac τ hμ).symm
    simp only [hpdef]
    rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin]
    exact div_pos (mul_pos (pow_pos hx.1 _) hw) hc
  set a : ℝ := (G.sizeTiltExpectedSize ω x s).toReal * Real.log x - Real.log c with hadef
  have hreading : HasSum (fun τ => p τ * Real.log (p τ / τ.prob ω)) a :=
    hasSum_prob_sizeTiltRows_mul_log_div hω hx hZ
  refine ⟨fun τ => r τ * Real.log (r τ / p τ) - r τ + p τ,
    fun τ => r τ - p τ + ((nodeCount τ : ℝ) * r τ * Real.log x - r τ * Real.log c),
    fun τ => ?_, fun τ hk => ?_, ?_, fun τ => ?_⟩
  · dsimp only
    rcases (hr0 τ).eq_or_lt with h | h
    · rw [← h]; simpa using hp0 τ
    · exact InformationTheory.sub_add_nonneg_of_pos h (hpos τ h)
  · dsimp only at hk
    have hrp : r τ = p τ := by
      rcases (hr0 τ).eq_or_lt with h | h
      · rw [← h] at hk ⊢; simpa using hk.symm
      · exact (InformationTheory.sub_add_eq_zero_iff h (hpos τ h)).1 hk
    change μ {τ} = ENNReal.ofReal (p τ)
    rw [← hrp, hrdef, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  · rw [hreading.tsum_eq]
    have := (hr1.sub hp1).add ((hrn.mul_right (Real.log x)).sub (hr1.mul_right (Real.log c)))
    simpa [hadef] using this
  · change r τ * Real.log (r τ / τ.prob ω) = (r τ * Real.log (r τ / p τ) - r τ + p τ) +
      (r τ - p τ + ((nodeCount τ : ℝ) * r τ * Real.log x - r τ * Real.log c))
    rcases (hr0 τ).eq_or_lt with h | h
    · rw [← h]; ring
    have hpτ := hpos τ h
    have hw : 0 < τ.prob ω := by
      have hμ : μ {τ} ≠ 0 := fun h' => h.ne' (by simp [hrdef, h'])
      exact lt_of_le_of_ne (Derivation.prob_nonneg hω τ) (hac τ hμ).symm
    have hlog : Real.log (p τ) = (nodeCount τ : ℝ) * Real.log x + Real.log (τ.prob ω) -
        Real.log c := by
      simp only [hpdef]
      rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin,
        Real.log_div (mul_pos (pow_pos hx.1 _) hw).ne' hc.ne',
        Real.log_mul (pow_pos hx.1 _).ne' hw.ne', Real.log_pow]
    rw [Real.log_div h.ne' hw.ne', Real.log_div h.ne' hpτ.ne', hlog]
    ring

variable (G) in
/-- **The size-tilted reading is closest to its table at its expected size.** Below the radius of
convergence, the relative entropy `D(ℙ^ω_x ‖ ω) = Σ_τ ℙ^ω_x(τ) ln (ℙ^ω_x(τ)/Π_τ ω)` of the reading
against its table (read as a measure, normalisable or not) is a summable series; and for every law
`μ` on the derivations from `s` with the reading's expected size `n̄_ω(x)` that charges only
derivations of positive weight, the negative part of the series `D(μ ‖ ω)` is summable and, when
`D(μ ‖ ω)` is a summable series, `D(ℙ^ω_x ‖ ω) ≤ D(μ ‖ ω)`. -/
theorem sizeTiltRows_closest (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) :
    ∀ x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s},
      Summable (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows ω x) *
        Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω)) ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = G.sizeTiltExpectedSize ω x s →
        (∀ τ : G.Derivation s, μ {τ} ≠ 0 → τ.prob ω ≠ 0) →
        Summable (fun τ : G.Derivation s =>
          min ((μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω)) 0) ∧
        (Summable (fun τ : G.Derivation s =>
            (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω)) →
          ∑' τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) *
              Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω) ≤
            ∑' τ : G.Derivation s, (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω)) := by
  intro x hx
  refine ⟨summable_prob_sizeTiltRows_mul_log_div hω hx, fun μ _ hsize hac => ?_⟩
  obtain ⟨k, f, hk0, -, hf, heq⟩ := exists_gap_tableEntropy_sizeTiltRows hω hx μ hsize hac
  refine ⟨Summable.of_norm_bounded hf.summable.norm fun τ => ?_, fun hs => ?_⟩
  · rw [heq τ, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (k τ + f τ) 0 with h | h
    · rw [min_eq_left h, abs_of_nonpos h]
      linarith [hk0 τ, neg_abs_le (f τ)]
    · rw [min_eq_right h, abs_zero]
      exact abs_nonneg _
  · have hk : HasSum k (∑' τ : G.Derivation s,
        (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω) -
        ∑' τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) *
          Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω)) := by
      have hkf : k = fun τ => (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω) - f τ :=
        funext fun τ => by rw [heq τ]; ring
      rw [hkf]
      exact hs.hasSum.sub hf
    linarith [hk.nonneg hk0]

variable (G) in
/-- **Equality only at the reading.** Below the radius of convergence, a law `μ` on the derivations
from `s` with the reading's expected size `n̄_ω(x)`, charging only derivations of positive weight,
whose relative entropy `D(μ ‖ ω)` against the table is a summable series equal to `D(ℙ^ω_x ‖ ω)`,
has the reading's mass at every derivation. -/
theorem sizeTiltRows_closest_unique (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) :
    ∀ x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s},
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = G.sizeTiltExpectedSize ω x s →
        (∀ τ : G.Derivation s, μ {τ} ≠ 0 → τ.prob ω ≠ 0) →
        Summable (fun τ : G.Derivation s =>
          (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω)) →
        ∑' τ : G.Derivation s, (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω) =
          ∑' τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) *
            Real.log (τ.prob (G.sizeTiltRows ω x) / τ.prob ω) →
        ∀ τ : G.Derivation s, μ {τ} = ENNReal.ofReal (τ.prob (G.sizeTiltRows ω x)) := by
  intro x hx μ _ hsize hac hs hEq
  obtain ⟨k, f, hk0, hkeq, hf, heq⟩ := exists_gap_tableEntropy_sizeTiltRows hω hx μ hsize hac
  have hk : HasSum k 0 := by
    have hkf : k = fun τ => (μ {τ}).toReal * Real.log ((μ {τ}).toReal / τ.prob ω) - f τ :=
      funext fun τ => by rw [heq τ]; ring
    have h := hs.hasSum.sub hf
    rw [hEq, sub_self] at h
    rwa [hkf]
  have hzero := (hasSum_zero_iff_of_nonneg hk0).1 hk
  exact fun τ => hkeq τ (congrFun hzero τ)

end Skeleton

end PricedGrammars
