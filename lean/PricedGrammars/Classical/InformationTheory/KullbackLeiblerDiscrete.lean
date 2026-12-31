/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The Kullback–Leibler divergence of two discrete measures

Two measures carried by the same countable family of distinct points `x i` of a space with
measurable singletons, `μ = Σ_i a_i • δ_{x_i}` and `ν = Σ_i b_i • δ_{x_i}` with finite total
masses, have the Kullback–Leibler divergence (Mathlib's `InformationTheory.klDiv`)
`Σ_i b_i · klFun (a_i / b_i)` when every point of zero `ν`-mass has zero `μ`-mass, and `∞`
otherwise. On finitely many points with real masses `p_i ≥ 0`, `q_i > 0` this is the textbook sum
`Σ_i p_i log (p_i / q_i) + Σ_i q_i − Σ_i p_i`, the relative entropy `Σ_i p_i log (p_i / q_i)`
when both are probability vectors.

## Main results

* `InformationTheory.klDiv_sum_smul_dirac` — the countable formula
  `klDiv μ ν = Σ' i, b_i · ofReal (klFun (a_i / b_i).toReal)` under absolute continuity.
* `MeasureTheory.Measure.sum_smul_dirac_absolutelyContinuous_iff` — `μ ≪ ν` exactly when
  `b_i = 0 → a_i = 0` for every `i` (distinct points); otherwise `klDiv μ ν = ∞`
  (`InformationTheory.klDiv_of_not_ac`).
* `InformationTheory.klDiv_finsetSum_ofReal_smul_dirac` — the finite real form
  `Σ_i p_i log (p_i / q_i) + Σ_i q_i − Σ_i p_i` for masses `p ≥ 0`, `q > 0`.
* `MeasureTheory.Measure.prod_finsetSum_ofReal_smul_dirac`,
  `MeasureTheory.Measure.map_finsetSum_smul_dirac`,
  `MeasureTheory.Measure.finsetSum_smul_dirac_apply_singleton`,
  `MeasureTheory.Measure.smul_finsetSum_ofReal_smul_dirac_add`,
  `MeasureTheory.integral_finsetSum_ofReal_smul_dirac` — the product, the image, the mass of one
  point, a nonnegative combination and the integral of measures carried by finitely many points.

## Modeling decisions

* **Masses.** The countable statement indexes the points by a `Countable` type and takes masses
  in `ℝ≥0∞` with finite totals (both measures
  finite, as the alternative formulas for `klDiv` require) and `a_i / b_i` read in `ℝ≥0∞`, where
  `x / 0 = ∞`; the factor `b_i = 0` kills those terms. The finite statements take real masses
  read through `ENNReal.ofReal`, as finite sums `Σ_i c_i • δ_{x_i}` over a `Fintype`.
* **Distinct points.** The divergence formula, the absolute-continuity criterion and the mass of
  one point need `Function.Injective x`; a repeated point would have to be regrouped first.
  The product, the image, the combination and the integral need no distinctness.
* **The integral with real masses.** `MeasureTheory.integral_finsetSum_ofReal_smul_dirac` reads the
  masses `c_i ≥ 0` through `ENNReal.ofReal` and returns `Σ_i c_i · f (x_i)` for every real `f`,
  with no integrability hypothesis; it sits beside Mathlib's `MeasureTheory.integral_sum_dirac`.

## Scope

Only measures carried by one countable family of points are treated; a general finite measure on
a countable space must first be written as such a sum (`MeasureTheory.Measure.sum_smul_dirac`).
The countable formula is stated in `ℝ≥0∞`; no real-valued series form under a summability
hypothesis is given. The finite real form needs every reference mass strictly positive.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.3
  (relative entropy of discrete laws, with the conventions `0 log (0/q) = 0`, `p log (p/0) = ∞`).

## Tags

Kullback–Leibler divergence, relative entropy, Dirac mass, discrete measure, Radon–Nikodym
derivative
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι α : Type*} [MeasurableSpace α]

/-- Two measures carried by the same distinct points: `Σ a_i • δ_{x_i} ≪ Σ b_i • δ_{x_i}` exactly
when every point of zero mass under the second has zero mass under the first. -/
theorem sum_smul_dirac_absolutelyContinuous_iff [MeasurableSingletonClass α] {x : ι → α}
    (hx : Function.Injective x) {a b : ι → ℝ≥0∞} :
    (Measure.sum fun i => a i • dirac (x i)) ≪ Measure.sum (fun i => b i • dirac (x i)) ↔
      ∀ i, b i = 0 → a i = 0 := by
  have happ : ∀ (c : ι → ℝ≥0∞) i, (Measure.sum fun j => c j • dirac (x j)) {x i} = c i := by
    intro c i
    rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single i]
    · simp
    · intro j hji
      simp [hx.ne hji]
  constructor
  · intro h i hb
    have := h (show (Measure.sum fun j => b j • dirac (x j)) {x i} = 0 by rw [happ, hb])
    rwa [happ] at this
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [Measure.sum_apply _ hs] at hs0 ⊢
    rw [ENNReal.tsum_eq_zero] at hs0 ⊢
    intro i
    have h0 := hs0 i
    simp only [Measure.smul_apply, dirac_apply' _ hs, smul_eq_mul] at h0 ⊢
    rcases mul_eq_zero.1 h0 with hb | hs'
    · rw [h i hb, zero_mul]
    · rw [hs', mul_zero]

end MeasureTheory.Measure

namespace InformationTheory

variable {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The Kullback–Leibler divergence of two measures on the same countable set of points.** If
the distinct points `x i` carry the masses `a i` and `b i`, with finite totals, and every point of
zero `b`-mass has zero `a`-mass, then
`klDiv (Σ a_i • δ_{x_i}) (Σ b_i • δ_{x_i}) = Σ' i, b_i · klFun (a_i / b_i)`. -/
theorem klDiv_sum_smul_dirac [Countable ι] {x : ι → α} (hx : Function.Injective x) {a b : ι → ℝ≥0∞}
    (ha : ∑' i, a i ≠ ∞) (hb : ∑' i, b i ≠ ∞) (hab : ∀ i, b i = 0 → a i = 0) :
    klDiv (Measure.sum fun i => a i • Measure.dirac (x i))
        (Measure.sum fun i => b i • Measure.dirac (x i)) =
      ∑' i, b i * ENNReal.ofReal (klFun (a i / b i).toReal) := by
  classical
  set μ : Measure α := Measure.sum fun i => a i • Measure.dirac (x i) with hμ
  set ν : Measure α := Measure.sum fun i => b i • Measure.dirac (x i) with hν
  have hfin : ∀ c : ι → ℝ≥0∞, ∑' i, c i ≠ ∞ →
      IsFiniteMeasure (Measure.sum fun i => c i • Measure.dirac (x i)) := fun c hc =>
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; simpa [lt_top_iff_ne_top] using hc⟩
  have := hfin a ha
  have := hfin b hb
  have hbtop : ∀ i, b i ≠ ∞ := fun i => ENNReal.ne_top_of_tsum_ne_top hb i
  -- the density `a_i / b_i` at `x_i`
  set f : α → ℝ≥0∞ := fun y => ∑' i, Set.indicator {x i} (fun _ => a i / b i) y with hf_def
  have hf : Measurable f := by
    simp_rw [hf_def, ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun i _ =>
      measurable_const.indicator (MeasurableSet.singleton _)
  have hfx : ∀ i, f (x i) = a i / b i := by
    intro i
    change ∑' j, Set.indicator {x j} (fun _ => a j / b j) (x i) = _
    rw [tsum_eq_single i]
    · simp
    · intro j hji
      simp [Set.indicator, hx.ne hji.symm]
  have hμν : μ = ν.withDensity f := by
    rw [hν, withDensity_sum, hμ]
    congr 1
    funext i
    rw [withDensity_smul_measure, dirac_withDensity, hfx, smul_smul]
    congr 1
    by_cases hb0 : b i = 0
    · rw [hab i hb0, hb0, zero_mul]
    · exact (ENNReal.mul_div_cancel hb0 (hbtop i)).symm
  have hac : μ ≪ ν := hμν ▸ withDensity_absolutelyContinuous ν f
  have hrn : μ.rnDeriv ν =ᵐ[ν] f := hμν ▸ Measure.rnDeriv_withDensity ν hf
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    lintegral_congr_ae (hrn.mono fun y hy => by rw [hy]), hν, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, lintegral_dirac, hfx, smul_eq_mul]

/-- **The finite real form.** If the distinct points `x i` (finitely many) carry the masses
`p i ≥ 0` and `q i > 0`, the divergence of `Σ p_i • δ_{x_i}` from `Σ q_i • δ_{x_i}` is
`Σ_i p_i log (p_i / q_i) + Σ_i q_i − Σ_i p_i`. -/
theorem klDiv_finsetSum_ofReal_smul_dirac [Fintype ι] {x : ι → α} (hx : Function.Injective x)
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    klDiv (∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i))
        (∑ i, ENNReal.ofReal (q i) • Measure.dirac (x i)) =
      ENNReal.ofReal (∑ i, p i * Real.log (p i / q i) + ∑ i, q i - ∑ i, p i) := by
  rw [← Measure.sum_fintype, ← Measure.sum_fintype,
    klDiv_sum_smul_dirac hx (by simp [tsum_fintype])
      (by simp [tsum_fintype])
      (fun i h => absurd h (by simpa using hq i)), tsum_fintype]
  have hterm : ∀ i, ENNReal.ofReal (q i) *
      ENNReal.ofReal (klFun (ENNReal.ofReal (p i) / ENNReal.ofReal (q i)).toReal) =
      ENNReal.ofReal (p i * Real.log (p i / q i) + q i - p i) := by
    intro i
    rw [← ENNReal.ofReal_div_of_pos (hq i), ENNReal.toReal_ofReal (div_nonneg (hp i) (hq i).le),
      ← ENNReal.ofReal_mul (hq i).le, klFun_apply]
    congr 1
    have := (hq i).ne'
    field_simp
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ p i * Real.log (p i / q i) + q i - p i := fun i _ => by
    have h := klFun_nonneg (div_nonneg (hp i) (hq i).le)
    rw [klFun_apply] at h
    have h2 := mul_nonneg (hq i).le h
    have e : q i * (p i / q i * Real.log (p i / q i) + 1 - p i / q i) =
        p i * Real.log (p i / q i) + q i - p i := by
      have := (hq i).ne'
      field_simp
    linarith
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

end InformationTheory

namespace MeasureTheory.Measure

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- **The product of two measures on finitely many points** puts the product of the masses on
each pair of points. -/
theorem prod_finsetSum_ofReal_smul_dirac {κ β : Type*} [Fintype κ] [MeasurableSpace β]
    (x : ι → α) (y : κ → β) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (b : κ → ℝ) :
    (∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)).prod
        (∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k)) =
      ∑ ik : ι × κ, ENNReal.ofReal (a ik.1 * b ik.2) • Measure.dirac (x ik.1, y ik.2) := by
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun ik _ => ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul,
    ENNReal.ofReal_mul (ha ik.1)]

/-- **The image of a measure on finitely many points** carries each mass to the image point. -/
theorem map_finsetSum_smul_dirac {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (x : ι → α) (c : ι → ℝ≥0∞) :
    (∑ i, c i • Measure.dirac (x i)).map f = ∑ i, c i • Measure.dirac (f (x i)) := by
  rw [Measure.map_finset_sum' hf.aemeasurable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul, Measure.map_dirac' hf]

/-- **The mass of one point** of a measure on finitely many distinct points is its own mass. -/
theorem finsetSum_smul_dirac_apply_singleton [MeasurableSingletonClass α] {x : ι → α}
    (hx : Function.Injective x) (c : ι → ℝ≥0∞) (i : ι) :
    (∑ j, c j • Measure.dirac (x j)) {x i} = c i := by
  classical
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]
  · intro j _ hji
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem
      (fun h => hji (hx (Set.mem_singleton_iff.mp h))), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A nonnegative combination of two measures carried by the same finitely many points is carried
by those points, with the combined masses. -/
theorem smul_finsetSum_ofReal_smul_dirac_add (y : ι → α) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ENNReal.ofReal c • ∑ i, ENNReal.ofReal (a i) • Measure.dirac (y i) +
        ENNReal.ofReal d • ∑ i, ENNReal.ofReal (b i) • Measure.dirac (y i) =
      ∑ i, ENNReal.ofReal (c * a i + d * b i) • Measure.dirac (y i) := by
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_add (mul_nonneg hc (ha i)) (mul_nonneg hd (hb i))]

end MeasureTheory.Measure

namespace MeasureTheory

/-- The integral of a real function against a nonnegative combination of finitely many Dirac
masses, with real masses `c_i ≥ 0`, is `Σ_i c_i · f (x_i)`. -/
theorem integral_finsetSum_ofReal_smul_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : ι → α) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (f : α → ℝ) :
    ∫ a, f a ∂(∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) = ∑ i, c i * f (x i) := by
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i), smul_eq_mul]

end MeasureTheory
