/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.ImportanceIdentity

/-!
# Chain rules along a map, with the conditional laws on the fibers

Let `μ` be a law on a countable set with measurable points and `f` any map out of it; its target
carries no structure. Each fiber `f⁻¹{b}` carries the mass `μ(f⁻¹{b})` and the conditional law
`μ(· | f⁻¹{b})`. This module splits the surprise of a point and the entropy of `μ` along `f`, and
characterises the equality cases of the entropy comparison and of data processing in terms of the
conditional laws on the fibers.

## Main results

* `InformationTheory.neg_log_measure_singleton_eq` — for a finite measure and a point of positive
  mass, `−ln μ{a} = −ln μ(f⁻¹{f a}) − ln μ({a} | f⁻¹{f a})`.
* `InformationTheory.tsum_mul_tsum_negMulLog_cond` — for a finite measure, the fiber-weighted
  entropy of the conditional laws is `Σ_a μ{a}·(−ln(μ{a}/μ(f⁻¹{f a})))`.
* `InformationTheory.tsum_negMulLog_eq_preimage_add_cond` — for a probability law, the entropy of
  `μ` is the entropy of the fiber masses plus the fiber-weighted entropy of the conditional laws,
  an identity in `[0, ∞]`.
* `InformationTheory.measure_preimage_eq_singleton_iff` — a point of a finite measure carries its
  whole fiber exactly when no other point of the fiber is charged.
* `InformationTheory.tsum_mul_tsum_negMulLog_cond_eq_zero_iff` — for a probability law, the
  fiber-weighted conditional entropy vanishes exactly when `f` is injective on the support.
* `InformationTheory.klTerm_tsum_eq_discDiv_iff` — the equality case of the log-sum inequality:
  for two tables of finite totals and finite divergence, the integrand at the totals equals the
  divergence exactly when the tables are proportional.
* `InformationTheory.discDiv_preimage_eq_iff_cond_eq` — for two finite measures with finite
  relative entropy, the divergence of the fiber masses equals the relative entropy exactly when
  the conditional laws agree on every fiber the first measure charges.

## Modeling decisions

* The image of `μ` under `f` is read through its point masses `b ↦ μ(f⁻¹{b})`; no measurable
  space, countability or measurable points are asked of the target, so `f` may land in any type
  (for instance words over an arbitrary alphabet).
* Entropies are Shannon sums `Σ ENNReal.ofReal (negMulLog ·)` in `[0, ∞]`; divergences are
  `InformationTheory.discDiv` of point-mass tables, and `InformationTheory.discreteRelEntropy` for
  measures.
* The conditional law is Mathlib's `ProbabilityTheory.cond`; on a fiber of mass `0` it is the zero
  measure, and every statement weighs it by the fiber mass or restricts to charged fibers.

## Scope

* The domain is countable with measurable points. The entropy statements ask a probability law;
  the per-point split and the regrouping ask a finite measure.
* The equality case of data processing is stated under finite relative entropy only; the case of
  infinite relative entropy is not claimed.
* The chain rule for the divergence itself (the relative entropy as the divergence of the fiber
  masses plus the fiber-weighted divergence of the conditional laws) is not stated; only its
  equality case is.

## Tags

entropy, chain rule, conditional law, data processing, log-sum inequality, fiber
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] {β : Type*}

/-- **The surprise of a point splits along a map.** Here `μ` is a finite measure and the point has
positive mass. -/
theorem neg_log_measure_singleton_eq (f : α → β) (μ : Measure α) [IsFiniteMeasure μ] {a : α}
    (ha : 0 < μ {a}) :
    -Real.log (μ {a}).toReal =
      -Real.log (μ (f ⁻¹' {f a})).toReal - Real.log ((μ[|f ⁻¹' {f a}]) {a}).toReal := by
  have hmem : a ∈ f ⁻¹' {f a} := rfl
  have hle : μ {a} ≤ μ (f ⁻¹' {f a}) := measure_mono (Set.singleton_subset_iff.2 hmem)
  have hx : 0 < (μ {a}).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top μ _)
  have hy : 0 < (μ (f ⁻¹' {f a})).toReal :=
    ENNReal.toReal_pos (ha.trans_le hle).ne' (measure_ne_top μ _)
  rw [cond_singleton_of_mem μ hmem, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Real.log_mul (inv_pos.2 hy).ne' hx.ne', Real.log_inv]
  ring

/-- **The fiber-weighted conditional entropy, regrouped by points.** For a finite measure `μ` on
a countable set and any map `f`, the fiber masses times the entropies of the conditional laws on
the fibers add up to `Σ_a μ{a}·(−ln(μ{a} / μ(f⁻¹{f a})))`. -/
theorem tsum_mul_tsum_negMulLog_cond (f : α → β) (μ : Measure α) [IsFiniteMeasure μ] :
    ∑' b, μ (f ⁻¹' {b}) * ∑' a, ENNReal.ofReal ((μ[|f ⁻¹' {b}]) {a}).toReal.negMulLog =
      ∑' a, μ {a} * ENNReal.ofReal (-Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal)) := by
  classical
  have hb : ∀ b, μ (f ⁻¹' {b}) * ∑' a, ENNReal.ofReal ((μ[|f ⁻¹' {b}]) {a}).toReal.negMulLog =
      ∑' a, if b = f a then
        μ {a} * ENNReal.ofReal (-Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal)) else 0 := by
    intro b
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    by_cases hab : b = f a
    · subst hab
      rw [if_pos rfl, cond_singleton_of_mem μ (show a ∈ f ⁻¹' {f a} from rfl)]
      by_cases hq : μ (f ⁻¹' {f a}) = 0
      · have h0 : μ {a} = 0 :=
          nonpos_iff_eq_zero.1 ((measure_mono (μ := μ)
            (Set.singleton_subset_iff.2 (show a ∈ f ⁻¹' {f a} from rfl))).trans hq.le)
        rw [hq, h0, zero_mul, zero_mul]
      · have hqt : μ (f ⁻¹' {f a}) ≠ ∞ := measure_ne_top μ _
        have hy : 0 < (μ (f ⁻¹' {f a})).toReal := ENNReal.toReal_pos hq hqt
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← ENNReal.ofReal_toReal hqt,
          ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_toReal (measure_ne_top μ {a}),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal hy.le,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.negMulLog, inv_mul_eq_div]
        congr 1
        field_simp
    · rw [if_neg hab, cond_singleton_of_not_mem μ (show a ∉ f ⁻¹' {b} from fun h => hab h.symm)]
      simp
  rw [tsum_congr hb, ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_ite_eq (f a) _

/-- **The chain rule for the entropy of a countable law along any map.** For a probability law
`μ` on a countable set and any map `f` (no structure on its target), the entropy of `μ` is the
entropy of its fiber masses `b ↦ μ(f⁻¹{b})` plus the fiber-weighted entropy of the conditional laws
`μ(· | f⁻¹{b})`, an identity in `[0, ∞]`. -/
theorem tsum_negMulLog_eq_preimage_add_cond (f : α → β) (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑' a, ENNReal.ofReal (μ {a}).toReal.negMulLog =
      ∑' b, ENNReal.ofReal (μ (f ⁻¹' {b})).toReal.negMulLog +
        ∑' b, μ (f ⁻¹' {b}) * ∑' a, ENNReal.ofReal ((μ[|f ⁻¹' {b}]) {a}).toReal.negMulLog := by
  have hone : ∀ b, (μ (f ⁻¹' {b})).toReal ≤ 1 := fun b => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := f ⁻¹' {b}))
  have hterm : ∀ a, ENNReal.ofReal (Real.negMulLog (μ {a}).toReal) =
      μ {a} * ENNReal.ofReal (-Real.log (μ (f ⁻¹' {f a})).toReal) +
        μ {a} * ENNReal.ofReal (-Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal)) := by
    intro a
    by_cases hx : μ {a} = 0
    · simp [hx]
    have hx0 : 0 < (μ {a}).toReal := ENNReal.toReal_pos hx (measure_ne_top μ _)
    have hxy : (μ {a}).toReal ≤ (μ (f ⁻¹' {f a})).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (μ := μ) (Set.singleton_subset_iff.2 (show a ∈ f ⁻¹' {f a} from rfl)))
    have hy0 : 0 < (μ (f ⁻¹' {f a})).toReal := hx0.trans_le hxy
    have hA : 0 ≤ -Real.log (μ (f ⁻¹' {f a})).toReal :=
      neg_nonneg.2 (Real.log_nonpos hy0.le (hone _))
    have hB : 0 ≤ -Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal) :=
      neg_nonneg.2 (Real.log_nonpos (div_nonneg hx0.le hy0.le) (div_le_one_of_le₀ hxy hy0.le))
    have hsplit : Real.negMulLog (μ {a}).toReal =
        (μ {a}).toReal * -Real.log (μ (f ⁻¹' {f a})).toReal +
          (μ {a}).toReal * -Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal) := by
      rw [Real.negMulLog, Real.log_div hx0.ne' hy0.ne']
      ring
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg hx0.le hA) (mul_nonneg hx0.le hB),
      ENNReal.ofReal_mul hx0.le, ENNReal.ofReal_mul hx0.le,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [tsum_congr hterm, ENNReal.tsum_add, tsum_mul_tsum_negMulLog_cond]
  congr 1
  rw [← tsum_coverSum_mul (fun a => μ {a}) f
    (fun b => ENNReal.ofReal (-Real.log (μ (f ⁻¹' {b})).toReal))]
  refine tsum_congr fun b => ?_
  rw [← measure_preimage_singleton_eq_coverSum, Real.negMulLog, neg_mul, ← mul_neg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **A point carries its whole fiber exactly when no other point of the fiber is charged.** Here
the measure is finite. -/
theorem measure_preimage_eq_singleton_iff (f : α → β) (μ : Measure α) [IsFiniteMeasure μ]
    {a : α} :
    μ (f ⁻¹' {f a}) = μ {a} ↔ ∀ a', f a' = f a → 0 < μ {a'} → a' = a := by
  classical
  rw [measure_preimage_singleton_eq_coverSum, coverSum]
  constructor
  · intro h a' ha' hpos
    by_contra hne
    have hpair : μ {a} + μ {a'} ≤ ∑' x : {x // f x = f a}, μ {x.1} := by
      have h2 := ENNReal.sum_le_tsum (f := fun x : {x // f x = f a} => μ {x.1})
        ({⟨a, rfl⟩, ⟨a', ha'⟩} : Finset {x // f x = f a})
      rwa [Finset.sum_pair (fun h => hne (congrArg Subtype.val h).symm)] at h2
    rw [h] at hpair
    have := ENNReal.le_of_add_le_add_left (measure_ne_top μ {a}) (hpair.trans_eq (add_zero _).symm)
    exact hpos.ne' (nonpos_iff_eq_zero.1 this)
  · intro h
    refine tsum_eq_single (⟨a, rfl⟩ : {x // f x = f a}) fun x hx => ?_
    by_contra hpos
    exact hx (Subtype.ext (h x.1 x.2 (pos_iff_ne_zero.2 hpos)))

/-- **The fiber-weighted conditional entropy vanishes exactly when the map is injective on the
support.** For a probability law `μ` on a countable set and any map `f`, the fiber masses times the
entropies of the conditional laws add up to zero exactly when `f` is injective on `{a | 0 < μ{a}}`.
-/
theorem tsum_mul_tsum_negMulLog_cond_eq_zero_iff (f : α → β) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ∑' b, μ (f ⁻¹' {b}) * ∑' a, ENNReal.ofReal ((μ[|f ⁻¹' {b}]) {a}).toReal.negMulLog = 0 ↔
      Set.InjOn f {a | 0 < μ {a}} := by
  rw [tsum_mul_tsum_negMulLog_cond, ENNReal.tsum_eq_zero]
  have hpt : ∀ a, μ {a} * ENNReal.ofReal
      (-Real.log ((μ {a}).toReal / (μ (f ⁻¹' {f a})).toReal)) = 0 ↔
        (0 < μ {a} → μ (f ⁻¹' {f a}) = μ {a}) := by
    intro a
    rw [mul_eq_zero, ENNReal.ofReal_eq_zero, neg_nonpos]
    by_cases hx : μ {a} = 0
    · simp [hx]
    have hxpos : 0 < μ {a} := pos_iff_ne_zero.2 hx
    have hle : μ {a} ≤ μ (f ⁻¹' {f a}) :=
      measure_mono (Set.singleton_subset_iff.2 (show a ∈ f ⁻¹' {f a} from rfl))
    have hx0 : 0 < (μ {a}).toReal := ENNReal.toReal_pos hx (measure_ne_top μ _)
    have hxy : (μ {a}).toReal ≤ (μ (f ⁻¹' {f a})).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle
    have hy0 : 0 < (μ (f ⁻¹' {f a})).toReal := hx0.trans_le hxy
    simp only [hx, false_or, hxpos, forall_const]
    rw [Real.log_nonneg_iff (div_pos hx0 hy0), one_le_div hy0]
    constructor
    · intro h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (le_antisymm h hxy)
    · intro h
      rw [h]
  simp_rw [hpt]
  constructor
  · intro h a ha a' ha' hfa
    exact ((measure_preimage_eq_singleton_iff f μ).1 (h a ha) a' hfa.symm ha').symm
  · intro h a ha
    exact (measure_preimage_eq_singleton_iff f μ).2 fun a' hfa ha' => h ha' ha hfa

/-- **The equality case of the log-sum inequality.** For two tables `x`, `y` of finite totals
`X`, `Y` and finite divergence, the integrand at the totals equals the divergence exactly when the
tables are proportional, `x i · Y = y i · X` at every point. -/
theorem klTerm_tsum_eq_discDiv_iff {ι : Type*} (x y : ι → ℝ≥0∞) (hx : ∑' i, x i ≠ ∞)
    (hy : ∑' i, y i ≠ ∞) (hd : discDiv x y ≠ ∞) :
    klTerm (∑' i, x i).toReal (∑' i, y i).toReal = discDiv x y ↔
      ∀ i, x i * ∑' j, y j = y i * ∑' j, x j := by
  set X := ∑' i, x i with hXdef
  set Y := ∑' i, y i with hYdef
  have hxt : ∀ i, x i ≠ ∞ := fun i => ne_top_of_le_ne_top hx (ENNReal.le_tsum i)
  have hyt : ∀ i, y i ≠ ∞ := fun i => ne_top_of_le_ne_top hy (ENNReal.le_tsum i)
  have hpos : ∀ i, 0 < (x i).toReal → 0 < (y i).toReal := by
    intro i hxi
    by_contra hyi
    exact hd (top_le_iff.1 ((klTerm_of_pos_of_nonpos hxi (not_lt.1 hyi)).symm.trans_le
      (klTerm_le_discDiv x y i)))
  -- the integrand in closed form wherever the divergence is finite
  have hkl : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (0 < a → 0 < b) →
      klTerm a b = ENNReal.ofReal (a * Real.log (a / b) - a + b) ∧
        0 ≤ a * Real.log (a / b) - a + b := by
    intro a b ha hb hab
    rcases ha.eq_or_lt with h | h
    · subst h
      simp [klTerm_of_nonpos le_rfl, hb]
    · exact ⟨klTerm_eq_ofReal ha (hab h), klReal_nonneg ha (hab h)⟩
  by_cases hX : X = 0
  · have hx0 : ∀ i, x i = 0 := ENNReal.tsum_eq_zero.1 hX
    have hL : klTerm X.toReal Y.toReal = Y := by
      rw [hX, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl, ENNReal.ofReal_toReal hy]
    have hR : discDiv x y = Y := by
      rw [discDiv, hYdef]
      refine tsum_congr fun i => ?_
      rw [hx0 i, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl, ENNReal.ofReal_toReal (hyt i)]
    rw [hL, hR, hX]
    simp [hx0]
  have hXr : 0 < X.toReal := ENNReal.toReal_pos hX hx
  by_cases hY : Y = 0
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      exact hX (ENNReal.tsum_eq_zero.2 fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    have := hpos i (ENNReal.toReal_pos hi (hxt i))
    rw [ENNReal.tsum_eq_zero.1 hY i, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this
  have hYr : 0 < Y.toReal := ENNReal.toReal_pos hY hy
  set xr : ι → ℝ := fun i => (x i).toReal with hxr
  set yr : ι → ℝ := fun i => (y i).toReal with hyr
  set k : ι → ℝ := fun i => xr i * Real.log (xr i / yr i) - xr i + yr i with hk
  set k' : ι → ℝ := fun i => xr i / X.toReal * Real.log (xr i / X.toReal / (yr i / Y.toReal)) -
    xr i / X.toReal + yr i / Y.toReal with hk'
  have hkk : ∀ i, klTerm (xr i) (yr i) = ENNReal.ofReal (k i) ∧ 0 ≤ k i := fun i =>
    hkl _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hpos i)
  have hkk' : ∀ i, klTerm (xr i / X.toReal) (yr i / Y.toReal) = ENNReal.ofReal (k' i) ∧
      0 ≤ k' i := fun i =>
    hkl _ _ (div_nonneg ENNReal.toReal_nonneg hXr.le) (div_nonneg ENNReal.toReal_nonneg hYr.le)
      fun h => div_pos (hpos i ((div_pos_iff_of_pos_right hXr).1 h)) hYr
  have hsplit : ∀ i, k i = X.toReal * k' i + xr i * Real.log (X.toReal / Y.toReal) + yr i -
      X.toReal / Y.toReal * yr i := by
    intro i
    rcases (show 0 ≤ xr i from ENNReal.toReal_nonneg).eq_or_lt with h | h
    · simp only [hk, hk', ← h]
      field_simp
      ring
    · have hyi := hpos i h
      simp only [hk, hk']
      rw [Real.log_div (div_pos h hXr).ne' (div_pos hyi hYr).ne', Real.log_div h.ne' hXr.ne',
        Real.log_div hyi.ne' hYr.ne', Real.log_div h.ne' hyi.ne', Real.log_div hXr.ne' hYr.ne']
      field_simp
      ring
  have hdk : discDiv x y = ∑' i, ENNReal.ofReal (k i) :=
    tsum_congr fun i => (hkk i).1
  have hks : Summable k := by
    have h := ENNReal.summable_toReal (hdk ▸ hd)
    exact h.congr fun i => ENNReal.toReal_ofReal (hkk i).2
  have hxs : Summable xr := ENNReal.summable_toReal hx
  have hys : Summable yr := ENNReal.summable_toReal hy
  have hXs : ∑' i, xr i = X.toReal := (ENNReal.tsum_toReal_eq hxt).symm
  have hYs : ∑' i, yr i = Y.toReal := (ENNReal.tsum_toReal_eq hyt).symm
  have hks' : Summable k' := by
    have h := ((hks.sub (hxs.mul_right (Real.log (X.toReal / Y.toReal)))).sub hys).add
      (hys.mul_left (X.toReal / Y.toReal))
    refine (h.div_const X.toReal).congr fun i => ?_
    rw [hsplit i]
    field_simp
    ring
  have hsum : ∑' i, k i = X.toReal * ∑' i, k' i +
      (X.toReal * Real.log (X.toReal / X.toReal / (Y.toReal / Y.toReal)) * 0 +
        (X.toReal * Real.log (X.toReal / Y.toReal) - X.toReal + Y.toReal)) := by
    rw [tsum_congr hsplit, ((hks'.mul_left X.toReal).add (hxs.mul_right _)).add hys |>.tsum_sub
      (hys.mul_left _), ((hks'.mul_left X.toReal).add (hxs.mul_right _)).tsum_add hys,
      (hks'.mul_left X.toReal).tsum_add (hxs.mul_right _), tsum_mul_left, tsum_mul_right,
      tsum_mul_left, hXs, hYs]
    field_simp
    ring
  have hk0 : 0 ≤ ∑' i, k' i := tsum_nonneg fun i => (hkk' i).2
  have hlog0 : 0 ≤ X.toReal * Real.log (X.toReal / Y.toReal) - X.toReal + Y.toReal :=
    klReal_nonneg hXr.le hYr
  rw [hdk, ← ENNReal.ofReal_tsum_of_nonneg (fun i => (hkk i).2) hks, hsum, mul_zero, zero_add,
    klTerm_eq_ofReal hXr.le hYr, ENNReal.ofReal_eq_ofReal_iff hlog0
      (add_nonneg (mul_nonneg hXr.le hk0) hlog0)]
  have hiff : (X.toReal * Real.log (X.toReal / Y.toReal) - X.toReal + Y.toReal =
      X.toReal * ∑' i, k' i + (X.toReal * Real.log (X.toReal / Y.toReal) - X.toReal + Y.toReal))
      ↔ ∀ i, k' i = 0 := by
    rw [eq_comm, add_eq_right, mul_eq_zero, or_iff_right hXr.ne']
    constructor
    · intro h i
      exact congrFun ((hasSum_zero_iff_of_nonneg fun i => (hkk' i).2).1 (h ▸ hks'.hasSum)) i
    · intro h
      exact (tsum_congr h).trans tsum_zero
  rw [hiff]
  refine forall_congr' fun i => ?_
  have h1 : k' i = 0 ↔ xr i / X.toReal = yr i / Y.toReal := by
    rw [← klTerm_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hXr.le)
      (div_nonneg ENNReal.toReal_nonneg hYr.le), (hkk' i).1, ENNReal.ofReal_eq_zero]
    exact ⟨fun h => h.le, fun h => le_antisymm h (hkk' i).2⟩
  rw [h1, div_eq_div_iff hXr.ne' hYr.ne', ← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (hxt i) hy) (ENNReal.mul_ne_top (hyt i) hx), ENNReal.toReal_mul,
    ENNReal.toReal_mul]

/-- **The equality case of data processing along any map.** For two finite measures `μ`, `ν` on a
countable set with finite relative entropy and any map `f` (no structure on its target), the
divergence of the fiber masses equals the relative entropy exactly when the conditional laws on
every fiber charged by `μ` agree. -/
theorem discDiv_preimage_eq_iff_cond_eq (f : α → β) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : discreteRelEntropy μ ν ≠ ∞) :
    discDiv (fun b => μ (f ⁻¹' {b})) (fun b => ν (f ⁻¹' {b})) = discreteRelEntropy μ ν ↔
      ∀ b, 0 < μ (f ⁻¹' {b}) → μ[|f ⁻¹' {b}] = ν[|f ⁻¹' {b}] := by
  set m : α → ℝ≥0∞ := fun a => μ {a} with hm
  set n : α → ℝ≥0∞ := fun a => ν {a} with hn
  set S : β → ℝ≥0∞ := fun b => ∑' a : {x // f x = b}, klTerm (m a).toReal (n a).toReal with hS
  have hsig : discreteRelEntropy μ ν = ∑' b, S b := by
    rw [discreteRelEntropy_eq, discDiv, ← ENNReal.tsum_sigma'
      (fun p : (b : β) × {x // f x = b} => klTerm (m p.2).toReal (n p.2).toReal)]
    exact (Equiv.tsum_eq (Equiv.sigmaFiberEquiv f) fun a => klTerm (m a).toReal (n a).toReal).symm
  have hSt : ∀ b, S b ≠ ∞ := fun b =>
    ne_top_of_le_ne_top (hsig ▸ h) (ENNReal.le_tsum (f := S) b)
  have hMt : ∀ b, ∑' a : {x // f x = b}, m a ≠ ∞ := fun b => by
    rw [← coverSum, ← measure_preimage_singleton_eq_coverSum]
    exact measure_ne_top μ _
  have hNt : ∀ b, ∑' a : {x // f x = b}, n a ≠ ∞ := fun b => by
    rw [← coverSum, ← measure_preimage_singleton_eq_coverSum]
    exact measure_ne_top ν _
  have hK : ∀ b, klTerm (μ (f ⁻¹' {b})).toReal (ν (f ⁻¹' {b})).toReal ≤ S b := fun b => by
    rw [measure_preimage_singleton_eq_coverSum, measure_preimage_singleton_eq_coverSum]
    exact klTerm_tsum_le (fun a : {x // f x = b} => m a) (fun a => n a) (hMt b) (hNt b)
  have hsum : ∀ {K T : β → ℝ≥0∞}, (∀ b, K b ≤ T b) → ∑' b, T b ≠ ∞ →
      (∑' b, K b = ∑' b, T b ↔ ∀ b, K b = T b) := by
    intro K T hle hT
    refine ⟨fun hKT b => ?_, fun hKT => tsum_congr hKT⟩
    have hKf : ∑' b, K b ≠ ∞ := ne_top_of_le_ne_top hT (ENNReal.tsum_le_tsum hle)
    have hsplit : ∑' b, T b = ∑' b, K b + ∑' b, (T b - K b) := by
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun b => (add_tsub_cancel_of_le (hle b)).symm
    have h0 : ∑' b, (T b - K b) = 0 := by
      rw [← hKT] at hsplit
      exact ((ENNReal.add_right_inj hKf).1 (hsplit.symm.trans (add_zero _).symm))
    exact le_antisymm (hle b) (tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 h0 b))
  rw [hsig, discDiv, hsum hK (hsig ▸ h)]
  refine forall_congr' fun b => ?_
  have hO : MeasurableSet (f ⁻¹' {b}) := (Set.to_countable _).measurableSet
  have hMeq : μ (f ⁻¹' {b}) = ∑' a : {x // f x = b}, m a := by
    rw [measure_preimage_singleton_eq_coverSum]; rfl
  have hNeq : ν (f ⁻¹' {b}) = ∑' a : {x // f x = b}, n a := by
    rw [measure_preimage_singleton_eq_coverSum]; rfl
  change klTerm (μ (f ⁻¹' {b})).toReal (ν (f ⁻¹' {b})).toReal =
      discDiv (fun a : {x // f x = b} => m a) (fun a => n a) ↔ _
  rw [hMeq, hNeq, klTerm_tsum_eq_discDiv_iff (fun a : {x // f x = b} => m a) (fun a => n a)
    (hMt b) (hNt b) (hSt b), ← hMeq, ← hNeq]
  -- a charged fiber is charged by `ν` too, the divergence being finite
  have hN0 : μ (f ⁻¹' {b}) ≠ 0 → ν (f ⁻¹' {b}) ≠ 0 := by
    intro hM hN
    obtain ⟨a, ha⟩ : ∃ a : {x // f x = b}, m a ≠ 0 := by
      by_contra hc
      exact hM (hMeq.trans (ENNReal.tsum_eq_zero.2 fun a => not_not.1 fun ha => hc ⟨a, ha⟩))
    have hna : n a = 0 := ENNReal.tsum_eq_zero.1 (hNeq ▸ hN) a
    have hk := ENNReal.le_tsum (f := fun a : {x // f x = b} => klTerm (m a).toReal (n a).toReal) a
    rw [hna, ENNReal.toReal_zero, klTerm_of_pos_of_nonpos
      (ENNReal.toReal_pos ha (measure_ne_top μ _)) le_rfl, top_le_iff] at hk
    exact hSt b hk
  constructor
  · intro hprop hM
    have hNz := hN0 hM.ne'
    rw [Measure.ext_iff_singleton]
    intro x
    by_cases hx : f x = b
    · have hxm : x ∈ f ⁻¹' {b} := hx
      rw [cond_singleton_of_mem μ hxm, cond_singleton_of_mem ν hxm, mul_comm, ← div_eq_mul_inv,
        mul_comm, ← div_eq_mul_inv, ENNReal.div_eq_div_iff hNz (measure_ne_top ν _) hM.ne'
          (measure_ne_top μ _)]
      have := hprop ⟨x, hx⟩
      simp only [hm, hn] at this
      rw [mul_comm, this, mul_comm]
    · have hxm : x ∉ f ⁻¹' {b} := hx
      rw [cond_singleton_of_not_mem μ hxm, cond_singleton_of_not_mem ν hxm]
  · intro hc a
    simp only [hm, hn]
    by_cases hM : μ (f ⁻¹' {b}) = 0
    · have : μ {a.1} = 0 := nonpos_iff_eq_zero.1
        (hM ▸ measure_mono (Set.singleton_subset_iff.2 a.2))
      rw [hM, this, zero_mul, mul_zero]
    · have hNz := hN0 hM
      have hxm : a.1 ∈ f ⁻¹' {b} := a.2
      have he := congrArg (fun P : Measure α => P {a.1}) (hc (pos_iff_ne_zero.2 hM))
      simp only [cond_singleton_of_mem μ hxm, cond_singleton_of_mem ν hxm] at he
      rw [mul_comm, ← div_eq_mul_inv, mul_comm (ν (f ⁻¹' {b}))⁻¹, ← div_eq_mul_inv,
        ENNReal.div_eq_div_iff hNz (measure_ne_top ν _) hM (measure_ne_top μ _)] at he
      rw [mul_comm, he, mul_comm]

end InformationTheory
