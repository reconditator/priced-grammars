/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.WeightedHarmonicMean
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The range of a weighted harmonic mean over strictly positive probability weights

Let `u` be a family of positive finite numbers on a countable nonempty index type. As the weights
`q` range over the strictly positive probability vectors, the weighted harmonic mean
`(∑' i, q i / u i)⁻¹` takes a value `t ∈ (0, ∞)` exactly when `t` lies strictly between `⨅ i, u i`
and `⨆ i, u i`, or `u` is constantly `t`. On an infinite index set the infimum and the supremum need
not be attained, and a positive finite endpoint is never a value unless `u` is constant.

## Main results

* `ENNReal.exists_weightedHarmonicMean_eq_iff` — for `u` positive and finite at every index and
  `t ∈ (0, ∞)`: some strictly positive finite weights of total mass one give the weighted harmonic
  mean `t` iff `⨅ i, u i < t < ⨆ i, u i`, or `u i = t` at every index.

## Modeling decisions

* Weights, values and the mean are read in `[0, ∞]` through `ENNReal.weightedHarmonicMean`; the
  interval is stated with the infimum and supremum in `[0, ∞]` (the supremum may be `∞`).
* "Strictly positive" weights are positive and finite at every index.

## Scope

* Weights that may vanish (the closed faces) are not treated: with zero weights allowed, an
  attained endpoint is also a value.

## Tags

weighted harmonic mean, range, probability vector, countable index
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

variable {ι : Type*}

/-- Some strictly positive finite weights on a countable nonempty index type have finite total
mass and give a finite weighted sum of the reciprocals of a positive family. -/
theorem exists_pos_tsum_le_one_tsum_div_le_one [Countable ι] {u : ι → ℝ≥0∞}
    (hu0 : ∀ i, 0 < u i) :
    ∃ v : ι → ℝ≥0∞, (∀ i, 0 < v i ∧ v i ≠ ⊤) ∧ ∑' i, v i ≤ 1 ∧ ∑' i, v i / u i ≤ 1 := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hsum : ∑' i, (2⁻¹ : ℝ≥0∞) ^ (e i + 1) ≤ 1 :=
    hgeom ▸ ENNReal.tsum_comp_le_tsum_of_injective he (fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1))
  refine ⟨fun i => (2⁻¹ : ℝ≥0∞) ^ (e i + 1) * min 1 (u i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ENNReal.mul_pos (ENNReal.pow_pos (by norm_num) _).ne'
      (lt_min one_pos (hu0 i)).ne'
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
  · refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hsum
    exact mul_le_of_le_one_right' (min_le_left _ _)
  · refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hsum
    rw [mul_div_assoc]
    refine mul_le_of_le_one_right' ?_
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)

/-- Let `v ≤ w` at every index, with `v j < w j` and `q j` positive and finite at one index `j`,
and `∑' i, q i / w i` finite. Then `∑' i, q i / w i < ∑' i, q i / v i`. -/
private theorem tsum_div_lt_tsum_div {q v w : ι → ℝ≥0∞} {j : ι} (hq0 : q j ≠ 0) (hqt : q j ≠ ⊤)
    (hle : ∀ i, v i ≤ w i) (hlt : v j < w j) (hfin : ∑' i, q i / w i ≠ ⊤) :
    ∑' i, q i / w i < ∑' i, q i / v i :=
  ENNReal.tsum_lt_tsum (i := j) hfin (fun i => ENNReal.div_le_div_left (hle i) _)
    (ENNReal.div_lt_div_left hq0 hqt hlt)

/-- For reals `0 ≤ B < r < A` and `U, W ∈ [0, 1]` there are `ε > 0` and `α, β ≥ 0` with
`ε U + α + β = 1` and `ε W + α A + β B = r`. -/
private theorem exists_pos_mul_add_two_point {A B r U W : ℝ} (hB0 : 0 ≤ B) (hrB : B < r)
    (hAr : r < A) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    ∃ ε α β : ℝ, 0 < ε ∧ 0 ≤ α ∧ 0 ≤ β ∧ ε * U + α + β = 1 ∧ ε * W + α * A + β * B = r := by
  have hA0 : 0 < A := by linarith
  set ε := min (r - B) ((A - r) / A) / 2 with hεdef
  have hε0 : 0 < ε := by
    have : 0 < min (r - B) ((A - r) / A) :=
      lt_min (by linarith) (div_pos (by linarith) hA0)
    positivity
  have hε1 : ε ≤ (r - B) / 2 := by
    have := min_le_left (r - B) ((A - r) / A); rw [hεdef]; linarith
  have hε2 : ε ≤ (A - r) / A / 2 := by
    have := min_le_right (r - B) ((A - r) / A); rw [hεdef]; linarith
  set s := 1 - ε * U with hs
  set z := r - ε * W with hz
  set α := (z - s * B) / (A - B) with hαdef
  set β := (s * A - z) / (A - B) with hβdef
  have hAB : 0 < A - B := by linarith
  have hα : 0 ≤ α := by
    refine div_nonneg ?_ hAB.le
    have h1 : ε * W ≤ ε := mul_le_of_le_one_right hε0.le hW1
    have h2 : s * B ≤ B := by
      have : 0 ≤ ε * U := mul_nonneg hε0.le hU0
      nlinarith
    linarith
  have hβ : 0 ≤ β := by
    refine div_nonneg ?_ hAB.le
    have h1 : ε * U ≤ ε := mul_le_of_le_one_right hε0.le hU1
    have h2 : ε * A ≤ (A - r) / 2 := by
      have : ε * A ≤ (A - r) / A / 2 * A := mul_le_mul_of_nonneg_right hε2 hA0.le
      rwa [show (A - r) / A / 2 * A = (A - r) / 2 by field_simp] at this
    have h3 : 0 ≤ ε * W := mul_nonneg hε0.le hW0
    nlinarith
  have hsum1 : α + β = s := by
    simp only [α, β]; field_simp; ring
  have hsum2 : α * A + β * B = z := by
    simp only [α, β]; field_simp; ring
  exact ⟨ε, α, β, hε0, hα, hβ, by linarith, by linarith⟩

/-- **The range of the weighted harmonic mean over strictly positive probability weights.** For a
family `u` of positive finite numbers on a countable nonempty index type and `t ∈ (0, ∞)`, some
weights, positive and finite at every index and of total mass one, give the weighted harmonic mean
`t` iff `t` lies strictly between `⨅ i, u i` and `⨆ i, u i`, or `u` is constantly `t`. -/
theorem exists_weightedHarmonicMean_eq_iff [Countable ι] [Nonempty ι] {u : ι → ℝ≥0∞}
    (hu0 : ∀ i, 0 < u i) (hut : ∀ i, u i ≠ ⊤) {t : ℝ≥0∞} (ht0 : 0 < t) (htt : t ≠ ⊤) :
    (∃ q : ι → ℝ≥0∞, (∀ i, 0 < q i ∧ q i ≠ ⊤) ∧ ∑' i, q i = 1 ∧
        weightedHarmonicMean q u = t) ↔
      (⨅ i, u i < t ∧ t < ⨆ i, u i) ∨ ∀ i, u i = t := by
  classical
  have hinv : ∀ q : ι → ℝ≥0∞, weightedHarmonicMean q u = t ↔ ∑' i, q i / u i = t⁻¹ := by
    intro q
    rw [weightedHarmonicMean_def]
    constructor
    · intro h; rw [← h, inv_inv]
    · intro h; rw [h, inv_inv]
  simp_rw [hinv]
  constructor
  · rintro ⟨q, hq, hq1, hqt⟩
    by_cases hall : ∀ i, u i = t
    · exact Or.inr hall
    left
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hsumt : ∑' i, q i / t = t⁻¹ := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, hq1, one_mul]
    constructor
    · rw [iInf_lt_iff]
      by_contra hlo
      push Not at hlo
      have hlt : t < u j := lt_of_le_of_ne (hlo j) (Ne.symm hj)
      have : ∑' i, q i / u i < ∑' i, q i / t :=
        tsum_div_lt_tsum_div (v := fun _ => t) (hq j).1.ne' (hq j).2 hlo hlt
          (by rw [hqt]; exact ENNReal.inv_ne_top.mpr ht0.ne')
      rw [hqt, hsumt] at this
      exact lt_irrefl _ this
    · rw [lt_iSup_iff]
      by_contra hhi
      push Not at hhi
      have hlt : u j < t := lt_of_le_of_ne (hhi j) hj
      have : ∑' i, q i / t < ∑' i, q i / u i :=
        tsum_div_lt_tsum_div (w := fun _ => t) (hq j).1.ne' (hq j).2 hhi hlt
          (by rw [hsumt]; exact ENNReal.inv_ne_top.mpr ht0.ne')
      rw [hqt, hsumt] at this
      exact lt_irrefl _ this
  · obtain ⟨v, hv, hv1, hvu⟩ := exists_pos_tsum_le_one_tsum_div_le_one hu0
    have hV0 : ∑' i, v i ≠ 0 := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ((hv i).1.trans_le (ENNReal.le_tsum i)).ne'
    have hVt : ∑' i, v i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv1
    rintro (⟨hlo, hhi⟩ | hall)
    · rw [iInf_lt_iff] at hlo
      rw [lt_iSup_iff] at hhi
      obtain ⟨lo, hlo⟩ := hlo
      obtain ⟨hi, hhi⟩ := hhi
      -- real data
      set a := (u lo).toReal
      set b := (u hi).toReal
      set r := t⁻¹.toReal
      set U := (∑' i, v i).toReal
      set W := (∑' i, v i / u i).toReal
      have ha0 : 0 < a := ENNReal.toReal_pos (hu0 lo).ne' (hut lo)
      have hb0 : 0 < b := ENNReal.toReal_pos (hu0 hi).ne' (hut hi)
      have hr0 : 0 < r := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htt)
        (ENNReal.inv_ne_top.mpr ht0.ne')
      have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
      have hU1 : U ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hv1)
      have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
      have hW1 : W ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hvu)
      have hat : a < t.toReal := (ENNReal.toReal_lt_toReal (hut lo) htt).mpr hlo
      have htb : t.toReal < b := (ENNReal.toReal_lt_toReal htt (hut hi)).mpr hhi
      have hrt : r = 1 / t.toReal := by simp only [r, ENNReal.toReal_inv, one_div]
      have ht0r : 0 < t.toReal := ENNReal.toReal_pos ht0.ne' htt
      set A := 1 / a
      set B := 1 / b
      have hAr : r < A := by
        rw [hrt]; exact one_div_lt_one_div_of_lt ha0 hat
      have hrB : B < r := by
        rw [hrt]; exact one_div_lt_one_div_of_lt ht0r htb
      have hB0 : 0 < B := one_div_pos.mpr hb0
      obtain ⟨ε, α, β, hε0, hα, hβ, hsum1, hsum2⟩ :=
        exists_pos_mul_add_two_point hB0.le hrB hAr hU0 hU1 hW0 hW1
      refine ⟨fun i => ENNReal.ofReal ε * v i + (if i = lo then ENNReal.ofReal α else 0) +
        (if i = hi then ENNReal.ofReal β else 0), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
      · exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε0).ne' (hv i).1.ne').trans_le
          (le_self_add.trans le_self_add)
      · refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top (hv i).2, ?_⟩, ?_⟩ <;> split_ifs <;> simp
      · rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq, tsum_ite_eq]
        rw [← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_mul hε0.le,
          ← ENNReal.ofReal_add (mul_nonneg hε0.le hU0) hα, ← ENNReal.ofReal_add
            (add_nonneg (mul_nonneg hε0.le hU0) hα) hβ]
        rw [show ε * U + α + β = 1 by linarith [hsum1], ENNReal.ofReal_one]
      · have hsplit : ∀ i, (ENNReal.ofReal ε * v i + (if i = lo then ENNReal.ofReal α else 0) +
            (if i = hi then ENNReal.ofReal β else 0)) / u i =
            ENNReal.ofReal ε * (v i / u i) + (if i = lo then ENNReal.ofReal α / u lo else 0) +
              (if i = hi then ENNReal.ofReal β / u hi else 0) := by
          intro i
          rw [ENNReal.add_div, ENNReal.add_div, mul_div_assoc]
          congr 2
          · split_ifs with h
            · rw [h]
            · exact ENNReal.zero_div
          · split_ifs with h
            · rw [h]
            · exact ENNReal.zero_div
        simp_rw [hsplit]
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq, tsum_ite_eq]
        have hWt : ∑' i, v i / u i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hvu
        rw [← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_toReal (hut lo),
          ← ENNReal.ofReal_toReal (hut hi), ← ENNReal.ofReal_mul hε0.le,
          ← ENNReal.ofReal_div_of_pos ha0, ← ENNReal.ofReal_div_of_pos hb0,
          ← ENNReal.ofReal_add (mul_nonneg hε0.le hW0) (div_nonneg hα ha0.le),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hε0.le hW0) (div_nonneg hα ha0.le))
            (div_nonneg hβ hb0.le)]
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr ht0.ne')]
        congr 1
        have e1 : α / a = α * A := by simp only [A]; field_simp
        have e2 : β / b = β * B := by simp only [B]; field_simp
        rw [e1, e2]
        linarith [hsum2]
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨fun i => v i / ∑' j, v j, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
      · exact ENNReal.div_pos (hv i).1.ne' hVt
      · exact ENNReal.div_ne_top (hv i).2 hV0
      · simp_rw [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_inv_cancel hV0 hVt
      · simp_rw [hall, div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hV0 hVt,
          one_mul]

end ENNReal
