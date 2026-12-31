/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Series of functions of weak type

A function `f` on a probability space is of weak type with the bound `B` when `r·P{r < f} ≤ B` at
every level `r`; its mean may be infinite. Truncated at one it has a mean of at most
`B·(1 + log⁺(1/B))`, so a series of such functions converges almost surely when these numbers have
a finite sum.

## Main results

* `ENNReal.lintegral_min_one_le_of_weak` — the mean of a function of weak type, truncated at one, is
  at most `B·(1 + log⁺(1/B))`.
* `ENNReal.ae_tsum_ne_top_of_weak` — a series of functions of weak type converges almost surely when
  these numbers have a finite sum.

## Modeling decisions

* The functions are measurable with values in `[0, ∞]`; the bounds are finite.
* The logarithm is `Real.posLog`, and `0·log⁺(1/0)` is `0`.

## Scope

* No independence is assumed, and the summability condition is sufficient only.

## Tags

weak type, series, almost sure convergence, truncation
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- **A function of weak type, truncated**: if `r·P{r < f} ≤ B` at every level `r`, for a measurable
`f` on a probability space, the mean of `f ∧ 1` is at most `B·(1 + log⁺(1/B))`. -/
theorem lintegral_min_one_le_of_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0}
    (hB : ∀ r : ℝ≥0∞, r * P {ω | r < f ω} ≤ B) :
    ∫⁻ ω, min (f ω) 1 ∂P ≤ ENNReal.ofReal (B * (1 + Real.posLog (B : ℝ)⁻¹)) := by
  have hg : Measurable fun ω => (min (f ω) 1).toReal := (hf.min measurable_const).ennreal_toReal
  have h1 : ∫⁻ ω, min (f ω) 1 ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < (min (f ω) 1).toReal} := by
    rw [← lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ => toReal_nonneg) hg.aemeasurable]
    exact lintegral_congr fun ω =>
      (ofReal_toReal (ne_top_of_le_ne_top one_ne_top (min_le_right _ _))).symm
  have hset : ∀ t : ℝ, 0 < t → P {ω | t < (min (f ω) 1).toReal} ≤ P {ω | ENNReal.ofReal t < f ω} :=
    fun t ht => measure_mono fun ω hω => by
      have h2 := (ofReal_lt_iff_lt_toReal ht.le
        (ne_top_of_le_ne_top one_ne_top (min_le_right (f ω) 1))).2 hω
      exact h2.trans_le (min_le_left _ _)
  have hone : ∀ t : ℝ, 1 ≤ t → P {ω | t < (min (f ω) 1).toReal} = 0 := fun t ht => by
    have : {ω | t < (min (f ω) 1).toReal} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
      have h2 : (min (f ω) 1).toReal ≤ 1 := by
        simpa using toReal_mono one_ne_top (min_le_right (f ω) 1)
      exact absurd (hω.trans_le h2) (not_lt.2 ht)
    rw [this, measure_empty]
  have hbd : ∀ t : ℝ, 0 < t → P {ω | t < (min (f ω) 1).toReal} ≤ ENNReal.ofReal (B * t⁻¹) :=
    fun t ht => by
      refine (hset t ht).trans ?_
      have h2 := hB (ENNReal.ofReal t)
      rw [ofReal_mul B.coe_nonneg, ofReal_inv_of_pos ht, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht)) (Or.inl ofReal_ne_top), mul_comm]
      simpa using h2
  rw [h1]
  rcases lt_or_ge (B : ℝ) 1 with hB1 | hB1
  · rcases eq_or_lt_of_le B.coe_nonneg with hB0 | hB0
    · -- a zero bound
      refine le_trans (le_of_eq ?_) zero_le
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => ?_, lintegral_zero]
      have h2 := hbd t ht
      rw [show ((B : ℝ≥0) : ℝ) = 0 from hB0.symm, zero_mul, ofReal_zero] at h2
      exact le_antisymm h2 zero_le
    · have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (B : ℝ) ∪ (Set.Ioc (B : ℝ) 1 ∪ Set.Ioi 1) := by
        rw [Set.Ioc_union_Ioi_eq_Ioi hB1.le, Set.Ioc_union_Ioi_eq_Ioi B.coe_nonneg]
      rw [hsplit]
      refine (lintegral_union_le _ _ _).trans ?_
      have e1 : ∫⁻ t in Set.Ioc 0 (B : ℝ), P {ω | t < (min (f ω) 1).toReal} ≤
          ENNReal.ofReal B := by
        refine (setLIntegral_mono measurable_const fun t _ => prob_le_one).trans ?_
        rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
      have e2 : ∫⁻ t in Set.Ioi (1 : ℝ), P {ω | t < (min (f ω) 1).toReal} = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht =>
          hone t (le_of_lt ht), lintegral_zero]
      have e3 : ∫⁻ t in Set.Ioc (B : ℝ) 1, P {ω | t < (min (f ω) 1).toReal} ≤
          ENNReal.ofReal (B * Real.log (B : ℝ)⁻¹) := by
        have hint : IntervalIntegrable (fun t : ℝ => (B : ℝ) * t⁻¹) volume B 1 :=
          (intervalIntegral.intervalIntegrable_inv (fun t ht => by
            rw [Set.uIcc_of_le hB1.le] at ht
            exact (hB0.trans_le ht.1).ne') continuousOn_id).const_mul _
        refine (setLIntegral_mono' measurableSet_Ioc fun t ht => hbd t (hB0.trans ht.1)).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB1.le).1 hint)
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
            mul_nonneg B.coe_nonneg (inv_nonneg.2 (hB0.trans ht.1).le))),
          ← intervalIntegral.integral_of_le hB1.le, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hB0 one_pos, one_div]
      refine (add_le_add e1 ((lintegral_union_le _ _ _).trans (add_le_add e3 e2.le))).trans ?_
      have hlog : 0 ≤ Real.log (B : ℝ)⁻¹ := Real.log_nonneg ((one_le_inv₀ hB0).2 hB1.le)
      rw [add_zero, ← ofReal_add B.coe_nonneg (mul_nonneg B.coe_nonneg hlog), Real.posLog,
        max_eq_right hlog]
      exact ofReal_le_ofReal (le_of_eq (by ring))
  · have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans ?_
    rw [setLIntegral_congr_fun (s := Set.Ioi 1) (g := fun _ => 0) measurableSet_Ioi fun t ht =>
      hone t (le_of_lt ht), lintegral_zero, add_zero]
    refine (setLIntegral_mono measurable_const fun t _ => prob_le_one).trans ?_
    rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
    refine ofReal_le_ofReal (hB1.trans (le_mul_of_one_le_right B.coe_nonneg ?_))
    exact le_add_of_nonneg_right Real.posLog_nonneg

/-- **A series of functions of weak type** converges almost surely: if `r·P{r < f j} ≤ B j` at every
level `r` and every `j`, on a probability space, and `Σ_j B j·(1 + log⁺(1/B j)) < ∞`, then `Σ_j f j`
is finite almost surely; no independence is assumed. -/
theorem ae_tsum_ne_top_of_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) {B : ℕ → ℝ≥0}
    (hB : ∀ j, ∀ r : ℝ≥0∞, r * P {ω | r < f j ω} ≤ B j)
    (hsum : Summable fun j => (B j : ℝ) * (1 + Real.posLog (B j : ℝ)⁻¹)) :
    ∀ᵐ ω ∂P, ∑' j, f j ω ≠ ⊤ := by
  have h1 : ∫⁻ ω, ∑' j, min (f j ω) 1 ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun j => ((hf j).min measurable_const).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j =>
      lintegral_min_one_le_of_weak (hf j) (hB j))
    rw [← ofReal_tsum_of_nonneg (fun j => mul_nonneg (B j).coe_nonneg
      (add_nonneg zero_le_one Real.posLog_nonneg)) hsum]
    exact ofReal_ne_top
  have h2 : ∀ᵐ ω ∂P, ∀ j, f j ω ≠ ⊤ := ae_all_iff.2 fun j => by
    rw [ae_iff]
    simp only [not_not]
    by_contra hne
    have h3 : ∀ n : ℕ, (n : ℝ≥0∞) * P {ω | f j ω = ⊤} ≤ B j := fun n =>
      (mul_le_mul_right (measure_mono fun ω hω => by
        rw [Set.mem_ofPred_eq, show f j ω = ⊤ from hω]
        exact natCast_lt_top n) _).trans (hB j n)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hne (coe_ne_top (r := B j))
    exact absurd (h3 n) (not_le.2 hn)
  filter_upwards [ae_lt_top (Measurable.tsum fun j => (hf j).min measurable_const) h1, h2]
    with ω h3 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top h3.ne).eventually_lt_const one_pos)
  have h5 : ∀ j, f j ω ≤ (if j ∈ Finset.range N then f j ω else 0) + min (f j ω) 1 := fun j => by
    by_cases hj : j < N
    · rw [if_pos (Finset.mem_range.2 hj)]
      exact le_self_add
    · rw [if_neg fun h => hj (Finset.mem_range.1 h), zero_add]
      have h6 := hN j (not_lt.1 hj)
      exact le_min le_rfl ((min_lt_iff.1 h6).resolve_right (lt_irrefl _)).le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h5)
  rw [ENNReal.tsum_add]
  refine add_ne_top.2 ⟨?_, h3.ne⟩
  rw [tsum_eq_sum (s := Finset.range N) fun j hj => if_neg hj]
  exact sum_ne_top.2 fun j hj => by
    rw [if_pos hj]
    exact h4 j

end ENNReal
