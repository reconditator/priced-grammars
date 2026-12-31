/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Two limit theorems for series in `[0, ∞]` and the square of a truncated difference

Four facts about numbers in `[0, ∞]`. A series whose terms converge along any filter, the terms
eventually below their limits at every index at once, converges to the series of the limits, the
value `∞` allowed: the lower bound is lower semicontinuity of the series (finite partial sums), the
upper bound is the domination by the limit. A series bounded term by term by a second one that
converges, terms and sum, to a finite sum converges to the sum of its limits. And for finite `a`,
`b`, the truncated differences `a − b` and `b − a` (one of which is zero) give the polarisation
identity `a² + b² = (a − b)² + (b − a)² + 2ab`. Finally a scaled ratio squares as
`(w/u·h)²·v/w = h²·(w/u²)·v` when `w ≠ 0, ∞`.

## Main results

* `ENNReal.tendsto_tsum_of_le_of_tendsto` — if `u i a → U a` along a filter at every index and
  eventually `u i a ≤ U a` at every index, then `Σ_a u i a → Σ_a U a`; no finiteness hypothesis.
* `ENNReal.tendsto_tsum_of_le_of_tendsto_tsum` — dominated convergence with a moving bound: if
  `f n i ≤ g n i`, both converge at every index and `Σ_i g n i` converges to the finite sum of the
  limits, then `Σ_i f n i` converges to the sum of its limits.
* `ENNReal.sq_add_sq_eq_tsub_sq_add_tsub_sq_add` — `a² + b² = ((a − b)² + (b − a)²) + 2ab` for
  finite `a`, `b`, with truncated subtraction.
* `ENNReal.div_mul_sq_mul_div_eq` — `(w/u·h)²·v/w = h²·(w/u²)·v` for `w ≠ 0, ∞`.

## Modeling decisions

* The squared distance of two finite numbers of `[0, ∞]` is written `(a − b)² + (b − a)²` with the
  truncated subtraction of `[0, ∞]`; one of the two terms vanishes and the other is `|a − b|²`.
* The first limit theorem is the monotone-convergence pattern without monotonicity: only the bound
  by the limit is used, so the series of the limits may be `∞`.

## Scope

* The first limit theorem needs the bound `u i a ≤ U a`; without it only the lower bound (lower
  semicontinuity) holds, which is not stated separately. The second is for sequences indexed by `ℕ`.
* The polarisation identity is stated for finite `a`, `b` only.

## Tags

ENNReal, series, tsum, limit, monotone convergence, polarisation
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Filter Topology

namespace ENNReal

/-- **Limits through a series bounded by its termwise limit**: if every term `u i a` tends to
`U a` along a filter and eventually `u i a ≤ U a` at every index, then `Σ_a u i a → Σ_a U a`. -/
theorem tendsto_tsum_of_le_of_tendsto {α ι : Type*} {l : Filter ι}
    {u : ι → α → ℝ≥0∞} {U : α → ℝ≥0∞} (hle : ∀ᶠ i in l, ∀ a, u i a ≤ U a)
    (hlim : ∀ a, Tendsto (fun i => u i a) l (𝓝 (U a))) :
    Tendsto (fun i => ∑' a, u i a) l (𝓝 (∑' a, U a)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [ENNReal.tsum_eq_iSup_sum] at hb
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hb
    have hfin := tendsto_finsetSum s fun a _ => hlim a
    filter_upwards [(tendsto_order.1 hfin).1 b hs] with i hi
    exact hi.trans_le (ENNReal.sum_le_tsum s)
  · filter_upwards [hle] with i hi
    exact (ENNReal.tsum_le_tsum hi).trans_lt hb

/-- **Dominated convergence of series with a moving bound**, in `[0, ∞]`: when `f n i ≤ g n i`,
both converge at every `i`, and `Σ_i g n i` converges to the finite sum of the limits, `Σ_i f n i`
converges to the sum of its limits. -/
theorem tendsto_tsum_of_le_of_tendsto_tsum {ι : Type*} {f g : ℕ → ι → ℝ≥0∞} {f' g' : ι → ℝ≥0∞}
    (hfin : ∑' i, g' i ≠ ⊤) (hle : ∀ n i, f n i ≤ g n i)
    (hg : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (g' i)))
    (hsum : Tendsto (fun n => ∑' i, g n i) atTop (𝓝 (∑' i, g' i)))
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (f' i))) :
    Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, f' i)) := by
  have hf'g : ∀ i, f' i ≤ g' i := fun i =>
    le_of_tendsto_of_tendsto' (hf i) (hg i) fun n => hle n i
  have hmin : Tendsto (fun n => ∑' i, min (f n i) (g' i)) atTop (𝓝 (∑' i, f' i)) := by
    refine tendsto_tsum_of_dominated_convergence hfin
      (Eventually.of_forall fun n i => min_le_right _ _) fun i => ?_
    have := (hf i).min (tendsto_const_nhds (x := g' i))
    rwa [min_eq_left (hf'g i)] at this
  have hexc : Tendsto (fun n => ∑' i, (g n i - g' i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_tsum_tsub_add_tsub_of_le_liminf hfin hsum fun i => (hg i).liminf_eq.ge)
      (fun _ => bot_le) fun n => ENNReal.tsum_le_tsum fun i => ?_
    first | exact le_add_self | exact le_self_add
  have hup := hmin.add hexc
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hup
    (fun n => ENNReal.tsum_le_tsum fun i => min_le_left _ _) fun n => ?_
  dsimp only
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rcases le_total (f n i) (g' i) with h | h
  · exact (min_eq_left h).ge.trans le_self_add
  · rw [min_eq_right h]
    exact (hle n i).trans le_add_tsub

/-- **Polarisation with truncated differences**: for finite `a`, `b` in `[0, ∞]`,
`a² + b² = ((a − b)² + (b − a)²) + 2ab`. -/
theorem sq_add_sq_eq_tsub_sq_add_tsub_sq_add {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a ^ 2 + b ^ 2 = ((a - b) ^ 2 + (b - a) ^ 2) + 2 * a * b := by
  rcases le_total a b with hab | hab
  · obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [tsub_eq_zero_of_le le_self_add, ENNReal.add_sub_cancel_left ha]
    ring
  · obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [tsub_eq_zero_of_le le_self_add, ENNReal.add_sub_cancel_left hb]
    ring

/-- **Squaring a scaled ratio**: for `w ≠ 0, ∞`, `(w/u·h)²·v/w = h²·(w/u²)·v`. -/
theorem div_mul_sq_mul_div_eq {w u h v : ℝ≥0∞} (h0 : w ≠ 0) (htop : w ≠ ⊤) :
    (w / u * h) ^ 2 * v / w = h ^ 2 * (w / u ^ 2) * v := by
  simp only [div_eq_mul_inv, ENNReal.inv_pow]
  calc (w * u⁻¹ * h) ^ 2 * v * w⁻¹ = h ^ 2 * (w * u⁻¹ ^ 2) * v * (w * w⁻¹) := by ring
    _ = h ^ 2 * (w * u⁻¹ ^ 2) * v := by rw [ENNReal.mul_inv_cancel h0 htop, mul_one]

end ENNReal
