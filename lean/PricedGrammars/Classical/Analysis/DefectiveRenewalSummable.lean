/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.DefectiveRenewal

/-!
# The defective renewal equation, with the kernel's series convergent

`tendsto_div_of_defectiveRenewal` reads the kernel's total mass `F = Σ_j f_j` as a real series,
which reads `0` on a divergent family. Its hypotheses already make the series converge: for each
`j`, the ratios `g_{k−j}/g_k` are bounded by `D_j` and tend to `1`, so `D_j ≥ 1`, and then
`f_j ≤ f_j·D_j`, whose series converges. This module states the convergence beside the limit, so
that `F` in `β/(1 − F)` and in the hypothesis `F < 1` is the sum of a convergent series.

## Main results

* `one_le_of_defectiveRenewal_domination` — a domination `g_{k−j} ≤ D_j·g_k` (`j ≤ k`) of a
  positive shape with `g_{k−j}/g_k → 1` forces `D_j ≥ 1`.
* `summable_of_defectiveRenewal_domination` — with `f ≥ 0` and `Σ f_j·D_j` convergent, the
  series `Σ f_j` converges.
* `summable_and_tendsto_div_of_defectiveRenewal` — under the hypotheses of
  `tendsto_div_of_defectiveRenewal`: the series `Σ f_j` converges and `u_k/g_k → β/(1 − F)`.

## Modeling decisions

* Sequences are real and indexed by `ℕ`, as in `tendsto_div_of_defectiveRenewal`; convergence of
  the series is `Summable`.

## Scope

* The convergence uses only the nonnegativity of `f`, the domination and the slow change of `g`;
  the renewal limit is the one of `tendsto_div_of_defectiveRenewal`, with its hypotheses
  (defective kernel `F < 1`, `f_0 = 0`), and no rate.

## Tags

renewal equation, defective renewal, summability
-/

@[expose] public section

open Filter Topology

/-- A domination `g_{k−j} ≤ D_j·g_k` (`j ≤ k`) of a positive sequence `g` whose ratios
`g_{k−j}/g_k` tend to `1` forces `D_j ≥ 1`. -/
theorem one_le_of_defectiveRenewal_domination {g D : ℕ → ℝ} (hg : ∀ k, 0 < g k)
    (hD : ∀ j k, j ≤ k → g (k - j) ≤ D j * g k)
    (hg1 : ∀ j, Tendsto (fun k => g (k - j) / g k) atTop (𝓝 1)) (j : ℕ) : 1 ≤ D j := by
  refine le_of_tendsto (hg1 j) ?_
  filter_upwards [eventually_ge_atTop j] with k hk
  exact (div_le_iff₀ (hg k)).2 (hD j k hk)

/-- With `f ≥ 0`, a domination `g_{k−j} ≤ D_j·g_k` of a positive, slowly changing `g` and
`Σ f_j·D_j` convergent, the series `Σ f_j` converges. -/
theorem summable_of_defectiveRenewal_domination {g f D : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ k, 0 < g k) (hD : ∀ j k, j ≤ k → g (k - j) ≤ D j * g k)
    (hfD : Summable fun j => f j * D j)
    (hg1 : ∀ j, Tendsto (fun k => g (k - j) / g k) atTop (𝓝 1)) : Summable f :=
  hfD.of_nonneg_of_le hf fun j =>
    le_mul_of_one_le_right (hf j) (one_le_of_defectiveRenewal_domination hg hD hg1 j)

/-- **The defective renewal equation with a slowly changing forcing, with the kernel's series
convergent.** Under the hypotheses of `tendsto_div_of_defectiveRenewal`, the series
`F = Σ f_j` converges and `u_k/g_k → β/(1 − F)`. -/
theorem summable_and_tendsto_div_of_defectiveRenewal {u b g f D : ℕ → ℝ} {β : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ j, 0 ≤ f j) (hF : ∑' j, f j < 1)
    (hg : ∀ k, 0 < g k) (hD : ∀ j k, j ≤ k → g (k - j) ≤ D j * g k)
    (hfD : Summable fun j => f j * D j)
    (hg1 : ∀ j, Tendsto (fun k => g (k - j) / g k) atTop (𝓝 1))
    (hb : Tendsto (fun k => b k / g k) atTop (𝓝 β))
    (hu : ∀ k, u k = b k + ∑ j ∈ Finset.range (k + 1), f j * u (k - j)) :
    Summable f ∧ Tendsto (fun k => u k / g k) atTop (𝓝 (β / (1 - ∑' j, f j))) :=
  ⟨summable_of_defectiveRenewal_domination hf hg hD hfD hg1,
    tendsto_div_of_defectiveRenewal hf0 hf hF hg hD hfD hg1 hb hu⟩
