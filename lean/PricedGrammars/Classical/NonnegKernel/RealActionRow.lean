/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RealAction
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The real action of a nonnegative kernel, one row at a time

For a nonnegative kernel `K` on an arbitrary type `ι` and functions `x`, `y` with values in
`[0, ∞]`, the real action on the difference `toReal ∘ x - toReal ∘ y` at one index `i` is the
difference of the `[0, ∞]` actions at `i`, as soon as both are finite at `i`; no hypothesis is
placed on the other rows. Conversely, a meaningful real action on such a difference (finite entries
and a summable row series) together with `x` finite and a finite `(K • y) i` forces `(K • x) i` to
be finite.

## Main results

* `NonnegKernel.realAction_toReal_sub_apply` — `(K • x) i`, `(K • y) i` finite: the real action
  on `toReal ∘ x - toReal ∘ y` at `i` is `((K • x) i).toReal - ((K • y) i).toReal`.
* `NonnegKernel.smul_apply_ne_top_of_realSummable` — `x` finite, `RealSummable K` of the
  difference and `(K • y) i` finite: `(K • x) i` is finite.

## Modeling decisions

* The conclusions are row by row: the finiteness of the actions is asked at the one index `i`
  (`RealSummable` is asked at every index), unlike the global bridge of
  `PricedGrammars/Classical/NonnegKernel/RealAction.lean`, which assumes finiteness of the actions
  at every index.

## Scope

Only the two facts above; linearity and the harmonic predicates are those of
`PricedGrammars/Classical/NonnegKernel/RealAction.lean`.

## Tags

nonnegative kernel, real action, row series, summability
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The real action on a difference, one row at a time**: where `(K • x) i` and `(K • y) i` are
finite, the real action on `toReal ∘ x - toReal ∘ y` at `i` is the difference of the `[0, ∞]`
actions at `i`. -/
theorem realAction_toReal_sub_apply {K : NonnegKernel ι} {x y : ι → ℝ≥0∞} {i : ι}
    (hKx : (K • x) i ≠ ⊤) (hKy : (K • y) i ≠ ⊤) :
    realAction K (fun j => (x j).toReal - (y j).toReal) i =
      ((K • x) i).toReal - ((K • y) i).toReal := by
  rw [smul_apply] at hKx hKy
  have hx : ∀ j, K i j * x j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hKx (ENNReal.le_tsum (f := fun j => K i j * x j) j)
  have hy : ∀ j, K i j * y j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hKy (ENNReal.le_tsum (f := fun j => K i j * y j) j)
  rw [realAction_apply, smul_apply, smul_apply, ENNReal.tsum_toReal_eq hx,
    ENNReal.tsum_toReal_eq hy, ← (ENNReal.summable_toReal hKx).tsum_sub
      (ENNReal.summable_toReal hKy)]
  refine tsum_congr fun j => ?_
  rw [mul_sub, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- **A meaningful real action on a difference bounds the action on the larger term**: with `x`
finite, `RealSummable K (toReal ∘ x - toReal ∘ y)` and `(K • y) i` finite, `(K • x) i` is
finite. -/
theorem smul_apply_ne_top_of_realSummable {K : NonnegKernel ι} {x y : ι → ℝ≥0∞} {i : ι}
    (hz : RealSummable K (fun j => (x j).toReal - (y j).toReal)) (hx : ∀ j, x j ≠ ⊤)
    (hKy : (K • y) i ≠ ⊤) : (K • x) i ≠ ⊤ := by
  set z : ι → ℝ := fun j => (x j).toReal - (y j).toReal
  have hle : x ≤ y + fun j => ENNReal.ofReal |z j| := by
    intro j
    change x j ≤ y j + ENNReal.ofReal |z j|
    by_cases hyj : y j = ⊤
    · simp [hyj]
    rw [← ENNReal.ofReal_toReal (hx j), ← ENNReal.ofReal_toReal hyj,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_abs_self (z j)
    simp only [z] at this ⊢
    linarith
  have hterm : ∀ j, ENNReal.ofReal |(K i j).toReal * z j| = K i j * ENNReal.ofReal |z j| := by
    intro j
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((hz i).1 j)]
  have hzfin : (K • fun j => ENNReal.ofReal |z j|) i ≠ ⊤ := by
    rw [smul_apply, ← tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      ((summable_abs_iff).2 (hz i).2)]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ ((smul_mono_right K hle) i)
  rw [smul_add, Pi.add_apply]
  exact ENNReal.add_ne_top.mpr ⟨hKy, hzfin⟩

end NonnegKernel

end
