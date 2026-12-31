/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.ConvexPressure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# The left tangent of a convex exponent at the exponent one

A convex exponent on `[0,∞)` has two one-sided slopes at `1`, and the gap
functional reads differently through each. The slope from the left, `leftDeriv`,
and the left gap `gapLeft` it determines live with their right-hand twins; this
file computes that gap at a tie. What the gap says about the **root** of the
exponent is stated with the root, in `GradedPressure`.

The left reading is the larger one: `gap P β ≤ gapLeft P β` for `P` convex on `[0,∞)` and `β > 0`
(`ConvexPressure.gap_le_gapLeft`), so every lower bound already known for the right gap transfers to
the left gap, and none transfers back. Where the exponent has a corner at `1` — the generic
situation when two competing branches of a maximum meet exactly there — the right gap can vanish
while the left gap is strictly positive, and it is the left gap that bounds the root away from `0`.

Standing assumptions: none on `P : ℝ → ℝ` beyond those each statement names; no
statement here assumes convexity or differentiability of `P`. The left derivative
is the derivative within the left ray.

## Main results

* `hasDerivWithinAt_leftDeriv_of_tie`, `leftDeriv_eq_iInf_of_tie`,
  `gapLeft_one_eq_iSup_of_tie` — the tie: where the exponent is, just to the
  left of `1`, the maximum of finitely many functions differentiable at `1` and
  sharing its value there, the left slope at `1` is the least of their slopes
  and the left gap is the greatest of their gaps. Convexity of the branches is
  not needed, and neither is convexity of the exponent: the one-sided
  derivative at a tie comes from the squeeze, not from the bundle.

## Modeling decisions

* The two gap functionals are kept as separate objects rather than one
  generalised gap, because the existing bounds on the right gap are statements
  about the right gap and must not be silently re-read.
* The tie is stated for a finite nonempty index with the conclusion a
  `HasDerivWithinAt`, so that both the slope equation and the gap equation
  follow from it; the maximum is the indexed supremum, which for a finite index
  is the maximum.

## Scope

* Nothing here computes the branches `f i` or their slopes from any formula for `P`
  (a series or an integral defining it); they are hypotheses.
* The hypotheses are about the exponent alone. Whether a given combinatorial
  setting supplies a finite critical tilt at all — and what that finiteness says
  about the structure generating the exponent — is a question at a different
  altitude and is nowhere addressed here.
* Nothing transfers a bound from the left gap back to the right gap; the single
  inequality `gap_le_gapLeft` runs one way only, and that is not a defect of the
  proof but the geometry of a corner.

## References

* J. M. Danskin, *The theory of max-min, with applications*, SIAM J. Appl. Math. 14 (1966), 641–664.

## Tags

convex function, pressure, left derivative, one-sided tangent, non-degeneracy,
tie
-/

@[expose] public section

open Set Filter

open scoped Topology

namespace ConvexPressure

variable {P : ℝ → ℝ} {β : ℝ}

/-! ### A tie at the exponent one

Where the exponent agrees with a maximum of finitely many functions just to the
left of `1`, all of them meeting the exponent's value at `1` and differentiable
there, the left slope at `1` is the least of their slopes: the
branch that wins just left of `1` is the one that falls away slowest. The left
gap is then the greatest of their gaps. -/

/-- **The left derivative at a tie.** The difference quotients of the exponent from the left are
squeezed between those of the branch of least slope and the least of those of all branches, and both
limits are that least slope. Here `P` is, on `(a, 1)` for some `a < 1`, the maximum of finitely many
functions `f i` that have derivative `c i` at `1` and the value `P 1` there. -/
theorem hasDerivWithinAt_leftDeriv_of_tie {ι : Type*} [Finite ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {c : ι → ℝ} {a : ℝ} (ha : a < 1)
    (hd : ∀ i, HasDerivAt (f i) (c i) 1) (hval : ∀ i, f i 1 = P 1)
    (hmax : ∀ β ∈ Set.Ioo a 1, P β = ⨆ i, f i β) :
    HasDerivWithinAt P (⨅ i, c i) (Set.Iio 1) 1 := by
  have hbddB : BddBelow (Set.range c) := (Set.finite_range c).bddBelow
  have hIoo : Set.Ioo a 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT ha
  have hfslope : ∀ i, Filter.Tendsto (slope (f i) 1) (𝓝[<] (1 : ℝ)) (nhds (c i)) := fun i =>
    (hasDerivAt_iff_tendsto_slope.1 (hd i)).mono_left
      (nhdsWithin_mono _ fun _ hx => ne_of_lt hx)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hall : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ i, b < slope (f i) 1 x := by
      rw [Filter.eventually_all]
      intro i
      exact (hfslope i).eventually (eventually_gt_nhds (hb.trans_le (ciInf_le hbddB i)))
    filter_upwards [hall, hIoo] with x hx hxIoo
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => f i x)
    have hPx : P x = f i x := by rw [hmax x hxIoo, ← hi]
    have heq : slope P 1 x = slope (f i) 1 x := by
      rw [slope_def_field, slope_def_field, hPx, hval i]
    rw [heq]
    exact hx i
  · intro b hb
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := c)
    have hck : c k < b := by rw [hk]; exact hb
    filter_upwards [(hfslope k).eventually (eventually_lt_nhds hck), hIoo] with x hx hxIoo
    have hle : f k x ≤ P x := by
      rw [hmax x hxIoo]
      exact le_ciSup ((Set.finite_range fun i => f i x).bddAbove) k
    have hden : (0 : ℝ) < 1 - x := by linarith [hxIoo.2]
    have hcomm : slope P 1 x ≤ slope (f k) 1 x := by
      rw [slope_comm P 1 x, slope_comm (f k) 1 x, slope_def_field, slope_def_field, hval k,
        div_le_div_iff_of_pos_right hden]
      linarith
    exact lt_of_le_of_lt hcomm hx

/-- **The left slope at a tie is the least branch slope.** Here `P` is, on `(a, 1)` for some
`a < 1`, the maximum of finitely many functions `f i` that have derivative `c i` at `1` and the
value `P 1` there. -/
theorem leftDeriv_eq_iInf_of_tie {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ → ℝ}
    {c : ι → ℝ} {a : ℝ} (ha : a < 1) (hd : ∀ i, HasDerivAt (f i) (c i) 1)
    (hval : ∀ i, f i 1 = P 1) (hmax : ∀ β ∈ Set.Ioo a 1, P β = ⨆ i, f i β) :
    leftDeriv P 1 = ⨅ i, c i :=
  (hasDerivWithinAt_leftDeriv_of_tie ha hd hval hmax).derivWithin (uniqueDiffWithinAt_Iio 1)

/-- **The left gap at a tie is the greatest branch gap.** Read from the left,
the non-degeneracy at a tie is the largest non-degeneracy among the tied
branches. Here `P` is, on `(a, 1)` for some `a < 1`, the maximum of finitely many functions `f i`
that have derivative `c i` at `1` and the value `P 1` there. -/
theorem gapLeft_one_eq_iSup_of_tie {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ → ℝ}
    {c : ι → ℝ} {a : ℝ} (ha : a < 1) (hd : ∀ i, HasDerivAt (f i) (c i) 1)
    (hval : ∀ i, f i 1 = P 1) (hmax : ∀ β ∈ Set.Ioo a 1, P β = ⨆ i, f i β) :
    gapLeft P 1 = ⨆ i, (f i 1 - c i) := by
  have hL : leftDeriv P 1 = ⨅ i, c i := leftDeriv_eq_iInf_of_tie ha hd hval hmax
  have hshift : ∀ i, f i 1 - c i = P 1 - c i := fun i => by rw [hval i]
  have hbddB : BddBelow (Set.range c) := (Set.finite_range c).bddBelow
  have hbddA : BddAbove (Set.range fun i => f i 1 - c i) :=
    (Set.finite_range fun i => f i 1 - c i).bddAbove
  simp only [gapLeft, one_mul, hL]
  refine le_antisymm ?_ ?_
  · have hkey : P 1 - ⨆ i, (f i 1 - c i) ≤ ⨅ i, c i := by
      refine le_ciInf fun i => ?_
      have := le_ciSup hbddA i
      rw [hshift i] at this
      linarith
    linarith
  · refine ciSup_le fun i => ?_
    have := ciInf_le hbddB i
    rw [hshift i]
    linarith

end ConvexPressure
