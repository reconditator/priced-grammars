/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Where a convex function of one real variable has a corner

A convex function on a real set has, at every interior point, a slope from the
left and a slope from the right, and the left one never exceeds the right one.
It is differentiable at that point exactly when the two agree, and it fails to
be differentiable exactly when they differ — a *corner*. Both one-sided slopes
are non-decreasing, so corners are jumps of a monotone function: there are at
most countably many of them. Consequently no interval consists of corners, and
a differentiability point can always be found inside any nonempty open interval
of the interior.

This is pure one-variable real analysis and is stated for an arbitrary convex
function; nothing in it is specific to any application.

## Main results

* `rightDeriv_le_leftDeriv_of_lt` — for interior points `x < y`, the slope from
  the right at `x` is at most the slope from the left at `y`. This is the step
  that lets the two one-sided slopes be squeezed together.
* `differentiableAt_of_continuousWithinAt_rightDeriv` — at an interior point
  where the right slope is left-continuous (along the interior), the two
  one-sided slopes coincide and the function is differentiable.
* `countable_notDifferentiableAt` — the set of interior points at which a convex
  function is not differentiable is countable.
* `exists_differentiableAt_mem_Ioo`, `exists_differentiableAt_mem_Ioo_univ` — a
  nonempty open interval inside the interior always contains a point of
  differentiability; the second is the special case of a function convex
  everywhere.

## Modeling decisions

* The one-sided slopes are Mathlib's `derivWithin f (Set.Ioi x) x` and
  `derivWithin f (Set.Iio x) x`, not new definitions: the whole Mathlib toolkit
  for convex one-sided derivatives then applies verbatim, and no junk-value
  convention of our own is introduced.
* Differentiability is `DifferentiableAt ℝ f x`, two-sided, at a point of the
  interior. Endpoints of the domain are excluded, where the two-sided notion is
  not available from convexity at all.
* The countability statement is phrased as a `Set.Countable` of the separated-out
  subset `{x ∈ interior S | ¬ DifferentiableAt ℝ f x}` rather than as an
  "almost everywhere" statement, because a point is needed in a
  prescribed interval, which countability delivers without any measure theory.

## Scope

* Nothing here locates the corners, bounds their number, or says anything about
  which points are corners for a given function; only that there are at most
  countably many.
* No quantitative statement is made: the differentiability point produced in an
  interval comes from a density argument and carries no bound on its distance to
  the endpoints.
* No regularity of the function beyond convexity is assumed, except the continuity of the right
  derivative that `differentiableAt_of_continuousWithinAt_rightDeriv` takes; the other
  hypotheses are about the set and the points. Continuity, measurability and local Lipschitz
  behaviour are not derived here even though they follow from convexity.

## References

* A. W. Roberts and D. E. Varberg, *Convex Functions*, Academic Press, 1973.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
-/

@[expose] public section

namespace ConvexOn

open Set Filter Topology

variable {S : Set ℝ} {f : ℝ → ℝ}

/-- **The right slope at a point is at most the left slope at any later point.**
For interior points `x < y` the secant from `x` to `y` sits between the two:
convexity puts the right slope at `x` below the secant and the secant below the
left slope at `y`. -/
theorem rightDeriv_le_leftDeriv_of_lt (hfc : ConvexOn ℝ S f) {x y : ℝ}
    (hx : x ∈ interior S) (hy : y ∈ interior S) (hxy : x < y) :
    derivWithin f (Ioi x) x ≤ derivWithin f (Iio y) y :=
  (hfc.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) hxy).trans
    (hfc.slope_le_leftDeriv_of_mem_interior (interior_subset hx) hy hxy)

/-- The left neighbourhood of an interior point, cut down to the interior, is a
nontrivial filter: the interior is open, so it contains a whole interval to the
left of the point. -/
theorem neBot_nhdsWithin_interior_inter_Iio {x : ℝ} (hx : x ∈ interior S) :
    (𝓝[interior S ∩ Iio x] x).NeBot := by
  have hmem : interior S ∈ 𝓝[Iio x] x :=
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)
  have hrw : 𝓝[interior S ∩ Iio x] x = 𝓝[<] x := by
    rw [nhdsWithin_inter_of_mem hmem]
  rw [hrw]
  infer_instance

/-- **A convex function is differentiable at an interior point where its right slope is
left-continuous.** For `y < x` in the interior, the right slope at `y` is at most the left slope at
`x`; letting `y` rise to `x` along the interior and using left-continuity of the right slope gives
the right slope at `x` below the left slope at `x`. The reverse inequality is convexity, so the two
agree, and the two one-sided derivatives glue into a two-sided one. -/
theorem differentiableAt_of_continuousWithinAt_rightDeriv (hfc : ConvexOn ℝ S f) {x : ℝ}
    (hx : x ∈ interior S)
    (hcont : ContinuousWithinAt (fun y ↦ derivWithin f (Ioi y) y) (interior S ∩ Iio x) x) :
    DifferentiableAt ℝ f x := by
  have _ : (𝓝[interior S ∩ Iio x] x).NeBot := neBot_nhdsWithin_interior_inter_Iio hx
  have hev : ∀ᶠ y in 𝓝[interior S ∩ Iio x] x,
      derivWithin f (Ioi y) y ≤ derivWithin f (Iio x) x :=
    eventually_mem_nhdsWithin.mono fun _ hy ↦ rightDeriv_le_leftDeriv_of_lt hfc hy.1 hx hy.2
  have hge : derivWithin f (Ioi x) x ≤ derivWithin f (Iio x) x := le_of_tendsto hcont hev
  have heq : derivWithin f (Iio x) x = derivWithin f (Ioi x) x :=
    le_antisymm (hfc.leftDeriv_le_rightDeriv_of_mem_interior hx) hge
  have hright : HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x :=
    hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hleft : HasDerivWithinAt f (derivWithin f (Ioi x) x) (Iio x) x :=
    heq ▸ hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have hunion : HasDerivWithinAt f (derivWithin f (Ioi x) x) (univ \ {x}) x := by
    have h := hleft.union hright
    rwa [Iio_union_Ioi, compl_eq_univ_sdiff] at h
  exact ((hasDerivWithinAt_univ.mp (hasDerivWithinAt_sdiff_singleton.mp hunion))).differentiableAt

/-- **A convex function has at most countably many corners**, points of the interior at which it is
not differentiable. The right slope is non-decreasing on the interior, hence left-continuous off a
countable set, and at every left-continuity point the function is differentiable. -/
theorem countable_notDifferentiableAt (hfc : ConvexOn ℝ S f) :
    {x ∈ interior S | ¬ DifferentiableAt ℝ f x}.Countable := by
  refine hfc.monotoneOn_rightDeriv.countable_not_continuousWithinAt_Iio.mono ?_
  rintro x ⟨hx, hnd⟩
  exact ⟨hx, fun hcont ↦ hnd (differentiableAt_of_continuousWithinAt_rightDeriv hfc hx hcont)⟩

/-- **Every nonempty open interval of the interior contains a point of differentiability.** Here `f`
is convex on `S`. The corners are countable, so their complement is dense and meets the interval. -/
theorem exists_differentiableAt_mem_Ioo (hfc : ConvexOn ℝ S f) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ interior S) : ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x := by
  obtain ⟨x, hxc, hxI⟩ :=
    ((countable_notDifferentiableAt hfc).dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr hab)
  refine ⟨x, hxI, ?_⟩
  by_contra hnd
  exact hxc ⟨hsub hxI, hnd⟩

/-- **A function convex on the whole line is differentiable somewhere in every
nonempty open interval.** The interior of the universal set is itself, so the
interval hypothesis is automatic. -/
theorem exists_differentiableAt_mem_Ioo_univ (hfc : ConvexOn ℝ univ f) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x :=
  exists_differentiableAt_mem_Ioo hfc hab (by simp)

end ConvexOn
