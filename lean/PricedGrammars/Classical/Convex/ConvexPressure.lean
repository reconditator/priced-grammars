/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv

/-!
# A convex non-increasing exponent, its tilt family, and the root curve

Let `P : ℝ → ℝ` be convex, non-increasing and continuous on `[0,∞)`, strictly
positive at `0` and strictly negative at `1`. Such a function is what an
exponential growth exponent looks like: the value at `0` is a counting rate and
the value at `1` is minus a critical tilt.

## Main definitions

* `IsPressure` — the hypothesis bundle on `P`: convex, non-increasing and
  continuous on `[0,∞)`, strictly positive at `0` and strictly negative at `1`.
* `rightDeriv f x` — the derivative of `f` within the right ray at `x`.
* `criticalTilt P = −P 1 > 0`;
* `tilted P θ β = P β + β·θ` — the family obtained by tilting at rate `θ`;
* `rootSet P θ`, `rootAt P θ` — the set of parameters in `[0,1]` at which the
  tilted exponent is still nonnegative, and its supremum, the root of
  `tilted P θ`;
* `gap P β = P β − β·P′(β⁺)` — the intercept at `0` of the right tangent at `β`.
* `leftDeriv f x` — the derivative of `f` within the left ray at `x`, the mirror
  of `rightDeriv`;
* `gapLeft P β = P β − β·P′(β⁻)` — the intercept at `0` of the *left* tangent at
  `β`, the non-degeneracy read from the left.

## Main results

### The root exists, is unique below the critical tilt, and is `1` at the critical tilt

Strictly below the critical tilt the tilted exponent has exactly one zero in
`(0,1)`, and it is the greatest parameter at which that exponent is nonnegative
(`IsPressure.isGreatest_rootSet`, `IsPressure.rootAt_mem_Ioo`, `IsPressure.tilted_rootAt`,
`IsPressure.rootAt_eq_of_tilted_eq_zero`). The uniqueness argument is a
three-point slope comparison (`IsPressure.le_of_tilted_eq_zero`): a nonnegative value strictly
beyond a zero forces a nonnegative slope followed by a strictly negative one on the way
down to the negative value at `1`, and convexity
forbids a decreasing slope. Note where that uses `tilted P θ 1 < 0`: **at** the
critical tilt the value at `1` is exactly `0`, the uniqueness argument does not
apply, and all that is proved is that the root is `1` (`rootAt_criticalTilt`) — which is
precisely why selection by supremum, rather than by an arbitrary choice, is the
right definition. The root equation `tilted P θ (rootAt P θ) = 0` holds on the closed range
`θ ≤ criticalTilt P` (`IsPressure.tilted_rootAt`).

### The sign either side of the root

`tilted_neg_of_rootAt_lt` and `le_rootAt_of_tilted_nonneg` say that the root deserves its
name: on `[0,1]` the tilted exponent is strictly negative past the root, and every parameter
at which it is nonnegative lies at or below the root. Neither needs the bundle.

### Right and left slopes, and the gaps they determine

`rightDeriv_eq_of_hasDerivAt` and `gap_eq_of_hasDerivAt` read the right derivative and the gap off a
two-sided derivative where one exists, so that a differentiable exponent needs no one-sided
reasoning at all; `ConvexPressure.leftDeriv_eq_of_hasDerivAt` is the same reading for the left
derivative. For convex `P`, the right derivative is monotone on `(0,∞)` (`rightDeriv_monotoneOn`),
and `leftTangent_one_le_apply` is the tangent inequality of the left slope at `1` on `[0,1]`.
`leftDeriv_le_rightDeriv` and `gap_le_gapLeft` compare the two readings at every `β > 0`: the left
slope is at most the right slope, so the intercept of the left tangent is at least that of the right
tangent. `gapLeft_one_add_criticalTilt` splits minus the left slope at `1` as left gap plus critical
tilt. For `f` convex on the whole line, adding a linear term `β ↦ β·c` leaves the left gap at every
point unchanged (`ConvexPressure.gapLeft_add_mul`).

### The asymptotic slope and the mass gap at `1`

For convex `P` with asymptotic slope `binf = lim P β / β`, every right and left derivative at
`β > 0` is at most `binf` (`rightDeriv_le_asymptSlope`, `leftDeriv_le_asymptSlope`). The gap
is nonnegative wherever the exponent dominates its asymptotic tangent and the slope is at most
`binf` (`gap_nonneg_of_asymptSlope`); `gapLeft_one_nonneg_of_asymptSlope` is the left-hand
form at `1`. The left gap is bounded by the counting rate — `gapLeft_le_apply_zero` at every
`β > 0`, `gapLeft_one_le_apply_zero` at `1` — so a positive left gap at `1` forces `0 < P 0`
(`apply_zero_pos_of_gapLeft_one_pos`).

### Differentiable readings, and the Legendre form of the gap

Where `P` is differentiable near `β` with a second derivative `d₂` of its derivative,
`ConvexPressure.hasDerivAt_gap` gives the gap the derivative `−β·d₂`, and
`ConvexPressure.nonneg_of_hasDerivAt_deriv` shows `0 ≤ d₂` for convex `P` at `β > 0`.
`ConvexPressure.exists_rightDeriv_one_lt` turns a positive, right-continuous second derivative at
`1` into a strictly steeper tangent just past `1`, which feeds
`ConvexPressure.gap_one_pos_of_rightDeriv_lt`: a strictly steeper tangent at some `x > 1` with
`0 ≤ gap P x` makes `gap P 1` strictly positive when `P` is convex on `[0,∞)`. For `f` convex on all
of `ℝ` and differentiable at `β`, `ConvexPressure.add_mul_sub_le_of_hasDerivAt` is the tangent-line
inequality and `ConvexPressure.coe_gap_eq_neg_iSup` the **Legendre reading**: the gap is minus the
convex conjugate at the slope, as a supremum in `EReal`. `ConvexPressure.exists_delta_of_hasDerivAt`
is a two-sided tangent control at `1`, where `P` is differentiable.

## Modeling decisions

* **The exponent is an abstract real function.** `P : ℝ → ℝ` is not computed
  here; its properties are the fields of `IsPressure`, supplied per instance, or a bare
  convexity hypothesis.
* **The tilt acts on the function.** `tilted P θ β = P β + β·θ` is an affine change of the real
  exponent; no law or probability is formed or changed in this module.
* **The root is selected by supremum** over `[0,1]` (`rootAt`), so it is defined at every tilt,
  including the critical one, where no uniqueness is proved.
* **One-sided slopes.** Derivatives are `derivWithin` on the right or left ray; differentiability
  is assumed only where a statement names it.

## Scope

Nothing here derives `IsPressure` for a particular exponent; the results apply once it is
supplied. Uniqueness of the root is proved only strictly below `criticalTilt`; at the critical
tilt the root is `1` (`rootAt_criticalTilt`). No monotonicity, continuity or differentiability
of the root as a function of the tilt is claimed. Positivity of `gap P 1` is not derived from
`IsPressure` alone; the module gives one sufficient condition for it
(`ConvexPressure.gap_one_pos_of_rightDeriv_lt`). Nonnegativity of the gap is proved only under
the asymptotic-tangent comparison of `gap_nonneg_of_asymptSlope`, which is a hypothesis on the
family and not a consequence of convexity.

## Implementation notes

Hypotheses are carried per statement: most results take `IsPressure` or a bare convexity
hypothesis, and some take neither — the definitional facts (`rootAt_criticalTilt`,
`tilted_neg_of_rootAt_lt`, `le_rootAt_of_tilted_nonneg`), the slope comparisons
(`gap_nonneg_of_asymptSlope`, `gapLeft_one_nonneg_of_asymptSlope`), and the
differentiable readings (`ConvexPressure.hasDerivAt_gap`,
`ConvexPressure.exists_delta_of_hasDerivAt`, `ConvexPressure.leftDeriv_eq_of_hasDerivAt`).

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 23.5 (equality in
  the Fenchel–Young inequality at a subgradient; the convex-analysis facts only)

## Tags

convex function, pressure, tilt, right derivative, left derivative, root curve
-/

@[expose] public section

open Set Filter

open scoped Topology

namespace ConvexPressure

/-- The right derivative, as the derivative within the right ray. JUNK VALUE: `0` where `f` has no
derivative from the right. -/
noncomputable def rightDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Set.Ioi x) x

/-- The left derivative, as the derivative within the left ray. JUNK VALUE: `0` where `f` has no
derivative from the left. -/
noncomputable def leftDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Set.Iio x) x

/-- The tilt family: `tilted P θ β = P β + β·θ`. -/
noncomputable def tilted (P : ℝ → ℝ) (θ β : ℝ) : ℝ := P β + β * θ

/-- The gap functional `P β − β·P′(β⁺)`: the intercept at `0` of the right
tangent of `P` at `β`. -/
noncomputable def gap (P : ℝ → ℝ) (β : ℝ) : ℝ := P β - β * rightDeriv P β

/-- The left gap functional `P β − β·P′(β⁻)`: the intercept at `0` of the left
tangent of `P` at `β`. -/
noncomputable def gapLeft (P : ℝ → ℝ) (β : ℝ) : ℝ := P β - β * leftDeriv P β

/-- Where a function has a two-sided derivative, its right derivative is that
derivative. -/
theorem rightDeriv_eq_of_hasDerivAt {f : ℝ → ℝ} {c x : ℝ} (hf : HasDerivAt f c x) :
    rightDeriv f x = c :=
  hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- **The gap at a point of differentiability** is the intercept at `0` of the
two-sided tangent there. -/
theorem gap_eq_of_hasDerivAt {P : ℝ → ℝ} {c β : ℝ} (hP : HasDerivAt P c β) :
    gap P β = P β - β * c := by
  rw [gap, rightDeriv_eq_of_hasDerivAt hP]

/-- **The hypothesis bundle.** A convex, non-increasing, continuous function on
`[0,∞)`, positive at `0` and negative at `1`. Every field is a hypothesis on
`P`, discharged per instance; none follows from the others, and in particular a
convex non-increasing function on `[0,∞)` may drop at the endpoint, so
continuity there is real information. -/
structure IsPressure (P : ℝ → ℝ) : Prop where
  /-- Convexity on the closed half-line. -/
  convexOn : ConvexOn ℝ (Set.Ici 0) P
  /-- The exponent is non-increasing on the closed half-line. -/
  antitoneOn : AntitoneOn P (Set.Ici 0)
  /-- Continuity up to and including the left endpoint. -/
  continuousOn : ContinuousOn P (Set.Ici 0)
  /-- A strictly positive counting rate at `0`. -/
  apply_zero_pos : 0 < P 0
  /-- A strictly negative value at `1`. -/
  apply_one_neg : P 1 < 0

/-- The critical tilt `−P 1`. -/
noncomputable def criticalTilt (P : ℝ → ℝ) : ℝ := -P 1

variable {P : ℝ → ℝ} {θ β : ℝ}

/-- The critical tilt is strictly positive. Here `P` is convex, non-increasing and continuous on
`[0, ∞)`, positive at `0` and negative at `1`. -/
theorem IsPressure.criticalTilt_pos (h : IsPressure P) : 0 < criticalTilt P :=
  neg_pos.2 h.apply_one_neg

/-- **The left slope at `1` splits.** Minus the left slope at `1` is the left
gap plus the critical tilt. -/
theorem gapLeft_one_add_criticalTilt (P : ℝ → ℝ) :
    gapLeft P 1 + criticalTilt P = -leftDeriv P 1 := by
  simp only [gapLeft, criticalTilt, one_mul]
  ring

/-- Tilting does not move the value at `0`. -/
@[simp] theorem tilted_zero_right (P : ℝ → ℝ) (θ : ℝ) : tilted P θ 0 = P 0 := by
  simp [tilted]

/-- At `β = 1` the tilted exponent is `θ − criticalTilt P`. -/
theorem tilted_one (P : ℝ → ℝ) (θ : ℝ) : tilted P θ 1 = θ - criticalTilt P := by
  simp only [tilted, criticalTilt, one_mul]
  ring

/-! ### Convexity and continuity of the tilt family -/

/-- Tilting preserves convexity: the tilt is affine. -/
theorem convexOn_tilted (h : ConvexOn ℝ (Set.Ici 0) P) (θ : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (tilted P θ) := by
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy := h.2 hx hy ha hb hab
  simp only [tilted, smul_eq_mul] at hxy ⊢
  nlinarith [hxy]

/-- Tilting preserves continuity. -/
theorem continuousOn_tilted (h : ContinuousOn P (Set.Ici 0)) (θ : ℝ) :
    ContinuousOn (tilted P θ) (Set.Ici 0) :=
  h.add (continuousOn_id.mul continuousOn_const)

/-! ### The root -/

/-- The set of parameters in `[0,1]` at which the tilted exponent is still
nonnegative. -/
def rootSet (P : ℝ → ℝ) (θ : ℝ) : Set ℝ :=
  {β | β ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ tilted P θ β}

/-- The root of the tilted exponent, selected as the supremum of the parameters in `[0,1]` at which
that exponent is still nonnegative. JUNK VALUE: `0` where no parameter qualifies. -/
noncomputable def rootAt (P : ℝ → ℝ) (θ : ℝ) : ℝ := sSup (rootSet P θ)

/-- The root set is bounded above, so its supremum is meaningful. -/
theorem bddAbove_rootSet (P : ℝ → ℝ) (θ : ℝ) : BddAbove (rootSet P θ) :=
  ⟨1, fun _ hx => hx.1.2⟩

/-- **The three-point slope bound behind uniqueness.** Strictly below the critical tilt, a zero of
the tilted exponent dominates every parameter at which that exponent is nonnegative: otherwise the
slope from the zero to that parameter is nonnegative while the slope onwards to `1` is strictly
negative, and convexity forbids a decreasing slope. Here `P` is convex, non-increasing and
continuous on `[0, ∞)`, positive at `0` and negative at `1`, and the zero and the parameter lie in
`[0, 1]`. -/
theorem IsPressure.le_of_tilted_eq_zero (h : IsPressure P) (hθc : θ < criticalTilt P)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hγ0 : tilted P θ γ = 0)
    {β : ℝ} (hβ : β ∈ rootSet P θ) : β ≤ γ := by
  by_contra hcon
  push Not at hcon
  have hconv := convexOn_tilted h.convexOn θ
  have h1neg : tilted P θ 1 < 0 := by rw [tilted_one]; linarith
  have hβ1 : β < 1 := by
    rcases lt_or_eq_of_le hβ.1.2 with hlt1 | heq
    · exact hlt1
    · exfalso
      have hone : 0 ≤ tilted P θ 1 := heq ▸ hβ.2
      linarith
  have hslope := hconv.slope_mono_adjacent (Set.mem_Ici.2 hγ.1)
    (Set.mem_Ici.2 zero_le_one) hcon hβ1
  rw [hγ0] at hslope
  have hd1 : (0 : ℝ) < β - γ := by linarith
  have hd2 : (0 : ℝ) < 1 - β := by linarith
  have hL : 0 ≤ (tilted P θ β - 0) / (β - γ) := div_nonneg (by linarith [hβ.2]) hd1.le
  have hR : (tilted P θ 1 - tilted P θ β) / (1 - β) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hβ.2]) hd2
  linarith

/-- **The root exists and is the greatest nonnegativity parameter**, strictly below the critical
tilt. Here `P` is convex, non-increasing and continuous on `[0, ∞)`, positive at `0` and negative at
`1`. -/
theorem IsPressure.isGreatest_rootSet (h : IsPressure P) (hθc : θ < criticalTilt P) :
    ∃ γ, IsGreatest (rootSet P θ) γ ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧ tilted P θ γ = 0 := by
  have hcont : ContinuousOn (tilted P θ) (Set.Icc 0 1) :=
    (continuousOn_tilted h.continuousOn θ).mono Set.Icc_subset_Ici_self
  have hmem : (0 : ℝ) ∈ Set.Icc (tilted P θ 1) (tilted P θ 0) := by
    rw [tilted_one, tilted_zero_right]
    exact ⟨by linarith, h.apply_zero_pos.le⟩
  obtain ⟨γ, hγmem, hγval⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hγpos : 0 < γ := by
    rcases lt_or_eq_of_le hγmem.1 with hpos | hzero
    · exact hpos
    · rw [← hzero, tilted_zero_right] at hγval
      exact absurd hγval h.apply_zero_pos.ne'
  have hγlt : γ < 1 := by
    rcases lt_or_eq_of_le hγmem.2 with hlt | heq
    · exact hlt
    · rw [heq, tilted_one] at hγval; linarith
  exact ⟨γ, ⟨⟨hγmem, hγval.ge⟩, fun _ hb => IsPressure.le_of_tilted_eq_zero h hθc hγmem hγval hb⟩,
    ⟨hγpos, hγlt⟩, hγval⟩

/-- **At the critical tilt the root is one.** -/
theorem rootAt_criticalTilt (P : ℝ → ℝ) : rootAt P (criticalTilt P) = 1 := by
  have hg : IsGreatest (rootSet P (criticalTilt P)) 1 := by
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, ?_⟩, fun b hb => hb.1.2⟩
    rw [tilted_one]
    simp
  rw [rootAt, hg.csSup_eq]

/-- Strictly below the critical tilt the root is interior to `(0,1)`. Here `P` is convex,
non-increasing and continuous on `[0, ∞)`, positive at `0` and negative at `1`. -/
theorem IsPressure.rootAt_mem_Ioo (h : IsPressure P) (hθc : θ < criticalTilt P) :
    rootAt P θ ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨γ, hgreat, hmem, _⟩ := IsPressure.isGreatest_rootSet h hθc
  rwa [rootAt, hgreat.csSup_eq]

/-- **The root equation**: the tilted exponent vanishes at `rootAt P θ` for `θ ≤ criticalTilt P`.
Here `P` is convex, non-increasing and continuous on `[0, ∞)`, positive at `0` and negative at `1`.
-/
theorem IsPressure.tilted_rootAt (h : IsPressure P) (hθc : θ ≤ criticalTilt P) :
    tilted P θ (rootAt P θ) = 0 := by
  rcases lt_or_eq_of_le hθc with hlt | heq
  · obtain ⟨γ, hgreat, _, hval⟩ := IsPressure.isGreatest_rootSet h hlt
    rwa [rootAt, hgreat.csSup_eq]
  · rw [heq, rootAt_criticalTilt, tilted_one]
    ring

/-- **Uniqueness below the critical tilt.** Any zero of the tilted exponent inside `[0,1]` is the
root. Here `P` is convex, non-increasing and continuous on `[0, ∞)`, positive at `0` and negative at
`1`. -/
theorem IsPressure.rootAt_eq_of_tilted_eq_zero (h : IsPressure P) (hθc : θ < criticalTilt P)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hval : tilted P θ β = 0) :
    β = rootAt P θ := by
  obtain ⟨γ, hgreat, hmem, hγval⟩ := IsPressure.isGreatest_rootSet h hθc
  have hrw : rootAt P θ = γ := by rw [rootAt, hgreat.csSup_eq]
  refine le_antisymm ?_ ?_
  · rw [hrw]; exact hgreat.2 ⟨hβ, hval.ge⟩
  · rw [hrw]
    exact IsPressure.le_of_tilted_eq_zero h hθc hβ hval ⟨⟨hmem.1.le, hmem.2.le⟩, hγval.ge⟩

/-! ### The right derivative of the tilt family -/

/-- The left slope is at most the right slope. Here `P` is convex on `[0, ∞)` and `0 < β`. -/
theorem leftDeriv_le_rightDeriv (h : ConvexOn ℝ (Set.Ici 0) P) (hβ : 0 < β) :
    leftDeriv P β ≤ rightDeriv P β :=
  h.leftDeriv_le_rightDeriv_of_mem_interior (by rwa [interior_Ici, Set.mem_Ioi])

/-- **The left tangent at `1` lies below the graph on `[0,1]`.** Every difference quotient from the
left at `1` is at most the left slope there, which is exactly the statement that the left tangent at
`1` is a lower bound for the exponent up to `1`. Here `P` is convex on `[0, ∞)`. -/
theorem leftTangent_one_le_apply (h : ConvexOn ℝ (Set.Ici 0) P) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    P 1 + leftDeriv P 1 * (β - 1) ≤ P β := by
  rcases eq_or_lt_of_le hβ1 with rfl | hlt
  · simp
  have hslope : slope P β 1 ≤ leftDeriv P 1 :=
    h.slope_le_leftDeriv_of_mem_interior (Set.mem_Ici.2 hβ0)
      (by rw [interior_Ici]; exact Set.mem_Ioi.2 one_pos) hlt
  have hden : (0 : ℝ) < 1 - β := by linarith
  rw [slope_def_field, div_le_iff₀ hden] at hslope
  nlinarith [hslope]

/-- The right derivative of a function convex on `[0, ∞)` is non-decreasing on `(0, ∞)`. -/
theorem rightDeriv_monotoneOn (h : ConvexOn ℝ (Set.Ici 0) P) :
    MonotoneOn (rightDeriv P) (Set.Ioi 0) := by
  have := h.monotoneOn_rightDeriv
  rwa [interior_Ici] at this

/-! ### The gap functional -/

/-- **The left gap dominates the right gap.** The left tangent has slope at most that of the right
tangent, so its intercept at `0` is at least that of the right tangent. Here `P` is convex on
`[0, ∞)` and `0 < β`. -/
theorem gap_le_gapLeft (h : ConvexOn ℝ (Set.Ici 0) P) (hβ : 0 < β) :
    gap P β ≤ gapLeft P β := by
  have hle := leftDeriv_le_rightDeriv h hβ
  simp only [gap, gapLeft]
  nlinarith [hle, hβ]

/-! ### The sign of the tilted exponent past its root

The sign fact is the reason the root deserves the name: on `[0,1]` the tilted
exponent is strictly negative past it. -/

/-- **Past the root the tilted exponent is strictly negative**, on `[0,1]`.
Immediate from the selection of the root as a supremum: a parameter of `[0,1]`
at which the exponent were still nonnegative would lie in the set the supremum
is taken over. -/
theorem tilted_neg_of_rootAt_lt (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : rootAt P θ < β) :
    tilted P θ β < 0 := by
  by_contra hcon
  exact absurd (le_csSup (bddAbove_rootSet P θ) ⟨hβ, not_lt.mp hcon⟩) (not_le.2 hlt)

/-! ### The asymptotic slope, and the sign of the gap it controls

The exponent's asymptotic slope `binf = lim_{β→∞} P β / β` is the second
endpoint datum, alongside `P 0`. Convexity alone bounds every right derivative
by it (`rightDeriv_le_asymptSlope`); and the gap is nonnegative wherever the
exponent dominates its own asymptotic tangent (`gap_nonneg_of_asymptSlope`).

A bare `IsPressure` does NOT force `β·binf ≤ P β`: an exponent satisfying the bundle may sit below
its asymptotic tangent far out (for example `P β = 1 − 2·log(1+β)`, positive at `0`, negative at
`1`, with asymptotic slope `0` and `P β < 0` for `β > e^{1/2} − 1`), and then the gap can be
negative there. So the nonnegativity of the gap is not a convexity fact — it needs the comparison
`β·binf ≤ P β`, taken here as a hypothesis.
-/

/-- **Convexity bounds the right derivative by the asymptotic slope.** The difference quotients from
`β` are non-decreasing in the far endpoint and converge to the asymptotic slope, so the right
derivative — the smallest of them — is at most that slope. Here `P` is convex on `[0, ∞)`, `P x / x`
tends to a limit `binf` as `x` grows, and `0 < β`. -/
theorem rightDeriv_le_asymptSlope (h : ConvexOn ℝ (Set.Ici 0) P) {binf : ℝ}
    (hasym : Filter.Tendsto (fun x => P x / x) Filter.atTop (nhds binf)) (hβ : 0 < β) :
    rightDeriv P β ≤ binf := by
  have hone : Filter.Tendsto (fun y : ℝ => P β / y) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  have htwo : Filter.Tendsto (fun y : ℝ => β / y) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  have hthree : Filter.Tendsto (fun y : ℝ => (P y / y - P β / y) / (1 - β / y))
      Filter.atTop (nhds ((binf - 0) / (1 - 0))) :=
    (hasym.sub hone).div (tendsto_const_nhds.sub htwo) (by norm_num)
  rw [sub_zero, sub_zero, div_one] at hthree
  have hlim : Filter.Tendsto (fun y : ℝ => (P y - P β) / (y - β)) Filter.atTop
      (nhds binf) := by
    refine hthree.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop β, Filter.eventually_gt_atTop (0 : ℝ)]
      with y hy hy0
    have hyne : y ≠ 0 := ne_of_gt hy0
    have hdne : y - β ≠ 0 := by intro hc; apply absurd hy; simp; linarith
    field_simp
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop β] with y hy
  have hs := h.rightDeriv_le_slope_of_mem_interior
    (by rwa [interior_Ici, Set.mem_Ioi]) (Set.mem_Ici.2 (by linarith)) hy
  rwa [slope_def_field] at hs

/-- **The gap is nonnegative where the exponent dominates its asymptotic tangent.** The hypothesis
`β·binf ≤ P β` is a statement about the family, not a consequence of convexity. Here `0 < β` and the
right derivative at `β` is at most `binf`. -/
theorem gap_nonneg_of_asymptSlope {binf : ℝ} (hβ : 0 < β)
    (hslope : rightDeriv P β ≤ binf) (hdom : β * binf ≤ P β) : 0 ≤ gap P β := by
  simp only [gap]
  nlinarith [hslope, hdom, hβ]

/-- **Convexity bounds the left slope by the asymptotic slope too** — it lies below the right slope,
which the asymptotic slope already bounds. Here `P` is convex on `[0, ∞)`, `P x / x` tends to a
limit `binf` as `x` grows, and `0 < β`. -/
theorem leftDeriv_le_asymptSlope (h : ConvexOn ℝ (Set.Ici 0) P) {binf : ℝ}
    (hasym : Filter.Tendsto (fun x => P x / x) Filter.atTop (nhds binf)) (hβ : 0 < β) :
    leftDeriv P β ≤ binf :=
  (leftDeriv_le_rightDeriv h hβ).trans (rightDeriv_le_asymptSlope h hasym hβ)

/-! ### The left gap at the exponent `1`

At `β = 1` the left gap is nonnegative once the asymptotic slope lies between the
left slope and the value there, and it is bounded above by the counting rate
`P 0`. -/

/-- **The left gap at `1` is nonnegative** once the asymptotic slope is caught
between the left slope at `1` and the value there. -/
theorem gapLeft_one_nonneg_of_asymptSlope {binf : ℝ} (hslope : leftDeriv P 1 ≤ binf)
    (hb : binf ≤ P 1) : 0 ≤ gapLeft P 1 := by
  simp only [gapLeft, one_mul]
  linarith

/-- **The left gap at `1` is at most the counting rate.** The left tangent at `1`, read at `β = 0`,
is the left gap. Here `P` is convex on `[0, ∞)`. -/
theorem gapLeft_one_le_apply_zero (h : ConvexOn ℝ (Set.Ici 0) P) : gapLeft P 1 ≤ P 0 := by
  have htan := leftTangent_one_le_apply h (le_refl (0 : ℝ)) zero_le_one
  norm_num at htan
  simp only [gapLeft, one_mul]
  linarith

/-- **A positive left gap forces a positive counting rate.** Here `P` is convex on `[0, ∞)`. -/
theorem apply_zero_pos_of_gapLeft_one_pos (h : ConvexOn ℝ (Set.Ici 0) P)
    (hpos : 0 < gapLeft P 1) : 0 < P 0 :=
  lt_of_lt_of_le hpos (gapLeft_one_le_apply_zero h)

/-! ### Nonnegativity bounds the root from below -/

/-- A parameter of `[0,1]` at which the tilted exponent is nonnegative is at
most the root. -/
theorem le_rootAt_of_tilted_nonneg (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hval : 0 ≤ tilted P θ β) : β ≤ rootAt P θ :=
  le_csSup (bddAbove_rootSet P θ) ⟨hβ, hval⟩

open ConvexPressure in
/-- **The left tangent at a positive order, read at `0`, lies below the value at `0`.** Every
difference quotient from the left at `β` is at most the left slope there, and the quotient taken
from `0` is one of them. No bundle is needed: convexity on the closed half-line is the whole
hypothesis. -/
theorem gapLeft_le_apply_zero {P : ℝ → ℝ} {β : ℝ}
    (h : ConvexOn ℝ (Set.Ici (0 : ℝ)) P) (hβ : (0 : ℝ) < β) :
    ConvexPressure.gapLeft P β ≤ P (0 : ℝ) := by
  have hslope : slope P 0 β ≤ derivWithin P (Set.Iio β) β :=
    h.slope_le_leftDeriv_of_mem_interior Set.self_mem_Ici
      (by rwa [interior_Ici, Set.mem_Ioi]) hβ
  rw [slope_def_field, sub_zero, div_le_iff₀ hβ] at hslope
  simp only [gapLeft, leftDeriv]
  linarith

open ConvexPressure in
/-- **The intercept differentiates to `−β·P″(β)`.** Where the exponent is differentiable on a
neighbourhood of `β` its right slope is its derivative there, so the intercept is
`x ↦ P(x) − x·P′(x)` on that neighbourhood; the product rule then cancels the two copies of the
slope and leaves `−β` times the derivative of the slope. -/
theorem hasDerivAt_gap {P : ℝ → ℝ} {β d₂ : ℝ}
    (hdiff : ∀ᶠ (x : ℝ) in nhds β, DifferentiableAt ℝ P x) (hd₂ : HasDerivAt (deriv P) d₂ β) :
    HasDerivAt (ConvexPressure.gap P) (-β * d₂) β := by
  have hP : DifferentiableAt ℝ P β := hdiff.self_of_nhds
  have hmain : HasDerivAt (fun x => P x - x * deriv P x)
      (deriv P β - (1 * deriv P β + β * d₂)) β :=
    hP.hasDerivAt.sub ((hasDerivAt_id β).mul hd₂)
  have hcongr : (gap P) =ᶠ[𝓝 β] fun x => P x - x * deriv P x := by
    filter_upwards [hdiff] with x hx
    rw [gap, rightDeriv_eq_of_hasDerivAt hx.hasDerivAt]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  have : deriv P β - (1 * deriv P β + β * d₂) = -β * d₂ := by ring
  rwa [this] at hmain

open ConvexPressure in
/-- **Convexity signs the second derivative**: `0 ≤ d₂`. Here `P` is convex on `[0, ∞)`, `0 < β`,
`P` is differentiable near `β` and `d₂` is the derivative of `P′` at `β`. The slope of a convex
exponent is non-decreasing on the positive orders, so every difference quotient of the slope at an
interior order is nonnegative, and so is their limit. -/
theorem nonneg_of_hasDerivAt_deriv {P : ℝ → ℝ} {β d₂ : ℝ}
    (h : ConvexOn ℝ (Set.Ici (0 : ℝ)) P) (hβ : (0 : ℝ) < β)
    (hdiff : ∀ᶠ (x : ℝ) in nhds β, DifferentiableAt ℝ P x) (hd₂ : HasDerivAt (deriv P) d₂ β) : (0 :
    ℝ) ≤ d₂ := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd₂
  refine ge_of_tendsto hslope ?_
  have hnear : ∀ᶠ x in 𝓝 β, DifferentiableAt ℝ P x ∧ 0 < x :=
    hdiff.and (eventually_gt_nhds hβ)
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with x hx hxne
  have hxd : DifferentiableAt ℝ P x := hx.1
  have hx0 : 0 < x := hx.2
  have hrx : rightDeriv P x = deriv P x := rightDeriv_eq_of_hasDerivAt hxd.hasDerivAt
  have hrβ : rightDeriv P β = deriv P β :=
    rightDeriv_eq_of_hasDerivAt hdiff.self_of_nhds.hasDerivAt
  rcases lt_or_gt_of_ne (show x ≠ β from hxne) with hlt | hlt
  · have hmono : rightDeriv P x ≤ rightDeriv P β :=
      rightDeriv_monotoneOn h hx0 hβ hlt.le
    rw [slope_def_field]
    rw [hrx, hrβ] at hmono
    exact div_nonneg_iff.2 (Or.inr ⟨by linarith, by linarith⟩)
  · have hmono : rightDeriv P β ≤ rightDeriv P x :=
      rightDeriv_monotoneOn h hβ hx0 hlt.le
    rw [slope_def_field]
    rw [hrx, hrβ] at hmono
    exact div_nonneg (by linarith) (by linarith)

open ConvexPressure in
/-- **A strictly steeper tangent further out makes the intercept at one strictly positive.** The
tangent at `x > 1` lies below the exponent, so read at `1` it gives `h(x) ≤ P(1) − P′(x)`, `h` the
gap and `P′` the right slope; a slope at `x` strictly above the slope at `1` therefore puts `h(x)`
strictly below `h(1)`, and a nonnegative `h(x)` finishes it. Here `P` is convex on `[0, ∞)`. -/
theorem gap_one_pos_of_rightDeriv_lt {P : ℝ → ℝ} (h : ConvexOn ℝ (Set.Ici (0 : ℝ)) P)
    {x : ℝ} (hx : (1 : ℝ) < x) (hgap : (0 : ℝ) ≤ ConvexPressure.gap P x)
    (hslope : ConvexPressure.rightDeriv P (1 : ℝ) <
      ConvexPressure.rightDeriv P x) :
    (0 : ℝ) < ConvexPressure.gap P (1 : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
  have hchord : slope P 1 x ≤ derivWithin P (Set.Iio x) x :=
    h.slope_le_leftDeriv_of_mem_interior (Set.mem_Ici.2 zero_le_one)
      (by rw [interior_Ici]; exact Set.mem_Ioi.2 hx0) hx
  have hlr : derivWithin P (Set.Iio x) x ≤ rightDeriv P x :=
    leftDeriv_le_rightDeriv h hx0
  have hden : (0 : ℝ) < x - 1 := by linarith
  rw [slope_def_field, div_le_iff₀ hden] at hchord
  simp only [gap, one_mul] at hgap ⊢
  nlinarith [hchord, hlr, hgap, hslope]

open ConvexPressure in
/-- **A strictly positive right-continuous curvature at the order one supplies a strictly steeper
tangent just past it.** Continuity from the right carries the strict positivity of the second
derivative to a whole right neighbourhood; there the slope is strictly increasing, so any order in
that neighbourhood has a strictly steeper tangent than the order one. The second derivative is read
within the interval the hypotheses are stated on, so nothing is assumed to the left of one. Here
`0 < η` and `P` is twice differentiable on `[1, 1 + η)`. -/
theorem exists_rightDeriv_one_lt {P : ℝ → ℝ} {η : ℝ} (hη : (0 : ℝ) < η)
    (hdiff : DifferentiableOn ℝ P (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
    (hdiff₂ : DifferentiableOn ℝ (derivWithin P (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
      (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
    (hpos : (0 : ℝ) < derivWithin (derivWithin P (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
      (Set.Ico (1 : ℝ) ((1 : ℝ) + η)) (1 : ℝ))
    (hcont : ContinuousWithinAt (derivWithin (derivWithin P (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
      (Set.Ico (1 : ℝ) ((1 : ℝ) + η))) (Set.Ico (1 : ℝ) ((1 : ℝ) + η)) (1 : ℝ)) :
    ∃ x ∈ Set.Ioo (1 : ℝ) ((1 : ℝ) + η), ConvexPressure.rightDeriv P (1 : ℝ)
    < ConvexPressure.rightDeriv P x := by
  have hone : (1 : ℝ) ∈ Set.Ico 1 (1 + η) := ⟨le_rfl, by linarith⟩
  have hIoo : ∀ x ∈ Set.Ioo (1 : ℝ) (1 + η), Set.Ico 1 (1 + η) ∈ 𝓝 x := by
    intro x hx
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => ⟨le_of_lt hy.1, hy.2⟩
  -- the second derivative stays positive on a right neighbourhood
  have hev : ∀ᶠ x in 𝓝[Set.Ico 1 (1 + η)] (1 : ℝ),
      0 < derivWithin (derivWithin P (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η)) x :=
    hcont (lt_mem_nhds hpos)
  obtain ⟨U, hUopen, hUmem, hsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUopen 1 hUmem
  set b : ℝ := 1 + min (ε / 2) (η / 2) with hb
  have hεη : 0 < min (ε / 2) (η / 2) := lt_min (by linarith) (by linarith)
  have hb1 : 1 < b := by simp only [hb]; linarith
  have hbη : b < 1 + η := by
    simp only [hb]
    have : min (ε / 2) (η / 2) ≤ η / 2 := min_le_right _ _
    linarith
  have hsubI : Set.Icc 1 b ⊆ Set.Ico 1 (1 + η) := fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 hbη⟩
  have hposOn : ∀ y ∈ Set.Icc (1 : ℝ) b,
      0 < derivWithin (derivWithin P (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η)) y := by
    intro y hy
    refine hsub ⟨hball ?_, hsubI hy⟩
    have hle : min (ε / 2) (η / 2) ≤ ε / 2 := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    have := hy.2
    simp only [hb] at this
    linarith
  -- the slope is strictly increasing there
  have hmono : StrictMonoOn (derivWithin P (Set.Ico 1 (1 + η))) (Set.Icc 1 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 b)
      (hdiff₂.continuousOn.mono hsubI) fun y hy => ?_
    rw [interior_Icc] at hy
    have hyI : y ∈ Set.Ioo (1 : ℝ) (1 + η) := ⟨hy.1, lt_trans hy.2 hbη⟩
    have hderiv := derivWithin_of_mem_nhds
      (f := derivWithin P (Set.Ico 1 (1 + η))) (hIoo y hyI)
    rw [← hderiv]
    exact hposOn y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  -- the slope at one is the one-sided slope
  have hrone : rightDeriv P 1 = derivWithin P (Set.Ico 1 (1 + η)) 1 := by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi 1)
    refine ((hdiff 1 hone).hasDerivWithinAt).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT (show (1:ℝ) < 1 + η by linarith))
      fun y hy => ⟨le_of_lt hy.1, hy.2⟩
  refine ⟨(1 + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hmem : (1 + b) / 2 ∈ Set.Ioo (1 : ℝ) (1 + η) := ⟨by linarith, by linarith⟩
  have hrx : rightDeriv P ((1 + b) / 2) = derivWithin P (Set.Ico 1 (1 + η)) ((1 + b) / 2) := by
    have hdx : DifferentiableAt ℝ P ((1 + b) / 2) :=
      (hdiff _ ⟨by linarith, by linarith⟩).differentiableAt (hIoo _ hmem)
    rw [rightDeriv_eq_of_hasDerivAt hdx.hasDerivAt,
      derivWithin_of_mem_nhds (hIoo _ hmem)]
  rw [hrone, hrx]
  exact hmono (Set.mem_Icc.2 ⟨le_rfl, le_of_lt hb1⟩)
    (Set.mem_Icc.2 ⟨by linarith, by linarith⟩) (by linarith)

open scoped BigOperators ENNReal in
/-- **A convex function lies above its tangent line**: if `f` is convex on `ℝ` and has
derivative `d` at `x`, then `f x + d·(y − x) ≤ f y` for every `y`. -/
theorem add_mul_sub_le_of_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x d : ℝ} (hd : HasDerivAt f d x) (y : ℝ) : f x + d * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hf.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    linarith
  · simp
  · have h := hf.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at h
    nlinarith

open scoped BigOperators ENNReal in
/-- **The Legendre reading of the tangent intercept**: for `f` convex on `ℝ` with derivative `d`
at `β`, the intercept `f(β) − β·f′(β)` of the tangent at `β` is minus the conjugate
`f*(d) = sup_{β'} (d·β' − f(β'))`, the supremum taken in `EReal` over all real orders (and
attained at `β`). -/
theorem coe_gap_eq_neg_iSup {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {β d : ℝ}
    (hd : HasDerivAt f d β) : (↑(ConvexPressure.gap f β) : EReal) = -⨆ β',
    (↑(d * β') : EReal) - (↑(f β') : EReal) := by
  have hsup : (⨆ β' : ℝ, (((d * β' : ℝ) : EReal) - (f β' : EReal))) =
      ((d * β - f β : ℝ) : EReal) := by
    apply le_antisymm
    · refine iSup_le fun β' => ?_
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have := add_mul_sub_le_of_hasDerivAt hf hd β'
      linarith
    · refine le_trans (le_of_eq ?_) (le_iSup _ β)
      rw [EReal.coe_sub]
  rw [hsup, ConvexPressure.gap_eq_of_hasDerivAt hd, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
  ring

open scoped BigOperators ENNReal in
/-- **Two-sided tangent control at a point of differentiability**: if `P` has derivative `D` at
`1`, then for every `c > 0` some `δ ∈ (0, 1)` has `P(1 − δ) − P(1) ≤ −δ·D + c·δ` and
`P(1 + δ) − P(1) ≤ δ·D + c·δ`. -/
theorem exists_delta_of_hasDerivAt {P : ℝ → ℝ} {D : ℝ}
    (hD : HasDerivAt P D (1 : ℝ)) {c : ℝ} (hc : (0 : ℝ) < c) : ∃ δ, (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ P
    ((1 : ℝ) - δ) - P (1 : ℝ) ≤ -(δ * D) + c * δ ∧ P ((1 : ℝ) + δ) - P (1 : ℝ) ≤ δ * D + c * δ := by
  have h := hD.isLittleO.def hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (ρ / 2) (1 / 2), lt_min (half_pos hρ) one_half_pos,
    lt_of_le_of_lt (min_le_right _ _) one_half_lt_one, ?_, ?_⟩
  · set δ := min (ρ / 2) (1 / 2) with hδ
    have hδpos : 0 < δ := lt_min (half_pos hρ) one_half_pos
    have hdist : dist (1 - δ) 1 < ρ := by
      rw [Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
    have hb := hball hdist
    simp only [Real.norm_eq_abs, smul_eq_mul, show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg,
      abs_of_pos hδpos] at hb
    have := (abs_le.1 hb).2
    linarith
  · set δ := min (ρ / 2) (1 / 2) with hδ
    have hδpos : 0 < δ := lt_min (half_pos hρ) one_half_pos
    have hdist : dist (1 + δ) 1 < ρ := by
      rw [Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
    have hb := hball hdist
    simp only [Real.norm_eq_abs, smul_eq_mul, show (1 : ℝ) + δ - 1 = δ by ring,
      abs_of_pos hδpos] at hb
    have := (abs_le.1 hb).2
    linarith

open scoped BigOperators ENNReal in
/-- At a point of differentiability the left derivative is the derivative. -/
theorem leftDeriv_eq_of_hasDerivAt {f : ℝ → ℝ} {c x : ℝ} (h : HasDerivAt f c x) :
    ConvexPressure.leftDeriv f x = c :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)

open scoped BigOperators ENNReal in
/-- **One-sided tangent control at order one**: if `P` has left derivative `D₋` and right
derivative `D₊` at `1`, then for every `c > 0` some `δ ∈ (0, 1)` has
`P(1 − δ) − P(1) ≤ −δ·D₋ + c·δ` and `P(1 + δ) − P(1) ≤ δ·D₊ + c·δ`. -/
theorem exists_delta_of_hasDerivWithinAt {P : ℝ → ℝ} {Dm Dp : ℝ}
    (hm : HasDerivWithinAt P Dm (Set.Iio (1 : ℝ)) (1 : ℝ))
    (hp : HasDerivWithinAt P Dp (Set.Ioi (1 : ℝ)) (1 : ℝ)) {c : ℝ} (hc : (0 : ℝ) < c) : ∃ δ, (0 : ℝ)
    < δ ∧ δ < (1 : ℝ) ∧ P ((1 : ℝ) - δ) - P (1 : ℝ) ≤ -(δ * Dm) + c * δ ∧ P ((1 : ℝ) + δ) - P (1 :
    ℝ) ≤ δ * Dp + c * δ := by
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hm.isLittleO.def hc))
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hp.isLittleO.def hc))
  set δ := min (min ρ₁ ρ₂ / 2) (1 / 2) with hδ
  have hδpos : 0 < δ := lt_min (half_pos (lt_min hρ₁ hρ₂)) one_half_pos
  have hδρ : δ < min ρ₁ ρ₂ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hρ₁ hρ₂))
  refine ⟨δ, hδpos, lt_of_le_of_lt (min_le_right _ _) one_half_lt_one, ?_, ?_⟩
  · have hdist : dist (1 - δ) 1 < ρ₁ := by
      rw [Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]
      exact lt_of_lt_of_le hδρ (min_le_left _ _)
    have hb := hb₁ hdist (show (1 : ℝ) - δ < 1 by linarith)
    simp only [Real.norm_eq_abs, smul_eq_mul, show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg,
      abs_of_pos hδpos] at hb
    have := (abs_le.1 hb).2
    linarith
  · have hdist : dist (1 + δ) 1 < ρ₂ := by
      rw [Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδpos]
      exact lt_of_lt_of_le hδρ (min_le_right _ _)
    have hb := hb₂ hdist (show (1 : ℝ) < 1 + δ by linarith)
    simp only [Real.norm_eq_abs, smul_eq_mul, show (1 : ℝ) + δ - 1 = δ by ring,
      abs_of_pos hδpos] at hb
    have := (abs_le.1 hb).2
    linarith

end ConvexPressure

namespace ConvexPressure

open Topology in
open scoped ENNReal in
/-- **A linear term does not move the left tangent intercept** of a convex function: adding
`β ↦ β·c` to a function convex on the line leaves `f(b) − b·f′_−(b)` unchanged. -/
theorem gapLeft_add_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c b : ℝ) : ConvexPressure.gapLeft
    (fun β ↦ f β + β * c) b = ConvexPressure.gapLeft f b := by
  have hd := hf.hasDerivWithinAt_leftDeriv_of_mem_interior (x := b) (by simp)
  have hlin : HasDerivWithinAt (fun β : ℝ => β * c) c (Set.Iio b) b := by
    simpa using ((hasDerivAt_id b).mul_const c).hasDerivWithinAt
  have hsum := hd.add hlin
  have hder : ConvexPressure.leftDeriv (fun β => f β + β * c) b
      = ConvexPressure.leftDeriv f b + c := by
    rw [ConvexPressure.leftDeriv, ConvexPressure.leftDeriv]
    exact hsum.derivWithin (uniqueDiffWithinAt_Iio b)
  rw [ConvexPressure.gapLeft, ConvexPressure.gapLeft, hder]
  ring

end ConvexPressure
