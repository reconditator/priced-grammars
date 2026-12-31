/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.Convex.PressureLeftTangent
import PricedGrammars.DerivationLaw.Census.PressureSlopeRatio
import PricedGrammars.DerivationLaw.Census.PressureWeightForm

/-!
# The tangent intercept of the census pressure, and what it bounds

At a drawn row assignment and a start rule, the census pressure `𝒫` has at each order
a tangent intercept `h(β) = 𝒫(β) − β·𝒫′(β)` — the value at order zero of the tangent taken at `β`
— read from the right by the built `tangentIntercept` and from the left at order one by
`leftTangentIntercept`. This file collects what that intercept is worth: where it sits, how it
moves, when it is strictly positive, and the lower bound it gives for the discovery exponent.

Three inputs meet here. The shape of the pressure at a drawn assignment where the census grows —
finite, convex, non-increasing, with a strictly negative value at order one — is the weight-form
theory. The convex-analysis facts about the intercept — its ceiling, its derivative, its curvature
test — are stated for an arbitrary convex exponent. The one quantitative input that neither supplies
is that the pressure dominates its own asymptote, `β·b_∞ ≤ 𝒫(β)`, which comes from the power-mean
monotonicity of the grade sums; it is what makes the intercept nonnegative at every order, and with
it the whole picture closes:

* the intercept is caught between `0` and the census growth rate at every nonnegative order where
  the pressure is differentiable;
* it is non-increasing, with derivative `−β·𝒫″(β)`;
* it is at least the mass gap `𝒫(1) − b_∞` at every order of `[0,1]` where the pressure is
  differentiable, and strictly positive at order one as soon as the pressure curves there;
* at an interior discovery exponent, where the pressure vanishes, it is the exponent times the
  slope, and both one-sided readings of that product are strictly positive;
* read from the left at order one it bounds the discovery exponent below by `h_−/(h_− + r)`, which
  is `1 − r/λ(1)`.

The last bound is what makes a family of grammars whose decay rates vanish, with the left intercept
staying above a fixed positive level, have discovery exponents tending to one.

## Main results

* `Skeleton.tangentIntercept_nonneg_of_hasDerivAt`, `Skeleton.tangentIntercept_le_censusGrowth` — at
  a nonnegative order the intercept is at most the census growth rate, and it is nonnegative where
  the pressure is differentiable.
* `Skeleton.hasDerivAt_tangentIntercept` — its derivative is `−β·𝒫″(β)`, and is nonpositive.
* `Skeleton.exists_asymptSlope_le_tangentIntercept` — the asymptotic slope exists, the mass gap is
  nonnegative, and the intercept is at least the mass gap at every order of `[0,1]` where the
  pressure is differentiable.
* `Skeleton.tangentIntercept_one_pos_of_curvature` — a strictly positive right-continuous curvature
  at order one makes the intercept strictly positive there, where the pressure is finite and twice
  differentiable just past one.
* `Skeleton.tangentIntercept_discoveryExponent`, `Skeleton.discoveryExponent_mul_slope_pos` — the
  intercept at an interior discovery exponent, in the differentiable and in the one-sided readings.
* `Skeleton.pressure_shape_of_censusGrowth_pos` — the whole shape of the pressure under a
  positive census growth rate, ending in the lower bound on the discovery exponent.
* `Skeleton.leftTangentIntercept_of_tie` — the tie: the left derivative at order one is the least of
  the tied branches' derivatives and the left intercept is the greatest of their intercepts.
* `Skeleton.tendsto_discoveryExponent_atTop_one` — along a family whose decay rates vanish with left
  intercepts at or above a fixed positive level, the discovery exponents tend to one.
* `Skeleton.tangentIntercept_nonneg_of_eventually_finite`,
  `Skeleton.tangentIntercept_le_censusGrowth_of_eventually_finite`,
  `Skeleton.hasDerivAt_tangentIntercept_of_isDrawnRows`,
  `Skeleton.exists_asymptSlope_le_tangentIntercept_of_isDrawnRows`,
  `Skeleton.tangentIntercept_one_pos_of_curvature_of_isDrawnRows`,
  `Skeleton.tangentIntercept_discoveryExponent_of_isDrawnRows`,
  `Skeleton.discoveryExponent_mul_slope_pos_of_isDrawnRows`,
  `Skeleton.pressure_shape_of_censusGrowth_pos_of_isDrawnRows` — the tangent-intercept bounds
  at drawn rows on a skeleton.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, tilts or normalises a law: the rows are the caller's,
  and every quantity read is a functional of the census the rows already determine.
* **The junk value is carried, not hidden.** The real reading of the pressure is `toReal` of a
  growth rate that is `⊥` on a cycle-free reach; every statement in `ℝ` about the census therefore
  carries either a reachable cycle, or a hypothesis that forces one (an order where the growth rate
  is finite, or a positive census growth rate).
* **Differentiability is a hypothesis wherever a derivative is read.** Nothing here claims
  the pressure is differentiable; the statements about the derivative carry the differentiability
  they use, and the one-sided statements carry none.
* **The family in the limit statement has no common skeleton.** The rule type, the skeleton, the
  rows and the start all vary with the index; only the two numerical hypotheses are shared.

## Scope

1. **No spectral reading and no rate.** The pressure is not identified with the logarithm of a
   spectral radius, and no speed of convergence is claimed anywhere.
2. **The mass-gap bound is on `[0,1]`.** The lower bound `𝒫(1) − b_∞ ≤ h(β)` is stated on the unit
   interval; it fails at large orders (`SlopeGapWitness.slope_gap_witness`).
3. **No converse to the curvature test.** A vanishing intercept at order one is not shown to force
   any flatness; the implication runs one way.
4. **Uniformity in the family statement is a hypothesis.** The limit statement assumes a fixed
   positive level below the left intercepts; nothing is claimed when that level is not available.
5. **Nothing about ambiguity or about strings.** Everything is about derivations of the skeleton.

## Tags

skeleton, census, pressure, tangent intercept, discovery exponent, decay rate, curvature
-/

@[expose] public section

open Filter Set

open scoped Topology ENNReal

namespace PricedGrammars

namespace Skeleton

open ConvexPressure DerivationLaw PressureWeightForm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Two readings of the reachable cycle -/

/-! ### The intercept lies between zero and the census growth rate -/

/-- **The tangent intercept is nonnegative** at every nonnegative order where the pressure is
differentiable. At order zero it is the census growth rate itself, which a reachable cycle keeps
nonnegative; past it the pressure dominates its own asymptote and the slope is below the asymptotic
slope, which is exactly the two-sided squeeze the intercept needs. Here `Q` is priced rows and
a cyclic component is reachable from `s`. -/
theorem tangentIntercept_nonneg_of_hasDerivAt [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {β d : ℝ} (hβ : 0 ≤ β)
    (hd : HasDerivAt (G.realPressure Q s) d β) : 0 ≤ G.tangentIntercept Q s β := by
  rw [G.tangentIntercept_eq Q s β]
  rcases eq_or_lt_of_le hβ with rfl | hβ0
  · have h0 := mul_log_leastCharge_le_realPressure hQ hcyc 0
    simp only [abs_zero, zero_mul] at h0
    simpa [gap] using h0
  · obtain ⟨binf, htend, hdom⟩ := exists_asymptSlope hQ hcyc
    exact gap_nonneg_of_asymptSlope hβ0
      (rightDeriv_le_asymptSlope (convexOn_realPressure_Ici hQ hcyc) htend hβ0)
      (hdom β hβ0)

/-- **The tangent intercept is at most the census growth rate** at every nonnegative order: the
tangent at `β`, read at order zero, lies below the pressure there. Here `Q` is priced rows and
a cyclic component is reachable from `s`. -/
theorem tangentIntercept_le_censusGrowth [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {β : ℝ} (hβ : 0 ≤ β) :
    ((G.tangentIntercept Q s β : ℝ) : EReal) ≤ G.censusGrowth Q s := by
  have hconv := convexOn_realPressure_Ici hQ hcyc
  have hle : G.tangentIntercept Q s β ≤ G.realPressure Q s 0 := by
    rw [G.tangentIntercept_eq Q s β]
    rcases eq_or_lt_of_le hβ with rfl | hβ0
    · simp [gap]
    · exact le_trans (gap_le_gapLeft hconv hβ0) (gapLeft_le_apply_zero hconv hβ0)
  rw [G.censusGrowth_eq Q s, ← coe_realPressure hQ hcyc 0]
  exact_mod_cast hle

/-! ### The derivative of the intercept -/

/-- **The tangent intercept differentiates to `−β·𝒫″(β)`, and that is nonpositive.** Where the
pressure is differentiable on a neighbourhood its right slope is its derivative, so the intercept is
`x ↦ 𝒫(x) − x·𝒫′(x)` there; convexity signs the second derivative, and the order is nonnegative.
Here `Q` is priced rows, the pressure is finite near `β` and its derivative is differentiable
at `β`. -/
theorem hasDerivAt_tangentIntercept [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    {β d₂ : ℝ} (hβ : 0 ≤ β)
    (hev : ∀ᶠ β' in 𝓝 β, (G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) ∧
      DifferentiableAt ℝ (G.realPressure Q s) β')
    (hd₂ : HasDerivAt (deriv (G.realPressure Q s)) d₂ β) :
    HasDerivAt (G.tangentIntercept Q s) (-β * d₂) β ∧ -β * d₂ ≤ 0 := by
  have hcyc : ¬ Condensation.IsAcyclicBelow G s :=
    not_isAcyclicBelow_of_eventually_ne_bot hQ (hev.mono fun _ h => h.1)
  have hdiff : ∀ᶠ x in 𝓝 β, DifferentiableAt ℝ (G.realPressure Q s) x := hev.mono fun _ h => h.2
  have hfun : G.tangentIntercept Q s = gap (G.realPressure Q s) :=
    funext (G.tangentIntercept_eq Q s)
  refine ⟨hfun ▸ hasDerivAt_gap hdiff hd₂, ?_⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ0
  · simp
  · have hd2 : 0 ≤ d₂ :=
      nonneg_of_hasDerivAt_deriv (convexOn_realPressure_Ici hQ hcyc) hβ0 hdiff hd₂
    nlinarith

/-! ### The mass gap -/

/-- **The asymptotic slope exists, does not exceed the value at order one, and the mass gap it
determines is a lower bound for the intercept at every order of the unit interval where the pressure
is differentiable.** The chord from `β` to `1` has slope at most the asymptotic slope, and the
tangent at `β` is no steeper either; the two inequalities add up to the mass gap. Here `Q` is priced
rows and a cyclic component is reachable from `s`. -/
theorem exists_asymptSlope_le_tangentIntercept [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ binf : ℝ, Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 binf) ∧
      0 ≤ G.realPressure Q s 1 - binf ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ d : ℝ, HasDerivAt (G.realPressure Q s) d β →
        G.realPressure Q s 1 - binf ≤ G.tangentIntercept Q s β := by
  obtain ⟨binf, htend, hdom⟩ := exists_asymptSlope hQ hcyc
  have hconv := convexOn_realPressure_Ici hQ hcyc
  refine ⟨binf, htend, by linarith [hdom 1 one_pos], ?_⟩
  rintro β ⟨hβ0, hβ1⟩ d hd
  rw [G.tangentIntercept_eq Q s β, gap_eq_of_hasDerivAt hd]
  have hchord : G.realPressure Q s 1 - binf * (1 - β) ≤ G.realPressure Q s β := by
    rcases hβ1.lt_or_eq with hlt | heq
    · have hL : leftDeriv (G.realPressure Q s) 1 ≤ binf :=
        leftDeriv_le_asymptSlope hconv htend one_pos
      have hslope := hconv.slope_le_leftDeriv_of_mem_interior (Set.mem_Ici.2 hβ0)
        (by rw [interior_Ici]; exact Set.mem_Ioi.2 one_pos) hlt
      rw [slope_def_field, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - β)] at hslope
      have : derivWithin (G.realPressure Q s) (Set.Iio 1) 1 = leftDeriv (G.realPressure Q s) 1 :=
        rfl
      rw [this] at hslope
      nlinarith [hslope, hL]
    · subst heq
      simp
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · simp only [zero_mul, sub_zero]
    linarith
  · have hdb : d ≤ binf := by
      rw [← rightDeriv_eq_of_hasDerivAt hd]
      exact rightDeriv_le_asymptSlope hconv htend hβpos
    nlinarith [hchord, mul_le_mul_of_nonneg_left hdb hβ0]

/-! ### The curvature test at order one -/

/-- **A strictly positive right-continuous curvature just past order one makes the intercept
strictly positive there.** The curvature makes the slope strictly increase, so some order past one
has a strictly steeper tangent; the intercept there is nonnegative, and an intercept at one that
exceeds it strictly is strictly positive. Here `Q` is priced rows, and on some interval `[1, 1 + η)`
with `η > 0` the pressure is finite and twice differentiable. -/
theorem tangentIntercept_one_pos_of_curvature [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} {η : ℝ}
    (hη : 0 < η)
    (hfin : ∀ β ∈ Set.Ico (1 : ℝ) (1 + η), G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤)
    (hdiff : DifferentiableOn ℝ (G.realPressure Q s) (Set.Ico 1 (1 + η)))
    (hdiff₂ : DifferentiableOn ℝ (derivWithin (G.realPressure Q s) (Set.Ico 1 (1 + η)))
      (Set.Ico 1 (1 + η)))
    (hpos : 0 < derivWithin (derivWithin (G.realPressure Q s) (Set.Ico 1 (1 + η)))
      (Set.Ico 1 (1 + η)) 1)
    (hcont : ContinuousWithinAt (derivWithin (derivWithin (G.realPressure Q s)
      (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η)) 1) :
    0 < G.tangentIntercept Q s 1 := by
  have hone : (1 : ℝ) ∈ Set.Ico (1 : ℝ) (1 + η) := ⟨le_rfl, by linarith⟩
  have hcyc : ¬ Condensation.IsAcyclicBelow G s := by
    intro hacyc
    exact (hfin 1 hone).1 ((pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hacyc 1)
  obtain ⟨x, hx, hslope⟩ := exists_rightDeriv_one_lt hη hdiff hdiff₂ hpos hcont
  have hxI : Set.Ico (1 : ℝ) (1 + η) ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => ⟨le_of_lt hy.1, hy.2⟩
  have hdx : HasDerivAt (G.realPressure Q s) (deriv (G.realPressure Q s) x) x :=
    ((hdiff x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt hxI).hasDerivAt
  have hgapx : 0 ≤ G.tangentIntercept Q s x :=
    tangentIntercept_nonneg_of_hasDerivAt hQ hcyc (by linarith [hx.1]) hdx
  rw [G.tangentIntercept_eq Q s x] at hgapx
  rw [G.tangentIntercept_eq Q s 1]
  exact gap_one_pos_of_rightDeriv_lt (convexOn_realPressure_Ici hQ hcyc) hx.1 hgapx
    hslope

/-! ### The intercept at the discovery exponent -/

/-- **At an interior discovery exponent the pressure vanishes and its slope is strictly negative.**
The exponent is the root of the pressure, and the chord from the root to order one falls, so the
tangent at the root falls at least as fast. Here `Q` is priced rows. -/
theorem realPressure_discoveryExponent_eq_zero [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : 0 < G.discoveryExponent Q s) (h1 : G.discoveryExponent Q s < 1) :
    G.realPressure Q s (G.discoveryExponent Q s) = 0 ∧
      rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) < 0 := by
  have hb := censusGrowth_pos_of_discoveryExponent_pos hQ h0
  have hcyc := not_isAcyclicBelow_of_censusGrowth_pos hQ hb
  obtain ⟨-, -, hroot, -⟩ := discoveryExponent_root hQ hb hcyc
  refine ⟨hroot, ?_⟩
  have hconv := convexOn_realPressure_Ici hQ hcyc
  have hchord : rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ≤
      slope (G.realPressure Q s) (G.discoveryExponent Q s) 1 :=
    hconv.rightDeriv_le_slope_of_mem_interior
      (by rw [interior_Ici]; exact Set.mem_Ioi.2 h0) (Set.mem_Ici.2 zero_le_one) h1
  rw [slope_def_field, hroot, sub_zero] at hchord
  have hP1 : G.realPressure Q s 1 < 0 :=
    realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc
  have hneg : G.realPressure Q s 1 / (1 - G.discoveryExponent Q s) < 0 :=
    div_neg_of_neg_of_pos hP1 (by linarith)
  linarith

/-- **At an interior discovery exponent where the pressure is differentiable, the intercept is the
exponent times the slope, and that product is strictly positive.** Here `Q` is priced rows. -/
theorem tangentIntercept_discoveryExponent [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : 0 < G.discoveryExponent Q s) (h1 : G.discoveryExponent Q s < 1)
    (hdiff : DifferentiableAt ℝ (G.realPressure Q s) (G.discoveryExponent Q s)) :
    G.tangentIntercept Q s (G.discoveryExponent Q s) =
        G.discoveryExponent Q s * G.slopeAtExponent Q s ∧
      0 < G.discoveryExponent Q s * G.slopeAtExponent Q s := by
  obtain ⟨hroot, hneg⟩ := realPressure_discoveryExponent_eq_zero hQ h0 h1
  have hd : HasDerivAt (G.realPressure Q s)
      (deriv (G.realPressure Q s) (G.discoveryExponent Q s)) (G.discoveryExponent Q s) :=
    hdiff.hasDerivAt
  have hrd : rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s)
      = deriv (G.realPressure Q s) (G.discoveryExponent Q s) := rightDeriv_eq_of_hasDerivAt hd
  have hslope : G.slopeAtExponent Q s
      = -deriv (G.realPressure Q s) (G.discoveryExponent Q s) := G.slopeAtExponent_eq Q s
  rw [hrd] at hneg
  refine ⟨?_, ?_⟩
  · rw [G.tangentIntercept_eq Q s (G.discoveryExponent Q s), gap_eq_of_hasDerivAt hd, hroot,
      hslope]
    ring
  · rw [hslope]
    nlinarith

/-- **Both one-sided readings of the exponent times the slope are strictly positive and at most the
census growth rate**, at an interior discovery exponent and with no differentiability: the pressure
vanishes there, so each reading is the corresponding tangent intercept, and each tangent at the
exponent lies below the pressure at order zero. Here `Q` is priced rows. -/
theorem discoveryExponent_mul_slope_pos [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : 0 < G.discoveryExponent Q s) (h1 : G.discoveryExponent Q s < 1) :
    (0 < -G.discoveryExponent Q s *
        rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ∧
      ((-G.discoveryExponent Q s *
        rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) : ℝ) : EReal) ≤
        G.censusGrowth Q s) ∧
    0 < -G.discoveryExponent Q s *
        leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ∧
      ((-G.discoveryExponent Q s *
        leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) : ℝ) : EReal) ≤
        G.censusGrowth Q s := by
  obtain ⟨hroot, hneg⟩ := realPressure_discoveryExponent_eq_zero hQ h0 h1
  have hb := censusGrowth_pos_of_discoveryExponent_pos hQ h0
  have hcyc := not_isAcyclicBelow_of_censusGrowth_pos hQ hb
  have hconv := convexOn_realPressure_Ici hQ hcyc
  have hL : leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ≤
      rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) := leftDeriv_le_rightDeriv hconv h0
  have hgapR : gap (G.realPressure Q s) (G.discoveryExponent Q s)
      = -G.discoveryExponent Q s *
        rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) := by
    rw [gap, hroot]; ring
  have hgapL : gapLeft (G.realPressure Q s) (G.discoveryExponent Q s)
      = -G.discoveryExponent Q s *
        leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) := by
    rw [gapLeft, hroot]; ring
  refine ⟨⟨by nlinarith, ?_⟩, by nlinarith, ?_⟩
  · refine coe_le_censusGrowth hQ hcyc ?_
    rw [← hgapR]
    exact le_trans (gap_le_gapLeft hconv h0) (gapLeft_le_apply_zero hconv h0)
  · refine coe_le_censusGrowth hQ hcyc ?_
    rw [← hgapL]
    exact gapLeft_le_apply_zero hconv h0

/-! ### The left intercept and the lower bound on the discovery exponent -/

/-- **A strictly positive left intercept forces a strictly positive census growth rate.** On a
cycle-free reach the real reading of the pressure is the junk constant, whose left intercept
vanishes; off that case the left tangent at order one, read at order zero, is below the census
growth rate. Here `Q` is priced rows. -/
theorem censusGrowth_pos_of_leftTangentIntercept_pos [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hpos : 0 < G.leftTangentIntercept Q s) :
    0 < G.censusGrowth Q s := by
  have hcyc : ¬ Condensation.IsAcyclicBelow G s := by
    intro hacyc
    have hbot : G.realPressure Q s = fun _ => (0 : ℝ) := by
      funext β
      rw [G.realPressure_apply Q s β,
        (pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hacyc β]
      exact EReal.toReal_bot
    rw [G.leftTangentIntercept_eq Q s, hbot] at hpos
    simp [gapLeft, leftDeriv] at hpos
  have hconv := convexOn_realPressure_Ici hQ hcyc
  have h0 : 0 < G.realPressure Q s 0 := by
    refine apply_zero_pos_of_gapLeft_one_pos hconv ?_
    rwa [← G.leftTangentIntercept_eq Q s]
  rw [G.censusGrowth_eq Q s, ← coe_realPressure hQ hcyc 0]
  exact_mod_cast h0

/-- **The left intercept bounds the discovery exponent below**, by `h_−/(h_− + r)`: the left tangent
at order one vanishes there, and the exponent is the greatest order at which the pressure is still
nonnegative. Here `Q` is priced rows, the census growth rate from the start `s` is positive
and the left tangent intercept `h_−` is nonnegative. -/
theorem le_discoveryExponent_of_leftTangentIntercept_nonneg [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hb : 0 < G.censusGrowth Q s)
    (hnn : 0 ≤ G.leftTangentIntercept Q s) :
    G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s 1) ≤
      G.discoveryExponent Q s := by
  have hcyc := not_isAcyclicBelow_of_censusGrowth_pos hQ hb
  have hP := isPressure_realPressure hQ hb
  have hroot := discoveryExponent_eq_rootAt_zero hQ hb hcyc
  have hct : criticalTilt (G.realPressure Q s) = -G.realPressure Q s 1 := rfl
  rw [G.leftTangentIntercept_eq Q s] at hnn ⊢
  rw [hroot, ← hct]
  exact hP.le_rootAt_zero_of_gapLeft_one_nonneg hnn

/-! ### The shape of the pressure under a positive census growth rate -/

/-- **The whole shape of the pressure where the census grows exponentially.** It is finite at every
order, and convex, non-increasing and continuous on the nonnegative ones; the left tangent at order
one lies below it on the unit interval and its intercept is nonnegative; the decay rate is minus the
value at order one, is strictly positive, and is at most the left slope there; and the discovery
exponent is at least `h_−/(h_− + r)`, which is `1 − r/λ(1)`. Here `Q` is priced rows. -/
theorem pressure_shape_of_censusGrowth_pos [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hb : 0 < G.censusGrowth Q s) :
    (∀ β : ℝ, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) ∧
    ConvexOn ℝ (Set.Ici 0) (G.realPressure Q s) ∧
    AntitoneOn (G.realPressure Q s) (Set.Ici 0) ∧
    ContinuousOn (G.realPressure Q s) (Set.Ici 0) ∧
    (∀ β ∈ Set.Icc (0 : ℝ) 1, G.realPressure Q s 1 +
        leftDeriv (G.realPressure Q s) 1 * (β - 1) ≤ G.realPressure Q s β) ∧
    0 ≤ G.leftTangentIntercept Q s ∧
    G.sizeDecayRate Q s = ((-G.realPressure Q s 1 : ℝ) : EReal) ∧
    0 < -G.realPressure Q s 1 ∧ -G.realPressure Q s 1 ≤ G.leftSlopeAtOne Q s ∧
    G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s 1) ≤
      G.discoveryExponent Q s ∧
    G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s 1) =
      1 - -G.realPressure Q s 1 / G.leftSlopeAtOne Q s := by
  have hcyc := not_isAcyclicBelow_of_censusGrowth_pos hQ hb
  have hconv := convexOn_realPressure_Ici hQ hcyc
  obtain ⟨binf, htend, hdom⟩ := exists_asymptSlope hQ hcyc
  have hnn : 0 ≤ G.leftTangentIntercept Q s := by
    rw [G.leftTangentIntercept_eq Q s]
    exact gapLeft_one_nonneg_of_asymptSlope (leftDeriv_le_asymptSlope hconv htend one_pos)
      (by linarith [hdom 1 one_pos])
  have hr : 0 < -G.realPressure Q s 1 :=
    neg_pos.2 (realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc)
  have hct : criticalTilt (G.realPressure Q s) = -G.realPressure Q s 1 := rfl
  have hlam : G.leftSlopeAtOne Q s = G.leftTangentIntercept Q s + -G.realPressure Q s 1 := by
    rw [G.leftSlopeAtOne_eq Q s, G.leftTangentIntercept_eq Q s, ← hct,
      gapLeft_one_add_criticalTilt (G.realPressure Q s)]
  have hsum : 0 < G.leftTangentIntercept Q s + -G.realPressure Q s 1 := by linarith
  refine ⟨fun β => ⟨pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc β,
      pressure_ne_top_of_isDrawnRows hQ s β⟩, hconv,
    (antitone_realPressure hQ hcyc).antitoneOn _, ?_, ?_, hnn,
    sizeDecayRate_eq_coe_neg_realPressure_one hQ hcyc, hr, ?_,
    le_discoveryExponent_of_leftTangentIntercept_nonneg hQ hb hnn, ?_⟩
  · refine ContinuousOn.mono ((convexOn_realPressure hQ hcyc).continuousOn_interior) ?_
    rw [interior_univ]
    exact Set.subset_univ _
  · rintro β ⟨hβ0, hβ1⟩
    exact leftTangent_one_le_apply hconv hβ0 hβ1
  · rw [hlam]
    linarith
  · rw [hlam]
    field_simp
    ring

/-! ### The tie at order one -/

omit [DecidableEq V] in
/-- **The tie.** Where the pressure agrees, just to the left of order one, with the greatest of
finitely many functions differentiable at one and sharing its value there, the left derivative at
one is the least of their derivatives and the left intercept is the greatest of their intercepts.
Nothing about the skeleton or the rows is used: this is a statement about the pressure as a
function. -/
theorem leftTangentIntercept_of_tie {Q : G.ProdFun} {s : V} (n : ℕ) (f : Fin (n + 1) → ℝ → ℝ)
    (hev : ∀ᶠ β in 𝓝[≤] (1 : ℝ),
      G.realPressure Q s β = Finset.univ.sup' Finset.univ_nonempty (fun i => f i β))
    (hd : ∀ i, DifferentiableAt ℝ (f i) 1) (hval : ∀ i, f i 1 = G.realPressure Q s 1) :
    leftDeriv (G.realPressure Q s) 1 =
        Finset.univ.inf' Finset.univ_nonempty (fun i => deriv (f i) 1) ∧
      G.leftTangentIntercept Q s =
        Finset.univ.sup' Finset.univ_nonempty (fun i => f i 1 - deriv (f i) 1) := by
  have hlt : ∀ᶠ β in 𝓝[<] (1 : ℝ),
      G.realPressure Q s β = Finset.univ.sup' Finset.univ_nonempty (fun i => f i β) :=
    Filter.Eventually.filter_mono (nhdsWithin_mono (1 : ℝ) Set.Iio_subset_Iic_self) hev
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hlt
  have hmax : ∀ β ∈ Set.Ioo a 1, G.realPressure Q s β = ⨆ i, f i β := by
    intro β hβ
    rw [hsub hβ, Finset.sup'_univ_eq_ciSup]
  have hderiv : ∀ i, HasDerivAt (f i) (deriv (f i) 1) 1 := fun i => (hd i).hasDerivAt
  refine ⟨?_, ?_⟩
  · rw [leftDeriv_eq_iInf_of_tie ha hderiv hval hmax, Finset.inf'_univ_eq_ciInf]
  · rw [G.leftTangentIntercept_eq Q s, gapLeft_one_eq_iSup_of_tie ha hderiv hval hmax,
      Finset.sup'_univ_eq_ciSup]

/-! ### Vanishing decay rates with a uniform left intercept -/

/-- **Along a family whose decay rates vanish while the left intercepts stay above a fixed positive
level, the discovery exponents tend to one.** The family has no common skeleton: the rule type, the
skeleton, the rows and the start all vary. Each exponent is at least `h_−/(h_− + r)`, with `h_−` the
left intercept and `r` the decay rate, which the fixed level `h` keeps at or above `h/(h + r)`, and
that tends to one as the decay rate vanishes; no exponent exceeds one. Here every `Q k` is drawn
rows. -/
theorem tendsto_discoveryExponent_atTop_one {W : ℕ → Type*} [∀ k, Fintype (W k)]
    [∀ k, DecidableEq (W k)] (G : ∀ k, Skeleton (W k))
    (Q : ∀ k, (G k).ProdFun) (hQ : ∀ k, Skeleton.IsDrawnRows (G k) (Q k)) (s : ∀ k, W k)
    {h : ℝ} (hh : 0 < h)
    (hr : Tendsto (fun k => (G k).sizeDecayRate (Q k) (s k)) atTop (𝓝 0))
    (hgap : ∀ᶠ k in atTop, h ≤ (G k).leftTangentIntercept (Q k) (s k)) :
    Tendsto (fun k => (G k).discoveryExponent (Q k) (s k)) atTop (𝓝 1) := by
  have hinst : ∀ k, Nonempty ((R : W k) × (G k).Production R) := by
    intro k
    have hcard : 0 < Fintype.card ((G k).Production (s k)) :=
      Nat.pos_of_ne_zero ((G k).n_ne_zero (s k))
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s k, p⟩⟩
  have hQp : ∀ k, (G k).IsProperLaw (Q k) := fun k =>
    Skeleton.isProperLaw_of_isDrawnRows (hQ k)
  have hgood : ∀ᶠ k in atTop, 0 < (G k).censusGrowth (Q k) (s k) ∧
      ¬ Condensation.IsAcyclicBelow (G k) (s k) := by
    filter_upwards [hgap] with k hk
    have := hinst k
    have hb := censusGrowth_pos_of_leftTangentIntercept_pos (hQ k)
      (lt_of_lt_of_le hh hk)
    exact ⟨hb, not_isAcyclicBelow_of_censusGrowth_pos (hQ k) hb⟩
  -- the decay rates, read in the reals
  have hcoe : ∀ᶠ k in atTop, (G k).sizeDecayRate (Q k) (s k)
      = ((-(G k).realPressure (Q k) (s k) 1 : ℝ) : EReal) := by
    filter_upwards [hgood] with k hk
    have := hinst k
    exact sizeDecayRate_eq_coe_neg_realPressure_one (hQ k) hk.2
  have hrr : Tendsto (fun k => -(G k).realPressure (Q k) (s k) 1) atTop (𝓝 0) := by
    refine EReal.tendsto_coe.1 ?_
    rw [EReal.coe_zero]
    exact hr.congr' hcoe
  have hquot : Tendsto (fun k => h / (h + -(G k).realPressure (Q k) (s k) 1)) atTop (𝓝 1) := by
    have hden : Tendsto (fun k => h + -(G k).realPressure (Q k) (s k) 1) atTop (𝓝 h) := by
      simpa using tendsto_const_nhds.add hrr
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := h) (f := atTop)) hden (ne_of_gt hh)
    rwa [div_self (ne_of_gt hh)] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hquot tendsto_const_nhds ?_ ?_
  · filter_upwards [hgap, hgood] with k hk hgk
    have := hinst k
    have hr0 : 0 < -(G k).realPressure (Q k) (s k) 1 :=
      neg_pos.2 (realPressure_one_neg_of_not_isAcyclicBelow (hQ k) hgk.2)
    have hle := le_discoveryExponent_of_leftTangentIntercept_nonneg (hQ k)
      hgk.1 (le_trans hh.le hk)
    refine le_trans ?_ hle
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · filter_upwards [hgood] with k hk
    have := hinst k
    obtain ⟨-, hlt, -, -⟩ := discoveryExponent_root (hQ k) hk.1 hk.2
    exact hlt.le

open Topology MeasureTheory in
open scoped BigOperators in
/-- At drawn rows, a nonnegative order near which the pressure is finite and at which it is
differentiable has a nonnegative tangent intercept. -/
theorem tangentIntercept_nonneg_of_eventually_finite {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V} {β d : ℝ}
    (hβ : (0 : ℝ) ≤ β) (hev : ∀ᶠ (β' : ℝ) in nhds β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤)
    (hd : HasDerivAt (G.realPressure Q s) d β) : (0 : ℝ) ≤ G.tangentIntercept Q s β :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  tangentIntercept_nonneg_of_hasDerivAt hQ
    (not_isAcyclicBelow_of_eventually_ne_bot hQ hev) hβ hd

open Topology MeasureTheory in
open scoped BigOperators in
/-- At drawn rows, the tangent intercept at a nonnegative order near which the pressure is finite
is at most the growth rate of the census. -/
theorem tangentIntercept_le_censusGrowth_of_eventually_finite {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V} {β : ℝ}
    (hβ : (0 : ℝ) ≤ β) (hev : ∀ᶠ (β' : ℝ) in nhds β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤)
        :
    (↑(G.tangentIntercept Q s β) : EReal) ≤ G.censusGrowth Q s :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  tangentIntercept_le_censusGrowth hQ
    (not_isAcyclicBelow_of_eventually_ne_bot hQ hev) hβ

open Topology MeasureTheory in
open scoped BigOperators in
/-- **The tangent intercept differentiates to `−β·𝒫″(β)`, and that is nonpositive.** Here `Q` is
drawn rows, `β ≥ 0`, the pressure `𝒫` is finite and differentiable near `β`, and the derivative of
the real pressure has at `β` the derivative `d₂`, which is `𝒫″(β)`. -/
theorem hasDerivAt_tangentIntercept_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V} {β d₂ : ℝ}
    (hβ : (0 : ℝ) ≤ β)
    (hev : ∀ᶠ (β' : ℝ) in nhds β, (G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) ∧ DifferentiableAt
        ℝ (G.realPressure Q s) β')
    (hd₂ : HasDerivAt (deriv (G.realPressure Q s)) d₂ β) : HasDerivAt (G.tangentIntercept Q s) (-β *
    d₂) β ∧ -β * d₂ ≤ (0 : ℝ) :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  hasDerivAt_tangentIntercept hQ hβ hev hd₂

open Topology MeasureTheory in
open scoped BigOperators in
/-- **The asymptotic slope exists, and the mass gap bounds the tangent intercept from below.** For
the real pressure `𝒫` from `s`, the ratio `𝒫(β)/β` tends to a limit `b_∞` as `β → ∞`, the mass gap
`𝒫(1) − b_∞` is nonnegative, and it is at most the tangent intercept at every order of `[0, 1]`
where the pressure is differentiable. Here `Q` is drawn rows and a cyclic component is reachable
from `s`. -/
theorem exists_asymptSlope_le_tangentIntercept_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : ∃ bInf, Filter.Tendsto (fun
    β ↦ G.realPressure Q s β / β) Filter.atTop (nhds bInf) ∧ (0 : ℝ) ≤ G.realPressure Q s (1 : ℝ) -
    bInf ∧ ∀ β ∈ Set.Icc (0 : ℝ) (1 : ℝ), ∀ (d : ℝ), HasDerivAt (G.realPressure Q s) d β
        → G.realPressure
    Q s (1 : ℝ) - bInf ≤ G.tangentIntercept Q s β :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  exists_asymptSlope_le_tangentIntercept hQ hcyc

open Topology MeasureTheory in
open scoped BigOperators in
/-- **A strictly positive curvature of the pressure at order one, read from the right, makes the
tangent intercept at order one strictly positive.** Here `Q` is drawn rows and `η > 0`; on
`[1, 1 + η)` the pressure is finite and twice differentiable within the interval, and its second
derivative there is strictly positive at one and right-continuous at one. -/
theorem tangentIntercept_one_pos_of_curvature_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V} {η : ℝ} (hη : (0 : ℝ) < η)
    (hfin : ∀ β ∈ Set.Ico (1 : ℝ) ((1 : ℝ) + η), G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤)
    (hdiff : DifferentiableOn ℝ (G.realPressure Q s) (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
    (hdiff₂ : DifferentiableOn ℝ (derivWithin (G.realPressure Q s) (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
        (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
    (hpos : (0 : ℝ) < derivWithin (derivWithin (G.realPressure Q s) (Set.Ico (1 : ℝ) ((1 : ℝ) + η)))
        (Set.Ico (1 : ℝ) ((1 : ℝ) + η)) (1 : ℝ))
    (hcont : ContinuousWithinAt (derivWithin (derivWithin (G.realPressure Q s) (Set.Ico (1 : ℝ) ((1
        : ℝ) + η))) (Set.Ico (1 : ℝ) ((1 : ℝ) + η))) (Set.Ico (1 : ℝ) ((1 : ℝ) + η)) (1 : ℝ)) :
    (0 : ℝ) < G.tangentIntercept Q s (1 : ℝ) :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  tangentIntercept_one_pos_of_curvature hQ hη hfin hdiff
    hdiff₂ hpos hcont

open Topology MeasureTheory in
open scoped BigOperators in
/-- **At an interior discovery exponent where the pressure is differentiable, the tangent intercept
is the exponent times the slope, and that product is strictly positive.** Here `Q` is drawn rows and
the discovery exponent `β*` satisfies `0 < β* < 1`. -/
theorem tangentIntercept_discoveryExponent_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : (0 : ℝ) < G.discoveryExponent Q s) (h1 : G.discoveryExponent Q s < (1 : ℝ))
    (hdiff : DifferentiableAt ℝ (G.realPressure Q s) (G.discoveryExponent Q s)) : G.tangentIntercept
    Q s (G.discoveryExponent Q s) = G.discoveryExponent Q s * G.slopeAtExponent Q s ∧ (0 : ℝ) <
    G.discoveryExponent Q s * G.slopeAtExponent Q s :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  tangentIntercept_discoveryExponent hQ h0 h1 hdiff

open Topology MeasureTheory in
open scoped BigOperators in
/-- **Both one-sided readings of the discovery exponent times the slope are strictly positive and at
most the census growth rate**, with no differentiability asked. Here `Q` is drawn rows and the
discovery exponent `β*` satisfies `0 < β* < 1`. -/
theorem discoveryExponent_mul_slope_pos_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : (0 : ℝ) < G.discoveryExponent Q s) (h1 : G.discoveryExponent Q s < (1 : ℝ)) : ((0 : ℝ) <
    -G.discoveryExponent Q s * ConvexPressure.rightDeriv (G.realPressure Q s) (G.discoveryExponent Q
    s) ∧ (↑(-G.discoveryExponent Q s * ConvexPressure.rightDeriv (G.realPressure Q s)
    (G.discoveryExponent Q s)) : EReal) ≤ G.censusGrowth Q s) ∧ (0 : ℝ) < -G.discoveryExponent Q s *
    ConvexPressure.leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ∧
    (↑(-G.discoveryExponent Q s * ConvexPressure.leftDeriv (G.realPressure Q s) (G.discoveryExponent
    Q s)) : EReal) ≤ G.censusGrowth Q s :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  discoveryExponent_mul_slope_pos hQ h0 h1

open Topology MeasureTheory in
open scoped BigOperators in
/-- At drawn rows with a positive census growth rate the pressure is finite at every order, convex,
antitone and continuous on the nonnegative ones, and its tangent at order one bounds the discovery
exponent from below. -/
theorem pressure_shape_of_censusGrowth_pos_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hb : (0 : EReal) < G.censusGrowth Q s) : (∀ β : ℝ, G.pressure Q s β ≠ ⊥ ∧
    G.pressure Q s β ≠ ⊤) ∧ ConvexOn ℝ (Set.Ici (0 : ℝ)) (G.realPressure Q s) ∧ AntitoneOn
    (G.realPressure Q s) (Set.Ici (0 : ℝ)) ∧ ContinuousOn (G.realPressure Q s) (Set.Ici (0 : ℝ)) ∧
    (∀ β ∈ Set.Icc (0 : ℝ) (1 : ℝ), G.realPressure Q s (1 : ℝ) + ConvexPressure.leftDeriv
    (G.realPressure Q s) (1 : ℝ) * (β - (1 : ℝ)) ≤ G.realPressure Q s β) ∧ (0 : ℝ) ≤
    G.leftTangentIntercept Q s ∧ G.sizeDecayRate Q s = (↑(-G.realPressure Q s (1 : ℝ)) : EReal) ∧ (0
    : ℝ) < -G.realPressure Q s (1 : ℝ) ∧ -G.realPressure Q s (1 : ℝ) ≤ G.leftSlopeAtOne Q s ∧
    G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s (1 : ℝ)) ≤
    G.discoveryExponent Q s ∧ G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s +
    -G.realPressure Q s (1 : ℝ)) = (1 : ℝ) - -G.realPressure Q s (1 : ℝ) / G.leftSlopeAtOne Q s :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  pressure_shape_of_censusGrowth_pos hQ hb

end Skeleton

end PricedGrammars
