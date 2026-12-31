/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import PricedGrammars.Classical.Convex.ConvexPressure
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Census.GradedStratumFamily

/-!
# The pressure of a law: a finite convex exponent from a production floor

A skeleton with an offspring law has, at each rule `R` and each grade `β`, a graded
census `S_n(β)` — the total `β`-power mass of the derivations applying exactly `n` productions —
and the exponential growth rate of those censuses is the law's **pressure** `𝒫(β)`. That growth
rate lives in `EReal`, and the graded layer says nothing about its being finite, convex or
continuous; meanwhile the tangent and root theory of a pressure function is stated over the
bundle `ConvexPressure.IsPressure`.

This file inhabits that bundle at a law. Besides the properness an `ProperLaw` already
carries, the assumptions are two: a **production floor** — some `qmin`, neither `0` nor `⊤`,
below every production weight, which is what "strictly positive law" says quantitatively — and a
**positive counting rate** `0 < gradedPressure L 0 R`. With a negative pressure at grade one
(subcriticality) every field of the bundle follows.

Three ingredients are worth naming.

* The **peak weight** `stratumMax L n R` of a grade — the largest mass a single derivation of
  `n` productions carries — and its growth rate `maxExponent L R`. The floor bounds that rate
  below by `log qmin` and weights below one bound it above by `0`, so it is a finite number;
  the pressure at grade `β` is at most the counting rate plus `β` times it.
* The **counting rate is finite for free**. A derivation of `n` productions weighs at least
  `qmin ^ n` and the total weight of all derivations is at most one, so a grade holds at most
  `qmin⁻¹ ^ n` derivations and the counting rate is at most `- log qmin`. No estimate on how
  many productions a grade can combine is needed.
* The census is **logarithmically convex** in the grade at every grade, by Hölder. Convexity of
  the pressure is that inequality carried through the `limsup`; continuity at grade `0` comes
  from the floor's affine lower bound closing on the counting rate, which a convex
  non-increasing function on a closed half-line does not give by itself.

## Standing assumptions

A finite rule set, a skeleton `G` on it, an offspring law `L`, and a rule `R`. Grades are
real and every statement is about the nonnegative ones. `qmin` is a lower bound for every
production weight, with `qmin ≠ 0` and `qmin ≠ ⊤` making it a genuine probability floor. The
section `PressureWeightForm` reads the pressure at every real grade, under a floor and finiteness
hypotheses stated there.

## Main definitions

* `maxExponent` — the exponential growth rate of the peak weights.
* `skeletonPressure` — the pressure of a law at a rule, read in `ℝ`.

## Main results

* `log_le_maxExponent`, `maxExponent_le_zero` — the floor's bound on the peak exponent, and the
  bound weights below one give from above.
* `gradedPressure_zero_ne_top` — **a strictly positive proper law has a finite counting rate.**
* `gradedPressure_le_add_mul_maxExponent`, `add_mul_log_le_gradedPressure` — the peak upper
  bound on the pressure and the floor's affine lower bound.
* `gradedPressure_ne_top`, `gradedPressure_ne_bot` — **the pressure is finite on the nonnegative
  grades.**
* `PressureWeightForm.gradedSum_le_mul_rpow_of_floor`,
  `PressureWeightForm.gradedPressure_le_add_mul_of_floor` — logarithmic convexity of the census, and
  convexity of the pressure where it is finite, at every pair of real grades.
* `coe_skeletonPressure` — the seam between the `EReal` growth rate and its real reading.
* `convexOn_skeletonPressure`, `antitoneOn_skeletonPressure`, `continuousOn_skeletonPressure`,
  `isPressure_skeletonPressure` — **the bundle, inhabited at a law.**
* `PressureWeightForm.gradedPressure_le_coe`, `PressureWeightForm.coe_le_gradedPressure`,
  `PressureWeightForm.convexOn_skeletonPressure_univ`,
  `PressureWeightForm.antitone_skeletonPressure` — at every real grade, under a floor read in
  `ℝ`: the pressure is at most `(1 + |β|) log (1/q)`, and at least `|β| log q` where infinitely
  many grades are achievable; where it is finite everywhere it is convex and non-increasing on
  the whole real line.

## Modeling decisions

* **The two readings are kept apart.** The growth rate stays in `EReal`; `skeletonPressure` is
  its `toReal`, and `coe_skeletonPressure` is the single seam between them, so that no later
  statement has to unfold `toReal`.
* **Unachievable grades need no side condition.** An empty grade has peak weight `0` and census `0`,
  whose logarithm is `⊥`, and a `limsup` ignores `⊥`. So `maxExponent`, written over all grades, is
  the growth rate over the achievable ones. Where a lower estimate needs achievability, it is taken
  as a hypothesis (`log_le_maxExponent`, `PressureWeightForm.coe_le_gradedPressure`) or supplied by
  the positive counting rate (`frequently_nonempty_stratum`).
* **The floor is a hypothesis on the law, not a construction.** Which laws have one is a property
  of the grammar; `fullSupport_of_floor` records that having one implies strict positivity, which
  is what the counting layer's census transfer needs.
* **`qmin ≠ ⊤` is assumed rather than derived.** A floor above every finite value is vacuous only
  because it makes every grade past `0` unachievable; excluding it by hand keeps the affine
  bounds free of case analysis.

## Scope

* No law and rule satisfying the hypotheses is exhibited here. The positive counting rate and the
  negative pressure at grade one are taken from the caller; in particular no grammar is shown to
  have a positive counting rate.
* The identification of the critical tilt `-𝒫(1)` with the logarithm of the size gauge's
  boundary is not proved here.
* `maxExponent` is not identified with any spectral or matrix quantity, and no derivative of the
  pressure is computed.
* The lower estimate `β · maxExponent ≤ 𝒫(β)` is not stated here, and whether the pressure is
  strictly convex is not addressed.

## Tags

skeleton, graded census, pressure, convexity, growth exponent, Hölder inequality,
peak weight
-/

@[expose] public section

open Filter Set

open scoped Topology ENNReal

namespace PricedGrammars
namespace PressureFiniteness

open DerivationLaw GradedCensusStratum GradedStratumFamily ConvexPressure

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Two growth exponents, and the bounds between them -/

/-- The **peak exponent** of a law at `R`: the exponential growth rate of the peak weights,
`limsup (1/n) log p_max(n)`, computed in `EReal` so that unachievable grades need no side
condition. -/
noncomputable def maxExponent (L : ProperLaw G) (R : V) : EReal :=
  ExpGrowth.expGrowthSup (fun n => stratumMax L n R)

/-- A finite exponent times a real scalar is again finite. -/
theorem coe_mul_eq_coe {x : EReal} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) (β : ℝ) :
    (β : EReal) * x = ((β * x.toReal : ℝ) : EReal) := by
  rw [EReal.coe_mul, EReal.coe_toReal htop hbot]

/-- **The peak exponent is nonpositive**: weights are at most one. -/
theorem maxExponent_le_zero (L : ProperLaw G) (R : V) : maxExponent L R ≤ 0 := by
  calc maxExponent L R ≤ ExpGrowth.expGrowthSup (fun _ : ℕ => (1 : ℝ≥0∞)) :=
        ExpGrowth.expGrowthSup_monotone fun n => stratumMax_le_one L n R
    _ = 0 := ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top

theorem maxExponent_ne_top (L : ProperLaw G) (R : V) : maxExponent L R ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (maxExponent_le_zero L R)

/-- **The production floor bounds the peak exponent below by its logarithm.** A law whose
productions never fall below `qmin` has peak weight at least `qmin ^ n` on every achievable
grade, so — provided infinitely many grades are achievable — its peak exponent is at least
`log qmin`, and in particular not `⊥`. -/
theorem log_le_maxExponent (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) {R : V}
    (hne : ∃ᶠ n in atTop, Nonempty (Stratum G n R)) :
    ENNReal.log qmin ≤ maxExponent L R := by
  have h : ∃ᶠ n in atTop, qmin ^ n ≤ stratumMax L n R :=
    hne.mono fun n hn => TiltSupersolution.pow_le_stratumMax L hq hn
  exact ExpGrowth.expGrowthInf_pow ▸ ExpGrowth.expGrowthInf_le_expGrowthSup_of_frequently_le h

theorem maxExponent_ne_bot (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) (hq0 : qmin ≠ 0) {R : V}
    (hne : ∃ᶠ n in atTop, Nonempty (Stratum G n R)) : maxExponent L R ≠ ⊥ := by
  intro h
  have hlog := log_le_maxExponent L hq hne
  rw [h, le_bot_iff, ENNReal.log_eq_bot_iff] at hlog
  exact hq0 hlog

/-- **A positive counting rate makes infinitely many grades achievable.** -/
theorem frequently_nonempty_stratum (L : ProperLaw G) {R : V}
    (hb : 0 < gradedPressure L 0 R) : ∃ᶠ n in atTop, Nonempty (Stratum G n R) := by
  rw [gradedPressure] at hb
  have h := ExpGrowth.frequently_exp_le hb
  refine h.mono fun n hn => ?_
  rw [zero_mul, EReal.exp_zero, gradedSum_zero_eq_card] at hn
  have hc : 1 ≤ Fintype.card (Stratum G n R) := by exact_mod_cast hn
  exact Fintype.card_pos_iff.mp hc

/-- **A strictly positive proper law has a finite counting rate.** The grade-`n` derivations each
weigh at least `qmin ^ n`, `qmin ≠ 0` a lower bound on every production weight, and their total
weight is at most one, so there are at most `qmin⁻¹ ^ n` of them: the counting exponent is at most
`- log qmin`. No bound on the number of productions, and no polynomial census estimate, is needed.
-/
theorem gradedPressure_zero_ne_top (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) (hq0 : qmin ≠ 0) (R : V) :
    gradedPressure L 0 R ≠ ⊤ := by
  have hcount : ∀ n : ℕ, gradedSum L 0 n R ≤ (qmin⁻¹) ^ n := by
    intro n
    rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
    calc gradedSum L 0 n R * qmin ^ n
        = gradedSum L 0 n R * (qmin ^ (1 : ℝ)) ^ n := by rw [ENNReal.rpow_one]
      _ ≤ gradedSum L 1 n R := TiltSupersolution.gradedSum_zero_mul_pow_le L hq zero_le_one n R
      _ ≤ mass L R := gradedSum_one_le_mass L n R
      _ ≤ 1 := mass_le_one L R
  have hle : gradedPressure L 0 R ≤ ENNReal.log qmin⁻¹ := by
    rw [gradedPressure, ← ExpGrowth.expGrowthSup_pow (b := qmin⁻¹)]
    exact ExpGrowth.expGrowthSup_monotone hcount
  refine ne_top_of_le_ne_top ?_ hle
  rw [ENNReal.log_inv]
  simpa using hq0

/-- **The peak bound on the pressure**: the pressure at grade `β` is at most the counting rate plus
`β` times the peak exponent. Here `0 ≤ β` and the peak exponent is not `⊥`. -/
theorem gradedPressure_le_add_mul_maxExponent (L : ProperLaw G) {β : ℝ} (hβ : 0 ≤ β) {R : V}
    (hbinf : maxExponent L R ≠ ⊥) :
    gradedPressure L β R ≤ gradedPressure L 0 R + (β : EReal) * maxExponent L R := by
  have hprod : gradedPressure L β R
      ≤ ExpGrowth.expGrowthSup ((fun n => gradedSum L 0 n R) * fun n => stratumMax L n R ^ β) := by
    rw [gradedPressure]
    exact ExpGrowth.expGrowthSup_eventually_monotone
      (Eventually.of_forall fun n => gradedSum_le_gradedSum_zero_mul L hβ n R)
  have hv : ExpGrowth.expGrowthSup (fun n => stratumMax L n R ^ β)
      = (β : EReal) * maxExponent L R := ExpGrowth.expGrowthSup_rpow hβ _
  have hvreal : (β : EReal) * maxExponent L R = ((β * (maxExponent L R).toReal : ℝ) : EReal) :=
    coe_mul_eq_coe hbinf (maxExponent_ne_top L R) β
  refine hprod.trans ?_
  rw [gradedPressure]
  refine (ExpGrowth.expGrowthSup_mul_le ?_ ?_).trans_eq (by rw [hv])
  · exact Or.inr (by rw [hv, hvreal]; exact EReal.coe_ne_top _)
  · exact Or.inr (by rw [hv, hvreal]; exact EReal.coe_ne_bot _)

/-- **The production floor bounds the pressure below by an affine function of the grade.** The
grade-`n` census is at least the grade count times `qmin ^ (n β)`, so the pressure at grade `β` is
at least the counting rate plus `β · log qmin`. This is what keeps the pressure from dropping to
`-∞` and what makes it continuous at grade `0`. Here `0 ≤ β`. -/
theorem add_mul_log_le_gradedPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) {β : ℝ} (hβ : 0 ≤ β) (R : V) :
    gradedPressure L 0 R + (β : EReal) * ENNReal.log qmin ≤ gradedPressure L β R := by
  have hinf : ExpGrowth.expGrowthInf (fun n => (qmin ^ β) ^ n)
      = (β : EReal) * ENNReal.log qmin := by
    rw [ExpGrowth.expGrowthInf_pow, ENNReal.log_rpow]
  calc gradedPressure L 0 R + (β : EReal) * ENNReal.log qmin
      = ExpGrowth.expGrowthSup (fun n => gradedSum L 0 n R)
          + ExpGrowth.expGrowthInf (fun n => (qmin ^ β) ^ n) := by rw [hinf, gradedPressure]
    _ ≤ ExpGrowth.expGrowthSup ((fun n => gradedSum L 0 n R) * fun n => (qmin ^ β) ^ n) :=
        ExpGrowth.le_expGrowthSup_mul
    _ ≤ gradedPressure L β R := by
        rw [gradedPressure]
        exact ExpGrowth.expGrowthSup_eventually_monotone
          (Eventually.of_forall fun n => TiltSupersolution.gradedSum_zero_mul_pow_le L hq hβ n R)

/-! ### Finiteness of the pressure on the nonnegative grades -/

/-- **The pressure is finite above on the nonnegative grades** under a production floor `qmin ≠ 0`:
it is at most the counting rate (`PricedGrammars.GradedMass.gradedPressure_antitone`), which the
floor keeps finite (`gradedPressure_zero_ne_top`). -/
theorem gradedPressure_ne_top (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) (hq0 : qmin ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (R : V) : gradedPressure L β R ≠ ⊤ :=
  ne_top_of_le_ne_top (gradedPressure_zero_ne_top L hq hq0 R)
    (GradedMass.gradedPressure_antitone L hβ)

/-- **A strictly positive law keeps the pressure finite below** on the nonnegative grades, at a rule
with a positive counting rate. -/
theorem gradedPressure_ne_bot (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {β : ℝ} (hβ : 0 ≤ β) {R : V} (hb : 0 < gradedPressure L 0 R) :
    gradedPressure L β R ≠ ⊥ := by
  have hlog : (β : EReal) * ENNReal.log qmin
      = ((β * (ENNReal.log qmin).toReal : ℝ) : EReal) :=
    coe_mul_eq_coe (by simpa using hq0) (by simpa using hqtop) β
  have hzero : gradedPressure L 0 R ≠ ⊥ := ne_bot_of_gt hb
  have hsum : gradedPressure L 0 R + (β : EReal) * ENNReal.log qmin ≠ ⊥ := by
    rw [hlog]
    exact EReal.add_ne_bot_iff.mpr ⟨hzero, EReal.coe_ne_bot _⟩
  exact fun h => hsum (le_bot_iff.mp (h ▸ add_mul_log_le_gradedPressure L hq hβ R))

/-! ### Logarithmic convexity of the census, and of the pressure -/

/-! ### The real-valued pressure and the convex-pressure bundle -/

/-- The **pressure of a law at a rule**, read in `ℝ`: the real value of the exponential growth rate
of the graded census. On the nonnegative grades of a strictly positive proper law with a positive
counting rate this loses nothing — the growth rate is finite there (`coe_skeletonPressure`) — and it
is the reading the convex-pressure bundle consumes. Where the growth rate is `⊥` or `⊤` the value is
`0`. -/
noncomputable def skeletonPressure (L : ProperLaw G) (R : V) : ℝ → ℝ :=
  fun β => (gradedPressure L β R).toReal

/-- **The seam between the two readings.** On a nonnegative grade the real-valued pressure carries
the whole of the `EReal`-valued growth rate. Here `qmin`, neither `0` nor `⊤`, is a production floor
and the counting rate at `R` is positive. -/
theorem coe_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {β : ℝ} (hβ : 0 ≤ β) {R : V} (hb : 0 < gradedPressure L 0 R) :
    ((skeletonPressure L R β : ℝ) : EReal) = gradedPressure L β R :=
  EReal.coe_toReal (gradedPressure_ne_top L hq hq0 hβ R)
    (gradedPressure_ne_bot L hq hq0 hqtop hβ hb)

end PressureFiniteness

namespace PressureWeightForm

open DerivationLaw GradedCensusStratum GradedStratumFamily ConvexPressure

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable (L : ProperLaw G) {qmin : ℝ≥0∞}

/-! ### The growth rate of the census, bounded by the floor -/

variable {q : ℝ}

/-- **The pressure is at most `(1 + |β|) log (1/q)`** at every real grade, where `q` is a
production floor read in `ℝ`: the count of a grade and the weight of each of its derivations are
both geometric in the grade, and the growth rate of a geometric sequence is the logarithm of its
ratio. -/
theorem gradedPressure_le_coe
    (hq : ∀ (T : V) (p : G.Production T), ENNReal.ofReal q ≤ L.productionLaw T p)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (β : ℝ) (R : V) :
    gradedPressure L β R ≤ (((1 + |β|) * Real.log (1 / q) : ℝ) : EReal) := by
  have hmin1 : ENNReal.ofReal q ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hlog : ENNReal.log ((ENNReal.ofReal q)⁻¹ * ENNReal.ofReal q ^ (-|β|))
      = (((1 + |β|) * Real.log (1 / q) : ℝ) : EReal) := by
    rw [ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hq0,
      one_div, Real.log_inv, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    ring
  rw [← hlog, ← ExpGrowth.expGrowthSup_pow]
  exact ExpGrowth.expGrowthSup_monotone fun n => gradedSum_le_pow L hq hmin1 β n R

/-- **The pressure is at least `|β| log q`** at every real grade, wherever infinitely many grades
are achievable: an achievable grade's census dominates the floor's geometric sequence. Here `q`,
with `0 < q ≤ 1`, is a production floor. -/
theorem coe_le_gradedPressure
    (hq : ∀ (T : V) (p : G.Production T), ENNReal.ofReal q ≤ L.productionLaw T p)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (β : ℝ) {R : V}
    (hne : ∃ᶠ n in atTop, Nonempty (Stratum G n R)) :
    (((|β| * Real.log q : ℝ)) : EReal) ≤ gradedPressure L β R := by
  have hmin1 : ENNReal.ofReal q ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hlog : ENNReal.log (ENNReal.ofReal q ^ |β|) = (((|β| * Real.log q : ℝ)) : EReal) := by
    rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hq0, ← EReal.coe_mul]
  rw [← hlog, ← ExpGrowth.expGrowthInf_pow]
  exact ExpGrowth.expGrowthInf_le_expGrowthSup_of_frequently_le
    (hne.mono fun n hn => pow_le_gradedSum L hq hmin1 β hn)

/-- **A production floor and unboundedly many derivations keep the pressure finite below**, at
every real grade. -/
theorem gradedPressure_ne_bot_of_floor
    (hq : ∀ (T : V) (p : G.Production T), ENNReal.ofReal q ≤ L.productionLaw T p) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (β : ℝ) {R : V} (hne : ∃ᶠ n in atTop, Nonempty (Stratum G n R)) :
    gradedPressure L β R ≠ ⊥ := fun h =>
  EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ coe_le_gradedPressure L hq hq0 hq1 β hne))

/-! ### Convexity and monotonicity of the pressure at every grade -/

/-- **The census is logarithmically convex in the grade**, at every pair of real grades: the
production floor makes every grade's census finite, and Hölder's inequality on the grade's
derivations does the rest. -/
theorem gradedSum_le_mul_rpow_of_floor
    (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p) (hq0 : qmin ≠ 0) {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (n : ℕ) (R : V) :
    gradedSum L (a * x + b * y) n R ≤ gradedSum L x n R ^ a * gradedSum L y n R ^ b := by
  have hA := gradedSum_ne_top_of_floor L hq hq0 (a * x + b * y) n R
  have hB := gradedSum_ne_top_of_floor L hq hq0 x n R
  have hC := gradedSum_ne_top_of_floor L hq hq0 y n R
  have hRHS : gradedSum L x n R ^ a * gradedSum L y n R ^ b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hB) (ENNReal.rpow_ne_top_of_nonneg hb hC)
  rw [← ENNReal.toReal_le_toReal hA hRHS, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, toReal_gradedSum L hq hq0, toReal_gradedSum L hq hq0,
    toReal_gradedSum L hq hq0]
  exact ConvexPressure.gradedSum_le_rpow_mul
    ((fullSupport_of_floor L hq hq0).stratumProb_pos n R) x y a b ha hb hab

/-- **The pressure is convex in the grade** under a production floor, at every pair of real grades
where it is finite: the three-point inequality, carried from the census's logarithmic convexity
through the `limsup`. -/
theorem gradedPressure_le_add_mul_of_floor
    (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p) (hq0 : qmin ≠ 0) {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {R : V}
    (hxb : gradedPressure L x R ≠ ⊥) (hxt : gradedPressure L x R ≠ ⊤) :
    gradedPressure L (a * x + b * y) R
      ≤ (a : EReal) * gradedPressure L x R + (b : EReal) * gradedPressure L y R := by
  have hau : limsup (fun n : ℕ =>
      (a : EReal) * (ENNReal.log (gradedSum L x n R) / (n : EReal))) atTop
      = (a : EReal) * gradedPressure L x R := by
    rw [EReal.limsup_const_mul_of_nonneg_of_ne_top (by exact_mod_cast ha) (EReal.coe_ne_top a),
      gradedPressure_eq_limsup]
  have hbv : limsup (fun n : ℕ =>
      (b : EReal) * (ENNReal.log (gradedSum L y n R) / (n : EReal))) atTop
      = (b : EReal) * gradedPressure L y R := by
    rw [EReal.limsup_const_mul_of_nonneg_of_ne_top (by exact_mod_cast hb) (EReal.coe_ne_top b),
      gradedPressure_eq_limsup]
  have hafin : (a : EReal) * gradedPressure L x R
      = ((a * (gradedPressure L x R).toReal : ℝ) : EReal) :=
    PressureFiniteness.coe_mul_eq_coe hxb hxt a
  have hstep : ∀ n : ℕ, ENNReal.log (gradedSum L (a * x + b * y) n R) / (n : EReal)
      ≤ (a : EReal) * (ENNReal.log (gradedSum L x n R) / (n : EReal))
        + (b : EReal) * (ENNReal.log (gradedSum L y n R) / (n : EReal)) := by
    intro n
    have hlog : ENNReal.log (gradedSum L (a * x + b * y) n R)
        ≤ (a : EReal) * ENNReal.log (gradedSum L x n R)
          + (b : EReal) * ENNReal.log (gradedSum L y n R) := by
      calc ENNReal.log (gradedSum L (a * x + b * y) n R)
          ≤ ENNReal.log (gradedSum L x n R ^ a * gradedSum L y n R ^ b) :=
            ENNReal.log_monotone (gradedSum_le_mul_rpow_of_floor L hq hq0 ha hb hab n R)
        _ = (a : EReal) * ENNReal.log (gradedSum L x n R)
              + (b : EReal) * ENNReal.log (gradedSum L y n R) := by
            rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow]
    calc ENNReal.log (gradedSum L (a * x + b * y) n R) / (n : EReal)
        ≤ ((a : EReal) * ENNReal.log (gradedSum L x n R)
            + (b : EReal) * ENNReal.log (gradedSum L y n R)) / (n : EReal) :=
          EReal.monotone_div_right_of_nonneg n.cast_nonneg' hlog
      _ = (a : EReal) * (ENNReal.log (gradedSum L x n R) / (n : EReal))
            + (b : EReal) * (ENNReal.log (gradedSum L y n R) / (n : EReal)) := by
          rw [EReal.add_div_of_nonneg_right n.cast_nonneg', EReal.mul_div, EReal.mul_div]
  rw [gradedPressure_eq_limsup]
  calc limsup (fun n : ℕ => ENNReal.log (gradedSum L (a * x + b * y) n R) / (n : EReal)) atTop
      ≤ limsup (fun n : ℕ => (a : EReal) * (ENNReal.log (gradedSum L x n R) / (n : EReal))
          + (b : EReal) * (ENNReal.log (gradedSum L y n R) / (n : EReal))) atTop :=
        limsup_le_limsup (Eventually.of_forall hstep)
    _ ≤ limsup (fun n : ℕ => (a : EReal) * (ENNReal.log (gradedSum L x n R) / (n : EReal))) atTop
          + limsup (fun n : ℕ =>
              (b : EReal) * (ENNReal.log (gradedSum L y n R) / (n : EReal))) atTop :=
        EReal.limsup_add_le (Or.inl (by rw [hau, hafin]; exact EReal.coe_ne_bot _))
          (Or.inl (by rw [hau, hafin]; exact EReal.coe_ne_top _))
    _ = (a : EReal) * gradedPressure L x R + (b : EReal) * gradedPressure L y R := by
        rw [hau, hbv]

/-- **The pressure is convex on the whole real line** under a production floor, where it is finite
everywhere. -/
theorem convexOn_skeletonPressure_univ
    (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p) (hq0 : qmin ≠ 0) {R : V}
    (hbot : ∀ β : ℝ, gradedPressure L β R ≠ ⊥) (htop : ∀ β : ℝ, gradedPressure L β R ≠ ⊤) :
    ConvexOn ℝ Set.univ (PressureFiniteness.skeletonPressure L R) := by
  have hcoe : ∀ β : ℝ,
      ((PressureFiniteness.skeletonPressure L R β : ℝ) : EReal) = gradedPressure L β R :=
    fun β => EReal.coe_toReal (htop β) (hbot β)
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
  have hkey := gradedPressure_le_add_mul_of_floor L hq hq0 (y := y) ha hb' hab (hbot x) (htop x)
  rw [← hcoe (a * x + b * y), ← hcoe x, ← hcoe y, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hkey
  simpa only [smul_eq_mul] using hkey

/-- **The pressure is non-increasing on the whole real line** where it is finite everywhere: a
higher grade shrinks every weight, which is at most one. -/
theorem antitone_skeletonPressure {R : V} (hbot : ∀ β : ℝ, gradedPressure L β R ≠ ⊥)
    (htop : ∀ β : ℝ, gradedPressure L β R ≠ ⊤) :
    Antitone (PressureFiniteness.skeletonPressure L R) := fun x y hxy =>
  EReal.toReal_le_toReal (GradedMass.gradedPressure_antitone L hxy)
    (hbot y) (htop x)

end PressureWeightForm

namespace PressureFiniteness

open DerivationLaw GradedCensusStratum GradedStratumFamily ConvexPressure

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The pressure is convex on the nonnegative grades.** Here `qmin`, neither `0` nor `⊤`, is a
production floor and the counting rate at `R` is positive. -/
theorem convexOn_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {R : V} (hb : 0 < gradedPressure L 0 R) :
    ConvexOn ℝ (Set.Ici 0) (skeletonPressure L R) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb' hab => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hmid : (0 : ℝ) ≤ a * x + b * y := by positivity
  have hkey := PressureWeightForm.gradedPressure_le_add_mul_of_floor L hq hq0 (y := y) ha hb' hab
    (gradedPressure_ne_bot L hq hq0 hqtop hx0 hb) (gradedPressure_ne_top L hq hq0 hx0 R)
  rw [← coe_skeletonPressure L hq hq0 hqtop hmid hb,
    ← coe_skeletonPressure L hq hq0 hqtop hx0 hb,
    ← coe_skeletonPressure L hq hq0 hqtop hy0 hb,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hkey
  simpa only [smul_eq_mul] using hkey

/-- **The pressure is non-increasing on the nonnegative grades.** Here `qmin`, neither `0` nor `⊤`,
is a production floor and the counting rate at `R` is positive. -/
theorem antitoneOn_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {R : V} (hb : 0 < gradedPressure L 0 R) :
    AntitoneOn (skeletonPressure L R) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact EReal.toReal_le_toReal
    (GradedMass.gradedPressure_antitone L hxy)
    (gradedPressure_ne_bot L hq hq0 hqtop (le_trans hx hxy) hb)
    (gradedPressure_ne_top L hq hq0 hx R)

/-- **The upper half of the two-sided estimate, in `ℝ`.** Here `0 ≤ β`; `qmin`, neither `0` nor `⊤`,
is a production floor; and the counting rate at `R` is positive. -/
theorem skeletonPressure_le_add_mul (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {β : ℝ} (hβ : 0 ≤ β) {R : V} (hb : 0 < gradedPressure L 0 R) :
    skeletonPressure L R β
      ≤ skeletonPressure L R 0 + β * (maxExponent L R).toReal := by
  have hbinf := maxExponent_ne_bot L hq hq0 (frequently_nonempty_stratum L hb)
  have hkey := gradedPressure_le_add_mul_maxExponent L hβ hbinf
  rw [← coe_skeletonPressure L hq hq0 hqtop hβ hb,
    ← coe_skeletonPressure L hq hq0 hqtop le_rfl hb,
    coe_mul_eq_coe hbinf (maxExponent_ne_top L R) β, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hkey
  exact hkey

/-- **The floor's affine lower bound, in `ℝ`.** Here `0 ≤ β`; `qmin`, neither `0` nor `⊤`, is a
production floor; and the counting rate at `R` is positive. -/
theorem add_mul_log_le_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {β : ℝ} (hβ : 0 ≤ β) {R : V} (hb : 0 < gradedPressure L 0 R) :
    skeletonPressure L R 0 + β * (ENNReal.log qmin).toReal ≤ skeletonPressure L R β := by
  have hkey := add_mul_log_le_gradedPressure L hq hβ R
  rw [← coe_skeletonPressure L hq hq0 hqtop hβ hb,
    ← coe_skeletonPressure L hq hq0 hqtop le_rfl hb,
    coe_mul_eq_coe (by simpa using hq0) (by simpa using hqtop) β, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hkey
  exact hkey

/-- **The pressure is continuous up to and including the grade `0`.** Convexity gives continuity at
every positive grade; at `0` the two affine bounds supplied by the production floor and the peak
exponent close on the counting rate, so the pressure cannot jump there. Here `qmin`, neither `0` nor
`⊤`, is a production floor and the counting rate at `R` is positive. -/
theorem continuousOn_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {R : V} (hb : 0 < gradedPressure L 0 R) :
    ContinuousOn (skeletonPressure L R) (Set.Ici 0) := by
  have hconv := convexOn_skeletonPressure L hq hq0 hqtop hb
  have hint : ContinuousOn (skeletonPressure L R) (Set.Ioi 0) := by
    simpa only [interior_Ici] using hconv.continuousOn_interior
  have hcont : ∀ c : ℝ, Tendsto (fun β : ℝ => skeletonPressure L R 0 + β * c)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (skeletonPressure L R 0)) := by
    intro c
    have h1 : Continuous fun β : ℝ => skeletonPressure L R 0 + β * c :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h2 := h1.tendsto (0 : ℝ)
    simp only [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hzero : ContinuousWithinAt (skeletonPressure L R) (Set.Ici 0) 0 := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hcont (ENNReal.log qmin).toReal) (hcont (maxExponent L R).toReal)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun β hβ => ?_)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun β hβ => ?_)
    · exact add_mul_log_le_skeletonPressure L hq hq0 hqtop hβ hb
    · exact skeletonPressure_le_add_mul L hq hq0 hqtop hβ hb
  intro z hz
  have hz' : (0 : ℝ) ≤ z := hz
  rcases eq_or_lt_of_le hz' with hz0 | hz0
  · exact hz0 ▸ hzero
  · exact (hint.continuousAt (Ioi_mem_nhds hz0)).continuousWithinAt

/-- **The pressure of a law inhabits the convex-pressure bundle.** A strictly positive proper
law with a positive counting rate and a negative pressure at grade one has a convex,
non-increasing, continuous real pressure on `[0,∞)`, positive at `0` and negative at `1`. This
is the object the tangent and root theory of a pressure function consumes, supplied here from a
law rather than assumed. -/
theorem isPressure_skeletonPressure (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q)
    (hq0 : qmin ≠ 0) (hqtop : qmin ≠ ⊤)
    {R : V} (hb : 0 < gradedPressure L 0 R) (hone : gradedPressure L 1 R < 0) :
    IsPressure (skeletonPressure L R) := by
  refine ⟨convexOn_skeletonPressure L hq hq0 hqtop hb,
    antitoneOn_skeletonPressure L hq hq0 hqtop hb,
    continuousOn_skeletonPressure L hq hq0 hqtop hb, ?_, ?_⟩
  · have h := hb
    rw [← coe_skeletonPressure L hq hq0 hqtop le_rfl hb] at h
    exact_mod_cast h
  · have h := hone
    rw [← coe_skeletonPressure L hq hq0 hqtop zero_le_one hb] at h
    exact_mod_cast h

end PressureFiniteness

end PricedGrammars
