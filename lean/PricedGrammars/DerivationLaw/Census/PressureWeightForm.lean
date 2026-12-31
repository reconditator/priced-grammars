/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.GradedStratumFamily
public import PricedGrammars.DerivationLaw.Census.PressureFiniteness
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Census.PressureWallIdentity
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The pressure of a priced law: its bounds, convexity and continuity, the two abscissas it fixes,
  and its named readings

A skeleton with a row assignment has, at each start rule and each real grade `β`, a stratum sum
`S_n(β)` — the total `β`-th power mass of the derivations applying exactly `n` productions — whose
exponential growth rate is the **pressure** `𝒫(β)`. This module settles the elementary shape of that
growth rate at the drawn assignments (the output rows of a priced grammar, or the rows a cut pricing
draws) on a skeleton, and reads off its named values.

Everything rests on one quantitative fact: such an assignment has a strictly positive least output
`P_min`, and that is a **production floor** for the offspring law of its rows. The floor caps a
grade's count by `P_min⁻¹ ^ n` and holds each of its derivations' weights between `P_min ^ n` and
one, so every stratum sum is finite at EVERY real grade — negative grades included, where a single
null derivation would otherwise send it to infinity — and the growth rate is caught between two
affine functions of the grade. Finiteness at a negative grade is what carries Hölder's inequality,
the convexity of the pressure, and the geometric dichotomy of the tilted stratum series past the
nonnegative half-line the graded layer was stated on.

The second ingredient is structural: on a productive skeleton the derivations from a rule are
infinitely many exactly when a rule at or below it lies on a cycle of the dependency graph, and
since each grade holds only finitely many derivations that is the same as infinitely many grades
being achievable. So the pressure is the constant `⊥` exactly on a cycle-free reach, and is a finite
convex non-increasing function of the grade on the whole real line otherwise. A real-valued function
convex on the whole (open) line is continuous there, so the real reading `realPressure` is
continuous on the whole line, and therefore on every set of grades, its endpoints included. On a
convex set of grades on which the growth rate is finite — neither `⊥` nor `⊤` — the real reading is
convex and continuous; the finiteness keeps the caller out of the junk value `0` that `toReal` puts
at `⊥` and `⊤`, and at a nonempty such set it already forces a reachable cycle.

From those two the module reads off the two abscissas. The **size decay rate** `-𝒫(1)` is
strictly positive — some parameter above one already keeps the exponential moment of the
derivation size finite — and it is exactly the abscissa of that moment. The **discovery exponent**
is the abscissa of finiteness of the powered derivation sum: where the census grows exponentially
it is the unique nonnegative root of the pressure and lies strictly inside `(0,1)`, and where the
census does not grow, convexity pushes the pressure strictly negative at every positive grade and
the exponent collapses to zero.

Finally the pressure carries the thermodynamic formalism of the derivation law in the own
objects: its value at `0` is the growth rate of the census, its root is the discovery exponent, its
order-two strata sum to the collision probability, it is convex, the intercept of its tangent at a
point of differentiability is minus its convex conjugate read at the slope, and its left slope at
one is minus its left derivative there.

The floor estimates on the graded layer are read from other modules: finiteness of a grade's
census under a floor (`PressureWeightForm.gradedSum_ne_top_of_floor`, in `GradedStratumFamily`),
its two-sided geometric bounds (`PressureWeightForm.gradedSum_le_pow`,
`PressureWeightForm.pow_le_gradedSum`, in `TiltSupersolution`), the affine bounds on the
pressure, Hölder, convexity and monotonicity on the whole real line (`PressureFiniteness`), and
the geometric shift of a growth rate with its Cauchy–Hadamard dichotomy (`GradedMass`).

## Main results

Bounds, the cycle dichotomy, convexity:
* `Skeleton.poweredSum_eq_top_of_zero_lt_pressure` — at an order with positive pressure the
  powered sum is infinite, at any rows.
* `PressureWeightForm.frequently_nonempty_stratum_of_not_isAcyclicBelow`,
  `PressureWeightForm.gradedPressure_eq_bot_of_isAcyclicBelow` — the two arms of the cycle
  dichotomy, read on the strata.
* `Skeleton.census_le_pow_inv_leastCharge`, `Skeleton.pressure_le_coe_leastCharge`,
  `Skeleton.mul_log_leastCharge_le_realPressure`, `Skeleton.strataSum_ne_top_of_isDrawnRows`,
  `Skeleton.pressure_ne_top_of_isDrawnRows`, `Skeleton.pressure_eq_bot_iff_isAcyclicBelow`,
  `Skeleton.convexOn_realPressure`, `Skeleton.antitone_realPressure` — the floor estimates at a
  drawn assignment: the count and affine bounds (the lower one where a cycle is reachable),
  finiteness at every real grade, the cycle dichotomy, and convexity and monotonicity where a cycle
  is reachable.

Continuity:
* `Skeleton.continuous_realPressure` — where a cycle is reachable, the real reading of the
  growth rate is continuous on the whole real line.
* `Skeleton.convexOn_continuousOn_realPressure_of_finite` — on every convex set of grades on
  which the growth rate is finite, the real reading is both convex and continuous, endpoints
  included.

The two abscissas:
* `Skeleton.sizeDecayRate_eq_coe_neg_realPressure_one`,
  `Skeleton.lintegral_exp_nodeCount_ne_top_of_lt`, `Skeleton.lintegral_exp_nodeCount_eq_top_of_lt` —
  at drawn rows with a reachable cycle, the size decay rate is minus the real pressure at grade one,
  and it is the abscissa of the exponential moment of the derivation size (its strict positivity is
  `Skeleton.sizeDecayRate_pos_of_isDrawnRows`, in `SizeExponentialMoment`).
* `Skeleton.isPressure_realPressure`, `Skeleton.discoveryExponent_root`,
  `Skeleton.discoveryExponent_eq_zero_of_censusGrowth_nonpos` — the discovery exponent as the unique
  nonnegative root of the pressure where the census grows exponentially and a cycle is reachable,
  and its collapse to zero without exponential census growth.
* `Skeleton.tsum_strataSum_mul_pow` — the stratum series is the sum over derivations of
  `Q(τ)^β·x^{|τ|}`, `Q(τ)` the likelihood of `τ` under the rows `Q`.
* `Skeleton.discoveryExponent_eq_sInf_pressure_neg` — the discovery exponent read off the
  pressure.
* `PricedDiscoveryLaw.poweredSum_one_ne_top`, `PricedDiscoveryLaw.discoveryExponent_nonneg`,
  `PricedDiscoveryLaw.discoveryExponent_lt_one`, `PricedDiscoveryLaw.poweredSum_ne_top_of_lt` —
  at a drawn assignment on a skeleton: the powered sum is finite at order one and at
  every order past the discovery exponent, which lies in `[0, 1)`.

The strata and the named readings:
* `CensusCountingRegular.eventually_toReal_strataSum_le`,
  `CensusCountingRegular.eventually_le_toReal_strataSum`,
  `CensusCountingRegular.toReal_strataSum_eq_gradedSum`,
  `CensusCountingRegular.stratumProb_eq_prob`, `CensusCountingRegular.stratumProb_pos` — where a
  cycle is reachable, the census of a grade is eventually below `exp(n·(𝒫(β) + ε))`, and above
  `exp(n·(𝒫(β) − ε))` along a set of sizes where the strata converge; the census is the graded
  sum of the stratum's derivation probabilities, which are strictly positive.
* `CensusPressure.discoveryExponent_eq_zero_of_nonpos_or_isAcyclicBelow`,
  `CensusPressure.tangentIntercept_eq_neg_iSup` — at every priced law and start, the discovery
  exponent vanishes without census growth or without a reachable cycle, and the tangent intercept
  is minus the Legendre conjugate at the slope (where the pressure is finite near a point of
  differentiability).
* `Skeleton.discoveryExponent_root_of_isDrawnRows`,
  `Skeleton.convexOn_realPressure_of_isDrawnRows`,
  `Skeleton.hasDerivWithinAt_leftDeriv_realPressure_one`,
  `Skeleton.hasDerivWithinAt_rightDeriv_realPressure_one`,
  `Skeleton.leftDeriv_le_rightDeriv_realPressure_one` — the root of the real pressure and its
  one-sided slopes at order one.
* `Skeleton.neg_realPressure_one_pos` — at drawn rows with a cycle below the start the size decay
  rate `-𝒫(1)` is positive.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, tilts or normalises a law: the rows are the caller's,
  and the only thing read off them is their least output, which the pricing already fixes. The ratio
  `x` of the stratum series and the grade `β` are variables of the statements, not edits of any row.
* **Every real grade.** The graded layer's finiteness and convexity statements carry `0 ≤ β`
  because a grade's census can be `⊤` at a negative grade once some derivation is null. A
  production floor removes that possibility outright, so the statements here are at an arbitrary
  real grade, and the nonnegative-grade readings are instances. Convexity and continuity are on the
  whole line; the restriction to a caller's set is a restriction, not a hypothesis, and
  `ContinuousOn` on that set holds at its endpoints, with no interior taken anywhere.
* **The junk value of the real pressure.** The real reading of the pressure is `toReal` of the
  growth rate, which is `0` on a cycle-free reach. The statements about that reading therefore carry
  the hypothesis that a cycle is reachable (or a finiteness or census growth hypothesis that implies
  it), apart from its identification with `PressureFiniteness.skeletonPressure`
  (`Skeleton.realPressure_eq_skeletonPressure`); the other case is stated on the `EReal` reading,
  where it is the constant `⊥`.
* **No growth hypothesis for regularity.** Continuity asks neither that the census grow nor that a
  reachable cycle carry a choice: a reachable cycle, however rigid, is all the structure consumed.
* **Productivity is assumed only once.** The least output of a drawn assignment is positive because
  every rule carries a production and the pricing's output is positive there; the drawn-assignment
  statements do not consume productivity of the skeleton. The strata arm of the cycle dichotomy
  (`PressureWeightForm.frequently_nonempty_stratum_of_not_isAcyclicBelow`) does, as `G.Absorbing`,
  which is productivity (`Skeleton.absorbing_iff_productive`).
* **The count of a grade is `toReal`-free.** The census at grade zero is the cardinality of the
  grade, read in `[0, ∞]`; the bounds are inequalities of extended values and no side condition is
  needed to make them meaningful.
* **Where the Legendre clause is read.** It is read where the pressure is finite near the grade;
  then no cyclic component is out of reach and the pressure is real at every grade, so the
  conjugate is the `EReal` supremum of real numbers.
* **The discovery exponent off its root.** When the census does not grow, or no cyclic component
  is reachable (the census growth is then `−∞`), the discovery exponent is `0`.

## Scope

1. **No spectral reading.** The pressure is not identified here with the logarithm of any spectral
   radius, and no branching gap is proved; those are statements about a path class and live
   elsewhere.
2. **Derivatives only where assumed.** Beyond the one-sided derivatives at order one that
   convexity gives (`Skeleton.hasDerivWithinAt_leftDeriv_realPressure_one`,
   `Skeleton.hasDerivWithinAt_rightDeriv_realPressure_one`), nothing here proves
   differentiability of the pressure or computes its slope at the root. The tangent intercept and
   the conjugate are related only at
   grades where differentiability is a hypothesis; the conjugate at other slopes, and at corners,
   is not treated. No rate of convergence of the strata to their growth rate is given.
3. **No modulus.** Continuity is proved through convexity on an open set; no Lipschitz constant,
   local or global, is extracted.
4. **Strictness is not claimed.** The convexity is the weak one, and no statement rules out an
   affine stretch.
5. **No counting function.** The abscissa statements are about the powered derivation sum and the
   exponential moment of the size, not about a counting function of the derivation probabilities.
6. **A cycle-free reach is carried, not refined.** Where the real reading would be junk the
   statements are conditioned on a reachable cycle; the cycle-free case is settled only as
   `𝒫 ≡ ⊥`. On an empty set of grades the convex-continuous statement holds vacuously.
7. **Only the real reading is convex.** The extended-real growth rate itself is not claimed convex
   as a map into `EReal`.
8. **Roots are sought on the nonnegative grades.** Uniqueness of the root of the pressure is
   claimed for `0 ≤ β`; nothing is claimed about zeros at negative grades.
9. **The floor is the least output, not an optimal one.** No claim is made that the affine bounds
   are attained, or that a better floor exists.

## Tags

skeleton, derivation, stratum sum, pressure, convexity, continuity, production floor,
size decay rate, discovery exponent, Cauchy–Hadamard, Legendre transform, convex conjugate,
tangent intercept, collision probability, census growth
-/

@[expose] public section
section PressureBounds

open Filter Set

open scoped Topology ENNReal

namespace PricedGrammars

namespace PressureWeightForm

open DerivationLaw GradedCensusStratum GradedStratumFamily ConvexPressure

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A cycle below the start, and unbounded derivations -/

section AcyclicBelow

variable [DecidableEq V]

/-- **A cycle in the reach makes infinitely many grades achievable.** Here every rule has a complete
derivation. -/
theorem frequently_nonempty_stratum_of_not_isAcyclicBelow (hG : G.Absorbing) {s : V}
    (h : ¬ Condensation.IsAcyclicBelow G s) : ∃ᶠ n in atTop, Nonempty (Stratum G n s) :=
  frequently_nonempty_stratum_of_infinite
    (DerivationCount.infinite_derivation_of_not_acyclicBelow hG
      fun hall => h ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).2 hall))

/-- **A cycle-free reach puts the pressure of a proper law at `⊥`**, at every real grade: the
derivations are finitely many, so every grade past the largest of their sizes is empty and its
census vanishes. -/
theorem gradedPressure_eq_bot_of_isAcyclicBelow (L : ProperLaw G) {s : V}
    (h : Condensation.IsAcyclicBelow G s) (β : ℝ) : gradedPressure L β s = ⊥ := by
  have hfin : Finite (G.Derivation s) :=
    DerivationCount.finite_derivation_of_acyclicBelow
      ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).1 h)
  obtain ⟨N, hN⟩ := (Set.finite_range fun t : G.Derivation s => nodeCount t).bddAbove
  have hzero : ∀ n : ℕ, N < n → gradedSum L β n s = 0 := by
    intro n hn
    have hempty : IsEmpty (Stratum G n s) := by
      refine ⟨fun w => ?_⟩
      have hb : nodeCount w.derivation ≤ N := hN ⟨w.derivation, rfl⟩
      rw [w.nodeCount_derivation] at hb
      exact absurd hb (not_le.2 hn)
    rw [gradedSum_eq_sum]
    exact Finset.sum_of_isEmpty _
  refine Eq.trans (ExpGrowth.expGrowthSup_congr ?_) ExpGrowth.expGrowthSup_zero
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [hzero n hn, Pi.zero_apply]

end AcyclicBelow

end PressureWeightForm

namespace Skeleton

open DerivationLaw GradedCensusStratum GradedStratumFamily ConvexPressure PressureWeightForm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The law of the rows and its production floor -/

omit [DecidableEq V] in
/-- **The real pressure of a proper row assignment is the pressure of the law of its rows**, read in
`ℝ`. -/
theorem realPressure_eq_skeletonPressure (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (s : V) :
    G.realPressure Q s = PressureFiniteness.skeletonPressure (G.rowsLaw Q hQp) s := by
  funext β
  rw [G.realPressure_apply Q s β, G.pressure_eq_gradedPressure Q hQp s β]
  rfl

/-! ### The census and the pressure, capped by the floor -/

/-- **The census is capped by the reciprocal of the least output**, geometrically in the size: a
derivation of `n` productions carries at least `P_min ^ n`, and the total derivation mass is at most
one. Here `Q` is priced rows. -/
theorem census_le_pow_inv_leastCharge [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (n : ℕ) : G.census Q s n ≤ ENNReal.ofReal (G.leastCharge Q)⁻¹ ^ n := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos : 0 < G.leastCharge Q := leastCharge_pos_of_isDrawnRows hQ
  rw [G.census_eq Q s n, G.strataSum_eq_gradedSum Q hQp s n 0, ENNReal.ofReal_inv_of_pos hpos]
  exact gradedSum_zero_le_pow_inv (G.rowsLaw Q hQp)
    (ofReal_leastCharge_le_productionLaw Q hQp) n s

/-- **The pressure is capped by `(1 + |β|) log (1/P_min)`** at every real grade: the floor caps both
the count of a grade and the weight of each of its derivations. Here `Q` is priced rows. -/
theorem pressure_le_coe_leastCharge [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (β : ℝ) :
    G.pressure Q s β ≤ (((1 + |β|) * Real.log (1 / G.leastCharge Q) : ℝ) : EReal) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [G.pressure_eq_gradedPressure Q hQp s β]
  exact gradedPressure_le_coe (G.rowsLaw Q hQp) (ofReal_leastCharge_le_productionLaw Q hQp)
    (leastCharge_pos_of_isDrawnRows hQ) (leastCharge_le_one Q hQp) β s

/-- **The pressure is finite above** at every real grade. Here `Q` is priced rows. -/
theorem pressure_ne_top_of_isDrawnRows [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (β : ℝ) : G.pressure Q s β ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (pressure_le_coe_leastCharge hQ s β)

/-- **Every grade's census is finite** at a priced law. -/
theorem strataSum_ne_top_of_isDrawnRows [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V) (n : ℕ)
    (β : ℝ) : G.strataSum Q s n β ≠ ⊤ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [G.strataSum_eq_gradedSum Q hQp s n β]
  exact gradedSum_ne_top_of_floor (G.rowsLaw Q hQp) (ofReal_leastCharge_le_productionLaw Q hQp)
    (ENNReal.ofReal_ne_zero_iff.2 (leastCharge_pos_of_isDrawnRows hQ)) β n s

/-! ### The two cases: a cycle in the reach, or none -/

/-- **A cycle-free reach puts the pressure at `⊥` at every grade, and nothing else does.** Here `Q`
is priced rows. -/
theorem pressure_eq_bot_iff_isAcyclicBelow [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    (∀ β : ℝ, G.pressure Q s β = ⊥) ↔ Condensation.IsAcyclicBelow G s := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  constructor
  · intro hbot
    by_contra hcyc
    refine absurd (hbot 0) ?_
    rw [G.pressure_eq_gradedPressure Q hQp s 0]
    exact gradedPressure_ne_bot_of_floor (G.rowsLaw Q hQp)
      (ofReal_leastCharge_le_productionLaw Q hQp) (leastCharge_pos_of_isDrawnRows hQ)
      (leastCharge_le_one Q hQp) 0
      (frequently_nonempty_stratum_of_not_isAcyclicBelow
        (DerivationLaw.absorbing_of_isSubcritical (G.rowsLaw Q hQp)
          (BatchCollision.isSubcritical_rowsLaw hQ hQp)) hcyc)
  · intro hacyc β
    rw [G.pressure_eq_gradedPressure Q hQp s β]
    exact gradedPressure_eq_bot_of_isAcyclicBelow (G.rowsLaw Q hQp) hacyc β

/-- **A cycle in the reach keeps the pressure finite below** at every real grade. Here `Q` is priced
rows. -/
theorem pressure_ne_bot_of_not_isAcyclicBelow [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (β : ℝ) : G.pressure Q s β ≠ ⊥ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [G.pressure_eq_gradedPressure Q hQp s β]
  exact gradedPressure_ne_bot_of_floor (G.rowsLaw Q hQp)
    (ofReal_leastCharge_le_productionLaw Q hQp) (leastCharge_pos_of_isDrawnRows hQ)
    (leastCharge_le_one Q hQp) β
    (frequently_nonempty_stratum_of_not_isAcyclicBelow
      (DerivationLaw.absorbing_of_isSubcritical (G.rowsLaw Q hQp)
        (BatchCollision.isSubcritical_rowsLaw hQ hQp)) hcyc)

/-- **The real pressure carries the whole growth rate** where a cycle is reachable. Here `Q` is
priced rows. -/
theorem coe_realPressure [Nonempty ((R : V) × G.Production R)] {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (β : ℝ) :
    ((G.realPressure Q s β : ℝ) : EReal) = G.pressure Q s β := by
  rw [G.realPressure_apply Q s β]
  exact EReal.coe_toReal (pressure_ne_top_of_isDrawnRows hQ s β)
    (pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc β)

/-- **The real pressure is convex on the whole line** where a cycle is reachable. Here `Q` is priced
rows. -/
theorem convexOn_realPressure [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ConvexOn ℝ Set.univ (G.realPressure Q s) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [realPressure_eq_skeletonPressure Q hQp s]
  refine convexOn_skeletonPressure_univ (G.rowsLaw Q hQp)
    (ofReal_leastCharge_le_productionLaw Q hQp)
    (ENNReal.ofReal_ne_zero_iff.2 (leastCharge_pos_of_isDrawnRows hQ)) (fun β => ?_)
    (fun β => ?_)
  · rw [← G.pressure_eq_gradedPressure Q hQp s β]
    exact pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc β
  · rw [← G.pressure_eq_gradedPressure Q hQp s β]
    exact pressure_ne_top_of_isDrawnRows hQ s β

/-- **The real pressure is non-increasing on the whole line** where a cycle is reachable. Here `Q`
is priced rows. -/
theorem antitone_realPressure [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) : Antitone (G.realPressure Q s) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [realPressure_eq_skeletonPressure Q hQp s]
  refine antitone_skeletonPressure (G.rowsLaw Q hQp) (fun β => ?_) (fun β => ?_)
  · rw [← G.pressure_eq_gradedPressure Q hQp s β]
    exact pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc β
  · rw [← G.pressure_eq_gradedPressure Q hQp s β]
    exact pressure_ne_top_of_isDrawnRows hQ s β

/-! ### The powered sum on either side of the pressure's sign -/

/-- **A negative pressure makes the powered sum finite**, at every real order. Here `Q` is priced
rows. -/
theorem poweredSum_ne_top_of_pressure_neg [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (β : ℝ) (h : G.pressure Q s β < 0) : G.poweredSum Q β s ≠ ⊤ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [BatchCollision.poweredSum_eq_derivMass Q hQp β s]
  refine GradedMass.derivMass_ne_top_of_gradedPressure_neg (G.rowsLaw Q hQp) (fun n => ?_) ?_
  · rw [← G.strataSum_eq_gradedSum Q hQp s n β]
    exact strataSum_ne_top_of_isDrawnRows hQ s n β
  · rwa [← G.pressure_eq_gradedPressure Q hQp s β]

omit [DecidableEq V] in
/-- At an order with positive pressure the powered sum is infinite. -/
lemma poweredSum_eq_top_of_zero_lt_pressure {Q : G.ProdFun} {s : V} {β : ℝ}
    (hpos : 0 < G.pressure Q s β) : G.poweredSum Q β s = ⊤ := by
  by_contra hne
  rw [CensusPressure.poweredSum_eq_tsum_strataSum] at hne
  obtain ⟨a, ha1, ha2⟩ := EReal.lt_iff_exists_real_btwn.1 hpos
  have ha0 : 0 < a := by exact_mod_cast ha1
  have hfr := ExpGrowth.frequently_exp_le (u := fun n => G.strataSum Q s n β) ha2
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hev : ∀ᶠ n in atTop, G.strataSum Q s n β < 1 := ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually hev).exists
  rw [show ((a : EReal) * (n : EReal)).exp = ENNReal.ofReal (Real.exp (a * n)) by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]] at hn1
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a * n)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  exact absurd (this.trans hn1) (not_le.2 hn2)

/-! ### The size decay rate and the exponential moment of the size -/

/-- **The real pressure at grade one is strictly negative** where a cycle is reachable. Here `Q` is
priced rows. -/
theorem realPressure_one_neg_of_not_isAcyclicBelow [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    G.realPressure Q s 1 < 0 := by
  have hcoe : ((G.realPressure Q s 1 : ℝ) : EReal) < ((0 : ℝ) : EReal) := by
    rw [coe_realPressure hQ hcyc 1, EReal.coe_zero]
    exact pressure_one_neg_of_isDrawnRows hQ s
  exact_mod_cast hcoe

/-- **The size decay rate is minus the real pressure at grade one** where a cycle is reachable. Here
`Q` is priced rows. -/
theorem sizeDecayRate_eq_coe_neg_realPressure_one [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    G.sizeDecayRate Q s = ((-G.realPressure Q s 1 : ℝ) : EReal) := by
  rw [G.sizeDecayRate_eq Q s, EReal.coe_neg, coe_realPressure hQ hcyc 1]

/-- **Below the decay rate the exponential moment of the size is finite.** Here `Q` is proper drawn
rows and a cyclic component is reachable from `s`. -/
theorem lintegral_exp_nodeCount_ne_top_of_lt [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {t : ℝ} (ht : t < -G.realPressure Q s 1) :
    ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
        ∂G.derivationMeasure Q hQp s ≠ ⊤ := by
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  rw [G.lintegral_exp_nodeCount_eq_mgf Q hQp hsub t s]
  refine mgf_ne_top_of_log_lt_neg_gradedPressure_one (G.rowsLaw Q hQp) ?_
  rw [log_ofReal_exp t, ← G.sizeDecayRate_eq_neg_gradedPressure Q hQp s,
    sizeDecayRate_eq_coe_neg_realPressure_one hQ hcyc]
  exact_mod_cast ht

/-- **Above the decay rate the exponential moment of the size is infinite.** Here `Q` is proper
drawn rows and a cyclic component is reachable from the start `s`. -/
theorem lintegral_exp_nodeCount_eq_top_of_lt [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {t : ℝ} (ht : -G.realPressure Q s 1 < t) :
    ∫⁻ τ : G.Derivation s, ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ)))
        ∂G.derivationMeasure Q hQp s = ⊤ := by
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  rw [G.lintegral_exp_nodeCount_eq_mgf Q hQp hsub t s]
  refine mgf_eq_top_of_neg_gradedPressure_one_lt_log (G.rowsLaw Q hQp) ?_
  rw [log_ofReal_exp t, ← G.sizeDecayRate_eq_neg_gradedPressure Q hQp s,
    sizeDecayRate_eq_coe_neg_realPressure_one hQ hcyc]
  exact_mod_cast ht

/-! ### The stratum series on either side of the radius -/

/-- **Below the radius the stratum series is finite**, at every real grade. Here `Q` is priced
rows and `z` is positive. -/
theorem tsum_strataSum_mul_pow_ne_top [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (β : ℝ) {z : ℝ} (hz : 0 < z) (h : ((Real.log z : ℝ) : EReal) < -G.pressure Q s β) :
    ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal z ^ n ≠ ⊤ := by
  refine ExpGrowth.tsum_mul_pow_ne_top (u := fun n => G.strataSum Q s n β)
    (fun n => strataSum_ne_top_of_isDrawnRows hQ s n β)
    (ENNReal.ofReal_ne_zero_iff.2 hz) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.log_ofReal_of_pos hz, ← G.pressure_eq Q s β]
  exact h

omit [DecidableEq V] in
/-- **Above the radius the stratum series diverges**, at every real grade. -/
theorem tsum_strataSum_mul_pow_eq_top (Q : G.ProdFun) (s : V) (β : ℝ) {z : ℝ} (hz : 0 < z)
    (h : -G.pressure Q s β < ((Real.log z : ℝ) : EReal)) :
    ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal z ^ n = ⊤ := by
  refine ExpGrowth.tsum_mul_pow_eq_top (u := fun n => G.strataSum Q s n β)
    (ENNReal.ofReal_ne_zero_iff.2 hz) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.log_ofReal_of_pos hz, ← G.pressure_eq Q s β]
  exact h

/-! ### The discovery exponent as the root of the pressure -/

/-- **The pressure of a priced law inhabits the convex-pressure bundle**, where the
census grows exponentially. -/
theorem isPressure_realPressure [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hb : 0 < G.censusGrowth Q s) : IsPressure (G.realPressure Q s) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [realPressure_eq_skeletonPressure Q hQp s]
  refine PressureFiniteness.isPressure_skeletonPressure (G.rowsLaw Q hQp)
    (ofReal_leastCharge_le_productionLaw Q hQp)
    (ENNReal.ofReal_ne_zero_iff.2 (leastCharge_pos_of_isDrawnRows hQ))
    ENNReal.ofReal_ne_top ?_ ?_
  · rw [← G.pressure_eq_gradedPressure Q hQp s 0, ← G.censusGrowth_eq Q s]
    exact hb
  · rw [← G.pressure_eq_gradedPressure Q hQp s 1]
    exact pressure_one_neg_of_isDrawnRows hQ s

/-- **The discovery exponent is the root of the pressure**, where the census grows exponentially and
a cycle is reachable: the powered sum is finite exactly past the root. Here `Q` is priced
rows. -/
theorem discoveryExponent_eq_rootAt_zero [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hb : 0 < G.censusGrowth Q s) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    G.discoveryExponent Q s = rootAt (G.realPressure Q s) 0 := by
  rw [G.discoveryExponent_eq Q s]
  refine GradedMass.sInf_finiteMassSet_eq_rootAt_zero
    (isPressure_realPressure hQ hb) (fun β hβ => ?_) (fun β hβ => ?_)
  · refine poweredSum_ne_top_of_pressure_neg hQ β ?_
    rw [← coe_realPressure hQ hcyc β]
    exact_mod_cast hβ
  · refine poweredSum_eq_top_of_zero_lt_pressure ?_
    rw [← coe_realPressure hQ hcyc β]
    exact_mod_cast hβ

/-- **The discovery exponent is the unique nonnegative root of the pressure**, interior to `(0,1)`,
where the census grows exponentially and a cycle is reachable. Here `Q` is priced rows. -/
theorem discoveryExponent_root [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hb : 0 < G.censusGrowth Q s) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    0 < G.discoveryExponent Q s ∧ G.discoveryExponent Q s < 1 ∧
      G.realPressure Q s (G.discoveryExponent Q s) = 0 ∧
      ∀ β : ℝ, 0 ≤ β → G.realPressure Q s β = 0 → β = G.discoveryExponent Q s := by
  have hP := isPressure_realPressure hQ hb
  have hroot := discoveryExponent_eq_rootAt_zero hQ hb hcyc
  obtain ⟨h0, h1⟩ := ConvexPressure.rootAt_zero_mem_Ioo hP
  refine ⟨hroot ▸ h0, hroot ▸ h1, hroot ▸ ConvexPressure.P_rootAt_zero_eq_zero hP,
    fun β hβ0 hβ => ?_⟩
  rcases le_or_gt β 1 with hβ1 | hβ1
  · rw [hroot]
    exact ConvexPressure.eq_rootAt_zero_of_apply_eq_zero hP ⟨hβ0, hβ1⟩ hβ
  · refine absurd hβ (ne_of_lt (lt_of_le_of_lt ?_ hP.apply_one_neg))
    exact hP.antitoneOn (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hβ0) hβ1.le

/-- **A census that does not grow exponentially puts the discovery exponent at zero.** Convexity
carries the two values `𝒫(0) ≤ 0` and `𝒫(1) < 0` to a negative pressure at every grade in `(0,1]`,
so every such grade already has a finite powered sum. Here `Q` is priced rows. -/
theorem discoveryExponent_eq_zero_of_censusGrowth_nonpos [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hb : G.censusGrowth Q s ≤ 0) :
    G.discoveryExponent Q s = 0 := by
  have hneg : ∀ β : ℝ, 0 < β → β ≤ 1 → G.pressure Q s β < 0 := by
    intro β hβ0 hβ1
    by_cases hcyc : Condensation.IsAcyclicBelow G s
    · rw [(pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hcyc β]
      exact EReal.bot_lt_zero
    · have hconv := convexOn_realPressure hQ hcyc
      have hP1 : G.realPressure Q s 1 < 0 :=
        realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc
      have hP0 : G.realPressure Q s 0 ≤ 0 := by
        have hc : ((G.realPressure Q s 0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
          rw [coe_realPressure hQ hcyc 0, EReal.coe_zero, ← G.censusGrowth_eq Q s]
          exact hb
        exact_mod_cast hc
      have hcomb := hconv.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) hβ0.le
        (by linarith : (0 : ℝ) ≤ 1 - β) (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hcomb
      have hPβ : G.realPressure Q s β < 0 := by nlinarith
      have hc : ((G.realPressure Q s β : ℝ) : EReal) < ((0 : ℝ) : EReal) := by
        exact_mod_cast hPβ
      rwa [coe_realPressure hQ hcyc β, EReal.coe_zero] at hc
  have hmem : ∀ β : ℝ, 0 < β → β ≤ 1 → β ∈ {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} :=
    fun β h1 h2 => ⟨h1.le, poweredSum_ne_top_of_pressure_neg hQ β (hneg β h1 h2)⟩
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := ⟨0, fun _ hb' => hb'.1⟩
  have hne : ({β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤}).Nonempty := ⟨1, hmem 1 one_pos le_rfl⟩
  rw [G.discoveryExponent_eq Q s]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf hne fun b hb' => hb'.1)
  have hle := csInf_le hbdd (hmem (min ε 1) (lt_min hε one_pos) (min_le_right _ _))
  have := min_le_left ε 1
  linarith

end Skeleton

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- At priced rows the powered derivation sum is finite at order one. -/
theorem PricedDiscoveryLaw.poweredSum_one_ne_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    G.poweredSum Q (1 : ℝ) s ≠ ⊤ := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  exact Skeleton.poweredSum_ne_top_of_pressure_neg hQ 1
    (Skeleton.pressure_one_neg_of_isDrawnRows hQ s)

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The discovery exponent at priced rows is nonnegative. -/
theorem PricedDiscoveryLaw.discoveryExponent_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    (0 : ℝ) ≤ G.discoveryExponent Q s := by
  rw [G.discoveryExponent_eq Q s]
  exact le_csInf ⟨1, zero_le_one, poweredSum_one_ne_top hQ s⟩ fun _ hb => hb.1

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The powered derivation sum is finite at every order strictly past the discovery exponent. Here
`Q` is priced rows. -/
theorem PricedDiscoveryLaw.poweredSum_ne_top_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    {β : ℝ} (hβ : G.discoveryExponent Q s < β) : G.poweredSum Q β s ≠ ⊤ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hne : {b : ℝ | 0 ≤ b ∧ G.poweredSum Q b s ≠ ⊤}.Nonempty :=
    ⟨1, zero_le_one, poweredSum_one_ne_top hQ s⟩
  rw [G.discoveryExponent_eq Q s] at hβ
  obtain ⟨b, ⟨_, hbtop⟩, hblt⟩ := exists_lt_of_csInf_lt hne hβ
  refine ne_top_of_le_ne_top hbtop ?_
  rw [G.poweredSum_eq Q β s, G.poweredSum_eq Q b s]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  refine ENNReal.rpow_le_rpow_of_exponent_ge ?_ hblt.le
  exact ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hQp τ)

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The discovery exponent at priced rows is below one: where the census grows it is
the interior root of the pressure, and where it does not the exponent is zero. -/
theorem PricedDiscoveryLaw.discoveryExponent_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    G.discoveryExponent Q s < (1 : ℝ) := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  rcases le_or_gt (G.censusGrowth Q s) 0 with hb | hb
  · rw [Skeleton.discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ hb]
    exact zero_lt_one
  · have hcyc : ¬ Condensation.IsAcyclicBelow G s := by
      intro hac
      have hbot := (Skeleton.pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hac 0
      rw [G.censusGrowth_eq Q s, hbot] at hb
      exact absurd hb (by simp)
    exact (Skeleton.discoveryExponent_root hQ hb hcyc).2.1

open Filter Topology MeasureTheory in
open scoped ENNReal NNReal in
open DerivationLaw in
/-- **The census of a grade is eventually below its growth rate**, at every grade and every slack:
the exponential growth rate of a sequence caps it from above past every slack. Here `Q` is priced
rows and a cyclic component is reachable from `s`. -/
theorem CensusCountingRegular.eventually_toReal_strataSum_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} [Nonempty ((R : V) × G.Production
        R)]
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G
        s)
    (β : ℝ) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∀ᶠ (n : ℕ) in Filter.atTop, (G.strataSum Q s n β).toReal ≤
    Real.exp ((↑n : ℝ) * (G.realPressure Q s β + ε)) := by
  have hlt : ExpGrowth.expGrowthSup (fun n => G.strataSum Q s n β)
      < ((G.realPressure Q s β + ε : ℝ) : EReal) := by
    rw [← G.pressure_eq Q s β, ← Skeleton.coe_realPressure hQ hcyc β]
    exact_mod_cast by linarith
  filter_upwards [ExpGrowth.eventually_le_exp hlt] with n hn
  have hcast : ((G.realPressure Q s β + ε : ℝ) : EReal) * (n : EReal)
      = (((G.realPressure Q s β + ε) * (n : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    norm_cast
  rw [hcast, EReal.exp_coe] at hn
  calc (G.strataSum Q s n β).toReal
      ≤ (ENNReal.ofReal
          (Real.exp ((G.realPressure Q s β + ε) * (n : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    _ = Real.exp ((G.realPressure Q s β + ε) * (n : ℝ)) :=
        ENNReal.toReal_ofReal (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (G.realPressure Q s β + ε)) := by rw [mul_comm]

open Filter Topology MeasureTheory in
open scoped ENNReal NNReal in
open DerivationLaw in
/-- **The census of a grade is eventually above its growth rate along a set of sizes where the
strata converge**, at every slack. Here `Q` is priced rows and a cyclic component is reachable
from `s`. -/
theorem CensusCountingRegular.eventually_le_toReal_strataSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} [Nonempty ((R : V) × G.Production
        R)]
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G
        s)
    {A : Set ℕ} {β : ℝ} (hconv : G.StrataConvergeAlong Q s A β) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∀ᶠ (n :
    ℕ) in Filter.atTop ⊓ Filter.principal A, Real.exp ((↑n : ℝ) * (G.realPressure Q s β - ε)) ≤
    (G.strataSum Q s n β).toReal := by
  have hmem : Set.Ioi ((G.realPressure Q s β - ε : ℝ) : EReal) ∈ 𝓝 (G.pressure Q s β) := by
    rw [← Skeleton.coe_realPressure hQ hcyc β]
    exact Ioi_mem_nhds (by exact_mod_cast by linarith)
  have h1 := hconv hmem
  have h2 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A, 1 ≤ n :=
    Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  filter_upwards [h1, h2] with n hn hn1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : EReal) < (n : EReal) := by exact_mod_cast hnR
  have hntop : (n : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top (n : ℝ)
  have hn' : ((G.realPressure Q s β - ε : ℝ) : EReal) * (n : EReal)
      < ENNReal.log (G.strataSum Q s n β) :=
    (EReal.lt_div_iff hnpos hntop).1 (Set.mem_Ioi.1 hn)
  have hcast : ((G.realPressure Q s β - ε : ℝ) : EReal) * (n : EReal)
      = (((G.realPressure Q s β - ε) * (n : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    norm_cast
  rw [hcast] at hn'
  have hexp := EReal.exp_monotone hn'.le
  rw [EReal.exp_coe, ENNReal.exp_log] at hexp
  calc Real.exp ((n : ℝ) * (G.realPressure Q s β - ε))
      = (ENNReal.ofReal (Real.exp ((G.realPressure Q s β - ε) * (n : ℝ)))).toReal := by
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
    _ ≤ (G.strataSum Q s n β).toReal :=
        ENNReal.toReal_mono
          (Skeleton.strataSum_ne_top_of_isDrawnRows hQ s n β) hexp

open Filter Topology MeasureTheory in
open scoped ENNReal NNReal in
open DerivationLaw in
/-- The census of a grade is the graded sum of the stratum's derivation probabilities. Here `Q` is
proper drawn rows. -/
theorem CensusCountingRegular.toReal_strataSum_eq_gradedSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} [Nonempty ((R : V) × G.Production
        R)]
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (β : ℝ) (n : ℕ) : (G.strataSum Q s n β).toReal =
    ProbabilityTheory.QuasiPower.gradedSum
    (PricedGrammars.DerivationLaw.GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n
    s) β := by
  rw [Skeleton.strataSum_eq_gradedSum Q hQp s n β]
  exact GradedStratumFamily.toReal_gradedSum (G.rowsLaw Q hQp)
    (Skeleton.ofReal_leastCharge_le_productionLaw Q hQp)
    (ENNReal.ofReal_ne_zero_iff.2 (Skeleton.leastCharge_pos_of_isDrawnRows hQ)) β n s

open Filter Topology MeasureTheory in
open scoped ENNReal NNReal in
open DerivationLaw in
/-- The stratum's weights are the derivation probabilities. Here `Q` is proper. -/
theorem CensusCountingRegular.stratumProb_eq_prob {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (s : V)
    (n : ℕ) (τ : PricedGrammars.DerivationLaw.GradedCensusStratum.Stratum G n s) :
    PricedGrammars.DerivationLaw.GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s
    τ = PricedGrammars.Skeleton.Derivation.prob Q τ.derivation := by
  rw [GradedStratumFamily.stratumProb, Skeleton.weight_rowsLaw Q hQp τ.derivation,
    ENNReal.toReal_ofReal (EntropyLedger.prob_nonneg hQp τ.derivation)]

open Filter Topology MeasureTheory in
open scoped ENNReal NNReal in
open DerivationLaw in
/-- The stratum's weights are strictly positive at a proper drawn assignment. -/
theorem CensusCountingRegular.stratumProb_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} [Nonempty ((R : V) × G.Production
        R)]
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (n : ℕ)
    (τ : PricedGrammars.DerivationLaw.GradedCensusStratum.Stratum G n s) : (0 : ℝ) <
    PricedGrammars.DerivationLaw.GradedStratumFamily.stratumProb (G.rowsLaw Q hQp) n s
    τ :=
  (GradedStratumFamily.fullSupport_of_floor (G.rowsLaw Q hQp)
    (Skeleton.ofReal_leastCharge_le_productionLaw Q hQp)
    (ENNReal.ofReal_ne_zero_iff.2
      (Skeleton.leastCharge_pos_of_isDrawnRows hQ))).stratumProb_pos n s τ

open PricedGrammars.Skeleton in
open ConvexPressure DerivationLaw PressureWeightForm in
/-- **The real pressure is convex on the nonnegative orders**, where a cycle is reachable. Here `Q`
is priced rows. -/
theorem Skeleton.convexOn_realPressure_Ici {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (G.realPressure Q s) :=
  (convexOn_realPressure hQ hcyc).subset (Set.subset_univ _) (convex_Ici 0)

open PricedGrammars.Skeleton in
open ConvexPressure DerivationLaw PressureWeightForm in
/-- **A growth rate finite near some order rules out a cycle-free reach**, where it is the constant
`⊥`. Here `Q` is priced rows. -/
theorem Skeleton.not_isAcyclicBelow_of_eventually_ne_bot {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production
        R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V} {β : ℝ}
    (hev : ∀ᶠ (β' : ℝ) in nhds β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) :
    ¬PricedGrammars.Condensation.IsAcyclicBelow G s := by
  intro hacyc
  obtain ⟨β', hβ'⟩ := hev.exists
  exact hβ'.1 ((pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hacyc β')

open PricedGrammars.Skeleton in
open ConvexPressure DerivationLaw PressureWeightForm in
/-- **A positive census growth rate rules out a cycle-free reach**, where the growth rate at order
zero is `⊥`. Here `Q` is priced rows. -/
theorem Skeleton.not_isAcyclicBelow_of_censusGrowth_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production
        R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hb : (0 : EReal) < G.censusGrowth Q s) :
    ¬PricedGrammars.Condensation.IsAcyclicBelow G s := by
  intro hacyc
  rw [G.censusGrowth_eq Q s, (pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hacyc 0] at hb
  exact absurd hb (by simp)

open PricedGrammars.Skeleton in
open ConvexPressure DerivationLaw PressureWeightForm in
/-- **A real value at most the pressure at order zero is at most the census growth rate.** Here `Q`
is priced rows and a cyclic component is reachable from `s`. -/
theorem Skeleton.coe_le_censusGrowth {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G
        s)
    {x : ℝ} (hx : x ≤ G.realPressure Q s (0 : ℝ)) : (↑x : EReal) ≤ G.censusGrowth Q s := by
  rw [G.censusGrowth_eq Q s, ← coe_realPressure hQ hcyc 0]
  exact_mod_cast hx

open PricedGrammars.Skeleton in
open ConvexPressure DerivationLaw PressureWeightForm in
/-- **A strictly positive discovery exponent forces a strictly positive census growth rate**: the
exponent collapses to zero as soon as the census does not grow exponentially. Here `Q` is priced
rows. -/
theorem Skeleton.censusGrowth_pos_of_discoveryExponent_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production
        R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (h0 : (0 : ℝ) < G.discoveryExponent Q s) : (0 : EReal) <
    G.censusGrowth Q s := by
  by_contra hle
  have hz := discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ (not_lt.1 hle)
  rw [hz] at h0
  exact lt_irrefl 0 h0

open PricedGrammars.Skeleton in
open DerivationLaw ConvexPressure PressureWeightForm in
/-- **The pressure is at least `|β| log P_min`** at every real grade, where a cycle is reachable:
infinitely many grades are achievable, and each achievable grade's census dominates the floor's
geometric sequence. Here `Q` is priced rows. -/
theorem Skeleton.coe_le_pressure {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G
        s)
    (β : ℝ) : (↑(|β| * Real.log (G.leastCharge Q)) : EReal) ≤ G.pressure Q s β := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [G.pressure_eq_gradedPressure Q hQp s β]
  exact coe_le_gradedPressure (G.rowsLaw Q hQp) (ofReal_leastCharge_le_productionLaw Q hQp)
    (leastCharge_pos_of_isDrawnRows hQ) (leastCharge_le_one Q hQp) β
    (frequently_nonempty_stratum_of_not_isAcyclicBelow
      (DerivationLaw.absorbing_of_isSubcritical (G.rowsLaw Q hQp)
        (BatchCollision.isSubcritical_rowsLaw hQ hQp)) hcyc)

open PricedGrammars.Skeleton in
open DerivationLaw ConvexPressure PressureWeightForm in
/-- **The real pressure is at least `|β| log P_min`** at every real grade, where a cycle is
reachable. Here `Q` is priced rows. -/
theorem Skeleton.mul_log_leastCharge_le_realPressure {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G
        s)
    (β : ℝ) : |β| * Real.log (G.leastCharge Q) ≤ G.realPressure Q s β := by
  have h := coe_le_pressure hQ hcyc β
  rw [← coe_realPressure hQ hcyc β] at h
  exact_mod_cast h

namespace SelfLoopCensus

/-- **A sequence that is geometric from the first size on has the logarithm of its ratio as growth
rate.** Here the ratio and the first term are nonzero and finite. -/
theorem expGrowthSup_of_geometric {c d : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hd0 : d ≠ 0)
    (hdtop : d ≠ ⊤) {u : ℕ → ℝ≥0∞} (hu : ∀ n, u (n + 1) = c ^ n * d) :
    ExpGrowth.expGrowthSup u = ENNReal.log c := by
  have hcongr : u =ᶠ[atTop] fun n => c⁻¹ * d * c ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [hu m, pow_succ]
    rw [show c⁻¹ * d * (c ^ m * c) = c⁻¹ * c * (d * c ^ m) from by ring,
      ENNReal.inv_mul_cancel hc0 hctop, one_mul, mul_comm]
  have h1 : c⁻¹ * d ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 hctop) hd0
  have h2 : c⁻¹ * d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hdtop
  rw [ExpGrowth.expGrowthSup_congr hcongr, ExpGrowth.expGrowthSup_mul_pow hc0 hctop,
    ExpGrowth.expGrowthSup_const h1 h2, add_zero]

/-- **A sequence that is the sum of two geometric ones from the second size on has the greater of
their ratios' logarithms as growth rate.** Here both ratios and both coefficients are nonzero and
finite. -/
theorem expGrowthSup_of_two_geometric {c₁ d₁ c₂ d₂ : ℝ≥0∞} (hc₁ : c₁ ≠ 0) (hc₁' : c₁ ≠ ⊤)
    (hd₁ : d₁ ≠ 0) (hd₁' : d₁ ≠ ⊤) (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ ⊤) (hd₂ : d₂ ≠ 0) (hd₂' : d₂ ≠ ⊤)
    {u : ℕ → ℝ≥0∞} (hu : ∀ n, u (n + 2) = c₁ ^ n * d₁ + c₂ ^ n * d₂) :
    ExpGrowth.expGrowthSup u = ENNReal.log c₁ ⊔ ENNReal.log c₂ := by
  have key : ∀ (c d : ℝ≥0∞), c ≠ 0 → c ≠ ⊤ →
      ∀ m : ℕ, c⁻¹ * c⁻¹ * d * c ^ (m + 2) = c ^ m * d := by
    intro c d hc hc' m
    rw [show c⁻¹ * c⁻¹ * d * c ^ (m + 2) = c⁻¹ * c * (c⁻¹ * c * (d * c ^ m)) by
      rw [pow_add]; ring, ENNReal.inv_mul_cancel hc hc', one_mul, one_mul, mul_comm]
  have hcongr : u =ᶠ[atTop]
      (fun n => c₁⁻¹ * c₁⁻¹ * d₁ * c₁ ^ n) + fun n => c₂⁻¹ * c₂⁻¹ * d₂ * c₂ ^ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Pi.add_apply, hu m, key c₁ d₁ hc₁ hc₁' m, key c₂ d₂ hc₂ hc₂' m]
  have hk₁ : c₁⁻¹ * c₁⁻¹ * d₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.2 hc₁') (ENNReal.inv_ne_zero.2 hc₁')) hd₁
  have hk₁' : c₁⁻¹ * c₁⁻¹ * d₁ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc₁) (ENNReal.inv_ne_top.2 hc₁))
      hd₁'
  have hk₂ : c₂⁻¹ * c₂⁻¹ * d₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.2 hc₂') (ENNReal.inv_ne_zero.2 hc₂')) hd₂
  have hk₂' : c₂⁻¹ * c₂⁻¹ * d₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc₂) (ENNReal.inv_ne_top.2 hc₂))
      hd₂'
  rw [ExpGrowth.expGrowthSup_congr hcongr, ExpGrowth.expGrowthSup_add,
    ExpGrowth.expGrowthSup_mul_pow hc₁ hc₁', ExpGrowth.expGrowthSup_mul_pow hc₂
      hc₂', ExpGrowth.expGrowthSup_const hk₁ hk₁', ExpGrowth.expGrowthSup_const hk₂ hk₂',
    add_zero, add_zero]

end SelfLoopCensus

open scoped BigOperators in
/-- **The discovery exponent is where the pressure turns negative.** On a skeleton, at priced rows:
the discovery exponent (the infimum of the nonnegative orders at which the powered sum is finite) is
the infimum of the nonnegative orders at which the pressure is negative. -/
theorem Skeleton.discoveryExponent_eq_sInf_pressure_neg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    G.discoveryExponent Q s = InfSet.sInf {β | (0 : ℝ) ≤ β ∧ G.pressure Q s β < (0 : EReal)} := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  set A := {β : ℝ | 0 ≤ β ∧ G.pressure Q s β < 0} with hA
  set F := {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} with hF
  have hAF : A ⊆ F := fun β hβ =>
    ⟨hβ.1, poweredSum_ne_top_of_pressure_neg hQ β hβ.2⟩
  have h1A : (1 : ℝ) ∈ A := ⟨zero_le_one, pressure_one_neg_of_isDrawnRows hQ s⟩
  have hAbdd : BddBelow A := ⟨0, fun β hβ => hβ.1⟩
  have hFbdd : BddBelow F := ⟨0, fun β hβ => hβ.1⟩
  rw [discoveryExponent_eq]
  refine le_antisymm (csInf_le_csInf hFbdd ⟨1, h1A⟩ hAF) (le_csInf ⟨1, hAF h1A⟩ ?_)
  rintro β ⟨hβ0, hβfin⟩
  by_cases hac : Condensation.IsAcyclicBelow G s
  · refine csInf_le hAbdd ⟨hβ0, ?_⟩
    rw [(pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hac β]
    exact EReal.bot_lt_zero
  -- a cycle is reachable: the real pressure is convex, nonpositive at `β`, negative at one
  have hconv := convexOn_realPressure hQ hac
  have hr1 : G.realPressure Q s 1 < 0 := realPressure_one_neg_of_not_isAcyclicBelow hQ hac
  have hrβ : G.realPressure Q s β ≤ 0 := by
    have hle : G.pressure Q s β ≤ 0 :=
      not_lt.1 fun hpos => hβfin (poweredSum_eq_top_of_zero_lt_pressure hpos)
    rw [← coe_realPressure hQ hac β] at hle
    exact_mod_cast hle
  rcases le_or_gt 1 β with hβ1 | hβ1
  · exact (csInf_le hAbdd h1A).trans hβ1
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  set b := min a 1 with hb
  have hβb : β < b := lt_min ha hβ1
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbA : b ∈ A := by
    refine ⟨hβ0.trans hβb.le, ?_⟩
    rw [← coe_realPressure hQ hac b]
    have hpos : 0 < 1 - β := by linarith
    set t := (1 - b) / (1 - β) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : 0 < 1 - t := by
      rw [ht, one_sub_div hpos.ne']
      exact div_pos (by linarith) hpos
    have hcomb : t • β + (1 - t) • (1 : ℝ) = b := by
      rw [smul_eq_mul, smul_eq_mul, ht]
      field_simp
      ring
    have hle := hconv.2 (Set.mem_univ β) (Set.mem_univ (1 : ℝ)) ht0 ht1.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
    have hneg : G.realPressure Q s b < 0 := by
      have h1 : t * G.realPressure Q s β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hrβ
      have h2 : (1 - t) * G.realPressure Q s 1 < 0 := mul_neg_of_pos_of_neg ht1 hr1
      linarith
    exact_mod_cast hneg
  exact (csInf_le hAbdd hbA).trans (min_le_left _ _)

open scoped BigOperators in
/-- **The stratum series is the sum over derivations** of `Q(τ)^β·x^{|τ|}`, `Q(τ)` the likelihood of
`τ` under the rows `Q`, at every ratio `x ∈ [0, ∞]`. -/
theorem Skeleton.tsum_strataSum_mul_pow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (s : V) (β : ℝ) (x : ENNReal) :
    ∑' (n : ℕ), G.strataSum Q s n β * x ^ n = ∑' (τ : G.Derivation s), ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob Q τ) ^ β * x ^
    PricedGrammars.DerivationLaw.nodeCount τ := by
  have hstep : ∀ n : ℕ, G.strataSum Q s n β * x ^ n
      = ∑' τ : G.Derivation s,
          (if DerivationLaw.nodeCount τ = n then
            ENNReal.ofReal (τ.prob Q) ^ β * x ^ n else 0) := by
    intro n
    rw [strataSum_eq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    split_ifs <;> simp
  rw [tsum_congr hstep, ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (DerivationLaw.nodeCount τ) fun n hn => if_neg fun h => hn h.symm,
    if_pos rfl]

end PricedGrammars

end PressureBounds

section PressureContinuity

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The real reading of the growth rate is continuous on the whole real line** where a cycle of
the dependency graph is reachable from the start. It is convex there, and a real-valued convex
function on an open set of a finite-dimensional real space is continuous on that set. Here `Q` is
priced rows. -/
theorem continuous_realPressure [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) : Continuous (G.realPressure Q s) :=
  continuousOn_univ.1
    ((convexOn_realPressure hQ hcyc).continuousOn isOpen_univ)

/-- **On every convex set of orders where the growth rate is finite, its real reading is convex and
continuous on that set** — endpoints included, and with no hypothesis on the census.

On an empty set both conclusions are vacuous. On a nonempty one, a single order with a growth rate
above `⊥` already rules out a cycle-free reach, and the whole-line convexity and continuity restrict
to the set. Here `Q` is drawn rows. -/
theorem convexOn_continuousOn_realPressure_of_finite (G : Skeleton V)
    (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ I : Set ℝ, Convex ℝ I → (∀ β ∈ I, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) →
      ConvexOn ℝ I (G.realPressure Q s) ∧ ContinuousOn (G.realPressure Q s) I := by
  intro I hIconv hIfin
  rcases Set.eq_empty_or_nonempty I with rfl | ⟨β₀, hβ₀⟩
  · exact ⟨⟨convex_empty, fun _ hx => hx.elim⟩, continuousOn_empty _⟩
  · have hne : Nonempty ((R : V) × G.Production R) :=
      ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
    have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
    have hcyc : ¬ Condensation.IsAcyclicBelow G s := fun hac =>
      (hIfin β₀ hβ₀).1 ((pressure_eq_bot_iff_isAcyclicBelow hQ s).2 hac β₀)
    exact ⟨(convexOn_realPressure hQ hcyc).subset (Set.subset_univ I) hIconv,
      (continuous_realPressure hQ hcyc).continuousOn⟩

end Skeleton

end PricedGrammars

end PressureContinuity

section PressureNamed

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace CensusPressure

open Skeleton

section Named

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {G : Skeleton V}

/-- **Without growth or without a reachable cycle the discovery exponent is zero.** At every priced
law and start: when the census does not grow or no cyclic component is reachable, the discovery
exponent is `0`. -/
theorem discoveryExponent_eq_zero_of_nonpos_or_isAcyclicBelow
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (h : G.censusGrowth Q s ≤ 0 ∨ Condensation.IsAcyclicBelow G s) :
    G.discoveryExponent Q s = 0 := by
  have := nonempty_sigma_production (G := G) s
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  refine discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ ?_
  rcases h with h | h
  · exact h
  · rw [censusGrowth_eq, (pressure_eq_bot_iff_isAcyclicBelow hQ s).2 h 0]; exact bot_le

/-- **The tangent intercept is minus the Legendre conjugate at the slope.** At every priced law and
start, wherever the pressure is finite near an order `β` at which it is differentiable with
derivative `d`, the tangent intercept at `β` is `−sup_{β'} (d·β' − 𝒫(β'))`. -/
theorem tangentIntercept_eq_neg_iSup {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} (β d : ℝ)
    (hfin : ∀ᶠ β' in nhds β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤)
    (hd : HasDerivAt (G.realPressure Q s) d β) :
    ((G.tangentIntercept Q s β : ℝ) : EReal) =
      -⨆ β' : ℝ, (((d * β' : ℝ) : EReal) - G.pressure Q s β') := by
  have := nonempty_sigma_production (G := G) s
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hc : ¬ Condensation.IsAcyclicBelow G s := fun h =>
    (hfin.self_of_nhds).1 ((pressure_eq_bot_iff_isAcyclicBelow hQ s).2 h β)
  have hcoe : ∀ β', G.pressure Q s β' = ((G.realPressure Q s β' : ℝ) : EReal) :=
    fun β' => (coe_realPressure hQ hc β').symm
  simp_rw [hcoe]
  rw [tangentIntercept_eq]
  exact ConvexPressure.coe_gap_eq_neg_iSup (convexOn_realPressure hQ hc) hd

end Named

end CensusPressure

open Filter Topology MeasureTheory in
/-- At drawn rows with a positive census growth rate and a cycle below the start, the discovery
exponent is the root of the real pressure, and the only nonnegative one. -/
theorem Skeleton.discoveryExponent_root_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hg : (0 : EReal) < G.censusGrowth Q s)
    (hc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : G.realPressure Q s
    (G.discoveryExponent Q s) = (0 : ℝ) ∧ ∀ (β : ℝ), (0 : ℝ) ≤ β → G.realPressure Q s β = (0 : ℝ)
        → β
    = G.discoveryExponent Q s :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  (discoveryExponent_root hQ hg hc).2.2

open Filter Topology MeasureTheory in
/-- **The real pressure of drawn rows is convex on the whole line** where a cycle is reachable from
the start. -/
theorem Skeleton.convexOn_realPressure_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : ConvexOn ℝ Set.univ
    (G.realPressure Q s) :=
  haveI := CensusPressure.nonempty_sigma_production (G := G) s
  convexOn_realPressure hQ hc

open Filter Topology MeasureTheory in
/-- At drawn rows with a cycle below the start, the real pressure has its left derivative at
order one as a derivative from the left. -/
theorem Skeleton.hasDerivWithinAt_leftDeriv_realPressure_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : HasDerivWithinAt
    (G.realPressure Q s) (ConvexPressure.leftDeriv (G.realPressure Q s) (1 : ℝ)) (Set.Iio (1 : ℝ))
    (1 : ℝ) :=
  (convexOn_realPressure_of_isDrawnRows hQ hc).hasDerivWithinAt_leftDeriv_of_mem_interior
    (by rw [interior_univ]; exact Set.mem_univ _)

open Filter Topology MeasureTheory in
/-- At drawn rows with a cycle below the start, the real pressure has its right derivative at
order one as a derivative from the right. -/
theorem Skeleton.hasDerivWithinAt_rightDeriv_realPressure_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : HasDerivWithinAt
    (G.realPressure Q s) (ConvexPressure.rightDeriv (G.realPressure Q s) (1 : ℝ)) (Set.Ioi (1 : ℝ))
    (1 : ℝ) :=
  (convexOn_realPressure_of_isDrawnRows hQ hc).hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rw [interior_univ]; exact Set.mem_univ _)

open Filter Topology MeasureTheory in
/-- At drawn rows with a cycle below the start, the left derivative of the real pressure at order
one is at most its right derivative. -/
theorem Skeleton.leftDeriv_le_rightDeriv_realPressure_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : ConvexPressure.leftDeriv
    (G.realPressure Q s) (1 : ℝ) ≤ ConvexPressure.rightDeriv (G.realPressure Q s) (1 : ℝ) :=
  (convexOn_realPressure_of_isDrawnRows hQ hc).leftDeriv_le_rightDeriv_of_mem_interior
    (by rw [interior_univ]; exact Set.mem_univ _)

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
/-- At priced rows with a cycle below the start the size decay rate `-𝒫(1)`, `𝒫` the real
pressure, is positive. -/
theorem Skeleton.neg_realPressure_one_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) : (0 : ℝ) < -G.realPressure Q
    s (1 : ℝ) :=
  neg_pos.2 (realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc)

end PricedGrammars

end PressureNamed
