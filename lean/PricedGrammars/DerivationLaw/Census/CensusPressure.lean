/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import PricedGrammars.Classical.Convex.ConvexPressure
public import PricedGrammars.Classical.SingularityAnalysis.RegularVariation
public import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.Skeleton.ComponentStructure

/-!
# The census of a derivation law by size, its pressure, and the discovery exponent

Rows `Q(p|R)` give each complete derivation `τ` the probability `P(τ) = Π_{u ∈ τ} Q(p_u|R_u)`;
`|τ|` is its number of production applications. This file names the quantities read from the
derivations of one size at a time and from the heavy derivations: the stratum sums
`S_n(β) = Σ_{|τ| = n} P(τ)^β` (the strata; in standard terms the coefficients `[zⁿ]` of the
powered size series `Σ_τ P(τ)^β z^{|τ|}`), the census `|Der_n(s)| = S_n(0)` (the counting
sequence of the derivations by size), the pressure `𝒫(β) = limsup_n n⁻¹ ln S_n(β)`, the census
growth `b = 𝒫(0)`, the size decay rate `r = −𝒫(1)`, the discovery exponent
`β* = inf {β ≥ 0 : Y_β(s) < ∞}` (the abscissa of convergence of the powered sums, playing the role
of Karlin's occupancy exponent), the counting function
`ν(x) = #{τ : P(τ) ≥ 1/x}`, the tangent intercepts `h(β) = 𝒫(β) − β𝒫′(β)` and
`h_− = 𝒫(1) − 𝒫′_−(1)`, the slopes `λ(1) = −𝒫′_−(1)` and `λ(β*) = −𝒫′(β*)`, and three regularity
hypotheses at a law and a start: census regularity, counting regularity, and regular variation of
the counting function. At a priced grammar every object is read at the pricing output
`P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, so each is a function of the charge, the shares and the solved
charges.

## Main definitions

* `Skeleton.strataSum` — `S_n(β) = Σ_{|τ| = n} P(τ)^β ∈ [0, ∞]` from a start, for every
  size `n` and real order `β`; as a function of `(n, β)` it is the stratum family a certificate
  grid reads.
* `Skeleton.census` — `|Der_n(s)| = S_n(0)`, the number of derivations of size `n`.
* `Skeleton.pressure` — `𝒫(β) = limsup_n n⁻¹ ln S_n(β)` in `EReal` (Mathlib's
  `ExpGrowth.expGrowthSup` of the strata).
* `Skeleton.realPressure` — the real reading `ℝ → ℝ` of the pressure.
* `Skeleton.censusGrowth`, `Skeleton.sizeDecayRate` — `b = 𝒫(0)` and `r = −𝒫(1)`.
* `Skeleton.discoveryExponent` — `β* = inf {β ≥ 0 : Y_β(s) < ∞}`, over the powered sum
  `Skeleton.poweredSum` of `PoweredSums`.
* `Skeleton.countingFunction`, `Skeleton.countingFunctionReal` — the threshold counting
  functions `ProbabilityTheory.Occupancy.nu`, `ProbabilityTheory.Occupancy.nuR`
  of the derivation
  probabilities.
* `Skeleton.tangentIntercept`, `Skeleton.leftTangentIntercept` — the
  `ConvexPressure.gap` of the real pressure at `β`, and `ConvexPressure.gapLeft` at `1`.
* `Skeleton.leftSlopeAtOne`, `Skeleton.slopeAtExponent` — `λ(1) = −𝒫′_−(1)` and
  `λ(β*) = −𝒫′(β*)`.
* `Skeleton.HasBoundedGaps`, `Skeleton.StrataConvergeAlong` — a set of sizes with
  bounded gaps, and convergence of `n⁻¹ ln S_n(β)` to `𝒫(β)` along a set of sizes.
* `Skeleton.CensusRegular` — census regularity at rows and a start.
* `Skeleton.CountingRegular` — counting regularity: the counting exponent is at least `β*`
  from below.
* `Skeleton.CountingRegularlyVarying` — the real counting function is regularly varying
  (`RegularVariation.RegularlyVarying`) with index `β*`.
* The `PricedGrammar` readings of every object.

## Main results

Definitional lemmas: the unfolding equation of every object, the census as the stratum sum
at order zero, and the reading of each object at a priced grammar; together with
`Skeleton.strataSum_eq_gradedSum`, `Skeleton.pressure_eq_gradedPressure` and
`Skeleton.sizeDecayRate_eq_neg_gradedPressure`, which read the census of a proper
assignment as the graded census of the law of its rows. Beyond those:

* `Skeleton.poweredSum_eq_top_of_lt_discoveryExponent` — at every row assignment and every
  order `0 ≤ β < β*`, the powered sum `Y_β(s)` is infinite (the definition of `β*` read below it).
* `CensusPressure.poweredSum_eq_tsum_strataSum`,
  `CensusPressure.collisionProbability_eq_tsum_strataSum` — `Y_k(s) = Σ_n S_n(k)` at every row
  assignment and real order `k`, and the collision probability `Y_2(s) = Σ_n S_n(2)`.
* `SizeEquipartition.derivationMeasure_nodeCount_eq` — at proper subcritical rows, the derivation
  law gives the derivations of size `n` the mass `S_n(1)`.
* `Skeleton.strataSum_zero` — `S_0(β) = 0` at every order.
* `Skeleton.ofReal_leastCharge_le_productionLaw`, `Skeleton.leastCharge_le_one`
  — at proper rows the least row entry is a production floor of the law of the rows, and on a
  skeleton with a rule it is at most `1`.

## Modeling decisions

* **The law is measured, not changed.** `P(τ)` is the sibling `Derivation.prob` of the rows `Q`;
  at a priced grammar `Q` is the pricing output of `(γ, m, Γ̄)`, and at the cut law of a cut
  pricing it is the drawn rows. A power `P(τ)^β` is summed as a number over one size; no new law
  is defined from it, and no law is indexed by the order `β`. The tangent intercepts are values and
  one-sided slopes of a real function; no law is formed to read them.
* **Size.** `|τ|` is the `DerivationLaw.nodeCount`, the number of expanding nodes
  (production applications) of a complete derivation.
* **Stratum sums live in `[0, ∞]`.** `strataSum Q s n β` is the `ℝ≥0∞`-valued `tsum` of
  `ofReal(P(τ))^β` over the derivations of size `n` (`ENNReal.rpow`: `0^0 = 1`, `0^β = 0` for
  `β > 0`, `0^β = ∞` for `β < 0`; a negative `P(τ)` counts as `0`). The census is the stratum sum
  at order `0`, so it counts every derivation of size `n`, of positive probability or not; it is
  `∞` exactly when there are infinitely many (never on a finite skeleton — a theorem, not proved
  here). The argument order `(s, n, β)` makes `strataSum Q s : ℕ → ℝ → ℝ≥0∞` the stratum family
  of the sibling grid module.
* **The pressure is `EReal`-valued.** `pressure Q s β` is `limsup_n (ENNReal.log S_n(β)) / n`
  with Mathlib's conventions (`log 0 = ⊥`, `log ∞ = ⊤`, `x / 0 = 0` at `n = 0`, which the limsup
  ignores). VALUE `⊥` when the strata vanish eventually, `⊤` when they are infinite
  infinitely often or grow superexponentially. The radius-of-convergence reading `𝒫 = −ln z*`
  is a theorem, not the definition.
* **The real pressure** is `EReal.toReal` of the pressure. JUNK VALUE `0` at `⊥` and `⊤`. The
  convex-analysis objects (`tangentIntercept`, `leftTangentIntercept`, `leftSlopeAtOne`,
  `slopeAtExponent`) read the real pressure; they are meaningful where the pressure is real
  (everywhere once the census grows, a theorem not proved here).
* **The census growth and the size decay rate** are `EReal` values of the pressure at `0`, and
  minus it at `1`.
* **The discovery exponent** is the real infimum of the orders `β ≥ 0` with `Y_β(s) < ∞`, for the
  powered sum `Skeleton.poweredSum` of `PoweredSums`. The set is bounded below by `0`, so
  the infimum is the true one when the set is nonempty; JUNK VALUE `0` when it is empty (never
  for a proper law, where `Y_1 ≤ 1`, a theorem not proved here). Its agreement with the sibling
  `criticalOrder` on a cyclic reach is a
  theorem, not the definition.
* **The counting function** is the `ProbabilityTheory.Occupancy.nu` of `τ ↦ P(τ)` on the
  derivations
  from `s`: the `Set.ncard` of the derivations of probability at least `1/x`. JUNK VALUE `0` when
  that set is infinite (in particular at `x ≤ 0` over an infinite set of derivations; never at
  `x > 0` for a proper law, a theorem not proved here). `countingFunctionReal` is the guarded real
  form `ProbabilityTheory.Occupancy.nuR` (value `0` at `x ≤ 0`), the form regular
  variation reads.
* **The tangent intercept** `h(β)` is the `ConvexPressure.gap`, which reads the right
  derivative (`derivWithin` on the right ray); where the real pressure is differentiable at `β`
  it is `𝒫(β) − β𝒫′(β)` (the `gap_eq_of_hasDerivAt`), and elsewhere it is the intercept of
  the right tangent. `h_−` is `ConvexPressure.gapLeft` at `1`; `λ(1)` is minus the
  `ConvexPressure.leftDeriv` at `1` (JUNK VALUE of `derivWithin`: `0` where the left derivative
  does not exist). `λ(β*)` is minus Mathlib's `deriv` at `β*`, JUNK VALUE `0` where the real
  pressure is not differentiable there.
* **Census regularity** is a structure of four clauses: the census growth is positive; some rule
  reachable from `s` (reflexively) lies in a cyclic component (`¬ Condensation.IsAcyclicBelow`); the
  real pressure is differentiable at `β*`; and there are a neighbourhood `I` of `β*` and ONE set
  `A` of sizes with bounded gaps such that `n⁻¹ ln S_n(β) → 𝒫(β)` along `A` for every `β ∈ I`.
  The convergence is stated in `EReal`, in the form of the pressure itself, along the filter
  `atTop ⊓ 𝓟 A`. Bounded gaps: some `K` with an element of `A` in `[n, n + K]` for every `n`.
* **Counting regularity** is stated in eventual form, free of the junk values of a real `liminf`:
  for every `β < β*`, eventually in `x`, `β ≤ ln ν(x) / ln x` (`Real.log`, so `ln 0 = 0`). This is
  the statement `liminf_{x→∞} ln ν(x) / ln x ≥ β*` read in `EReal`.
* **Every start, every skeleton.** The objects take any rows and any start; they read neither
  the order of references in a production nor the shape of a component (linear, branching, acyclic),
  and they need no admissibility hypothesis to be defined.

## Scope

Objects, definitional lemmas and the results listed above. Nothing here proves that the strata are
finite, that the census is at most `P_min^{−n}`, that the pressure is convex, nonincreasing, real or
identically `⊥`, that `𝒫 = −ln z*`, any sign of the census growth or the size decay rate, that the
discovery exponent is the root of the pressure or equals the critical order, any bound on the
counting function, that census regularity implies counting regularity, any property of the tangent
intercepts or slopes, or any statement about distinct counts of draws.

## Tags

stratum sums, census, pressure, size decay rate, discovery exponent, counting function,
census regularity, regular variation
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Stratum sums, census and pressure -/

section Strata

variable (G : Skeleton V)

/-- **The stratum sum** `S_n(β) = Σ_{|τ| = n} P(τ)^β` over the derivations from `s` of size `n`
(`DerivationLaw.nodeCount`) under rows `Q`, at a real order `β`, in `[0, ∞]`.
`ENNReal.rpow` conventions: `0^0 = 1`, `0^β = ∞` for `β < 0`; a negative `P(τ)` counts as `0`. -/
noncomputable def strataSum (Q : G.ProdFun) (s : V) (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s,
    if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) ^ β else 0

/-- Unfolding the stratum sum. -/
lemma strataSum_eq (Q : G.ProdFun) (s : V) (n : ℕ) (β : ℝ) :
    G.strataSum Q s n β = ∑' τ : G.Derivation s,
      if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) ^ β else 0 := rfl

/-- No derivation has size zero, so the stratum sum vanishes at size zero, at every order. -/
theorem strataSum_zero (Q : G.ProdFun) (β : ℝ) {R : V} :
    G.strataSum Q R 0 β = 0 := by
  rw [G.strataSum_eq Q R 0 β]
  refine ENNReal.tsum_eq_zero.mpr fun τ => if_neg fun hτ => ?_
  cases τ with
  | node p ch => rw [DerivationLaw.nodeCount_node] at hτ; omega

/-- **The census** `|Der_n(s)| = S_n(0)` from `s`: the number of derivations of size `n`, in
`[0, ∞]` (every derivation of size `n` counts `1`, whatever its probability). -/
noncomputable def census (Q : G.ProdFun) (s : V) (n : ℕ) : ℝ≥0∞ :=
  G.strataSum Q s n 0

/-- The census is the stratum sum at order zero. -/
lemma census_eq (Q : G.ProdFun) (s : V) (n : ℕ) : G.census Q s n = G.strataSum Q s n 0 := rfl

/-- **The pressure** `𝒫(β) = limsup_n n⁻¹ ln S_n(β)` from `s` under rows `Q`, in `EReal`
(Mathlib's `ExpGrowth.expGrowthSup` of the strata). VALUE `⊥` when the strata vanish eventually,
`⊤` when they are infinite infinitely often or grow superexponentially. -/
noncomputable def pressure (Q : G.ProdFun) (s : V) (β : ℝ) : EReal :=
  ExpGrowth.expGrowthSup fun n => G.strataSum Q s n β

/-- Unfolding the pressure. -/
lemma pressure_eq (Q : G.ProdFun) (s : V) (β : ℝ) :
    G.pressure Q s β = ExpGrowth.expGrowthSup fun n => G.strataSum Q s n β := rfl

/-- **The real pressure** from `s`: `β ↦ (𝒫(β)).toReal`. JUNK VALUE `0` where the pressure is
`⊥` or `⊤`. -/
noncomputable def realPressure (Q : G.ProdFun) (s : V) : ℝ → ℝ :=
  fun β => (G.pressure Q s β).toReal

/-- Unfolding the real pressure. -/
lemma realPressure_apply (Q : G.ProdFun) (s : V) (β : ℝ) :
    G.realPressure Q s β = (G.pressure Q s β).toReal := rfl

/-- **The census growth** `b = 𝒫(0)` from `s`, in `EReal`. -/
noncomputable def censusGrowth (Q : G.ProdFun) (s : V) : EReal :=
  G.pressure Q s 0

/-- Unfolding the census growth. -/
lemma censusGrowth_eq (Q : G.ProdFun) (s : V) : G.censusGrowth Q s = G.pressure Q s 0 := rfl

/-- **The size decay rate** `r = −𝒫(1)` from `s`, in `EReal`. -/
noncomputable def sizeDecayRate (Q : G.ProdFun) (s : V) : EReal :=
  -G.pressure Q s 1

/-- Unfolding the size decay rate. -/
lemma sizeDecayRate_eq (Q : G.ProdFun) (s : V) : G.sizeDecayRate Q s = -G.pressure Q s 1 := rfl

end Strata

/-! ### The census of an assignment as the graded census of its law -/

section GradedCensus

/-- The stratum sums of a proper assignment are the graded strata of the law of its rows. -/
lemma strataSum_eq_gradedSum {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (n : ℕ) (β : ℝ) :
    G.strataSum Q s n β = DerivationLaw.gradedSum (G.rowsLaw Q hQ) β n s := by
  rw [G.strataSum_eq Q s n β]
  exact tsum_congr fun τ => by rw [weight_rowsLaw Q hQ τ]

/-- The pressure of a proper assignment is the graded pressure of the law of its rows. -/
lemma pressure_eq_gradedPressure {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (s : V) (β : ℝ) :
    G.pressure Q s β = DerivationLaw.gradedPressure (G.rowsLaw Q hQ) β s := by
  rw [G.pressure_eq Q s β]
  exact congrArg _ (funext fun n => G.strataSum_eq_gradedSum Q hQ s n β)

/-- The size decay rate of a proper assignment is minus the graded pressure at grade one of the law
of its rows. -/
lemma sizeDecayRate_eq_neg_gradedPressure {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V) :
    G.sizeDecayRate Q s = -DerivationLaw.gradedPressure (G.rowsLaw Q hQ) 1 s := by
  rw [G.sizeDecayRate_eq Q s, G.pressure_eq_gradedPressure Q hQ s 1]

end GradedCensus

/-! ### The discovery exponent and the counting function -/

section Discovery

variable (G : Skeleton V)

/-- **The discovery exponent** `β* = inf {β ≥ 0 : Y_β(s) < ∞}` from `s` under rows `Q`, with the
sibling powered sum `poweredSum`. JUNK VALUE `0` when no order `β ≥ 0` has a finite powered
sum. -/
noncomputable def discoveryExponent (Q : G.ProdFun) (s : V) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤}

/-- Unfolding the discovery exponent. -/
lemma discoveryExponent_eq (Q : G.ProdFun) (s : V) :
    G.discoveryExponent Q s = sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := rfl

/-- **The counting function** `ν(x) = #{τ : P(τ) ≥ 1/x}` over the derivations from `s` under rows
`Q`: the `ProbabilityTheory.Occupancy.nu` of the derivation probabilities. JUNK VALUE `0`
when the set
of such derivations is infinite (`Set.ncard`). -/
noncomputable def countingFunction (Q : G.ProdFun) (s : V) (x : ℝ) : ℕ :=
  ProbabilityTheory.Occupancy.nu (fun τ : G.Derivation s => τ.prob Q) x

/-- Unfolding the counting function. -/
lemma countingFunction_eq (Q : G.ProdFun) (s : V) (x : ℝ) :
    G.countingFunction Q s x = ProbabilityTheory.Occupancy.nu (fun τ : G.Derivation s => τ.prob Q) x
        :=
  rfl

/-- **The real counting function** from `s`: the guarded form
`ProbabilityTheory.Occupancy.nuR` of
the derivation probabilities, equal to `ν(x)` for `x > 0` and VALUE `0` for `x ≤ 0`. -/
noncomputable def countingFunctionReal (Q : G.ProdFun) (s : V) (x : ℝ) : ℝ :=
  ProbabilityTheory.Occupancy.nuR (fun τ : G.Derivation s => τ.prob Q) x

/-- Unfolding the real counting function. -/
lemma countingFunctionReal_eq (Q : G.ProdFun) (s : V) (x : ℝ) :
    G.countingFunctionReal Q s x =
      ProbabilityTheory.Occupancy.nuR (fun τ : G.Derivation s => τ.prob Q) x := rfl

end Discovery

/-! ### Tangent intercepts and slopes of the pressure -/

section Tangents

variable (G : Skeleton V)

/-- **The tangent intercept** `h(β) = 𝒫(β) − β𝒫′(β)` of the real pressure from `s`: the
`ConvexPressure.gap`, read with the right derivative, so that it is `𝒫(β) − β𝒫′(β)` wherever the
real pressure is differentiable at `β` (JUNK VALUE of the right derivative `0` where it does not
exist). -/
noncomputable def tangentIntercept (Q : G.ProdFun) (s : V) (β : ℝ) : ℝ :=
  ConvexPressure.gap (G.realPressure Q s) β

/-- Unfolding the tangent intercept. -/
lemma tangentIntercept_eq (Q : G.ProdFun) (s : V) (β : ℝ) :
    G.tangentIntercept Q s β = ConvexPressure.gap (G.realPressure Q s) β := rfl

/-- **The left tangent intercept at one** `h_− = 𝒫(1) − 𝒫′_−(1)` of the real pressure from `s`:
the `ConvexPressure.gapLeft` at `1` (JUNK VALUE of the left derivative `0` where it does
not exist). -/
noncomputable def leftTangentIntercept (Q : G.ProdFun) (s : V) : ℝ :=
  ConvexPressure.gapLeft (G.realPressure Q s) 1

/-- Unfolding the left tangent intercept at one. -/
lemma leftTangentIntercept_eq (Q : G.ProdFun) (s : V) :
    G.leftTangentIntercept Q s = ConvexPressure.gapLeft (G.realPressure Q s) 1 := rfl

/-- **The left slope at one** `λ(1) = −𝒫′_−(1)` of the real pressure from `s`, with the
`ConvexPressure.leftDeriv` (JUNK VALUE `0` where the left derivative does not exist). -/
noncomputable def leftSlopeAtOne (Q : G.ProdFun) (s : V) : ℝ :=
  -ConvexPressure.leftDeriv (G.realPressure Q s) 1

/-- Unfolding the left slope at one. -/
lemma leftSlopeAtOne_eq (Q : G.ProdFun) (s : V) :
    G.leftSlopeAtOne Q s = -ConvexPressure.leftDeriv (G.realPressure Q s) 1 := rfl

/-- **The slope at the discovery exponent** `λ(β*) = −𝒫′(β*)` of the real pressure from `s`, with
Mathlib's `deriv` (JUNK VALUE `0` where the real pressure is not differentiable at `β*`). -/
noncomputable def slopeAtExponent (Q : G.ProdFun) (s : V) : ℝ :=
  -deriv (G.realPressure Q s) (G.discoveryExponent Q s)

/-- Unfolding the slope at the discovery exponent. -/
lemma slopeAtExponent_eq (Q : G.ProdFun) (s : V) :
    G.slopeAtExponent Q s = -deriv (G.realPressure Q s) (G.discoveryExponent Q s) := rfl

end Tangents

/-! ### Regularity hypotheses at rows and a start -/

section Regularity

/-- A set `A` of sizes has **bounded gaps** when some `K` puts an element of `A` in `[n, n + K]`
for every `n`. -/
def HasBoundedGaps (A : Set ℕ) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, ∃ a ∈ A, n ≤ a ∧ a ≤ n + K

variable (G : Skeleton V)

/-- **The strata converge along a set of sizes** `A` at order `β` from `s`: `n⁻¹ ln S_n(β)`
tends to `𝒫(β)` in `EReal` as `n → ∞` through `A` (the filter `atTop ⊓ 𝓟 A`), in the form of
the pressure itself. -/
def StrataConvergeAlong (Q : G.ProdFun) (s : V) (A : Set ℕ) (β : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ENNReal.log (G.strataSum Q s n β) / (n : EReal)) (atTop ⊓ 𝓟 A)
    (𝓝 (G.pressure Q s β))

/-- Unfolding convergence of the strata along a set of sizes. -/
lemma strataConvergeAlong_iff (Q : G.ProdFun) (s : V) (A : Set ℕ) (β : ℝ) :
    G.StrataConvergeAlong Q s A β ↔
      Tendsto (fun n : ℕ => ENNReal.log (G.strataSum Q s n β) / (n : EReal)) (atTop ⊓ 𝓟 A)
        (𝓝 (G.pressure Q s β)) := Iff.rfl

/-- **Census regularity** at rows `Q` and a start `s`: the census grows, a cyclic component is
reachable from `s`, the real pressure is differentiable at the discovery exponent, and along one
set of sizes with bounded gaps the strata converge to the pressure at every order near the
discovery exponent. -/
structure CensusRegular [DecidableEq V] (Q : G.ProdFun) (s : V) : Prop where
  /-- The census growth is positive. -/
  censusGrowth_pos : 0 < G.censusGrowth Q s
  /-- Some rule reachable from `s` (reflexively) lies in a cyclic component. -/
  not_isAcyclicBelow : ¬ Condensation.IsAcyclicBelow G s
  /-- The real pressure is differentiable at the discovery exponent. -/
  differentiableAt : DifferentiableAt ℝ (G.realPressure Q s) (G.discoveryExponent Q s)
  /-- A neighbourhood of the discovery exponent and one set of sizes with bounded gaps along
  which the strata converge to the pressure at every order of the neighbourhood. -/
  strata_converge : ∃ I ∈ 𝓝 (G.discoveryExponent Q s), ∃ A : Set ℕ,
    HasBoundedGaps A ∧ ∀ β ∈ I, G.StrataConvergeAlong Q s A β

/-- **Counting regularity** at rows `Q` and a start `s`: for every `β` below the discovery
exponent, eventually in `x`, `β ≤ ln ν(x) / ln x` — the eventual form of
`liminf_{x→∞} ln ν(x) / ln x ≥ β*`. -/
def CountingRegular (Q : G.ProdFun) (s : V) : Prop :=
  ∀ β < G.discoveryExponent Q s, ∀ᶠ x in atTop,
    β ≤ Real.log (G.countingFunction Q s x) / Real.log x

/-- Unfolding counting regularity. -/
lemma countingRegular_iff (Q : G.ProdFun) (s : V) :
    G.CountingRegular Q s ↔ ∀ β < G.discoveryExponent Q s, ∀ᶠ x in atTop,
      β ≤ Real.log (G.countingFunction Q s x) / Real.log x := Iff.rfl

/-- **Regular variation of the counting function** at rows `Q` and a start `s`: the real counting
function is regularly varying (`RegularVariation.RegularlyVarying`) with index the
discovery exponent. -/
def CountingRegularlyVarying (Q : G.ProdFun) (s : V) : Prop :=
  RegularVariation.RegularlyVarying (G.countingFunctionReal Q s) (G.discoveryExponent Q s)

end Regularity

/-! ### Readings at a priced grammar -/

namespace PricedGrammar

variable {G : Skeleton V}

/-- **The stratum sum** `S_n(β)` of a priced grammar from `s`, at its output rows. -/
noncomputable def strataSum (P : G.PricedGrammar) (s : V) (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  G.strataSum P.output s n β

/-- The stratum sum of a priced grammar unfolds. -/
@[simp]
lemma strataSum_eq (P : G.PricedGrammar) (s : V) (n : ℕ) (β : ℝ) :
    P.strataSum s n β = G.strataSum P.output s n β := rfl

/-- **The census** `|Der_n(s)|` of a priced grammar from `s`. -/
noncomputable def census (P : G.PricedGrammar) (s : V) (n : ℕ) : ℝ≥0∞ :=
  G.census P.output s n

/-- The census of a priced grammar unfolds. -/
@[simp]
lemma census_eq (P : G.PricedGrammar) (s : V) (n : ℕ) : P.census s n = G.census P.output s n :=
  rfl

/-- **The pressure** `𝒫(β)` of a priced grammar from `s`. -/
noncomputable def pressure (P : G.PricedGrammar) (s : V) (β : ℝ) : EReal :=
  G.pressure P.output s β

/-- The pressure of a priced grammar unfolds. -/
@[simp]
lemma pressure_eq (P : G.PricedGrammar) (s : V) (β : ℝ) :
    P.pressure s β = G.pressure P.output s β := rfl

/-- **The real pressure** of a priced grammar from `s`. -/
noncomputable def realPressure (P : G.PricedGrammar) (s : V) : ℝ → ℝ :=
  G.realPressure P.output s

/-- The real pressure of a priced grammar unfolds. -/
@[simp]
lemma realPressure_eq (P : G.PricedGrammar) (s : V) :
    P.realPressure s = G.realPressure P.output s := rfl

/-- **The census growth** `b` of a priced grammar from `s`. -/
noncomputable def censusGrowth (P : G.PricedGrammar) (s : V) : EReal :=
  G.censusGrowth P.output s

/-- The census growth of a priced grammar unfolds. -/
@[simp]
lemma censusGrowth_eq (P : G.PricedGrammar) (s : V) :
    P.censusGrowth s = G.censusGrowth P.output s := rfl

/-- **The size decay rate** `r` of a priced grammar from `s`. -/
noncomputable def sizeDecayRate (P : G.PricedGrammar) (s : V) : EReal :=
  G.sizeDecayRate P.output s

/-- The size decay rate of a priced grammar unfolds. -/
@[simp]
lemma sizeDecayRate_eq (P : G.PricedGrammar) (s : V) :
    P.sizeDecayRate s = G.sizeDecayRate P.output s := rfl

/-- **The discovery exponent** `β*` of a priced grammar from `s`. -/
noncomputable def discoveryExponent (P : G.PricedGrammar) (s : V) : ℝ :=
  G.discoveryExponent P.output s

/-- The discovery exponent of a priced grammar unfolds. -/
@[simp]
lemma discoveryExponent_eq (P : G.PricedGrammar) (s : V) :
    P.discoveryExponent s = G.discoveryExponent P.output s := rfl

/-- **The counting function** `ν` of a priced grammar from `s`. -/
noncomputable def countingFunction (P : G.PricedGrammar) (s : V) (x : ℝ) : ℕ :=
  G.countingFunction P.output s x

/-- The counting function of a priced grammar unfolds. -/
@[simp]
lemma countingFunction_eq (P : G.PricedGrammar) (s : V) (x : ℝ) :
    P.countingFunction s x = G.countingFunction P.output s x := rfl

/-- **The real counting function** of a priced grammar from `s`. -/
noncomputable def countingFunctionReal (P : G.PricedGrammar) (s : V) (x : ℝ) : ℝ :=
  G.countingFunctionReal P.output s x

/-- The real counting function of a priced grammar unfolds. -/
@[simp]
lemma countingFunctionReal_eq (P : G.PricedGrammar) (s : V) (x : ℝ) :
    P.countingFunctionReal s x = G.countingFunctionReal P.output s x := rfl

/-- **The tangent intercept** `h(β)` of a priced grammar from `s`. -/
noncomputable def tangentIntercept (P : G.PricedGrammar) (s : V) (β : ℝ) : ℝ :=
  G.tangentIntercept P.output s β

/-- The tangent intercept of a priced grammar unfolds. -/
@[simp]
lemma tangentIntercept_eq (P : G.PricedGrammar) (s : V) (β : ℝ) :
    P.tangentIntercept s β = G.tangentIntercept P.output s β := rfl

/-- **The left tangent intercept at one** `h_−` of a priced grammar from `s`. -/
noncomputable def leftTangentIntercept (P : G.PricedGrammar) (s : V) : ℝ :=
  G.leftTangentIntercept P.output s

/-- The left tangent intercept at one of a priced grammar unfolds. -/
@[simp]
lemma leftTangentIntercept_eq (P : G.PricedGrammar) (s : V) :
    P.leftTangentIntercept s = G.leftTangentIntercept P.output s := rfl

/-- **The left slope at one** `λ(1)` of a priced grammar from `s`. -/
noncomputable def leftSlopeAtOne (P : G.PricedGrammar) (s : V) : ℝ :=
  G.leftSlopeAtOne P.output s

/-- The left slope at one of a priced grammar unfolds. -/
@[simp]
lemma leftSlopeAtOne_eq (P : G.PricedGrammar) (s : V) :
    P.leftSlopeAtOne s = G.leftSlopeAtOne P.output s := rfl

/-- **The slope at the discovery exponent** `λ(β*)` of a priced grammar from `s`. -/
noncomputable def slopeAtExponent (P : G.PricedGrammar) (s : V) : ℝ :=
  G.slopeAtExponent P.output s

/-- The slope at the discovery exponent of a priced grammar unfolds. -/
@[simp]
lemma slopeAtExponent_eq (P : G.PricedGrammar) (s : V) :
    P.slopeAtExponent s = G.slopeAtExponent P.output s := rfl

/-- **Regular variation of the counting function** of a priced grammar at a start `s`. -/
def CountingRegularlyVarying (P : G.PricedGrammar) (s : V) : Prop :=
  G.CountingRegularlyVarying P.output s

end PricedGrammar

/-! ### The least output of a row assignment as a production floor -/

section RowsFloor

open DerivationLaw

variable {G : Skeleton V}

/-- **The least output of a row assignment is a production floor for the law of its rows, where the
assignment is proper.** -/
theorem ofReal_leastCharge_le_productionLaw [Nonempty ((R : V) × G.Production R)] (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (T : V) (p : G.Production T) :
    ENNReal.ofReal (G.leastCharge Q) ≤ (G.rowsLaw Q hQp).productionLaw T p := by
  rw [G.rowsLaw_productionLaw_apply Q hQp T p]
  exact ENNReal.ofReal_le_ofReal (G.leastCharge_le Q T p)

/-- **The least output of a proper law is at most one** on a skeleton: a row of nonnegative entries
summing to one has every entry at most one. -/
theorem leastCharge_le_one [Nonempty ((R : V) × G.Production R)]
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q) : G.leastCharge Q ≤ 1 := by
  obtain ⟨⟨T, p⟩⟩ := (inferInstance : Nonempty ((R : V) × G.Production R))
  calc G.leastCharge Q ≤ Q T p := G.leastCharge_le Q T p
    _ ≤ ∑ p' : G.Production T, Q T p' :=
        Finset.single_le_sum (fun i _ => hQp.1 T i) (Finset.mem_univ p)
    _ = 1 := hQp.2 T

end RowsFloor

end Skeleton

open PricedGrammars.Skeleton in
/-- **The powered sum by strata**: `Y_k(s) = Σ_n S_n(k)`, the powered sum over all derivations
regrouped by size. -/
theorem CensusPressure.poweredSum_eq_tsum_strataSum {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q : G.ProdFun) (k : ℝ) (s : V) : G.poweredSum Q
    k s = ∑' (n : ℕ), G.strataSum Q s n k := by
  simp_rw [strataSum_eq]
  rw [ENNReal.tsum_comm, poweredSum_eq]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (DerivationLaw.nodeCount τ) fun n hn => if_neg fun h => hn h.symm,
    if_pos rfl]

open PricedGrammars.Skeleton in
/-- **The collision probability by strata**: `Y_2(s) = Σ_n S_n(2)`. -/
theorem CensusPressure.collisionProbability_eq_tsum_strataSum {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q : G.ProdFun) (s : V) : G.collisionProbability Q s =
    ∑' (n : ℕ), G.strataSum Q s n (2 : ℝ) := by
  rw [collisionProbability_eq, poweredSum_eq_tsum_strataSum]

open MeasureTheory PricedGrammars.Skeleton in
/-- **The mass of a size**: the derivation law gives the derivations of size `n` the stratum sum
`S_n(1)`. Here `Q` is proper and subcritical. -/
theorem SizeEquipartition.derivationMeasure_nodeCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (n : ℕ) : (G.derivationMeasure Q hQp s : Set
    (G.Derivation s) → ENNReal) {τ | PricedGrammars.DerivationLaw.nodeCount τ = n} =
    G.strataSum Q s n (1 : ℝ) := by
  rw [derivationMeasure_eq_tsum hQp hsub, strataSum_eq]
  refine tsum_congr fun τ => ?_
  by_cases h : DerivationLaw.nodeCount τ = n
  · rw [Set.indicator_of_mem (show τ ∈ {τ | DerivationLaw.nodeCount τ = n} from h),
      if_pos h, ENNReal.rpow_one]
  · rw [Set.indicator_of_notMem (show τ ∉ {τ | DerivationLaw.nodeCount τ = n} from h),
      if_neg h]

open PricedGrammars.BatchCollision ProbabilityTheory.Occupancy Topology in
/-- **Below the discovery exponent the powered sum is infinite**: at every nonnegative order
`β < β*`, `Y_β(s) = ∞`, at every row assignment. -/
theorem Skeleton.poweredSum_eq_top_of_lt_discoveryExponent {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {s : V} {β : ℝ}
    (hβ0 : (0 : ℝ) ≤ β) (hβ : β < G.discoveryExponent Q s) : G.poweredSum Q β s = ⊤ := by
  by_contra h
  rw [discoveryExponent_eq] at hβ
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := ⟨0, fun _ hx => hx.1⟩
  exact (csInf_le hbdd ⟨hβ0, h⟩).not_gt hβ

end PricedGrammars

