/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Census.CensusJacobian
public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.StructureChange.SharePolicy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.CensusTangentBounds
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Collision.SelfLoopPoweredSumsWitness
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.ProbabilityOrderRank
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The escort of a priced law: the powered law on derivations, as a pricing

Fix drawn rows `Q` (the output of a priced grammar, or the rows a cut pricing draws) on a skeleton
with a start `s` and an order `β ≥ 0`. The escort of order `β` is the law on the
derivations from `s` with masses `P(τ)^β / Y_β(s)`, where `Y_β` is the powered sum. This module
shows that wherever `Y_β(s)` is finite the escort masses are the derivation likelihoods under
context-free rows: the escort rows `Q_β(p|R) = Q(p|R)^β · Π_S Y_β(S)^{c_p(S)} / Y_β(R)`, the tilted
assignment of the powered rows at parameter one and the vector `Y_β`. Past the discovery exponent
`β*` these rows are subcritical, the escort is their derivation law, and their mean matrix is the
Jacobian of the powered system conjugated by the diagonal of `Y_β`; where a cyclic component is
reachable from `s` the radius of that matrix tends to one as `β ↓ β*` and is one at `β*` when
`Y_{β*}(s)` is finite. At every positive charge exactly one share vector prices to the escort rows;
order one gives back `Q`; as `β → ∞` the escort mass gathers on the most probable derivations; and
some share vector prices to the order `1/2` exactly when `β* < 1/2`. A one-rule witness shows that
the escort is not the row raised to the power and renormalised on its own.

## Main results

* `Skeleton.hasSum_escort`, `Skeleton.isProperLaw_escortRows`,
  `Skeleton.isPositiveLaw_escortRows`, `Skeleton.prob_escortRows`,
  `Skeleton.derivationMeasure_escortRows_singleton` — on a skeleton
  preconditioned at `s`, at drawn rows and an order `β ≥ 0` with `Y_β(s) < ∞`: the escort masses
  sum to one; the escort rows are proper and strictly positive and give each derivation from `s`
  its escort mass; past `β*` the derivation law of the escort rows gives each derivation its escort
  mass.
* `Skeleton.isSubcriticalLaw_escortRows`,
  `Skeleton.meanMatrix_escortRows_eq_diagonal_mul`,
  `Skeleton.tendsto_realRadius_escortRows`,
  `Skeleton.realRadius_escortRows_discoveryExponent` — on a productive skeleton
  preconditioned at `s`, at drawn rows: past `β*` the escort rows are subcritical and their mean
  matrix is `D⁻¹ J D` (`J` the census Jacobian of the powered rows at `Y_β`, `D = diag Y_β`); with
  a cyclic component reachable from `s`, the radius tends to one as `β ↓ β*`, and is one at `β*`
  when `Y_{β*}(s) < ∞`. Below `β*` the powered sum is infinite
  (`Skeleton.poweredSum_eq_top_of_lt_discoveryExponent`, proved in
  `PricedGrammars.DerivationLaw.Census.CensusPressure`).
* `Skeleton.lawShares_escortRows`, `Skeleton.escortRows_one`,
  `Skeleton.lawShares_charge_escortRows_one`,
  `Skeleton.exists_mostProbable_tendsto_escortRows`,
  `Skeleton.exists_chart_eq_escortRows_half_iff` — under the same hypotheses: past `β*`, at
  every positive charge, `lawShares` of the escort rows is the unique share vector pricing to them;
  order one gives the rows back, so a priced grammar with output `Q` keeps its shares; the most
  probable derivations form a nonempty finite set whose escort mass tends to one as `β → ∞`; and a
  share vector prices to the escort of order `1/2` exactly when `β* < 1/2`.
* `RigidSelfLoopWitness.escort_not_rowwise_witness` — on the one-rule grammar `S → ⟨S⟩ | a` with the
  law `(q, 1 − q)`, `0 < q < 1`: `Y_β = (1 − q)^β/(1 − q^β)`, the escort's stay is `q^β`, and at
  `q = 1/2`, `β = 2` it is `1/4` against the row-wise renormalised power `1/2`.
* The steps, each usable alone: `Skeleton.isSubcriticalLaw_escortRows`,
  `Skeleton.tsum_nodeCount_mul_rpow_ne_top` (past `β*`, `Σ_τ |τ|·P(τ)^β < ∞`),
  `Skeleton.spectralRadius_escortRows_discoveryExponent`,
  `Skeleton.tendsto_expectedSize_escortRows`, `Skeleton.tendsto_realRadius_escortRows`,
  `Skeleton.exists_mostProbable_tendsto_escortRows`,
  `Skeleton.exists_chart_eq_escortRows_half_iff`.
* `Skeleton.isProperLaw_escortRows_of_isPreconditioned`,
  `Skeleton.isPositiveLaw_escortRows_of_isPreconditioned`,
  `Skeleton.prob_escortRows_of_isPreconditioned`,
  `Skeleton.meanMatrix_escortRows_of_discoveryExponent_lt` — the escort rows at an order where the
  powered sum from a start the skeleton is preconditioned at is finite, and their mean matrix at an
  order past `β*`.

## Modeling decisions

* **The escort rows are written out** here, as
  `G.tiltProb (fun R p => Q R p ^ β) 1 (fun S => (G.poweredSum Q β S).toReal)`; the definition
  `Skeleton.escortRows` (module `EscortRows`) is definitionally the same expression
  (`Skeleton.escortRows_def`). They are the named law of the powered rows
  (`Skeleton.tiltProb_rpow_poweredSum_eq_namedRows`). The vector `Y_β` is read in `ℝ` through
  `ENNReal.toReal`, with the junk value `0` where it is infinite; every statement about the rows
  carries finiteness of `Y_β` at every rule, which follows from `Y_β(s) < ∞` on a skeleton
  preconditioned at `s` (`Skeleton.poweredSum_ne_top_of_isPreconditioned`).
* **Drawn rows** are `Skeleton.IsDrawnRows`: the output of a priced grammar at any positive
  charge and share vector, or the rows a cut pricing draws; they are proper, strictly positive
  and subcritical.
* **Subcritical** means a spectral radius below one of the complexified mean matrix; the radius
  in the limit statements is `Matrix.realRadius`, its real reading, and `β ↓ β*` is the filter
  `𝓝[>] β*`.
* **Pricing coordinates.** The escort rows name a target law. What a pricing installs is a share
  vector: at every positive charge the law-keeping share vector `lawShares γ` of the escort rows
  is the unique share vector whose pricing output they are.
* **The most probable derivations** are those of maximal probability among the derivations
  from `s`; the set is finite because the derivations above any probability are finitely many.

## Scope

* The skeleton is preconditioned at the start, and the rows are drawn; the statements about the
  radius of convergence, the shares, the most probable derivations and the witness also use
  productivity.
* At the discovery exponent, where a cyclic component is reachable from `s` and `Y_{β*}(s)` is
  finite, the escort rows are proper and strictly positive but critical (radius one,
  `Skeleton.spectralRadius_escortRows_discoveryExponent`); the derivation law they generate is not
  identified with the escort there, and the derivation-law clause is stated past `β*` only.
* The limit of the radius as the order falls to `β*` is proved where a cyclic component is reachable
  from `s`; on
  an acyclic reach `β* = 0` and no limit is claimed. No rate is given for any of the limits.
* The concentration statement is the limit of the escort mass of the most probable set; nothing
  is said about the order of the other derivations.
* The comparison with the row-wise renormalised power is made on one witness skeleton only; the
  row-wise power is not a pricing operation and appears only to be refuted.

## Tags

escort, powered sum, discovery exponent, subcritical, spectral radius, share vector, witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open BatchCollision ProbabilityTheory.Occupancy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The powered sums on a preconditioned skeleton -/

/-- **Finiteness spreads from the start to every rule** of a skeleton preconditioned at the
start: at a drawn assignment and a nonnegative order, `Y_β(s) < ∞` gives `Y_β(T) < ∞` for all
`T`. -/
theorem poweredSum_ne_top_of_isPreconditioned {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {β : ℝ} (hβ : 0 ≤ β) {s : V} (hpre : G.IsPreconditioned s)
    (hY : G.poweredSum Q β s ≠ ⊤) (T : V) : G.poweredSum Q β T ≠ ⊤ :=
  PoweredDivergence.poweredSum_ne_top_of_mem_downClosure hQ hβ hY
    ((G.mem_reachSet_iff_mem_downClosure s T).1 ((G.mem_reachSet).2 (hpre T)))

section Escort

variable {Q : G.ProdFun} {β : ℝ}

/-- The weighted series of the powered rows is finite at every rule once `Y_β` is. Here `Q` is drawn
rows and `0 ≤ β`. -/
theorem sizeTransform_rpow_ne_top (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) (R : V) :
    BranchingGap.sizeTransform G (fun R p => Q R p ^ β) 1 R ≠ ⊤ := by
  rw [BranchingGap.sizeTransform_rpow_one (Skeleton.isProperLaw_of_isDrawnRows hQ).1 hβ]
  exact hfin R

/-- The weighted series of the powered rows is nonzero at every rule. Here `Q` is drawn rows and
`0 ≤ β`. -/
theorem sizeTransform_rpow_ne_zero (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (R : V) : BranchingGap.sizeTransform G (fun R p => Q R p ^ β) 1 R ≠ 0 := by
  rw [BranchingGap.sizeTransform_rpow_one (Skeleton.isProperLaw_of_isDrawnRows hQ).1 hβ]
  exact (poweredSum_pos hQ β R).ne'

/-- **The escort rows are proper** at a drawn assignment and an order `β ≥ 0` at which the
powered sum is finite at every rule. -/
theorem isProperLaw_escortRows (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) :
    G.IsProperLaw (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal) := by
  have hQ0 := (Skeleton.isProperLaw_of_isDrawnRows hQ).1
  rw [tiltProb_rpow_poweredSum_eq_namedRows hQ0 hβ]
  exact isProperLaw_sizeTiltRows (fun R p => Real.rpow_nonneg (hQ0 R p) β) zero_le_one
    (sizeTransform_rpow_ne_top hQ hβ hfin) (sizeTransform_rpow_ne_zero hQ hβ)

/-- **The escort rows are strictly positive** at the rows of a pricing or a cut pricing, at an order
`β ≥ 0` whose powered sums are all finite. -/
theorem isPositiveLaw_escortRows (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) :
    G.IsPositiveLaw
      (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal) := by
  have hQ0 := (Skeleton.isProperLaw_of_isDrawnRows hQ).1
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  rw [tiltProb_rpow_poweredSum_eq_namedRows hQ0 hβ]
  exact isPositiveLaw_sizeTiltRows (fun R p => Real.rpow_pos_of_pos (hpos R p) β) one_pos
    (sizeTransform_rpow_ne_top hQ hβ hfin) (sizeTransform_rpow_ne_zero hQ hβ)

/-- **The escort likelihood of a derivation** is `P(τ)^β / Y_β(R)`. Here `P(τ)` is the likelihood
under the drawn rows `Q`, `0 ≤ β` and `Y_β` is finite at every rule. -/
theorem prob_escortRows (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) {R : V} (τ : G.Derivation R) :
    τ.prob (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal)
      = τ.prob Q ^ β / (G.poweredSum Q β R).toReal := by
  have hQ0 := (Skeleton.isProperLaw_of_isDrawnRows hQ).1
  rw [tiltProb_rpow_poweredSum_eq_namedRows hQ0 hβ,
    prob_namedRows (sizeTransform_rpow_ne_top hQ hβ hfin)
      (sizeTransform_rpow_ne_zero hQ hβ), Derivation.prob_rpow hQ0,
    BranchingGap.sizeTransform_rpow_one hQ0 hβ]

/-- **The escort masses sum to one** over the derivations from every rule at which the powered sum
is finite. Here `Q` is drawn rows and `0 ≤ β`. -/
theorem hasSum_escort (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β) {T : V}
    (hY : G.poweredSum Q β T ≠ ⊤) :
    HasSum (fun τ : G.Derivation T => τ.prob Q ^ β / (G.poweredSum Q β T).toReal) 1 := by
  have hpos : 0 < (G.poweredSum Q β T).toReal :=
    ENNReal.toReal_pos (poweredSum_pos hQ β T).ne' hY
  have h := (hasSum_prob_rpow (Skeleton.isProperLaw_of_isDrawnRows hQ).1 hβ hY).div_const
    (G.poweredSum Q β T).toReal
  rwa [div_self hpos.ne'] at h

/-- **The escort masses, in `[0, ∞]`, sum to one** from every rule. Here `Q` is drawn rows, `0 ≤ β`
and `Y_β` is finite at every rule. -/
theorem tsum_ofReal_prob_escortRows (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) (T : V) :
    ∑' τ : G.Derivation T, ENNReal.ofReal
      (τ.prob (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal)) = 1 := by
  have h := hasSum_escort hQ hβ (hfin T)
  simp_rw [prob_escortRows hQ hβ hfin]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg (Real.rpow_nonneg
    (Derivation.prob_nonneg (Skeleton.isProperLaw_of_isDrawnRows hQ).1 τ) β) ENNReal.toReal_nonneg)
    h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- **The expected size of the escort** is the size-weighted powered sum divided by `Y_β(s)`. Here
`Q` is drawn rows, `0 ≤ β` and `Y_β` is finite at every rule.
-/
theorem tsum_nodeCount_mul_escort (hQ : Skeleton.IsDrawnRows G Q) (hβ : 0 ≤ β)
    (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) (s : V) :
    ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal
      (τ.prob (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal))
      = (∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          * ENNReal.ofReal (τ.prob Q) ^ β) / G.poweredSum Q β s := by
  have hpos : 0 < (G.poweredSum Q β s).toReal :=
    ENNReal.toReal_pos (poweredSum_pos hQ β s).ne' (hfin s)
  have hinv : (G.poweredSum Q β s)⁻¹ = ENNReal.ofReal ((G.poweredSum Q β s).toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal (hfin s)]
  rw [div_eq_mul_inv, hinv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  have hP := Derivation.prob_nonneg (Skeleton.isProperLaw_of_isDrawnRows hQ).1 τ
  rw [prob_escortRows hQ hβ hfin, div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.rpow_nonneg hP β), ENNReal.ofReal_rpow_of_nonneg hP hβ, mul_assoc]

end Escort

/-! ### Finiteness past the discovery exponent -/

/-- **Past the discovery exponent the size-weighted powered sum is finite**:
`Σ_τ |τ|·P(τ)^β < ∞` for every `β > β*`, at a drawn assignment on a skeleton. The
pressure is negative at some order below `β`, which makes the stratum series converge at a
parameter above one. -/
theorem tsum_nodeCount_mul_rpow_ne_top {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} {β : ℝ} (hβ : G.discoveryExponent Q s < β) :
    ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      * ENNReal.ofReal (τ.prob Q) ^ β ≠ ⊤ := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [discoveryExponent_eq_sInf_pressure_neg hQ s] at hβ
  have hne : ({b : ℝ | 0 ≤ b ∧ G.pressure Q s b < 0} : Set ℝ).Nonempty :=
    ⟨1, zero_le_one, pressure_one_neg_of_isDrawnRows hQ s⟩
  obtain ⟨b, ⟨-, hbneg⟩, hbβ⟩ := exists_lt_of_csInf_lt hne hβ
  obtain ⟨c, hc0, hc⟩ := EReal.lt_iff_exists_real_btwn.1 (EReal.neg_pos.2 hbneg)
  have hc0' : 0 < c := by exact_mod_cast hc0
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp c := ⟨_, rfl⟩
  have hz1 : 1 < z := hz ▸ Real.one_lt_exp_iff.2 hc0'
  have hfin := tsum_strataSum_mul_pow_ne_top hQ s b (Real.exp_pos c)
    (by rw [Real.log_exp]; exact hc)
  rw [tsum_strataSum_mul_pow, ← hz] at hfin
  have hn : ∀ n : ℕ, (n : ℝ≥0∞) ≤ ENNReal.ofReal (z - 1)⁻¹ * ENNReal.ofReal z ^ n := by
    intro n
    have hreal : (n : ℝ) ≤ (z - 1)⁻¹ * z ^ n := by
      have h1 := one_add_mul_le_pow (a := z - 1) (by linarith) n
      rw [add_sub_cancel] at h1
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
      nlinarith
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hreal
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (z - 1)⁻¹)) hfin) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  calc (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ^ β
      ≤ (ENNReal.ofReal (z - 1)⁻¹ * ENNReal.ofReal z ^ DerivationLaw.nodeCount τ)
          * ENNReal.ofReal (τ.prob Q) ^ b := by
        exact mul_le_mul' (hn _) (ENNReal.rpow_le_rpow_of_exponent_ge
          (ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hQp τ)) hbβ.le)
    _ = ENNReal.ofReal (z - 1)⁻¹ * (ENNReal.ofReal (τ.prob Q) ^ b
          * ENNReal.ofReal z ^ DerivationLaw.nodeCount τ) := by ring

/-- **Past the discovery exponent the escort is subcritical**, on a skeleton
preconditioned at the start, at a drawn assignment: it is proper, strictly positive, gives
mass one to the derivations from every rule, and has finite expected size from the start. -/
theorem isSubcriticalLaw_escortRows {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q)
    {s : V} (hpre : G.IsPreconditioned s) {β : ℝ} (hβ : G.discoveryExponent Q s < β) :
    G.IsSubcriticalLaw
      (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hβ0 : 0 ≤ β := (PricedDiscoveryLaw.discoveryExponent_nonneg hQ s).trans hβ.le
  have hfin := poweredSum_ne_top_of_isPreconditioned hQ hβ0 hpre
    (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ)
  refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre
    (isProperLaw_escortRows hQ hβ0 hfin) (isPositiveLaw_escortRows hQ hβ0 hfin)
    (tsum_ofReal_prob_escortRows hQ hβ0 hfin) ?_
  rw [tsum_nodeCount_mul_escort hQ hβ0 hfin s]
  exact ENNReal.div_ne_top (tsum_nodeCount_mul_rpow_ne_top hQ hβ)
    (poweredSum_pos hQ β s).ne'

end Skeleton

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

open BatchCollision ProbabilityTheory.Occupancy Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The dressed matrix and the orders below the discovery exponent -/

/-- **The mean matrix of the escort is the Jacobian of the powered system, conjugated by the
diagonal of `Y_β`**: wherever `Y_β` is finite at every rule, at a drawn assignment,
`M(Q_β) = D⁻¹ J D` with `D = diag(Y_β)` and `J` the census Jacobian of the powered rows at
parameter one and the vector `Y_β`. -/
theorem meanMatrix_escortRows_eq_diagonal_mul {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {β : ℝ} (hfin : ∀ T, G.poweredSum Q β T ≠ ⊤) :
    G.meanMatrix (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal)
      = Matrix.diagonal (fun R => ((G.poweredSum Q β R).toReal)⁻¹)
        * Skeleton.censusJacobian G (fun R p => Q R p ^ β) 1
            (fun S => (G.poweredSum Q β S).toReal)
        * Matrix.diagonal (fun S => (G.poweredSum Q β S).toReal) := by
  have hpos : ∀ T, 0 < (G.poweredSum Q β T).toReal := fun T =>
    ENNReal.toReal_pos (poweredSum_pos hQ β T).ne'
      (hfin T)
  ext R S
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    Skeleton.censusJacobian_eq_tiltMean G hpos R S]
  change G.tiltMean _ 1 _ R S = _
  field_simp [(hpos R).ne', (hpos S).ne']

/-! ### The radius of convergence at the discovery exponent -/

omit [DecidableEq V] in
/-- **The weighted series of the powered rows is the stratum series**: at nonnegative rows and
a nonnegative order, `Σ_τ x^{|τ|} Q^β(τ) = Σ_n x^n·Y_β^{(n)}(s)`. -/
theorem sizeTransform_rpow_eq_tsum_strataSum {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) (s : V) :
    BranchingGap.sizeTransform G (fun R p => Q R p ^ β) x s
      = ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal x ^ n := by
  rw [tsum_strataSum_mul_pow, BranchingGap.sizeTransform]
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_rpow hQ, ← ENNReal.ofReal_rpow_of_nonneg (Derivation.prob_nonneg hQ τ) hβ,
    mul_comm]

/-- **A finite powered sum at the discovery exponent puts it strictly above zero**, where a cyclic
component is reachable from the start on a productive skeleton: at order zero the powered sum counts
the derivations, and they are infinitely many. Here `Q` is drawn rows. -/
theorem discoveryExponent_pos_of_poweredSum_ne_top (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hY : G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤) : 0 < G.discoveryExponent Q s := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rcases (PricedDiscoveryLaw.discoveryExponent_nonneg hQ s).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨T, hT, hTc⟩ : ∃ T ∈ Condensation.downClosure G s, ¬ Condensation.IsAcyclicComponent G T
        := by
      simpa [Condensation.IsAcyclicBelow] using hcyc
    have hinf := (G.diversity_not_acyclicBelow_converse hprod s ⟨T, hT, hTc⟩).1
    apply hY
    rw [← h, poweredSum_eq]
    simp only [ENNReal.rpow_zero]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **The pressure vanishes at the discovery exponent** where the powered sum is finite there and a
cyclic component is reachable. Here `Q` is drawn rows and `G` is productive. -/
theorem pressure_discoveryExponent_eq_zero (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hY : G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤) :
    G.pressure Q s (G.discoveryExponent Q s) = 0 := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [← coe_realPressure hQ hcyc, (realPressure_discoveryExponent_eq_zero hQ
    (discoveryExponent_pos_of_poweredSum_ne_top hprod hQ hcyc hY)
    (PricedDiscoveryLaw.discoveryExponent_lt_one hQ s)).1]
  rfl

/-- **The radius of convergence of the powered rows' size transform at the discovery exponent is
one**, where the powered sum is finite there and a cyclic component is reachable: the weighted
series converges at parameter one and diverges at every parameter above it. Here `Q` is drawn rows
and `G` is productive. -/
theorem sizeWall_rpow_discoveryExponent (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hY : G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤) :
    G.sizeWall (fun R p => Q R p ^ G.discoveryExponent Q s) s = 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  refine le_antisymm ?_ (ENNReal.ofReal_one ▸ ofReal_le_sizeWall one_pos ?_)
  · rw [sizeWall, ← ENNReal.ofReal_one]
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun hxfin => ?_
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hx1 => hxfin ?_)
    rw [sizeTransform_rpow_eq_tsum_strataSum hQp.1 hγ0]
    refine tsum_strataSum_mul_pow_eq_top Q s _ hx ?_
    rw [pressure_discoveryExponent_eq_zero hprod hQ hcyc hY, neg_zero]
    exact_mod_cast Real.log_pos hx1
  · rw [BranchingGap.sizeTransform_rpow_one hQp.1 hγ0]
    exact hY

/-- **At the discovery exponent the escort is critical**: where a cyclic component is reachable and
`Y_{β*}(s) < ∞`, on a productive skeleton preconditioned at `s`, the mean matrix of the escort rows
of order `β*` has spectral radius one. Here `Q` is drawn rows. -/
theorem spectralRadius_escortRows_discoveryExponent (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hY : G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤) :
    spectralRadius ℂ ((G.meanMatrix (G.tiltProb (fun R p => Q R p ^ G.discoveryExponent Q s) 1
      fun S => (G.poweredSum Q (G.discoveryExponent Q s) S).toReal)).map Complex.ofReal) = 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  obtain ⟨-, h⟩ := spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hprod hpre
    (fun R p => Real.rpow_pos_of_pos (hpos R p) _) one_pos
    ((sizeWall_rpow_discoveryExponent hprod hQ hcyc hY).trans ENNReal.ofReal_one.symm)
    (by rw [BranchingGap.sizeTransform_rpow_one hQp.1 hγ0]; exact hY)
  rw [tiltProb_rpow_poweredSum_eq_namedRows hQp.1 hγ0]
  exact h

end Skeleton

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

open BatchCollision ProbabilityTheory.Occupancy Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The approach to the discovery exponent -/

omit [DecidableEq V] in
/-- **A positive likelihood raised to a power is continuous in the order**, scaled by a finite
constant, in `[0, ∞]`. -/
theorem tendsto_mul_ofReal_prob_rpow {Q : G.ProdFun} {R : V} {τ : G.Derivation R}
    (hP : 0 < τ.prob Q) {c : ℝ≥0∞} (hc : c ≠ ⊤) (γ : ℝ) :
    Tendsto (fun β : ℝ => c * ENNReal.ofReal (τ.prob Q) ^ β) (𝓝 γ)
      (𝓝 (c * ENNReal.ofReal (τ.prob Q) ^ γ)) := by
  have h1 : Tendsto (fun β : ℝ => ENNReal.ofReal (τ.prob Q ^ β)) (𝓝 γ)
      (𝓝 (ENNReal.ofReal (τ.prob Q ^ γ))) :=
    ENNReal.tendsto_ofReal (Real.continuousAt_const_rpow hP.ne').tendsto
  simp only [← ENNReal.ofReal_rpow_of_pos hP] at h1
  exact ENNReal.Tendsto.const_mul h1 (Or.inr hc)

/-- **The expected size of the escort diverges at the discovery exponent**: where a cyclic component
is reachable from the start, on a productive skeleton preconditioned at the start, at
a drawn assignment, the expected size `Σ_τ |τ|·P_β(τ)` of the escort tends to `∞` as `β ↓ β*`.
Where `Y_{β*}(s)` is finite the escort at `β*` is critical, so its expected size is infinite and
the escorts above approach it from below; where `Y_{β*}(s)` is infinite, `Y_β(s) → ∞` while
the derivations of bounded size carry a bounded part of it. -/
theorem tendsto_expectedSize_escortRows (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    Tendsto (fun β : ℝ => ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        * ENNReal.ofReal (τ.prob
          (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal)))
      (𝓝[>] (G.discoveryExponent Q s)) (𝓝 ⊤) := by
  set γ := G.discoveryExponent Q s with hγdef
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hγ0 : 0 ≤ γ := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  have hP : ∀ τ : G.Derivation s, 0 < τ.prob Q := fun τ => RootConditioning.prob_pos hpos τ
  have hfinβ : ∀ β, γ < β → ∀ T, G.poweredSum Q β T ≠ ⊤ := fun β hβ =>
    poweredSum_ne_top_of_isPreconditioned hQ (hγ0.trans hβ.le) hpre
      (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ)
  have hY0 : ∀ β, G.poweredSum Q β s ≠ 0 := fun β => (poweredSum_pos hQ β s).ne'
  have hev : ∀ᶠ β in 𝓝[>] γ, γ < β := self_mem_nhdsWithin
  have hterm : ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ τ : G.Derivation s,
      Tendsto (fun β : ℝ => c * ENNReal.ofReal (τ.prob Q) ^ β) (𝓝[>] γ)
        (𝓝 (c * ENNReal.ofReal (τ.prob Q) ^ γ)) := fun c hc τ =>
    (tendsto_mul_ofReal_prob_rpow (hP τ) hc γ).mono_left nhdsWithin_le_nhds
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro K
  by_cases hY : G.poweredSum Q γ s = ⊤
  · -- `Y_{β*}(s) = ∞`: the derivations of size at most `N` carry a bounded part of `Y_β(s)`
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K : ℝ))
    have hN1 : (N : ℝ≥0∞) ≠ 0 := by
      have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      exact_mod_cast this.ne'
    have hfinset : ({τ : G.Derivation s | DerivationLaw.nodeCount τ ≤ N} : Set _).Finite :=
      Set.finite_coe_iff.1 (DerivationSizeCount.instFiniteDerivLe G s N)
    set c : ℝ≥0∞ := ∑' τ : G.Derivation s,
      if DerivationLaw.nodeCount τ ≤ N then 1 else 0 with hcdef
    have hc : c ≠ ⊤ := by
      rw [hcdef, tsum_eq_sum (s := hfinset.toFinset) fun τ hτ => if_neg (by simpa using hτ)]
      exact ENNReal.sum_ne_top.2 fun τ _ => by split_ifs <;> simp
    have hlarge : ∀ᶠ β in 𝓝[>] γ, 2 * c < G.poweredSum Q β s := by
      have h2c : 2 * c < ∑' τ : G.Derivation s, 1 * ENNReal.ofReal (τ.prob Q) ^ γ := by
        simp only [one_mul]
        rw [← poweredSum_eq, hY]
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top hc.lt_top
      filter_upwards [ENNReal.eventually_lt_tsum_of_tendsto
        (fun τ => hterm 1 ENNReal.one_ne_top τ) h2c] with β hβ
      simpa only [one_mul, ← poweredSum_eq] using hβ
    filter_upwards [hev, hlarge] with β hβ hYβ
    have hβ0 : 0 ≤ β := hγ0.trans hβ.le
    have hfin := hfinβ β hβ
    have hA := tsum_nodeCount_mul_rpow_ne_top hQ hβ
    set A := ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      * ENNReal.ofReal (τ.prob Q) ^ β with hAdef
    have hpt : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ^ β
        ≤ (if DerivationLaw.nodeCount τ ≤ N then 1 else 0)
          + (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ^ β
            * (N : ℝ≥0∞)⁻¹ := by
      intro τ
      have hle1 : ENNReal.ofReal (τ.prob Q) ^ β ≤ 1 :=
        ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hQp τ)) hβ0
      split_ifs with hτ
      · exact hle1.trans le_self_add
      · rw [zero_add, mul_comm, ← mul_assoc]
        have hN' : (N : ℝ≥0∞) ≤ DerivationLaw.nodeCount τ := by
          exact_mod_cast (not_le.1 hτ).le
        have h1 : 1 ≤ (N : ℝ≥0∞)⁻¹ * (DerivationLaw.nodeCount τ : ℝ≥0∞) :=
          calc (1 : ℝ≥0∞) = (N : ℝ≥0∞)⁻¹ * N :=
                (ENNReal.inv_mul_cancel hN1 (ENNReal.natCast_ne_top N)).symm
            _ ≤ _ := mul_le_mul_right hN' _
        calc ENNReal.ofReal (τ.prob Q) ^ β = 1 * ENNReal.ofReal (τ.prob Q) ^ β := (one_mul _).symm
          _ ≤ _ := mul_le_mul_left h1 _
    have hYle : G.poweredSum Q β s ≤ c + A * (N : ℝ≥0∞)⁻¹ := by
      rw [poweredSum_eq, hcdef, hAdef, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum hpt
    rw [tsum_nodeCount_mul_escort hQ hβ0 hfin s,
      ENNReal.lt_div_iff_mul_lt (Or.inl (hY0 β)) (Or.inl (hfin s))]
    have hNinv : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hN1
    rw [← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin s)) hA,
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc, ENNReal.mul_ne_top hA hNinv⟩) hYle
    rw [ENNReal.toReal_add hc (ENNReal.mul_ne_top hA hNinv), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at h1
    have h2 := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc)
      (hfin s)).2 hYβ
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
    have hy0 : 0 < (G.poweredSum Q β s).toReal := ENNReal.toReal_pos (hY0 β) (hfin s)
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    have hkey : (G.poweredSum Q β s).toReal / 2 < A.toReal * (N : ℝ)⁻¹ := by linarith
    have hkey' : (N : ℝ) * (G.poweredSum Q β s).toReal / 2 < A.toReal := by
      rw [lt_mul_inv_iff₀ hNpos] at hkey
      linarith
    nlinarith
  · -- `Y_{β*}(s) < ∞`: the escort at `β*` is critical, so its expected size is infinite
    have hfinγ := poweredSum_ne_top_of_isPreconditioned hQ hγ0 hpre hY
    have hN : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        * ENNReal.ofReal (τ.prob Q) ^ γ = ⊤ := by
      by_contra hN
      have hsub := isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre
        (isProperLaw_escortRows hQ hγ0 hfinγ) (isPositiveLaw_escortRows hQ hγ0 hfinγ)
        (tsum_ofReal_prob_escortRows hQ hγ0 hfinγ)
        (by
          rw [tsum_nodeCount_mul_escort hQ hγ0 hfinγ s]
          exact ENNReal.div_ne_top hN (hY0 γ))
      have h1 := spectralRadius_escortRows_discoveryExponent hprod hQ hpre hcyc hY
      rw [hγdef] at hsub
      unfold IsSubcriticalLaw at hsub
      rw [h1] at hsub
      exact lt_irrefl _ hsub
    have hK : (K : ℝ≥0∞) * G.poweredSum Q γ s < ∑' τ : G.Derivation s,
        (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ^ γ := by
      rw [hN]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 hY)
    filter_upwards [hev, ENNReal.eventually_lt_tsum_of_tendsto
      (fun τ => hterm _ (ENNReal.natCast_ne_top _) τ) hK] with β hβ hlt
    rw [tsum_nodeCount_mul_escort hQ (hγ0.trans hβ.le) (hfinβ β hβ) s,
      ENNReal.lt_div_iff_mul_lt (Or.inl (hY0 β)) (Or.inl (hfinβ β hβ s))]
    calc (K : ℝ≥0∞) * G.poweredSum Q β s ≤ K * G.poweredSum Q γ s :=
          mul_le_mul_right (poweredSum_antitone_of_isProperLaw hQp s hβ.le) _
      _ < _ := hlt

/-- **The expected production counts total the expected size**: for proper subcritical rows,
the sum over all productions of the expected number of applications, read in `ℝ`, is the
expected size `Σ_τ |τ|·P(τ)` read in `ℝ`. -/
theorem sum_toReal_expCount_eq_tsum_nodeCount {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) :
    ∑ e : Σ T : V, G.Production T, (ExpectedCounts.expCount G
        (fun w : G.Derivation s => DerivationLaw.derivMass (ResidualLedger.lawOf G P) w)
        e.2).toReal
      = (∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          * ENNReal.ofReal (τ.prob P)).toReal := by
  have hfin : ∀ e : Σ T : V, G.Production T, ExpectedCounts.expCount G
      (fun w : G.Derivation s => DerivationLaw.derivMass (ResidualLedger.lawOf G P) w)
      e.2 ≠ ⊤ := fun e =>
    CriticalVisits.expCount_ne_top G _ e.2
      (CriticalVisits.expVisits_ne_top hP.1 (fun R => hP.2 R) hsub s e.1)
  rw [← ENNReal.toReal_sum fun e _ => hfin e]
  congr 1
  simp only [ExpectedCounts.expCount]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun τ => ?_
  rw [← Finset.mul_sum, VisitKL.weight_lawOf hP.1 hP.2,
    ← EntropyLedger.prob_eq_treeProb, mul_comm]
  congr 1
  have hnat : ∑ a : Σ T : V, G.Production T, τ.useCount a = DerivationLaw.nodeCount τ := by
    exact_mod_cast sum_useCount_eq_nodeCount τ
  rw [← hnat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => (VisitationNeumann.useCount_cast e.2 τ).symm

/-- **The escort approaches criticality at the discovery exponent**: where a cyclic component is
reachable from the start, on a productive skeleton preconditioned at the start, at a
drawn assignment, the spectral radius of the mean matrix of the escort tends to one as `β ↓ β*`. The
escorts above `β*` are subcritical with expected sizes tending to `∞`, which forces their radii
to one along a subsequence of every sequence. -/
theorem tendsto_realRadius_escortRows (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    Tendsto (fun β : ℝ => Matrix.realRadius (G.meanMatrix
        (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal)))
      (𝓝[>] (G.discoveryExponent Q s)) (𝓝 1) := by
  set γ := G.discoveryExponent Q s with hγdef
  set E : ℝ → G.ProdFun := fun β =>
    G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal with hEdef
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  have hfinβ : ∀ β, γ < β → ∀ T, G.poweredSum Q β T ≠ ⊤ := fun β hβ =>
    poweredSum_ne_top_of_isPreconditioned hQ (hγ0.trans hβ.le) hpre
      (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ)
  have hEp : ∀ β, γ < β → G.IsProperLaw (E β) := fun β hβ =>
    isProperLaw_escortRows hQ (hγ0.trans hβ.le) (hfinβ β hβ)
  have hEsub : ∀ β, γ < β → G.IsSubcriticalLaw (E β) := fun β hβ =>
    isSubcriticalLaw_escortRows hQ hpre hβ
  have hsize := tendsto_expectedSize_escortRows hprod hQ hpre hcyc
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hy : Tendsto (x ∘ ns) atTop (𝓝[>] γ) := hx.comp hns
  set b : ℕ → ℝ := fun k => if γ < x (ns k) then x (ns k) else γ + 1 with hbdef
  have hb : ∀ k, γ < b k := fun k => by
    simp only [hbdef]
    split_ifs with h
    · exact h
    · linarith
  have hbev : ∀ᶠ k in atTop, b k = x (ns k) :=
    (hy.eventually self_mem_nhdsWithin).mono fun k hk => if_pos hk
  have hbt : Tendsto b atTop (𝓝[>] γ) := hy.congr' (hbev.mono fun k hk => hk.symm)
  have hU : Tendsto (fun k => ∑ e : Σ T : V, G.Production T, (fun (_ : V) (_ : G.Production _) => (1
      : ℝ))
      e.1 e.2 * (ExpectedCounts.expCount G (fun w : G.Derivation s =>
        DerivationLaw.derivMass (ResidualLedger.lawOf G (E (b k))) w) e.2).toReal)
      atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.1 (hsize.comp hbt) r.toNNReal] with k hk
    simp only [one_mul]
    rw [sum_toReal_expCount_eq_tsum_nodeCount (hEp _ (hb k)) (hEsub _ (hb k)) s]
    have hne := tsum_nodeCount_mul_ofReal_prob_ne_top (hEp _ (hb k)) (hEsub _ (hb k)) s
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hk.le
  obtain ⟨φ, hφ, hlim⟩ := CriticalVisits.tendsto_spectralRadius_one (Q := fun k => E (b k))
    (fun k => (hEp _ (hb k)).1) (fun k R => (hEp _ (hb k)).2 R) (fun k => hEsub _ (hb k))
    (fun _ _ => (1 : ℝ)) s hU
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun k => Matrix.realRadius (G.meanMatrix (E (b (φ k))))) atTop (𝓝 1) := by
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  refine h1.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hbev] with k hk
  simp only [Function.comp_apply, hk]
  rfl

end Skeleton

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

open BatchCollision ProbabilityTheory.Occupancy Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Order one, the most probable derivations, and the square root -/

/-- **At order one the escort rows are the rows themselves**, at a drawn assignment on a
skeleton: `Y_1 = 1` at every rule. -/
theorem escortRows_one {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    G.tiltProb (fun R p => Q R p ^ (1 : ℝ)) 1 (fun S => (G.poweredSum Q 1 S).toReal) = Q := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  funext R p
  simp only [tiltProb, Real.rpow_one, poweredSum_one_eq_one hQ, ENNReal.toReal_one,
    one_pow, Finset.prod_const_one, mul_one, div_one]

/-- **As the order grows the escort concentrates on the most probable derivations**: at a drawn
assignment on a productive skeleton preconditioned at `s`, the derivations from `s`
of greatest probability form a nonempty finite set `M`, every other derivation is strictly less
probable than some derivation, and the escort mass of `M` tends to one as `β → ∞`. -/
theorem exists_mostProbable_tendsto_escortRows (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s) :
    ∃ M : Finset (G.Derivation s), M.Nonempty ∧
      (∀ τ ∈ M, ∀ τ' : G.Derivation s, τ'.prob Q ≤ τ.prob Q) ∧
      (∀ τ : G.Derivation s, τ ∉ M → ∃ τ' : G.Derivation s, τ.prob Q < τ'.prob Q) ∧
      Tendsto (fun β : ℝ => ∑ τ ∈ M, τ.prob
        (G.tiltProb (fun R p => Q R p ^ β) 1 fun S => (G.poweredSum Q β S).toReal))
        atTop (𝓝 1) := by
  classical
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have : Nonempty (G.Derivation s) := G.nonempty_derivation_of_isProductive (hprod s)
  have hsum1 := tsum_ofReal_prob_eq_one hQp hsub s
  obtain ⟨τ0, hτ0⟩ := ENNReal.exists_max_of_tsum_ne_top
    (f := fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q))
    (by rw [hsum1]; exact ENNReal.one_ne_top)
  have hm : 0 < τ0.prob Q := RootConditioning.prob_pos hpos τ0
  have hmax : ∀ τ : G.Derivation s, τ.prob Q ≤ τ0.prob Q := fun τ =>
    (ENNReal.ofReal_le_ofReal_iff hm.le).1 (hτ0 τ)
  have hfinS := SizeEnumeration.finite_setOf_le_prob hQp hsub s hm
  set M := hfinS.toFinset with hMdef
  have hmem : ∀ τ, τ ∈ M ↔ τ0.prob Q ≤ τ.prob Q := fun τ => by simp [hMdef]
  have hMeq : ∀ τ ∈ M, τ.prob Q = τ0.prob Q := fun τ hτ =>
    le_antisymm (hmax τ) ((hmem τ).1 hτ)
  have hτ0M : τ0 ∈ M := (hmem τ0).2 le_rfl
  refine ⟨M, ⟨τ0, hτ0M⟩, fun τ hτ τ' => (hmax τ').trans ((hmem τ).1 hτ),
    fun τ hτ => ⟨τ0, lt_of_not_ge fun h => hτ ((hmem τ).2 h)⟩, ?_⟩
  set m := τ0.prob Q with hmdef
  set r : G.Derivation s → ℝ := fun τ => τ.prob Q / m with hrdef
  have hr0 : ∀ τ, 0 ≤ r τ := fun τ => div_nonneg (Derivation.prob_nonneg hQp.1 τ) hm.le
  have hr1 : ∀ τ, r τ ≤ 1 := fun τ => (div_le_one hm).2 (hmax τ)
  have hrM : ∀ τ, τ ∈ M ↔ r τ = 1 := fun τ => by
    rw [hmem τ, hrdef, div_eq_one_iff_eq hm.ne']
    exact ⟨fun h => le_antisymm (hmax τ) h, fun h => h.ge⟩
  have hPsum : Summable fun τ : G.Derivation s => τ.prob Q := by
    have h := ENNReal.summable_toReal (f := fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q))
      (by rw [hsum1]; exact ENNReal.one_ne_top)
    simpa only [ENNReal.toReal_ofReal (Derivation.prob_nonneg hQp.1 _)] using h
  have hrsum : Summable r := hPsum.div_const m
  have hS : Tendsto (fun β : ℝ => ∑' τ, r τ ^ β) atTop (𝓝 (M.card : ℝ)) := by
    have hlim : ∑' τ : G.Derivation s, (if τ ∈ M then (1 : ℝ) else 0) = M.card := by
      rw [tsum_eq_sum (s := M) fun τ hτ => if_neg hτ, Finset.sum_ite_mem, Finset.inter_self,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hlim]
    refine tendsto_tsum_of_dominated_convergence hrsum (fun τ => ?_) ?_
    · by_cases hτ : τ ∈ M
      · rw [if_pos hτ]
        simp only [(hrM τ).1 hτ, Real.one_rpow]
        exact tendsto_const_nhds
      · rw [if_neg hτ]
        exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith [hr0 τ])
          (lt_of_le_of_ne (hr1 τ) fun h => hτ ((hrM τ).2 h))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ τ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr0 τ) β)]
      calc r τ ^ β ≤ r τ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (hr0 τ) (hr1 τ) zero_le_one hβ
        _ = r τ := Real.rpow_one _
  have hcard : (M.card : ℝ) ≠ 0 := by
    have : 0 < M.card := Finset.card_pos.2 ⟨τ0, hτ0M⟩
    exact_mod_cast this.ne'
  have hlim2 : Tendsto (fun β : ℝ => (M.card : ℝ) / ∑' τ, r τ ^ β) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (M.card : ℝ))).div hS hcard
    rwa [div_self hcard] at h
  refine hlim2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have hγβ : G.discoveryExponent Q s < β :=
    (PricedDiscoveryLaw.discoveryExponent_lt_one hQ s).trans_le hβ
  have hβ0 : 0 ≤ β := by linarith
  have hfin := poweredSum_ne_top_of_isPreconditioned hQ hβ0 hpre
    (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hγβ)
  have hmβ : 0 < m ^ β := Real.rpow_pos_of_pos hm β
  have hY : (G.poweredSum Q β s).toReal = (∑' τ, r τ ^ β) * m ^ β := by
    rw [← (hasSum_prob_rpow hQp.1 hβ0 (hfin s)).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun τ => ?_
    rw [hrdef, Real.div_rpow (Derivation.prob_nonneg hQp.1 τ) hm.le β]
    field_simp
  have hYpos : 0 < (G.poweredSum Q β s).toReal :=
    ENNReal.toReal_pos (poweredSum_pos hQ β s).ne' (hfin s)
  have hSpos : 0 < ∑' τ, r τ ^ β := by
    rw [hY] at hYpos
    exact pos_of_mul_pos_left hYpos hmβ.le
  rw [Finset.sum_congr rfl fun τ hτ => by rw [prob_escortRows hQ hβ0 hfin τ, hMeq τ hτ],
    Finset.sum_const, nsmul_eq_mul, hY]
  field_simp

/-- **The square-root escort is a pricing exactly below one half**: at a drawn assignment on a
productive skeleton preconditioned at `s`, and at every positive charge, some share
vector prices to the escort rows of order `1/2` if and only if `β* < 1/2`. -/
theorem exists_chart_eq_escortRows_half_iff (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    (∃ m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m
        = G.tiltProb (fun R p => Q R p ^ (1 / 2 : ℝ)) 1
          fun S => (G.poweredSum Q (1 / 2) S).toReal) ↔
      G.discoveryExponent Q s < 1 / 2 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := ⟨0, fun _ hx => hx.1⟩
  constructor
  · rintro ⟨m, hm, hchart⟩
    obtain ⟨hEp, -, hEsub⟩ := ChargedChartBijection.chart_mem hprod hγ hm
    rw [hchart] at hEp hEsub
    by_contra hge
    rw [not_lt] at hge
    by_cases hY : G.poweredSum Q (1 / 2) s = ⊤
    · have h := hEp.2 s
      simp only [tiltProb, hY, ENNReal.toReal_top, div_zero, Finset.sum_const_zero] at h
      exact zero_ne_one h
    · have hle : G.discoveryExponent Q s ≤ 1 / 2 := by
        rw [discoveryExponent_eq]
        exact csInf_le hbdd ⟨by norm_num, hY⟩
      have heq : G.discoveryExponent Q s = 1 / 2 := le_antisymm hle hge
      by_cases hcyc : Condensation.IsAcyclicBelow G s
      · have hbot := (criticalOrder_eq_bot_iff_isAcyclicBelow hQ s).2 hcyc
        have h0 : G.poweredSum Q 0 s ≠ ⊤ :=
          poweredSum_ne_top_of_criticalOrder_lt hQp
            (by rw [hbot]; exact EReal.bot_lt_coe 0)
        have : G.discoveryExponent Q s ≤ 0 := by
          rw [discoveryExponent_eq]
          exact csInf_le hbdd ⟨le_rfl, h0⟩
        linarith
      · rw [← heq] at hY hEsub
        have h1 := spectralRadius_escortRows_discoveryExponent hprod hQ hpre hcyc hY
        unfold IsSubcriticalLaw at hEsub
        rw [h1] at hEsub
        exact lt_irrefl _ hEsub
  · intro hlt
    have hβ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hfin := poweredSum_ne_top_of_isPreconditioned hQ hβ0 hpre
      (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hlt)
    have hP := isProperLaw_escortRows hQ hβ0 hfin
    have hPos := isPositiveLaw_escortRows hQ hβ0 hfin
    have hSub := isSubcriticalLaw_escortRows hQ hpre hlt
    exact ⟨_, isShareVector_lawShares hprod hγ hP hPos hSub,
      chart_lawShares hprod hγ hP hPos hSub⟩

/-! ### The escort: the packaged statements -/

/-- **Past the discovery exponent the escort rows give every derivation its escort mass.** At a
drawn assignment `Q` on a skeleton preconditioned at `s`, at an order `β ≥ 0` with
`Y_β(s) < ∞` and `β > β*`, the escort rows are proper and the derivation law they generate from `s`
gives every derivation `τ` the escort mass `P(τ)^β / Y_β(s)`. -/
theorem derivationMeasure_escortRows_singleton (G : Skeleton V)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s) {β : ℝ}
    (hβ : 0 ≤ β) (hY : G.poweredSum Q β s ≠ ⊤) (hlt : G.discoveryExponent Q s < β) :
    ∃ h : G.IsProperLaw (G.tiltProb (fun R p => Q R p ^ β) 1
        fun S => (G.poweredSum Q β S).toReal), ∀ τ : G.Derivation s,
      G.derivationMeasure (G.tiltProb (fun R p => Q R p ^ β) 1
          fun S => (G.poweredSum Q β S).toReal) h s {τ} =
        ENNReal.ofReal (τ.prob Q ^ β / (G.poweredSum Q β s).toReal) := by
  have hfin := poweredSum_ne_top_of_isPreconditioned hQ hβ hpre hY
  have hEp := isProperLaw_escortRows hQ hβ hfin
  refine ⟨hEp, fun τ => ?_⟩
  rw [RootConditioning.derivationMeasure_singleton G hEp (isSubcriticalLaw_escortRows hQ hpre
      hlt),
    prob_escortRows hQ hβ hfin]

/-- **At the discovery exponent the escort is critical.** At a drawn assignment on a productive
skeleton preconditioned at `s`, where a cyclic component is reachable from `s` and
`Y_{β*}(s) < ∞`, the radius of the escort's mean matrix at `β*` is one. -/
theorem realRadius_escortRows_discoveryExponent (G : Skeleton V)
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hpre : G.IsPreconditioned s) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hY : G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤) :
    Matrix.realRadius (G.meanMatrix (G.tiltProb
      (fun R p => Q R p ^ G.discoveryExponent Q s) 1
        fun S => (G.poweredSum Q (G.discoveryExponent Q s) S).toReal)) = 1 := by
  rw [Matrix.realRadius, spectralRadius_escortRows_discoveryExponent hprod hQ hpre hcyc hY,
    ENNReal.toReal_one]

/-- **Past the discovery exponent the escort is installed through one share vector.** At a drawn
assignment on a productive skeleton preconditioned at `s`, past `β*`, at every positive
charge, the law-keeping share vector of the escort rows is a share vector, prices to them, and is
the only share vector that does. -/
theorem lawShares_escortRows (G : Skeleton V) (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpre : G.IsPreconditioned s) {β : ℝ}
    (hβ : G.discoveryExponent Q s < β) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    G.IsShareVector (G.lawShares γ (G.tiltProb (fun R p => Q R p ^ β) 1
      fun S => (G.poweredSum Q β S).toReal)) ∧
    G.chart γ (G.lawShares γ (G.tiltProb (fun R p => Q R p ^ β) 1
      fun S => (G.poweredSum Q β S).toReal)) = G.tiltProb (fun R p => Q R p ^ β) 1
        (fun S => (G.poweredSum Q β S).toReal) ∧
    ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = G.tiltProb (fun R p => Q R p ^ β) 1
        (fun S => (G.poweredSum Q β S).toReal) →
      m = G.lawShares γ (G.tiltProb (fun R p => Q R p ^ β) 1
        fun S => (G.poweredSum Q β S).toReal) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  have hfin := poweredSum_ne_top_of_isPreconditioned hQ (hγ0.trans hβ.le) hpre
    (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ)
  have hP := isProperLaw_escortRows hQ (hγ0.trans hβ.le) hfin
  have hPos := isPositiveLaw_escortRows hQ (hγ0.trans hβ.le) hfin
  have hSub := isSubcriticalLaw_escortRows hQ hpre hβ
  exact ⟨isShareVector_lawShares hprod hγ hP hPos hSub,
    chart_lawShares hprod hγ hP hPos hSub,
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod hγ hm hc⟩

/-- **At order one a priced grammar keeps its own shares.** At a drawn assignment `Q` on a
productive skeleton, every priced grammar with output `Q` has as shares the
law-keeping share vector, at its charge, of the escort rows of order one (which are `Q`,
`escortRows_one`). -/
theorem lawShares_charge_escortRows_one (G : Skeleton V)
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (P : G.PricedGrammar)
    (hP : P.output = Q) :
    G.lawShares P.charge (G.tiltProb (fun R p => Q R p ^ (1 : ℝ)) 1
      fun S => (G.poweredSum Q 1 S).toReal) = P.shares := by
  rw [escortRows_one hQ, ← hP, PricedGrammar.output_eq,
    ← ChargedLfp.chargedLfp_eq_solvedCharge, ← chart_eq]
  exact lawShares_chart hprod P.charge_pos P.isShareVector

end Skeleton

namespace RigidSelfLoopWitness

open Skeleton StayExitInference

/-- **The escort is not the row-wise renormalised power** (a witness on the one-rule
grammar `S → ⟨S⟩ | a` with the law `(q, 1 − q)`, `0 < q < 1`): at every positive charge a priced
grammar has this law; at every order `β > 0`, `Y_β = (1 − q)^β/(1 − q^β)` and the escort gives
the stay `q^β`; at `q = 1/2`, `β = 2` the escort's stay is `1/4`, while the row raised to the
power and renormalised on its own gives `1/2`. -/
theorem escort_not_rowwise_witness (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output = law q) ∧
    (∀ β : ℝ, 0 < β →
      skeleton.poweredSum (law q) β () = ENNReal.ofReal ((1 - q) ^ β / (1 - q ^ β)) ∧
        skeleton.tiltProb (fun R p => law q R p ^ β) 1
          (fun S => (skeleton.poweredSum (law q) β S).toReal) () true = q ^ β) ∧
    skeleton.tiltProb (fun R p => law (1 / 2) R p ^ (2 : ℝ)) 1
      (fun S => (skeleton.poweredSum (law (1 / 2)) 2 S).toReal) () true = 1 / 4 ∧
    law (1 / 2) () true ^ (2 : ℝ) / ∑ p : Bool, law (1 / 2) () p ^ (2 : ℝ) = 1 / 2 ∧
    skeleton.tiltProb (fun R p => law (1 / 2) R p ^ (2 : ℝ)) 1
        (fun S => (skeleton.poweredSum (law (1 / 2)) 2 S).toReal) () true ≠
      law (1 / 2) () true ^ (2 : ℝ) / ∑ p : Bool, law (1 / 2) () p ^ (2 : ℝ) := by
  have hstay : ∀ {q β : ℝ}, 0 < q → q < 1 → 0 < β →
      skeleton.poweredSum (law q) β () = ENNReal.ofReal ((1 - q) ^ β / (1 - q ^ β)) ∧
        skeleton.tiltProb (fun R p => law q R p ^ β) 1
          (fun S => (skeleton.poweredSum (law q) β S).toReal) () true = q ^ β := by
    intro q β hq0 hq1 hβ
    have hY := poweredSum_eq_geometric (law q) (fun p => (law_isPositiveLaw hq0 hq1 () p).le)
      (by simpa [law] using hq1) hβ
    simp only [law, if_true, Bool.false_eq_true, if_false] at hY
    refine ⟨hY, ?_⟩
    have hqβ : q ^ β < 1 := Real.rpow_lt_one hq0.le hq1 hβ
    have hYpos : 0 < (skeleton.poweredSum (law q) β ()).toReal := by
      rw [hY, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (by linarith) β)
        (by linarith))]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) β) (by linarith)
    simp only [tiltProb, Fintype.prod_unique, law, if_true]
    simp only [PUnit.default_eq_unit, pow_one]
    field_simp
  have hhalf : skeleton.tiltProb (fun R p => law (1 / 2) R p ^ (2 : ℝ)) 1
      (fun S => (skeleton.poweredSum (law (1 / 2)) 2 S).toReal) () true = 1 / 4 := by
    rw [(hstay (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)).2, Real.rpow_two]
    norm_num
  have hrow : law (1 / 2) () true ^ (2 : ℝ) / ∑ p : Bool, law (1 / 2) () p ^ (2 : ℝ) = 1 / 2 := by
    simp only [law, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Real.rpow_two]
    norm_num
  refine ⟨fun γ hγ => exists_pricedGrammar_charge_output skeleton_productive hγ
      (law_isProperLaw hq0 hq1) (law_isPositiveLaw hq0 hq1) (law_isSubcriticalLaw hq0 hq1),
    fun β hβ => hstay hq0 hq1 hβ, hhalf, hrow, ?_⟩
  rw [hhalf, hrow]
  norm_num

end RigidSelfLoopWitness

open PricedGrammars.BatchCollision in
open Matrix (componentRadius) in
/-- At drawn rows, an order `β ≥ 0` and a start the skeleton is preconditioned at with a finite
powered sum, the escort rows are a proper law. -/
theorem Skeleton.isProperLaw_escortRows_of_isPreconditioned {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hpre : G.IsPreconditioned s) {β : ℝ} (hβ : (0 : ℝ) ≤ β) (hY : G.poweredSum Q β s ≠ ⊤) :
    G.IsProperLaw (G.escortRows Q β) :=
  isProperLaw_escortRows hQ hβ (poweredSum_ne_top_of_isPreconditioned hQ hβ hpre hY)

open PricedGrammars.BatchCollision in
open Matrix (componentRadius) in
/-- At drawn rows, an order `β ≥ 0` and a start the skeleton is preconditioned at with a finite
powered sum, the escort rows are strictly positive. -/
theorem Skeleton.isPositiveLaw_escortRows_of_isPreconditioned {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hpre : G.IsPreconditioned s) {β : ℝ} (hβ : (0 : ℝ) ≤ β) (hY : G.poweredSum Q β s ≠ ⊤) :
    G.IsPositiveLaw (G.escortRows Q β) :=
  isPositiveLaw_escortRows hQ hβ
    (poweredSum_ne_top_of_isPreconditioned hQ hβ hpre hY)

open PricedGrammars.BatchCollision in
open Matrix (componentRadius) in
/-- At drawn rows, an order `β ≥ 0` and a start the skeleton is preconditioned at with a finite
powered sum, the escort rows give a derivation from the start its `β`-th powered likelihood
over the powered sum. -/
theorem Skeleton.prob_escortRows_of_isPreconditioned {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hpre : G.IsPreconditioned s) {β : ℝ} (hβ : (0 : ℝ) ≤ β) (hY : G.poweredSum Q β s ≠ ⊤)
    (τ : G.Derivation s) : PricedGrammars.Skeleton.Derivation.prob (G.escortRows Q β)
    τ = PricedGrammars.Skeleton.Derivation.prob Q τ ^ β / (G.poweredSum Q β s).toReal
        :=
  prob_escortRows hQ hβ (poweredSum_ne_top_of_isPreconditioned hQ hβ hpre hY) τ

open PricedGrammars.BatchCollision in
open Matrix (componentRadius) in
/-- At drawn rows, a start the skeleton is preconditioned at and an order past the discovery
exponent, the mean matrix of the escort rows is the census Jacobian of the powered rows
conjugated by the powered sums. -/
theorem Skeleton.meanMatrix_escortRows_of_discoveryExponent_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {s : V}
    (hpre : G.IsPreconditioned s) {β : ℝ} (hβ : G.discoveryExponent Q s < β) : G.meanMatrix
    (G.escortRows Q β) = ((Matrix.diagonal fun R ↦ (G.poweredSum Q β R).toReal⁻¹) *
    PricedGrammars.Skeleton.censusJacobian G (fun R p ↦ Q R p ^ β) (1 : ℝ) fun S
        ↦ (G.poweredSum
    Q β S).toReal) * Matrix.diagonal fun S ↦ (G.poweredSum Q β S).toReal :=
  meanMatrix_escortRows_eq_diagonal_mul hQ
    (poweredSum_ne_top_of_isPreconditioned hQ
      ((PricedDiscoveryLaw.discoveryExponent_nonneg hQ s).trans hβ.le) hpre
      (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ hβ))

end PricedGrammars
