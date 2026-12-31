/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Entropy.LadderVarentropy
public import PricedGrammars.DerivationLaw.Moments.Covariance
public import PricedGrammars.DerivationLaw.Moments.StatisticMeanSystem
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Census.PressureWallIdentity
import PricedGrammars.DerivationLaw.Collision.PoweredSystemReal
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments

/-!
# The exponential moment of the size of a derivation, and the abscissa it reaches

A derivation drawn from a start under a row assignment `Q` has a size `|τ|`, the number of
productions it applies. This file prices that size exponentially: at every drawn assignment
— the output rows of a priced grammar, or the rows a cut pricing draws on the skeleton —
there is an exponent `t > 0` at which `𝔼[e^{t·|τ|}]` is finite at every rule, every natural power
of every additive per-production statistic is integrable, and the exact supremum of the admissible
exponents is the size decay rate, minus the pressure of the census at grade one.

The bridge is that the derivation law of proper rows and the census the pressure is built from are
two readings of the same weights: the weight the offspring law gives a derivation tree is its
likelihood under the rows, so the stratum sums of the census are the graded strata of the law and
the pressure is the law's graded pressure. That identification and the exact abscissa of a size
gauge are read from `CensusPressure` and `PressureWallIdentity`, with no finiteness assumed on
either side.

## Main results

* `Skeleton.lintegral_exp_nodeCount_eq_mgf` — under a subcritical proper assignment the
  lower integral of `e^{t·|τ|}` against the derivation law is the size gauge of the law of the
  rows at the parameter `e^t`.
* `Skeleton.exists_pos_lintegral_exp_nodeCount_ne_top` — some `t > 0` makes that lower
  integral finite at every rule.
* `Skeleton.integrable_pow_pathStat` — under a subcritical proper assignment every natural power of
  the total of every real production function along a derivation is integrable.
* `Skeleton.isLUB_sizeDecayRate` — **the abscissa**: under a subcritical proper assignment the size
  decay rate is the least upper bound, in `EReal`, of the exponents `t > 0` the exponential moment
  affords.
* `Laps.DecoratedSkeleton.nonempty_derivation_of_isSubcriticalLaw` — for a proper subcritical
  law every rule has a derivation.
* `Skeleton.isSubcritical_rowsLaw`,
  `Skeleton.isProbabilityMeasure_derivationMeasure` — the law of a proper subcritical
  assignment is a subcritical offspring law, and its derivation measure is a probability law.
* `Skeleton.exists_mgf_rowsLaw_ne_top` — the finite exponential moment of the size stated
  at a parameter `e^t` above one rather than at a positive exponent `t`.
* `Skeleton.firstMoment_chargeStat_ne_top`, `Skeleton.secondMoment_chargeStat_ne_top`,
  `Skeleton.crossMoment_chargeStat_ne_top` — the first, second and cross moments of the totals of
  the positive parts of statistics are finite at a proper subcritical assignment.
* `Skeleton.memLp_two_pathStat` — the total of a statistic of either sign is square integrable at a
  proper subcritical assignment.
* `BatchCollision.poweredSum_eq_derivMass` — the powered sum of proper rows is the graded mass of
  the law of those rows: the likelihood of a derivation is the weight the law gives its tree.
* `BatchCollision.poweredStep_poweredSum` — at every nonnegative order the powered sum is a fixed
  point of the powered operator, on a skeleton at proper rows.
* `BatchCollision.poweredStep_poweredSum_of_isDrawnRows` — at a nonnegative order the powered sum at
  drawn rows solves the powered system.
* `BatchCollision.poweredStep_poweredSum_two`, `BatchCollision.poweredStep_poweredSum_three` — the
  powered systems at orders two and three, at a proper law.
* `Skeleton.exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows`,
  `Skeleton.integrable_pow_pathStat_of_isDrawnRows`,
  `Skeleton.isLUB_sizeDecayRate_of_isDrawnRows` — at drawn rows on a skeleton the
  size has an exponential moment, every path statistic has every moment, and the size decay rate is
  the supremum of the exponents with a finite moment.
* `Skeleton.PricedGrammar.isProbabilityMeasure_derivationMeasure` — at a priced
  grammar on a skeleton the derivation law is a probability measure.

## Modeling decisions

* **The moment is a lower integral.** Finiteness is `≠ ⊤` of `∫⁻ e^{t·|τ|}`, so no integrability
  side condition is smuggled in and the statement is meaningful at the junk value of the
  derivation law as well.
* **The abscissa is determined, not bounded.** The supremum is stated as `IsLUB` in `EReal` over the
  image of the admissible exponents, so the degenerate readings are part of the statement: a
  rule whose derivations are finite in number gives `⊤`, and nothing is claimed at the abscissa
  itself.
* **Rows are read, never edited.** The only law formed is the law of the rows of `Q`; the
  identification with the row-reading construction of the moment layer records that on a proper
  assignment the substochastic branch of that construction is never taken.
* **The drawn assignments enter as a disjunction.** The hypothesis of the bundled statement is
  that `Q` is the output of a priced grammar or the rows a cut pricing draws; subcriticality of
  both is proved, and it is the only thing about them that is used.

## Scope

* Nothing is proved at the abscissa itself: whether the exponential moment is finite at the size
  decay rate is not decided here, and cannot be by growth rates alone.
* The integrable powers are those of an additive per-production statistic. No claim is made for a
  statistic that is not a sum along the derivation.
* The abscissa is read at one rule at a time. No uniformity in the rule is claimed, and no rate of
  decay of the strata is extracted beyond the growth rate the pressure already is.
* Productivity of the skeleton is never used: the statements hold at every proper assignment whose
  mean matrix is subcritical, whatever the derivations from a rule look like.
* The powered sum is shown to be a fixed point of the powered operator, not the least one, and no
  convergence of the iteration from zero is claimed.

## Tags

skeleton, derivation size, exponential moment, generating function, pressure, census,
abscissa of convergence, subcritical
-/

@[expose] public section

open MeasureTheory

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace SizeMoment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Two readings of a derivation's applications -/

/-- The total of a statistic over the applications of a derivation is the total the recursion over
the derivation tree accumulates. -/
lemma pathStat_eq_derivStat (f : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.pathStat f = DerivationLaw.derivStat f τ := by
  induction τ with
  | @node R' p ch ih =>
      rw [Skeleton.Derivation.pathStat_node, DerivationLaw.derivStat]
      exact congrArg (fun x : ℝ => f R' p + x) (Finset.sum_congr rfl fun c _ => ih c.1 c.2)

/-! ### The law of proper rows against the row-reading construction -/

/-- On a proper assignment the row-reading construction of the moment layer keeps every row, so
the law it builds is the law of the rows. -/
lemma rowsLaw_eq_lawOf (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    G.rowsLaw Q hQ = ResidualLedger.lawOf G Q :=
  congrArg DerivationLaw.ProperLaw.mk
    (funext fun R => by
      exact (dif_pos (hQ.sum_ofReal R)).symm)

end SizeMoment

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The exponential moment of the size -/

section Derivation

variable [DecidableEq V]

/-- **The exponential moment is the size gauge.** Under a subcritical proper assignment the
lower integral of `e^{t·|τ|}` against the derivation law from a rule is the size gauge of the
law of the rows at the parameter `e^t`. -/
theorem lintegral_exp_nodeCount_eq_mgf (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) (t : ℝ) (R : V) :
    ∫⁻ τ : G.Derivation R,
        ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
        ∂G.derivationMeasure Q hQ R
      = DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal (Real.exp t)) R := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ R
      (DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) h),
    PMF.lintegral_toMeasure]
  simp only [ProgenyAnalytic.ofReal_exp_mul_natCast]
  exact ProgenyAnalytic.expect_pow_nodeCount (G.rowsLaw Q hQ) _ _ R

/-- **A parameter above one the size gauge affords.** Under a subcritical proper assignment
there is `t > 0` at which the size gauge of the law of the rows is finite at every rule. -/
theorem exists_pos_mgf_rowsLaw_ne_top (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) :
    ∃ t : ℝ, 0 < t ∧ ∀ R : V,
      DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal (Real.exp t)) R ≠ ⊤ := by
  obtain ⟨z, hz, hfin⟩ :=
    TiltSupersolution.exists_mgf_ne_top_gt_one_assign Q hQ.1 (fun R => hQ.2 R) h
  refine ⟨Real.log z, Real.log_pos hz, fun R => ?_⟩
  rw [Real.exp_log (zero_lt_one.trans hz), SizeMoment.rowsLaw_eq_lawOf Q hQ]
  exact hfin R

/-- **A finite exponential moment of the size.** Under a subcritical proper assignment there is
`t > 0` with `𝔼[e^{t·|τ|}] < ∞` at every rule. -/
theorem exists_pos_lintegral_exp_nodeCount_ne_top (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) :
    ∃ t : ℝ, 0 < t ∧ ∀ R : V,
      ∫⁻ τ : G.Derivation R,
          ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
          ∂G.derivationMeasure Q hQ R ≠ ⊤ := by
  obtain ⟨t, ht, hfin⟩ := G.exists_pos_mgf_rowsLaw_ne_top Q hQ h
  refine ⟨t, ht, fun R => ?_⟩
  rw [G.lintegral_exp_nodeCount_eq_mgf Q hQ h t R]
  exact hfin R

/-- **Every moment of an additive statistic is finite.** Under a subcritical proper assignment
every natural power of the total of a real production function along a derivation is integrable
against the derivation law from every rule. -/
theorem integrable_pow_pathStat (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) (f : G.ProdFun) (R : V) (j : ℕ) :
    Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j) (G.derivationMeasure Q hQ R) := by
  obtain ⟨z, hz, hfin⟩ :=
    TiltSupersolution.exists_mgf_ne_top_gt_one_assign Q hQ.1 (fun R => hQ.2 R) h
  have hsub := DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) h
  rw [G.derivationMeasure_of_isSubcritical Q hQ R hsub]
  have hmgf : ∀ T : V, DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal z) T ≠ ⊤ := by
    intro T
    rw [SizeMoment.rowsLaw_eq_lawOf Q hQ]
    exact hfin T
  simpa only [SizeMoment.pathStat_eq_derivStat] using
    DerivationLaw.integrable_pow_derivStat (G.rowsLaw Q hQ) hsub hz hmgf f j R

/-- **The abscissa of the exponential moment is the size decay rate.** Under a subcritical proper
assignment the size decay rate from a start is the least upper bound, in `EReal`, of the
exponents `t > 0` at which the exponential moment of the size is finite. -/
theorem isLUB_sizeDecayRate (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (h : G.IsSubcriticalLaw Q)
    (s : V) :
    IsLUB ((fun t : ℝ => (t : EReal)) ''
        {t : ℝ | 0 < t ∧ ∫⁻ τ : G.Derivation s,
            ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
            ∂G.derivationMeasure Q hQ s ≠ ⊤})
      (G.sizeDecayRate Q s) := by
  have hset : {t : ℝ | 0 < t ∧ ∫⁻ τ : G.Derivation s,
        ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
        ∂G.derivationMeasure Q hQ s ≠ ⊤}
      = {t : ℝ | 0 < t ∧
          DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal (Real.exp t)) s ≠ ⊤} :=
    Set.ext fun t => and_congr_right fun _ => by
      rw [G.lintegral_exp_nodeCount_eq_mgf Q hQ h t s]
  obtain ⟨t₀, ht₀, hfin₀⟩ := G.exists_pos_mgf_rowsLaw_ne_top Q hQ h
  rw [hset, G.sizeDecayRate_eq_neg_gradedPressure Q hQ s]
  exact DerivationLaw.isLUB_neg_gradedPressure_one (G.rowsLaw Q hQ) s ⟨t₀, ht₀, hfin₀ s⟩

/-! ### The drawn assignments -/


end Derivation

end Skeleton

/-! ### The offspring law of proper rows, and the moments it affords -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The offspring law of a proper row assignment is subcritical when its mean matrix is. -/
lemma isSubcritical_rowsLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) :=
  DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub

/-- **A finite exponential moment of the size.** At a proper row assignment with a subcritical
mean matrix the size of a derivation has a finite exponential moment at some factor above one. -/
lemma exists_mgf_rowsLaw_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    ∃ z : ℝ, 1 < z ∧ ∀ T : V,
      DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal z) T ≠ ⊤ := by
  obtain ⟨z, hz, hmgf⟩ :=
    TiltSupersolution.exists_mgf_ne_top_gt_one_assign Q hQ.1 (fun R => hQ.2 R) hsub
  exact ⟨z, hz, fun T => by rw [SizeMoment.rowsLaw_eq_lawOf Q hQ]; exact hmgf T⟩

/-- **The second moment of the total of the positive part of a statistic is finite.** Here `Q` is
proper and subcritical. -/
lemma secondMoment_chargeStat_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (g : G.ProdFun) (R : V) :
    DerivationLaw.secondMoment (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g) R
      ≠ ⊤ := by
  obtain ⟨z, hz, hmgf⟩ := exists_mgf_rowsLaw_ne_top hQ hsub
  rw [← ChargeStatistic.expect_sq_derivAccum (G.rowsLaw Q hQ) (isSubcritical_rowsLaw hQ hsub) _ R]
  exact ProgenyMoments.expect_pow_derivAccum_ne_top (G.rowsLaw Q hQ)
    (isSubcritical_rowsLaw hQ hsub) hz hmgf (fun _ _ => ENNReal.ofReal_ne_top) 2 R

/-- **The mean of the total of the positive part of a statistic is finite.** Here `Q` is proper and
subcritical. -/
lemma firstMoment_chargeStat_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (g : G.ProdFun) (R : V) :
    DerivationLaw.firstMoment (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g) R
      ≠ ⊤ := by
  obtain ⟨z, hz, hmgf⟩ := exists_mgf_rowsLaw_ne_top hQ hsub
  rw [← AccumulatedRewardMoments.expect_derivAccum (L := G.rowsLaw Q hQ)
    (hsub := isSubcritical_rowsLaw hQ hsub) (DerivationLaw.chargeStat g) R]
  have h := ProgenyMoments.expect_pow_derivAccum_ne_top (G.rowsLaw Q hQ)
    (isSubcritical_rowsLaw hQ hsub) hz hmgf
    (r := DerivationLaw.chargeStat g) (fun _ _ => ENNReal.ofReal_ne_top) 1 R
  simpa using h

/-- **The cross moment of the totals of the positive parts of two statistics is finite.** Here `Q`
is proper and subcritical. -/
lemma crossMoment_chargeStat_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (g g' : G.ProdFun) (R : V) :
    DerivationLaw.crossMoment (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g)
        (DerivationLaw.chargeStat g') R ≠ ⊤ :=
  DerivationLaw.crossMoment_ne_top_of_secondMoment _ _ _
    (secondMoment_chargeStat_ne_top hQ hsub g R) (secondMoment_chargeStat_ne_top hQ hsub g' R)

/-- **The total of a statistic is square integrable.** Here `Q` is proper and subcritical. -/
lemma memLp_two_pathStat {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (f : G.ProdFun) (R : V) :
    MemLp (fun τ : G.Derivation R => τ.pathStat f) 2 (G.derivationMeasure Q hQ R) :=
  (memLp_two_iff_integrable_sq
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable).2
    (G.integrable_pow_pathStat Q hQ hsub f R 2)

/-- The derivation law of a proper subcritical row assignment is a probability law. -/
lemma isProbabilityMeasure_derivationMeasure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R : V) :
    IsProbabilityMeasure (G.derivationMeasure Q hQ R) := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ R (isSubcritical_rowsLaw hQ hsub)]
  infer_instance

/-! ### The size decay rate at a priced law -/

/-- **The size decay rate of a priced law is strictly positive.** Some parameter above one keeps the
exponential moment of the derivation size finite, and the decay rate is the least upper bound of the
admissible parameters' logarithms
(`Skeleton.exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows`,
`Skeleton.isLUB_sizeDecayRate_of_isDrawnRows`). -/
theorem sizeDecayRate_pos_of_isDrawnRows {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    0 < G.sizeDecayRate Q s := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  obtain ⟨t, ht, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQp hsub
  have hmem : ((t : ℝ) : EReal) ≤ G.sizeDecayRate Q s :=
    (G.isLUB_sizeDecayRate Q hQp hsub s).1 ⟨t, ⟨ht, hfin s⟩, rfl⟩
  exact lt_of_lt_of_le (by exact_mod_cast ht) hmem

/-- **The pressure at grade one is strictly negative** at a priced law. -/
theorem pressure_one_neg_of_isDrawnRows {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    G.pressure Q s 1 < 0 := by
  have h := sizeDecayRate_pos_of_isDrawnRows hQ s
  rw [G.sizeDecayRate_eq Q s, show (0 : EReal) = -0 from neg_zero.symm,
    EReal.neg_lt_neg_iff] at h
  exact h

end Skeleton

/-! ### Powered sums as graded masses -/

namespace BatchCollision

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The powered sum is the graded mass of the law of the rows.** The weight the offspring law
of proper rows gives a derivation tree is the likelihood of that derivation, so the sum of the
`k`-th powers of the likelihoods is the `k`-power mass of the law. -/
theorem poweredSum_eq_derivMass (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (k : ℝ) (s : V) :
    G.poweredSum Q k s = GradedMass.derivMass (G.rowsLaw Q hQp) k s :=
  tsum_congr fun τ => by rw [Skeleton.weight_rowsLaw Q hQp τ]

/-- **The powered sum is a fixed point of the powered operator.** At every nonnegative order, on a
skeleton and at proper rows, applying the powered operator to the powered sum returns the powered
sum: condition on the production at the root and multiply the powered sums of the subderivations. -/
theorem poweredStep_poweredSum (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    {k : ℝ} (hk : 0 ≤ k) : G.poweredStep Q k (G.poweredSum Q k) = G.poweredSum Q k := by
  funext R
  rw [G.poweredStep_apply Q k _, poweredSum_eq_derivMass Q hQp k R,
    DerivationLaw.derivMass_rpow (G.rowsLaw Q hQp) hk]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Skeleton.rowsLaw_productionLaw_apply G Q hQp]
    exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (Q R p) ^ k * x)
      (Finset.prod_congr rfl fun S _ => by rw [poweredSum_eq_derivMass Q hQp k S])

open PricedGrammars.DerivationLaw in
open Skeleton in
/-- **No derivation is null** under the offspring law of priced rows. -/
theorem weight_rowsLaw_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) {R : V} (w : G.Derivation R) :
    PricedGrammars.DerivationLaw.derivMass (G.rowsLaw Q hQp) w ≠ (0 : ENNReal) := by
  rw [SizeMoment.rowsLaw_eq_lawOf Q hQp]
  exact DerivationLaw.forall_weight_ne_zero_of_pos G Q
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hQp.2 w

open PricedGrammars.DerivationLaw in
open Skeleton in
/-- **The critical order of the rows is the critical order of their offspring law**: the two infima
are taken over the same set of orders. Here `Q` is proper. -/
theorem criticalOrder_eq_criticalOrder_rowsLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (R : V) :
    G.criticalOrder Q R = PricedGrammars.DerivationLaw.criticalOrder (G.rowsLaw Q hQp) R :=
    by
  have hset : {k : ℝ | G.poweredSum Q k R ≠ ⊤}
      = {β : ℝ | GradedMass.derivMass (G.rowsLaw Q hQp) β R ≠ ⊤} :=
    Set.ext fun k => by
      change G.poweredSum Q k R ≠ ⊤ ↔ GradedMass.derivMass (G.rowsLaw Q hQp) k R ≠ ⊤
      rw [poweredSum_eq_derivMass Q hQp k R]
  rw [Skeleton.criticalOrder_eq, hset]
  rfl

open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw in
/-- **The powered sum is the graded mass of the offspring law of the rows.** Here `Q` is proper. -/
theorem poweredSum_eq_derivMass_lawOf {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (k : ℝ)
    (s : V) : G.poweredSum Q k s = PricedGrammars.GradedMass.derivMass
    (PricedGrammars.ResidualLedger.lawOf G Q) k s := by
  rw [poweredSum_eq_derivMass Q hQp k s, SizeMoment.rowsLaw_eq_lawOf Q hQp]

open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw in
/-- **The far end of the ladder is the min-entropy diversity of the offspring law.** Here `Q` is
proper. -/
theorem maxDiversity_eq_minEntropyDiversity {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (R : V) :
    G.maxDiversity Q R = PricedGrammars.DerivationLaw.minEntropyDiversity
    (PricedGrammars.ResidualLedger.lawOf G Q) R := by
  rw [G.maxDiversity_eq Q R, minEntropyDiversity, MostProbableDerivation.maxMass]
  refine congrArg (·⁻¹) (iSup_congr fun τ => ?_)
  rw [← Skeleton.weight_rowsLaw Q hQp τ, SizeMoment.rowsLaw_eq_lawOf Q hQp]

open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw in
/-- **The code length is minus the log-probability score.** Here `Q` is proper. -/
theorem codeLength_eq_neg_logMass {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q) {R : V}
    (τ : G.Derivation R) : PricedGrammars.Skeleton.Derivation.codeLength Q τ =
    -PricedGrammars.LadderVarentropy.logMass
    (PricedGrammars.ResidualLedger.lawOf G Q) τ := by
  rw [Skeleton.Derivation.codeLength_eq, LadderVarentropy.logMass,
    ← SizeMoment.rowsLaw_eq_lawOf Q hQp, Skeleton.weight_rowsLaw Q hQp τ,
    ENNReal.toReal_ofReal (Skeleton.Derivation.prob_nonneg hQp.1 τ)]

open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw in
/-- **The code length, as a statistic, is minus the log-probability score.** Here `Q` is proper. -/
theorem codeLength_eq_neg_logMass_fun {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (R : V) :
    (fun τ : G.Derivation R ↦
      PricedGrammars.Skeleton.Derivation.codeLength Q τ) =
    -PricedGrammars.LadderVarentropy.logMass
    (PricedGrammars.ResidualLedger.lawOf G Q) :=
  funext fun τ => codeLength_eq_neg_logMass hQp τ

open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
open LadderVarentropy in
/-- **The derivations from `R` all carry the same probability exactly when they all carry the same
weight.** Here `Q` is proper. -/
theorem forall_prob_eq_iff {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (R : V) : (∀ (τ τ' : G.Derivation R),
    PricedGrammars.Skeleton.Derivation.prob Q τ =
    PricedGrammars.Skeleton.Derivation.prob Q τ') ↔ ∀ (τ τ' : G.Derivation R),
    PricedGrammars.DerivationLaw.derivMass (PricedGrammars.ResidualLedger.lawOf
    G Q) τ = PricedGrammars.DerivationLaw.derivMass
    (PricedGrammars.ResidualLedger.lawOf G Q) τ' := by
  have hw : ∀ τ : G.Derivation R,
      DerivationLaw.derivMass (ResidualLedger.lawOf G Q) τ = ENNReal.ofReal (τ.prob Q) := by
    intro τ
    rw [← SizeMoment.rowsLaw_eq_lawOf Q hQp, Skeleton.weight_rowsLaw Q hQp τ]
  constructor
  · intro h τ τ'
    rw [hw τ, hw τ', h τ τ']
  · intro h τ τ'
    have := h τ τ'
    rw [hw τ, hw τ'] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (Derivation.prob_nonneg hQp.1 τ)
      (Derivation.prob_nonneg hQp.1 τ')).1 this

end BatchCollision

open Filter ExpGrowth MeasureTheory in
open PricedGrammars.DerivationLaw in
open Condensation in
/-- **The exponential moment of the size as a sum over derivations.** Here `Q` is proper and
subcritical. -/
theorem RigidDiscoveryExponent.lintegral_exp_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (t : ℝ) : ∫⁻ (τ : G.Derivation s), ENNReal.ofReal
    (Real.exp (t * (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ)))
    ∂G.derivationMeasure Q hQp s = ∑' (τ : G.Derivation s), ENNReal.ofReal (Real.exp (t *
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ))) * ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob Q τ) := by
  rw [lintegral_countable' (μ := G.derivationMeasure Q hQp s)]
  exact tsum_congr fun τ => by
    rw [RootConditioning.derivationMeasure_singleton G hQp hsub τ]

open Filter Set in
open scoped Topology in
/-- **The derivation probabilities of proper subcritical rows sum to one.** -/
theorem Skeleton.tsum_ofReal_prob_eq_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (R : V) : ∑' (τ : G.Derivation R),
    ENNReal.ofReal (PricedGrammars.Skeleton.Derivation.prob P τ) = (1 : ENNReal) :=
    by
  have := isProbabilityMeasure_derivationMeasure hPp hPs R
  calc ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob P)
      = ∫⁻ _, 1 ∂G.derivationMeasure P hPp R := by
        rw [lintegral_countable']
        exact tsum_congr fun τ => by
            rw [one_mul, RootConditioning.derivationMeasure_singleton G hPp hPs]
    _ = 1 := by rw [lintegral_one, measure_univ]

section

open PricedGrammars.Skeleton Filter Set
open scoped Topology
variable {V : Type*} [Fintype V] {G : Skeleton V}
variable [DecidableEq V]

omit [DecidableEq V] in
/-- **Some derivation has positive probability** from every rule whose finite derivations have
nonzero mass, at a proper law. -/
theorem Skeleton.exists_prob_pos_of_mass_ne_zero {P : G.ProdFun} (hPp : G.IsProperLaw P) {R : V}
    (h : DerivationLaw.mass (G.rowsLaw P hPp) R ≠ 0) : ∃ τ : G.Derivation R, 0 < τ.prob P := by
  by_contra h0
  simp only [not_exists, not_lt] at h0
  refine h ((tsum_congr fun τ => ?_).trans tsum_zero)
  exact (weight_rowsLaw P hPp τ).trans (ENNReal.ofReal_of_nonpos (h0 τ))

/-- **Some derivation has positive probability** under proper subcritical rows. -/
theorem Skeleton.exists_prob_pos {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (R : V) : ∃ τ : G.Derivation R, 0 < τ.prob P := by
  refine exists_prob_pos_of_mass_ne_zero hPp fun h => zero_ne_one (h.symm.trans ?_)
  exact (tsum_congr fun τ => weight_rowsLaw P hPp τ).trans (tsum_ofReal_prob_eq_one hPp hPs R)

open PricedGrammars.Condensation in
/-- For a proper subcritical law every rule has a derivation. -/
theorem Laps.DecoratedSkeleton.nonempty_derivation_of_isSubcriticalLaw {V : Type} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (S : V) : Nonempty (G.Derivation S) :=
    by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := tsum_ofReal_prob_eq_one hPp hPsub S
  rw [tsum_empty] at h1
  exact zero_ne_one h1

open Matrix PricedGrammars.BatchCollision in
/-- **A finite exponential moment of the size at drawn rows.** There is `t > 0` with
`𝔼[e^{t·|τ|}] < ∞` for a derivation `τ` from every rule, `|τ|` its size. Here the rows `Q` are drawn
and proper. -/
theorem Skeleton.exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) : ∃ t, (0 : ℝ) < t ∧ ∀ (R : V), ∫⁻ (τ : G.Derivation R), ENNReal.ofReal
    (Real.exp (t * (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ))) ∂G.derivationMeasure
    Q hQp R ≠ ⊤ :=
  G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)

open Matrix PricedGrammars.BatchCollision in
/-- **Every moment of an additive statistic is finite at drawn rows.** Every natural power of the
total of a real production function along a derivation is integrable against the derivation law from
every rule. Here the rows `Q` are drawn and proper. -/
theorem Skeleton.integrable_pow_pathStat_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (f : G.ProdFun) (R : V) (j : ℕ) : MeasureTheory.Integrable (fun τ
        ↦ PricedGrammars.Skeleton.Derivation.pathStat
    f τ ^ j) (G.derivationMeasure Q hQp R) :=
  G.integrable_pow_pathStat Q hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) f R j

section

open Matrix PricedGrammars.BatchCollision
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The abscissa at drawn rows.** The size decay rate from a start `s` is the least upper bound,
in `EReal`, of the exponents `t > 0` at which `𝔼[e^{t·|τ|}]` is finite for a derivation `τ` from
`s`. Here the rows `Q` are drawn and proper. -/
theorem Skeleton.isLUB_sizeDecayRate_of_isDrawnRows {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    IsLUB ((fun t : ℝ => (t : EReal)) ''
        {t : ℝ | 0 < t ∧ ∫⁻ τ : G.Derivation s,
            ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
            ∂G.derivationMeasure Q hQp s ≠ ⊤})
      (G.sizeDecayRate Q s) :=
  G.isLUB_sizeDecayRate Q hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s

/-- At a priced grammar on a skeleton, the derivation law from every rule is a
probability measure. -/
theorem Skeleton.PricedGrammar.isProbabilityMeasure_derivationMeasure {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) (R : V) : MeasureTheory.IsProbabilityMeasure (P.derivationMeasure R) :=
  Skeleton.isProbabilityMeasure_derivationMeasure P.output_isProperLaw
    (P.isSubcriticalLaw_output) R

open Matrix (componentRadius) in
/-- At drawn rows and a nonnegative order the powered sum solves the powered system. -/
theorem BatchCollision.poweredStep_poweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ} (hk : (0 : ℝ) ≤ k) :
    G.poweredStep Q k (G.poweredSum Q k) = G.poweredSum Q k :=
  poweredStep_poweredSum Q (Skeleton.isProperLaw_of_isDrawnRows hQ) hk

open Matrix (componentRadius) in
/-- At a proper law the order-two powered sum (the collision probability) solves the powered
system. -/
theorem BatchCollision.poweredStep_poweredSum_two {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) : G.poweredStep Q (2 : ℝ) (G.poweredSum Q (2 : ℝ)) = G.poweredSum Q (2 :
    ℝ) :=
  poweredStep_poweredSum Q hQp (by norm_num)

open Matrix (componentRadius) in
/-- At a proper law the order-three powered sum solves the powered system. -/
theorem BatchCollision.poweredStep_poweredSum_three {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) : G.poweredStep Q (3 : ℝ) (G.poweredSum Q (3 : ℝ)) = G.poweredSum Q (3 :
    ℝ) :=
  poweredStep_poweredSum Q hQp (by norm_num)

end

end

end PricedGrammars
