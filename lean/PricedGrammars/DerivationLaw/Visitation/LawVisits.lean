/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# The one visitation of a proper law, and the additive contract

For proper rows `Q` on a skeleton (rows nonnegative, summing to one at every rule) and a start `s`,
this file names the one visitation of the law the rows define, read at its true value in `[0, ∞]`,
and proves the two facts every visit-weighted sum rests on: uses are visits times the row, and an
additive statistic averages to the visit-weighted total of its row means, whenever a derivation from
`s` finishes with probability one (for a signed statistic, at spectral radius below one).

## Main definitions

* `LawVisitation.finishProb` — the finishing probability `q_s = Σ_τ Q(τ)` over the complete
  derivations from `s`.
* `LawVisitation.visits` — the visitation `v^Q_s(R) = Σ_τ Q(τ)·N_R(τ)`.
* `LawVisitation.uses` — the uses `t^Q_s(p) = Σ_τ Q(τ)·N_p(τ)`.

All three are sums over the complete derivations from `s`, in `[0, ∞]`; an infinite expectation
is kept as `⊤`.

## Main results

* `LawVisitation.uses_eq_visits_mul` — **uses are visits times the row**: at proper rows with
  `finishProb Q s = 1`, `t^Q_s(p) = v^Q_s(R)·Q(p|R)` for every production `p` of every rule `R`,
  in `[0, ∞]`. No finiteness is assumed, and finishing is assumed from `s` only.
* `LawVisitation.visits_eq_tsum_pow` — at proper rows with `finishProb Q s = 1` the visitation
  is the entrywise Neumann series `Σ_k M^k(s, R)` of the mean matrix of the rows, in `[0, ∞]`.
* `LawVisitation.tsum_mul_sum_useCount` — the interchange under any weight on derivations:
  a production-additive quantity with nonnegative scores averages to the score-weighted expected
  production counts. No hypothesis.
* `LawVisitation.tsum_prob_mul_pathStat` — **the additive contract, nonnegative form**: at proper
  rows with `finishProb Q s = 1` and nonnegative scores `f`,
  `Σ_τ Q(τ)·X^f(τ) = Σ_R v^Q_s(R)·⟨f⟩^Q_R` in `[0, ∞]`.
* `LawVisitation.statMean_eq_sum_visits` — **the additive contract, signed form**: at proper rows
  whose mean matrix has spectral radius below one, every real statistic is integrable under the
  derivation law from `s` and its mean is `Σ_R v^Q_s(R)·⟨f⟩^Q_R`, finite.
* `LawVisitation.toReal_visits`, `LawVisitation.visits_ne_top`, `LawVisitation.visits_eq_lintegral`
  — the subcritical reading: under spectral radius below one the visitation is finite, it is the
  lower integral of the node count against the derivation measure, and its real value is
  `Σ_k M_Q^k(s, R)`. That every derivation finishes there is
  `Skeleton.tsum_ofReal_prob_eq_one`, which is `finishProb Q s = 1` unfolded.

## Modeling decisions

* **The law is given by its rows.** `Q` is any proper row assignment: a pricing output, the
  output of a mask, an external law. Nothing here builds, changes or reweights a row; the
  derivation probability `Q(τ)` is the product of the rows along `τ` (`Derivation.prob`).
* **True values, no junk.** `visits`, `uses` and `finishProb` are `ℝ≥0∞`-valued sums over the
  complete derivations from `s`, read through `ENNReal.ofReal` of the (nonnegative) derivation
  probabilities. At a critical or supercritical law they keep their true value, `⊤` included.
  The derivation measure and `Skeleton.statMean` carry junk values off
  subcriticality, so they appear only in the signed form, under spectral radius below one.
* **Finishing from the start only.** The hypothesis of the uses identity and of the nonnegative
  form is `finishProb Q s = 1`. Every rule reached from `s` along productions of positive
  probability then finishes with probability one too (`mass_eq_one_of_production`), which is all the
  proof uses; finishing from rules the law never reaches is not assumed.
* **Statistics.** A statistic is a real score per production, summed along the derivation
  (`Derivation.pathStat`); its row mean is `G.pricedAvg Q R (f R) = Σ_p Q(p|R)·f(p)`.
  The nonnegative form reads the statistic through `ENNReal.ofReal` and is stated for
  nonnegative scores only.
* **Coverage.** Beyond the hypotheses each statement names, nothing is assumed of the skeleton
  or the law: no admissibility, positivity of the
  rows or reachability is assumed.

## Scope

* The uses identity and the nonnegative form assume that a derivation from `s` finishes with
  probability one. This file proves neither when that hypothesis holds nor that it cannot be
  dropped. When it holds is in `LawVisitsFinishing`: at a subcritical law
  (`Skeleton.tsum_ofReal_prob_eq_one`), and at a law of spectral radius at most one at which
  every rule finishes with positive probability
  (`LawVisitation.finishProb_eq_one_of_spectralRadius_le_one`). That the uses identity fails
  without it, at a supercritical law and at a critical law with a zero row entry, is witnessed in
  `LawVisitsFinishingWitness`.
* The signed form assumes spectral radius below one; at a critical law with finishing
  probability one only the nonnegative form is proved, and a signed statistic there is not
  covered.
* This file proves no witness: the values of the visitation, the uses and the finishing
  probability at specific critical and supercritical laws, among them an infinite visitation at
  a critical law that finishes, are computed in `LawVisitsFinishingWitness`
  (`LawVisitsFinishingWitness.lawVisits_finishing_witness`).

## Tags

visitation, expected visits, expected uses, finishing probability, additive statistic,
critical law, Neumann series
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open MeasureTheory

namespace PricedGrammars

namespace LawVisitation

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- At a rule `R` of an offspring law `L` that finishes with probability one, the mean over the
productions of `R` of the sum, over the references, of a function `x ≥ 0` of the referenced rule is
unchanged when `x` is replaced by a `y` that agrees with it at every rule that finishes with
probability one. -/
theorem sum_productionLaw_congr_of_mass_eq_one (L : ProperLaw G) {R : V} (hR : mass L R = 1)
    (x y : V → ℝ≥0∞) (hxy : ∀ T : V, mass L T = 1 → x T = y T) :
    ∑ p : G.Production R, L.productionLaw R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * x T
      = ∑ p : G.Production R, L.productionLaw R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * y T := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : L.productionLaw R p = 0
  · rw [hp, zero_mul, zero_mul]
  refine congrArg _ (Finset.sum_congr rfl fun T _ => ?_)
  by_cases hm : G.mult R p T = 0
  · rw [hm, Nat.cast_zero, zero_mul, zero_mul]
  rw [hxy T (mass_eq_one_of_production L hR p hp hm)]

/-- **The census moment at a rule that finishes with probability one.** -/
theorem derivMoment_eq_of_mass_eq_one (L : ProperLaw G) (k : ℕ) {R : V}
    (hR : mass L R = 1) (S : V) : derivMoment L k R S = (lawMeanMatrix L ^ k) R S := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_apply, derivMoment]
      have hw : ∀ w : G.Derivation R,
          derivMass L w * (derivCensus w 0 S : ℝ≥0∞)
            = derivMass L w * (if R = S then 1 else 0) := by
        intro w
        rw [derivCensus_zero]
        by_cases hRS : R = S
        · subst hRS; simp [single]
        · simp [single, hRS, Ne.symm hRS]
      rw [tsum_congr hw, ENNReal.tsum_mul_right, ← mass, hR, one_mul]
  | succ k ih =>
      rw [derivMoment,
        tsum_weight_step_of_mass_eq_one L (fun T w => (derivCensus w k S : ℝ≥0∞))
          (fun T w => (derivCensus w (k + 1) S : ℝ≥0∞))
          (fun T p ch => derivCensus_node_succ_cast p ch k S) hR,
        sum_productionLaw_congr_of_mass_eq_one L hR
          (fun T => ∑' w : G.Derivation T, derivMass L w * (derivCensus w k S : ℝ≥0∞))
          (fun T => (lawMeanMatrix L ^ k) T S) fun T hT => ih hT,
        sum_productionLaw_mul_sum L, pow_succ' (lawMeanMatrix L) k, Matrix.mul_apply]

/-- **The expected charge collected at depth `k`, at a rule that finishes with probability one.** -/
theorem depthStat_eq_of_mass_eq_one (L : ProperLaw G) (r : ∀ T : V, G.Production T → ℝ≥0∞)
    (k : ℕ) {R : V} (hR : mass L R = 1) :
    depthStat L r k R = ((lawMeanMatrix L ^ k) *ᵥ statRowMean L r) R := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_mulVec, depthStat]
      rw [tsum_derivation
        (fun w => derivMass L w * nodeStat r w 0) (fun T w => derivMass L w)
        (fun p => L.productionLaw R p * r R p)
        (fun p ch => by
          change (L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U),
              derivMass L (ch c.1 c.2)) * r R p = _
          ring)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : L.productionLaw R p = 0
      · rw [hp, zero_mul, zero_mul]
      rw [Finset.prod_congr rfl fun T _ => by
        rw [show (∑' w : G.Derivation T, derivMass L w) = mass L T from rfl]]
      rw [Finset.prod_eq_one fun T _ => by
        by_cases hm : G.mult R p T = 0
        · rw [hm, pow_zero]
        · rw [mass_eq_one_of_production L hR p hp hm, one_pow], mul_one]
  | succ k ih =>
      rw [depthStat,
        tsum_weight_step_of_mass_eq_one L (fun T w => nodeStat r w k)
          (fun T w => nodeStat r w (k + 1))
          (fun T p ch => nodeStat_node_succ r p ch k) hR,
        sum_productionLaw_congr_of_mass_eq_one L hR
          (fun T => ∑' w : G.Derivation T, derivMass L w * nodeStat r w k)
          (fun T => ((lawMeanMatrix L ^ k) *ᵥ statRowMean L r) T) fun T hT => ih hT,
        sum_productionLaw_mul_sum L, pow_succ' (lawMeanMatrix L) k, ← Matrix.mulVec_mulVec,
        mulVec_apply_lawMeanMatrix]

/-- **Expected visits from a start that finishes with probability one**: the entrywise Neumann
series of the mean matrix, in `[0, ∞]`. -/
theorem tsum_weight_derivVisits_of_mass_eq_one (L : ProperLaw G) {s : V}
    (hs : mass L s = 1) (R : V) :
    ∑' w : G.Derivation s, derivMass L w * derivVisits G w R
      = ∑' k : ℕ, (lawMeanMatrix L ^ k) s R := by
  classical
  have h1 : ∀ w : G.Derivation s, derivMass L w * derivVisits G w R
      = ∑' k : ℕ, ∑ S : V,
          derivMass L w * ((derivCensus w k S : ℝ≥0∞) * (Pi.single R 1 : V → ℝ≥0∞) S) := by
    intro w
    rw [derivVisits, derivTotalCensus, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => Finset.mul_sum _ _ _
  rw [tsum_congr h1, ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [DerivationLaw.tsum_finsetSum]
  have h2 : ∀ S : V, ∑' w : G.Derivation s,
      derivMass L w * ((derivCensus w k S : ℝ≥0∞) * (Pi.single R 1 : V → ℝ≥0∞) S)
        = (lawMeanMatrix L ^ k) s S * (Pi.single R 1 : V → ℝ≥0∞) S := by
    intro S
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right, ← derivMoment, derivMoment_eq_of_mass_eq_one L k hs]
  rw [Finset.sum_congr rfl fun S _ => h2 S]
  simp [Pi.single_apply]

/-- **Expected uses of a production from a start that finishes with probability one**: the visits to
its rule times its weight, in `[0, ∞]`. -/
theorem tsum_weight_derivProductionCount_of_mass_eq_one (L : ProperLaw G) {s : V}
    (hs : mass L s = 1) {R : V} (p : G.Production R) :
    ∑' w : G.Derivation s, derivMass L w * derivProductionCount G p w
      = (∑' k : ℕ, (lawMeanMatrix L ^ k) s R) * L.productionLaw R p := by
  have h1 : ∀ w : G.Derivation s, derivMass L w * derivProductionCount G p w
      = ∑' k : ℕ, derivMass L w * nodeStat (productionIndicator G p) w k := by
    intro w
    rw [derivProductionCount, derivTotalStat, ← ENNReal.tsum_mul_left]
  rw [tsum_congr h1, ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [← depthStat, depthStat_eq_of_mass_eq_one L _ k hs, statRowMean_productionIndicator,
    mulVec_single_apply_of_comm]

/-! ### The one visitation of a proper law -/

omit [DecidableEq V] in
/-- **The finishing probability** `q_s` of rows `Q` from a start `s`: the total probability
`Σ_τ Q(τ)` of the complete derivations from `s`, in `[0, ∞]`. -/
noncomputable def finishProb (Q : G.ProdFun) (s : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q)

/-- **The visitation** `v^Q_s(R) = Σ_τ Q(τ)·N_R(τ)`: the expected number of nodes labelled `R`
in a derivation from `s` under rows `Q`, summed over the complete derivations, in `[0, ∞]`. -/
noncomputable def visits (Q : G.ProdFun) (s R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * (τ.visitCount R : ℝ≥0∞)

omit [DecidableEq V] in
/-- **The uses** `t^Q_s(p) = Σ_τ Q(τ)·N_p(τ)`: the expected number of applications of the
production `p` of `R` in a derivation from `s` under rows `Q`, in `[0, ∞]`. -/
noncomputable def uses (Q : G.ProdFun) (s : V) {R : V} (p : G.Production R) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * (τ.useCount ⟨R, p⟩ : ℝ≥0∞)

omit [DecidableEq V] in
/-- The finishing probability is the total weight of the offspring law of the rows, at proper rows
`Q`. -/
theorem finishProb_eq_mass {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    finishProb Q s = mass (G.rowsLaw Q hQ) s :=
  tsum_congr fun τ => (Skeleton.weight_rowsLaw Q hQ τ).symm

/-- The visitation, read against the offspring law of the rows, at proper rows `Q`. -/
theorem visits_eq_tsum_weight {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s R : V) :
    visits Q s R
      = ∑' w : G.Derivation s, derivMass (G.rowsLaw Q hQ) w * derivVisits G w R :=
  tsum_congr fun τ => by
    rw [Skeleton.weight_rowsLaw Q hQ τ, VisitationNeumann.visitCount_cast]

/-- The uses of a production from `s` are the expected number of its applications in a derivation
from `s` under the law of the proper rows `Q`. -/
theorem uses_eq_tsum_weight {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) {R : V}
    (p : G.Production R) :
    uses Q s p
      = ∑' w : G.Derivation s, derivMass (G.rowsLaw Q hQ) w * derivProductionCount G p w :=
  tsum_congr fun τ => by
    rw [Skeleton.weight_rowsLaw Q hQ τ, VisitationNeumann.useCount_cast]

/-- **The visitation is the Neumann series of the mean matrix** when a derivation from `s` finishes
with probability one, in `[0, ∞]`. Here `Q` is proper. -/
theorem visits_eq_tsum_pow {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hfin : finishProb Q s = 1) (R : V) :
    visits Q s R = ∑' k : ℕ, (lawMeanMatrix (G.rowsLaw Q hQ) ^ k) s R := by
  rw [visits_eq_tsum_weight hQ]
  exact tsum_weight_derivVisits_of_mass_eq_one _ ((finishProb_eq_mass hQ s).symm.trans hfin) R

/-- **Uses are visits times the row.** If a derivation from `s` finishes with probability one, the
expected number of applications of a production `p` of `R` is the expected number of `R`-nodes times
`Q(p|R)`, in `[0, ∞]`, with no finiteness assumed. Here `Q` is proper. -/
theorem uses_eq_visits_mul {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hfin : finishProb Q s = 1) {R : V} (p : G.Production R) :
    uses Q s p = visits Q s R * ENNReal.ofReal (Q R p) := by
  rw [uses_eq_tsum_weight hQ, visits_eq_tsum_pow hQ hfin,
    tsum_weight_derivProductionCount_of_mass_eq_one _
      ((finishProb_eq_mass hQ s).symm.trans hfin) p,
    Skeleton.rowsLaw_productionLaw_apply G Q hQ]

/-! ### The additive contract -/

omit [DecidableEq V] in
/-- **The interchange.** Under any weight `ν` on the derivations from `s`, a
production-additive quantity with nonnegative scores `f` averages to the score-weighted total of
`ν`'s expected production counts. No hypothesis. -/
theorem tsum_mul_sum_useCount (s : V) (ν : G.Derivation s → ℝ≥0∞)
    (f : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∑' τ : G.Derivation s, ν τ * ∑ e : Σ T : V, G.Production T, f e.1 e.2 * (τ.useCount e : ℝ≥0∞)
      = ∑ e : Σ T : V, G.Production T,
          f e.1 e.2 * ∑' τ : G.Derivation s, ν τ * (τ.useCount e : ℝ≥0∞) := by
  simp_rw [Finset.mul_sum]
  rw [DerivationLaw.tsum_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun τ => mul_left_comm _ _ _

/-- **The additive contract, nonnegative form.** If a derivation from `s` finishes with
probability one under proper rows `Q`, every statistic with nonnegative scores `f` has mean
`𝔼_Q[X^f_s] = Σ_R v^Q_s(R)·⟨f⟩^Q_R` in `[0, ∞]`, with no finiteness assumed. -/
theorem tsum_prob_mul_pathStat {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hfin : finishProb Q s = 1) {f : G.ProdFun} (hf : ∀ T p, 0 ≤ f T p) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal (τ.pathStat f)
      = ∑ R : V, visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (f R)) := by
  classical
  have hpt : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.pathStat f)
      = ∑ e : Σ T : V, G.Production T, ENNReal.ofReal (f e.1 e.2) * (τ.useCount e : ℝ≥0∞) := by
    intro τ
    rw [Skeleton.pathStat_eq_sum_useCount,
      ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hf e.1 e.2)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hpt]
  rw [tsum_mul_sum_useCount s _ fun T p => ENNReal.ofReal (f T p), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hu : ∀ p : G.Production R,
      ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
        = visits Q s R * ENNReal.ofReal (Q R p) := fun p => uses_eq_visits_mul hQ hfin p
  simp_rw [hu]
  rw [Skeleton.pricedAvg,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ.1 R p) (hf R p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (hQ.1 R p)]
  ring

/-! ### The subcritical reading -/

/-- Under a mean matrix of spectral radius below one the visitation is the lower integral of the
node count against the derivation measure. Here `Q` is proper. -/
theorem visits_eq_lintegral {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    visits Q s R = ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure Q hQ s := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ s
      (isSubcritical_ofAssignment hQ.1 hQ.2 hsub),
    PMF.lintegral_toMeasure, PMF.expect_def]
  exact tsum_congr fun τ => congrArg (· * _) (Skeleton.weight_rowsLaw Q hQ τ).symm

/-- **The subcritical reading.** Under a mean matrix of spectral radius below one the visitation is
finite and is the entrywise Neumann series `Σ_k M_Q^k(s, R)`. Here `Q` is proper. -/
theorem toReal_visits {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s R : V) : (visits Q s R).toReal = ∑' k : ℕ, (G.meanMatrix Q ^ k) s R := by
  rw [visits_eq_lintegral hQ hsub, VisitationNeumann.lintegral_visitCount_eq_ofReal G hQ hsub,
    ENNReal.toReal_ofReal
      (Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s R),
    Matrix.neumannSolve_transpose_single_apply]

/-- Under a mean matrix of spectral radius below one the visitation is finite. Here `Q` is proper.
-/
theorem visits_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s R : V) : visits Q s R ≠ ⊤ := by
  rw [visits_eq_lintegral hQ hsub]
  exact VisitationNeumann.lintegral_visitCount_ne_top G hQ hsub s R

/-- **The additive contract, signed form.** Under proper rows `Q` whose mean matrix has spectral
radius below one, every real statistic `f`, of either sign, is integrable under the derivation law
from `s`, and its mean is `Σ_R v^Q_s(R)·⟨f⟩^Q_R`, finite. -/
theorem statMean_eq_sum_visits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (f : G.ProdFun) :
    Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) ∧
      G.statMean Q hQ f s = ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (f R) := by
  refine ⟨?_, ?_⟩
  · simpa only [pow_one] using (Skeleton.statistic_moment_system hQ hsub f f).1 s 1
  · have hsum : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j := fun i j =>
      Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
    rw [← (Skeleton.hasSum_pow_mulVec_pricedAvg_of_isSubcriticalLaw hQ hsub f s).tsum_eq,
      show (∑' k : ℕ, ((G.meanMatrix Q ^ k) *ᵥ fun S => G.pricedAvg Q S (f S)) s)
        = Matrix.neumannSolve (G.meanMatrix Q) (fun S => G.pricedAvg Q S (f S)) s from rfl,
      Matrix.neumannSolve_eq_sum_visitation _ hsum s]
    exact Finset.sum_congr rfl fun R _ => by rw [toReal_visits hQ hsub]

end LawVisitation

end PricedGrammars
