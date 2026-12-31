/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The closest pricing under count conditions

Count conditions are finitely many linear inequalities `Σ_p a_i(p)·t^m_s(p) ≤ a_{i,0}` on the
expected uses `t^m_s` of a share vector. Against a base law `P⁰` (the drawn rows of a share vector
at a positive charge, on either arm) the relative entropy of the law at `(γ, m)` is the count
function of `P⁰` at `t^m_s`, proved in another module
(`Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence`). This file proves that the laws meeting
the conditions do not depend on the charge or the arm, and that among the share vectors meeting the
conditions exactly one minimises the relative entropy to the base law; its law is also the closest
among all laws on derivations whose expected uses meet the conditions.

## Main results

* `Skeleton.image_shareLaw_eq_image_rowsMeasure` — at an admissible charge, on either arm, the
  laws of the share vectors whose expected uses satisfy a condition are the laws of the proper,
  strictly positive, subcritical rows whose expected uses satisfy it;
* `Skeleton.continuousOn_countDivergence`, `Skeleton.countDivergence_eq_sum_mul_log` —
  at strictly positive rows the count function is continuous on the nonnegative vectors (entropy
  form);
* `Skeleton.exists_mul_sum_drawnUses_le` — at an admissible grammar and a base law at a
  positive charge, the expected size of a share vector is controlled by its count function;
* `Skeleton.drawnUses_countSystemShares`,
  `Skeleton.eq_countSystemShares_of_drawnUses_eq` — every strictly positive flow from `s`
  is the expected uses of exactly one share vector, the share map at counts;
* `Skeleton.exists_isMinOn_countDivergence`, `Skeleton.pos_of_isMinOn_countDivergence`,
  `Skeleton.eq_of_isMinOn_countDivergence` — the count function attains its minimum over the
  closure of the strictly positive flows meeting the conditions (when one exists), every minimiser
  is strictly positive, and it is the only point of the closure with that value;
* `Skeleton.tendsto_slope_countDivergence_atBot` — at a point of the closure with a zero the count
  function falls with slope `−∞` along every segment into the set;
* `Skeleton.image_shareLaw_meetsCountConditions_eq` — the laws meeting the conditions are the same
  at every admissible charge and arm (the relative entropy is the count function of the expected
  uses, `Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence`, and the count function is convex,
  `Skeleton.convexOn_countDivergence`, both in
  `PricedGrammars.Estimation.CountDivergenceProjection`);
* `Skeleton.countConditions_strictConvexOn` — strict convexity on the strictly positive flows;
* `Skeleton.strictConvexOn_countDivergence_of_isAnchored` — at strictly positive rows, on every
  skeleton and at every root mass, strict convexity on the flows anchored at the root mass, whose
  entries may vanish (a convex set, `Skeleton.convex_setOf_conservesFlow_isAnchored`); two such
  flows whose rows agree wherever both have mass are equal
  (`Skeleton.eq_of_isAnchored_of_countRows_eq_of_ruleMass_pos`);
* `Skeleton.countConditions_closest_theory` — existence and uniqueness of the closest share
  vector, positivity and flow of its expected uses, minimality over the closure, the share map at
  counts, and the re-chart at every other admissible charge and arm;
* `Skeleton.hasFiniteMeanSize_of_discreteRelEntropy_shareLaw_ne_top`,
  `Skeleton.discreteRelEntropy_shareLaw_le_and_eq_of_usesMeetCountConditions` — every
  probability law on `Der(s)` at finite divergence from the base law has finite expected size, and
  among the probability laws whose expected uses meet the conditions the law of the closest share
  vector is the unique closest one.

## Modeling decisions

* A base law is unpacked as the drawn rows `drawnChart cutb γb mb` of a share vector `mb` at a
  charge `γb` positive on every production, on either arm; with admissibility at `γ` the grammar
  clauses of admissibility hold at `γb` too
  (`Skeleton.IsAdmissibleGrammar.of_isPositiveCharge`, module `AdmissibleGrammar`).
* Relative entropy is `InformationTheory.discreteRelEntropy` in `[0, ∞]`; the count function
  `𝒦_{P⁰}` is real. The closest share vector is found through the count function: its expected uses
  minimise `𝒦_{P⁰}` over the closure, in the product topology, of the strictly positive flows from
  `s` meeting the conditions.
* "Does not depend on the charge" is the equality of the sets of laws (images of the share vectors
  meeting the conditions) at any two admissible charges and arms.

## Scope

The results on share vectors need an admissible grammar at the charge `γ` and a base law at a
positive charge; those on anchored flows need neither. The closest share vector exists only when
some share vector meets the conditions; when none does, see
`PricedGrammars.Estimation.CountConditionsRefusal`. The comparison with arbitrary laws covers only
probability laws whose expected uses are finite and meet the conditions. Nothing is claimed about
closed share vectors with zero entries, and no algorithm for the closest share vector is given.

## Tags

count conditions, relative entropy, closest pricing, I-projection, flow
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-! ### The laws meeting count conditions do not depend on the charge -/

/-- **The priced laws meeting a condition on their expected uses**, at an admissible charge and on
either arm, are the laws of the proper, strictly positive, subcritical rows whose expected uses
`v^Q_s(R)·Q(p|R)` meet it, with `v^Q_s` the tree-law visitation of the rows `Q` from `s`. -/
theorem image_shareLaw_eq_image_rowsMeasure {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (C : G.ProdFun → Prop) :
    (fun m => G.shareLaw cut γ m s) '' {m | G.IsShareVector m ∧ C (G.drawnUses cut γ m s)} =
      (fun Q => G.rowsMeasure Q s) ''
        {Q | (G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q) ∧
          C (fun R p => G.treeLawVisitation Q s R * Q R p)} := by
  have hfun : (fun m => G.shareLaw cut γ m s) =
      (fun Q => G.rowsMeasure Q s) ∘ G.drawnChart cut γ := rfl
  have hset : {m | G.IsShareVector m ∧ C (G.drawnUses cut γ m s)} =
      {m | G.IsShareVector m} ∩
        G.drawnChart cut γ ⁻¹' {Q | C (fun R p => G.treeLawVisitation Q s R * Q R p)} := rfl
  rw [hfun, Set.image_comp, hset, Set.image_inter_preimage, (bijOn_drawnChart hadm cut).image_eq]
  rfl

/-- **The laws meeting count conditions do not depend on the charge or the arm**: at two admissible
charges `γ`, `γ'` (with start `s`) and arms `cut`, `cut'`, the set of laws of the share vectors
whose expected uses meet a list of count conditions is the same. -/
theorem image_shareLaw_meetsCountConditions_eq (G : Skeleton V) (s : V) {γ γ' : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hadm' : G.IsAdmissibleGrammar s γ') (cut cut' : Bool)
    (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    (fun m => G.shareLaw cut γ m s) ''
        {m : G.ProdFun | G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut γ m s)} =
      (fun m => G.shareLaw cut' γ' m s) ''
        {m : G.ProdFun | G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut' γ' m s)} := by
  rw [image_shareLaw_eq_image_rowsMeasure hadm cut, image_shareLaw_eq_image_rowsMeasure hadm' cut']

/-- **Strict convexity of the count function of a base law.** At an admissible grammar with start
`s` and the base law priced at a positive charge `γb` and a share vector `mb` on either arm, the
count function `𝒦_{P⁰}` of the base law is strictly convex on the vectors strictly positive at every
production that conserve flow with root mass `𝟙_s`. -/
theorem countConditions_strictConvexOn (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) :
    StrictConvexOn ℝ
      {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1)}
      (G.countDivergence (G.drawnChart cutb γb mb)) :=
  strictConvexOn_countDivergence hadm
    (drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb).2.1

/-! ### Continuity and growth of the count function -/

omit [DecidableEq V] in
/-- **The count function in entropy form.** At rows `P` strictly positive on every production and a
nonnegative vector `N`, the count function is
`𝒦_P(N) = Σ_R (Σ_p (N(p)·ln N(p) − N(p)·ln P(p|R)) − N(R)·ln N(R))`. -/
theorem countDivergence_eq_sum_mul_log {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    {N : G.ProdFun} (hN : ∀ R (p : G.Production R), 0 ≤ N R p) :
    G.countDivergence P N = ∑ R, (∑ p : G.Production R,
      (N R p * Real.log (N R p) - N R p * Real.log (P R p)) -
        G.ruleMass N R * Real.log (G.ruleMass N R)) := by
  rw [countDivergence_eq]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hmass : G.ruleMass N R * Real.log (G.ruleMass N R) =
      ∑ p : G.Production R, N R p * Real.log (G.ruleMass N R) := by
    rw [← Finset.sum_mul, ← ruleMass_apply]
  rw [hmass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases (hN R p).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hmpos : 0 < G.ruleMass N R := by
      rw [ruleMass_apply]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun q _ => hN R q) (Finset.mem_univ p))
    rw [Real.log_div hpos.ne' (mul_pos hmpos (hP R p)).ne',
      Real.log_mul hmpos.ne' (hP R p).ne']
    ring

omit [DecidableEq V] in
/-- **The count function is continuous** on the nonnegative vectors, at strictly positive
rows. -/
theorem continuousOn_countDivergence {P : G.ProdFun} (hP : G.IsPositiveLaw P) :
    ContinuousOn (G.countDivergence P) {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} := by
  have hc : Continuous fun N : G.ProdFun => ∑ R, (∑ p : G.Production R,
      (N R p * Real.log (N R p) - N R p * Real.log (P R p)) -
        G.ruleMass N R * Real.log (G.ruleMass N R)) := by
    have hev : ∀ R (p : G.Production R), Continuous fun N : G.ProdFun => N R p := fun R p =>
      (continuous_apply p).comp (continuous_apply R)
    have hmass : ∀ R, Continuous fun N : G.ProdFun => G.ruleMass N R := fun R => by
      simp only [ruleMass_apply]
      exact continuous_finsetSum _ fun p _ => hev R p
    refine continuous_finsetSum _ fun R _ => ?_
    refine Continuous.sub (continuous_finsetSum _ fun p _ => ?_) ?_
    · exact (Real.continuous_mul_log.comp (hev R p)).sub ((hev R p).mul continuous_const)
    · exact Real.continuous_mul_log.comp (hmass R)
  refine hc.continuousOn.congr fun N hN => ?_
  exact countDivergence_eq_sum_mul_log hP hN

/-- The count function of strictly positive proper rows at the expected uses of a share vector is
nonnegative, at an admissible grammar and on either arm. -/
theorem countDivergence_drawnUses_nonneg {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) :
    0 ≤ G.countDivergence P (G.drawnUses cut γ m s) := by
  obtain ⟨hQ, -, -⟩ := drawnChart_safe hadm cut hm
  change 0 ≤ G.countDivergence P
    (fun R p => G.treeLawVisitation (G.drawnChart cut γ m) s R * G.drawnChart cut γ m R p)
  rw [countDivergence_lawUses_eq hQ P (treeLawVisitation_nonneg hQ.1 s)]
  exact Finset.sum_nonneg fun R _ => mul_nonneg (treeLawVisitation_nonneg hQ.1 s R)
    (DivergenceRigidity.rowKL_nonneg hQ hP hPpos R)

/-- **The count function controls the expected size.** At an admissible grammar with start `s` and a
base law priced at a positive charge and a share vector on either arm, there are `t > 0` and `C`
with `t·Σ_p t^m_s(p) ≤ 𝒦_{P⁰}(t^m_s) + C` for every share vector `m`, on either arm, with `𝒦_{P⁰}`
the count function of the base law and `t^m_s` the expected uses of `m`. -/
theorem exists_mul_sum_drawnUses_le {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut cutb : Bool) {γb mb : G.ProdFun} (hγb : G.IsPositiveCharge γb)
    (hmb : G.IsShareVector mb) :
    ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, ∀ m : G.ProdFun, G.IsShareVector m →
      t * ∑ R, ∑ p : G.Production R, G.drawnUses cut γ m s R p ≤
        G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ m s) + C := by
  have hadmb := hadm.of_isPositiveCharge hγb
  obtain ⟨hP, hPpos, hPsub⟩ := drawnChart_safe hadmb cutb hmb
  set Pb := G.drawnChart cutb γb mb with hPbdef
  obtain ⟨t, ht, hmom⟩ := exists_pos_lintegral_exp_nodeCount_ne_top Pb hP hPsub
  set ν := G.derivationMeasure Pb hP s with hνdef
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  set Z := ∫⁻ τ, ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ))) ∂ν
    with hZdef
  refine ⟨t, ht, Z.toReal, fun m hm => ?_⟩
  set μ := G.shareLaw cut γ m s with hμdef
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  have hKL : InformationTheory.discreteRelEntropy μ ν =
      ENNReal.ofReal (G.countDivergence Pb (G.drawnUses cut γ m s)) := by
    rw [hνdef, ← G.shareLaw_of_isProperLaw cutb γb mb s hP]
    exact discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hm hγb hmb
  have hD := countDivergence_drawnUses_nonneg hadm cut hm (s := s) hP hPpos
  -- the summed variational bound
  have hgibbs : ∑' τ, (ENNReal.ofReal ((μ {τ}).toReal * (t * DerivationLaw.nodeCount τ)) +
      ENNReal.ofReal (ν {τ}).toReal) ≤
      ∑' τ, (InformationTheory.klTerm (μ {τ}).toReal (ν {τ}).toReal +
        ENNReal.ofReal ((ν {τ}).toReal * Real.exp (t * DerivationLaw.nodeCount τ))) :=
    ENNReal.tsum_le_tsum fun τ => InformationTheory.klTerm_gibbs_of_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (mul_nonneg ht.le (Nat.cast_nonneg _))
  rw [ENNReal.tsum_add, ENNReal.tsum_add] at hgibbs
  have h1 : ∑' τ, ENNReal.ofReal (ν {τ}).toReal = 1 := by
    simp only [ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ProbabilityTheory.Occupancy.tsum_measure_singleton ν
  have h2 : ∑' τ, ENNReal.ofReal ((ν {τ}).toReal * Real.exp (t * DerivationLaw.nodeCount τ))
      = Z := by
    rw [hZdef, lintegral_countable']
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top ν _),
      mul_comm]
  have h3 : ∑' τ, ENNReal.ofReal ((μ {τ}).toReal * (t * DerivationLaw.nodeCount τ)) =
      ENNReal.ofReal (t * ∑ R, ∑ p : G.Production R, G.drawnUses cut γ m s R p) := by
    have hsize : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (∑ R, ∑ p : G.Production R, G.drawnUses cut γ m s R p) := by
      rw [lintegral_nodeCount_eq_sum_lintegral_useCount, Fintype.sum_sigma]
      simp only [hμdef, lintegral_useCount_shareLaw hadm cut hm]
      rw [ENNReal.ofReal_sum_of_nonneg fun R _ => Finset.sum_nonneg fun p _ =>
        (drawnUses_pos hadm cut hm R p).le]
      exact Finset.sum_congr rfl fun R _ => (ENNReal.ofReal_sum_of_nonneg fun p _ =>
        (drawnUses_pos hadm cut hm R p).le).symm
    rw [ENNReal.ofReal_mul ht.le, ← hsize, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_countable']
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, mul_comm]
  rw [h1, h2, h3, ← InformationTheory.discDiv, ← InformationTheory.discreteRelEntropy_eq, hKL]
    at hgibbs
  have hZ : Z ≠ ⊤ := by
    rw [hZdef, hνdef]; exact hmom s
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hZ⟩) hgibbs
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hZ, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal (mul_nonneg ht.le (Finset.sum_nonneg fun R _ => Finset.sum_nonneg
      fun p _ => (drawnUses_pos hadm cut hm R p).le)), ENNReal.toReal_one] at hle
  linarith

/-! ### Strictly positive flows are expected uses -/

/-- **Every strictly positive flow from `s` is the expected uses of a share vector**, at an
admissible grammar and on either arm: the share map at counts attains it from any starting share
vector, and is the only one (`Skeleton.eq_countSystemShares_of_drawnUses_eq`). -/
theorem drawnUses_countSystemShares {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hpos : ∀ R (p : G.Production R), 0 < N R p) (hflow : G.ConservesFlow N (Pi.single s 1)) :
    G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 N) ∧
      G.drawnUses cut γ ((G.cutIf cut).countSystemShares γ m0 N) s = N := by
  have hsv := isShareVector_countSystemShares hadm cut hm0 (N := N) hpos
  refine ⟨hsv, funext fun R => funext fun p => ?_⟩
  have h := lintegral_useCount_countSystemShares hadm cut hm0 hflow
    (isAnchored_of_isCountTarget hadm hpos) R p
  rw [lintegral_useCount_shareLaw hadm cut hsv R p] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (drawnUses_pos hadm cut hsv R p).le (hpos R p).le).1 h

/-- A share vector whose expected uses are a strictly positive vector `N` is the share map at
counts of `N`, from any starting shares, at an admissible grammar and on either arm. -/
theorem eq_countSystemShares_of_drawnUses_eq {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) {m N : G.ProdFun} (hm : G.IsShareVector m)
    (hpos : ∀ R (p : G.Production R), 0 < N R p) (h : G.drawnUses cut γ m s = N) :
    m = (G.cutIf cut).countSystemShares γ m0 N :=
  eq_countSystemShares_of_lintegral_useCount hadm cut m0 hpos hm fun R p => by
    rw [lintegral_useCount_shareLaw hadm cut hm R p, h]

/-! ### The flows meeting the conditions and their closure -/

omit [DecidableEq V] in
/-- The nonnegative vectors balancing flow with root mass `𝟙_s` and meeting a list of count
conditions form a closed set. -/
theorem isClosed_setOf_flow_meets [DecidableEq V] {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) :
    IsClosed {N : G.ProdFun | (∀ R (p : G.Production R), 0 ≤ N R p) ∧
      (∀ R, G.ruleMass N R = (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow N R) ∧
      G.MeetsCountConditions a abar N} := by
  have hev : ∀ R (p : G.Production R), Continuous fun N : G.ProdFun => N R p := fun R p =>
    (continuous_apply p).comp (continuous_apply R)
  have h₁ : IsClosed {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun p => isClosed_le continuous_const (hev R p)
  have h₂ : IsClosed {N : G.ProdFun |
      ∀ R, G.ruleMass N R = (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow N R} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun R => isClosed_eq ?_ ?_
    · simp only [ruleMass_apply]
      exact continuous_finsetSum _ fun p _ => hev R p
    · simp only [countInflow_apply]
      exact continuous_const.add (continuous_finsetSum _ fun T _ =>
        continuous_finsetSum _ fun q _ => (hev T q).mul continuous_const)
  have h₃ : IsClosed {N : G.ProdFun | G.MeetsCountConditions a abar N} := by
    simp only [MeetsCountConditions, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_finsetSum _ fun R _ =>
      continuous_finsetSum _ fun p _ => continuous_const.mul (hev R p)) continuous_const
  exact h₁.inter (h₂.inter h₃)

/-- The strictly positive flows from `s` meeting a list of count conditions form a convex set. -/
theorem convex_setOf_pos_flow_meets {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    Convex ℝ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} := by
  intro N hN M hM x y hx hy hxy
  refine ⟨fun R p => ?_, ?_, fun i => ?_⟩
  · rcases hx.eq_or_lt with hx0 | hx0
    · subst hx0
      have hy1 : y = 1 := by linarith
      subst hy1
      simpa using hM.1 R p
    · exact add_pos_of_pos_of_nonneg (mul_pos hx0 (hN.1 R p)) (mul_nonneg hy (hM.1 R p).le)
  · have h := (hN.2.1.const_mul hx).add (hM.2.1.const_mul hy)
    rw [← add_smul, hxy, one_smul] at h
    exact h
  · have e : ∑ R, ∑ p : G.Production R, a i R p * (x • N + y • M) R p =
        x * ∑ R, ∑ p : G.Production R, a i R p * N R p + y * ∑ R, ∑ p : G.Production R, a i R p * M
            R p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    calc _ ≤ x * abar i + y * abar i :=
          add_le_add (mul_le_mul_of_nonneg_left (hN.2.2 i) hx)
            (mul_le_mul_of_nonneg_left (hM.2.2 i) hy)
      _ = abar i := by rw [← add_mul, hxy, one_mul]

/-- The closure of the strictly positive flows from `s` meeting a list of count conditions consists
of nonnegative flows from `s` meeting the conditions. -/
theorem closure_pos_flow_meets_subset {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} ⊆
      {N : G.ProdFun | G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} := by
  intro N hN
  have hT := closure_minimal (fun M (hM : M ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p)
      ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}) =>
    (⟨fun R p => (hM.1 R p).le, hM.2.1.balance, hM.2.2⟩ : M ∈ {N : G.ProdFun |
      (∀ R (p : G.Production R), 0 ≤ N R p) ∧
      (∀ R, G.ruleMass N R = (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow N R) ∧
      G.MeetsCountConditions a abar N})) (isClosed_setOf_flow_meets a abar) hN
  refine ⟨⟨hT.1, fun R => ?_, hT.2.1⟩, hT.2.2⟩
  by_cases h : R = s
  · subst h; simp
  · simp [h]

/-- A nonnegative flow from `s` meeting a list of count conditions lies in the closure of the
strictly positive ones, as soon as there is one strictly positive such flow. -/
theorem mem_closure_pos_flow_meets {k : ℕ} {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    {N N₁ : G.ProdFun} (hN : G.ConservesFlow N (Pi.single s 1))
    (hNm : G.MeetsCountConditions a abar N)
    (hN₁ : N₁ ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}) :
    N ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} := by
  have hseg : openSegment ℝ N N₁ ⊆ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} := by
    rintro M ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨fun R p => add_pos_of_nonneg_of_pos (mul_nonneg hx.le (hN.count_nonneg R p))
      (mul_pos hy (hN₁.1 R p)), ?_, fun i => ?_⟩
    · have h := (hN.const_mul hx.le).add (hN₁.2.1.const_mul hy.le)
      rw [← add_smul, hxy, one_smul] at h
      exact h
    · have e : ∑ R, ∑ p : G.Production R, a i R p * (x • N + y • N₁) R p =
          x * ∑ R, ∑ p : G.Production R, a i R p * N R p +
            y * ∑ R, ∑ p : G.Production R, a i R p * N₁ R p := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
      rw [e]
      calc _ ≤ x * abar i + y * abar i :=
            add_le_add (mul_le_mul_of_nonneg_left (hNm i) hx.le)
              (mul_le_mul_of_nonneg_left (hN₁.2.2 i) hy.le)
        _ = abar i := by rw [← add_mul, hxy, one_mul]
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ N N₁))

/-! ### Existence of a closest flow -/

/-- **A closest flow exists.** At an admissible grammar with start `s`, on either arm, a base law
priced at a positive charge and a share vector on either arm, and count conditions met by the
expected uses of some share vector, the count function of the base law attains its minimum over the
closure of the strictly positive flows from `s` meeting the conditions. -/
theorem exists_isMinOn_countDivergence {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut cutb : Bool) {γb mb : G.ProdFun} (hγb : G.IsPositiveCharge γb)
    (hmb : G.IsShareVector mb) {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ)
    (hA : ∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) :
    ∃ Nstar ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
        G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N},
      IsMinOn (G.countDivergence (G.drawnChart cutb γb mb))
        (closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
          G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}) Nstar := by
  set S := {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
    G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} with hSdef
  set F := G.countDivergence (G.drawnChart cutb γb mb) with hFdef
  obtain ⟨m₀, hm₀, hm₀A⟩ := hA
  obtain ⟨t, ht, C, hC⟩ := exists_mul_sum_drawnUses_le (s := s) hadm cut cutb hγb hmb
  have hPpos := (drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb).2.1
  set nonneg := {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} with hnonneg
  have hFc : ContinuousOn F nonneg := continuousOn_countDivergence hPpos
  have hnonnegc : IsClosed nonneg := by
    simp only [hnonneg, Set.ofPred_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
  have hclos_nonneg : closure S ⊆ nonneg := fun N hN =>
    (closure_pos_flow_meets_subset a abar hN).1.count_nonneg
  set N₀ := G.drawnUses cut γ m₀ s with hN₀
  have hN₀S : N₀ ∈ S := ⟨drawnUses_pos hadm cut hm₀, conservesFlow_drawnUses hadm cut hm₀, hm₀A⟩
  -- the growth bound on the closure
  have hsum : Continuous fun N : G.ProdFun => ∑ R, ∑ p : G.Production R, N R p :=
    continuous_finsetSum _ fun R _ => continuous_finsetSum _ fun p _ =>
      (continuous_apply p).comp (continuous_apply R)
  have hcoer : ∀ N ∈ closure S, t * ∑ R, ∑ p : G.Production R, N R p ≤ F N + C := by
    have hW : IsClosed (nonneg ∩ (fun N => F N + C - t * ∑ R, ∑ p : G.Production R, N R p) ⁻¹'
        Set.Ici 0) :=
      ((hFc.add continuousOn_const).sub (continuous_const.mul hsum).continuousOn
        ).preimage_isClosed_of_isClosed hnonnegc isClosed_Ici
    have hSW : S ⊆ nonneg ∩ (fun N => F N + C - t * ∑ R, ∑ p : G.Production R, N R p) ⁻¹'
        Set.Ici 0 := by
      intro N hN
      refine ⟨fun R p => (hN.1 R p).le, ?_⟩
      obtain ⟨hsv, hU⟩ := drawnUses_countSystemShares hadm cut hm₀ hN.1 hN.2.1
      have h := hC _ hsv
      rw [hU] at h
      simp only [Set.mem_preimage, Set.mem_Ici]
      linarith
    intro N hN
    have h := (closure_minimal hSW hW hN).2
    simp only [Set.mem_preimage, Set.mem_Ici] at h
    linarith
  -- a compact sublevel set
  set L := closure S ∩ F ⁻¹' Set.Iic (F N₀) with hL
  have hLclosed : IsClosed L :=
    (hFc.mono hclos_nonneg).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  set b := (F N₀ + C) / t with hb
  have hLbox : L ⊆ Set.univ.pi fun R => Set.univ.pi fun (_ : G.Production R) => Set.Icc (0 : ℝ) b
      := by
    intro N hN
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro R p
    have hnn := hclos_nonneg hN.1
    refine ⟨hnn R p, ?_⟩
    have h1 : N R p ≤ ∑ R, ∑ p : G.Production R, N R p :=
      (Finset.single_le_sum (fun q _ => hnn R q) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, N R p)
          (fun R' _ => Finset.sum_nonneg fun q _ => hnn R' q) (Finset.mem_univ R))
    have h2 := hcoer N hN.1
    have h3 : F N ≤ F N₀ := hN.2
    rw [hb, le_div_iff₀ ht]
    nlinarith
  have hLc : IsCompact L := (isCompact_univ_pi fun R => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hLclosed hLbox
  have hN₀L : N₀ ∈ L := ⟨subset_closure hN₀S, show F N₀ ≤ F N₀ from le_refl _⟩
  obtain ⟨Nstar, hNL, hmin⟩ := hLc.exists_isMinOn ⟨N₀, hN₀L⟩
    ((hFc.mono hclos_nonneg).mono Set.inter_subset_left)
  refine ⟨Nstar, hNL.1, fun N hN => ?_⟩
  by_cases hle : F N ≤ F N₀
  · exact hmin ⟨hN, hle⟩
  · exact le_trans (show F Nstar ≤ F N₀ from hmin hN₀L) (le_of_not_ge hle)

/-! ### No closest flow on a face -/

omit [Fintype V] [DecidableEq V] in
/-- **The slope into an unused production.** Moving a fraction `t ≤ 1/2` of the way from a vector
with no mass on a production of a rule of mass `A > 0` towards one with mass `b > 0` there, the
production's term of the count function is at most `t·(b·ln t + b·ln(2b/(A·P)))`, a bound of the
order of `t·ln t`. Here the rule has mass `B ≥ 0` in the second vector, the production has
probability `P > 0`, and `t > 0`. -/
theorem mul_log_div_le_of_zero {A B P b t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hP : 0 < P)
    (hb : 0 < b) (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    (t * b) * Real.log ((t * b) / (((1 - t) * A + t * B) * P)) ≤
      t * (b * Real.log t + b * Real.log (2 * b / (A * P))) := by
  have hAP : 0 < A * P / 2 := by positivity
  have hV : A * P / 2 ≤ ((1 - t) * A + t * B) * P := by
    have : A / 2 ≤ (1 - t) * A + t * B := by nlinarith
    nlinarith
  have hlog : Real.log ((t * b) / (((1 - t) * A + t * B) * P)) ≤
      Real.log t + Real.log (2 * b / (A * P)) := by
    rw [← Real.log_mul ht.ne' (div_pos (by linarith) (mul_pos hA hP)).ne']
    refine Real.log_le_log (div_pos (mul_pos ht hb) (lt_of_lt_of_le hAP hV)) ?_
    rw [show t * (2 * b / (A * P)) = t * b / (A * P / 2) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) hAP hV
  have := mul_le_mul_of_nonneg_left hlog (mul_pos ht hb).le
  nlinarith

/-- **Some rule in use has an unused production**, unless every production is used: a nonnegative
flow from `s` on a grammar whose rules are all reachable from `s`, with a zero entry, has a rule of
positive mass with a production of zero mass. -/
theorem exists_ruleMass_pos_of_eq_zero {N : G.ProdFun} (hpre : G.IsPreconditioned s)
    (hflow : G.ConservesFlow N (Pi.single s 1)) {R₁ : V} {p₁ : G.Production R₁} (h0 : N R₁ p₁ = 0) :
    ∃ R, ∃ p : G.Production R, 0 < G.ruleMass N R ∧ N R p = 0 := by
  by_contra hall
  simp only [not_exists, not_and] at hall
  have hused : ∀ R, 0 < G.ruleMass N R → ∀ p : G.Production R, 0 < N R p := fun R hR p =>
    (hflow.count_nonneg R p).lt_of_ne fun h => hall R p hR h.symm
  have hreach : ∀ R, G.Reach s R → 0 < G.ruleMass N R := fun R hR =>
    ruleMass_pos_of_usedReaches (used := fun _ _ => True) hflow
      (fun R p _ hR _ => hused R hR p) hR
  exact (hused R₁ (hreach R₁ (hpre R₁)) p₁).ne' h0

/-- **At a zero the count function falls with infinite slope towards the set.** At an admissible
grammar with start `s` and rows `P` strictly positive on every production, let `Nstar` lie in the
closure of the strictly positive flows from `s` meeting count conditions, and let some entry of it
be zero. Some rule of positive mass under `Nstar` then has a production of zero mass, and for every
`N₁` of the set the difference quotient of the count function `𝒦_P` at `Nstar` along the segment to
`N₁` tends to `−∞` at `Nstar`. -/
theorem tendsto_slope_countDivergence_atBot {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {P : G.ProdFun} (hP : G.IsPositiveLaw P) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {Nstar N₁ : G.ProdFun}
    (hmem : Nstar ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (hN₁ : N₁ ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    {R₁ : V} {p₁ : G.Production R₁} (h0 : Nstar R₁ p₁ = 0) :
    (∃ R, ∃ p : G.Production R, 0 < G.ruleMass Nstar R ∧ Nstar R p = 0) ∧
    Filter.Tendsto (fun t : ℝ => (G.countDivergence P ((1 - t) • Nstar + t • N₁) -
      G.countDivergence P Nstar) / t) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  classical
  have hflow := (closure_pos_flow_meets_subset a abar hmem).1
  obtain ⟨R₀, p₀, hA, hz⟩ := exists_ruleMass_pos_of_eq_zero hadm.preconditioned hflow h0
  refine ⟨⟨R₀, p₀, hA, hz⟩, ?_⟩
  set term : ℝ → ℝ → ℝ := fun u v => u * Real.log (u / v) with hterm
  set c : ∀ R, G.Production R → ℝ := fun R p =>
    term (N₁ R p) (G.ruleMass N₁ R * P R p) - term (Nstar R p) (G.ruleMass Nstar R * P R p)
    with hc
  set b := N₁ R₀ p₀ with hbdef
  have hb : 0 < b := hN₁.1 R₀ p₀
  set K := b * Real.log (2 * b / (G.ruleMass Nstar R₀ * P R₀ p₀)) +
    ∑ R, ∑ p : G.Production R, |c R p| with hK
  -- the quotient lies below `b·ln t + K`, which tends to `−∞`
  have hlim : Filter.Tendsto (fun t : ℝ => b * Real.log t + K) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atBot :=
    Filter.tendsto_atBot_add_const_right _ _ (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hb)
  refine Filter.tendsto_atBot_mono' _ ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht, ht2⟩
  rw [div_le_iff₀' ht]
  set Nt := (1 - t) • Nstar + t • N₁ with hNt
  have hmass : ∀ R, G.ruleMass Nt R = (1 - t) * G.ruleMass Nstar R + t * G.ruleMass N₁ R :=
    fun R => by
      simp only [hNt, ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
  have hmnn : ∀ R, 0 ≤ G.ruleMass Nstar R := fun R => by
    rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hflow.count_nonneg R q
  have hmpos₁ : ∀ R (p : G.Production R), 0 < G.ruleMass N₁ R := fun R p => by
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hN₁.1 R p) (Finset.single_le_sum (fun q _ => (hN₁.1 R q).le)
      (Finset.mem_univ p))
  -- the termwise bounds
  set d : ∀ R, G.Production R → ℝ := fun R p =>
    term (Nt R p) (G.ruleMass Nt R * P R p) - term (Nstar R p) (G.ruleMass Nstar R * P R p)
    with hd
  have hdle : ∀ R (p : G.Production R), d R p ≤ t * |c R p| := by
    intro R p
    have h := mul_log_div_add_le (hflow.count_nonneg R p) (hN₁.1 R p).le
      (mul_nonneg (hmnn R) (hP R p).le) (mul_pos (hmpos₁ R p) (hP R p)).le
      (fun h => by
        rcases mul_eq_zero.1 h with h | h
        · rw [ruleMass_apply] at h
          exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hflow.count_nonneg R q).1 h p
            (Finset.mem_univ p)
        · exact absurd h (hP R p).ne')
      (fun h => absurd h (mul_pos (hmpos₁ R p) (hP R p)).ne')
      (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
    have e : G.ruleMass Nt R * P R p =
        (1 - t) * (G.ruleMass Nstar R * P R p) + t * (G.ruleMass N₁ R * P R p) := by
      rw [hmass R]; ring
    have e' : Nt R p = (1 - t) * Nstar R p + t * N₁ R p := rfl
    simp only [hd, hterm, e, e']
    have := le_abs_self (c R p)
    simp only [hc, hterm] at this
    nlinarith
  have hdbad : d R₀ p₀ ≤ t * (b * Real.log t +
      b * Real.log (2 * b / (G.ruleMass Nstar R₀ * P R₀ p₀))) := by
    have e' : Nt R₀ p₀ = t * b := by
      change (1 - t) * Nstar R₀ p₀ + t * N₁ R₀ p₀ = t * b
      rw [hz, hbdef]
      ring
    have h := mul_log_div_le_of_zero hA (hmpos₁ R₀ p₀).le (hP R₀ p₀) hb ht ht2
      (B := G.ruleMass N₁ R₀)
    simp only [hd, hterm, e', hmass R₀, hz, zero_mul, sub_zero]
    exact h
  -- summing
  have e : G.countDivergence P Nt - G.countDivergence P Nstar =
      ∑ x : (R : V) × G.Production R, d x.1 x.2 := by
    rw [countDivergence_eq, countDivergence_eq, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun R _ => by rw [← Finset.sum_sub_distrib]
  have hsplit := Finset.add_sum_erase Finset.univ (fun x : (R : V) × G.Production R => d x.1 x.2)
    (Finset.mem_univ (⟨R₀, p₀⟩ : (R : V) × G.Production R))
  have hrest : ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), d x.1 x.2 ≤
      t * ∑ R, ∑ p : G.Production R, |c R p| := by
    calc ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), d x.1 x.2
        ≤ ∑ x ∈ Finset.univ.erase (⟨R₀, p₀⟩ : (R : V) × G.Production R), t * |c x.1 x.2| :=
          Finset.sum_le_sum fun x _ => hdle x.1 x.2
      _ ≤ ∑ x : (R : V) × G.Production R, t * |c x.1 x.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun x _ _ => mul_nonneg ht.le (abs_nonneg _)
      _ = t * ∑ R, ∑ p : G.Production R, |c R p| := by
          rw [← Finset.mul_sum, Fintype.sum_sigma]
  rw [e, ← hsplit, hK]
  nlinarith

/-- **A closest flow uses every production.** At an admissible grammar with start `s` and rows `P`
strictly positive on every production, a minimiser of the count function `𝒦_P` over the closure of
the strictly positive flows from `s` meeting count conditions is itself strictly positive, as soon
as that set is nonempty: at a zero in a rule in use the slope of `𝒦_P` towards the set is `−∞`. -/
theorem pos_of_isMinOn_countDivergence {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {P : G.ProdFun} (hP : G.IsPositiveLaw P) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {Nstar N₁ : G.ProdFun}
    (hmem : Nstar ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (hmin : IsMinOn (G.countDivergence P) (closure {N : G.ProdFun |
      (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N}) Nstar)
    (hN₁ : N₁ ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}) :
    ∀ R (p : G.Production R), 0 < Nstar R p := by
  intro R₁ p₁
  by_contra hneg
  have hflow := (closure_pos_flow_meets_subset a abar hmem).1
  obtain ⟨-, hlim⟩ := tendsto_slope_countDivergence_atBot hadm hP hmem hN₁
    (le_antisymm (not_lt.1 hneg) (hflow.count_nonneg R₁ p₁))
  obtain ⟨t, ht, ht0, ht1⟩ := ((hlim.eventually_lt_atBot 0).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hNt := (convex_setOf_pos_flow_meets a abar).closure hmem (subset_closure hN₁)
    (sub_nonneg.2 ht1) ht0.le (by ring)
  have hle : G.countDivergence P Nstar ≤ G.countDivergence P ((1 - t) • Nstar + t • N₁) := hmin hNt
  have hlt := (div_lt_iff₀ ht0).1 ht
  linarith

/-- **The closest flow is unique.** At an admissible grammar with start `s` and rows `P` strictly
positive on every production, a strictly positive minimiser of the count function `𝒦_P` over the
closure of the strictly positive flows from `s` meeting count conditions is the only point of the
closure where `𝒦_P` takes its value. -/
theorem eq_of_isMinOn_countDivergence {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {P : G.ProdFun} (hP : G.IsPositiveLaw P) {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {Nstar : G.ProdFun} (hpos : ∀ R (p : G.Production R), 0 < Nstar R p)
    (hmem : Nstar ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (hmin : IsMinOn (G.countDivergence P) (closure {N : G.ProdFun |
      (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N}) Nstar)
    {N : G.ProdFun} (hN : N ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (heq : G.countDivergence P N = G.countDivergence P Nstar) : N = Nstar := by
  set S := {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
    G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} with hSdef
  have hconv := (convex_setOf_pos_flow_meets (s := s) a abar).closure
  have hflowN := (closure_pos_flow_meets_subset a abar hN).1
  have hflowS := (closure_pos_flow_meets_subset a abar hmem).1
  by_contra hne
  set M := (1 / 2 : ℝ) • N + (1 / 2 : ℝ) • Nstar with hM
  have hMmem : M ∈ closure S := hconv hN hmem (by norm_num) (by norm_num) (by norm_num)
  have hMpos : ∀ R (p : G.Production R), 0 < M R p := fun R p =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hflowN.count_nonneg R p))
      (mul_pos (by norm_num) (hpos R p))
  have hMflow := (closure_pos_flow_meets_subset a abar hMmem).1
  have hMle : G.countDivergence P M ≤ G.countDivergence P Nstar := by
    have h := (convexOn_countDivergence hP).2 hflowN.count_nonneg hflowS.count_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, heq] at h
    linarith
  have hMeq : G.countDivergence P M = G.countDivergence P Nstar :=
    le_antisymm hMle (hmin hMmem)
  have hMne : M ≠ Nstar := by
    intro h
    refine hne (funext fun R => funext fun p => ?_)
    have := congrFun (congrFun h R) p
    simp only [hM, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hstrict := (strictConvexOn_countDivergence hadm hP).2 ⟨hMpos, hMflow⟩ ⟨hpos, hflowS⟩ hMne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid := hmin (hconv hMmem hmem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simp only [smul_eq_mul, hMeq] at hstrict
  change G.countDivergence P Nstar ≤ _ at hmid
  linarith

/-! ### The closest pricing -/

/-- The derivation law and the expected uses of a share vector are read off its drawn rows: two
share vectors with the same drawn rows (at any charges and arms) have the same law and the same
expected uses. -/
theorem shareLaw_drawnUses_eq_of_drawnChart_eq {cut cut' : Bool} {γ γ' m m' : G.ProdFun}
    (h : G.drawnChart cut' γ' m' = G.drawnChart cut γ m) :
    G.shareLaw cut' γ' m' s = G.shareLaw cut γ m s ∧
      G.drawnUses cut' γ' m' s = G.drawnUses cut γ m s := by
  refine ⟨?_, ?_⟩
  · change G.rowsMeasure (G.drawnChart cut' γ' m') s = G.rowsMeasure (G.drawnChart cut γ m) s
    rw [h]
  · change (fun R p => G.treeLawVisitation (G.drawnChart cut' γ' m') s R * G.drawnChart cut' γ' m' R
        p)
      = fun R p => G.treeLawVisitation (G.drawnChart cut γ m) s R * G.drawnChart cut γ m R p
    rw [h]

/-- **The closest pricing under count conditions.** At an admissible grammar with start `s` and
charge `γ`, on either arm, a base law priced at a positive charge `γb` and a share vector `mb` on
either arm, and count conditions met by the expected uses of some share vector: exactly one share
vector `m⋆` meeting the conditions minimises `KL_s(P_{γ,m} ‖ P⁰)` among those meeting them; its
expected uses `N⋆` are strictly positive, conserve flow with root mass `𝟙_s`, and are the unique
minimiser of the count function `𝒦_{P⁰}` of the base law (`countDivergence`) over the closure of the
strictly positive flows from `s` meeting the conditions; `m⋆` is the share map at counts of `N⋆`;
and at every other admissible charge and arm the re-charted shares meet the conditions and minimise
there. -/
theorem countConditions_closest_theory (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ)
    (hA : ∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) :
    ∃ mstar : G.ProdFun,
      (G.IsShareVector mstar ∧ G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m →
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
            (G.shareLaw cutb γb mb s) ≤
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
            (G.shareLaw cutb γb mb s)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m →
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
            (G.shareLaw cutb γb mb s) =
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
            (G.shareLaw cutb γb mb s) →
        m = mstar) ∧
      (∀ R (p : G.Production R), 0 < G.drawnUses cut γ mstar s R p) ∧
      G.ConservesFlow (G.drawnUses cut γ mstar s) (Pi.single s 1) ∧
      (∀ N ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
          G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N},
        G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) ≤
            G.countDivergence (G.drawnChart cutb γb mb) N ∧
          (G.countDivergence (G.drawnChart cutb γb mb) N =
              G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) →
            N = G.drawnUses cut γ mstar s)) ∧
      (∀ m0 : G.ProdFun,
        mstar = (G.cutIf cut).countSystemShares γ m0 (G.drawnUses cut γ mstar s)) ∧
      ∀ (cut' : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
        G.IsShareVector ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) ∧
        G.MeetsCountConditions a abar (G.drawnUses cut' γ'
          ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) s) ∧
        ∀ m : G.ProdFun, G.IsShareVector m →
          G.MeetsCountConditions a abar (G.drawnUses cut' γ' m s) →
          InformationTheory.discreteRelEntropy (G.shareLaw cut' γ'
              ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) s)
              (G.shareLaw cutb γb mb s) ≤
            InformationTheory.discreteRelEntropy (G.shareLaw cut' γ' m s)
              (G.shareLaw cutb γb mb s) := by
  obtain ⟨hP, hPpos, -⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  obtain ⟨m₀, hm₀, hm₀A⟩ := hA
  obtain ⟨Nstar, hNmem, hmin⟩ :=
    exists_isMinOn_countDivergence hadm cut cutb hγb hmb a abar ⟨m₀, hm₀, hm₀A⟩
  have hN₀S : G.drawnUses cut γ m₀ s ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} :=
    ⟨drawnUses_pos hadm cut hm₀, conservesFlow_drawnUses hadm cut hm₀, hm₀A⟩
  have hpos := pos_of_isMinOn_countDivergence hadm hPpos hNmem hmin hN₀S
  have hsub := closure_pos_flow_meets_subset a abar hNmem
  obtain ⟨hsv, hU⟩ := drawnUses_countSystemShares hadm cut hm₀ hpos hsub.1
  set mstar := (G.cutIf cut).countSystemShares γ m₀ Nstar with hmstar
  have hKL : ∀ {cut' : Bool} {γ' : G.ProdFun}, G.IsAdmissibleGrammar s γ' → ∀ {m : G.ProdFun},
      G.IsShareVector m →
      InformationTheory.discreteRelEntropy (G.shareLaw cut' γ' m s)
          (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut' γ' m s)) :=
    fun {_} {_} hadm' {_} hm =>
      discreteRelEntropy_shareLaw_eq_countDivergence hadm' _ cutb hm hγb hmb
  have hmeetS : ∀ {m : G.ProdFun}, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      G.drawnUses cut γ m s ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
        G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N} :=
    fun {_} hm hmeet => subset_closure
      ⟨drawnUses_pos hadm cut hm, conservesFlow_drawnUses hadm cut hm, hmeet⟩
  have hminKL : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s) := by
    intro m hm hmeet
    rw [hKL hadm hsv, hKL hadm hm, hU]
    exact ENNReal.ofReal_le_ofReal (hmin (hmeetS hm hmeet))
  refine ⟨mstar, ⟨hsv, hU ▸ hsub.2⟩, hminKL, fun m hm hmeet heq => ?_,
    drawnUses_pos hadm cut hsv, conservesFlow_drawnUses hadm cut hsv,
    fun N hN => ?_, fun m0' => ?_, fun cut' γ' hadm' => ?_⟩
  · rw [hKL hadm hm, hKL hadm hsv, hU] at heq
    have hD := (ENNReal.ofReal_eq_ofReal_iff
      (countDivergence_drawnUses_nonneg hadm cut hm hP hPpos)
      (hU ▸ countDivergence_drawnUses_nonneg hadm cut hsv hP hPpos)).1 heq
    have hUm := eq_of_isMinOn_countDivergence hadm hPpos hpos hNmem hmin (hmeetS hm hmeet) hD
    exact eq_countSystemShares_of_drawnUses_eq hadm cut m₀ hm hpos hUm
  · rw [hU]
    exact ⟨hmin hN, fun h => eq_of_isMinOn_countDivergence hadm hPpos hpos hNmem hmin hN h⟩
  · exact eq_countSystemShares_of_drawnUses_eq hadm cut m0' hsv (drawnUses_pos hadm cut hsv) rfl
  · obtain ⟨m'', hm'', heq⟩ := (bijOn_drawnChart hadm' cut').surjOn (drawnChart_safe hadm cut hsv)
    have hinv : (G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar) = m'' := by
      rw [← heq]
      exact ChargedChartBijection.chartInv_chart
        (G.cutIf_productive cut' hadm'.productive) hadm'.charge_pos hm''
    obtain ⟨hLeq, hUeq⟩ := shareLaw_drawnUses_eq_of_drawnChart_eq (s := s) heq
    rw [hinv, hLeq, hUeq]
    refine ⟨hm'', hU ▸ hsub.2, fun m hm hmeet => ?_⟩
    have himg : G.shareLaw cut' γ' m s ∈ (fun m => G.shareLaw cut' γ' m s) ''
        {m : G.ProdFun | G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut' γ' m s)} := ⟨m, ⟨hm, hmeet⟩, rfl⟩
    rw [image_shareLaw_eq_image_rowsMeasure hadm' cut',
      ← image_shareLaw_eq_image_rowsMeasure hadm cut] at himg
    obtain ⟨m₁, ⟨hm₁, hmeet₁⟩, h₁⟩ := himg
    rw [← h₁]
    exact hminKL m₁ hm₁ hmeet₁

/-! ### Closest among all laws -/

/-- The expected uses of a share vector read its drawn rows: `t^m_s(p) = t^m_s(R)·P_{γ,m}(p|R)`, at
an admissible grammar and on either arm. -/
theorem drawnUses_eq_ruleMass_mul {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    G.drawnUses cut γ m s R p =
      G.ruleMass (G.drawnUses cut γ m s) R * G.drawnChart cut γ m R p := by
  obtain ⟨hQ, -, -⟩ := drawnChart_safe hadm cut hm
  rw [ruleMass_apply]
  simp only [drawnUses_apply]
  rw [← Finset.mul_sum, hQ.2 R, mul_one]

/-- **A law at finite divergence from a priced base law has finite expected size**: at an
admissible grammar with start `s` and charge `γ`, for a base law `P⁰` priced at a positive charge
`γb` and a share vector `mb` on either arm, every probability law `μ` on `Der(s)` with
`KL_s(μ ‖ P⁰) < ∞` has finite expected size. -/
theorem hasFiniteMeanSize_of_discreteRelEntropy_shareLaw_ne_top (G : Skeleton V) (s : V)
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) {γb mb : G.ProdFun}
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ]
    (hfin : InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ≠ ⊤) :
    G.HasFiniteMeanSize μ := by
  obtain ⟨hP, -, hPsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  rw [G.shareLaw_of_isProperLaw cutb γb mb s hP] at hfin
  exact hasFiniteMeanSize_of_discreteRelEntropy_ne_top μ hP hPsub hfin

/-- **Closest among all laws.** At an admissible grammar with start `s` and charge `γ`, on either
arm, a base law `P⁰` priced at a positive charge and a share vector on either arm, and a share
vector `m⋆` minimising `KL_s(P_{γ,m} ‖ P⁰)` among the share vectors whose expected uses meet count
conditions (and meeting them itself): every probability law `μ` on `Der(s)` whose expected uses are
finite and meet the conditions has `KL_s(μ ‖ P⁰) ≥ KL_s(P_{γ,m⋆} ‖ P⁰)`, with equality only at
`μ = P_{γ,m⋆}`. -/
theorem discreteRelEntropy_shareLaw_le_and_eq_of_usesMeetCountConditions (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool)
    (γb mb : G.ProdFun) (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ)
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s))
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (huse : G.UsesMeetCountConditions a abar μ) :
    InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
        (G.shareLaw cutb γb mb s) ≤
      InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ∧
    (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) →
      μ = G.shareLaw cut γ mstar s) := by
  obtain ⟨hP, hPpos, hPsub⟩ := drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb
  have hbase : G.shareLaw cutb γb mb s = G.derivationMeasure (G.drawnChart cutb γb mb) hP s :=
    G.shareLaw_of_isProperLaw cutb γb mb s hP
  -- the minimiser of the closest-pricing theorem is `mstar`
  obtain ⟨m₁, ⟨hm₁, hm₁A⟩, hm₁min, hm₁uniq, hpos₁, hflow₁, hclos₁, -, -⟩ :=
    countConditions_closest_theory G s γ hadm cut cutb γb mb hγb hmb k a abar ⟨mstar, hmstar, hmeet⟩
  have hsame : mstar = m₁ :=
    hm₁uniq mstar hmstar hmeet (le_antisymm (hmin m₁ hm₁ hm₁A) (hm₁min mstar hmstar hmeet))
  subst hsame
  set Nstar := G.drawnUses cut γ mstar s with hNstar
  set U := G.expectedCountsUnder μ with hUdef
  have hsize := hasFiniteMeanSize_of_usesMeetCountConditions huse
  have hUflow := conservesFlow_expectedCountsUnder μ hsize
  have hUmem := mem_closure_pos_flow_meets hUflow huse.2 (N₁ := Nstar) ⟨hpos₁, hflow₁, hm₁A⟩
  have hlow : ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) U) ≤
      InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) := by
    rw [hbase]
    exact ofReal_countDivergence_le_discreteRelEntropy μ huse.1 hP hPpos hPsub
  have hstarKL := discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hmstar hγb hmb
    (s := s)
  have hDstar := countDivergence_drawnUses_nonneg hadm cut hmstar (s := s) hP hPpos
  obtain ⟨hle, huniq⟩ := hclos₁ U hUmem
  refine ⟨?_, fun heq => ?_⟩
  · rw [hstarKL]
    exact (ENNReal.ofReal_le_ofReal hle).trans hlow
  -- equality forces the uses, then the law
  have hchain : ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) U) =
      ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) Nstar) := by
    refine le_antisymm ?_ (ENNReal.ofReal_le_ofReal hle)
    rw [← hstarKL, ← heq]
    exact hlow
  have hDeq := (ENNReal.ofReal_eq_ofReal_iff (hDstar.trans hle) hDstar).1 hchain
  have hUeq : U = Nstar := huniq hDeq
  have hKLeq : InformationTheory.discreteRelEntropy μ
      (G.derivationMeasure (G.drawnChart cutb γb mb) hP s) =
      ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.expectedCountsUnder μ)) := by
    rw [← hbase, heq, hstarKL, ← hUdef, hUeq]
  obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm cut hmstar
  rw [G.shareLaw_of_isProperLaw cut γ mstar s hQ]
  refine eq_derivationMeasure_of_discreteRelEntropy_eq μ huse.1 hP hPpos hPsub hQ hQsub
    (fun R p => ?_) hKLeq
  rw [← hUdef, hUeq]
  exact drawnUses_eq_ruleMass_mul hadm cut hmstar R p

/-- **The count function controls the size of every flow.** At an admissible grammar with start `s`
and a base law priced at a positive charge and a share vector on either arm, there are `t > 0` and
`C` with `t·Σ_p N(p) ≤ 𝒦_{P⁰}(N) + C` for every vector `N` conserving flow with root mass `𝟙_s`,
zeros allowed, with `𝒦_{P⁰}` the count function of the base law. -/
theorem exists_mul_sum_le_countDivergence {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) {γb mb : G.ProdFun} (hγb :
        G.IsPositiveCharge γb)
    (hmb : G.IsShareVector mb) : ∃ t, (0 : ℝ) < t ∧ ∃ C, ∀ (N : G.ProdFun), G.ConservesFlow N
    (Pi.single s (1 : ℝ)) →
    t * ∑ R, ∑ p, N R p ≤ G.countDivergence (G.drawnChart cutb γb mb) N + C :=
    by
  obtain ⟨t, ht, C, hC⟩ := exists_mul_sum_drawnUses_le (s := s) hadm false cutb hγb hmb
  have hPpos := (drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb).2.1
  set F := G.countDivergence (G.drawnChart cutb γb mb) with hFdef
  set nonneg := {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} with hnonneg
  have hFc : ContinuousOn F nonneg := continuousOn_countDivergence hPpos
  have hnonnegc : IsClosed nonneg := by
    simp only [hnonneg, Set.ofPred_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
  have hsum : Continuous fun N : G.ProdFun => ∑ R, ∑ p : G.Production R, N R p :=
    continuous_finsetSum _ fun R _ => continuous_finsetSum _ fun p _ =>
      (continuous_apply p).comp (continuous_apply R)
  have hW : IsClosed (nonneg ∩ (fun N => F N + C - t * ∑ R, ∑ p : G.Production R, N R p) ⁻¹'
      Set.Ici 0) :=
    ((hFc.add continuousOn_const).sub (continuous_const.mul hsum).continuousOn
      ).preimage_isClosed_of_isClosed hnonnegc isClosed_Ici
  set S0 := {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
    G.ConservesFlow N (Pi.single s 1) ∧
    G.MeetsCountConditions (Fin.elim0 : Fin 0 → G.ProdFun) Fin.elim0 N} with hS0
  have hSW : S0 ⊆ nonneg ∩ (fun N => F N + C - t * ∑ R, ∑ p : G.Production R, N R p) ⁻¹'
      Set.Ici 0 := by
    intro N hN
    refine ⟨fun R p => (hN.1 R p).le, ?_⟩
    obtain ⟨hsv, hU⟩ := drawnUses_countSystemShares hadm false isShareVector_equalShares hN.1
      hN.2.1
    have h := hC _ hsv
    rw [hU] at h
    simp only [Set.mem_preimage, Set.mem_Ici]
    linarith
  have hN₀ : G.drawnUses false γ G.equalShares s ∈ S0 :=
    ⟨drawnUses_pos hadm false isShareVector_equalShares,
      conservesFlow_drawnUses hadm false isShareVector_equalShares, fun i => i.elim0⟩
  refine ⟨t, ht, C, fun N hN => ?_⟩
  have hmem := mem_closure_pos_flow_meets hN (fun i => i.elim0) hN₀
  have h := (closure_minimal hSW hW hmem).2
  simp only [Set.mem_preimage, Set.mem_Ici] at h
  linarith

end Skeleton

end PricedGrammars

/-! ### Strict convexity where entries vanish -/

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Anchored flows are determined by their rows where both have mass.** Let `N` and `M` conserve
flow with the same root mass `a` and be anchored at it. If at every rule where both have positive
mass the relative frequencies `N(p)/N(R)` and `M(p)/M(R)` agree, then `N = M`. -/
theorem eq_of_isAnchored_of_countRows_eq_of_ruleMass_pos {N M : G.ProdFun} {a : V → ℝ}
    (hN : G.ConservesFlow N a) (hM : G.ConservesFlow M a) (haN : G.IsAnchored N a)
    (haM : G.IsAnchored M a)
    (hrow : ∀ R, 0 < G.ruleMass N R → 0 < G.ruleMass M R → ∀ p : G.Production R,
      N R p / G.ruleMass N R = M R p / G.ruleMass M R) : N = M := by
  have key : ∀ {N M : G.ProdFun}, G.ConservesFlow N a → G.ConservesFlow M a → G.IsAnchored N a →
      (∀ R, 0 < G.ruleMass N R → 0 < G.ruleMass M R → ∀ p : G.Production R,
        N R p / G.ruleMass N R = M R p / G.ruleMass M R) →
      ∀ R, 0 < G.ruleMass N R → 0 < G.ruleMass M R := by
    intro N M hN hM haN hrow R hR
    obtain ⟨T, hT, hreach⟩ := haN R hR
    have hroot : ∀ {K : G.ProdFun}, G.ConservesFlow K a → 0 < G.ruleMass K T := fun hK => by
      rw [hK.balance T, countInflow_apply]
      exact add_pos_of_pos_of_nonneg hT (Finset.sum_nonneg fun U _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hK.count_nonneg U q) (Nat.cast_nonneg _))
    suffices h : 0 < G.ruleMass N R ∧ 0 < G.ruleMass M R from h.2
    clear hR
    induction hreach with
    | refl => exact ⟨hroot hN, hroot hM⟩
    | @step U S _ q hq hm ih =>
      have h1 := hrow U ih.1 ih.2 q
      have h2 : 0 < M U q := by
        have h3 : 0 < M U q / G.ruleMass M U := h1 ▸ div_pos hq ih.1
        exact (div_pos_iff_of_pos_right ih.2).1 h3
      exact ⟨ruleMass_pos_of_conservesFlow hN hq hm, ruleMass_pos_of_conservesFlow hM h2 hm⟩
  refine eq_of_isAnchored_of_countRows_eq hN hM haN fun R p => ?_
  by_cases hR : 0 < G.ruleMass N R
  · exact hrow R hR (key hN hM haN hrow R hR) p
  · have hR' : ¬ 0 < G.ruleMass M R := fun h =>
      hR (key hM hN haM (fun R h1 h2 p => (hrow R h2 h1 p).symm) R h)
    have h0 : ∀ {K : G.ProdFun}, G.ConservesFlow K a → ¬ 0 < G.ruleMass K R →
        G.ruleMass K R = 0 := fun hK h => le_antisymm (not_lt.1 h)
      (Finset.sum_nonneg fun q _ => hK.count_nonneg R q)
    rw [h0 hN hR, h0 hM hR', div_zero, div_zero]

/-- **The anchored flows with a given root mass form a convex set.** -/
theorem convex_setOf_conservesFlow_isAnchored (G : Skeleton V) (r : V → ℝ) :
    Convex ℝ {N : G.ProdFun | G.ConservesFlow N r ∧ G.IsAnchored N r} := by
  intro N hN M hM a b ha hb hab
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hM
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hN
  have h1 := (hN.1.const_mul ha).add (hM.1.const_mul hb)
  have h2 := (hN.2.const_mul ha0).add (hN.1.const_mul ha) (hM.1.const_mul hb)
    (hM.2.const_mul hb0)
  rw [← add_smul, hab, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- **The count function is strictly convex on the anchored flows.** At strictly positive rows `P`,
the count function `𝒦_P` is strictly convex on the count vectors that conserve flow with a given
root mass and are anchored at it; entries of these vectors may vanish. -/
theorem strictConvexOn_countDivergence_of_isAnchored {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (r : V → ℝ) :
    StrictConvexOn ℝ {N : G.ProdFun | G.ConservesFlow N r ∧ G.IsAnchored N r}
      (G.countDivergence P) := by
  refine ⟨convex_setOf_conservesFlow_isAnchored G r, fun N hN M hM hNM a b ha hb hab => ?_⟩
  have hmass : ∀ R, G.ruleMass (a • N + b • M) R = a * G.ruleMass N R + b * G.ruleMass M R :=
    fun R => by
      simp only [ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
  have hm0 : ∀ {K : G.ProdFun}, G.ConservesFlow K r → ∀ R, 0 ≤ G.ruleMass K R := fun hK R =>
    Finset.sum_nonneg fun q _ => hK.count_nonneg R q
  have hz : ∀ {K : G.ProdFun}, G.ConservesFlow K r → ∀ R (p : G.Production R),
      G.ruleMass K R * P R p = 0 → K R p = 0 := fun {K} hK R p h => by
    have h0 : G.ruleMass K R = 0 := (mul_eq_zero.1 h).resolve_right (hP R p).ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hK.count_nonneg R q).1 h0 p
      (Finset.mem_univ p)
  -- one production where the rows of the two flows differ
  obtain ⟨R₀, hN₀, hM₀, p₀, hne⟩ : ∃ R, 0 < G.ruleMass N R ∧ 0 < G.ruleMass M R ∧
      ∃ p : G.Production R, N R p / G.ruleMass N R ≠ M R p / G.ruleMass M R := by
    by_contra hall
    push Not at hall
    exact hNM (eq_of_isAnchored_of_countRows_eq_of_ruleMass_pos hN.1 hM.1 hN.2 hM.2 hall)
  have hterm : ∀ R (p : G.Production R),
      (a * N R p + b * M R p) *
          Real.log ((a * N R p + b * M R p) /
            ((a * G.ruleMass N R + b * G.ruleMass M R) * P R p)) ≤
        a * (N R p * Real.log (N R p / (G.ruleMass N R * P R p))) +
          b * (M R p * Real.log (M R p / (G.ruleMass M R * P R p))) := fun R p => by
    have h := mul_log_div_add_le (hN.1.count_nonneg R p) (hM.1.count_nonneg R p)
      (mul_nonneg (hm0 hN.1 R) (hP R p).le) (mul_nonneg (hm0 hM.1 R) (hP R p).le)
      (hz hN.1 R p) (hz hM.1 R p) ha.le hb.le hab
    rw [show a * (G.ruleMass N R * P R p) + b * (G.ruleMass M R * P R p) =
      (a * G.ruleMass N R + b * G.ruleMass M R) * P R p by ring] at h
    exact h
  have hstrict :
      (a * N R₀ p₀ + b * M R₀ p₀) *
          Real.log ((a * N R₀ p₀ + b * M R₀ p₀) /
            ((a * G.ruleMass N R₀ + b * G.ruleMass M R₀) * P R₀ p₀)) <
        a * (N R₀ p₀ * Real.log (N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀))) +
          b * (M R₀ p₀ * Real.log (M R₀ p₀ / (G.ruleMass M R₀ * P R₀ p₀))) := by
    have hne' : N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀) ≠
        M R₀ p₀ / (G.ruleMass M R₀ * P R₀ p₀) := by
      rw [← div_div, ← div_div]
      exact fun h => hne ((div_left_inj' (hP R₀ p₀).ne').1 h)
    have h := mul_log_div_add_lt (hN.1.count_nonneg R₀ p₀) (hM.1.count_nonneg R₀ p₀)
      (mul_pos hN₀ (hP R₀ p₀)) (mul_pos hM₀ (hP R₀ p₀)) ha hb hne'
    rw [show a * (G.ruleMass N R₀ * P R₀ p₀) + b * (G.ruleMass M R₀ * P R₀ p₀) =
      (a * G.ruleMass N R₀ + b * G.ruleMass M R₀) * P R₀ p₀ by ring] at h
    exact h
  simp only [countDivergence_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun R _ => Finset.sum_le_sum fun p _ => ?_)
    ⟨R₀, Finset.mem_univ _, Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩⟩
  · rw [show (a • N + b • M) R p = a * N R p + b * M R p from rfl, hmass R]
    exact hterm R p
  · rw [show (a • N + b • M) R₀ p = a * N R₀ p + b * M R₀ p from rfl, hmass R₀]
    exact hterm R₀ p
  · rw [show (a • N + b • M) R₀ p₀ = a * N R₀ p₀ + b * M R₀ p₀ from rfl, hmass R₀]
    exact hstrict

end Skeleton

end PricedGrammars
