/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Estimation.PerTreeRatioWitness
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.RecencyWeightWitness
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Witnesses for expectation-maximisation in shares

Four witnesses, each on one small witness grammar, for the rounds of `ShareEMRounds` and
`ShareEMFit`.

## Main definitions

* `ShareEMWitness.dampedWitness` — the grammar `S → ⟨A⟩⟨A⟩ | ε | ⟨A⟩`, `A → ε | ε` (the two
  terminal productions at `A` are called `a` and `b`).
* `ShareEMWitness.dampedWitnessCharge`, `ShareEMWitness.dampedWitnessShares`,
  `ShareEMWitness.dampedWitnessStep` — its charges `(1, 50, 50; 1, 50)`, the start
  `(1/2, 3/2, 1; 1/2, 3/2)` and the step `(0, 171/91, 102/91; 2, 0)`.
* `ShareEMWitness.dampedLeafS`, `ShareEMWitness.dampedStem`, `ShareEMWitness.dampedLeafA` — the
  derivations `S → ε`, `S → ⟨A⟩` with `A → a`, and `A → a`.

## Main results

* `ShareEMWitness.rigidSelfLoop_univ_fixed` — on the rigid self-loop `S → ⟨S⟩ | ε` at the unit
  charge, when every observation is the set of all derivations, every share vector is fixed by the
  EM step.
* `ShareEMWitness.rigidSelfLoop_threeHalves` — there, at `(3/2, 1/2)`: output `(1/2, 1/2)`, solved
  charge `2`, posterior expected counts `(1, 1)`, count-system solution `2`, and the step returns
  the shares.
* `ShareEMWitness.tree_leaf_round` — on `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, observing the one-node
  derivation: the step from every fed share vector is `(0, 2)`, a mask; at `(5/4, 3/4)` the output
  is `(1/4, 3/4)`, the solved charge `2` and the fit `3/4`; at `(0, 2)` the fit is `1`.
* `ShareEMWitness.damped_round` — on the damped witness, observing the derivations avoiding
  `⟨A⟩⟨A⟩` and `b`: the step from the start is the step above (fit `40921/92177` rising to `1`),
  while the damped round `(9/10)m + (1/10)m⁺` has fit `1665107099/3899563151`, below the start;
  the solved charge at `A` falls from `200/53` to `2000/677`, and the draw of `⟨A⟩⟨A⟩` at `S` rises
  from `50350/92177` to `2208610950/3899563151`.
* `LocalRoundWitness.localMStep_lowers_fit` — on `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, observing the
  three-node derivation: from every fed share vector the EM step is `(14/9, 4/9)`, of fit `4/27`,
  and the local maximisation step at the same posterior mixture is `(26/19, 12/19)`, of fit strictly
  below `4/27`.

## Modeling decisions

* **Grammars.** The rigid self-loop is the `RigidSelfLoopWitness.skeleton` and the branching
  skeleton the `BranchingDivergence.treeSkeleton`; the damped witness is defined here. Production
  `true` is the referencing production of the one-rule grammars and is listed first in the literals
  (`cond p a b`); the productions of the damped witness are indexed by `Fin 3` and `Fin 2`.
* **Observations** are given by their carrier sets; the data are any observation data all of whose
  observations are that set, so the posterior mixture is the conditioned law.
* **Numbers are exact rationals**, obtained from the fixed-point equations of the solve and the
  pricing output.

## Scope

Apart from the identity `PricedGrammars.ShareEMWitness.prod_rpow_weight`, this module is a
witness: hand-built grammars showing, among other things, that a damped round and the
local maximisation step can lower the fit, which a plain EM step never does
(`PricedGrammars.Skeleton.arm_emLikelihood_le_emStep`); nothing else here is a
result about every admissible grammar.

Each statement is about one witness grammar at one charge, read on the full skeleton; it
shows what happens there (fixed points that are not isolated, iterates that are masks, a damped
round and a local round that lower the fit) and, apart from `ShareEMWitness.prod_rpow_weight`,
claims nothing about other grammars.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace ShareEMWitness

open Skeleton

/-- A product of a nonnegative number raised to normalised provenance weights is the number. -/
theorem prod_rpow_weight {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    (d : G.ObservationData s) {x : ℝ} (hx : 0 ≤ x) : ∏ i, x ^ d.weight i = x := by
  rcases hx.lt_or_eq with hp | hp
  · rw [← Real.rpow_sum_of_pos hp, d.weight_sum, Real.rpow_one]
  · rw [← hp]
    have hne : d.size ≠ 0 := by
      intro h0
      have := d.weight_sum
      rw [Finset.univ_eq_empty_iff.2 (by rw [h0]; infer_instance), Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨i⟩ : Nonempty (Fin d.size) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Real.zero_rpow (d.weight_pos i).ne')

/-! ### The rigid self-loop `S → ⟨S⟩ | ε`: observing everything -/

section Loop

open RigidSelfLoopWitness

/-- The rigid self-loop is admissible at the unit charge. -/
theorem rigidSelfLoop_isAdmissibleGrammar : skeleton.IsAdmissibleGrammar () skeleton.unitCharge :=
  ⟨fun R => by cases R; exact .refl, skeleton_productive,
    IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) ()⟩

/-- **On the rigid self-loop every share vector is fixed when everything is observed.** At the unit
charge, with every observation the set of all derivations, the posterior mixture of the law at a
share vector is that law and the EM step fixes the share vector, whatever the base shares. -/
theorem rigidSelfLoop_univ_fixed :
    ∀ d : skeleton.ObservationData (), (∀ i, (d.obs i).carrier = Set.univ) →
      ∀ m0 m : skeleton.ProdFun, skeleton.IsShareVector m →
        d.posteriorMix (skeleton.repricedMeasure skeleton.unitCharge m ()) =
            skeleton.repricedMeasure skeleton.unitCharge m () ∧
          skeleton.emStep skeleton.unitCharge m0 d m = m := fun d hd m0 _ hm =>
  ⟨skeleton.posteriorMix_arm_repricedMeasure_eq_of_univ rigidSelfLoop_isAdmissibleGrammar false d
      hd hm,
    skeleton.arm_emStep_eq_self_of_univ () _ rigidSelfLoop_isAdmissibleGrammar false m0 d hd hm⟩

/-- At the unit charge the shares `(3/2, 1/2)` of the rigid self-loop have the solved charge `2`
as a fixed point. -/
theorem rigidSelfLoop_isNonnegFixedPoint :
    skeleton.IsNonnegFixedPoint skeleton.unitCharge
      (fun _ p => cond (show Bool from p) (3 / 2 : ℝ) (1 / 2)) (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  rw [chargedPhiAtShares_apply, skeleton_n]
  change (2 : ℝ) / ∑ p : Bool, _ = 2
  rw [Fintype.sum_bool]
  simp [prodCharge, unitCharge]
  norm_num

/-- **A fixed share vector of the rigid self-loop in numbers.** At the unit charge, with every
observation the set of all derivations, at the shares `m = (3/2, 1/2)` (`⟨S⟩` first): the output is
`(1/2, 1/2)`, the solved charge `2`, the posterior expected counts `(1, 1)`, the count-system
solution at those counts `2`, and the EM step returns `m`. -/
theorem rigidSelfLoop_threeHalves :
    ∀ d : skeleton.ObservationData (), (∀ i, (d.obs i).carrier = Set.univ) →
      ∀ m0 : skeleton.ProdFun,
        skeleton.chart skeleton.unitCharge
            (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) = (fun _ _ => 1 / 2) ∧
          skeleton.chargedLfp skeleton.unitCharge
            (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) = (fun _ => 2) ∧
          skeleton.expectedCountsUnder (d.posteriorMix (skeleton.repricedMeasure
            skeleton.unitCharge (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) ())) =
              (fun _ _ => 1) ∧
          skeleton.countSystemSolution skeleton.unitCharge (fun _ _ => 1) = (fun _ => 2) ∧
          skeleton.emStep skeleton.unitCharge m0 d
              (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) =
            fun _ p => cond (show Bool from p) (3 / 2) (1 / 2) := by
  intro d hd m0
  set m : skeleton.ProdFun := fun _ p => cond (show Bool from p) (3 / 2) (1 / 2) with hmdef
  have hm : skeleton.IsShareVector m := by
    refine ⟨fun _ p => ?_, fun R => ?_⟩
    · cases (show Bool from p) <;> norm_num [hmdef]
    · rw [skeleton_n]
      change ∑ p : Bool, cond p (3 / 2 : ℝ) (1 / 2) = ((2 : ℕ) : ℝ)
      rw [Fintype.sum_bool]
      norm_num
  have hW : skeleton.chargedLfp skeleton.unitCharge m = fun _ => 2 :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ =>
        one_pos) hm.1
      rigidSelfLoop_isNonnegFixedPoint
  have hchart : skeleton.chart skeleton.unitCharge m = fun _ _ => 1 / 2 := by
    funext R p
    rw [chart_eq, pricingOutput_apply, hW, skeleton_n]
    cases R
    cases (show Bool from p) <;> norm_num [hmdef, prodCharge, unitCharge]
  have hout : skeleton.repricedOutput skeleton.unitCharge m = fun _ _ => 1 / 2 :=
    (repricedOutput_eq _ _ _).trans hchart
  have hrw : skeleton.repricedChargedLfp skeleton.unitCharge m = fun _ => 2 :=
    (repricedChargedLfp_eq _ _ _).trans hW
  obtain ⟨-, hstep⟩ := rigidSelfLoop_univ_fixed d hd m0 m hm
  obtain ⟨-, hstepm⟩ := rigidSelfLoop_univ_fixed d hd m m hm
  obtain ⟨hprob, hfin⟩ := skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed
    rigidSelfLoop_isAdmissibleGrammar false d (skeleton.isFed_arm_of_isShareVector
        rigidSelfLoop_isAdmissibleGrammar
      false d hm)
  set q := d.posteriorMix (skeleton.repricedMeasure skeleton.unitCharge m ()) with hqdef
  have hqprob : IsProbabilityMeasure q := hprob
  set N := skeleton.expectedCountsUnder q with hNdef
  have hsol := skeleton.repricedChargedLfp_countSystemShares_expectedCountsUnder ()
    _ rigidSelfLoop_isAdmissibleGrammar false hm q hfin
  have hratio := skeleton.repricedOutput_countSystemShares_expectedCountsUnder ()
    _ rigidSelfLoop_isAdmissibleGrammar false hm q hfin
  have hM : (skeleton.cutIf false).countSystemShares skeleton.unitCharge m N = m := hstepm
  have hflow := (conservesFlow_expectedCountsUnder q hfin).balance ()
  have hmass : skeleton.ruleMass N () = N () true + N () false := by
    rw [ruleMass_apply]; exact Fintype.sum_bool _
  have hin : skeleton.countInflow N () = N () true := by
    rw [countInflow_apply, Fintype.sum_unique]
    change ∑ q : Bool, N () q * ((if q then 1 else 0 : ℕ) : ℝ) = _
    rw [Fintype.sum_bool]
    simp
  rw [hin, hmass, Pi.single_eq_same] at hflow
  have hR : 0 < skeleton.ruleMass N () := by
    have hNt0 : 0 ≤ N () true := ENNReal.toReal_nonneg
    rw [hmass, hflow]
    linarith
  have hr : ∀ p : Bool, N () p / skeleton.ruleMass N () = 1 / 2 := fun p => by
    rw [← hratio () hR p]
    change (skeleton.cutIf false).repricedOutput skeleton.unitCharge
      ((skeleton.cutIf false).countSystemShares skeleton.unitCharge m N) () p = _
    rw [hM]
    exact congrFun (congrFun hout ()) p
  have hNt := hr true
  have hNf := hr false
  rw [div_eq_iff hR.ne', hmass] at hNt hNf
  have hN : N = fun _ _ => 1 := by
    funext R p
    cases R
    cases (show Bool from p) <;> linarith
  refine ⟨hchart, hW, hN, ?_, hstep⟩
  funext R
  cases R
  have hs := hsol () hR
  change _ = skeleton.countSystemSolution skeleton.unitCharge N () at hs
  rw [← hN, ← hs]
  change (skeleton.cutIf false).repricedChargedLfp skeleton.unitCharge
    ((skeleton.cutIf false).countSystemShares skeleton.unitCharge m N) () = 2
  rw [hM]
  exact congrFun hrw ()

end Loop

/-! ### The branching skeleton `S → ⟨S⟩⟨S⟩ | ε`: observing the one-node derivation -/

section Tree

open BranchingDivergence PooledWitness

/-- The derivations of the branching skeleton that never apply the binary production are exactly the
one-node derivation. -/
theorem setOf_useCount_true_eq_zero :
    {τ : treeSkeleton.Derivation () | τ.useCount ⟨(), true⟩ = 0} = {leafTree} := by
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  cases τ with
  | node p ch =>
    cases p with
    | true =>
      constructor
      · intro h
        exfalso
        simp only [Derivation.useCount, Multiset.count_eq_zero] at h
        exact h (Multiset.mem_cons_self _ _)
      · intro h
        cases h
    | false =>
      have hleaf : Derivation.node (R := ()) false ch = leafTree := by
        unfold leafTree
        congr 1
        funext S i
        exact (Nat.not_lt_zero _ i.isLt).elim
      rw [hleaf]
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      have h : (leafTree.useCount ⟨(), true⟩ : ℝ≥0∞) = 0 :=
        (VisitationNeumann.useCount_cast _ _).trans derivProductionCount_true_leafTree
      exact_mod_cast h

/-- The probability of the one-node derivation of the branching skeleton under rows `Q` is the entry
of `Q` at the terminal production. -/
theorem prob_leafTree (Q : treeSkeleton.ProdFun) : leafTree.prob Q = Q () false := by
  have ht : leafTree.useCount ⟨(), true⟩ = 0 := by
    have h : (leafTree.useCount ⟨(), true⟩ : ℝ≥0∞) = 0 :=
      (VisitationNeumann.useCount_cast _ _).trans derivProductionCount_true_leafTree
    exact_mod_cast h
  have hf : leafTree.useCount ⟨(), false⟩ = 1 := by
    have h : (leafTree.useCount ⟨(), false⟩ : ℝ≥0∞) = 1 :=
      (VisitationNeumann.useCount_cast _ _).trans derivProductionCount_false_leafTree
    exact_mod_cast h
  rw [Derivation.prob_eq_prod_pow_useCount, Fintype.prod_unique]
  change ∏ p : Bool, Q () p ^ leafTree.useCount ⟨(), p⟩ = _
  rw [Fintype.prod_bool, ht, hf, pow_zero, pow_one, one_mul]

/-- At the unit charge the shares `(5/4, 3/4)` of the branching skeleton have the solved charge `2`
as a fixed point. -/
theorem tree_isNonnegFixedPoint :
    treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge
      (fun _ p => cond (show Bool from p) (5 / 4 : ℝ) (3 / 4)) (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  cases R
  change (treeSkeleton.n () : ℝ) /
    ∑ p : Bool, cond p (5 / 4 : ℝ) (3 / 4) *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => (2 : ℝ)) (R := ()) p)⁻¹ = 2
  rw [treeSkeleton_n, Fintype.sum_bool, prodCharge_eq, prodCharge_eq]
  norm_num

/-- **One observed one-node derivation.** On the branching skeleton `S → ⟨S⟩⟨S⟩ | ε` at the unit
charge, with every observation the set of derivations that never apply the binary production: from
every fed `m` the EM step is `(0, 2)` (`⟨S⟩⟨S⟩` first), whatever the base shares; at `m = (5/4,
3/4)` the output is `(1/4, 3/4)`, the solved charge `2` and the fit `3/4`; at `(0, 2)` the fit is
`1`. -/
theorem tree_leaf_round :
    ∀ d : treeSkeleton.ObservationData (),
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨(), true⟩ = 0}) →
      (∀ m0 m : treeSkeleton.ProdFun, treeSkeleton.IsFed treeSkeleton.unitCharge d m →
        treeSkeleton.emStep treeSkeleton.unitCharge m0 d m =
          fun _ p => cond (show Bool from p) 0 2) ∧
      treeSkeleton.chart treeSkeleton.unitCharge
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) =
        (fun _ p => cond (show Bool from p) (1 / 4) (3 / 4)) ∧
      treeSkeleton.chargedLfp treeSkeleton.unitCharge
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) = (fun _ => 2) ∧
      treeSkeleton.emLikelihood treeSkeleton.unitCharge d
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) = 3 / 4 ∧
      treeSkeleton.emLikelihood treeSkeleton.unitCharge d
          (fun _ p => cond (show Bool from p) 0 2) = 1 := by
  intro d hd
  have hadm := isAdmissibleGrammar_unitCharge
  have hO : ∀ i, (d.obs i).carrier = {leafTree} := fun i => by
    rw [hd i, setOf_useCount_true_eq_zero]
  have hfed := treeSkeleton.isFed_arm_iff false treeSkeleton.unitCharge d
  set mp : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) 0 2 with hmpdef
  -- the law at a fed share vector
  have hlaw : ∀ m : treeSkeleton.ProdFun,
      (treeSkeleton.cutIf false).IsGatedClosedShare m →
      ∃ hQ : treeSkeleton.IsProperLaw (treeSkeleton.repricedOutput treeSkeleton.unitCharge m),
        treeSkeleton.IsSubcriticalLaw (treeSkeleton.repricedOutput treeSkeleton.unitCharge m) ∧
        treeSkeleton.repricedMeasure treeSkeleton.unitCharge m () =
          treeSkeleton.derivationMeasure _ hQ () := by
    intro m hm
    obtain ⟨-, -, hQ, -, hsub⟩ := cutIf_repricedOutput_pricing treeSkeleton
      false (γ := treeSkeleton.unitCharge) (fun _ _ => one_pos)
      (m := m) ⟨hm.nonneg, hm.share⟩ hm.productive
    exact ⟨hQ, hsub, rowsMeasure_of_isProperLaw _ _ _ hQ⟩
  -- the step
  have hstep : ∀ m0 m : treeSkeleton.ProdFun, treeSkeleton.IsFed treeSkeleton.unitCharge d m →
      treeSkeleton.emStep treeSkeleton.unitCharge m0 d m = mp := by
    intro m0 m hm
    obtain ⟨hg, hobs⟩ := (hfed m).1 hm
    obtain ⟨hQ, hsub, hP⟩ := hlaw m hg
    set P := treeSkeleton.repricedMeasure treeSkeleton.unitCharge m () with hPdef
    have hPf : IsFiniteMeasure P := by
      rw [hP]; have := isProbabilityMeasure_derivationMeasure hQ hsub (); infer_instance
    have hpost : d.posteriorMix P = Measure.dirac leafTree := by
      rw [ObservationData.posteriorMix_eq]
      have hterm : ∀ i, P[|(d.obs i).carrier] = Measure.dirac leafTree := fun i => by
        have h := hobs i
        change 0 < P (d.obs i).carrier at h
        rw [hO i] at h ⊢
        exact cond_singleton_eq_dirac P h.ne' (measure_ne_top P _)
      simp_rw [hterm, ← Finset.sum_smul]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (d.weight_pos i).le), d.weight_sum,
        ENNReal.ofReal_one, one_smul]
    set N : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) 0 1 with hNdef
    have hN : treeSkeleton.expectedCountsUnder (d.posteriorMix P) = N := by
      rw [hpost]
      funext R p
      cases R
      rw [expectedCountsUnder_apply, lintegral_dirac]
      cases (show Bool from p)
      · rw [derivProductionCount_false_leafTree]; rfl
      · rw [derivProductionCount_true_leafTree]; rfl
    rw [emStep_eq, ← hPdef, hN]
    change treeSkeleton.shareAtCounts treeSkeleton.unitCharge m0
      (treeSkeleton.countSystemSolution treeSkeleton.unitCharge N) N = _
    have hR : 0 < treeSkeleton.ruleMass N () := by
      rw [ruleMass_apply]
      change (0 : ℝ) < ∑ p : Bool, cond p (0 : ℝ) 1
      rw [Fintype.sum_bool]
      norm_num
    have hw : treeSkeleton.prodChargeFun treeSkeleton.unitCharge
        (treeSkeleton.countSystemSolution treeSkeleton.unitCharge N) () false = 1 := by
      change (1 : ℝ) + ∑ S : Unit, ((if false = true then 2 else 0 : ℕ) : ℝ) * _ = 1
      simp
    rw [hmpdef]
    funext R p
    cases R
    rw [treeSkeleton.shareAtCounts_of_pos _ m0 _ _ hR, rowShareAt_apply, treeSkeleton_n]
    change (2 : ℝ) * cond p (0 : ℝ) 1 * _ / ∑ p' : Bool, cond p' (0 : ℝ) 1 * _ = _
    rw [Fintype.sum_bool]
    cases (show Bool from p)
    · simp only [cond_false, cond_true, zero_mul, zero_add, one_mul, hw]
      norm_num
    · simp only [cond_false, cond_true, zero_mul, mul_zero, zero_div]
  set m : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) (5 / 4) (3 / 4) with hmdef
  have hm : treeSkeleton.IsShareVector m := by
    refine ⟨fun _ p => ?_, fun R => ?_⟩
    · cases (show Bool from p) <;> norm_num [hmdef]
    · cases R
      rw [treeSkeleton_n]
      change ∑ p : Bool, cond p (5 / 4 : ℝ) (3 / 4) = ((2 : ℕ) : ℝ)
      rw [Fintype.sum_bool]
      norm_num
  have hW : treeSkeleton.chargedLfp treeSkeleton.unitCharge m = fun _ => 2 :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ =>
        one_pos) hm.1
      tree_isNonnegFixedPoint
  have hchart : treeSkeleton.chart treeSkeleton.unitCharge m =
      fun _ p => cond (show Bool from p) (1 / 4) (3 / 4) := by
    funext R p
    cases R
    rw [chart_eq, pricingOutput_apply, hW, treeSkeleton_n]
    cases (show Bool from p) <;> norm_num [hmdef, prodCharge, unitCharge, treeSkeleton]
  -- the fit at a gated share vector is the row of the terminal production
  have hfit : ∀ m' : treeSkeleton.ProdFun,
      (treeSkeleton.cutIf false).IsGatedClosedShare m' →
      treeSkeleton.emLikelihood treeSkeleton.unitCharge d m' =
        treeSkeleton.chart treeSkeleton.unitCharge m' () false := by
    intro m' hm'
    obtain ⟨hQ, hsub, hP⟩ := hlaw m' hm'
    have hout : treeSkeleton.repricedOutput treeSkeleton.unitCharge m' =
        treeSkeleton.chart treeSkeleton.unitCharge m' :=
      repricedOutput_eq _ _ _
    have hpos : 0 ≤ treeSkeleton.chart treeSkeleton.unitCharge m' () false := by
      rw [← hout]; exact hQ.1 () false
    rw [emLikelihood_eq, ObservationData.observationLikelihood_eq, hP]
    simp_rw [hO, RootConditioning.derivationMeasure_singleton treeSkeleton hQ hsub, prob_leafTree,
      ENNReal.toReal_ofReal (hQ.1 () false), hout]
    exact prod_rpow_weight d hpos
  have hmg : (treeSkeleton.cutIf false).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (treeSkeleton.cutIf_productive false hadm.productive)
      hm.1 hm.2
  have hmfed : treeSkeleton.IsFed treeSkeleton.unitCharge d m :=
    treeSkeleton.isFed_arm_of_isShareVector hadm false d hm
  have hplus := treeSkeleton.isFed_arm_emStep hadm false hm d hmfed
  change treeSkeleton.IsFed treeSkeleton.unitCharge d (treeSkeleton.emStep _ m d m) at hplus
  rw [hstep m m hmfed] at hplus
  have hpg := ((hfed _).1 hplus).1
  refine ⟨hstep, hchart, hW, ?_, ?_⟩
  · rw [hfit m hmg, hchart]
    rfl
  · refine (hfit _ hpg).trans ?_
    obtain ⟨hQ, -, -⟩ := hlaw _ hpg
    have hout : treeSkeleton.repricedOutput treeSkeleton.unitCharge mp =
        treeSkeleton.chart treeSkeleton.unitCharge mp :=
      repricedOutput_eq _ _ _
    have hsum := hQ.2 ()
    rw [hout, show ∑ p : treeSkeleton.Production (), treeSkeleton.chart treeSkeleton.unitCharge mp
        () p =
      _ + _ from Fintype.sum_bool _] at hsum
    have htrue : treeSkeleton.chart treeSkeleton.unitCharge mp () true = 0 := by
      rw [chart_eq]
      change (0 : ℝ) * _ / _ = 0
      rw [zero_mul, zero_div]
    rw [htrue, zero_add] at hsum
    exact hsum

end Tree

/-! ### A damped round can lower the fit -/

section Damped

/-- **Witness skeleton** `S → ⟨A⟩⟨A⟩ | ε | ⟨A⟩`, `A → ε | ε` on `Fin 2` (`S = 0`, `A = 1`): at `S`
the productions `0, 1, 2` are `⟨A⟩⟨A⟩`, `ε`, `⟨A⟩`; at `A` the productions `0, 1` are both
terminal (called `a` and `b`). -/
def dampedWitness : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ S = 1 then (if (p : ℕ) = 0 then 2 else if (p : ℕ) = 2 then 1 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- A sum over the productions of the start rule of the damped witness. -/
theorem dampedWitness_sum_zero (f : dampedWitness.Production 0 → ℝ) :
    ∑ p, f p = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

/-- A sum over the productions of the second rule of the damped witness. -/
theorem dampedWitness_sum_one (f : dampedWitness.Production 1 → ℝ) :
    ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two f

/-- **The witness charges** `(1, 50, 50; 1, 50)` on the damped witness. -/
noncomputable def dampedWitnessCharge : dampedWitness.ProdFun :=
  fun _ p => if ((show Fin _ from p) : ℕ) = 0 then 1 else 50

/-- **The witness start** `m = (1/2, 3/2, 1; 1/2, 3/2)` on the damped witness. -/
noncomputable def dampedWitnessShares : dampedWitness.ProdFun :=
  fun R p => if R = 0 then
      (if ((show Fin _ from p) : ℕ) = 0 then 1 / 2 else if ((show Fin _ from p) : ℕ) = 1 then 3 / 2
        else 1)
    else (if ((show Fin _ from p) : ℕ) = 0 then 1 / 2 else 3 / 2)

/-- **The witness step** `m⁺ = (0, 171/91, 102/91; 2, 0)` on the damped witness. -/
noncomputable def dampedWitnessStep : dampedWitness.ProdFun :=
  fun R p => if R = 0 then
      (if ((show Fin _ from p) : ℕ) = 0 then 0
        else if ((show Fin _ from p) : ℕ) = 1 then 171 / 91 else 102 / 91)
    else (if ((show Fin _ from p) : ℕ) = 0 then 2 else 0)

/-- The witness charges on the damped witness are positive. -/
theorem dampedWitnessCharge_pos : dampedWitness.IsPositiveCharge dampedWitnessCharge := by
  intro R p
  change 0 < ite _ _ _
  split <;> norm_num

/-- The damped witness is admissible at the witness charges. -/
theorem dampedWitness_isAdmissibleGrammar :
    dampedWitness.IsAdmissibleGrammar 0 dampedWitnessCharge where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (2 : Fin 3) trivial
        (by decide)
  productive R := by
    fin_cases R
    · exact IsProductive.step (R := 0) (1 : Fin 3) fun S h => absurd (by fin_cases S <;> rfl) h
    · exact IsProductive.step (R := 1) (0 : Fin 2) fun S h => absurd rfl h
  activeCharge := dampedWitnessCharge_pos.isActiveCharge 0

/-- **The fixed points of the charged operator at the witness charges.** On the damped witness, with
`p₁`, `p₂`, `p₃` the productions `⟨A⟩⟨A⟩`, `ε`, `⟨A⟩` at `S` and `a`, `b` the two at `A`, a
nonnegative fixed point `Γ` at shares `m` has `Γ(A) = 2/(m_a + m_b/50)` and
`Γ(S) = 3/(m_{p₁}/(1 + 2Γ(A)) + m_{p₂}/50 + m_{p₃}/(50 + Γ(A)))`. -/
theorem dampedWitness_nonnegFixedPoint {m : dampedWitness.ProdFun} {Γ : Fin 2 → ℝ}
    (hΓ : dampedWitness.IsNonnegFixedPoint dampedWitnessCharge m Γ) :
    Γ 1 = 2 / (m 1 (0 : Fin 2) + m 1 (1 : Fin 2) / 50) ∧
      Γ 0 = 3 / (m 0 (0 : Fin 3) / (1 + 2 * Γ 1) + m 0 (1 : Fin 3) / 50 +
        m 0 (2 : Fin 3) / (50 + Γ 1)) := by
  have h1 := hΓ.2 1
  have h0 := hΓ.2 0
  rw [chargedPhiAtShares_apply,
    (show dampedWitness.n 1 = 2 from Fintype.card_fin 2),
    dampedWitness_sum_one] at h1
  rw [chargedPhiAtShares_apply,
    (show dampedWitness.n 0 = 3 from Fintype.card_fin 3),
    dampedWitness_sum_zero] at h0
  simp only [prodCharge, Fin.sum_univ_two] at h1 h0
  refine ⟨?_, ?_⟩
  · rw [← h1]
    simp [dampedWitnessCharge, dampedWitness, div_eq_mul_inv]
  · rw [← h0]
    simp [dampedWitnessCharge, dampedWitness, div_eq_mul_inv]

/-- Every production of the start rule of the damped witness is one of `0, 1, 2`. -/
theorem dampedWitness_production_zero (p : dampedWitness.Production 0) :
    p = (0 : Fin 3) ∨ p = (1 : Fin 3) ∨ p = (2 : Fin 3) := by
  obtain ⟨k, hk⟩ := p
  change k < 3 at hk
  interval_cases k
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Every production of the second rule of the damped witness is `0` or `1`. -/
theorem dampedWitness_production_one (p : dampedWitness.Production 1) : p = (0 : Fin 2) ∨ p = (1 :
    Fin 2) := by
  obtain ⟨k, hk⟩ := p
  change k < 2 at hk
  interval_cases k
  exacts [Or.inl rfl, Or.inr rfl]

/-- The derivation `A → a` of the damped witness. -/
def dampedLeafA : dampedWitness.Derivation 1 :=
  .node (0 : Fin 2) fun _ i => (Nat.not_lt_zero _ i.isLt).elim

/-- The derivation `S → ε` of the damped witness. -/
def dampedLeafS : dampedWitness.Derivation 0 :=
  .node (1 : Fin 3) fun S i => (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt
    (by fin_cases S <;> decide))).elim

/-- The derivation `S → ⟨A⟩` with `A → a` of the damped witness. -/
def dampedStem : dampedWitness.Derivation 0 :=
  .node (2 : Fin 3) fun S => Fin.cases (motive := fun S =>
      Fin (dampedWitness.mult 0 (2 : Fin 3) S) → dampedWitness.Derivation S)
    (fun i => (Nat.not_lt_zero _ i.isLt).elim)
    (fun j => Fin.cases (motive := fun j =>
        Fin (dampedWitness.mult 0 (2 : Fin 3) j.succ) → dampedWitness.Derivation j.succ)
      (fun _ => dampedLeafA) (fun k => k.elim0) j) S

/-- **The observation of the damped witness**: the derivations that never apply `⟨A⟩⟨A⟩` nor `b`
are exactly `S → ε` and `S → ⟨A⟩` with `A → a`. -/
theorem dampedWitness_observation :
    {τ : dampedWitness.Derivation 0 | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
      τ.useCount ⟨1, (1 : Fin 2)⟩ = 0} = {dampedLeafS, dampedStem} := by
  classical
  have hzero : ∀ {R : Fin 2} (q : Σ T : Fin 2, dampedWitness.Production T)
      (τ : dampedWitness.Derivation R), τ.useCount q = 0 ↔ q ∉ τ.uses := fun q τ => by
    unfold Derivation.useCount
    convert Multiset.count_eq_zero
  have hmem : ∀ {R : Fin 2} (p : dampedWitness.Production R)
      (ch : ∀ S, Fin (dampedWitness.mult R p S) → dampedWitness.Derivation S)
      (q : Σ T : Fin 2, dampedWitness.Production T),
      q ∈ (Derivation.node p ch).uses ↔ q = ⟨R, p⟩ ∨ ∃ S i, q ∈ (ch S i).uses := by
    intro R p ch q
    rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum]
    simp only [Finset.mem_univ, true_and, Sigma.exists]
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hzero]
  constructor
  · rintro ⟨h0, h1⟩
    cases τ with
    | node p ch =>
      rw [hmem] at h0 h1
      rcases dampedWitness_production_zero p with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) h0
      · left
        unfold dampedLeafS
        congr 1
        funext S i
        exact (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt (by fin_cases S <;> decide))).elim
      · right
        have h01 : 0 < dampedWitness.mult 0 (2 : Fin 3) 1 := by decide
        generalize hc : ch 1 ⟨0, h01⟩ = c
        cases c with
        | node q ch' =>
          rcases dampedWitness_production_one q with rfl | rfl
          · unfold dampedStem
            congr 1
            funext S i
            fin_cases S
            · exact (Nat.not_lt_zero _ i.isLt).elim
            · have hi : i = ⟨0, h01⟩ := Fin.ext (Nat.lt_one_iff.mp (i.isLt : (i : ℕ) < 1))
              subst hi
              refine hc.trans ?_
              unfold dampedLeafA
              congr 1
              funext S i
              exact (Nat.not_lt_zero _ i.isLt).elim
          · exfalso
            refine h1 (Or.inr ⟨1, ⟨0, h01⟩, ?_⟩)
            rw [hc]
            exact (hmem _ _ _).2 (Or.inl rfl)
  · have hval : ∀ {a b : Σ T : Fin 2, dampedWitness.Production T}, a = b →
        ((show Fin _ from a.2) : ℕ) = ((show Fin _ from b.2) : ℕ) := fun h => h ▸ rfl
    have hA : ∀ q : Σ T : Fin 2, dampedWitness.Production T, q ≠ ⟨1, (0 : Fin 2)⟩ →
        q ∉ dampedLeafA.uses := by
      intro q hq hmq
      unfold dampedLeafA at hmq
      rcases (hmem _ _ _).1 hmq with h | ⟨S, i, -⟩
      · exact hq h
      · exact (Nat.not_lt_zero _ i.isLt).elim
    rintro (rfl | rfl)
    · unfold dampedLeafS
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases (hmem _ _ _).1 h with h | ⟨S, i, -⟩
      · exact absurd (hval h) (by decide)
      · exact (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt (by fin_cases S <;> decide))).elim
      · exact absurd (congrArg Sigma.fst h) (by decide)
      · exact (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt (by fin_cases S <;> decide))).elim
    · unfold dampedStem
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases (hmem _ _ _).1 h with h | ⟨S, i, hi⟩
      · exact absurd (hval h) (by decide)
      · fin_cases S
        · exact (Nat.not_lt_zero _ i.isLt).elim
        · exact hA _ (fun h => absurd (congrArg Sigma.fst h) (by decide)) hi
      · exact absurd (congrArg Sigma.fst h) (by decide)
      · fin_cases S
        · exact (Nat.not_lt_zero _ i.isLt).elim
        · exact hA _ (fun h => absurd (hval h) (by decide)) hi

/-- The two derivations of the observation of the damped witness are distinct. -/
theorem dampedLeafS_ne_dampedStem : dampedLeafS ≠ dampedStem := fun h => by
  have hA : dampedLeafS.uses = {⟨0, (1 : Fin 3)⟩} := rfl
  have hB : dampedStem.uses = ⟨0, (2 : Fin 3)⟩ ::ₘ {⟨1, (0 : Fin 2)⟩} := rfl
  have := congrArg (fun τ : dampedWitness.Derivation 0 => Multiset.card τ.uses) h
  simp only [hA, hB, Multiset.card_singleton, Multiset.card_cons] at this
  omega

/-- The probability of the derivation `S → ε` of the damped witness under rows `Q` is the entry of
`Q` at that production. -/
theorem prob_dampedLeafS (Q : dampedWitness.ProdFun) : dampedLeafS.prob Q = Q 0 (1 : Fin 3) := by
  have hA : dampedLeafS.uses = {⟨0, (1 : Fin 3)⟩} := rfl
  rw [Derivation.prob_eq, hA]
  simp

/-- The probability of the derivation `S → ⟨A⟩` with `A → a` of the damped witness under rows `Q` is
the product of the entries of `Q` at these two productions. -/
theorem prob_dampedStem (Q : dampedWitness.ProdFun) :
    dampedStem.prob Q = Q 0 (2 : Fin 3) * Q 1 (0 : Fin 2) := by
  have hB : dampedStem.uses = ⟨0, (2 : Fin 3)⟩ ::ₘ {⟨1, (0 : Fin 2)⟩} := rfl
  rw [Derivation.prob_eq, hB]
  simp

/-- **The fit of the damped witness**: under proper subcritical rows `Q`, the observation
`{S → ε, S → ⟨A⟩ with A → a}` has mass `Q(p₂) + Q(p₃)·Q(a)`, with `p₂`, `p₃` the productions `ε`,
`⟨A⟩` at `S`. -/
theorem dampedWitness_measure_observation {Q : dampedWitness.ProdFun}
    (hQ : dampedWitness.IsProperLaw Q) (hsub : dampedWitness.IsSubcriticalLaw Q) :
    dampedWitness.derivationMeasure Q hQ 0 {dampedLeafS, dampedStem} =
      ENNReal.ofReal (Q 0 (1 : Fin 3) + Q 0 (2 : Fin 3) * Q 1 (0 : Fin 2)) := by
  rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 dampedLeafS_ne_dampedStem)
    (MeasurableSet.of_discrete), RootConditioning.derivationMeasure_singleton _ hQ hsub,
    RootConditioning.derivationMeasure_singleton _ hQ hsub, prob_dampedLeafS, prob_dampedStem]
  exact (ENNReal.ofReal_add (hQ.1 _ _) (mul_nonneg (hQ.1 _ _) (hQ.1 _ _))).symm

/-- The law at a gated closed share vector of the damped witness, at the witness charges, is the
derivation law of its chart, a proper subcritical row assignment. -/
theorem dampedWitness_law {m : dampedWitness.ProdFun}
    (hm : (dampedWitness.cutIf false).IsGatedClosedShare m) :
    ∃ hQ : dampedWitness.IsProperLaw (dampedWitness.chart dampedWitnessCharge m),
      dampedWitness.IsSubcriticalLaw (dampedWitness.chart dampedWitnessCharge m) ∧
      dampedWitness.repricedMeasure dampedWitnessCharge m 0 =
        dampedWitness.derivationMeasure _ hQ 0 := by
  obtain ⟨-, -, hQ, -, hsub⟩ := cutIf_repricedOutput_pricing dampedWitness
    false dampedWitnessCharge_pos (m := m) ⟨hm.nonneg, hm.share⟩
    hm.productive
  have hout : dampedWitness.repricedOutput dampedWitnessCharge m =
      dampedWitness.chart dampedWitnessCharge m :=
    repricedOutput_eq _ _ _
  change dampedWitness.IsProperLaw (dampedWitness.repricedOutput dampedWitnessCharge m) at hQ
  change dampedWitness.IsSubcriticalLaw (dampedWitness.repricedOutput dampedWitnessCharge m) at hsub
  rw [hout] at hQ hsub
  refine ⟨hQ, hsub, ?_⟩
  rw [repricedMeasure_eq, hout, rowsMeasure_of_isProperLaw _ _ _ hQ]

/-- **The fit of the damped witness at a gated closed share vector**: with every observation the set
of derivations avoiding `⟨A⟩⟨A⟩` and `b`, the observed likelihood is `Q(p₂) + Q(p₃)·Q(a)` for the
chart `Q` at the witness charges, with `p₂`, `p₃` the productions `ε`, `⟨A⟩` at `S` and `a`, `b` the
two at `A`. -/
theorem dampedWitness_emLikelihood (d : dampedWitness.ObservationData 0)
    (hd : ∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
      τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) {m : dampedWitness.ProdFun}
    (hm : (dampedWitness.cutIf false).IsGatedClosedShare m) :
    dampedWitness.emLikelihood dampedWitnessCharge d m =
      dampedWitness.chart dampedWitnessCharge m 0 (1 : Fin 3) +
        dampedWitness.chart dampedWitnessCharge m 0 (2 : Fin 3) *
          dampedWitness.chart dampedWitnessCharge m 1 (0 : Fin 2) := by
  obtain ⟨hQ, hsub, hP⟩ := dampedWitness_law hm
  rw [emLikelihood_eq, ObservationData.observationLikelihood_eq, hP]
  simp_rw [hd, dampedWitness_observation, dampedWitness_measure_observation hQ hsub]
  have hnn : 0 ≤ dampedWitness.chart dampedWitnessCharge m 0 (1 : Fin 3) +
      dampedWitness.chart dampedWitnessCharge m 0 (2 : Fin 3) *
        dampedWitness.chart dampedWitnessCharge m 1 (0 : Fin 2) :=
    add_nonneg (hQ.1 _ _) (mul_nonneg (hQ.1 _ _) (hQ.1 _ _))
  rw [ENNReal.toReal_ofReal hnn]
  exact prod_rpow_weight d hnn

/-- The production charges through the productions of the damped witness at the witness charges and
a state `x`. -/
theorem dampedWitness_prodCharge (x : Fin 2 → ℝ) :
    dampedWitness.prodCharge dampedWitnessCharge x (R := 0) (0 : Fin 3) = 1 + 2 * x 1 ∧
      dampedWitness.prodCharge dampedWitnessCharge x (R := 0) (1 : Fin 3) = 50 ∧
      dampedWitness.prodCharge dampedWitnessCharge x (R := 0) (2 : Fin 3) = 50 + x 1 ∧
      dampedWitness.prodCharge dampedWitnessCharge x (R := 1) (0 : Fin 2) = 1 ∧
      dampedWitness.prodCharge dampedWitnessCharge x (R := 1) (1 : Fin 2) = 50 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · change dampedWitnessCharge _ _ + ∑ S, (dampedWitness.mult _ _ S : ℝ) * x S = _
    rw [Fin.sum_univ_two]
    simp [dampedWitnessCharge, dampedWitness]

/-- The production charges through the productions of the damped witness at the witness charges and
a state `Γ`, as `prodChargeFun`. -/
theorem dampedWitness_prodChargeFun (Γ : Fin 2 → ℝ) :
    dampedWitness.prodChargeFun dampedWitnessCharge Γ 0 (0 : Fin 3) = 1 + 2 * Γ 1 ∧
      dampedWitness.prodChargeFun dampedWitnessCharge Γ 0 (1 : Fin 3) = 50 ∧
      dampedWitness.prodChargeFun dampedWitnessCharge Γ 0 (2 : Fin 3) = 50 + Γ 1 ∧
      dampedWitness.prodChargeFun dampedWitnessCharge Γ 1 (0 : Fin 2) = 1 ∧
      dampedWitness.prodChargeFun dampedWitnessCharge Γ 1 (1 : Fin 2) = 50 :=
  dampedWitness_prodCharge Γ

/-- **The chart of the damped witness**, at the witness charges, at the productions `ε` and `⟨A⟩` of
`S` and `a` of `A`: the share times the from-zero solve at the rule, divided by the number of
productions of the rule times the production charge at the from-zero solve. -/
theorem dampedWitness_chart (m : dampedWitness.ProdFun) :
    dampedWitness.chart dampedWitnessCharge m 0 (1 : Fin 3) =
        m 0 (1 : Fin 3) * dampedWitness.chargedLfp dampedWitnessCharge m 0 / (3 * 50) ∧
      dampedWitness.chart dampedWitnessCharge m 0 (2 : Fin 3) =
        m 0 (2 : Fin 3) * dampedWitness.chargedLfp dampedWitnessCharge m 0 /
          (3 * (50 + dampedWitness.chargedLfp dampedWitnessCharge m 1)) ∧
      dampedWitness.chart dampedWitnessCharge m 1 (0 : Fin 2) =
        m 1 (0 : Fin 2) * dampedWitness.chargedLfp dampedWitnessCharge m 1 / (2 * 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [chart_eq]
    refine (pricingOutput_apply _ _ _ _ _ _).trans ?_
    obtain ⟨-, h1, h2, h3, -⟩ := dampedWitness_prodCharge (dampedWitness.chargedLfp
      dampedWitnessCharge m)
    first
      | rw [h1, (show dampedWitness.n 0 = 3 from Fintype.card_fin 3)]; norm_num
      | rw [h2, (show dampedWitness.n 0 = 3 from Fintype.card_fin 3)]; norm_num
      | rw [h3, (show dampedWitness.n 1 = 2 from Fintype.card_fin 2)]; norm_num

/-- The chart of the damped witness, at the witness charges, at the production `⟨A⟩⟨A⟩` of `S`. -/
theorem dampedWitness_chart_branch (m : dampedWitness.ProdFun) :
    dampedWitness.chart dampedWitnessCharge m 0 (0 : Fin 3) =
      m 0 (0 : Fin 3) * dampedWitness.chargedLfp dampedWitnessCharge m 0 /
        (3 * (1 + 2 * dampedWitness.chargedLfp dampedWitnessCharge m 1)) := by
  rw [chart_eq]
  refine (pricingOutput_apply _ _ _ _ _ _).trans ?_
  rw [(dampedWitness_prodCharge (dampedWitness.chargedLfp dampedWitnessCharge m)).1,
    (show dampedWitness.n 0 = 3 from Fintype.card_fin 3)]
  norm_num

/-- **The solve of the damped witness** at the witness charges and a gated closed share vector
satisfies the fixed-point equations of `dampedWitness_nonnegFixedPoint`. -/
theorem dampedWitness_chargedLfp {m : dampedWitness.ProdFun}
    (hm : (dampedWitness.cutIf false).IsGatedClosedShare m) :
    dampedWitness.chargedLfp dampedWitnessCharge m 1 =
        2 / (m 1 (0 : Fin 2) + m 1 (1 : Fin 2) / 50) ∧
      dampedWitness.chargedLfp dampedWitnessCharge m 0 =
        3 / (m 0 (0 : Fin 3) / (1 + 2 * dampedWitness.chargedLfp dampedWitnessCharge m 1) +
          m 0 (1 : Fin 3) / 50 +
          m 0 (2 : Fin 3) / (50 + dampedWitness.chargedLfp dampedWitnessCharge m 1)) :=
  dampedWitness_nonnegFixedPoint
      (dampedWitness.isNonnegFixedPoint_chargedLfp_of_isClosedShare _
    dampedWitnessCharge_pos m ⟨hm.nonneg, hm.share⟩ hm.productive)

/-- The entries of the witness start `m` on the damped witness. -/
theorem dampedWitnessShares_apply :
    dampedWitnessShares 0 (0 : Fin 3) = 1 / 2 ∧ dampedWitnessShares 0 (1 : Fin 3) = 3 / 2 ∧
      dampedWitnessShares 0 (2 : Fin 3) = 1 ∧ dampedWitnessShares 1 (0 : Fin 2) = 1 / 2 ∧
      dampedWitnessShares 1 (1 : Fin 2) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [dampedWitnessShares]

/-- The entries of the witness step `m⁺` on the damped witness. -/
theorem dampedWitnessStep_apply :
    dampedWitnessStep 0 (0 : Fin 3) = 0 ∧ dampedWitnessStep 0 (1 : Fin 3) = 171 / 91 ∧
      dampedWitnessStep 0 (2 : Fin 3) = 102 / 91 ∧ dampedWitnessStep 1 (0 : Fin 2) = 2 ∧
      dampedWitnessStep 1 (1 : Fin 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [dampedWitnessStep]

/-- Shares on the damped witness with five positive entries that sum to `3` at `S` and to `2` at `A`
are a share vector. -/
theorem dampedWitness_isShareVector {m : dampedWitness.ProdFun}
    (h0 : 0 < m 0 (0 : Fin 3)) (h1 : 0 < m 0 (1 : Fin 3)) (h2 : 0 < m 0 (2 : Fin 3))
    (h3 : 0 < m 1 (0 : Fin 2)) (h4 : 0 < m 1 (1 : Fin 2))
    (hS : m 0 (0 : Fin 3) + m 0 (1 : Fin 3) + m 0 (2 : Fin 3) = 3)
    (hA : m 1 (0 : Fin 2) + m 1 (1 : Fin 2) = 2) : dampedWitness.IsShareVector m := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R
    · rcases dampedWitness_production_zero p with rfl | rfl | rfl
      exacts [h0, h1, h2]
    · rcases dampedWitness_production_one p with rfl | rfl
      exacts [h3, h4]
  · fin_cases R
    · change ∑ p, m 0 p = ((dampedWitness.n 0 : ℕ) : ℝ)
      rw [dampedWitness_sum_zero, hS, (show dampedWitness.n 0 = 3 from Fintype.card_fin 3)]
      norm_num
    · change ∑ p, m 1 p = ((dampedWitness.n 1 : ℕ) : ℝ)
      rw [dampedWitness_sum_one, hA, (show dampedWitness.n 1 = 2 from Fintype.card_fin 2)]
      norm_num

/-- The uses of the two derivations of the observation of the damped witness. -/
theorem dampedWitness_useCounts :
    dampedLeafS.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧ dampedLeafS.useCount ⟨0, (1 : Fin 3)⟩ = 1 ∧
      dampedLeafS.useCount ⟨0, (2 : Fin 3)⟩ = 0 ∧ dampedLeafS.useCount ⟨1, (0 : Fin 2)⟩ = 0 ∧
      dampedLeafS.useCount ⟨1, (1 : Fin 2)⟩ = 0 ∧
      dampedStem.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧ dampedStem.useCount ⟨0, (1 : Fin 3)⟩ = 0 ∧
      dampedStem.useCount ⟨0, (2 : Fin 3)⟩ = 1 ∧ dampedStem.useCount ⟨1, (0 : Fin 2)⟩ = 1 ∧
      dampedStem.useCount ⟨1, (1 : Fin 2)⟩ = 0 := by
  have key : ∀ a b : Σ T : Fin 2, dampedWitness.Production T,
      (a.1 ≠ b.1 ∨ ((show Fin _ from a.2) : ℕ) ≠ ((show Fin _ from b.2) : ℕ)) → a ≠ b := by
    rintro a b h rfl
    simp at h
  have hA : dampedLeafS.uses = {⟨0, (1 : Fin 3)⟩} := rfl
  have hB : dampedStem.uses = ⟨0, (2 : Fin 3)⟩ ::ₘ {⟨1, (0 : Fin 2)⟩} := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.useCount, Fin.isValue, hA, hB,
      Multiset.nodup_singleton, Multiset.count_singleton, Multiset.count_cons,
      Multiset.mem_singleton, Multiset.count_eq_one_of_mem, if_true,
      Nat.add_eq_zero_iff, Nat.add_eq_right, Nat.add_eq_left, ite_eq_right_iff, one_ne_zero,
      imp_false]
  all_goals first
    | exact key _ _ (by decide)
    | exact ⟨key _ _ (by decide), key _ _ (by decide)⟩

/-- The witness start `(1/2, 3/2, 1; 1/2, 3/2)` is a share vector. -/
theorem dampedWitnessShares_isShareVector :
    dampedWitness.IsShareVector dampedWitnessShares := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := dampedWitnessShares_apply
  exact dampedWitness_isShareVector (by rw [s0]; norm_num) (by rw [s1]; norm_num)
    (by rw [s2]; norm_num) (by rw [s3]; norm_num) (by rw [s4]; norm_num)
    (by rw [s0, s1, s2]; norm_num) (by rw [s3, s4]; norm_num)

/-- **The solved charges at the witness start**: `200/53` at `A` and `2582100/92177` at `S`. -/
theorem dampedWitness_chargedLfp_shares :
    dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessShares 1 = 200 / 53 ∧
      dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessShares 0 = 2582100 / 92177 := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := dampedWitnessShares_apply
  have hm := dampedWitnessShares_isShareVector
  obtain ⟨w1, w0⟩ := dampedWitness_chargedLfp
    (IsGatedClosedShare.of_pos (dampedWitness.cutIf_productive false
      dampedWitness_isAdmissibleGrammar.productive) hm.1 hm.2)
  have hW1 : dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessShares 1 = 200 / 53 := by
    rw [w1, s3, s4]; norm_num
  exact ⟨hW1, by rw [w0, s0, s1, s2, hW1]; norm_num⟩

/-- **The EM step at the witness start.** With every observation the set of derivations avoiding
`⟨A⟩⟨A⟩` and `b`, the EM step at `(1/2, 3/2, 1; 1/2, 3/2)` is `(0, 171/91, 102/91; 2, 0)`,
whatever the base shares. -/
theorem emStep_dampedWitnessShares (d : dampedWitness.ObservationData 0)
    (hd : ∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
      τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) (m0 : dampedWitness.ProdFun) :
    dampedWitness.emStep dampedWitnessCharge m0 d dampedWitnessShares = dampedWitnessStep := by
  have hadm := dampedWitness_isAdmissibleGrammar
  obtain ⟨-, s1, s2, s3, -⟩ := dampedWitnessShares_apply
  obtain ⟨t0, t1, t2, t3, t4⟩ := dampedWitnessStep_apply
  have hm := dampedWitnessShares_isShareVector
  obtain ⟨hW1, hW0⟩ := dampedWitness_chargedLfp_shares
  have hgate : (dampedWitness.cutIf false).IsGatedClosedShare dampedWitnessShares :=
    IsGatedClosedShare.of_pos (dampedWitness.cutIf_productive false hadm.productive) hm.1 hm.2
  have hfed : dampedWitness.IsFed dampedWitnessCharge d dampedWitnessShares :=
    dampedWitness.isFed_arm_of_isShareVector hadm false d hm
  obtain ⟨hprob, hfin⟩ :=
    dampedWitness.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed hadm false d hfed
  obtain ⟨hQ, hsub, hP⟩ := dampedWitness_law hgate
  obtain ⟨c1, c2, c3⟩ := dampedWitness_chart dampedWitnessShares
  have q1 : dampedWitness.chart dampedWitnessCharge dampedWitnessShares 0 (1 : Fin 3) =
      25821 / 92177 := by rw [c1, s1, hW0]; norm_num
  have q2 : dampedWitness.chart dampedWitnessCharge dampedWitnessShares 0 (2 : Fin 3) =
      16006 / 92177 := by rw [c2, s2, hW0, hW1]; norm_num
  have q3 : dampedWitness.chart dampedWitnessCharge dampedWitnessShares 1 (0 : Fin 2) =
      50 / 53 := by rw [c3, s3, hW1]; norm_num
  set P := dampedWitness.repricedMeasure dampedWitnessCharge dampedWitnessShares 0 with hPdef
  have hpost : d.posteriorMix P = P[|{dampedLeafS, dampedStem}] := by
    rw [ObservationData.posteriorMix_eq]
    simp_rw [hd, dampedWitness_observation, ← Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (d.weight_pos i).le), d.weight_sum,
      ENNReal.ofReal_one, one_smul]
  -- the masses of the two derivations and of the observation under the law at the start
  have hleaf : P {dampedLeafS} = ENNReal.ofReal (25821 / 92177) := by
    rw [hP, RootConditioning.derivationMeasure_singleton _ hQ hsub, prob_dampedLeafS, q1]
  have hstem : P {dampedStem} = ENNReal.ofReal (15100 / 92177) := by
    rw [hP, RootConditioning.derivationMeasure_singleton _ hQ hsub, prob_dampedStem, q2, q3]
    norm_num
  have hobs : P {dampedLeafS, dampedStem} = ENNReal.ofReal (40921 / 92177) := by
    rw [hP, dampedWitness_measure_observation hQ hsub, q1, q2, q3]
    norm_num
  have hcount : ∀ T (p : dampedWitness.Production T),
      dampedWitness.expectedCountsUnder (d.posteriorMix P) T p =
        (40921 / 92177)⁻¹ * ((dampedLeafS.useCount ⟨T, p⟩ : ℝ) * (25821 / 92177) +
          (dampedStem.useCount ⟨T, p⟩ : ℝ) * (15100 / 92177)) := by
    intro T p
    rw [expectedCountsUnder_apply, hpost, ProbabilityTheory.cond, lintegral_smul_measure,
      lintegral_insert (by simpa using dampedLeafS_ne_dampedStem), lintegral_singleton,
      hleaf, hstem, hobs, ← VisitationNeumann.useCount_cast, ← VisitationNeumann.useCount_cast,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  set N := dampedWitness.expectedCountsUnder (d.posteriorMix P) with hNdef
  obtain ⟨k00, k01, k02, k10, k11, l00, l01, l02, l10, l11⟩ := dampedWitness_useCounts
  have n00 : N 0 (0 : Fin 3) = 0 := (hcount 0 (0 : Fin 3)).trans (by rw [k00, l00]; norm_num)
  have n01 : N 0 (1 : Fin 3) = 25821 / 40921 :=
    (hcount 0 (1 : Fin 3)).trans (by rw [k01, l01]; norm_num)
  have n02 : N 0 (2 : Fin 3) = 15100 / 40921 :=
    (hcount 0 (2 : Fin 3)).trans (by rw [k02, l02]; norm_num)
  have n10 : N 1 (0 : Fin 2) = 15100 / 40921 :=
    (hcount 1 (0 : Fin 2)).trans (by rw [k10, l10]; norm_num)
  have n11 : N 1 (1 : Fin 2) = 0 := (hcount 1 (1 : Fin 2)).trans (by rw [k11, l11]; norm_num)
  have hR0 : 0 < dampedWitness.ruleMass N 0 := by
    rw [ruleMass_apply, dampedWitness_sum_zero, n00, n01, n02]; norm_num
  have hR1 : 0 < dampedWitness.ruleMass N 1 := by
    rw [ruleMass_apply, dampedWitness_sum_one, n10, n11]; norm_num
  -- the count-system solution at `A`
  have hq : IsProbabilityMeasure (d.posteriorMix P) := hprob
  have hMg := dampedWitness.isGatedClosedShare_countSystemShares_expectedCountsUnder 0 _
    hadm false hm (d.posteriorMix P) hfin
  have hsol := dampedWitness.repricedChargedLfp_countSystemShares_expectedCountsUnder 0 _
    hadm false hm (d.posteriorMix P) hfin
  set E := dampedWitness.countSystemSolution dampedWitnessCharge N with hEdef
  obtain ⟨pw00, pw01, pw02, pw10, pw11⟩ := dampedWitness_prodChargeFun E
  have hrow1 : ∀ m' : dampedWitness.ProdFun, dampedWitness.shareAtCounts dampedWitnessCharge m'
      E N 1 (0 : Fin 2) = 2 ∧
      dampedWitness.shareAtCounts dampedWitnessCharge m' E N 1 (1 : Fin 2) = 0 := by
    intro m'
    constructor
    · refine (dampedWitness.shareAtCounts_of_pos _ _ _ _ hR1 _).trans ?_
      refine (rowShareAt_apply _ _ _ _ _ _).trans ?_
      rw [dampedWitness_sum_one, pw10, pw11, n10, n11,
        (show dampedWitness.n 1 = 2 from Fintype.card_fin 2)]
      norm_num
    · refine (dampedWitness.shareAtCounts_of_pos _ _ _ _ hR1 _).trans ?_
      refine (rowShareAt_apply _ _ _ _ _ _).trans ?_
      rw [n11]
      norm_num
  have hMg' : dampedWitness.IsGatedClosedShare
      (dampedWitness.shareAtCounts dampedWitnessCharge dampedWitnessShares E N) := hMg
  have hE1 : E 1 = 1 := by
    have h := hsol 1 hR1
    change dampedWitness.repricedChargedLfp dampedWitnessCharge
      (dampedWitness.shareAtCounts dampedWitnessCharge dampedWitnessShares E N) 1 = E 1 at h
    rw [← h, repricedChargedLfp_eq,
      (dampedWitness_chargedLfp (m := dampedWitness.shareAtCounts dampedWitnessCharge
        dampedWitnessShares E N) hMg').1]
    change 2 / (dampedWitness.shareAtCounts dampedWitnessCharge dampedWitnessShares E N 1
      (0 : Fin 2) + dampedWitness.shareAtCounts dampedWitnessCharge dampedWitnessShares E N 1
      (1 : Fin 2) / 50) = 1
    rw [(hrow1 _).1, (hrow1 _).2]
    norm_num
  change dampedWitness.shareAtCounts dampedWitnessCharge m0 E N = _
  have h0 : ∀ k : Fin 3, dampedWitness.shareAtCounts dampedWitnessCharge m0 E N 0 k =
      3 * N 0 k * dampedWitness.prodChargeFun dampedWitnessCharge E 0 k /
        (N 0 (0 : Fin 3) * (1 + 2 * E 1) + N 0 (1 : Fin 3) * 50 +
          N 0 (2 : Fin 3) * (50 + E 1)) := by
    intro k
    refine (dampedWitness.shareAtCounts_of_pos _ _ _ _ hR0 _).trans ?_
    refine (rowShareAt_apply _ _ _ _ _ _).trans ?_
    rw [dampedWitness_sum_zero, pw00, pw01, pw02,
      (show dampedWitness.n 0 = 3 from Fintype.card_fin 3)]
    norm_num
  funext R p
  fin_cases R
  · change dampedWitness.shareAtCounts dampedWitnessCharge m0 E N 0 p = dampedWitnessStep 0 p
    rcases dampedWitness_production_zero p with rfl | rfl | rfl
    · rw [h0, n00, t0]; norm_num
    · rw [h0, pw01, n00, n01, n02, hE1, t1]; norm_num
    · rw [h0, pw02, n00, n01, n02, hE1, t2]; norm_num
  · change dampedWitness.shareAtCounts dampedWitnessCharge m0 E N 1 p = dampedWitnessStep 1 p
    rcases dampedWitness_production_one p with rfl | rfl
    · rw [(hrow1 m0).1, t3]
    · rw [(hrow1 m0).2, t4]

/-- **A damped round can lower the fit.** On the damped witness `S → ⟨A⟩⟨A⟩ | ε | ⟨A⟩`, `A → ε | ε`
at the witness charges `(1, 50, 50; 1, 50)`, with every observation the set of derivations avoiding
`⟨A⟩⟨A⟩` and `b` (the two derivations `S → ε` and `S → ⟨A⟩, A → a`), from
`m = (1/2, 3/2, 1; 1/2, 3/2)` (fit `40921/92177`) the EM step is `m⁺ = (0, 171/91, 102/91; 2, 0)`
(fit `1`), whatever the base shares; the damped round `(9/10)m + (1/10)m⁺` has fit
`1665107099/3899563151`, below the fit at `m`; the solved charge at `A` is `200/53` at `m` and
`2000/677` at the damped round, and the draw of `⟨A⟩⟨A⟩` at `S` is `50350/92177` at `m` and
`2208610950/3899563151` at the damped round. -/
theorem damped_round :
    ∀ d : dampedWitness.ObservationData 0,
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
        τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) →
      ∀ m0 : dampedWitness.ProdFun,
        dampedWitness.emStep dampedWitnessCharge m0 d dampedWitnessShares =
            dampedWitnessStep ∧
          dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessShares =
            40921 / 92177 ∧
          dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessStep = 1 ∧
          dampedWitness.emLikelihood dampedWitnessCharge d
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) =
            1665107099 / 3899563151 ∧
          dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessShares 1 = 200 / 53 ∧
          dampedWitness.chargedLfp dampedWitnessCharge
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) 1 =
            2000 / 677 ∧
          dampedWitness.chart dampedWitnessCharge dampedWitnessShares 0 (0 : Fin 3) =
            50350 / 92177 ∧
          dampedWitness.chart dampedWitnessCharge
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) 0
              (0 : Fin 3) = 2208610950 / 3899563151 := by
  intro d hd m0
  have hadm := dampedWitness_isAdmissibleGrammar
  obtain ⟨s0, s1, s2, s3, s4⟩ := dampedWitnessShares_apply
  obtain ⟨t0, t1, t2, t3, t4⟩ := dampedWitnessStep_apply
  set mix : dampedWitness.ProdFun :=
    (9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep with hmixdef
  have u0 : mix 0 (0 : Fin 3) = 9 / 20 := by
    rw [show mix 0 (0 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (0 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (0 : Fin 3) from rfl, s0, t0]; norm_num
  have u1 : mix 0 (1 : Fin 3) = 27 / 20 + 171 / 910 := by
    rw [show mix 0 (1 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (1 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (1 : Fin 3) from rfl, s1, t1]; norm_num
  have u2 : mix 0 (2 : Fin 3) = 9 / 10 + 102 / 910 := by
    rw [show mix 0 (2 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (2 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (2 : Fin 3) from rfl, s2, t2]; norm_num
  have u3 : mix 1 (0 : Fin 2) = 13 / 20 := by
    rw [show mix 1 (0 : Fin 2) = 9 / 10 * dampedWitnessShares 1 (0 : Fin 2) +
      1 / 10 * dampedWitnessStep 1 (0 : Fin 2) from rfl, s3, t3]; norm_num
  have u4 : mix 1 (1 : Fin 2) = 27 / 20 := by
    rw [show mix 1 (1 : Fin 2) = 9 / 10 * dampedWitnessShares 1 (1 : Fin 2) +
      1 / 10 * dampedWitnessStep 1 (1 : Fin 2) from rfl, s4, t4]; norm_num
  have hm := dampedWitnessShares_isShareVector
  have hmix : dampedWitness.IsShareVector mix :=
    dampedWitness_isShareVector (by rw [u0]; norm_num) (by rw [u1]; norm_num)
      (by rw [u2]; norm_num) (by rw [u3]; norm_num) (by rw [u4]; norm_num)
      (by rw [u0, u1, u2]; norm_num) (by rw [u3, u4]; norm_num)
  have hgate : ∀ m : dampedWitness.ProdFun, dampedWitness.IsShareVector m →
      (dampedWitness.cutIf false).IsGatedClosedShare m := fun m hm =>
    IsGatedClosedShare.of_pos (dampedWitness.cutIf_productive false hadm.productive)
      hm.1 hm.2
  -- the start
  obtain ⟨hW1, hW0⟩ := dampedWitness_chargedLfp_shares
  have hfit : dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessShares =
      40921 / 92177 := by
    obtain ⟨c1, c2, c3⟩ := dampedWitness_chart dampedWitnessShares
    rw [dampedWitness_emLikelihood d hd (hgate _ hm), c1, c2, c3, s1, s2, s3, hW0, hW1]
    norm_num
  -- the damped round
  obtain ⟨v1, v0⟩ := dampedWitness_chargedLfp (hgate _ hmix)
  have hV1 : dampedWitness.chargedLfp dampedWitnessCharge mix 1 = 2000 / 677 := by
    rw [v1, u3, u4]; norm_num
  have hV0 : dampedWitness.chargedLfp dampedWitnessCharge mix 0 =
      101720073000 / 3899563151 := by
    rw [v0, u0, u1, u2, hV1]; norm_num
  have hfitmix : dampedWitness.emLikelihood dampedWitnessCharge d mix =
      1665107099 / 3899563151 := by
    obtain ⟨c1, c2, c3⟩ := dampedWitness_chart mix
    rw [dampedWitness_emLikelihood d hd (hgate _ hmix), c1, c2, c3, u1, u2, u3, hV0, hV1]
    norm_num
  -- the step
  have hfed : dampedWitness.IsFed dampedWitnessCharge d dampedWitnessShares :=
    dampedWitness.isFed_arm_of_isShareVector hadm false d hm
  have hstep := emStep_dampedWitnessShares d hd
  -- the fit after the step
  have hpfed := dampedWitness.isFed_arm_emStep hadm false hm d hfed
  change dampedWitness.IsFed dampedWitnessCharge d
    (dampedWitness.emStep dampedWitnessCharge dampedWitnessShares d dampedWitnessShares) at hpfed
  rw [hstep] at hpfed
  have hpg : (dampedWitness.cutIf false).IsGatedClosedShare dampedWitnessStep :=
    ⟨hpfed.isClosedShare.1, hpfed.isClosedShare.2, hpfed.productive⟩
  obtain ⟨x1, x0⟩ := dampedWitness_chargedLfp hpg
  have hX1 : dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessStep 1 = 1 := by
    rw [x1, t3, t4]; norm_num
  have hX0 : dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessStep 0
      = 13650 / 271 := by
    rw [x0, t0, t1, t2, hX1]; norm_num
  have hfitstep : dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessStep = 1 := by
    obtain ⟨c1, c2, c3⟩ := dampedWitness_chart dampedWitnessStep
    rw [dampedWitness_emLikelihood d hd hpg, c1, c2, c3, t1, t2, t3, hX0, hX1]
    norm_num
  refine ⟨hstep m0, hfit, hfitstep, hfitmix, hW1, hV1, ?_, ?_⟩
  · rw [dampedWitness_chart_branch, s0, hW0, hW1]; norm_num
  · rw [dampedWitness_chart_branch, u0, hV0, hV1]; norm_num

end Damped

end ShareEMWitness

end PricedGrammars

/-! ### The local maximisation step -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LocalRoundWitness

open Skeleton BranchingDivergence DerivationLaw PooledWitness ShareEMWitness

/-- The three-node derivation of the branching skeleton counts the branching production once. -/
theorem derivProductionCount_true_cherryTree :
    derivProductionCount treeSkeleton (R := ()) true cherryTree = 1 := by
  rw [cherryTree]
  erw [CountFlow.derivProductionCount_node]
  rw [sum_offspring_true]
  change productionIndicator treeSkeleton (R := ()) true () true +
    (derivProductionCount treeSkeleton (R := ()) true leafTree +
    derivProductionCount treeSkeleton (R := ()) true leafTree) = 1
  rw [derivProductionCount_true_leafTree]
  simp [productionIndicator]

/-- The three-node derivation of the branching skeleton counts the terminating production twice. -/
theorem derivProductionCount_false_cherryTree :
    derivProductionCount treeSkeleton (R := ()) false cherryTree = 2 := by
  rw [cherryTree]
  erw [CountFlow.derivProductionCount_node]
  rw [sum_offspring_true]
  change productionIndicator treeSkeleton (R := ()) false () true +
    (derivProductionCount treeSkeleton (R := ()) false leafTree +
    derivProductionCount treeSkeleton (R := ()) false leafTree) = 2
  rw [derivProductionCount_false_leafTree]
  have h : productionIndicator treeSkeleton (R := ()) false () true = 0 := by
    simp only [productionIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    injection h with _ h2
    exact Bool.false_ne_true h2.symm
  rw [h]
  norm_num

/-- At the unit charge the subtree charges of the three-node derivation of the branching skeleton
sum to `5`. -/
theorem derivFringeTotal_cherryTree :
    derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () cherryTree
      = 5 := by
  rw [cherryTree]
  erw [derivFringeTotal_node]
  rw [sum_offspring_true, if_pos rfl, ← cherryTree, accumulatedCharge_cherryTree]
  change 3 + (derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
    leafTree + derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
    leafTree) = 5
  rw [derivFringeTotal_leafTree]
  norm_num

/-- The probability of the three-node derivation of the branching skeleton under rows `Q` is
`Q(⟨S⟩⟨S⟩)·Q(ε)²`. -/
theorem prob_cherryTree (Q : treeSkeleton.ProdFun) :
    cherryTree.prob Q = Q () true * Q () false ^ 2 := by
  have ht : cherryTree.useCount ⟨(), true⟩ = 1 := by
    have h : (cherryTree.useCount ⟨(), true⟩ : ℝ≥0∞) = 1 :=
      (VisitationNeumann.useCount_cast _ _).trans derivProductionCount_true_cherryTree
    exact_mod_cast h
  have hf : cherryTree.useCount ⟨(), false⟩ = 2 := by
    have h : (cherryTree.useCount ⟨(), false⟩ : ℝ≥0∞) = 2 :=
      (VisitationNeumann.useCount_cast _ _).trans derivProductionCount_false_cherryTree
    exact_mod_cast h
  rw [Derivation.prob_eq_prod_pow_useCount, Fintype.prod_unique]
  change ∏ p : Bool, Q () p ^ cherryTree.useCount ⟨(), p⟩ = _
  rw [Fintype.prod_bool, ht, hf, pow_one]


/-- The law at a gated closed share vector of the branching skeleton, at the unit charge, is the
derivation law of its output, a proper subcritical row assignment. -/
theorem tree_law {m : treeSkeleton.ProdFun} (hm : (treeSkeleton.cutIf false).IsGatedClosedShare m) :
    ∃ hQ : treeSkeleton.IsProperLaw (treeSkeleton.chart treeSkeleton.unitCharge m),
      treeSkeleton.IsSubcriticalLaw (treeSkeleton.chart treeSkeleton.unitCharge m) ∧
      treeSkeleton.repricedMeasure treeSkeleton.unitCharge m () =
        treeSkeleton.derivationMeasure _ hQ () := by
  obtain ⟨-, -, hQ, -, hsub⟩ := cutIf_repricedOutput_pricing treeSkeleton
    false (γ := treeSkeleton.unitCharge) (fun _ _ => one_pos)
    (m := m) ⟨hm.nonneg, hm.share⟩ hm.productive
  exact ⟨hQ, hsub, rowsMeasure_of_isProperLaw _ _ _ hQ⟩

/-- **The fit with the three-node derivation observed**: on the branching skeleton at the unit
charge, at a gated closed share vector with output `Q`, it is `Q(⟨S⟩⟨S⟩)·Q(ε)²`. -/
theorem tree_emLikelihood (d : treeSkeleton.ObservationData ())
    (hd : ∀ i, (d.obs i).carrier = {cherryTree}) {m : treeSkeleton.ProdFun}
    (hm : (treeSkeleton.cutIf false).IsGatedClosedShare m) :
    treeSkeleton.emLikelihood treeSkeleton.unitCharge d m =
      treeSkeleton.chart treeSkeleton.unitCharge m () true *
        treeSkeleton.chart treeSkeleton.unitCharge m () false ^ 2 := by
  obtain ⟨hQ, hsub, hP⟩ := tree_law hm
  have h0 : 0 ≤ treeSkeleton.chart treeSkeleton.unitCharge m () true *
      treeSkeleton.chart treeSkeleton.unitCharge m () false ^ 2 :=
    mul_nonneg (hQ.1 () true) (sq_nonneg _)
  rw [emLikelihood_eq, ObservationData.observationLikelihood_eq, hP]
  simp_rw [hd, RootConditioning.derivationMeasure_singleton treeSkeleton hQ hsub, prob_cherryTree,
    ENNReal.toReal_ofReal h0]
  exact prod_rpow_weight d h0

/-- The share map of the branching skeleton, at the unit charge and any base shares, at the counts
`(1, 2)` (the branching production first), read at a constant state `x`: `(2(1 + 2x)/(3 + 2x), 4/(3
+ 2x))`. -/
theorem shareAtCounts_cherry (m0 : treeSkeleton.ProdFun) {f : Unit → ℝ} {x : ℝ} (hf : f () = x) :
    treeSkeleton.shareAtCounts treeSkeleton.unitCharge m0 f
        (fun _ p => cond (show Bool from p) 1 2) =
      fun _ p => cond (show Bool from p) (2 * (1 + 2 * x) / (3 + 2 * x)) (4 / (3 + 2 * x)) := by
  have hf' : f = fun _ => x := funext fun _ => hf
  subst hf'
  have hR : 0 < treeSkeleton.ruleMass (fun _ p => cond (show Bool from p) (1 : ℝ) 2) () := by
    rw [ruleMass_apply]
    change (0 : ℝ) < ∑ p : Bool, cond p (1 : ℝ) 2
    rw [Fintype.sum_bool]
    norm_num
  have hw : ∀ p : Bool, treeSkeleton.prodChargeFun treeSkeleton.unitCharge (fun _ => x) () p =
      if p then 1 + 2 * x else 1 := prodCharge_eq x
  funext R p
  cases R
  rw [treeSkeleton.shareAtCounts_of_pos _ m0 _ _ hR, rowShareAt_apply, treeSkeleton_n]
  change (2 : ℝ) * cond p (1 : ℝ) 2 * _ / ∑ p' : Bool, cond p' (1 : ℝ) 2 * _ = _
  rw [Fintype.sum_bool]
  have e1 := hw true
  have e2 := hw false
  simp only [if_true, Bool.false_eq_true, if_false] at e1 e2
  rw [e1, e2]
  have hs : cond true (1 : ℝ) 2 * (1 + 2 * x) + cond false 1 2 * 1 = 3 + 2 * x := by
    simp only [cond_true, cond_false]; ring
  rw [hs]
  cases (show Bool from p)
  · rw [e2]; simp only [cond_false]; norm_num
  · rw [e1]; simp only [cond_true, mul_one]

/-- A strictly positive pair with sum `2` is a share vector of the branching skeleton. -/
theorem isShareVector_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2) :
    treeSkeleton.IsShareVector (fun _ p => cond (show Bool from p) a b) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases (show Bool from p)
    · exact hb
    · exact ha
  · cases R
    rw [treeSkeleton_n]
    change ∑ p : Bool, cond p a b = ((2 : ℕ) : ℝ)
    rw [Fintype.sum_bool]
    exact_mod_cast hab

/-- **The output at a strictly positive share vector** `(a, b)` of the branching skeleton, at the
unit charge: if `y > 0` solves `y·(a/(1 + 2y) + b) = 2`, it is the solved charge, and the output is
`(a·y/(2(1 + 2y)), b·y/2)`. -/
theorem chart_pair {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2) (hy : 0 < y)
    (h : y * (a / (1 + 2 * y) + b) = 2) :
    treeSkeleton.chargedLfp treeSkeleton.unitCharge (fun _ p => cond (show Bool from p) a b) =
      (fun _ => y) ∧
    treeSkeleton.chart treeSkeleton.unitCharge (fun _ p => cond (show Bool from p) a b) =
      fun _ p => cond (show Bool from p) (a * y / (2 * (1 + 2 * y))) (b * y / 2) := by
  have hsv := isShareVector_pair ha hb hab
  have hW : treeSkeleton.chargedLfp treeSkeleton.unitCharge
      (fun _ p => cond (show Bool from p) a b) = fun _ => y := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos) hsv.1
      ⟨fun _ => hy.le, fun R => ?_⟩
    cases R
    change (treeSkeleton.n () : ℝ) / ∑ p : Bool, cond p a b *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => y) (R := ()) p)⁻¹ = y
    rw [treeSkeleton_n, Fintype.sum_bool, prodCharge_eq, prodCharge_eq]
    simp only [cond_true, cond_false, if_true, Bool.false_eq_true, if_false, inv_one, mul_one]
    rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
    exact_mod_cast h.symm
  refine ⟨hW, ?_⟩
  funext R p
  cases R
  rw [chart_eq, pricingOutput_apply, hW, treeSkeleton_n]
  erw [prodCharge_eq]
  cases (show Bool from p) <;> simp

/-- **The local maximisation step can lower the fit.** On the branching skeleton
`S → ⟨S⟩⟨S⟩ | ε` at the unit charge, with every observation the three-node derivation alone, at any
base shares `m⁰` and with shares written `⟨S⟩⟨S⟩` first: from every fed share vector the EM step is
`(14/9, 4/9)`, and the local maximisation step of the same posterior mixture is `(26/19, 12/19)`;
both are fed; the fit is `4/27` at the first and strictly below `4/27` at the second. In particular
the local step taken from `(14/9, 4/9)` strictly lowers the fit. -/
theorem localMStep_lowers_fit (d : treeSkeleton.ObservationData ())
    (hd : ∀ i, (d.obs i).carrier = {cherryTree}) (m0 : treeSkeleton.ProdFun) :
    (∀ m, treeSkeleton.IsFed treeSkeleton.unitCharge d m →
      treeSkeleton.emStep treeSkeleton.unitCharge m0 d m =
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) ∧
        treeSkeleton.localMStep treeSkeleton.unitCharge m0
            (d.posteriorMix (treeSkeleton.repricedMeasure treeSkeleton.unitCharge m ())) =
          fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) ∧
    treeSkeleton.IsFed treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) ∧
    treeSkeleton.IsFed treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) ∧
    treeSkeleton.emLikelihood treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) = 4 / 27 ∧
    treeSkeleton.emLikelihood treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) < 4 / 27 := by
  have hadm := isAdmissibleGrammar_unitCharge
  have hsv1 := isShareVector_pair (a := 14 / 9) (b := 4 / 9) (by norm_num) (by norm_num)
    (by norm_num)
  have hsv2 := isShareVector_pair (a := 26 / 19) (b := 12 / 19) (by norm_num) (by norm_num)
    (by norm_num)
  have hg : ∀ {m : treeSkeleton.ProdFun}, treeSkeleton.IsShareVector m →
      (treeSkeleton.cutIf false).IsGatedClosedShare m := fun hm =>
    IsGatedClosedShare.of_pos (treeSkeleton.cutIf_productive false hadm.productive) hm.1 hm.2
  obtain ⟨hW1, hc1⟩ := chart_pair (a := 14 / 9) (b := 4 / 9) (y := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun m hm => ?_, treeSkeleton.isFed_arm_of_isShareVector hadm false d hsv1,
    treeSkeleton.isFed_arm_of_isShareVector hadm false d hsv2, ?_, ?_⟩
  · obtain ⟨hgm, hobs⟩ := (treeSkeleton.isFed_arm_iff false treeSkeleton.unitCharge d m).1 hm
    obtain ⟨hQ, hsub, hP⟩ := tree_law hgm
    set P := treeSkeleton.repricedMeasure treeSkeleton.unitCharge m () with hPdef
    have hPf : IsFiniteMeasure P := by
      rw [hP]; have := isProbabilityMeasure_derivationMeasure hQ hsub (); infer_instance
    have hpost : d.posteriorMix P = Measure.dirac cherryTree := by
      rw [ObservationData.posteriorMix_eq]
      have hterm : ∀ i, P[|(d.obs i).carrier] = Measure.dirac cherryTree := fun i => by
        have h := hobs i
        change 0 < P (d.obs i).carrier at h
        rw [hd i] at h ⊢
        exact cond_singleton_eq_dirac P h.ne' (measure_ne_top P _)
      simp_rw [hterm, ← Finset.sum_smul]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (d.weight_pos i).le), d.weight_sum,
        ENNReal.ofReal_one, one_smul]
    have hN : treeSkeleton.expectedCountsUnder (Measure.dirac cherryTree) =
        fun _ p => cond (show Bool from p) 1 2 := by
      funext R p
      cases R
      rw [expectedCountsUnder_apply, lintegral_dirac]
      cases (show Bool from p)
      · rw [derivProductionCount_false_cherryTree]; rfl
      · rw [derivProductionCount_true_cherryTree]; rfl
    have hR : treeSkeleton.ruleMass (treeSkeleton.expectedCountsUnder
        (Measure.dirac cherryTree)) () = 3 := by
      rw [hN]
      change ∑ p : Bool, cond p (1 : ℝ) 2 = 3
      rw [Fintype.sum_bool]
      norm_num
    have hq : treeSkeleton.HasFiniteMeanSize (Measure.dirac cherryTree) := by
      rw [HasFiniteMeanSize, lintegral_dirac]
      exact ENNReal.natCast_ne_top _
    constructor
    · change treeSkeleton.mStep treeSkeleton.unitCharge m0 (d.posteriorMix P) = _
      rw [hpost]
      refine (treeSkeleton.eq_mStep_of_proportional () treeSkeleton.unitCharge hadm false m0 _ hq
        (hg hsv1) (fun R _ => ⟨2 / 9, fun p => ?_⟩) (fun R hR' => ?_)).symm
      · cases R
        change cond (show Bool from p) (14 / 9 : ℝ) (4 / 9) = 2 / 9 *
          (treeSkeleton.expectedCountsUnder (Measure.dirac cherryTree) () p *
            treeSkeleton.prodCharge treeSkeleton.unitCharge
              (treeSkeleton.chargedLfp treeSkeleton.unitCharge
                (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9))) (R := ()) p)
        rw [hN, hW1]
        erw [prodCharge_eq]
        cases (show Bool from p) <;> norm_num
      · cases R
        exact absurd (by rw [hR]; norm_num) hR'
    · rw [hpost]
      have hx : treeSkeleton.expectedPooledCharge treeSkeleton.unitCharge
          (Measure.dirac cherryTree) () = 5 / 3 := by
        rw [expectedPooledCharge, hR, expectedSubtreeCharge, lintegral_dirac,
          derivFringeTotal_cherryTree]
        norm_num
      rw [localMStep, hN]
      refine (shareAtCounts_cherry m0 hx).trans ?_
      funext _ p
      cases (show Bool from p) <;> norm_num
  · rw [tree_emLikelihood d hd (hg hsv1), hc1]
    norm_num
  · set y : ℝ := (19 + √1273) / 24 with hydef
    have hs : √1273 ^ 2 = 1273 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ √1273 := Real.sqrt_nonneg _
    have hy : 0 < y := by positivity
    have hy2 : 12 * y ^ 2 - 19 * y - 19 = 0 := by rw [hydef]; nlinarith
    obtain ⟨-, hc2⟩ := chart_pair (a := 26 / 19) (b := 12 / 19) (y := y) (by norm_num)
      (by norm_num) (by norm_num) hy (by field_simp; nlinarith)
    have hQ := (tree_law (hg hsv2)).choose
    have hsum := hQ.2 ()
    rw [show ∑ p : treeSkeleton.Production (), treeSkeleton.chart treeSkeleton.unitCharge
      (fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) () p = _ + _ from
        Fintype.sum_bool _, hc2] at hsum
    rw [tree_emLikelihood d hd (hg hsv2), hc2]
    simp only [cond_true, cond_false] at hsum ⊢
    set z : ℝ := 12 / 19 * y / 2 with hzdef
    have hz0 : 0 < z := by positivity
    have hz : z ≠ 2 / 3 := by
      intro h
      have : y = 19 / 9 := by rw [hzdef] at h; linarith
      rw [this] at hy2
      norm_num at hy2
    have h1 : 26 / 19 * y / (2 * (1 + 2 * y)) = 1 - z := by linarith
    rw [h1]
    have hsq : 0 < (z - 2 / 3) ^ 2 := by positivity
    nlinarith [mul_pos hsq (by linarith : (0 : ℝ) < z + 1 / 3)]

end LocalRoundWitness

end PricedGrammars
