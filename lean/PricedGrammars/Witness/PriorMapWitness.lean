/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PerTreeRatioWitness
public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.PriorMapEstimate
import PricedGrammars.Estimation.PseudoShareSafety
import PricedGrammars.Estimation.RecencyWeightWitness
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.ShareEMWitnesses
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Witness: pseudo-counts that conserve flow

On the one-rule grammar `S → ⟨S,S⟩ | ⟨⟩` (`BranchingDivergence.treeSkeleton`, the binary production
`true` listed first) at the unit charge, the base shares `(14/9, 4/9)` price the rows `(1/3, 2/3)`
and have expected uses `(1, 2)` (three visits per derivation). For a corpus with counts `(0, 1)`
(the one-node derivation `S → ⟨⟩`, total weight one) at strength one, the augmented counts are
`(1, 3)`, a flow with root mass `2`; the MAP estimate is `(5/4, 3/4)`, with output rows
`(1/4, 3/4)` and expected size `2`. By contrast the critical row `(1/2, 1/2)` is the output of no
share vector at any positive charge, on either arm.

It illustrates `Skeleton.Corpus.conservesFlow_augmentedCount` of `PriorMapEstimate` on one
grammar: the augmented counts `(1, 3)` conserve flow.

## Main results

* `PriorMapWitness.chart_base`, `PriorMapWitness.drawnUses_base`, `PriorMapWitness.chart_map` —
  the outputs and expected uses at the unit charge;
* `PriorMapWitness.count_leafCorpus`, `PriorMapWitness.totalWeight_eq_one` — a corpus with counts
  `(0, 1)` exists and every such corpus has total weight one;
* `PriorMapWitness.prior_map_witness` — the whole witness, on the full arm at strength one.
* `PriorMapWitness.mapEstimate_zero_limit_ne_base` — on the return grammar
  `PriorMapWitness.returnSkeleton`, `S → ⟨B⟩ | a`, `B → ⟨S⟩ | b`, observed as `S → a`: as the
  strength tends to zero the shares at the unvisited `B` tend to a limit that is not the base's row
  there.

## Modeling decisions

* The skeleton is the `BranchingDivergence.treeSkeleton`; shares and rows are written as
  `cond` on the production, binary production first.
* "The corpus of the one derivation `S → ⟨⟩`" is read as every corpus with counts `(0, 1)`.
* The expected size is the lower integral of `DerivationLaw.nodeCount` under the law of the
  MAP estimate.

## Scope

This module works two hand-built grammars at the unit charge on the full arm (the critical row at
every positive charge, on either arm), `S → ⟨S,S⟩ | ⟨⟩` at strength one and the return grammar as
the strength tends to zero; they illustrate the general results of
`PricedGrammars.Estimation.PriorMapEstimate`, and nothing here is a result about every admissible
grammar. The contrast row is stated only as a non-output of share vectors; no row is formed from
counts.

## Tags

witness, prior, pseudo-counts, MAP estimate
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace PriorMapWitness

open Skeleton BranchingDivergence PooledWitness

/-- The base shares `(14/9, 4/9)` (binary production first) are a share vector of `S → ⟨S,S⟩ | ⟨⟩`.
-/
theorem isShareVector_base :
    treeSkeleton.IsShareVector (fun _ p => cond (show Bool from p) (14 / 9 : ℝ) (4 / 9)) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases (show Bool from p) <;> norm_num
  · cases R
    rw [treeSkeleton_n]
    change ∑ p : Bool, cond p (14 / 9 : ℝ) (4 / 9) = ((2 : ℕ) : ℝ)
    rw [Fintype.sum_bool]
    norm_num

/-- The shares `(5/4, 3/4)` (binary production first) are a share vector of `S → ⟨S,S⟩ | ⟨⟩`. -/
theorem isShareVector_map :
    treeSkeleton.IsShareVector (fun _ p => cond (show Bool from p) (5 / 4 : ℝ) (3 / 4)) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases (show Bool from p) <;> norm_num
  · cases R
    rw [treeSkeleton_n]
    change ∑ p : Bool, cond p (5 / 4 : ℝ) (3 / 4) = ((2 : ℕ) : ℝ)
    rw [Fintype.sum_bool]
    norm_num

/-- On `S → ⟨S,S⟩ | ⟨⟩` at the unit charge the base shares `(14/9, 4/9)` have output rows
`(1/3, 2/3)`, binary production first. -/
theorem chart_base :
    treeSkeleton.chart treeSkeleton.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) =
      fun _ p => cond (show Bool from p) (1 / 3) (2 / 3) := by
  set m : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) (14 / 9) (4 / 9) with hmdef
  have hfix : treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge m (fun _ => 3) := by
    refine ⟨fun _ => by norm_num, fun R => ?_⟩
    cases R
    change ((treeSkeleton.n () : ℝ) /
      ∑ p : Bool, cond p (14 / 9 : ℝ) (4 / 9) *
        (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => (3 : ℝ)) (R := ()) p)⁻¹) = 3
    rw [treeSkeleton_n, Fintype.sum_bool,
      prodCharge_eq, prodCharge_eq]
    norm_num
  have hW : treeSkeleton.chargedLfp treeSkeleton.unitCharge m = fun _ => 3 :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      isShareVector_base.1 hfix
  funext R p
  cases R
  rw [chart_eq, pricingOutput_apply, hW, treeSkeleton_n]
  cases (show Bool from p) <;> norm_num [hmdef, prodCharge, unitCharge, treeSkeleton]

/-- On `S → ⟨S,S⟩ | ⟨⟩` at the unit charge the shares `(5/4, 3/4)` have output rows `(1/4, 3/4)`,
binary production first. -/
theorem chart_map :
    treeSkeleton.chart treeSkeleton.unitCharge
        (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) =
      fun _ p => cond (show Bool from p) (1 / 4) (3 / 4) := by
  set m : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) (5 / 4) (3 / 4) with hmdef
  have hW : treeSkeleton.chargedLfp treeSkeleton.unitCharge m = fun _ => 2 :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      isShareVector_map.1 ShareEMWitness.tree_isNonnegFixedPoint
  funext R p
  cases R
  rw [chart_eq, pricingOutput_apply, hW, treeSkeleton_n]
  cases (show Bool from p) <;> norm_num [hmdef, prodCharge, unitCharge, treeSkeleton]

/-- On `S → ⟨S,S⟩ | ⟨⟩` at the unit charge the expected uses of the base `(14/9, 4/9)` on the full
arm are `(1, 2)`, binary production first: the base visits the rule `3` times per derivation. -/
theorem drawnUses_base :
    treeSkeleton.drawnUses false treeSkeleton.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) () =
      fun _ p => cond (show Bool from p) 1 2 := by
  set m : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) (14 / 9) (4 / 9) with hmdef
  set v := treeSkeleton.drawnTreeLawVisitation false treeSkeleton.unitCharge m () () with hvdef
  have hc : treeSkeleton.chart treeSkeleton.unitCharge m =
      fun _ p => cond (show Bool from p) (1 / 3) (2 / 3) := chart_base
  have hU : ∀ p : Bool, treeSkeleton.drawnUses false treeSkeleton.unitCharge m () () p =
      v * cond p (1 / 3) (2 / 3) := fun p =>
    congrArg (fun Q : treeSkeleton.ProdFun => v * Q () p) hc
  have hbal :=
    (conservesFlow_drawnUses isAdmissibleGrammar_unitCharge false isShareVector_base).balance ()
  have h1 : treeSkeleton.ruleMass (treeSkeleton.drawnUses false treeSkeleton.unitCharge m ()) ()
      = v := by
    change ∑ p : Bool, treeSkeleton.drawnUses false treeSkeleton.unitCharge m () () p = v
    simp only [Fintype.sum_bool, hU, cond_true, cond_false]
    ring
  have h2 : treeSkeleton.countInflow
      (treeSkeleton.drawnUses false treeSkeleton.unitCharge m ()) () = 2 * (v / 3) := by
    change ∑ T : Unit, ∑ p : Bool, treeSkeleton.drawnUses false treeSkeleton.unitCharge m () T p *
      ((if p then 2 else 0 : ℕ) : ℝ) = _
    simp only [Fintype.sum_unique, Fintype.sum_bool, hU]
    norm_num
    ring
  rw [h1, h2, Pi.single_eq_same] at hbal
  have hv : v = 3 := by linarith
  funext R p
  cases R
  revert p
  change ∀ p : Bool, treeSkeleton.drawnUses false treeSkeleton.unitCharge m () () p = cond p 1 2
  intro p
  rw [hU, hv]
  cases p <;> norm_num

/-- The one-node derivation `S → ⟨⟩` of `S → ⟨S,S⟩ | ⟨⟩` as a one-derivation corpus has counts
`(0, 1)`, binary production first. -/
theorem count_leafCorpus :
    (Corpus.unweighted ![leafTree]).count = fun _ p => cond (show Bool from p) 0 1 := by
  have ht : leafTree.useCount ⟨(), true⟩ = 0 := by
    exact_mod_cast (VisitationNeumann.useCount_cast true leafTree).trans
      derivProductionCount_true_leafTree
  have hf : leafTree.useCount ⟨(), false⟩ = 1 := by
    exact_mod_cast (VisitationNeumann.useCount_cast false leafTree).trans
      derivProductionCount_false_leafTree
  funext R p
  cases R
  revert p
  change ∀ p : Bool, (Corpus.unweighted ![leafTree]).count () p = cond p 0 1
  intro p
  refine (count_unweighted_single leafTree () p).trans ?_
  cases p
  · simp [hf]
  · simp [ht]

/-- A corpus of `S → ⟨S,S⟩ | ⟨⟩` with counts `(0, 1)`, binary production first, has total weight
one. -/
theorem totalWeight_eq_one (c : treeSkeleton.Corpus ())
    (hc : c.count = fun _ p => cond (show Bool from p) 0 1) : c.totalWeight = 1 := by
  have hbal := (Corpus.conservesFlow_count c).balance ()
  have h1 : treeSkeleton.ruleMass c.count () = 1 := by
    rw [hc]
    change ∑ p : Bool, cond p (0 : ℝ) 1 = 1
    simp
  have h2 : treeSkeleton.countInflow c.count () = 0 := by
    rw [hc]
    change ∑ T : Unit, ∑ p : Bool, cond p (0 : ℝ) 1 * ((if p then 2 else 0 : ℕ) : ℝ) = 0
    simp
  rw [h1, h2, Corpus.rootMass_eq_single, Pi.single_eq_same] at hbal
  linarith

/-- **Witness: pseudo-counts that conserve flow.** On `S → ⟨S,S⟩ | ⟨⟩` at the unit charge on the
full arm, the base `(14/9, 4/9)` has output rows `(1/3, 2/3)` and expected uses `(1, 2)`; a corpus
with counts `(0, 1)` exists, and for each such corpus at strength one the augmented counts are
`(1, 3)`, which conserve flow with root mass `2`, the MAP estimate has output rows `(1/4, 3/4)` and
expected size `2`, and it is `(5/4, 3/4)`. The critical row `(1/2, 1/2)` is the output of no share
vector at any positive charge, on either arm (binary production listed first throughout). -/
theorem prior_map_witness :
    treeSkeleton.chart treeSkeleton.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) =
      (fun _ p => cond (show Bool from p) (1 / 3) (2 / 3)) ∧
    treeSkeleton.drawnUses false treeSkeleton.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) () =
      (fun _ p => cond (show Bool from p) 1 2) ∧
    (∃ c : treeSkeleton.Corpus (), c.count = fun _ p => cond (show Bool from p) 0 1) ∧
    (∀ c : treeSkeleton.Corpus (), c.count = (fun _ p => cond (show Bool from p) 0 1) →
      c.augmentedCount false treeSkeleton.unitCharge
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1 =
        (fun _ p => cond (show Bool from p) 1 3) ∧
      treeSkeleton.ConservesFlow (fun _ p => cond (show Bool from p) 1 3) (fun _ => 2) ∧
      treeSkeleton.drawnChart false treeSkeleton.unitCharge
          (c.mapEstimate false treeSkeleton.unitCharge
            (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1) =
        (fun _ p => cond (show Bool from p) (1 / 4) (3 / 4)) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge
            (c.mapEstimate false treeSkeleton.unitCharge
              (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1) () = 2 ∧
      c.mapEstimate false treeSkeleton.unitCharge
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1 =
        (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4))) ∧
    ∀ (cut : Bool) (γ m : treeSkeleton.ProdFun), treeSkeleton.IsPositiveCharge γ →
      treeSkeleton.IsShareVector m → treeSkeleton.drawnChart cut γ m ≠ fun _ _ => 1 / 2 := by
  refine ⟨chart_base, drawnUses_base, ⟨_, count_leafCorpus⟩, fun c hc => ?_,
    drawnChart_ne_half⟩
  have hadm := isAdmissibleGrammar_unitCharge
  set m0 : treeSkeleton.ProdFun := fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)
    with hm0def
  have htw := totalWeight_eq_one c hc
  have hU : treeSkeleton.drawnUses false treeSkeleton.unitCharge m0 () =
      fun _ p => cond (show Bool from p) 1 2 := drawnUses_base
  have hN : c.augmentedCount false treeSkeleton.unitCharge m0 1 =
      fun _ p => cond (show Bool from p) 1 3 := by
    funext R p
    cases R
    rw [Corpus.augmentedCount_apply, priorCounts_apply, hU, hc]
    revert p
    change ∀ p : Bool, cond p (0 : ℝ) 1 + 1 * cond p 1 2 = cond p 1 3
    intro p
    cases p <;> norm_num
  have hmass : treeSkeleton.ruleMass (c.augmentedCount false treeSkeleton.unitCharge m0 1) () =
      4 := by
    rw [hN]
    change ∑ p : Bool, cond p (1 : ℝ) 3 = 4
    simp only [Fintype.sum_bool, cond_true, cond_false]
    norm_num
  have hchart : treeSkeleton.drawnChart false treeSkeleton.unitCharge
      (c.mapEstimate false treeSkeleton.unitCharge m0 1) =
      fun _ p => cond (show Bool from p) (1 / 4) (3 / 4) := by
    rw [← c.countRatio_augmentedCount_eq_drawnChart hadm false isShareVector_base one_pos]
    funext R p
    cases R
    rw [hmass, hN]
    revert p
    change ∀ p : Bool, cond p (1 : ℝ) 3 / 4 = cond p (1 / 4) (3 / 4)
    intro p
    cases p <;> norm_num
  have hmap := c.isShareVector_mapEstimate hadm false isShareVector_base one_pos
  refine ⟨hN, ⟨fun _ p => ?_, fun _ => by norm_num, fun R => ?_⟩, hchart, ?_, ?_⟩
  · revert p
    change ∀ p : Bool, (0 : ℝ) ≤ cond p 1 3
    intro p
    cases p <;> norm_num
  · cases R
    change ∑ p : Bool, cond p (1 : ℝ) 3 =
      2 + ∑ T : Unit, ∑ p : Bool, cond p (1 : ℝ) 3 * ((if p then 2 else 0 : ℕ) : ℝ)
    simp only [Fintype.sum_bool, Fintype.sum_unique, cond_true, cond_false]
    norm_num
  · rw [lintegral_nodeCount_eq_sum_lintegral_useCount, Fintype.sum_sigma]
    simp only [Fintype.sum_unique]
    rw [Finset.sum_congr rfl fun p _ =>
      c.lintegral_useCount_mapEstimate hadm false isShareVector_base one_pos () p, hN, htw]
    change ∑ p : Bool, ENNReal.ofReal (cond p (1 : ℝ) 3 / (1 + 1)) = 2
    simp only [Fintype.sum_bool, cond_true, cond_false]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · refine ChargedChartBijection.injOn_chart (γ := treeSkeleton.unitCharge)
      treeSkeleton_productive (fun _ _ => one_pos) hmap isShareVector_map ?_
    exact (drawnChart_false _ _ _).symm.trans (hchart.trans chart_map.symm)

/-- **The return grammar** `S → ⟨B⟩ | a`, `B → ⟨S⟩ | b` on `Fin 2` (`S = 0`, `B = 1`): at
either rule the production `true` references the other rule once, and `false` references nothing. -/
def returnSkeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S = R then 0 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The return grammar is admissible from `S` at the unit charge. -/
theorem returnSkeleton_isAdmissibleGrammar :
    returnSkeleton.IsAdmissibleGrammar 0 returnSkeleton.unitCharge where
  preconditioned S := by
    fin_cases S
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step (G := returnSkeleton) (used := fun _ _ => True)
        CountFlow.UsedReaches.refl (true : Bool) trivial (by decide)
  productive R := IsProductive.step (R := R) (false : Bool) fun S h => absurd rfl h
  activeCharge := fun _ _ _ => one_pos

/-- The one-node derivation `S → a` of the return grammar as a one-derivation corpus uses `S → a`
once and nothing else. -/
theorem exists_corpus_return : ∃ c : returnSkeleton.Corpus 0, c.count =
    fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0 := by
  let leaf : returnSkeleton.Derivation 0 := .node (false : Bool) fun _ k => k.elim0
  refine ⟨Corpus.unweighted ![leaf], funext fun R => funext fun p => ?_⟩
  have h : leaf.uses = {(⟨0, (false : Bool)⟩ : Σ R, returnSkeleton.Production R)} :=
    (Derivation.uses_node (G := returnSkeleton) _ _).trans
      (congrArg (Multiset.cons _) (Finset.sum_eq_zero fun k _ => k.2.elim0))
  refine (count_unweighted_single leaf R p).trans ?_
  unfold Derivation.useCount
  rw [h]
  split_ifs with hq
  · obtain ⟨rfl, hp⟩ := hq
    obtain rfl : p = (false : Bool) := hp
    exact congrArg Nat.cast (@Multiset.count_singleton_self _ (_) _) |>.trans Nat.cast_one
  · refine congrArg Nat.cast ((@Multiset.count_eq_zero _ (_) _ _).2 fun hm => hq ?_)
      |>.trans Nat.cast_zero
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 (Multiset.mem_singleton.1 hm)
    exact ⟨rfl, eq_of_heq hp⟩

/-- **As the prior strength vanishes the shares at an unvisited rule need not be the base's.** On
the return grammar at the unit charge on the full arm, for every base share vector `m⁰` and every
corpus whose only use is one of `S → a`: the MAP estimate converges as the strength tends to zero,
and at both productions of the unvisited rule `B` its limit differs from `m⁰`, which the plug-in
estimate keeps there. -/
theorem mapEstimate_zero_limit_ne_base {m0 : returnSkeleton.ProdFun}
    (hm0 : returnSkeleton.IsShareVector m0) (c : returnSkeleton.Corpus 0)
    (hc : c.count = fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0) :
    ∃ m₀ : returnSkeleton.ProdFun,
      Tendsto (fun ω₀ : ℝ => c.mapEstimate false returnSkeleton.unitCharge m0 ω₀) (𝓝[>] 0)
        (𝓝 m₀) ∧
      ∀ p : returnSkeleton.Production 1,
        c.plugInEstimate returnSkeleton.unitCharge m0 1 p = m0 1 p ∧ m₀ 1 p ≠ m0 1 p := by
  have hadm := returnSkeleton_isAdmissibleGrammar
  let pt : ∀ R, returnSkeleton.Production R := fun _ => (true : Bool)
  let pf : ∀ R, returnSkeleton.Production R := fun _ => (false : Bool)
  have hsum : ∀ (R : Fin 2) (f : returnSkeleton.Production R → ℝ),
      ∑ p, f p = f (pt R) + f (pf R) := fun R f => Fintype.sum_bool f
  have hcases : ∀ {R : Fin 2} (p : returnSkeleton.Production R), p = pt R ∨ p = pf R := fun {R} p =>
    (Bool.eq_false_or_eq_true p).imp id id
  have hn : ∀ R, (returnSkeleton.n R : ℝ) = 2 := fun R => by
    exact_mod_cast (Fintype.card_bool : Fintype.card Bool = 2)
  have hg : ∀ (x : Fin 2 → ℝ) (R : Fin 2),
      returnSkeleton.prodChargeFun returnSkeleton.unitCharge x R (pt R) = 1 + x (1 - R) ∧
      returnSkeleton.prodChargeFun returnSkeleton.unitCharge x R (pf R) = 1 := by
    intro x R
    simp only [prodChargeFun_apply, Fin.sum_univ_two]
    fin_cases R <;> simp [returnSkeleton, unitCharge, pt, pf]
  have hct : ∀ R, c.count R (pt R) = 0 := fun R => by
    rw [hc]
    exact if_neg fun h => by simp [pt] at h
  have hcf0 : c.count 0 (pf 0) = 1 := by rw [hc]; exact if_pos ⟨rfl, rfl⟩
  have hcf1 : c.count 1 (pf 1) = 0 := by rw [hc]; exact if_neg fun h => absurd h.1 (by decide)
  have hr0 : c.ruleCount 0 = 1 := by
    rw [Corpus.ruleCount_apply, hsum, hct, hcf0, zero_add]
  have hr1 : c.ruleCount 1 = 0 := by
    rw [Corpus.ruleCount_apply, hsum, hct, hcf1, zero_add]
  obtain ⟨hlim, -⟩ := c.mapEstimate_zero_limit returnSkeleton 0 returnSkeleton.unitCharge hadm
    false m0 hm0 _ _ rfl rfl
  -- the base's solved charges: at `S` above one
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp (G := returnSkeleton) hadm.charge_pos
    hm0.1 hadm.productive
  set X := returnSkeleton.chargedLfp returnSkeleton.unitCharge m0 with hX
  have hden : ∀ R, 0 < m0 R (pt R) / (1 + X (1 - R)) + m0 R (pf R) := fun R =>
    add_pos (div_pos (hm0.1 R _) (by linarith [hfix.1 (1 - R)])) (hm0.1 R _)
  have hXeq : ∀ R, X R = 2 / (m0 R (pt R) / (1 + X (1 - R)) + m0 R (pf R)) := fun R => by
    have h := hfix.2 R
    rw [chargedPhiAtShares_apply, hsum, hn] at h
    change 2 / (m0 R (pt R) *
        (returnSkeleton.prodChargeFun returnSkeleton.unitCharge X R (pt R))⁻¹ +
      m0 R (pf R) * (returnSkeleton.prodChargeFun returnSkeleton.unitCharge X R (pf R))⁻¹) =
        X R at h
    rw [(hg X R).1, (hg X R).2, inv_one, mul_one, ← div_eq_mul_inv] at h
    exact h.symm
  have hXpos : ∀ R, 0 < X R := fun R => hXeq R ▸ div_pos two_pos (hden R)
  have hmt1 := hm0.1 1 (pt 1)
  have hmf1 := hm0.1 1 (pf 1)
  have hm0sum := hm0.2 0
  have hm1sum := hm0.2 1
  rw [hsum, hn] at hm0sum hm1sum
  have hX0 : 1 < X 0 := by
    rw [hXeq 0, lt_div_iff₀ (hden 0)]
    have h1 : m0 0 (pt 0) / (1 + X (1 - 0)) < m0 0 (pt 0) :=
      div_lt_self (hm0.1 0 _) (by linarith [hXpos (1 - 0)])
    linarith
  -- the base's expected uses at `B`: their ratio is the base's output row
  set U := returnSkeleton.drawnUses false returnSkeleton.unitCharge m0 0 with hU
  have hUpos : ∀ p : returnSkeleton.Production 1, 0 < U 1 p := drawnUses_pos hadm false hm0 1
  obtain ⟨v, hv, hUt, hUf⟩ : ∃ v, 0 < v ∧ U 1 (pt 1) = v * (m0 1 (pt 1) / (1 + X 0)) ∧
      U 1 (pf 1) = v * m0 1 (pf 1) := by
    have hrow : ∀ p : returnSkeleton.Production 1, U 1 p =
        returnSkeleton.drawnTreeLawVisitation false returnSkeleton.unitCharge m0 0 1 *
          (m0 1 p * X 1 / (2 * returnSkeleton.prodChargeFun returnSkeleton.unitCharge X 1 p)) :=
      fun p => by
        rw [hU, drawnUses_apply, ← hn 1]
        congr 1
    set w := returnSkeleton.drawnTreeLawVisitation false returnSkeleton.unitCharge m0 0 1
    have ht := hrow (pt 1)
    have hf := hrow (pf 1)
    rw [(hg X 1).1, show (1 : Fin 2) - 1 = 0 from rfl] at ht
    rw [(hg X 1).2] at hf
    have h1X : (0 : ℝ) < 1 + X 0 := by linarith
    refine ⟨w * X 1 / 2, ?_, by rw [ht]; field_simp, by rw [hf]; field_simp⟩
    have h := hUpos (pf 1)
    rw [hf] at h
    have : 0 < (w * X 1 / 2) * m0 1 (pf 1) := by convert h using 1; field_simp
    exact pos_of_mul_pos_left this hmf1.le
  -- the counts of the limit and their count system
  set N₀ : returnSkeleton.ProdFun := fun R p => if 0 < c.ruleCount R then c.count R p else U R p
    with hN₀
  have hN0 : ∀ p, N₀ 0 p = c.count 0 p := fun p => if_pos (hr0 ▸ one_pos)
  have hN1 : ∀ p, N₀ 1 p = U 1 p := fun p => if_neg (hr1 ▸ lt_irrefl _)
  have hmass0 : returnSkeleton.ruleMass N₀ 0 = 1 := by
    rw [ruleMass_apply, hsum, hN0, hN0, hct, hcf0, zero_add]
  have hmass1 : returnSkeleton.ruleMass N₀ 1 = U 1 (pt 1) + U 1 (pf 1) := by
    rw [ruleMass_apply, hsum, hN1, hN1]
  have hNnn : ∀ R p, 0 ≤ N₀ R p := fun R p => by
    fin_cases R
    · exact (hN0 p).symm ▸ c.count_nonneg 0 p
    · exact (hN1 p).symm ▸ (hUpos p).le
  have hM : ∀ R S, returnSkeleton.countMatrix N₀ R S =
      N₀ R (pt R) * (if S ≠ R then 1 else 0) / returnSkeleton.ruleMass N₀ R := fun R S => by
    rw [countMatrix_apply, hsum]
    simp [returnSkeleton, pt, pf]
  have hNt0 : N₀ 0 (pt 0) = 0 := (hN0 _).trans (hct 0)
  have hMx : ∀ (y : Fin 2 → ℝ) (R : Fin 2), (returnSkeleton.countMatrix N₀).mulVec y R =
      N₀ R (pt R) * y (1 - R) / returnSkeleton.ruleMass N₀ R := fun y R => by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, hM]
    fin_cases R <;> simp <;> ring
  set x := returnSkeleton.countSystemSolution returnSkeleton.unitCharge N₀ with hx
  have hx0 : x 0 = 1 := by
    have hρ : spectralRadius ℂ ((returnSkeleton.countMatrix N₀).map Complex.ofReal) < 1 := by
      refine (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt
        (returnSkeleton.countMatrix_nonneg hNnn)).2 ⟨fun _ => 1, fun _ => one_pos, fun R => ?_⟩
      rw [hMx, mul_one]
      fin_cases R
      · exact (congrArg (· / returnSkeleton.ruleMass N₀ 0) hNt0).trans_lt (by simp)
      · change N₀ 1 (pt 1) / returnSkeleton.ruleMass N₀ 1 < 1
        rw [hN1, hmass1, div_lt_one (add_pos (hUpos _) (hUpos _))]
        linarith [hUpos (pf 1)]
    have h := congrFun (Matrix.neumannSolve_affine hρ
      (returnSkeleton.countCharge returnSkeleton.unitCharge N₀)) 0
    change x 0 = _ at h
    rw [h, Pi.add_apply, hMx, countCharge_apply, hmass0, hsum, hNt0, hN0, hcf0]
    simp [unitCharge]
  refine ⟨_, hlim, fun p => ⟨?_, ?_⟩⟩
  · change returnSkeleton.countSystemShares returnSkeleton.unitCharge m0 c.count 1 p = _
    rw [countSystemShares_eq, shareAtCounts]
    exact if_neg (by change ¬ 0 < c.ruleCount 1; rw [hr1]; exact lt_irrefl _)
  · change returnSkeleton.countSystemShares returnSkeleton.unitCharge m0 N₀ 1 p ≠ _
    rw [countSystemShares_eq, shareAtCounts_of_pos _ _ _ _ _
      (hmass1 ▸ add_pos (hUpos _) (hUpos _)), rowShareAt_apply, hsum, hn, (hg _ 1).1, (hg _ 1).2,
      show (1 : Fin 2) - 1 = 0 from rfl, ← hx, hx0]
    simp only [hN1]
    rw [hUt, hUf]
    have h1X : (0 : ℝ) < 1 + X 0 := by linarith
    rcases hcases p with rfl | rfl
    · rw [(hg _ 1).1, show (1 : Fin 2) - 1 = 0 from rfl, hx0, hUt]
      intro h
      rw [div_eq_iff (by positivity)] at h
      field_simp at h
      nlinarith
    · rw [(hg _ 1).2, hUf]
      intro h
      rw [div_eq_iff (by positivity)] at h
      field_simp at h
      nlinarith

end PriorMapWitness

end PricedGrammars
