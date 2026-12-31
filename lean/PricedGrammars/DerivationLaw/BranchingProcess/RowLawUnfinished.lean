/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalLawExistence
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCountReach
import PricedGrammars.Pricing.FinishingFrontier
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.DuplicationMergeBase

/-!
# A law on rows that charges every open set charges the rows that do not finish

Let `G` be a finite skeleton, productive, with a branching cyclic component
reachable from a start `s`; `G` need not be preconditioned at `s`. This file reads a law `ρ` on row
assignments `Q : G.ProdFun` (Borel structure of the product topology). When every open set meeting
the proper strictly positive rows has proper strictly positive rows of positive mass, `ρ` gives
positive mass to the proper strictly positive rows under which a derivation from `s` fails to
finish with positive probability, `q_s(Q) < 1`. The law `ρ` is a law on rows that is read: nothing
is priced or installed from it, and no row is modified.

## Main results

* `Skeleton.extinctionVector_lt_one_iff_precondition` — productive, `Q` proper and
  strictly positive: `q_s(Q) < 1` exactly when the mean matrix of the rows read on the reach of `s`
  has spectral radius above one. No preconditioning.
* `Skeleton.isBranchingComponent_precondition` — a branching component reached from `s` stays one
  on the skeleton preconditioned at `s`.
* `Skeleton.exists_restrictProdFun_eq` — every proper strictly positive row assignment of the
  preconditioned skeleton is read from one of the whole skeleton.
* `Skeleton.measure_extinctionVector_lt_one_pos` — productive, a branching component
  reachable from `s`; every open set meeting the proper strictly positive rows has proper strictly
  positive rows of positive `ρ`-mass: `0 < ρ {Q | proper, strictly positive, q_s(Q) < 1}`.
* `Skeleton.exists_dirac_extinctionVector_lt_one_eq_zero` — under the same skeleton hypotheses
  there is a proper strictly positive row assignment whose point mass gives mass zero to the rows
  that do not finish: positivity on open sets cannot be dropped.

## Modeling decisions

* A row assignment is a point of `G.ProdFun` with the product topology and its Borel structure; a
  law on rows is a `Measure G.ProdFun`, of any total mass. The hypothesis on `ρ` reads `ρ` only on
  the proper strictly positive rows: for every open set `U` of the whole product space that
  contains a proper strictly positive row, `ρ` gives positive mass to the proper strictly positive
  rows of `U`. Elsewhere `ρ` is free. A law carried by the proper strictly positive rows and
  positive on every open set meeting them satisfies it.
* "Fails to finish" is `G.extinctionVector Q s < 1`, read on the skeleton preconditioned at `s`
  (`Skeleton.precondition`) through `Skeleton.finishing_criterion` as `1 < ρ(M)` for the mean
  matrix of the rows on the reach of `s`, an open condition by
  `Skeleton.continuous_realRadius_meanMatrix`.

## Scope

* The rule type is finite. The countable form is not stated here.
* The branching component is used: without any branching component every proper strictly positive
  row assignment is subcritical
  (`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent`).
* Its reachability from `s` is used: on the skeleton of `UnreachedRuleWitness` a proper strictly
  positive row assignment of spectral radius `6/5` finishes from the start
  (`UnreachedRuleWitness.extinctionVector_zero`, `UnreachedRuleWitness.realRadius_meanMatrix`).
* Positivity on open sets is needed: `Skeleton.exists_dirac_extinctionVector_lt_one_eq_zero`.
* Positivity of `ρ` on open sets of the whole row space, without mass on the proper strictly
  positive rows, is not a hypothesis here and is not claimed sufficient.

## Tags

law on rows, finishing, extinction probability, branching component, open set
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The rows of a proper strictly positive row assignment, read on the rules reachable from `s`,
are proper and strictly positive on the skeleton preconditioned at `s`. -/
theorem isProperLaw_isPositiveLaw_restrictProdFun {G : Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (s : V) :
    (G.precondition s).IsProperLaw (G.restrictProdFun s Q) ∧
      (G.precondition s).IsPositiveLaw (G.restrictProdFun s Q) :=
  ⟨⟨fun R p => hQ.1 R.1 p, fun R => hQ.2 R.1⟩, fun R p => hQpos R.1 p⟩

omit [DecidableEq V] in
/-- At a rule reachable from `s`, the finishing probability of the rows read on the skeleton
preconditioned at `s` is that of the whole row assignment. Here `Q` is proper. -/
theorem extinctionVector_restrictProdFun {G : Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) (R : G.reachSet s) :
    (G.precondition s).extinctionVector (G.restrictProdFun s Q) R = G.extinctionVector Q R.1 := by
  have hQ' : (G.precondition s).IsProperLaw (G.restrictProdFun s Q) :=
    ⟨fun T p => hQ.1 T.1 p, fun T => hQ.2 T.1⟩
  rw [extinctionVector_eq_toReal_mass hQ', extinctionVector_eq_toReal_mass hQ,
    rowsLaw_restrictProdFun hQ s hQ', ← mass_restrictLaw (G.rowsLaw Q hQ) R.2]

/-- **The finishing criterion read on the reach of the start.** On a productive
skeleton, a derivation from `s` under a proper strictly positive row assignment fails to finish
with positive probability exactly when the mean matrix on the rules reachable from `s` has
spectral radius above one. No preconditioning is assumed. -/
theorem extinctionVector_lt_one_iff_precondition {G : Skeleton V}
    (hG : G.Productive) (s : V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    G.extinctionVector Q s < 1 ↔
      1 < ((G.precondition s).meanMatrix (G.restrictProdFun s Q)).realRadius := by
  obtain ⟨hpre', hG'⟩ := precondition_isPreconditioned_productive s hG
  obtain ⟨hQ', hQ'pos⟩ := isProperLaw_isPositiveLaw_restrictProdFun hQ hQpos s
  rw [(finishing_criterion hG' hpre' hQ' hQ'pos).2.2.2.2.2,
    extinctionVector_restrictProdFun hQ s]
  rfl

/-- A branching component reached from `s` stays a branching component of the skeleton
preconditioned at `s`. -/
theorem isBranchingComponent_precondition {G : Skeleton V} {s R : V}
    (hR : G.Reach s R) (hb : Condensation.IsBranchingComponent G R) :
    Condensation.IsBranchingComponent (G.precondition s) ⟨R, (G.mem_reachSet).2 hR⟩ := by
  obtain ⟨S, hS, p, hp⟩ := hb
  have hreach : ∀ {T U : V}, G.Reach s T → U ∈ Condensation.component G T → G.Reach s U := by
    intro T U hT hU
    rcases (Condensation.mem_component_iff G T U).1 hU with rfl | ⟨hTU, -⟩
    · exact hT
    · exact CountFlow.UsedReaches.trans hT ((reach_iff_eq_or_reach G).2 (Or.inr hTU))
  have hSs : S ∈ G.reachSet s := (G.mem_reachSet).2 (hreach hR hS)
  refine ⟨⟨S, hSs⟩, (mem_component_precondition_iff G s _ _).2 hS, p, ?_⟩
  have hsum : Condensation.stayMult (G.precondition s) ⟨S, hSs⟩ p =
      Condensation.stayMult G S p := by
    unfold Condensation.stayMult
    refine Finset.sum_bij (fun U _ => U.1)
      (fun U hU => (mem_component_precondition_iff G s _ _).1 hU)
      (fun U _ U' _ h => Subtype.ext h) (fun U hU => ?_)
      (fun U _ => precondition_mult G s ⟨S, hSs⟩ p U)
    have hUs : U ∈ G.reachSet s := (G.mem_reachSet).2 (hreach ((G.mem_reachSet).1 hSs) hU)
    exact ⟨⟨U, hUs⟩, (mem_component_precondition_iff G s _ _).2 hU, rfl⟩
  rw [hsum]
  exact hp

omit [DecidableEq V] in
/-- Every proper strictly positive row assignment on the skeleton preconditioned at `s` is read
from a proper strictly positive row assignment of the whole skeleton. -/
theorem exists_restrictProdFun_eq {G : Skeleton V} (s : V)
    {Q' : (G.precondition s).ProdFun} (hQ' : (G.precondition s).IsProperLaw Q')
    (hQ'pos : (G.precondition s).IsPositiveLaw Q') :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.restrictProdFun s Q = Q' := by
  classical
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  refine ⟨fun R p => if h : R ∈ G.reachSet s then Q' ⟨R, h⟩ p else 1 / (G.n R : ℝ),
    ⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_, ?_⟩
  · by_cases h : R ∈ G.reachSet s
    · simp only [h, dif_pos]; exact hQ'.1 ⟨R, h⟩ p
    · simp only [h, dif_neg, not_false_eq_true]; exact (one_div_pos.2 (hn R)).le
  · by_cases h : R ∈ G.reachSet s
    · simp only [h, dif_pos]; exact hQ'.2 ⟨R, h⟩
    · simp only [h, dif_neg, not_false_eq_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      exact mul_one_div_cancel (hn R).ne'
  · by_cases h : R ∈ G.reachSet s
    · simp only [h, dif_pos]; exact hQ'pos ⟨R, h⟩ p
    · simp only [h, dif_neg, not_false_eq_true]; exact one_div_pos.2 (hn R)
  · funext R p
    simp [restrictProdFun, R.2]

/-- **A law on rows that charges every open set charges the rows that do not finish.** On a
productive skeleton with a branching cyclic component reachable from `s`, a law on row
assignments that gives positive mass to the proper strictly positive rows of every open set
meeting them gives positive mass to the proper strictly positive rows under which a derivation
from `s` fails to finish with positive probability. By a supercritical row of the reach of `s`
and the openness of `1 < ρ` on that reach. -/
theorem measure_extinctionVector_lt_one_pos (G : Skeleton V) (s : V)
    (hG : G.Productive) (hb : ∃ R, G.Reach s R ∧ Condensation.IsBranchingComponent G R)
    (ρ : Measure G.ProdFun)
    (hopen : ∀ U : Set G.ProdFun, IsOpen U → (∃ Q ∈ U, G.IsProperLaw Q ∧ G.IsPositiveLaw Q) →
      0 < ρ (U ∩ {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q})) :
    0 < ρ {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.extinctionVector Q s < 1} := by
  obtain ⟨R, hR, hbr⟩ := hb
  obtain ⟨-, hG'⟩ := precondition_isPreconditioned_productive s hG
  obtain ⟨Q', hQ', hQ'pos, hQ'sup⟩ := (exists_critical_and_supercritical_of_isBranchingComponent
    hG' ⟨_, isBranchingComponent_precondition hR hbr⟩).2
  obtain ⟨Q₀, hQ₀, hQ₀pos, hQ₀eq⟩ := exists_restrictProdFun_eq s hQ' hQ'pos
  have hcont : Continuous fun Q : G.ProdFun => G.restrictProdFun s Q :=
    continuous_pi fun R => continuous_pi fun p => (continuous_apply p).comp (continuous_apply R.1)
  have hU : IsOpen {Q : G.ProdFun |
      1 < ((G.precondition s).meanMatrix (G.restrictProdFun s Q)).realRadius} :=
    isOpen_lt continuous_const ((continuous_realRadius_meanMatrix (G := G.precondition s)).comp
      hcont)
  refine (hopen _ hU ⟨Q₀, ?_, hQ₀, hQ₀pos⟩).trans_le (measure_mono ?_)
  · change 1 < ((G.precondition s).meanMatrix (G.restrictProdFun s Q₀)).realRadius
    rw [hQ₀eq]
    exact hQ'sup
  · rintro Q ⟨hQU, hQ, hQpos⟩
    exact ⟨hQ, hQpos, (extinctionVector_lt_one_iff_precondition hG s hQ hQpos).2 hQU⟩

/-- **Positivity on open sets cannot be dropped.** On a productive skeleton with a
branching cyclic component reachable from `s`, some proper strictly positive row assignment `Q₀`
has a point mass giving mass zero to the rows under which a derivation from `s` fails to finish:
the point mass is carried by the proper strictly positive rows and charges no row that does not
finish. -/
theorem exists_dirac_extinctionVector_lt_one_eq_zero (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (hb : ∃ R, G.Reach s R ∧ Condensation.IsBranchingComponent G R) :
    ∃ Q₀ : G.ProdFun, G.IsProperLaw Q₀ ∧ G.IsPositiveLaw Q₀ ∧
      Measure.dirac Q₀ {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.extinctionVector Q s < 1} =
        0 := by
  obtain ⟨R, hR, hbr⟩ := hb
  obtain ⟨-, hG'⟩ := precondition_isPreconditioned_productive s hG
  obtain ⟨Q', hQ', hQ'pos, hQ'crit⟩ := (exists_critical_and_supercritical_of_isBranchingComponent
    hG' ⟨_, isBranchingComponent_precondition hR hbr⟩).1
  obtain ⟨Q₀, hQ₀, hQ₀pos, hQ₀eq⟩ := exists_restrictProdFun_eq s hQ' hQ'pos
  refine ⟨Q₀, hQ₀, hQ₀pos, ?_⟩
  have hnot : ¬ G.extinctionVector Q₀ s < 1 := by
    rw [extinctionVector_lt_one_iff_precondition hG s hQ₀ hQ₀pos, hQ₀eq, hQ'crit]
    exact lt_irrefl 1
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hnot])]

end Skeleton

end PricedGrammars
