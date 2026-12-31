/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.LabeledCopyTotals

/-!
# The reach-label law: the labelled-copy door, finite size, budget zero, the occurrence bound

Let `G` be a grammar with start `s` and `P` a law on `G`. The reach rows of `P` with a target `R₀`
and a budget `K` (`LabeledCopy.reachTable`) are a weight table on the replicating duplication of
`G` by the reach labels; completed at the root by the point mass at the start label they give the
reach-label law `P^{R₀,K}` (`LabeledCopy.reachLaw`). This module shows that the reach rows of a
proper law are proper, and of a proper subcritical law subcritical, so that their tree total is one
at every copy and the labelled-copy door applies; that at the pricing output of an admissible
grammar the reach-label law is a probability law of finite expected size, equal to `P`'s law at
budget `0`; and that under it the target occurs at least as often as under `P`.

## Main results

* `LabeledCopy.isProperLaw_reachTable` — for `P` proper, the reach rows are a proper law on the
  replicating duplication, at every target and budget.
* `LabeledCopy.isSubcriticalLaw_reachTable` — for `P` proper and subcritical, the reach rows are
  subcritical, at every target and budget.
* `LabeledCopy.reach_liveConditions` — for `G` admissible, `P = G.chart γ m` at a share vector
  `m`, every target and budget: the start law sums to one, the completed rows have a nonzero tree
  total at every copy the root reaches through productions of positive weight, and the live part
  is formed with a finite size-weighted total of the live table.
* `LabeledCopy.reach_drawLaw_theory` — in the same setting, the reach-label law exists, is a
  probability law, and has finite expected node count.
* `LabeledCopy.reachLaw_singleton` — for `P` proper and subcritical, the point
  mass of the reach-label law at `τ` is the fiber mass of `τ` at the start label.
* `LabeledCopy.reachLaw_zero` — in the admissible setting, at budget `0` the reach-label law is
  the derivation law of `P` from `s`.
* `LabeledCopy.reachLaw_occurs_ge` — in the admissible setting, for every target `R₀` and every
  budget `K`, `P{R₀ occurs} ≤ P^{R₀,K}{R₀ occurs}`.
* `LabeledCopy.fiberMass_reachTable_pos` — for a strictly positive law `P`, the fibre mass of the
  reach table at a derivation in which the target occurs is positive at every label.
* `LabeledCopy.reachLaw_singleton_ne_zero` — in the admissible setting, for every target `R₀` and
  every budget `K`: the reach-label law exists and charges every derivation in which `R₀` occurs
  and that `P` charges (the domination hypothesis of the importance identity).

## Modeling decisions

* **The copies.** The reach rows live on `ReplicatingDuplication.replicateGraph G` with the reach
  labels `LabeledCopy.ReachLabel K` at every rule; the start law is the point mass
  `LabeledCopy.reachStartLaw`. Since the tree total of the reach rows is one at every copy
  (`LabeledCopy.treeTotal_reachTable`), every copy is live and the labelled-copy door is entered
  with the whole set of copies as invariant set.
* **Subcriticality** is shown with the vector `x(R) + B·k` at a copy labelled `pending k` (and
  `x(R)` at `done`), `x` a supersolution of the operator of the law `P` at the unit charge (the
  affine map `y ↦ 1 + M_P·y`, as `P` is proper) and `B` a large constant: the marked child carries a
  label one step lower.
* **"`R₀` occurs"** is `0 < τ.visitCount R₀`, the root included. The bound compares tree totals of
  the rows with the target's productions removed (`VisitationNeumann.prob_mask_target`,
  `LabeledCopy.fiberMass_mask_target`): the probability of avoiding `R₀` under `P`, read at the
  rule of each copy, is a real postfixed point of the masked reach rows, because renormalising on
  the kept set moves mass towards productions with a child from which `R₀` is reachable
  (`Laps.sum_keepRow_mul_le`).
* Draw laws take the formation of the live part (the root derives within the productions of
  positive weight) and properness of its named law as arguments; the theorems supply them as
  existentials. The copies the root reaches are read through the reach relation along the support
  (`CountFlow.UsedReaches`), no masked grammar formed.

## Scope

* The labelled-copy door's conditions and the size, budget-zero and occurrence results are stated
  at the pricing output of an admissible grammar, which is proper, strictly positive and
  subcritical; the strict positivity is used by the occurrence bound. The properness, subcriticality
  and point-mass lemmas carry exactly the hypotheses in their statements.
* The occurrence bound is one-sided and carries no rate; it is not claimed strict. The domination
  result `reachLaw_singleton_ne_zero` is one-sided too: it says nothing of derivations in which the
  target does not occur.
* The door share vector of the live part is not computed here. At budgets `K ≥ 1` the reach-label
  law is not identified with any conditional of `P`; that it is not one in general, and that it is
  one at budget one on a particular grammar, is shown on the witness of
  `PricedGrammars.Witness.ReachLabelWitness`.

## Tags

draw law, labelled copy, reach label, subcritical, occurrence
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Averaging against the label factor**: summing a function of the child labels against the
label factor of the reach row is averaging it over the eligible occurrences, each marked. -/
theorem sum_reachLabelFactor_mul (R₀ : V) {K : ℕ} (i : Fin K) {R : V} (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachLabelFactor G R₀ i p c * F c =
      ((reachEligible G R₀ p).card : ℝ)⁻¹ *
        ∑ o ∈ reachEligible G R₀ p, F (reachMark G (reachNext i) o) := by
  classical
  simp only [reachLabelFactor, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp

/-- The label factor of the reach row is nonnegative. -/
theorem reachLabelFactor_nonneg (R₀ : V) {K : ℕ} (i : Fin K) {R : V} (p : G.Production R)
    (c : ValueTuple G (fun _ => ReachLabel K) p) : 0 ≤ reachLabelFactor G R₀ i p c := by
  unfold reachLabelFactor
  positivity

/-- The reach table of a nonnegative law is nonnegative. -/
theorem reachTable_nonneg {P : G.ProdFun} (hP0 : ∀ R p, 0 ≤ P R p) (R₀ : V) (K : ℕ)
    (x : Σ _ : V, ReachLabel K) (e : (replicateGraph G fun _ => ReachLabel K).Production x) :
    0 ≤ reachTable G P R₀ K x e := by
  obtain ⟨R, j⟩ := x
  obtain ⟨p, c⟩ := e
  rcases j with _ | i
  · change 0 ≤ (if c = allDone G p then P R p else 0)
    split_ifs
    exacts [hP0 R p, le_rfl]
  · change 0 ≤ (if R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty then
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p * reachLabelFactor G R₀ i p c
      else if c = allDone G p then P R p else 0)
    split_ifs
    exacts [mul_nonneg (Laps.keepRow_nonneg (hP0 R) _ _) (reachLabelFactor_nonneg G R₀ i p c),
      hP0 R p, le_rfl]

/-- **A reach row off the active copies**: it is `P`'s row with every child `done`. -/
theorem sum_reachRow_mul_of_not_active (P : G.ProdFun) (R₀ : V) {K : ℕ} {R : V}
    {j : ReachLabel K} (hj : ¬ IsReachActive G R₀ R j) (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachRow G P R₀ R j p c * F c = P R p * F (allDone G p) := by
  rcases j with _ | i
  · simp [reachRow, ite_mul]
  · have h : ¬ (R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty) := fun h => hj ⟨rfl, h⟩
    simp [reachRow, h, ite_mul]

/-- **A reach row at an active copy**: the renormalised row on the kept set times the average
over the eligible occurrences, each marked with the next label. -/
theorem sum_reachRow_mul_of_active (P : G.ProdFun) (R₀ : V) {K : ℕ} {R : V} (i : Fin K)
    (h : R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty) (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachRow G P R₀ R (some i) p c * F c =
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p *
        (((reachEligible G R₀ p).card : ℝ)⁻¹ *
          ∑ o ∈ reachEligible G R₀ p, F (reachMark G (reachNext i) o)) := by
  simp only [reachRow, if_pos h, mul_assoc, ← Finset.mul_sum]
  rw [sum_reachLabelFactor_mul]

omit [DecidableEq V] in
/-- On the kept set the eligible occurrences are nonempty, so averaging a constant over them
returns it; off the kept set the renormalised row vanishes. -/
theorem keepRow_mul_card_inv_mul (P : G.ProdFun) (R₀ : V) {R : V} (p : G.Production R)
    (a : ℝ) :
    Laps.keepRow (P R) (reachKeptSet G R₀ R) p *
        (((reachEligible G R₀ p).card : ℝ)⁻¹ * ∑ _o ∈ reachEligible G R₀ p, a) =
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p * a := by
  classical
  by_cases hp : p ∈ reachKeptSet G R₀ R
  · have hE : (reachEligible G R₀ p).Nonempty := by
      simpa [reachKeptSet] using hp
    have hc : ((reachEligible G R₀ p).card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((reachEligible G R₀ p).card : ℝ)⁻¹,
      inv_mul_cancel₀ hc, one_mul]
  · rw [Laps.keepRow_of_not_mem hp, zero_mul, zero_mul]

/-- **The reach rows are a proper law** on the replicating duplication when `P` is. -/
theorem isProperLaw_reachTable {P : G.ProdFun} (hP : G.IsProperLaw P) (R₀ : V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).IsProperLaw (reachTable G P R₀ K) := by
  refine ⟨reachTable_nonneg G hP.1 R₀ K, ?_⟩
  rintro ⟨R, j⟩
  have hsplit : ∑ e : (replicateGraph G fun _ => ReachLabel K).Production ⟨R, j⟩,
      reachTable G P R₀ K ⟨R, j⟩ e = ∑ p, ∑ c, reachRow G P R₀ R j p c * 1 := by
    simp only [mul_one]
    exact Fintype.sum_sigma _
  rw [hsplit]
  by_cases hj : IsReachActive G R₀ R j
  · obtain ⟨hs, h⟩ := hj
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp_rw [sum_reachRow_mul_of_active G P R₀ i h, keepRow_mul_card_inv_mul, mul_one]
    exact Laps.sum_keepRow _ h.2
  · simp_rw [sum_reachRow_mul_of_not_active G P R₀ hj, mul_one]
    exact hP.2 R

/-- **The mean matrix of the reach rows**, applied to a vector on the copies, at a copy
`⟨R, j⟩`: the rows averaged against the sum of the vector over the child occurrences with their
labels. -/
theorem meanMatrix_mulVec_reachTable (P : G.ProdFun) (R₀ : V) (K : ℕ)
    (d : (Σ _ : V, ReachLabel K) → ℝ) (R : V) (j : ReachLabel K) :
    ((replicateGraph G fun _ => ReachLabel K).meanMatrix (reachTable G P R₀ K)).mulVec d ⟨R, j⟩ =
      ∑ p, ∑ c, reachRow G P R₀ R j p c *
        ∑ o : Σ S, Fin (G.mult R p S), d ⟨o.1, c o⟩ := by
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [Skeleton.TreeAutomaton.sum_replicateGraph_mult_mul]
  exact Fintype.sum_sigma _

/-- **The reach rows are subcritical** on the replicating duplication when `P` is proper and
subcritical: the vector `x(R) + B·(rank of the label)`, with `x` a supersolution of the operator of
the law `P` at the unit charge and `B` large, is strictly decreased by the mean matrix. -/
theorem isSubcriticalLaw_reachTable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (R₀ : V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).IsSubcriticalLaw (reachTable G P R₀ K) := by
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hP.1).mp hsub
  set X : ∀ R, G.Production R → ℝ := fun R p => ∑ S, (G.mult R p S : ℝ) * x S with hX
  have hX0 : ∀ R p, 0 ≤ X R p := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S)
  have hMx : ∀ R, (G.meanMatrix P).mulVec x R = ∑ p, P R p * X R p := fun R => by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, hX,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  set C : V → ℝ := fun R => ∑ p, Laps.keepRow (P R) (reachKeptSet G R₀ R) p * X R p with hC
  have hC0 : ∀ R, 0 ≤ C R := fun R => Finset.sum_nonneg fun p _ =>
    mul_nonneg (Laps.keepRow_nonneg (hP.1 R) _ _) (hX0 R p)
  set B : ℝ := 1 + ∑ R, C R with hB
  have hB0 : 0 ≤ B := by
    have := Finset.sum_nonneg fun R (_ : R ∈ Finset.univ) => hC0 R
    linarith
  have hCB : ∀ R, C R < B := fun R => by
    have := Finset.single_le_sum (fun R _ => hC0 R) (Finset.mem_univ R)
    linarith
  set rk : ReachLabel K → ℝ := fun k => Option.elim k 0 fun i => (i : ℝ) + 1 with hrk
  have hrk0 : ∀ k, 0 ≤ rk k := fun k => by
    rcases k with _ | i
    · exact le_rfl
    · change 0 ≤ (i : ℝ) + 1
      positivity
  set d : (Σ _ : V, ReachLabel K) → ℝ := fun y => x y.1 + B * rk y.2 with hd
  have hx1 : ∀ R, 1 ≤ x R := fun R => by
    have h1 := hx R
    have : 0 ≤ (G.meanMatrix P).mulVec x R := by
      rw [hMx]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hP.1 R p) (hX0 R p)
    linarith
  have hsplit : ∀ {R : V} (p : G.Production R) (c : ValueTuple G (fun _ => ReachLabel K) p),
      ∑ o : Σ S, Fin (G.mult R p S), d ⟨o.1, c o⟩ =
        X R p + B * ∑ o : Σ S, Fin (G.mult R p S), rk (c o) := fun {R} p c => by
    simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, hX]
    congr 1
    rw [Fintype.sum_sigma]
    simp
  have hdone : ∀ {R : V} (p : G.Production R),
      ∑ o : Σ S, Fin (G.mult R p S), rk (allDone G p o) = 0 := fun p => by
    simp [allDone, hrk]
  have hmark : ∀ {R : V} (p : G.Production R) (i : Fin K) (o : Σ S, Fin (G.mult R p S)),
      ∑ o' : Σ S, Fin (G.mult R p S), rk (reachMark G (reachNext i) o o') = (i : ℝ) := by
    intro R p i o
    rw [Finset.sum_eq_single o]
    · have hoo : reachMark G (reachNext i) o o = reachNext i := if_pos rfl
      rw [hoo, reachNext]
      split_ifs with h
      · simp [hrk, h]
      · change (((i : ℕ) - 1 : ℕ) : ℝ) + 1 = ((i : ℕ) : ℝ)
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)]
        ring
    · intro o' _ ho'
      simp [reachMark, ho', hrk]
    · exact fun h => absurd (Finset.mem_univ o) h
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (reachTable_nonneg G hP.1 R₀ K)
    (d := d) (fun y => by
      have := hx1 y.1
      have := mul_nonneg hB0 (hrk0 y.2)
      simp only [hd]
      linarith) ?_
  rintro ⟨R, j⟩
  rw [meanMatrix_mulVec_reachTable]
  simp_rw [hsplit]
  by_cases hj : IsReachActive G R₀ R j
  · obtain ⟨hs, h⟩ := hj
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp_rw [sum_reachRow_mul_of_active G P R₀ i h, hmark, keepRow_mul_card_inv_mul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Laps.sum_keepRow _ h.2, one_mul]
    change C R + B * (i : ℝ) < x R + B * ((i : ℝ) + 1)
    have := hCB R
    have := hx1 R
    linarith [mul_add B ((i : ℕ) : ℝ) 1]
  · simp_rw [sum_reachRow_mul_of_not_active G P R₀ hj, hdone, mul_zero, add_zero]
    have h1 := hx R
    rw [hMx] at h1
    have := mul_nonneg hB0 (hrk0 j)
    change _ < x R + B * rk j
    linarith

omit [Fintype V] in
/-- The start law of the reach label sums to one. -/
theorem sum_reachStartLaw (s R₀ : V) (K : ℕ) : ∑ a, reachStartLaw s R₀ K a = 1 := by
  simp [reachStartLaw]

omit [Fintype V] in
/-- The start law of the reach label is nonnegative. -/
theorem reachStartLaw_nonneg (s R₀ : V) (K : ℕ) (a : ReachLabel K) :
    0 ≤ reachStartLaw s R₀ K a := by
  unfold reachStartLaw
  split_ifs <;> norm_num

/-- **The tree total of the reach rows is one at every copy**, at a proper subcritical `P`. -/
theorem treeTotal_reachTable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (R₀ : V) (K : ℕ) (x : Σ _ : V, ReachLabel K) :
    NamedLaw.treeTotal (reachTable G P R₀ K) x = 1 := by
  have hrows := isProperLaw_reachTable G hP R₀ K
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
    tsum_ofReal_prob_eq_one hrows (isSubcriticalLaw_reachTable G hP hsub R₀ K)]

/-- **The labelled-copy door applies to the reach label.** Let `G` be admissible with start `s`
and `P = G.chart γ m` its pricing output at a share vector `m`. For every target `R₀` and budget
`K`, the start law of the reach label sums to one, the reach rows completed at the root have a
nonzero tree total at every copy the root reaches through productions of positive weight, and the
live part is formed with a finite size-weighted total of the live table from the live start. -/
theorem reach_liveConditions (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (R₀ : V) (K : ℕ) :
    ∑ a, reachStartLaw s R₀ K a = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => ReachLabel K) s)
        (fun T q => q ∈ (rootedCopy G (fun _ => ReachLabel K) s).supportMask
          (reachRootTable G (G.chart γ m) s R₀ K) T) none x →
      NamedLaw.treeTotal (reachRootTable G (G.chart γ m) s R₀ K) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
        ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
          (reachRootTable G (G.chart γ m) s R₀ K)) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => ReachLabel K) s (reachRootTable G (G.chart γ m) s R₀ K) hr)
        (liveStart G (fun _ => ReachLabel K) s (reachRootTable G (G.chart γ m) s R₀ K) hr) ≠
          ⊤ := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hrows := isProperLaw_reachTable G hP R₀ K
  have hrsub := isSubcriticalLaw_reachTable G hP hsub R₀ K
  have hZ1 := treeTotal_reachTable G hP hsub R₀ K
  exact ⟨sum_reachStartLaw s R₀ K, liveConditions_rootTable G (fun _ => ReachLabel K) s
    (reachStartLaw s R₀ K) (reachStartLaw_nonneg s R₀ K) (sum_reachStartLaw s R₀ K)
    hrows.1 Set.univ (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun x _ => by rw [hZ1]; exact one_ne_zero) (fun _ _ => hZ1 _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows hrsub _)⟩

/-- **The reach-label law is a probability law of finite expected size.** Let `G` be admissible
with start `s` and `P = G.chart γ m` its pricing output at a share vector `m`. For every target
`R₀` and budget `K`, the reach-label law `P^{R₀,K}` exists, is a probability law on the derivations
from `s`, and has finite expected node count. -/
theorem reach_drawLaw_theory (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (R₀ : V) (K : ℕ) :
    ∃ (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
          ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
            (reachRootTable G (G.chart γ m) s R₀ K)) none)
      (hQ : (livePart G (fun _ => ReachLabel K) s
          (reachRootTable G (G.chart γ m) s R₀ K) hr).IsProperLaw
        (liveRows G (fun _ => ReachLabel K) s (reachRootTable G (G.chart γ m) s R₀ K) hr)),
      IsProbabilityMeasure (reachLaw G (G.chart γ m) s R₀ K hr hQ) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂reachLaw G (G.chart γ m) s R₀ K hr hQ ≠ ⊤ := by
  obtain ⟨hπ, -, hr₀, hsizeL⟩ := reach_liveConditions G s γ m hadm hm R₀ K
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hω := isWeightTableOn_rootTable G (fun _ => ReachLabel K) s (reachStartLaw s R₀ K)
    (reachTable_nonneg G hP.1 R₀ K) (reachStartLaw_nonneg s R₀ K)
  have hZ1 := treeTotal_reachTable G hP hsub R₀ K
  have hZ : NamedLaw.treeTotal (reachRootTable G (G.chart γ m) s R₀ K) none ≠ 0 := by
    rw [treeTotal_root G _ s _ hω]
    simp_rw [treeTotal_rootTable_some G _ s _ (reachTable_nonneg G hP.1 R₀ K), hZ1, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => reachStartLaw_nonneg s R₀ K a, hπ,
      ENNReal.ofReal_one]
    exact one_ne_zero
  have hsize : NamedLaw.sizeTotal (reachRootTable G (G.chart γ m) s R₀ K) none ≠ ⊤ := by
    rwa [sizeTotal_liveTable_liveStart G _ s _ hω.nonneg hr₀] at hsizeL
  obtain ⟨hr, hQ, hprob, -, -, hfin, -⟩ := drawLaw_theory G (fun _ => ReachLabel K) s
    (reachStartLaw s R₀ K) (reachRootTable G (G.chart γ m) s R₀ K) hω hZ hsize
  exact ⟨hr, hQ, hprob, hfin⟩

/-! ### Masking the target -/

/-- **Masking the target's copies** in a table of the replicating duplication keeps the fiber
mass of the derivations that avoid the target and kills the others. -/
theorem fiberMass_mask_target {Φ : V → Type} [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (μ : (replicateGraph G Φ).ProdFun)
    (R₀ : V) {R : V}
    (τ : G.Derivation R) (j : Φ R) :
    fiberMass (fun x e => if x.1 = R₀ then 0 else μ x e) τ j =
      if τ.visitCount R₀ = 0 then fiberMass μ τ j else 0 := by
  induction τ with
  | @node R p ch ih =>
    rw [fiberMass.eq_1, fiberMass.eq_1, VisitationNeumann.visitCount_node]
    simp_rw [ih]
    simp_rw [Finset.prod_ite_zero]
    by_cases hR : R = R₀
    · subst hR
      simp
    · simp only [hR, Ne.symm hR, if_false, zero_add, Finset.sum_eq_zero_iff, Finset.mem_univ,
        true_implies, mul_ite, mul_zero]
      split_ifs <;> simp

/-! ### Point masses -/

/-- **Off the active copies the reach rows are `P`'s**: the fiber mass of a derivation at a copy
where the reach row does not apply (in particular at the label `done`) is its probability under
`P`. -/
theorem fiberMass_reachTable_of_not_active (P : G.ProdFun) (R₀ : V) {K : ℕ} {R : V}
    {j : ReachLabel K} (hj : ¬ IsReachActive G R₀ R j) (τ : G.Derivation R) :
    fiberMass (reachTable G P R₀ K) τ j = τ.prob P := by
  have hnone : ∀ {S : V}, ¬ IsReachActive G R₀ S (none : ReachLabel K) := fun h => by
    simp [IsReachActive] at h
  have key : ∀ {S : V} (σ : G.Derivation S),
      fiberMass (reachTable G P R₀ K) σ none = σ.prob P := by
    intro S σ
    induction σ with
    | @node R p ch ih =>
      rw [fiberMass.eq_1, Derivation.prob_node]
      exact (sum_reachRow_mul_of_not_active G P R₀ hnone p _).trans
        (congrArg _ (Finset.prod_congr rfl fun o _ => ih o.1 o.2))
  cases τ with
  | node p ch =>
    rw [fiberMass.eq_1, Derivation.prob_node]
    exact (sum_reachRow_mul_of_not_active G P R₀ hj p _).trans
      (congrArg _ (Finset.prod_congr rfl fun o _ => key _))

/-- **The fiber mass at an active copy**: the renormalised row on the kept set times the average,
over the eligible occurrences `o`, of the fiber mass of the child at `o` with the next label times
the probabilities under `P` of the other children. -/
theorem fiberMass_reachTable_node_of_active (P : G.ProdFun) (R₀ : V) {K : ℕ} {R : V}
    (i : Fin K) (h : R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    fiberMass (reachTable G P R₀ K) (Derivation.node p ch) (some i) =
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p *
        (((reachEligible G R₀ p).card : ℝ)⁻¹ *
          ∑ o ∈ reachEligible G R₀ p, fiberMass (reachTable G P R₀ K) (ch o.1 o.2) (reachNext i) *
            ∏ o' ∈ Finset.univ.erase o, (ch o'.1 o'.2).prob P) := by
  rw [fiberMass.eq_1]
  refine (sum_reachRow_mul_of_active G P R₀ i h p _).trans ?_
  congr 2
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
  congr 1
  · simp [reachMark]
  · refine Finset.prod_congr rfl fun o' ho' => ?_
    have hne : o' ≠ o := Finset.ne_of_mem_erase ho'
    have hm : reachMark G (reachNext i) o o' = none := if_neg hne
    rw [hm]
    exact fiberMass_reachTable_of_not_active G P R₀ (fun h => by simp [IsReachActive] at h) _

/-- **The fiber mass at a copy labelled `pending 1`** where the reach row applies: the
renormalised row on the kept set times the probabilities under `P` of the children. -/
theorem fiberMass_reachTable_node_of_active_zero (P : G.ProdFun) (R₀ : V) {K : ℕ} {R : V}
    (i : Fin K) (hi : (i : ℕ) = 0) (h : R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty)
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    fiberMass (reachTable G P R₀ K) (Derivation.node p ch) (some i) =
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p *
        ∏ o : Σ S, Fin (G.mult R p S), (ch o.1 o.2).prob P := by
  rw [fiberMass_reachTable_node_of_active G P R₀ i h]
  have hn : reachNext i = none := dif_pos hi
  have hc : ∀ o : Σ S, Fin (G.mult R p S),
      fiberMass (reachTable G P R₀ K) (ch o.1 o.2) (reachNext i) *
        ∏ o' ∈ Finset.univ.erase o, (ch o'.1 o'.2).prob P =
          ∏ o : Σ S, Fin (G.mult R p S), (ch o.1 o.2).prob P := by
    intro o
    rw [hn, fiberMass_reachTable_of_not_active G P R₀ (fun h => by simp [IsReachActive] at h)]
    exact Finset.mul_prod_erase _ (fun o' : Σ S, Fin (G.mult R p S) => (ch o'.1 o'.2).prob P)
      (Finset.mem_univ o)
  rw [Finset.sum_congr rfl fun o _ => hc o, keepRow_mul_card_inv_mul]

/-- **The point masses of the reach-label law** at a proper subcritical `P`: the fiber mass, under
the reach rows, of the derivation at the start label. Here the live part is formed and its named law
is proper. -/
theorem reachLaw_singleton {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (s R₀ : V) (K : ℕ)
    (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
      ((rootedCopy G (fun _ => ReachLabel K) s).supportMask (reachRootTable G P s R₀ K)) none)
    (hQ : (livePart G (fun _ => ReachLabel K) s (reachRootTable G P s R₀ K) hr).IsProperLaw
      (liveRows G (fun _ => ReachLabel K) s (reachRootTable G P s R₀ K) hr))
    (τ : G.Derivation s) :
    reachLaw G P s R₀ K hr hQ {τ} =
      ENNReal.ofReal (fiberMass (reachTable G P R₀ K) τ (reachStartLabel s R₀ K)) := by
  have hrows := isProperLaw_reachTable G hP R₀ K
  have hrsub := isSubcriticalLaw_reachTable G hP hsub R₀ K
  have hZ1 := treeTotal_reachTable G hP hsub R₀ K
  obtain ⟨_, _, -, hmass⟩ := drawLaw_rootTable G (fun _ => ReachLabel K) s
    (reachStartLaw s R₀ K) (reachStartLaw_nonneg s R₀ K) (sum_reachStartLaw s R₀ K)
    hrows.1 (fun _ _ => hZ1 _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows hrsub _)
  refine (hmass τ).trans ?_
  simp_rw [tsum_fiber_eq_fiberMass hrows.1]
  rw [Finset.sum_eq_single (reachStartLabel s R₀ K)]
  · simp [reachStartLaw]
  · intro a _ ha
    simp [reachStartLaw, ha]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The reach table charges every derivation in which the target occurs.** For a strictly
positive law `P`, a target `R₀` and a budget `K`, the fibre mass of the reach table at a
derivation in which `R₀` occurs is positive at every label: along the children leading to an
occurrence of `R₀` every production is kept and the marked child carries positive weight. -/
theorem fiberMass_reachTable_pos {P : G.ProdFun} (hpos : G.IsPositiveLaw P) (R₀ : V) (K : ℕ)
    {R : V} (τ : G.Derivation R) (hτ : 0 < τ.visitCount R₀) (j : ReachLabel K) :
    0 < fiberMass (reachTable G P R₀ K) τ j := by
  induction τ generalizing j with
  | @node R p ch ih =>
    by_cases hj : IsReachActive G R₀ R j
    · obtain ⟨hs, hR, hK⟩ := hj
      obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
      rw [fiberMass_reachTable_node_of_active G P R₀ i ⟨hR, hK⟩ p ch]
      rw [VisitationNeumann.visitCount_node, if_neg (Ne.symm hR), zero_add] at hτ
      obtain ⟨o, -, ho⟩ := Finset.sum_pos_iff.1 hτ
      have hreach : G.Reach o.1 R₀ := by
        by_contra hn
        rw [VisitationNeumann.visitCount_eq_zero_of_not_reach G R₀ _ hn] at ho
        exact lt_irrefl 0 ho
      have hoE : o ∈ reachEligible G R₀ p := by
        classical
        simp [reachEligible, hreach]
      have hpK : p ∈ reachKeptSet G R₀ R := by
        classical
        simpa [reachKeptSet] using ⟨o, hoE⟩
      have h0 : ∀ R' (p' : G.Production R'), 0 ≤ P R' p' := fun R' p' => (hpos R' p').le
      refine mul_pos (Laps.keepRow_pos (hpos R) hpK)
        (mul_pos (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, hoE⟩))) ?_)
      refine Finset.sum_pos' (fun o' _ => mul_nonneg
        (fiberMass_nonneg (reachTable_nonneg G h0 R₀ K) _ _)
        (Finset.prod_nonneg fun _ _ => (RootConditioning.prob_pos hpos _).le)) ⟨o, hoE, ?_⟩
      exact mul_pos (ih o.1 o.2 ho _) (Finset.prod_pos fun _ _ => RootConditioning.prob_pos hpos _)
    · rw [fiberMass_reachTable_of_not_active G P R₀ hj]
      exact RootConditioning.prob_pos hpos _

/-- **The reach-label law charges every derivation in which the target occurs.** Let `G` be
admissible with start `s` and `P = G.chart γ m` its pricing output at a share vector `m`. For
every target `R₀` and every budget `K`, the reach-label law exists and charges every derivation
in which `R₀` occurs and that `P` charges.

Kept, though the proof does not read it: that `P` charges the derivation. The statement is the
domination the importance identity asks, that one law charges what the other charges; here `P` is a
pricing, and it charges every derivation. -/
theorem reachLaw_singleton_ne_zero (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (R₀ : V) (K : ℕ) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
          ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
            (reachRootTable G (G.chart γ m) s R₀ K)) none)
      (hQ : (livePart G (fun _ => ReachLabel K) s
          (reachRootTable G (G.chart γ m) s R₀ K) hr).IsProperLaw
        (liveRows G (fun _ => ReachLabel K) s (reachRootTable G (G.chart γ m) s R₀ K) hr)),
      ∀ τ : G.Derivation s, 0 < τ.visitCount R₀ →
        G.derivationMeasure (G.chart γ m) hP s {τ} ≠ 0 →
          reachLaw G (G.chart γ m) s R₀ K hr hQ {τ} ≠ 0 := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hr, hQ, -, -⟩ := reach_drawLaw_theory G s γ m hadm hm R₀ K
  refine ⟨hP, hr, hQ, fun τ hτ _ => ?_⟩
  rw [reachLaw_singleton G hP hsub]
  exact (ENNReal.ofReal_pos.2 (fiberMass_reachTable_pos G hpos R₀ K τ hτ _)).ne'

/-- **At budget `0` the reach-label law is `P`'s law.** Let `G` be admissible with start `s` and
`P = G.chart γ m` its pricing output at a share vector `m`. For every target `R₀`, the reach-label
law at budget `0` exists and is the derivation law of `P` from `s`. -/
theorem reachLaw_zero (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (R₀ : V) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => ReachLabel 0) s).IsMaskProductive
          ((rootedCopy G (fun _ => ReachLabel 0) s).supportMask
            (reachRootTable G (G.chart γ m) s R₀ 0)) none)
      (hQ : (livePart G (fun _ => ReachLabel 0) s
          (reachRootTable G (G.chart γ m) s R₀ 0) hr).IsProperLaw
        (liveRows G (fun _ => ReachLabel 0) s (reachRootTable G (G.chart γ m) s R₀ 0) hr)),
      reachLaw G (G.chart γ m) s R₀ 0 hr hQ = G.derivationMeasure (G.chart γ m) hP s := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hr, hQ, -, -⟩ := reach_drawLaw_theory G s γ m hadm hm R₀ 0
  refine ⟨hP, hr, hQ, Measure.ext_of_singleton fun τ => ?_⟩
  have hℓ : reachStartLabel s R₀ 0 = none := by simp [reachStartLabel]
  rw [reachLaw_singleton G hP hsub, hℓ,
    fiberMass_reachTable_of_not_active G _ R₀ (fun h => by simp [IsReachActive] at h),
    RootConditioning.derivationMeasure_singleton G hP hsub]

/-! ### The occurrence bound -/

/-- **The reach label does not lower the occurrence of the target.** Let `G` be admissible with
start `s` and `P = G.chart γ m` its pricing output at a share vector `m`. For every target `R₀`
and every budget `K`, the probability that `R₀` occurs in the derivation is at least as large
under the reach-label law `P^{R₀,K}` as under `P`. By a supersolution comparison of the tree
totals of the rows with the target's productions removed. -/
theorem reachLaw_occurs_ge (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (R₀ : V) (K : ℕ) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
          ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
            (reachRootTable G (G.chart γ m) s R₀ K)) none)
      (hQ : (livePart G (fun _ => ReachLabel K) s
          (reachRootTable G (G.chart γ m) s R₀ K) hr).IsProperLaw
        (liveRows G (fun _ => ReachLabel K) s (reachRootTable G (G.chart γ m) s R₀ K) hr)),
      G.derivationMeasure (G.chart γ m) hP s {τ | 0 < τ.visitCount R₀} ≤
        reachLaw G (G.chart γ m) s R₀ K hr hQ {τ | 0 < τ.visitCount R₀} := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hr, hQ, hprob, -⟩ := reach_drawLaw_theory G s γ m hadm hm R₀ K
  refine ⟨hP, hr, hQ, ?_⟩
  set P := G.chart γ m with hPdef
  set μ := reachTable G P R₀ K with hμ
  have hμ0 := reachTable_nonneg G hP.1 R₀ K
  set μA : (replicateGraph G fun _ => ReachLabel K).ProdFun :=
    fun x e => if x.1 = R₀ then 0 else μ x e with hμAdef
  have hμA0 : ∀ x e, 0 ≤ μA x e := fun x e => by
    simp only [hμAdef]
    split_ifs
    exacts [le_rfl, hμ0 x e]
  set PA : G.ProdFun := fun T p => if T = R₀ then 0 else P T p with hPAdef
  have hPA0 : ∀ T p, 0 ≤ PA T p := fun T p => by
    simp only [hPAdef]
    split_ifs
    exacts [le_rfl, hP.1 T p]
  set w : ∀ T : V, G.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (PA T p) with hw
  have hZle : ∀ R, TreeSystem.treeTotal w R ≤ 1 := fun R => by
    calc TreeSystem.treeTotal w R
        ≤ TreeSystem.treeTotal (fun T p => ENNReal.ofReal (P T p)) R :=
          TreeSystem.treeTotal_mono (fun T p => ENNReal.ofReal_le_ofReal (by
            simp only [hPAdef]
            split_ifs
            exacts [hP.1 T p, le_rfl])) R
      _ = 1 := by
          rw [← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hP.1, tsum_ofReal_prob_eq_one hP hsub]
  have hZne : ∀ R, TreeSystem.treeTotal w R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top
    (hZle R)
  set h : V → ℝ := fun R => (TreeSystem.treeTotal w R).toReal with hhdef
  have hh0 : ∀ R, 0 ≤ h R := fun R => ENNReal.toReal_nonneg
  have hh1 : ∀ R, h R ≤ 1 := fun R => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hZle R)
  have hfix : ∀ R, R ≠ R₀ → h R = ∑ p, P R p * ∏ S, h S ^ G.mult R p S := fun R hR => by
    have hT := congrFun (TreeSystem.treeStep_treeTotal w) R
    rw [TreeSystem.treeStep_apply w _] at hT
    simp only [hhdef]
    rw [← hT, ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hZne S))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hPA0 R p), ENNReal.toReal_prod]
    simp only [hPAdef, if_neg hR, ENNReal.toReal_pow]
  have hnr : ∀ S, ¬ G.Reach S R₀ → h S = 1 := fun S hS => by
    change (TreeSystem.treeTotal w S).toReal = 1
    rw [← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hPA0]
    have : ∀ τ : G.Derivation S, ENNReal.ofReal (τ.prob PA) = ENNReal.ofReal (τ.prob P) :=
      fun τ => by
        rw [hPAdef, VisitationNeumann.prob_mask_target G P R₀ τ,
          if_pos (VisitationNeumann.visitCount_eq_zero_of_not_reach G R₀ τ hS)]
    simp_rw [this]
    rw [tsum_ofReal_prob_eq_one hP hsub, ENNReal.toReal_one]
  have hTb : ∀ x, DerivationLaw.weightedTreeOp (replicateGraph G fun _ => ReachLabel K) μA
      (fun y => h y.1) x ≤ h x.1 := by
    rintro ⟨R, j⟩
    rw [DerivationLaw.weightedTreeOp_apply _ _ _]
    simp_rw [prod_pow_replicateGraph_mult_real G (Φ := fun _ => ReachLabel K) j _ h]
    change ∑ e : (Σ p : G.Production R, ValueTuple G (fun _ => ReachLabel K) p),
      μA ⟨R, j⟩ e * ∏ S, h S ^ G.mult R e.1 S ≤ h R
    rw [Fintype.sum_sigma]
    by_cases hR : R = R₀
    · simp only [hμAdef, hR, if_true, zero_mul, Finset.sum_const_zero]
      exact hh0 _
    · have hμA : ∀ (p : G.Production R) (c : ValueTuple G (fun _ => ReachLabel K) p),
          μA ⟨R, j⟩ ⟨p, c⟩ = reachRow G P R₀ R j p c := fun p c => if_neg hR
      simp_rw [hμA]
      change _ ≤ h R
      rw [hfix R hR]
      by_cases hj : IsReachActive G R₀ R j
      · obtain ⟨hs, h'⟩ := hj
        obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
        simp_rw [sum_reachRow_mul_of_active G P R₀ i h', keepRow_mul_card_inv_mul]
        refine Laps.sum_keepRow_mul_le (hpos R) (hP.2 R) h'.2
          (fun p => Finset.prod_le_one (fun S _ => pow_nonneg (hh0 S) _)
            fun S _ => pow_le_one₀ (hh0 S) (hh1 S)) fun p hp => ?_
        refine Finset.prod_eq_one fun S _ => ?_
        rcases Nat.eq_zero_or_pos (G.mult R p S) with h0 | h0
        · rw [h0, pow_zero]
        · rw [hnr S fun hS => hp ?_, one_pow]
          classical
          simp only [reachKeptSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨S, ⟨0, h0⟩⟩, by simp [reachEligible, hS]⟩
      · simp_rw [sum_reachRow_mul_of_not_active G P R₀ hj]
        exact le_rfl
  set E : Set (G.Derivation s) := {τ | τ.visitCount R₀ = 0} with hE
  have hEc : {τ : G.Derivation s | 0 < τ.visitCount R₀} = Eᶜ := by
    ext τ
    simp [hE, Nat.pos_iff_ne_zero]
  have hPE : G.derivationMeasure P hP s E = ENNReal.ofReal (h s) := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete),
      ENNReal.ofReal_toReal (hZne s), ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hPA0 s]
    refine tsum_congr fun τ => ?_
    rw [hPAdef, VisitationNeumann.prob_mask_target G P R₀ τ]
    by_cases hτ : τ.visitCount R₀ = 0
    · rw [Set.indicator_of_mem (by simpa [hE] using hτ),
        RootConditioning.derivationMeasure_singleton G hP hsub τ, if_pos hτ]
    · rw [Set.indicator_of_notMem (by simpa [hE] using hτ), if_neg hτ, ENNReal.ofReal_zero]
  have hRE : reachLaw G P s R₀ K hr hQ E ≤ ENNReal.ofReal (h s) := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete)]
    have hind : ∀ τ : G.Derivation s, E.indicator (fun τ => reachLaw G P s R₀ K hr hQ {τ}) τ =
        ENNReal.ofReal (fiberMass μA τ (reachStartLabel s R₀ K)) := fun τ => by
      rw [hμAdef, fiberMass_mask_target G μ R₀ τ]
      by_cases hτ : τ.visitCount R₀ = 0
      · rw [Set.indicator_of_mem (by simpa [hE] using hτ), if_pos hτ,
          reachLaw_singleton G hP hsub]
      · rw [Set.indicator_of_notMem (by simpa [hE] using hτ), if_neg hτ, ENNReal.ofReal_zero]
    simp_rw [hind]
    have h2 := tsum_eraseValues_mul hμA0 (R := s) (reachStartLabel s R₀ K)
      (fun _ : G.Derivation s => (1 : ℝ≥0∞))
    simp only [one_mul] at h2
    rw [← h2, TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hμA0]
    exact TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed μA hμA0 (b := fun y => h y.1)
      (fun y => hh0 _) hTb ⟨s, reachStartLabel s R₀ K⟩
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  rw [hEc, prob_compl_eq_one_sub (MeasurableSet.of_discrete),
    prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
  exact tsub_le_tsub_left (hRE.trans hPE.ge) 1

end LabeledCopy

end PricedGrammars
