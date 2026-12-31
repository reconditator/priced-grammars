/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.Sweep.Laps.LapsAtomBound

/-!
# The reach label with a set of targets, and Laps' reach-a-component label as an instance

The reach label (`LabeledCopy.reachLaw`) forces one path of the derivation towards one target rule
`R₀`. This module builds the same label for a finite set `T` of target rules: the label is active
at a rule outside `T`, the kept productions are those with a child from which some rule of `T` is
reachable, and one such child, chosen uniformly, carries the label on. With `T = {R₀}` it is the
reach label. With `T` the rules in cyclic components it is Laps' reach-a-component label: at the
setting with minimum `0` and width `1` on every cyclic component and the switch on, the forced law
is the reach-label law with that target set, for every budget at least the number of rules on a path
from the start through rules in no cyclic component.

## Main definitions

* `LabeledCopy.reachSetTable`, `LabeledCopy.reachSetLaw` — the weight table and the draw law of the
  reach label with target set `T` and budget `K`.
* `Laps.cyclicRules` — the rules in cyclic components.

## Main results

* `LabeledCopy.reachSetTable_singleton` — with target set `{R₀}` the table is the reach table of
  the target rule `R₀`.
* `LabeledCopy.isProperLaw_reachSetTable`, `LabeledCopy.isSubcriticalLaw_reachSetTable`,
  `LabeledCopy.reachSetLaw_singleton` — for `P` proper and subcritical, the rows are a proper
  subcritical law, and the point masses of the draw law are fiber masses of the table.
* `Laps.forcedLaw_eq_reachSetLaw` — for a proper subcritical law, and a budget larger than the
  length of every list of rules in no cyclic component that follows the start along references, the
  forced law at the setting with minimum `0`, width `1` and the switch on is the reach-label law
  with the rules in cyclic components as its target set.
* `Laps.length_lt_card_of_isChain_refs` — the number of rules in no cyclic component is such a
  budget.
* `Laps.reachLabel_of_laps_theory` — the table with one target rule, the forced law and the budget,
  at the pricing of an admissible grammar at a share vector.

## Modeling decisions

* **The target is a set of rules**, a `Finset V`: Laps' label is consumed at an entry into any
  cyclic component, at whatever rule of it the entry is made, so its target is the set of all rules
  in cyclic components and no single rule.
* **The budget** is compared with the lengths of the lists of rules, each referenced by the one
  before, that start at `s` and stay in rules in no cyclic component. When the start is in a cyclic
  component there is no such list and every budget serves; both laws are then `P`'s law.
* **The other settings.** The ranges `(L_C, W_C)` govern the counts inside the cyclic components and
  have no counterpart in the reach label, so the comparison is made at the ranges that force
  nothing there.

## Scope

The occurrence bound of the reach label (`LabeledCopy.reachLaw_occurs_ge`) is not proved for a
target set, and nothing is said about a budget below the lengths above, where the two laws can
differ.

## Tags

reach label, target set, Laps, reach-a-component label, forced law, draw law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The label, the rows and the law -/

/-- **The start label** for a start `s`, a target set `T` and a budget `K`: `pending K` when
`K ≥ 1` and `s ∉ T`, `done` otherwise. -/
def reachSetStartLabel (s : V) (T : Finset V) (K : ℕ) : ReachLabel K :=
  if h : 0 < K ∧ s ∉ T then some ⟨K - 1, by omega⟩ else none

open Classical in
/-- **The eligible child occurrences** of a production `p`: those whose rule reaches a
rule of the target set `T` (reflexively). -/
noncomputable def reachSetEligible (T : Finset V) {R : V} (p : G.Production R) :
    Finset (Σ S : V, Fin (G.mult R p S)) :=
  Finset.univ.filter fun o => ∃ U ∈ T, G.Reach o.1 U

open Classical in
/-- **The kept set of the reach row** at a rule `R`: the productions with an eligible child
occurrence, i.e. with a child from which a rule of `T` is reachable. -/
noncomputable def reachSetKeptSet (T : Finset V) (R : V) : Finset (G.Production R) :=
  Finset.univ.filter fun p => (reachSetEligible G T p).Nonempty

open Classical in
/-- **The label factor of the reach row** at a node labelled `pending (i + 1)`: the weight of the
child labels `c` when one eligible occurrence is drawn uniformly and marked with `reachNext i`,
i.e. the number of eligible occurrences whose mark is `c`, over the number of eligible
occurrences. JUNK VALUE: `0` where no occurrence is eligible. -/
noncomputable def reachSetLabelFactor (T : Finset V) {K : ℕ} (i : Fin K) {R : V}
    (p : G.Production R) (c : ValueTuple G (fun _ => ReachLabel K) p) : ℝ :=
  (((reachSetEligible G T p).card : ℝ))⁻¹ *
    ((reachSetEligible G T p).filter fun o => c = reachMark G (reachNext i) o).card

/-- **The copies where the reach row applies**: a copy `⟨R, j⟩` labelled `pending` whose rule is
outside the target set and has a production with a child from which the target set is reachable. -/
def IsReachSetActive (T : Finset V) {K : ℕ} (R : V) (j : ReachLabel K) : Prop :=
  j.isSome ∧ R ∉ T ∧ (reachSetKeptSet G T R).Nonempty

open Classical in
/-- **The reach rows** of a law `P`: at a copy `⟨R, pending (i + 1)⟩` where the reach row applies,
the production `⟨p, c⟩` gets `P`'s row restricted to the kept set and renormalised, times the label
factor of the uniform choice; at every other copy it gets `P(p|R)` when every child is `done` and
`0` otherwise. JUNK VALUE: the uniform row on the kept set where `P` gives that set mass `0`
(`Laps.keepRow`). -/
noncomputable def reachSetRow (P : G.ProdFun) (T : Finset V) {K : ℕ} (R : V) (j : ReachLabel K)
    (p : G.Production R) (c : ValueTuple G (fun _ => ReachLabel K) p) : ℝ :=
  match j with
  | some i =>
    if R ∉ T ∧ (reachSetKeptSet G T R).Nonempty then
      Laps.keepRow (P R) (reachSetKeptSet G T R) p * reachSetLabelFactor G T i p c
    else if c = allDone G p then P R p else 0
  | none => if c = allDone G p then P R p else 0

/-- **The reach table** of a law `P` with target `T` and budget `K`: the reach rows as a weight
table on the replicating duplication of `G` by the reach labels. -/
noncomputable def reachSetTable (P : G.ProdFun) (T : Finset V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).ProdFun :=
  fun x e => reachSetRow G P T x.1 x.2 e.1 e.2

/-- **The start law of the reach label**: the point mass at the start label. -/
noncomputable def reachSetStartLaw (s : V) (T : Finset V) (K : ℕ) (a : ReachLabel K) : ℝ :=
  if a = reachSetStartLabel s T K then 1 else 0

/-- **The reach table completed at the root**: the weight table on the rooted labelled copy by the
reach labels whose root row is the point mass at the start label. -/
noncomputable abbrev reachSetRootTable (P : G.ProdFun) (s : V) (T : Finset V) (K : ℕ) :
    (rootedCopy G (fun _ => ReachLabel K) s).ProdFun :=
  rootTable G (fun _ => ReachLabel K) s (reachSetStartLaw s T K) (reachSetTable G P T K)

/-- **The reach-label law** `P^{T,K}` on the derivations of `G` from `s`: the draw law of the
reach table completed by the point mass at the start label. The live part is formed (`hr`: the
root derives within the productions of positive weight) and its named law is assumed proper (both
arguments, as for `drawLaw`). -/
noncomputable def reachSetLaw (P : G.ProdFun) (s : V) (T : Finset V) (K : ℕ)
    (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
      ((rootedCopy G (fun _ => ReachLabel K) s).supportMask (reachSetRootTable G P s T K)) none)
    (hQ : (livePart G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr).IsProperLaw
      (liveRows G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr)) :
    Measure (G.Derivation s) :=
  drawLaw G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr hQ

/-- **Averaging against the label factor**: summing a function of the child labels against the
label factor of the reach row is averaging it over the eligible occurrences, each marked. -/
theorem sum_reachSetLabelFactor_mul (T : Finset V) {K : ℕ} (i : Fin K) {R : V} (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachSetLabelFactor G T i p c * F c =
      ((reachSetEligible G T p).card : ℝ)⁻¹ *
        ∑ o ∈ reachSetEligible G T p, F (reachMark G (reachNext i) o) := by
  classical
  simp only [reachSetLabelFactor, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp

/-- The label factor of the reach row is nonnegative. -/
theorem reachSetLabelFactor_nonneg (T : Finset V) {K : ℕ} (i : Fin K) {R : V} (p : G.Production R)
    (c : ValueTuple G (fun _ => ReachLabel K) p) : 0 ≤ reachSetLabelFactor G T i p c := by
  unfold reachSetLabelFactor
  positivity

/-- The reach table of a nonnegative law is nonnegative. -/
theorem reachSetTable_nonneg {P : G.ProdFun} (hP0 : ∀ R p, 0 ≤ P R p) (T : Finset V) (K : ℕ)
    (x : Σ _ : V, ReachLabel K) (e : (replicateGraph G fun _ => ReachLabel K).Production x) :
    0 ≤ reachSetTable G P T K x e := by
  obtain ⟨R, j⟩ := x
  obtain ⟨p, c⟩ := e
  rcases j with _ | i
  · change 0 ≤ (if c = allDone G p then P R p else 0)
    split_ifs
    exacts [hP0 R p, le_rfl]
  · change 0 ≤ (if R ∉ T ∧ (reachSetKeptSet G T R).Nonempty then
      Laps.keepRow (P R) (reachSetKeptSet G T R) p * reachSetLabelFactor G T i p c
      else if c = allDone G p then P R p else 0)
    split_ifs
    exacts [mul_nonneg (Laps.keepRow_nonneg (hP0 R) _ _) (reachSetLabelFactor_nonneg G T i p c),
      hP0 R p, le_rfl]

/-- **A reach row off the active copies**: it is `P`'s row with every child `done`. -/
theorem sum_reachSetRow_mul_of_not_active (P : G.ProdFun) (T : Finset V) {K : ℕ} {R : V}
    {j : ReachLabel K} (hj : ¬ IsReachSetActive G T R j) (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachSetRow G P T R j p c * F c = P R p * F (allDone G p) := by
  rcases j with _ | i
  · simp [reachSetRow, ite_mul]
  · have h : ¬ (R ∉ T ∧ (reachSetKeptSet G T R).Nonempty) := fun h => hj ⟨rfl, h⟩
    simp [reachSetRow, h, ite_mul]

/-- **A reach row at an active copy**: the renormalised row on the kept set times the average
over the eligible occurrences, each marked with the next label. -/
theorem sum_reachSetRow_mul_of_active (P : G.ProdFun) (T : Finset V) {K : ℕ} {R : V} (i : Fin K)
    (h : R ∉ T ∧ (reachSetKeptSet G T R).Nonempty) (p : G.Production R)
    (F : ValueTuple G (fun _ => ReachLabel K) p → ℝ) :
    ∑ c, reachSetRow G P T R (some i) p c * F c =
      Laps.keepRow (P R) (reachSetKeptSet G T R) p *
        (((reachSetEligible G T p).card : ℝ)⁻¹ *
          ∑ o ∈ reachSetEligible G T p, F (reachMark G (reachNext i) o)) := by
  simp only [reachSetRow, if_pos h, mul_assoc, ← Finset.mul_sum]
  rw [sum_reachSetLabelFactor_mul]

omit [DecidableEq V] in
/-- On the kept set the eligible occurrences are nonempty, so averaging a constant over them
returns it; off the kept set the renormalised row vanishes. -/
theorem keepRow_mul_card_inv_mul_set (P : G.ProdFun) (T : Finset V) {R : V} (p : G.Production R)
    (a : ℝ) :
    Laps.keepRow (P R) (reachSetKeptSet G T R) p *
        (((reachSetEligible G T p).card : ℝ)⁻¹ * ∑ _o ∈ reachSetEligible G T p, a) =
      Laps.keepRow (P R) (reachSetKeptSet G T R) p * a := by
  classical
  by_cases hp : p ∈ reachSetKeptSet G T R
  · have hE : (reachSetEligible G T p).Nonempty := by
      simpa [reachSetKeptSet] using hp
    have hc : ((reachSetEligible G T p).card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((reachSetEligible G T p).card : ℝ)⁻¹,
      inv_mul_cancel₀ hc, one_mul]
  · rw [Laps.keepRow_of_not_mem hp, zero_mul, zero_mul]

/-- **The reach rows are a proper law** on the replicating duplication when `P` is. -/
theorem isProperLaw_reachSetTable {P : G.ProdFun} (hP : G.IsProperLaw P) (T : Finset V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).IsProperLaw (reachSetTable G P T K) := by
  refine ⟨reachSetTable_nonneg G hP.1 T K, ?_⟩
  rintro ⟨R, j⟩
  have hsplit : ∑ e : (replicateGraph G fun _ => ReachLabel K).Production ⟨R, j⟩,
      reachSetTable G P T K ⟨R, j⟩ e = ∑ p, ∑ c, reachSetRow G P T R j p c * 1 := by
    simp only [mul_one]
    exact Fintype.sum_sigma _
  rw [hsplit]
  by_cases hj : IsReachSetActive G T R j
  · obtain ⟨hs, h⟩ := hj
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp_rw [sum_reachSetRow_mul_of_active G P T i h, keepRow_mul_card_inv_mul_set, mul_one]
    exact Laps.sum_keepRow _ h.2
  · simp_rw [sum_reachSetRow_mul_of_not_active G P T hj, mul_one]
    exact hP.2 R

/-- **The mean matrix of the reach rows**, applied to a vector on the copies, at a copy
`⟨R, j⟩`: the rows averaged against the sum of the vector over the child occurrences with their
labels. -/
theorem meanMatrix_mulVec_reachSetTable (P : G.ProdFun) (T : Finset V) (K : ℕ)
    (d : (Σ _ : V, ReachLabel K) → ℝ) (R : V) (j : ReachLabel K) :
    ((replicateGraph G fun _ => ReachLabel K).meanMatrix (reachSetTable G P T K)).mulVec d ⟨R, j⟩ =
      ∑ p, ∑ c, reachSetRow G P T R j p c *
        ∑ o : Σ S, Fin (G.mult R p S), d ⟨o.1, c o⟩ := by
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [Skeleton.TreeAutomaton.sum_replicateGraph_mult_mul]
  exact Fintype.sum_sigma _

/-- **The reach rows are subcritical** on the replicating duplication when `P` is proper and
subcritical: the vector `x(R) + B·(rank of the label)`, with `x` a supersolution of the operator of
the law `P` at the unit charge and `B` large, is strictly decreased by the mean matrix. -/
theorem isSubcriticalLaw_reachSetTable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (T : Finset V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).IsSubcriticalLaw (reachSetTable G P T K) := by
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hP.1).mp hsub
  set X : ∀ R, G.Production R → ℝ := fun R p => ∑ S, (G.mult R p S : ℝ) * x S with hX
  have hX0 : ∀ R p, 0 ≤ X R p := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S)
  have hMx : ∀ R, (G.meanMatrix P).mulVec x R = ∑ p, P R p * X R p := fun R => by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, hX,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  set C : V → ℝ := fun R => ∑ p, Laps.keepRow (P R) (reachSetKeptSet G T R) p * X R p with hC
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
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (reachSetTable_nonneg G hP.1 T K)
    (d := d) (fun y => by
      have := hx1 y.1
      have := mul_nonneg hB0 (hrk0 y.2)
      simp only [hd]
      linarith) ?_
  rintro ⟨R, j⟩
  rw [meanMatrix_mulVec_reachSetTable]
  simp_rw [hsplit]
  by_cases hj : IsReachSetActive G T R j
  · obtain ⟨hs, h⟩ := hj
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp_rw [sum_reachSetRow_mul_of_active G P T i h, hmark, keepRow_mul_card_inv_mul_set,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Laps.sum_keepRow _ h.2, one_mul]
    change C R + B * (i : ℝ) < x R + B * ((i : ℝ) + 1)
    have := hCB R
    have := hx1 R
    linarith [mul_add B ((i : ℕ) : ℝ) 1]
  · simp_rw [sum_reachSetRow_mul_of_not_active G P T hj, hdone, mul_zero, add_zero]
    have h1 := hx R
    rw [hMx] at h1
    have := mul_nonneg hB0 (hrk0 j)
    change _ < x R + B * rk j
    linarith

omit [Fintype V] in
/-- The start law of the reach label sums to one. -/
theorem sum_reachSetStartLaw (s : V) (T : Finset V) (K : ℕ) :
    ∑ a, reachSetStartLaw s T K a = 1 := by
  simp [reachSetStartLaw]

omit [Fintype V] in
/-- The start law of the reach label is nonnegative. -/
theorem reachSetStartLaw_nonneg (s : V) (T : Finset V) (K : ℕ) (a : ReachLabel K) :
    0 ≤ reachSetStartLaw s T K a := by
  unfold reachSetStartLaw
  split_ifs <;> norm_num

/-- **The tree total of the reach rows is one at every copy**, at a proper subcritical `P`. -/
theorem treeTotal_reachSetTable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (T : Finset V) (K : ℕ) (x : Σ _ : V, ReachLabel K) :
    NamedLaw.treeTotal (reachSetTable G P T K) x = 1 := by
  have hrows := isProperLaw_reachSetTable G hP T K
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
    tsum_ofReal_prob_eq_one hrows (isSubcriticalLaw_reachSetTable G hP hsub T K)]

/-- **Off the active copies the reach rows are `P`'s**: the fiber mass of a derivation at a copy
where the reach row does not apply (in particular at the label `done`) is its probability under
`P`. -/
theorem fiberMass_reachSetTable_of_not_active (P : G.ProdFun) (T : Finset V) {K : ℕ} {R : V}
    {j : ReachLabel K} (hj : ¬ IsReachSetActive G T R j) (τ : G.Derivation R) :
    fiberMass (reachSetTable G P T K) τ j = τ.prob P := by
  have hnone : ∀ {S : V}, ¬ IsReachSetActive G T S (none : ReachLabel K) := fun h => by
    simp [IsReachSetActive] at h
  have key : ∀ {S : V} (σ : G.Derivation S),
      fiberMass (reachSetTable G P T K) σ none = σ.prob P := by
    intro S σ
    induction σ with
    | @node R p ch ih =>
      rw [fiberMass.eq_1, Derivation.prob_node]
      exact (sum_reachSetRow_mul_of_not_active G P T hnone p _).trans
        (congrArg _ (Finset.prod_congr rfl fun o _ => ih o.1 o.2))
  cases τ with
  | node p ch =>
    rw [fiberMass.eq_1, Derivation.prob_node]
    exact (sum_reachSetRow_mul_of_not_active G P T hj p _).trans
      (congrArg _ (Finset.prod_congr rfl fun o _ => key _))

/-- **The fiber mass at an active copy**: the renormalised row on the kept set times the average,
over the eligible occurrences `o`, of the fiber mass of the child at `o` with the next label times
the probabilities under `P` of the other children. -/
theorem fiberMass_reachSetTable_node_of_active (P : G.ProdFun) (T : Finset V) {K : ℕ} {R : V}
    (i : Fin K) (h : R ∉ T ∧ (reachSetKeptSet G T R).Nonempty) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    fiberMass (reachSetTable G P T K) (Derivation.node p ch) (some i) =
      Laps.keepRow (P R) (reachSetKeptSet G T R) p *
        (((reachSetEligible G T p).card : ℝ)⁻¹ *
          ∑ o ∈ reachSetEligible G T p,
            fiberMass (reachSetTable G P T K) (ch o.1 o.2) (reachNext i) *
            ∏ o' ∈ Finset.univ.erase o, (ch o'.1 o'.2).prob P) := by
  rw [fiberMass.eq_1]
  refine (sum_reachSetRow_mul_of_active G P T i h p _).trans ?_
  congr 2
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
  congr 1
  · simp [reachMark]
  · refine Finset.prod_congr rfl fun o' ho' => ?_
    have hne : o' ≠ o := Finset.ne_of_mem_erase ho'
    have hm : reachMark G (reachNext i) o o' = none := if_neg hne
    rw [hm]
    exact fiberMass_reachSetTable_of_not_active G P T (fun h => by simp [IsReachSetActive] at h) _

/-- **The point masses of the reach-label law** at a proper subcritical `P`: the fiber mass, under
the reach rows, of the derivation at the start label. Here the live part is formed and its named law
is proper. -/
theorem reachSetLaw_singleton {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (s : V) (T : Finset V) (K : ℕ)
    (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
      ((rootedCopy G (fun _ => ReachLabel K) s).supportMask (reachSetRootTable G P s T K)) none)
    (hQ : (livePart G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr).IsProperLaw
      (liveRows G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr))
    (τ : G.Derivation s) :
    reachSetLaw G P s T K hr hQ {τ} =
      ENNReal.ofReal (fiberMass (reachSetTable G P T K) τ (reachSetStartLabel s T K)) := by
  have hrows := isProperLaw_reachSetTable G hP T K
  have hrsub := isSubcriticalLaw_reachSetTable G hP hsub T K
  have hZ1 := treeTotal_reachSetTable G hP hsub T K
  obtain ⟨_, _, -, hmass⟩ := drawLaw_rootTable G (fun _ => ReachLabel K) s
    (reachSetStartLaw s T K) (reachSetStartLaw_nonneg s T K) (sum_reachSetStartLaw s T K)
    hrows.1 (fun _ _ => hZ1 _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows hrsub _)
  refine (hmass τ).trans ?_
  simp_rw [tsum_fiber_eq_fiberMass hrows.1]
  rw [Finset.sum_eq_single (reachSetStartLabel s T K)]
  · simp [reachSetStartLaw]
  · intro a _ ha
    simp [reachSetStartLaw, ha]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **With one target rule the table is the reach table** of that rule. -/
theorem reachSetTable_singleton (P : G.ProdFun) (R₀ : V) (K : ℕ) :
    reachSetTable G P {R₀} K = reachTable G P R₀ K := by
  classical
  have hE : ∀ {R : V} (p : G.Production R), reachSetEligible G {R₀} p = reachEligible G R₀ p :=
    fun p => by simp [reachSetEligible, reachEligible]
  have hA : ∀ R : V, reachSetKeptSet G {R₀} R = reachKeptSet G R₀ R := fun R => by
    simp [reachSetKeptSet, reachKeptSet, hE]
  funext x e
  obtain ⟨R, j⟩ := x
  obtain ⟨p, c⟩ := e
  rcases j with _ | i
  · rfl
  · simp [reachSetTable, reachTable, reachSetRow, reachRow, hA, hE, reachSetLabelFactor,
      reachLabelFactor]

/-- **The reach-label law of a target set exists**: at a proper subcritical `P` the live part is
formed, its named law is proper, and the reach-label law is a probability law. -/
theorem exists_reachSetLaw {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (s : V) (T : Finset V) (K : ℕ) :
    ∃ (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
          ((rootedCopy G (fun _ => ReachLabel K) s).supportMask (reachSetRootTable G P s T K)) none)
      (hQ : (livePart G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr).IsProperLaw
        (liveRows G (fun _ => ReachLabel K) s (reachSetRootTable G P s T K) hr)),
      IsProbabilityMeasure (reachSetLaw G P s T K hr hQ) := by
  have hrows := isProperLaw_reachSetTable G hP T K
  obtain ⟨hr, hQ, h, -⟩ := drawLaw_rootTable G (fun _ => ReachLabel K) s
    (reachSetStartLaw s T K) (reachSetStartLaw_nonneg s T K) (sum_reachSetStartLaw s T K)
    hrows.1 (fun _ _ => treeTotal_reachSetTable G hP hsub T K _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows
      (isSubcriticalLaw_reachSetTable G hP hsub T K) _)
  exact ⟨hr, hQ, h⟩

end LabeledCopy

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation
open LabeledCopy DecoratedSkeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Laps' reach-a-component label -/

open Classical in
/-- **The rules in cyclic components**, as a finite set. -/
noncomputable def cyclicRules (G : Skeleton V) : Finset V :=
  Finset.univ.filter fun R => ¬ IsAcyclicComponent G R

theorem mem_cyclicRules {R : V} : R ∈ cyclicRules G ↔ ¬ IsAcyclicComponent G R := by
  classical
  simp [cyclicRules]

/-- A rule reaches a rule in a cyclic component exactly when it is not acyclic below. -/
theorem exists_mem_cyclicRules_reach_iff {R : V} :
    (∃ U ∈ cyclicRules G, G.Reach R U) ↔ ¬ IsAcyclicBelow G R := by
  simp only [mem_cyclicRules, IsAcyclicBelow, not_forall, exists_prop, mem_downClosure]
  refine exists_congr fun U => ?_
  rw [Skeleton.reach_iff_reflTransGen_refs, Relation.reflTransGen_iff_eq_or_transGen, and_comm]
  rfl

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- With minimum `0` and width `1` on every cyclic component every entry window is the point
`(0, false)`. -/
theorem entryFactor_eq_ite (h0 : ∀ C, σ.minimum C = 0) (h1 : ∀ C, σ.width C = 1) (U : V)
    (w : σ.Label) :
    σ.entryFactor U w = if w = ((0 : Fin (σ.bound + 1)), false) then 1 else 0 := by
  have hm : σ.entryMin U = 0 := by
    unfold entryMin
    split_ifs
    · rfl
    · exact h0 _
  rw [entryFactor, hm, entryWidth_eq_one h1, labelWindow_false_zero_one]

/-- With minimum `0` and width `1` on every cyclic component the decoration sum at an unlabelled
root is the derivation's probability under `P`. Here `P` is proper. -/
theorem decorationMass_unlabelled (hPp : G.IsProperLaw P) (h0 : ∀ C, σ.minimum C = 0)
    (h1 : ∀ C, σ.width C = 1) {R : V} (τ : G.Derivation R) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) = τ.prob P := by
  refine decorationMass_eq_prob_of_entries_spent hPp τ fun _ U _ _ _ => ⟨?_, entryWidth_eq_one h1 U⟩
  unfold entryMin
  split_ifs
  · rfl
  · exact h0 _

/-- **The two labels give a derivation the same mass.** At a rule in no cyclic component, with a
label that does not run out on the rules in no cyclic component, the fiber mass of the reach label
towards the cyclic components is the decoration sum of Laps at the label carrying the bit. Here `P`
is proper and the setting `σ` has minimum zero and width one at every cyclic component. -/
theorem fiberMass_reachSetTable_eq_decorationMass (hPp : G.IsProperLaw P)
    (h0 : ∀ C, σ.minimum C = 0) (h1 : ∀ C, σ.width C = 1) {K : ℕ} {R : V} (τ : G.Derivation R) :
    ∀ i : Fin K, IsAcyclicComponent G R →
      (∀ l : List V, (R :: l).IsChain (Refs G) → (∀ U ∈ R :: l, IsAcyclicComponent G U) →
        l.length ≤ (i : ℕ)) →
      fiberMass (reachSetTable G P (cyclicRules G) K) τ (some i) =
        σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), true) := by
  classical
  induction τ with
  | @node R p ch ih =>
    intro i hR hl
    set v : σ.Label := ((0 : Fin (σ.bound + 1)), true) with hv
    have hent : ∀ o : Σ S, Fin (G.mult R p S), ∑ w : σ.Label, σ.entryFactor o.1 w *
        σ.decorationMass P (ch o.1 o.2) w = (ch o.1 o.2).prob P := by
      intro o
      simp_rw [entryFactor_eq_ite h0 h1, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
      exact decorationMass_unlabelled hPp h0 h1 _
    have hdes : ∀ o : Σ S, Fin (G.mult R p S), σ.IsDesignable R v o ↔ ¬ IsAcyclicBelow G o.1 := by
      intro o
      simp [IsDesignable, hR, hv]
    have hel : reachSetEligible G (cyclicRules G) p =
        Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => σ.IsDesignable R v o := by
      ext o
      simp [reachSetEligible, hdes, exists_mem_cyclicRules_reach_iff]
    have hkept : reachSetKeptSet G (cyclicRules G) R =
        Finset.univ.filter fun p' => ∃ S, G.mult R p' S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
      ext p'
      simp only [reachSetKeptSet, reachSetEligible, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.Nonempty, exists_mem_cyclicRules_reach_iff]
      exact ⟨fun ⟨o, ho⟩ => ⟨o.1, fun h => by have := o.2.isLt; omega, ho⟩,
        fun ⟨S, hS, hSb⟩ => ⟨⟨S, ⟨0, Nat.pos_of_ne_zero hS⟩⟩, hSb⟩⟩
    have hRT : R ∉ cyclicRules G := fun h => mem_cyclicRules.1 h hR
    rw [decorationMass_node_eq_keepRow_mul]
    by_cases hb : IsAcyclicBelow G R
    · have hnb : ∀ S, G.mult R p S ≠ 0 → IsAcyclicBelow G S := fun S hS U hU =>
        hb U ((mem_downClosure G R U).2 (Or.inr (by
          rcases (mem_downClosure G S U).1 hU with rfl | h
          · exact Relation.TransGen.single ⟨p, hS⟩
          · exact Relation.TransGen.head ⟨p, hS⟩ h)))
      have hne : ¬ (reachSetKeptSet G (cyclicRules G) R).Nonempty := by
        rw [hkept]
        rintro ⟨q, hq⟩
        obtain ⟨S, hS, hSb⟩ := (Finset.mem_filter.1 hq).2
        exact hSb fun U hU => hb U ((mem_downClosure G R U).2 (Or.inr (by
          rcases (mem_downClosure G S U).1 hU with rfl | h
          · exact Relation.TransGen.single ⟨q, hS⟩
          · exact Relation.TransGen.head ⟨q, hS⟩ h)))
      rw [fiberMass_reachSetTable_of_not_active G P _ (fun h => hne h.2.2), Derivation.prob_node]
      have hks : σ.keptSet R v = Finset.univ := by
        unfold DecoratedSkeleton.keptSet
        rw [if_neg (fun h => h.1 hR), if_neg (fun h => h.2.2 hb)]
      have hD : σ.designations R v p = {none} := by
        unfold designations
        rw [if_neg]
        rintro ⟨o, ho⟩
        exact (hdes o).1 (Finset.mem_filter.1 ho).2
          (hnb o.1 fun h => by have := o.2.isLt; omega)
      rw [hks, keepRow_univ (hPp.2 R), hD, Finset.card_singleton, Finset.sum_singleton,
        Nat.cast_one, inv_one, one_mul]
      refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
      have hocc : ∀ w, σ.occFactor R v none o w = σ.entryFactor o.1 w := fun w => by
        unfold occFactor
        rw [if_pos hR, if_neg (fun h => by simp at h)]
      simp_rw [hocc]
      exact (hent o).symm
    · have hks : σ.keptSet R v = reachSetKeptSet G (cyclicRules G) R := by
        rw [hkept]
        unfold DecoratedSkeleton.keptSet
        rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, rfl, hb⟩]
      have hne : (reachSetKeptSet G (cyclicRules G) R).Nonempty := hks ▸ σ.keptSet_nonempty v
      rw [fiberMass_reachSetTable_node_of_active G P _ i ⟨hRT, hne⟩, hks]
      by_cases hp : p ∈ reachSetKeptSet G (cyclicRules G) R
      swap
      · rw [keepRow_of_not_mem hp, zero_mul, zero_mul]
      have hE : (reachSetEligible G (cyclicRules G) p).Nonempty := by
        simpa [reachSetKeptSet] using hp
      have hD : σ.designations R v p =
          (reachSetEligible G (cyclicRules G) p).image some := by
        unfold designations
        rw [← hel, if_pos hE]
      rw [hD, Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.sum_image fun _ _ _ _ h => Option.some_injective _ h]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o ho => ?_))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      congr 1
      · by_cases hac : IsAcyclicComponent G o.1
        · have href : Refs G R o.1 := ⟨p, fun h => by have := o.2.isLt; omega⟩
          have hi : 1 ≤ (i : ℕ) := hl [o.1] (by simpa using href) (by simp [hR, hac])
          have hnext : reachNext i = some ⟨(i : ℕ) - 1, by omega⟩ := dif_neg (by omega)
          have hocc : ∀ w, σ.occFactor R v (some o) o w = if w = v then 1 else 0 := fun w => by
            unfold occFactor
            rw [if_pos hR, if_pos ⟨rfl, hac⟩]
            unfold labelWindow
            by_cases hw : w = v
            · subst hw
              simp [hv]
            · rw [if_neg hw, if_neg]
              rintro ⟨h2, -, h3⟩
              exact hw (Prod.ext (Fin.ext (by simp only [hv, Fin.val_zero]; omega)) h2)
          simp_rw [hocc, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), hnext]
          refine ih o.1 o.2 _ hac fun l hc hla => ?_
          have := hl (o.1 :: l) (List.isChain_cons_cons.2 ⟨href, hc⟩) (by
            intro U hU
            rcases List.mem_cons.1 hU with rfl | hU
            · exact hR
            · exact hla U hU)
          simp only [List.length_cons] at this
          change l.length ≤ (i : ℕ) - 1
          omega
        · have hocc : ∀ w, σ.occFactor R v (some o) o w = σ.entryFactor o.1 w := fun w => by
            unfold occFactor
            rw [if_pos hR, if_neg (fun h => hac h.2)]
          simp_rw [hocc]
          rw [hent o]
          exact fiberMass_reachSetTable_of_not_active G P _
            (fun h => h.2.1 (mem_cyclicRules.2 hac)) _
      · refine Finset.prod_congr rfl fun o' ho' => ?_
        have hocc : ∀ w, σ.occFactor R v (some o) o' w = σ.entryFactor o'.1 w := fun w => by
          unfold occFactor
          rw [if_pos hR, if_neg]
          rintro ⟨h, -⟩
          exact Finset.ne_of_mem_erase ho' (Option.some_injective _ h).symm
        simp_rw [hocc]
        exact (hent o').symm

/-- **Laps' reach-a-component label is the reach label towards the cyclic components.** Let `P` be a
proper subcritical law of `G`, `s` a start, and `σ` the setting with minimum `0` and width `1` on
every cyclic component and the switch on. For every budget `K` larger than the length of every list
`l` of rules for which `s, l` is a chain of references through rules in no cyclic component, the
forced law of `σ` is the reach-label law with budget `K` whose target set is the set of the rules in
cyclic components. Here the live part is formed and its named law is proper. -/
theorem forcedLaw_eq_reachSetLaw (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (s : V)
    (h0 : ∀ C, σ.minimum C = 0) (h1 : ∀ C, σ.width C = 1) (hsw : σ.switch = true) {K : ℕ}
    (hK : ∀ l : List V, (s :: l).IsChain (Refs G) → (∀ U ∈ s :: l, IsAcyclicComponent G U) →
      l.length < K)
    (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
      ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
        (reachSetRootTable G P s (cyclicRules G) K)) none)
    (hQ : (livePart G (fun _ => ReachLabel K) s
        (reachSetRootTable G P s (cyclicRules G) K) hr).IsProperLaw
      (liveRows G (fun _ => ReachLabel K) s (reachSetRootTable G P s (cyclicRules G) K) hr)) :
    σ.forcedLaw P hP s = reachSetLaw G P s (cyclicRules G) K hr hQ := by
  classical
  refine Measure.ext_of_singleton fun τ => ?_
  rw [reachSetLaw_singleton G hP hsub, forcedLaw_singleton_eq_decorationMass hP hsub]
  by_cases hs : IsAcyclicComponent G s
  · have hK0 : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (hK [] (by simp) (by simpa using hs))
    have hsT : s ∉ cyclicRules G := fun h => mem_cyclicRules.1 h hs
    have hlab : reachSetStartLabel s (cyclicRules G) K = some ⟨K - 1, by omega⟩ :=
      dif_pos ⟨hK0, hsT⟩
    rw [hlab, fiberMass_reachSetTable_eq_decorationMass (σ := σ) hP h0 h1 τ _ hs
      (fun l hc hl => by
        have := hK l hc hl
        change l.length ≤ K - 1
        omega)]
    rw [Finset.sum_eq_single ((0 : Fin (σ.bound + 1)), true)]
    · simp [startLaw, hs, hsw, labelWindow]
    · intro w _ hw
      have : σ.startLaw s w = 0 := by
        unfold startLaw labelWindow
        rw [if_pos hs, if_neg]
        rintro ⟨h2, -, h3⟩
        exact hw (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) (h2.trans hsw))
      rw [this, ENNReal.ofReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have hlab : reachSetStartLabel s (cyclicRules G) K = none :=
      dif_neg fun h => h.2 (mem_cyclicRules.2 hs)
    rw [hlab, fiberMass_reachSetTable_of_not_active G P _ (fun h => by
      simp [IsReachSetActive] at h)]
    rw [Finset.sum_eq_single ((0 : Fin (σ.bound + 1)), false)]
    · rw [startLaw, if_neg hs, entryFactor_eq_ite h0 h1, if_pos rfl,
        decorationMass_unlabelled hP h0 h1, ENNReal.ofReal_one, one_mul]
    · intro w _ hw
      rw [startLaw, if_neg hs, entryFactor_eq_ite h0 h1, if_neg hw, ENNReal.ofReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- **The number of rules in no cyclic component is a budget that serves**: a list of such rules,
each referenced by the one before, has no repetition. -/
theorem length_lt_card_of_isChain_refs (s : V) (l : List V) (hc : (s :: l).IsChain (Refs G))
    (hl : ∀ U ∈ s :: l, IsAcyclicComponent G U) :
    l.length < (Finset.univ.filter fun R => IsAcyclicComponent G R).card := by
  have hnd : (s :: l).Nodup := by
    have hp : (s :: l).Pairwise (Relation.TransGen (Refs G)) :=
      (hc.imp fun _ _ h => Relation.TransGen.single h).pairwise
    refine hp.imp_of_mem fun {a b} ha _ hab h => ?_
    subst h
    have hac := hl a ha
    obtain ⟨S, haS, hSa⟩ := Relation.TransGen.head'_iff.mp hab
    have hSc : S ∈ component G a := (mem_component_iff_reach_and_reach G).2
      ⟨(Skeleton.reach_iff_reflTransGen_refs).2 (.single haS),
        (Skeleton.reach_iff_reflTransGen_refs).2 hSa⟩
    rw [hac.1, Finset.mem_singleton] at hSc
    exact hac.2 (hSc ▸ haS)
  calc l.length < (s :: l).length := by simp
    _ = (s :: l).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ _ := Finset.card_le_card fun U hU =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hl U (List.mem_toFinset.1 hU)⟩

/-- **The reach label with a target set, and Laps' label.** Let `G` be admissible with start `s` and
`P` its pricing output at a share vector. With one target rule the set-target table is the reach
table. At every setting with minimum `0` and width `1` on every cyclic component and the switch on,
the forced law of `P` from `s` is the set-target reach-label law whose target is the set of rules in
cyclic components, for every budget at least the number of rules on any path from `s` through rules
in no cyclic component; and the number of rules in no cyclic component is such a budget. -/
theorem reachLabel_of_laps_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    (∀ (R₀ : V) (K : ℕ), reachSetTable G (G.chart γ m) {R₀} K =
      reachTable G (G.chart γ m) R₀ K) ∧
    (∀ (σ : DecoratedSkeleton G), (∀ C, σ.minimum C = 0) → (∀ C, σ.width C = 1) →
      σ.switch = true → ∀ K : ℕ,
      (∀ l : List V, (s :: l).IsChain (Refs G) → (∀ U ∈ s :: l, IsAcyclicComponent G U) →
        (s :: l).length ≤ K) →
      ∃ hP : G.IsProperLaw (G.chart γ m),
      ∃ (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
            ((rootedCopy G (fun _ => ReachLabel K) s).supportMask
              (reachSetRootTable G (G.chart γ m) s (cyclicRules G) K)) none)
        (hQ : (livePart G (fun _ => ReachLabel K) s
            (reachSetRootTable G (G.chart γ m) s (cyclicRules G) K) hr).IsProperLaw
          (liveRows G (fun _ => ReachLabel K) s
            (reachSetRootTable G (G.chart γ m) s (cyclicRules G) K) hr)),
        σ.forcedLaw (G.chart γ m) hP s =
          reachSetLaw G (G.chart γ m) s (cyclicRules G) K hr hQ) ∧
    ∀ l : List V, (s :: l).IsChain (Refs G) → (∀ U ∈ s :: l, IsAcyclicComponent G U) →
      (s :: l).length ≤ Nat.card {R : V // IsAcyclicComponent G R} := by
  classical
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  refine ⟨fun R₀ K => reachSetTable_singleton G _ R₀ K, fun σ h0 h1 hsw K hK => ?_,
    fun l hc hl => ?_⟩
  · obtain ⟨hr, hQ, -⟩ := exists_reachSetLaw G hP hsub s (cyclicRules G) K
    exact ⟨hP, hr, hQ, forcedLaw_eq_reachSetLaw hP hsub s h0 h1 hsw
      (fun l hc hl => Nat.lt_of_succ_le (hK l hc hl)) hr hQ⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Nat.succ_le_of_lt (length_lt_card_of_isChain_refs s l hc hl)).trans (le_of_eq ?_)
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

end Laps

end PricedGrammars
