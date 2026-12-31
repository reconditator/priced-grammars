/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedLawSearchInput
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Spent copies fall back to the base row, the kept ratios, and the base setting

For a law `P` of a grammar `G` and a setting of the decorated skeleton, this file reads the
decorated skeleton's rows (`Laps.DecoratedSkeleton.rows`) at a *spent* copy (a rule of a cyclic
component with count `0`) and at an *unlabelled* copy (a rule of an acyclic component with the reach
bit off): there every production is kept, no child is designated, the production masses are `P`'s,
every in-component child of a cyclic rule is spent and unlabelled, and every child outside the
component enters with its own window. It also proves that, at every copy, kept productions stand in
`P`'s ratios, and that at the setting with minimum `0`, width `1` and the switch off the forced law
is `P`'s derivation law.

## Main results

* `Laps.DecoratedSkeleton.sum_rows_of_spent`, `Laps.DecoratedSkeleton.allowed_child_of_spent`,
  `Laps.DecoratedSkeleton.rows_apply_of_spent` — at a spent or unlabelled copy of a rule (for a
  proper `P`): the production masses are `P`'s; on an allowed production the in-component children
  of a cyclic rule carry `(0, false)` and the other children an entry label; the row is `P`'s row
  times the point mass at `(0, false)` per in-component child of a cyclic rule and the entry window
  per other child.
* `Laps.DecoratedSkeleton.sum_spentFactor_mul_le` — at a spent or unlabelled copy, the label law
  of a child occurrence (the point mass at `(0, false)` or the entry window) averages a function to
  at most any bound it meets wherever that law is nonzero.
* `Laps.DecoratedSkeleton.sum_rows_mul_eq` — for a strictly positive `P`, at every copy, the masses
  of two kept productions are in the ratio of `P`.
* `Laps.DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced` — at a setting with minimum
  `0` and width `1` on every cyclic component and the switch off, the forced law of a proper
  subcritical `P` is the derivation law of `P`; `Laps.DecoratedSkeleton.forcedLaw_unforced` is its
  instance at `Laps.DecoratedSkeleton.unforced`.
* `Laps.DecoratedSkeleton.candidateSteps_eq_nil_of_isAcyclicBelow`,
  `Laps.forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow` — from a start that reaches no
  cyclic component no setting offers a candidate step, and for a proper subcritical `P` whose forced
  laws are probability laws every stage law of the search is the derivation law of `P`.

## Modeling decisions

* A copy is spent or unlabelled by the disjunction `(¬ acyclic ∧ count = 0) ∨ (acyclic ∧ bit
  off)`; the inert label component is unconstrained, so the statements also cover copies no
  derivation from a canonical start reaches.
* The base-setting result is stated for any setting whose minima are `0`, widths `1` and switch
  off, so it covers every structure built with those fields
  (`Laps.DecoratedSkeleton.unforced` among them). Its proof lifts each derivation of `G` to the
  derivation labelled `(0, false)` everywhere (`ReplicatingAnnotation.annotateWith`), whose
  likelihood under the labelled rows is `P`'s, and compares two probability laws on a countable
  set point by point.

## Scope

The row facts are statements about one row; the law of a whole subtree below a spent node is read
from them by the context-freeness of the labelled law, which is not restated here. The ratio
statement needs a strictly positive `P`; the facts on the production masses and on the row at a
spent or unlabelled copy need `P` proper; the base-setting result needs `P` proper and subcritical.
Nothing here treats the truncation of the fall-back at the next entry into a cyclic component.

## Tags

decorated skeleton, spent copy, fall-back, entry window, kept set, base setting
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

namespace DecoratedSkeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {σ : DecoratedSkeleton G}

/-- A spent or unlabelled copy is neither a forced-stay copy (an exit rule of a cyclic component
with a nonzero count) nor a node of an acyclic component carrying the reach bit. -/
theorem not_forcedStay_of_spent {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false)) :
    ¬ ((¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R) ∨
      (IsAcyclicComponent G R ∧ j.2 = true)) := by
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h2 h4
  · exact h1 h3
  · exact h3 h1
  · rw [h4] at h2
    exact Bool.false_ne_true h2

/-- At a spent or unlabelled copy no child occurrence can be designated: the designations are
`{none}`. -/
theorem designations_eq_of_spent {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false))
    (p : G.Production R) : σ.designations R j p = {none} := by
  classical
  have hnd : ∀ o : Σ S, Fin (G.mult R p S), ¬ σ.IsDesignable R j o := by
    rintro o (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h3 h1
    · rw [h4] at h2
      exact Bool.false_ne_true h2
    · exact h2 h4
    · exact h1 h3
  unfold designations
  rw [if_neg]
  rintro ⟨o, ho⟩
  exact hnd o (Finset.mem_filter.mp ho).2

/-- At a spent or unlabelled copy of a rule, the restricted row is the row. Here `P` is proper. -/
theorem keepRow_of_spent {P : G.ProdFun} (hPp : G.IsProperLaw P) {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false))
    (p : G.Production R) : keepRow (P R) (σ.keptSet R j) p = P R p := by
  rw [keptSet_eq_univ (not_forcedStay_of_spent hj)]
  exact keepRow_univ (hPp.2 R) p

/-- **The fall-back, production masses**: at a spent or unlabelled copy of a rule, the mass of every
production summed over its child labels is the base row. Here `P` is proper. -/
theorem sum_rows_of_spent {P : G.ProdFun} (hPp : G.IsProperLaw P) {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false))
    (p : G.Production R) :
    ∑ c : ValueTuple G (fun _ => σ.Label) p, σ.rows P ⟨R, j⟩ ⟨p, c⟩ = P R p := by
  change ∑ c, keepRow (P R) (σ.keptSet R j) p * σ.labelFactor R j p c = _
  rw [← Finset.mul_sum, sum_labelFactor, mul_one, keepRow_of_spent hPp hj p]

/-- **The fall-back, child labels**: on an allowed production of a spent or unlabelled copy, an
in-component child of a cyclic rule carries the spent unlabelled label `(0, false)`, and a child
outside the component carries a label of its component's entry window. -/
theorem allowed_child_of_spent {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false))
    {e : σ.replicate.Production ⟨R, j⟩} (he : σ.Allowed ⟨R, j⟩ e) (o : Σ S, Fin (G.mult R e.1 S)) :
    (o.1 ∈ component G R → ¬ IsAcyclicComponent G R →
        e.2 o = ((0 : Fin (σ.bound + 1)), false)) ∧
      (o.1 ∉ component G R → σ.entryFactor o.1 (e.2 o) ≠ 0) := by
  refine ⟨fun ho hR => ?_, fun ho => ?_⟩
  · have hj0 : (j.1 : ℕ) = 0 := by
      rcases hj with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hR
    have h1 := count_eq_zero_of_allowed_of_spent he hR hj0 ho
    have h2 := (count_le_of_allowed he hR ho).2
    exact Prod.ext (Fin.ext h1) h2
  · obtain ⟨-, d, hd, hne⟩ := he
    rw [designations_eq_of_spent hj, Finset.mem_singleton] at hd
    subst hd
    have h := hne o
    unfold occFactor at h
    split_ifs at h with h1 h2
    · exact absurd h2.1 (Option.some_ne_none o).symm
    · exact h
    · exact h

open Classical in
/-- **The fall-back, the row**: at a spent or unlabelled copy of a rule, the row of a labelled
production is the base row times, per child occurrence, the point mass at the spent unlabelled label
for an in-component child of a cyclic rule and the entry window otherwise. Here `P` is proper. -/
theorem rows_apply_of_spent {P : G.ProdFun} (hPp : G.IsProperLaw P) {R : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false))
    (p : G.Production R) (c : ValueTuple G (fun _ => σ.Label) p) :
    σ.rows P ⟨R, j⟩ ⟨p, c⟩ = P R p * ∏ o : Σ S, Fin (G.mult R p S),
      (if o.1 ∈ component G R ∧ ¬ IsAcyclicComponent G R then
        (if c o = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
      else σ.entryFactor o.1 (c o)) := by
  rw [rows_apply, keepRow_of_spent hPp hj p]
  congr 1
  unfold labelFactor
  rw [designations_eq_of_spent hj, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one,
    inv_one, one_mul]
  refine Finset.prod_congr rfl fun o _ => ?_
  unfold occFactor
  by_cases hac : IsAcyclicComponent G R
  · rw [if_pos hac, if_neg (fun h => (Option.some_ne_none o).symm h.1), if_neg (fun h => h.2 hac)]
  · have hj0 : (j.1 : ℕ) = 0 := by
      rcases hj with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hac
    rw [if_neg hac]
    by_cases ho : o.1 ∈ component G R
    · rw [if_pos ho, if_pos hj0, if_pos ⟨ho, hac⟩]
      unfold labelWindow
      by_cases hc : c o = ((0 : Fin (σ.bound + 1)), false)
      · rw [if_pos hc, hc]
        simp
      · rw [if_neg hc, if_neg]
        rintro ⟨h1, -, h3⟩
        exact hc (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1)
    · rw [if_neg ho, if_neg (fun h => ho h.1)]

/-- **The caller's ratios**: within the row of every copy, two kept productions, their masses
summed over the child labels, stand in the ratio of the base row, for a strictly positive law. -/
theorem sum_rows_mul_eq {P : G.ProdFun} (hPpos : G.IsPositiveLaw P) (R : V) (j : σ.Label)
    {p p' : G.Production R} (hp : p ∈ σ.keptSet R j) (hp' : p' ∈ σ.keptSet R j) :
    (∑ c : ValueTuple G (fun _ => σ.Label) p, σ.rows P ⟨R, j⟩ ⟨p, c⟩) * P R p' =
      (∑ c : ValueTuple G (fun _ => σ.Label) p', σ.rows P ⟨R, j⟩ ⟨p', c⟩) * P R p := by
  change (∑ c, keepRow (P R) (σ.keptSet R j) p * σ.labelFactor R j p c) * P R p' =
    (∑ c, keepRow (P R) (σ.keptSet R j) p' * σ.labelFactor R j p' c) * P R p
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_labelFactor, sum_labelFactor, mul_one, mul_one]
  exact keepRow_mul_eq (Finset.sum_pos (fun k _ => hPpos R k) ⟨p, hp⟩).ne' hp hp'

/-- A relabelling by the constant label `v₀`, rooted at `v₀`, applies only productions at copies
labelled `v₀` whose child labels are all `v₀`. -/
theorem uses_annotateWith_const {v₀ : σ.Label} {R : V} (w : G.Derivation R) :
    ∀ ψ : DerivationNodes.Node w → σ.Label, (∀ x, ψ x = v₀) →
      ∀ a ∈ (annotateWith (Φ := fun _ => σ.Label) w ψ v₀).uses,
        a.1.2 = v₀ ∧ ∀ o, a.2.2 o = v₀ := by
  induction w with
  | node p ch ih =>
    intro ψ hψ a ha
    unfold annotateWith Derivation.uses at ha
    rw [Multiset.mem_cons, Multiset.mem_sum] at ha
    rcases ha with rfl | ⟨⟨⟨S, k⟩, i⟩, -, hyk⟩
    · exact ⟨rfl, fun o => hψ _⟩
    · have hk : k = v₀ := by
        rw [← ((occIndex (Φ := fun _ => σ.Label) (childValues ψ) S k).symm i).2]
        exact hψ _
      subst hk
      exact ih S _ _ (fun x => hψ _) a hyk

/-- **The base at zero**: at a setting with minimum `0` and width `1` on every cyclic component and
the switch off, the forced law of a proper subcritical base law is the base derivation law. -/
theorem forcedLaw_eq_derivationMeasure_of_unforced (hmin : ∀ C, σ.minimum C = 0)
    (hwid : ∀ C, σ.width C = 1) (hsw : σ.switch = false) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V) :
    σ.forcedLaw P hPp s = G.derivationMeasure P hPp s := by
  classical
  set v₀ : σ.Label := ((0 : Fin (σ.bound + 1)), false) with hv₀
  have hentry : ∀ (S : V) (v : σ.Label), σ.entryFactor S v = if v = v₀ then 1 else 0 := by
    intro S v
    have h1 : σ.entryMin S = 0 := by
      unfold entryMin
      split_ifs
      · rfl
      · exact hmin _
    have h2 : σ.entryWidth S = 1 := by
      unfold entryWidth
      split_ifs
      · rfl
      · exact hwid _
    rw [entryFactor, h1, h2, labelWindow_false_zero_one]
  have hstart : ∀ v : σ.Label, σ.startLaw s v = if v = v₀ then 1 else 0 := by
    intro v
    unfold startLaw
    by_cases h : IsAcyclicComponent G s
    · rw [if_pos h, hsw, labelWindow_false_zero_one]
    · rw [if_neg h, hentry]
  have hsub := isSubcriticalLaw_rows (σ := σ) hPp hPsub
  set μ' := σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨s, v₀⟩
  have hforced : σ.forcedLaw P hPp s =
      Measure.map (fun u : σ.replicate.Derivation ⟨s, v₀⟩ =>
        (eraseValues u : G.Derivation s)) μ' := by
    unfold forcedLaw
    rw [Finset.sum_eq_single v₀]
    · rw [hstart, if_pos rfl, ENNReal.ofReal_one, one_smul]
    · intro v _ hv
      rw [hstart, if_neg hv, ENNReal.ofReal_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ v₀) h
  rw [hforced]
  set ν := Measure.map (fun u : σ.replicate.Derivation ⟨s, v₀⟩ =>
    (eraseValues u : G.Derivation s)) μ'
  set μ := G.derivationMeasure P hPp s
  -- the rows at a canonical production are the base row
  have hrow : ∀ a : Σ x : (Σ _ : V, σ.Label), σ.replicate.Production x,
      a.1.2 = v₀ → (∀ o, a.2.2 o = v₀) → σ.rows P a.1 a.2 = P a.1.1 a.2.1 := by
    rintro ⟨⟨R, j⟩, ⟨p, c⟩⟩ hj hc
    simp only at hj hc
    subst hj
    have hsp : (¬ IsAcyclicComponent G R ∧ ((v₀.1 : Fin (σ.bound + 1)) : ℕ) = 0) ∨
        (IsAcyclicComponent G R ∧ v₀.2 = false) := by
      by_cases h : IsAcyclicComponent G R
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
    rw [rows_apply_of_spent hPp hsp p c]
    rw [Finset.prod_eq_one, mul_one]
    intro o _
    rw [hc o]
    split_ifs
    · rfl
    · rw [hentry, if_pos rfl]
  -- the canonical lift of a derivation
  have hlift : ∀ τ : G.Derivation s, μ {τ} ≤ ν {τ} := by
    intro τ
    set u := annotateWith (Φ := fun _ => σ.Label) τ (fun _ => v₀) v₀
    have herase : (eraseValues u : G.Derivation s) = τ := eraseValues_annotateWith τ _ _
    have hprob : u.prob (σ.rows P) = τ.prob P := by
      rw [Derivation.prob_eq, Derivation.prob_eq, ← herase,
        ReplicatingLaw.uses_eraseValues, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      obtain ⟨h1, h2⟩ := uses_annotateWith_const τ _ (fun _ => rfl) a ha
      exact hrow a h1 h2
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton τ)]
    calc μ {τ} = ENNReal.ofReal (τ.prob P) :=
          RootConditioning.derivationMeasure_singleton G hPp hPsub τ
      _ = μ' {u} := by
          rw [RootConditioning.derivationMeasure_singleton _ (isProperLaw_rows hPp.1) hsub u, hprob]
      _ ≤ μ' ((fun u : σ.replicate.Derivation ⟨s, v₀⟩ =>
            (eraseValues u : G.Derivation s)) ⁻¹' {τ}) :=
          measure_mono fun x hx => by
            rw [Set.mem_singleton_iff.mp hx]
            exact herase
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_derivationMeasure hPp hPsub s
  have hμ' : IsProbabilityMeasure μ' :=
    isProbabilityMeasure_derivationMeasure (isProperLaw_rows hPp.1) hsub ⟨s, v₀⟩
  have hν : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  refine (Measure.ext_of_singleton fun τ => ?_).symm
  refine le_antisymm (hlift τ) (not_lt.mp fun hlt => ?_)
  have h := ENNReal.tsum_lt_tsum (f := fun τ => μ {τ}) (g := fun τ => ν {τ})
    (by rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _) hlift hlt
  rw [InformationTheory.tsum_measure_singleton, InformationTheory.tsum_measure_singleton,
    measure_univ, measure_univ] at h
  exact lt_irrefl _ h

/-- **The base at zero**: at the unforced setting (minimum `0`, width `1`, switch off) the forced
law from a rule is the derivation law from it. Here `P` is proper and subcritical. -/
theorem forcedLaw_unforced {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) :
    (DecoratedSkeleton.unforced G).forcedLaw P hPp s = G.derivationMeasure P hPp s :=
  forcedLaw_eq_derivationMeasure_of_unforced (fun _ => rfl) (fun _ => rfl) rfl hPp hPsub s

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

open Classical in
/-- The label law of a child occurrence at a spent or unlabelled copy is a probability vector:
an average of the child's decoration sums against it is at most any bound met wherever the
law is nonzero. -/
theorem sum_spentFactor_mul_le {T : V} {p : G.Production T} (o : Σ S, Fin (G.mult T p S))
    (g : σ.Label → ℝ) {B : ℝ}
    (hg : ∀ w, (if o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T then
        (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
      else σ.entryFactor o.1 w) ≠ 0 → g w ≤ B) :
    ∑ w : σ.Label, (if o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T then
        (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
      else σ.entryFactor o.1 w) * g w ≤ B := by
  by_cases h : o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T
  · simp_rw [if_pos h] at hg ⊢
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    exact hg _ (if_pos rfl ▸ one_ne_zero)
  · simp_rw [if_neg h] at hg ⊢
    calc ∑ w : σ.Label, σ.entryFactor o.1 w * g w ≤ ∑ w : σ.Label, σ.entryFactor o.1 w * B :=
          Finset.sum_le_sum fun w _ => by
            by_cases hw : σ.entryFactor o.1 w = 0
            · rw [hw, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hg w hw) (labelWindow_nonneg _ _ _ _)
      _ = B := by
          rw [← Finset.sum_mul, show ∑ w : σ.Label, σ.entryFactor o.1 w = 1 from
            sum_labelWindow _ (σ.entryWidth_pos _) (σ.entryMin_add_entryWidth_le _), one_mul]

open PricedGrammars.StageSearch in
/-- **No candidate step without a reachable cyclic component**: when every rule reachable from `s`
has an acyclic component, no setting offers a candidate step at `s`. -/
theorem candidateSteps_eq_nil_of_isAcyclicBelow {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V}
    (hacyc : PricedGrammars.Condensation.IsAcyclicBelow G s)
    (σ : PricedGrammars.Laps.DecoratedSkeleton G) :
    PricedGrammars.Laps.DecoratedSkeleton.candidateSteps s σ = [] := by
  classical
  have hnot : ∀ C : G.CycComponent, ¬ IsReachedComponent G s C := by
    rintro ⟨C, hC⟩ ⟨R, hRC, hR⟩
    exact CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hRC (hacyc R hR)
  unfold DecoratedSkeleton.candidateSteps
  simp [hnot, hacyc]

end

end DecoratedSkeleton

open PricedGrammars.StageSearch in
/-- **Every stage law is the base law without a reachable cyclic component**: for a proper
subcritical `P` and a start `s` from which no cyclic component is reachable, every stage law of the
search over settings, at every mode, step cap and clock, is the base derivation law of `P` from `s`.
Here every forced law of `P` from `s` is a probability law. -/
theorem forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow {V : Type} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {s : V}
    [DecidableEq (G.Derivation s)] {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hprob : ∀ (σ : PricedGrammars.Laps.DecoratedSkeleton G),
      MeasureTheory.IsProbabilityMeasure (σ.forcedLaw P hPp s))
    (hacyc : PricedGrammars.Condensation.IsAcyclicBelow G s)
    (mode : PricedGrammars.StageSearch.SearchMode) (stepCap : ℕ) (N : ℕ → ℕ) (j : ℕ) :
    (↑(PricedGrammars.Laps.forcedStageLaws G s P hPp hprob mode stepCap N j) :
    MeasureTheory.Measure (G.Derivation s)) = G.derivationMeasure P hPp s := by
  have hset := stageSetting_eq_initial_of_steps_nil (DecoratedSkeleton.unforced G) mode stepCap N
    (stageSearchInput s (forcedLawMap P hPp s hprob))
    (fun _ _ _ => DecoratedSkeleton.candidateSteps_eq_nil_of_isAcyclicBelow hacyc _) j
  rw [forcedStageLaws, stageLaws, hset, coe_forcedLawMap]
  exact DecoratedSkeleton.forcedLaw_unforced hPp hPsub s

end Laps

end PricedGrammars
