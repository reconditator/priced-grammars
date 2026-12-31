/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.HeavyHeadMeasure
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Sweep.HeadExactSmallAtoms
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The atom bound of the forced law

Fix a grammar `G`, a proper subcritical law `P` and a setting of the decorated skeleton
(`Laps.DecoratedSkeleton`). The forced law (`Laps.DecoratedSkeleton.forcedLaw`) gives a derivation
the decoration sums (`Laps.DecoratedSkeleton.decorationMass`) of its labelled versions, averaged
over the start label. This file shows that, once the switch is on and every width is large, no
derivation keeps a large forced mass.

Let `ρ < 1` bound the row of every stay of every exit rule (a rule of a cyclic component that
offers an exit). Inside a cyclic component, summing a
derivation's decoration sums over all the counts it may carry gives at most `1 / (1 − ρ)`,
whatever the setting: a forced stay spends one count, and once the counts are spent every further
exit rule passed is paid by a stay of mass at most `ρ`. An entry into a cyclic component `C` draws
its count uniformly from a window of `W_C` values, so it contributes at most `1 / ((1 − ρ) W_C)`.
Under the switch every derivation from a start that reaches a cyclic component makes such an entry,
or starts inside one. So every point mass of the forced law is at most `1 / ((1 − ρ) W)` when
every width is at least `W`.

## Main definitions

* `Laps.DecoratedSkeleton.decorationCountSum` — the decoration sums of a derivation summed over
  every count with the bit off.

## Main results

* `Laps.DecoratedSkeleton.one_sub_mul_decorationCountSum_add_le` — for a proper `P` and `ρ ≤ 1`
  bounding the rows of the stays of the exit rules: from a rule of a cyclic component,
  `(1 − ρ) Σ_ℓ D(τ, ℓ) + ρ D(τ, 0) ≤ 1`, at every setting, with `D(τ, ℓ)` the decoration sum of `τ`
  at the count `ℓ` with the bit off; hence `Laps.DecoratedSkeleton.decorationCountSum_le`
  (`Σ_ℓ D(τ, ℓ) ≤ 1 / (1 − ρ)` for `0 ≤ ρ < 1`).
* `Laps.DecoratedSkeleton.decorationMass_reachBit_le` — for a proper `P`: from a rule of an
  acyclic component that reaches a cyclic component, the decoration sum at the label with the bit is
  at most any bound `β ≥ 0` on the entry averages into the cyclic components.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width` — for a proper subcritical `P`, `ρ`
  as above with `0 ≤ ρ < 1`, the switch on, every width at least `W ≥ 1` and a start from which a
  cyclic component is reachable: every forced point mass is at most `1 / ((1 − ρ) W)`.
* `Laps.exists_setting_forcedLaw_singleton_le` — for a proper, strictly positive,
  subcritical `P` and a start reaching a cyclic component, every `ε > 0` admits a setting, switch
  on, under which every derivation has forced mass at most `ε`.
* `Laps.exists_setting_headExactReading_le` — under the same hypotheses on `P` and the start, over a
  history of probability laws whose head-exact total at a finite head `H₀` is at most `δ N_F`
  (`δ > 0`, `N_F` the number of draws of the history), some setting's forced law, drawn `m ≥ 1` more
  times, keeps the head-exact reading at most `δ` at `H₀` united with its heavy head at
  `1 / (N_F + m)`.
* `Laps.DecoratedSkeleton.le_tsum_decorationMass_rpow` — Jensen's inequality for the powered sums
  of the decoration sums at every setting, every nonnegative `P` and every order in `[0, 1]`.
* Helpers: `Laps.DecoratedSkeleton.decorationMass_node_eq_keepRow_mul` (the decoration sum of a
  node through its designations), `Laps.DecoratedSkeleton.decorationMass_node_le_avg_targetLabel`,
  `Laps.DecoratedSkeleton.decorationMass_node_zero_le`. The exit-rule stay bound `ρ < 1`
  (`Laps.exists_lt_one_forall_isCyclicExitRule_isStay_le`) and the entry window's `1 / W` split
  (`Laps.DecoratedSkeleton.sum_entryFactor_mul_le`) are proved in `ForcedStaySegments` and
  `DecoratedSkeleton`; the remaining elementary steps live beside their subjects
  (`ComponentStructure`, `DecoratedLaw`, `LapsDecorationSum`).

## Modeling decisions

* **The constant `ρ`** is any number bounding the row `P(p)` of every stay `p` of every exit rule,
  one constant for all the cyclic components. It is neither the largest subtree mass
  (`Laps.largestSubtreeMass`) nor the forced-stay factor (`Laps.forcedStayFactor`): it
  prices an exit rule passed after the counts are spent. For a strictly positive proper law it
  exists below one because an exit rule also has an exit, of positive mass.
* **The bound inside a component is an invariant**, `(1 − ρ) Σ_ℓ D(τ, ℓ) + ρ D(τ, 0) ≤ 1`, proved by
  induction on the derivation for every component shape (branching, choice, exit-free rules, entries
  into other components below, each priced at most one); only the decoration sum at a positive count
  through the designated child and the spent fall-back are read.
* **The setting.** The minima are arbitrary; the widths enter only through the entry windows.
  The existence results choose the setting with minimum `0` and the same width on every cyclic
  component and the switch on.
* **Pricing.** The decorated skeleton's rows name the law of the labelled derivations; a generator
  draws from their draw law, and their door share vector on the decorated skeleton is
  `Laps.DecoratedSkeleton.installedShares` (`Laps.DecoratedSkeleton.chart_installedShares`).
  Nothing here edits a row or a law; every bound is on sums of likelihoods of those rows.
* **The head-exact reading** is reduced to the atom bound by
  `Ramp.headExactReading_le_of_measure_singleton_le`, with `ε = δ / (N_F + m)`; the
  forced law is a probability law by `Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw` and
  `Laps.DecoratedSkeleton.isSubcriticalLaw_rows`.

## Scope

The bound `1 / ((1 − ρ) W)` is uniform over the derivations and not claimed tight. Strict positivity
of `P` is used only to find `ρ < 1`; subcriticality only to read point masses through the decoration
sums. Admissibility of the grammar (productivity, positive charges, reachability of every rule) is
not used. The switch is required on in `Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width`
even when the start is cyclic, where it plays no role. Nothing is claimed when no cyclic component
is reachable from the start. The head-exact result is an existence statement; the setting it gives
depends on `δ`, `N_F` and `m`.

## Tags

forced law, atom bound, decorated skeleton, forced stay, exit rule, entry window, head-exact reading
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace DecoratedSkeleton

/-- **The decoration sums over the counts**: the decoration sums of a derivation `τ` at the labels
`(ℓ, false)`, summed over every count `ℓ ∈ {0, …, K}`, `K` the setting's largest count
(`Laps.DecoratedSkeleton.bound`). -/
def decorationCountSum (σ : DecoratedSkeleton G) (P : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  ∑ m : Fin (σ.bound + 1), σ.decorationMass P τ (m, false)

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **The decoration sum of a node through its designations**: the restricted row of the
production times the average, over the designations, of the product over the child occurrences
of the children's decoration sums averaged against their occurrence factors. -/
theorem decorationMass_node_eq_keepRow_mul {R : V} (v : σ.Label) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    σ.decorationMass P (Derivation.node p ch) v = keepRow (P R) (σ.keptSet R v) p *
      (((σ.designations R v p).card : ℝ)⁻¹ * ∑ d ∈ σ.designations R v p,
        ∏ o : Σ S, Fin (G.mult R p S),
          ∑ w : σ.Label, σ.occFactor R v d o w * σ.decorationMass P (ch o.1 o.2) w) := by
  set keep := keepRow (P R) (σ.keptSet R v) p with hkeep
  set D := σ.designations R v p with hD
  rw [decorationMass.eq_1]
  have h1 : ∀ c : ValueTuple G (fun _ => σ.Label) p,
      σ.rows P ⟨R, v⟩ ⟨p, c⟩ * ∏ o, σ.decorationMass P (ch o.1 o.2) (c o) =
        keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, ∏ o,
          (σ.occFactor R v d o (c o) * σ.decorationMass P (ch o.1 o.2) (c o))) := by
    intro c
    change keep * σ.labelFactor R v p c * _ = _
    unfold labelFactor
    calc keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, ∏ o, σ.occFactor R v d o (c o)) *
          ∏ o, σ.decorationMass P (ch o.1 o.2) (c o)
        = keep * ((D.card : ℝ)⁻¹ * ((∑ d ∈ D, ∏ o, σ.occFactor R v d o (c o)) *
          ∏ o, σ.decorationMass P (ch o.1 o.2) (c o))) := by ring
      _ = _ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun d _ => ?_
  exact (Fintype.prod_sum fun o w =>
    σ.occFactor R v d o w * σ.decorationMass P (ch o.1 o.2) w).symm

open Classical in
/-- **A labelled node at a positive count, through its in-component children**: at a node of a rule
of a cyclic component carrying a positive count, the decoration sum is at most the average, over the
in-component child occurrences, of their decoration sums at the label the continuation receives (`0`
when there is no in-component child). Here `P` is proper. -/
theorem decorationMass_node_le_avg_targetLabel (hPp : G.IsProperLaw P) {R : V}
    (hR : ¬ IsAcyclicComponent G R) {v : σ.Label} (hv : (v.1 : ℕ) ≠ 0) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    σ.decorationMass P (Derivation.node p ch) v ≤
      (((Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => o.1 ∈ component G R).card : ℝ))⁻¹ *
        ∑ o ∈ Finset.univ.filter (fun o : Σ S, Fin (G.mult R p S) => o.1 ∈ component G R),
          σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R v) := by
  set I := Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => o.1 ∈ component G R with hI
  have hC : component G R ∈ cycComponents G := (mem_cycComponents G _).2 ⟨R, hR, rfl⟩
  rw [decorationMass_node_eq_keepRow_mul]
  by_cases hne : I.Nonempty
  · have hdes : ∀ o : Σ S, Fin (G.mult R p S), σ.IsDesignable R v o ↔ o ∈ I := by
      intro o
      rw [hI, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact absurd h.1 hR
        · exact ⟨Finset.mem_univ _, h.2.2⟩
      · rintro ⟨-, h⟩
        exact Or.inr ⟨hR, hv, h⟩
    have hD : σ.designations R v p = I.image some := by
      have hfil : (Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => σ.IsDesignable R v o)
          = I := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdes]
      unfold designations
      rw [hfil, if_pos hne]
    rw [hD, Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.sum_image fun a _ b _ h => Option.some_injective _ h]
    have hterm : ∀ o ∈ I, ∏ o' : Σ S, Fin (G.mult R p S), ∑ w : σ.Label,
        σ.occFactor R v (some o) o' w * σ.decorationMass P (ch o'.1 o'.2) w ≤
          σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R v) := by
      intro o ho
      refine (prod_le_apply_of_le_one _ (fun o' => sum_occFactor_mul_nonneg hPp v ch _ o')
        (fun o' => sum_occFactor_mul_le_one hPp v ch _ o') o).trans (le_of_eq ?_)
      have hoc : o.1 ∈ component G R := (Finset.mem_filter.mp ho).2
      have hocc : ∀ w, σ.occFactor R v (some o) o w = labelWindow false (σ.target R v) 1 w := by
        intro w
        unfold occFactor
        rw [if_neg hR, if_pos hoc, if_neg hv, if_pos rfl]
      simp_rw [hocc]
      exact sum_labelWindow_one_mul _ _
    have hcard : (0 : ℝ) ≤ ((I.card : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsum0 : 0 ≤ ((I.card : ℝ))⁻¹ * ∑ o ∈ I, ∏ o' : Σ S, Fin (G.mult R p S),
        ∑ w : σ.Label, σ.occFactor R v (some o) o' w * σ.decorationMass P (ch o'.1 o'.2) w :=
      mul_nonneg hcard (Finset.sum_nonneg fun o _ => Finset.prod_nonneg fun o' _ =>
        sum_occFactor_mul_nonneg hPp v ch _ o')
    calc keepRow (P R) (σ.keptSet R v) p * (((I.card : ℝ))⁻¹ * ∑ o ∈ I,
          ∏ o' : Σ S, Fin (G.mult R p S), ∑ w : σ.Label,
            σ.occFactor R v (some o) o' w * σ.decorationMass P (ch o'.1 o'.2) w)
        ≤ ((I.card : ℝ))⁻¹ * ∑ o ∈ I, ∏ o' : Σ S, Fin (G.mult R p S), ∑ w : σ.Label,
            σ.occFactor R v (some o) o' w * σ.decorationMass P (ch o'.1 o'.2) w :=
          mul_le_of_le_one_left hsum0 (keepRow_keptSet_le_one hPp v p)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hcard
  · -- no in-component child: `p` is an exit of an exit rule, not allowed at a positive count
    have hexit : IsExit G R p := by
      rintro ⟨S, hS, hm⟩
      exact hne ⟨⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
    have hexitRule : IsCyclicExitRule G R := ⟨hR, p, hexit⟩
    rw [keepRow_keptSet_of_isCyclicExitRule hexitRule hv, stayRow_eq_zero_of_not_isStay hexit,
        zero_mul]
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]

/-- **A spent node is at most its row times an in-component child**: at a node of a rule of a cyclic
component carrying the count `0`, the decoration sum is at most the row of the production times the
decoration sum of any in-component child at the count `0`. Here `P` is proper. -/
theorem decorationMass_node_zero_le (hPp : G.IsProperLaw P) {R : V} (hR : ¬ IsAcyclicComponent G R)
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    {o : Σ S, Fin (G.mult R p S)} (ho : o.1 ∈ component G R) :
    σ.decorationMass P (Derivation.node p ch) ((0 : Fin (σ.bound + 1)), false) ≤
      P R p * σ.decorationMass P (ch o.1 o.2) ((0 : Fin (σ.bound + 1)), false) := by
  classical
  rw [decorationMass_node_of_spent hPp (Or.inl ⟨hR, rfl⟩) p ch]
  refine mul_le_mul_of_nonneg_left ?_ (hPp.1 R p)
  refine (prod_le_apply_of_le_one _ (fun o' => Finset.sum_nonneg fun w _ => mul_nonneg ?_
    (decorationMass_nonneg hPp.1 _ _)) (fun o' => sum_spentFactor_mul_le o' _
      fun w _ => decorationMass_le_one hPp _ _) o).trans (le_of_eq ?_)
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact labelWindow_nonneg _ _ _ _
  · simp_rw [if_pos (show o.1 ∈ component G R ∧ ¬ IsAcyclicComponent G R from ⟨ho, hR⟩), ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- **The decoration sums over the counts are bounded in a cyclic component**: for a proper law `P`
and a number `ρ ≤ 1` bounding the row of every stay of every exit rule, a derivation `τ` from a rule
of a cyclic component satisfies `(1 − ρ) · Σ_ℓ D(τ, ℓ) + ρ · D(τ, 0) ≤ 1`, `D(τ, ℓ)` its decoration
sum at the count `ℓ` with the bit off, at every setting. -/
theorem one_sub_mul_decorationCountSum_add_le (hPp : G.IsProperLaw P) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hρ : ∀ R, IsCyclicExitRule G R → ∀ p : G.Production R, IsStay G R p → P R p ≤ ρ) :
    ∀ {R : V} (τ : G.Derivation R), ¬ IsAcyclicComponent G R →
      (1 - ρ) * σ.decorationCountSum P τ +
        ρ * σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤ 1 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR
    classical
    set I := Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => o.1 ∈ component G R with hI
    have hC : component G R ∈ cycComponents G := (mem_cycComponents G _).2 ⟨R, hR, rfl⟩
    set D0 := σ.decorationMass P (Derivation.node p ch) ((0 : Fin (σ.bound + 1)), false)
      with hD0
    set Tl := ∑ i : Fin σ.bound, σ.decorationMass P (Derivation.node p ch) (i.succ, false)
      with hTl
    have hsplit : σ.decorationCountSum P (Derivation.node p ch) = D0 + Tl := by
      unfold decorationCountSum
      rw [Fin.sum_univ_succ]
    have hTle : Tl ≤ ((I.card : ℝ))⁻¹ * ∑ o ∈ I, ∑ i : Fin σ.bound,
        σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R (i.succ, false)) := by
      calc Tl ≤ ∑ i : Fin σ.bound, ((I.card : ℝ))⁻¹ * ∑ o ∈ I,
            σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R (i.succ, false)) :=
            Finset.sum_le_sum fun i _ =>
              decorationMass_node_le_avg_targetLabel hPp hR (by simp) p ch
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    have hD01 : D0 ≤ 1 := decorationMass_le_one hPp _ _
    have hD0nn : 0 ≤ D0 := decorationMass_nonneg hPp.1 _ _
    rw [hsplit]
    by_cases hne : I.Nonempty
    · set x : ℝ := ((I.card : ℝ))⁻¹ with hx
      have hcard : (0 : ℝ) < I.card := by exact_mod_cast hne.card_pos
      have hx0 : 0 < x := inv_pos.mpr hcard
      have hxn : x * I.card = 1 := inv_mul_cancel₀ hcard.ne'
      set a : (Σ S, Fin (G.mult R p S)) → ℝ := fun o =>
        σ.decorationMass P (ch o.1 o.2) ((0 : Fin (σ.bound + 1)), false) with ha
      set b : (Σ S, Fin (G.mult R p S)) → ℝ := fun o =>
        σ.decorationCountSum P (ch o.1 o.2) with hb
      have ha0 : ∀ o, 0 ≤ a o := fun o => decorationMass_nonneg hPp.1 _ _
      have hmemI : ∀ o ∈ I, o.1 ∈ component G R := fun o ho => (Finset.mem_filter.mp ho).2
      have hihI : ∀ o ∈ I, (1 - ρ) * b o + ρ * a o ≤ 1 := fun o ho =>
        ih o.1 o.2 (component_eq_and_not_isAcyclicComponent hC (hmemI o ho)).2
      have hsumI : (1 - ρ) * ∑ o ∈ I, b o + ρ * ∑ o ∈ I, a o ≤ I.card := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ o ∈ I, ((1 - ρ) * b o + ρ * a o) ≤ ∑ o ∈ I, (1 : ℝ) := Finset.sum_le_sum hihI
          _ = I.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hA0 : 0 ≤ ∑ o ∈ I, a o := Finset.sum_nonneg fun o _ => ha0 o
      have hD0le : D0 ≤ P R p * (x * ∑ o ∈ I, a o) := by
        have h1 : ∑ o ∈ I, D0 ≤ ∑ o ∈ I, P R p * a o := Finset.sum_le_sum fun o ho =>
          decorationMass_node_zero_le hPp hR p ch (hmemI o ho)
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
        calc D0 = x * (I.card * D0) := by rw [← mul_assoc, hxn, one_mul]
          _ ≤ x * (P R p * ∑ o ∈ I, a o) := mul_le_mul_of_nonneg_left h1 hx0.le
          _ = _ := by ring
      have hP1 : P R p ≤ 1 := PoweredComponent.apply_le_one hPp p
      have hρ0' : 0 ≤ 1 - ρ := by linarith
      have hgoal : D0 + (1 - ρ) * Tl ≤ x * ((1 - ρ) * ∑ o ∈ I, b o + ρ * ∑ o ∈ I, a o) := by
        by_cases hex : HasExit G R
        · obtain ⟨o₀, ho₀⟩ := hne
          have hstay : IsStay G R p :=
            ⟨o₀.1, hmemI o₀ ho₀, fun h0 => by have := o₀.2.isLt; omega⟩
          have hPρ : P R p ≤ ρ := hρ R ⟨hR, hex⟩ p hstay
          have htl : ∀ i : Fin σ.bound, σ.targetLabel R (i.succ, false) = (i.castSucc, false) :=
            fun i => Prod.ext (Fin.ext (by simp [targetLabel, target, hex])) rfl
          have hc : ∀ o ∈ I, ∑ i : Fin σ.bound,
              σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R (i.succ, false)) ≤ b o := by
            intro o _
            simp_rw [htl, hb]
            unfold decorationCountSum
            rw [Fin.sum_univ_castSucc]
            exact le_add_of_nonneg_right (decorationMass_nonneg hPp.1 _ _)
          have hT2 : Tl ≤ x * ∑ o ∈ I, b o :=
            hTle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc) hx0.le)
          have h3 : P R p * (x * ∑ o ∈ I, a o) ≤ ρ * (x * ∑ o ∈ I, a o) :=
            mul_le_mul_of_nonneg_right hPρ (mul_nonneg hx0.le hA0)
          have h4 : (1 - ρ) * Tl ≤ (1 - ρ) * (x * ∑ o ∈ I, b o) :=
            mul_le_mul_of_nonneg_left hT2 hρ0'
          nlinarith
        · have htl : ∀ i : Fin σ.bound, σ.targetLabel R (i.succ, false) = (i.succ, false) :=
            fun i => Prod.ext (Fin.ext (by simp [targetLabel, target, hex])) rfl
          have hc : ∀ o ∈ I, ∑ i : Fin σ.bound,
              σ.decorationMass P (ch o.1 o.2) (σ.targetLabel R (i.succ, false)) = b o - a o := by
            intro o _
            simp_rw [htl, hb, ha]
            unfold decorationCountSum
            rw [Fin.sum_univ_succ]
            ring
          have hT2 : Tl ≤ x * (∑ o ∈ I, b o - ∑ o ∈ I, a o) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_congr rfl hc]
            exact hTle
          have h3 : P R p * (x * ∑ o ∈ I, a o) ≤ 1 * (x * ∑ o ∈ I, a o) :=
            mul_le_mul_of_nonneg_right hP1 (mul_nonneg hx0.le hA0)
          have h4 : (1 - ρ) * Tl ≤ (1 - ρ) * (x * (∑ o ∈ I, b o - ∑ o ∈ I, a o)) :=
            mul_le_mul_of_nonneg_left hT2 hρ0'
          nlinarith
      have hfin : x * ((1 - ρ) * ∑ o ∈ I, b o + ρ * ∑ o ∈ I, a o) ≤ 1 := by
        calc x * ((1 - ρ) * ∑ o ∈ I, b o + ρ * ∑ o ∈ I, a o) ≤ x * I.card :=
              mul_le_mul_of_nonneg_left hsumI hx0.le
          _ = 1 := hxn
      nlinarith
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hT0 : Tl ≤ 0 := by
        rw [hI0, Finset.sum_empty, mul_zero] at hTle
        exact hTle
      have hρ0' : 0 ≤ 1 - ρ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hT0 hρ0']

/-- **The decoration sums over the counts are at most `1 / (1 − ρ)`** in a cyclic component, for a
proper law and `0 ≤ ρ < 1` bounding the row of every stay of every exit rule. -/
theorem decorationCountSum_le (hPp : G.IsProperLaw P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ∀ R, IsCyclicExitRule G R → ∀ p : G.Production R, IsStay G R p → P R p ≤ ρ) {R : V}
    (hR : ¬ IsAcyclicComponent G R) (τ : G.Derivation R) :
    σ.decorationCountSum P τ ≤ (1 - ρ)⁻¹ := by
  have h := one_sub_mul_decorationCountSum_add_le (σ := σ) hPp hρ1.le hρ τ hR
  have h0 := mul_nonneg hρ0 (decorationMass_nonneg (σ := σ) hPp.1 τ
    ((0 : Fin (σ.bound + 1)), false))
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

/-- **Under the reach bit every derivation pays one entry**: for a proper law, if every entry
average `Σ_w entryFactor S w · D(t, w)` into a rule `S` of a cyclic component is at most `β ≥ 0`,
then a derivation from a rule of an acyclic component that reaches a cyclic component has decoration
sum at most `β` at the label carrying the bit, `(0, true)`. -/
theorem decorationMass_reachBit_le (hPp : G.IsProperLaw P) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ S, ¬ IsAcyclicComponent G S → ∀ t : G.Derivation S,
      ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P t w ≤ β) :
    ∀ {R : V} (τ : G.Derivation R), IsAcyclicComponent G R → ¬ IsAcyclicBelow G R →
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), true) ≤ β := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR hbelow
    classical
    set v : σ.Label := ((0 : Fin (σ.bound + 1)), true) with hv
    rw [decorationMass_node_eq_keepRow_mul]
    set keep := keepRow (P R) (σ.keptSet R v) p with hkeep
    set D := σ.designations R v p with hD
    set T : Option (Σ S, Fin (G.mult R p S)) → ℝ := fun d => ∏ o : Σ S, Fin (G.mult R p S),
      ∑ w : σ.Label, σ.occFactor R v d o w * σ.decorationMass P (ch o.1 o.2) w with hT
    have hT0 : ∀ d, 0 ≤ T d := fun d =>
      Finset.prod_nonneg fun o _ => sum_occFactor_mul_nonneg hPp v ch d o
    have hkeep1 : keep ≤ 1 := keepRow_keptSet_le_one hPp v p
    have hterm : ∀ d ∈ D, keep * T d ≤ β := by
      intro d hd
      rcases d with _ | o
      · have hnd := σ.none_mem_designations hd
        obtain ⟨q, S, hqS, hS⟩ := Laps.exists_child_not_isAcyclicBelow _ hbelow
        have hcand : σ.keptCandidates R v = Finset.univ.filter fun p' =>
            ∃ S, G.mult R p' S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
          unfold keptCandidates
          rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, rfl⟩]
        have hkept : σ.keptSet R v = Finset.univ.filter fun p' =>
            ∃ S, G.mult R p' S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
          rw [keptSet_eq_ite_keptCandidates]
          rw [hcand, if_pos ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hqS, hS⟩⟩]
        have hp : p ∉ σ.keptSet R v := by
          rw [hkept, Finset.mem_filter]
          rintro ⟨-, S', hS'm, hS'⟩
          exact hnd ⟨S', ⟨0, Nat.pos_of_ne_zero hS'm⟩⟩ (Or.inl ⟨hR, rfl, hS'⟩)
        rw [hkeep, keepRow_of_not_mem hp, zero_mul]
        exact hβ0
      · have hdes := σ.mem_designations_some.mp hd
        have ho : ¬ IsAcyclicBelow G o.1 := by
          rcases hdes with h | h
          · exact h.2.2
          · exact absurd hR h.1
        have hfac : ∑ w : σ.Label, σ.occFactor R v (some o) o w *
            σ.decorationMass P (ch o.1 o.2) w ≤ β := by
          by_cases hac : IsAcyclicComponent G o.1
          · refine sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _)
              (σ.sum_occFactor _ _ _ _) fun w hw => ?_
            unfold occFactor at hw
            rw [if_pos hR, if_pos ⟨rfl, hac⟩, labelWindow_ne_zero_iff] at hw
            have hw' : w = ((0 : Fin (σ.bound + 1)), true) :=
              Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) hw.1
            rw [hw']
            exact ih o.1 o.2 hac ho
          · have hocc : ∀ w, σ.occFactor R v (some o) o w = σ.entryFactor o.1 w := by
              intro w
              unfold occFactor
              rw [if_pos hR, if_neg (fun h => hac h.2)]
            simp_rw [hocc]
            exact hβ o.1 hac (ch o.1 o.2)
        calc keep * T (some o) ≤ T (some o) := mul_le_of_le_one_left (hT0 _) hkeep1
          _ ≤ _ := (prod_le_apply_of_le_one _ (fun o' => sum_occFactor_mul_nonneg hPp v ch _ o')
              (fun o' => sum_occFactor_mul_le_one hPp v ch _ o') o).trans hfac
    have hDpos : 0 < (D.card : ℝ) := by
      exact_mod_cast (σ.designations_nonempty R v p).card_pos
    calc keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, T d) = (D.card : ℝ)⁻¹ * ∑ d ∈ D, keep * T d := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (D.card : ℝ)⁻¹ * ∑ d ∈ D, β :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hDpos.le)
      _ = β := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp

/-- **The atom bound at a setting**: for a proper subcritical law `P`, a number `0 ≤ ρ < 1`
bounding the row of every stay of every exit rule, a setting with the switch on and every width at
least `W ≥ 1`, and a start from which a cyclic component is reachable, every derivation has forced
mass at most `1 / ((1 − ρ) W)`. -/
theorem forcedLaw_singleton_le_of_le_width (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ∀ R, IsCyclicExitRule G R → ∀ p : G.Production R, IsStay G R p → P R p ≤ ρ) {W : ℕ} (hW0 :
        0 < W)
    (hW : ∀ C, W ≤ σ.width C) (hsw : σ.switch = true) {s : V} (hs : ¬ IsAcyclicBelow G s)
    (τ : G.Derivation s) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal ((1 - ρ)⁻¹ * ((W : ℝ))⁻¹) := by
  classical
  set β : ℝ := (1 - ρ)⁻¹ * ((W : ℝ))⁻¹ with hβdef
  have hW0' : (0 : ℝ) < W := by exact_mod_cast hW0
  have hρ' : 0 < 1 - ρ := by linarith
  have hβ0 : 0 ≤ β := mul_nonneg (inv_nonneg.mpr hρ'.le) (inv_nonneg.mpr hW0'.le)
  have hβ : ∀ S, ¬ IsAcyclicComponent G S → ∀ t : G.Derivation S,
      ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P t w ≤ β := by
    intro S hS t
    have hwid : (W : ℝ) ≤ ((σ.entryWidth S : ℕ) : ℝ) := by
      unfold entryWidth
      rw [dif_neg hS]
      exact_mod_cast hW _
    refine (sum_entryFactor_mul_le S fun w => decorationMass_nonneg hPp.1 t w).trans ?_
    rw [hβdef, mul_comm ((1 - ρ)⁻¹)]
    exact mul_le_mul (inv_anti₀ hW0' hwid) (decorationCountSum_le hPp hρ0 hρ1 hρ hS t)
      (Finset.sum_nonneg fun m _ => decorationMass_nonneg hPp.1 t _)
      (inv_nonneg.mpr hW0'.le)
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub τ]
  simp_rw [← ENNReal.ofReal_mul (σ.startLaw_nonneg s _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ =>
    mul_nonneg (σ.startLaw_nonneg s v) (decorationMass_nonneg hPp.1 τ v)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hs' : IsAcyclicComponent G s
  · simp only [startLaw, if_pos hs', hsw]
    refine sum_mul_le_of_ne_zero _ _ (labelWindow_nonneg true 0 1)
      (sum_labelWindow true Nat.one_pos (by omega)) fun v hv => ?_
    rw [labelWindow_ne_zero_iff] at hv
    have hv' : v = ((0 : Fin (σ.bound + 1)), true) :=
      Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) hv.1
    rw [hv']
    exact decorationMass_reachBit_le hPp hβ0 hβ τ hs' hs
  · simp only [startLaw, if_neg hs']
    exact hβ s hs' τ

end DecoratedSkeleton

/-- **The forced law's atom bound**: for a proper, strictly positive, subcritical law `P` and a
start `s` from which a cyclic component is reachable, every `ε > 0` admits a setting with the switch
on under which every derivation from `s` has forced mass at most `ε`. -/
theorem exists_setting_forcedLaw_singleton_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (hs : ¬ IsAcyclicBelow G s) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : DecoratedSkeleton G, σ.switch = true ∧
      ∀ τ : G.Derivation s, σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal ε := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_forall_isCyclicExitRule_isStay_le hPp hPpos
  set W : ℕ := ⌈(1 - ρ)⁻¹ / ε⌉₊ + 1 with hWdef
  let σ : DecoratedSkeleton G :=
    { minimum := fun _ => 0, width := fun _ => W, width_pos := fun _ => Nat.succ_pos _,
      switch := true }
  have hW0 : (0 : ℝ) < W := by exact_mod_cast Nat.succ_pos _
  have hWge : (1 - ρ)⁻¹ / ε ≤ W := by
    refine (Nat.le_ceil _).trans ?_
    rw [hWdef]
    push_cast
    linarith
  refine ⟨σ, rfl, fun τ => (DecoratedSkeleton.forcedLaw_singleton_le_of_le_width (σ := σ) hPp hPsub
      hρ0
    hρ1 hρ (Nat.succ_pos _) (fun _ => le_rfl) rfl hs τ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_iff₀ hε] at hWge
  rw [← div_eq_mul_inv, div_le_iff₀ hW0]
  linarith

/-- **A setting keeps the head-exact reading under its budget**: for a proper, strictly positive,
subcritical law `P` and a start `s` from which a cyclic component is reachable, over a history `F`
of probability laws whose head-exact total at a finite head `H₀` is at most `δ N_F` (`δ > 0`, `N_F`
the number of draws of `F`), some setting's forced law, drawn `m ≥ 1` more times, gives the extended
run a head-exact reading at most `δ`, read at `H₀` united with the forced law's heavy head at
`1 / (N_F + m)`. -/
theorem exists_setting_headExactReading_le (G : Skeleton V) (s : V) (P : G.ProdFun)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hcyc : ¬ IsAcyclicBelow G s) [DecidableEq (G.Derivation s)] {κ : Type*}
    (F : Occupancy.DrawFamily (G.Derivation s) κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (H₀ : Finset (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hhist : Ramp.headExactTotal H₀ F.lawProfile ≤ δ * F.drawCount)
    (m : ℕ) (hm : 0 < m) :
    ∃ σ : DecoratedSkeleton G,
      Ramp.headExactReading
          (H₀ ∪ Ramp.heavyHeadFinset (σ.forcedLaw P hPp s)
            ((F.drawCount + m : ℕ) : ℝ≥0∞)⁻¹)
          F (σ.forcedLaw P hPp s) m ≤ δ := by
  have hN : (0 : ℝ) < F.drawCount + m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  set ε : ℝ := δ / (F.drawCount + m) with hεdef
  have hε : 0 < ε := div_pos hδ hN
  obtain ⟨σ, -, hσ⟩ := exists_setting_forcedLaw_singleton_le hPp hPpos hPsub hcyc hε
  have := σ.isProbabilityMeasure_forcedLaw hPp s (DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub)
  refine ⟨σ, Ramp.headExactReading_le_of_measure_singleton_le hF
    Finset.subset_union_left _ hm (fun τ => ENNReal.toReal_le_of_le_ofReal hε.le (hσ τ)) ?_
    hhist⟩
  have hm1 : (((m - 1 : ℕ) : ℝ)) ≤ m := by
    rw [Nat.cast_sub hm]
    linarith
  calc ε * (F.drawCount + ((m - 1 : ℕ) : ℝ)) ≤ ε * (F.drawCount + m) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := by rw [hεdef, div_mul_cancel₀ _ hN.ne']

open Filter in
open scoped Topology in
/-- **Jensen's inequality for the decorated powered sums.** At a rule `R` and a label
`v`, for an order `β ∈ [0, 1]`, the powered sum of the decoration sums from `⟨R, v⟩` is at least
the sum over the productions of the kept row's power times the designation average of the
products, over the child occurrences, of the occurrence-factor averages of the children's
powered sums. -/
theorem DecoratedSkeleton.le_tsum_decorationMass_rpow {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) {R : V} (v : σ.Label)
    {β : ℝ} (hβ0 : (0 : ℝ) ≤ β) (hβ1 : β ≤ (1 : ℝ)) : ∑ p, ENNReal.ofReal
    (PricedGrammars.Laps.keepRow (P R) (σ.keptSet R v) p) ^ β * (ENNReal.ofReal
    (↑(σ.designations R v p).card : ℝ)⁻¹ * ∑ d ∈ σ.designations R v p, ∏ o, ∑ w, ENNReal.ofReal
    (σ.occFactor R v d o w) * ∑' (x : G.Derivation o.fst), ENNReal.ofReal (σ.decorationMass P x w)
    ^ β) ≤ ∑' (τ : G.Derivation R), ENNReal.ofReal (σ.decorationMass P τ v) ^ β := by
  refine le_trans (le_of_eq ?_) (sum_le_tsum_of_le_node _
    (ι := fun p => (σ.designations R v p) × ValueTuple G (fun _ => σ.Label) p)
    (fun p i => ENNReal.ofReal (keepRow (P R) (σ.keptSet R v) p) ^ β *
      ENNReal.ofReal (((σ.designations R v p).card : ℝ)⁻¹ *
        ∏ o, σ.occFactor R v i.1.1 o (i.2 o)))
    (fun p i o x => ENNReal.ofReal (σ.decorationMass P x (i.2 o)) ^ β) ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_coe_sort (σ.designations R v p), Finset.mul_sum, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun d => ?_
    rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg
      (fun o _ => σ.occFactor_nonneg R v _ o _), Finset.prod_mul_distrib]
    ring
  · intro p ch
    have hK : 0 ≤ keepRow (P R) (σ.keptSet R v) p := keepRow_nonneg (hP R) _ _
    have hcard : (((σ.designations R v p).card : ℝ))⁻¹ * ((σ.designations R v p).card : ℝ) = 1 :=
      inv_mul_cancel₀ (by have := (σ.designations_nonempty R v p).card_pos; positivity)
    have hdm : ∀ o : Σ S, Fin (G.mult R p S), ∀ w, 0 ≤ σ.decorationMass P (ch o.1 o.2) w :=
      fun o w => decorationMass_nonneg hP _ _
    set W : σ.designations R v p × ValueTuple G (fun _ => σ.Label) p → ℝ := fun i =>
      ((σ.designations R v p).card : ℝ)⁻¹ * ∏ o, σ.occFactor R v i.1.1 o (i.2 o) with hWdef
    set Z : σ.designations R v p × ValueTuple G (fun _ => σ.Label) p → ℝ := fun i =>
      ∏ o, σ.decorationMass P (ch o.1 o.2) (i.2 o) with hZdef
    have hW0 : ∀ i ∈ Finset.univ, 0 ≤ W i := fun i _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun o _ => σ.occFactor_nonneg R v _ o _)
    have hZ0 : ∀ i ∈ Finset.univ, 0 ≤ Z i := fun i _ => Finset.prod_nonneg fun o _ => hdm o _
    have hW1 : ∑ i ∈ Finset.univ, W i = 1 := by
      have hd : ∀ d : σ.designations R v p, ∑ c, W (d, c) =
          ((σ.designations R v p).card : ℝ)⁻¹ := fun d => by
        rw [hWdef]
        simp only
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun o w => σ.occFactor R v d.1 o w)]
        simp [σ.sum_occFactor]
      rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ hd, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_comm, hcard]
    have hX : ((σ.designations R v p).card : ℝ)⁻¹ * ∑ d ∈ σ.designations R v p,
        ∏ o : Σ S, Fin (G.mult R p S), ∑ w : σ.Label,
          σ.occFactor R v d o w * σ.decorationMass P (ch o.1 o.2) w =
        ∑ i ∈ Finset.univ, W i * Z i := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_coe_sort (σ.designations R v p)]
      refine Fintype.sum_congr _ _ fun d => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun c => ?_
      rw [hWdef, hZdef]
      simp only
      rw [Finset.prod_mul_distrib]
      ring
    rw [decorationMass_node_eq_keepRow_mul, hX, ENNReal.ofReal_mul hK,
      ENNReal.mul_rpow_of_nonneg _ _ hβ0]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_right (le_trans (le_of_eq ?_)
      (ENNReal.sum_ofReal_mul_rpow_le Finset.univ hW0 hW1 hZ0 hβ0 hβ1)) _
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [hZdef]
    simp only
    rw [ENNReal.ofReal_prod_of_nonneg (fun o _ => hdm o _),
      ← ENNReal.prod_rpow_of_nonneg hβ0]

end Laps

end PricedGrammars
