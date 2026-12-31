/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.Sweep.Laps.DecoratedSkeleton
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The decorated law and its image under forgetting the labels

Let `P` be a law on a grammar `G` and fix a setting (a minimum and a positive width per cyclic
component and a switch, `Laps.DecoratedSkeleton`). The *decorated skeleton's rows* on the
replicating duplication of `G` by the labels give a production `⟨p, c⟩` of a copy `⟨R, j⟩` the mass

  `P(p | kept set of ⟨R, j⟩) · labelFactor(c)`,

the row of `P` restricted to the kept set and renormalised (the stays at a forced stay, that is at
a node of an exit rule, a rule of a cyclic component that offers an exit, carrying a positive
count; the productions that reach a cyclic component at a node with the reach bit; every production
otherwise), times the
mass the label transitions give the child labels `c` (`Laps.DecoratedSkeleton.labelFactor`). The
*forced law* is the image of the derivation law of these rows under forgetting the labels, started
from the start label: the entry draw when the start is cyclic, the bit `switch` when it is
acyclic.

## Main definitions

* `Laps.keepRow q A` — a row restricted to a nonempty finset `A` and renormalised.
* `Laps.DecoratedSkeleton.rows σ P` — the decorated skeleton's rows, a production function of the
  replicating duplication `ReplicatingDuplication.replicateGraph G (fun _ => σ.Label)`, zero off
  the allowed productions.
* `Laps.DecoratedSkeleton.maskedRows σ P` — the same rows read on the decorated skeleton.
* `Laps.DecoratedSkeleton.installedShares σ γ P` — the door share vector: the share vector the
  chart of the skeleton at the lifted charge reads off the masked rows.
* `Laps.DecoratedSkeleton.startLaw σ s` — the law of the start label.
* `Laps.DecoratedSkeleton.forcedLaw σ P hP s` — the forced law on the derivations of `G` from `s`.

## Main results

* `Laps.sum_keepRow`, `Laps.keepRow_mul_eq` — the restricted row sums to one on a nonempty finset,
  and keeps the ratios of the row there when the row's sum over the finset is not zero.
* `Laps.sum_keepRow_mul_le` — for a strictly positive row summing to one, a nonempty finset and
  values at most one, equal to one off it, the mean under the restricted row is at most the mean
  under the row.
* `Laps.DecoratedSkeleton.isProperLaw_rows` — the rows are a proper law whenever `P` is
  nonnegative; `Laps.DecoratedSkeleton.rows_eq_zero_of_not_allowed` — they vanish off the allowed
  productions; `Laps.DecoratedSkeleton.rows_pos_iff` — for a strictly positive `P` they are positive
  exactly on the allowed productions.
* `Laps.DecoratedSkeleton.isProperLaw_maskedRows`, `Laps.DecoratedSkeleton.isPositiveLaw_maskedRows`
  — the masked rows are a proper, and for a strictly positive `P` a strictly positive, law on the
  skeleton.
* `Laps.DecoratedSkeleton.chart_installedShares` — when `P` is strictly positive
  and the masked rows are subcritical on the decorated skeleton
  (`σ.skeleton.IsSubcriticalLaw (σ.maskedRows P)`, a hypothesis here; `P` need not be proper),
  the chart at the lifted charge of a positive charge maps `installedShares` back to the
  masked rows. For a proper, subcritical `P` the hypothesis is
  `Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows`, proved in `LapsSubcritical`.
* `Laps.DecoratedSkeleton.forcedLaw_singleton` — under subcritical rows, the mass of a derivation is
  the sum, over the start labels and the labelled derivations forgetting to it, of the start
  weight times the likelihood of the labelled derivation.
* `Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw` — under subcritical rows the forced law is
  a probability law.
* `Laps.DecoratedSkeleton.le_forcedLaw_singleton` — under subcritical rows: for start labels taken
  injectively and node labellings of a derivation, the start weights times the likelihoods of the
  relabellings sum to at most its forced mass.
* `Laps.DecoratedSkeleton.sum_rows_le_one` (proper `P`),
  `Laps.DecoratedSkeleton.keepRow_keptSet_eq_sum_rows` — summed over the child labels, the rows of a
  production are at most one, and equal its restricted row;
  `Laps.DecoratedSkeleton.keepRow_keptSet_le_one` — the restricted row at the kept set is at most
  one, for a proper `P`.
* `Laps.DecoratedSkeleton.eraseValues_node_ne` — a labelled node over one production does not forget
  to a node applying another. Forgetting and likelihood at a labelled node, child occurrence by
  child occurrence, are `ReplicatingAnnotation.eraseValues_node_eq_node_iff` and
  `ReplicatingAnnotation.prob_node_eq_mul_prod_occEquiv`.
* `Laps.sum_mul_le_of_ne_zero` — an average against nonnegative weights summing to one is
  at most any bound met wherever the weight is nonzero.

## Modeling decisions

* **The rows name a target law.** `rows` and `maskedRows` are defined from the base row only to
  name the law of the labelled derivations. A generator draws from the draw law of these rows
  (`Laps.DecoratedSkeleton.forced_drawLaw_theory`); `installedShares`, the share vector the chart at
  the lifted charge reads off them, is their door share vector and is not formed: by
  `chart_installedShares` the pricing output at those shares is the masked rows. No probability
  row of `G` is edited; `P` enters only as the law being named.
* **The mask as zeros.** The forced law is read on the replicating duplication itself, where the
  rows vanish off the allowed productions (`rows_eq_zero_of_not_allowed`), so the label-forgetting
  map `ReplicatingAnnotation.eraseValues` applies directly. The masked skeleton
  `Laps.DecoratedSkeleton.skeleton` carries the same rows restricted to the allowed productions,
  strictly positive there, which is the form the chart needs.
* **Designations summed out.** A production records the child labels, not which child is the
  continuation (or receives the reach bit); its mass sums the designations producing those
  labels. Forgetting the labels sends the decorations with and without the designation to the
  same derivations of `G`, so the image law is the same as with one production per designation.
* **Junk values.** `keepRow` on a finset of zero mass is uniform on it; with a strictly positive
  `P` this never happens. The derivation measure of rows that are not subcritical is the zero
  measure (`Skeleton.derivationMeasure`), so the forced law is the zero measure there.
* **Start.** A cyclic start draws its count from its component's window (`entryFactor`); an acyclic
  start carries the bit `switch`. When no cyclic component is reachable from an acyclic start the
  bit has no effect (its kept set falls back to every production).

## Scope

Not proved here: that the rows are subcritical when `P` is (so that the forced law is a
probability law for every setting), that the forced law equals the derivation law of `P` at
minimum `0`, width `1` and switch off, the finite expected size, the fall-back to `P` below a spent
unlabelled node, or any statement about the masked skeleton's derivations (that the derivation
law of `maskedRows` maps onto that of `rows`). Every result above carries the hypotheses it
states: nonnegativity or strict positivity of `P`, subcriticality of the rows,
positivity of the charge.

## Tags

forced law, decorated skeleton, forced stay, label-forgetting, door share vector
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

/-! ### A row restricted to a finset -/

section KeepRow

variable {ι : Type*}

open Classical in
/-- **A row restricted to a finset `A` and renormalised**: `q i / Σ_{k ∈ A} q k` on `A` and `0` off
it. JUNK VALUE: uniform on `A` when `Σ_{k ∈ A} q k = 0`. -/
noncomputable def keepRow (q : ι → ℝ) (A : Finset ι) (i : ι) : ℝ :=
  if i ∈ A then (if ∑ k ∈ A, q k = 0 then ((A.card : ℝ))⁻¹ else q i / ∑ k ∈ A, q k) else 0

theorem keepRow_of_not_mem {q : ι → ℝ} {A : Finset ι} {i : ι} (hi : i ∉ A) :
    keepRow q A i = 0 := by
  classical
  simp [keepRow, hi]

theorem keepRow_nonneg {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (A : Finset ι) (i : ι) :
    0 ≤ keepRow q A i := by
  unfold keepRow
  split_ifs
  · positivity
  · exact div_nonneg (hq i) (Finset.sum_nonneg fun k _ => hq k)
  · exact le_rfl

theorem keepRow_pos {q : ι → ℝ} (hq : ∀ i, 0 < q i) {A : Finset ι} {i : ι} (hi : i ∈ A) :
    0 < keepRow q A i := by
  have hs : 0 < ∑ k ∈ A, q k := Finset.sum_pos (fun k _ => hq k) ⟨i, hi⟩
  unfold keepRow
  rw [if_pos hi, if_neg hs.ne']
  exact div_pos (hq i) hs

/-- **The restricted row sums to one** on a nonempty finset. -/
theorem sum_keepRow [Fintype ι] (q : ι → ℝ) {A : Finset ι} (hA : A.Nonempty) :
    ∑ i, keepRow q A i = 1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => keepRow_of_not_mem hi]
  by_cases h0 : ∑ k ∈ A, q k = 0
  · have hc : (A.card : ℝ) ≠ 0 := by
      have := hA.card_pos
      positivity
    rw [Finset.sum_congr rfl fun i hi => by rw [keepRow, if_pos hi, if_pos h0],
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
  · rw [Finset.sum_congr rfl fun i hi => by rw [keepRow, if_pos hi, if_neg h0],
      ← Finset.sum_div, div_self h0]

/-- **The restricted row keeps the ratios** of the row on its finset, when the row's sum there is
not zero. -/
theorem keepRow_mul_eq {q : ι → ℝ} {A : Finset ι} (hA : ∑ k ∈ A, q k ≠ 0) {i k : ι}
    (hi : i ∈ A) (hk : k ∈ A) : keepRow q A i * q k = keepRow q A k * q i := by
  unfold keepRow
  rw [if_pos hi, if_pos hk, if_neg hA, if_neg hA]
  ring

/-- On every element, the restriction to the whole type of a row summing to one is the row. -/
theorem keepRow_univ [Fintype ι] {q : ι → ℝ} (hq : ∑ k, q k = 1) (i : ι) :
    keepRow q Finset.univ i = q i := by
  unfold keepRow
  rw [if_pos (Finset.mem_univ i), hq, if_neg one_ne_zero, div_one]

/-- **Renormalising a row on a kept set lowers a mean that is one off the kept set.** For a strictly
positive row `q` summing to one, a nonempty kept set `A` and values `H ≤ 1` equal to one off `A`,
the mean of `H` under the row renormalised on `A` is at most its mean under `q`. -/
theorem sum_keepRow_mul_le [Fintype ι] {q H : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hq1 : ∑ i, q i = 1) {A : Finset ι} (hA : A.Nonempty)
    (hH1 : ∀ i, H i ≤ 1) (hHA : ∀ i ∉ A, H i = 1) :
    ∑ i, keepRow q A i * H i ≤ ∑ i, q i * H i := by
  classical
  set a := ∑ i ∈ A, q i with ha
  have ha0 : 0 < a := Finset.sum_pos (fun i _ => hq i) hA
  have hL : ∑ i, keepRow q A i * H i = (∑ i ∈ A, q i * H i) / a := by
    rw [← Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi => by rw [keepRow_of_not_mem hi, zero_mul]), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [keepRow, if_pos hi, if_neg ha0.ne']
    ring
  have hR : ∑ i, q i * H i = ∑ i ∈ A, q i * H i + (1 - a) := by
    rw [← Finset.sum_add_sum_compl A (fun i => q i * H i), ← hq1,
      ← Finset.sum_add_sum_compl A q]
    have : ∑ i ∈ Aᶜ, q i * H i = ∑ i ∈ Aᶜ, q i :=
      Finset.sum_congr rfl fun i hi => by rw [hHA i (Finset.mem_compl.1 hi), mul_one]
    rw [this]
    ring
  have hX : ∑ i ∈ A, q i * H i ≤ a :=
    Finset.sum_le_sum fun i _ => by nlinarith [hq i, hH1 i]
  have ha1 : a ≤ 1 := by
    rw [← hq1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (hq i).le
  rw [hL, hR, div_le_iff₀ ha0]
  nlinarith

end KeepRow

namespace DecoratedSkeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (σ : DecoratedSkeleton G)

/-! ### The decorated skeleton's rows -/

/-- **The decorated skeleton's rows** of a law `P` of `G`: at the copy `⟨R, j⟩`, the production `⟨p,
c⟩` gets `P(p)` restricted to the kept set of `⟨R, j⟩` and renormalised, times the label factor of
the child labels `c`. They name the law of the labelled derivations; their door share vector on the
skeleton is `installedShares`, and no row is installed. -/
noncomputable def rows (P : G.ProdFun) : σ.replicate.ProdFun :=
  fun x e => keepRow (P x.1) (σ.keptSet x.1 x.2) e.1 * σ.labelFactor x.1 x.2 e.1 e.2

theorem rows_apply (P : G.ProdFun) (R : V) (j : σ.Label) (p : G.Production R)
    (c : ValueTuple G (fun _ => σ.Label) p) :
    σ.rows P ⟨R, j⟩ ⟨p, c⟩ = keepRow (P R) (σ.keptSet R j) p * σ.labelFactor R j p c := rfl

variable {σ}

theorem rows_nonneg {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (x : Σ _ : V, σ.Label)
    (e : σ.replicate.Production x) : 0 ≤ σ.rows P x e :=
  mul_nonneg (keepRow_nonneg (hP x.1) _ _) (σ.labelFactor_nonneg _ _ _ _)

/-- **The decorated skeleton's rows are a proper law** whenever the base row table `P` is
nonnegative. -/
theorem isProperLaw_rows {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) :
    σ.replicate.IsProperLaw (σ.rows P) := by
  refine ⟨σ.rows_nonneg hP, fun x => ?_⟩
  have hsplit : ∀ f : σ.replicate.Production x → ℝ, ∑ e, f e =
      ∑ p : G.Production x.1, ∑ c : ValueTuple G (fun _ => σ.Label) p, f ⟨p, c⟩ :=
    fun f => Fintype.sum_sigma f
  rw [hsplit]
  simp only [rows, ← Finset.mul_sum, sum_labelFactor, mul_one]
  exact sum_keepRow _ (σ.keptSet_nonempty x.2)

/-- **The decorated skeleton's rows vanish off the allowed productions.** -/
theorem rows_eq_zero_of_not_allowed (P : G.ProdFun) {x : Σ _ : V, σ.Label}
    {e : σ.replicate.Production x} (he : ¬ σ.Allowed x e) : σ.rows P x e = 0 := by
  unfold Allowed at he
  rw [not_and_or] at he
  rcases he with h | h
  · simp only [rows, keepRow_of_not_mem h, zero_mul]
  · push Not at h
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd => ?_))
    obtain ⟨o, ho⟩ := h d hd
    exact Finset.prod_eq_zero (Finset.mem_univ o) ho

/-- **For a strictly positive law the decorated skeleton's rows are positive exactly on the allowed
productions.** -/
theorem rows_pos_iff {P : G.ProdFun} (hP : G.IsPositiveLaw P) (x : Σ _ : V, σ.Label)
    (e : σ.replicate.Production x) : 0 < σ.rows P x e ↔ σ.Allowed x e := by
  constructor
  · intro h
    by_contra he
    rw [rows_eq_zero_of_not_allowed P he] at h
    exact lt_irrefl _ h
  · rintro ⟨hk, d, hd, hne⟩
    refine mul_pos (keepRow_pos (hP x.1) hk) (mul_pos ?_ ?_)
    · have := (σ.designations_nonempty x.1 x.2 e.1).card_pos
      positivity
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun d =>
        ∏ o, σ.occFactor x.1 x.2 d o (e.2 o))
        (fun d _ => Finset.prod_nonneg fun o _ => σ.occFactor_nonneg _ _ _ _ _) hd)
      exact Finset.prod_pos fun o _ =>
        lt_of_le_of_ne (σ.occFactor_nonneg _ _ _ _ _) (hne o).symm

/-! ### The rows on the skeleton, and the door share vector -/

variable (σ)

/-- **The decorated skeleton's rows on the skeleton**: the rows read at the allowed productions.
They name the law the skeleton is to carry; their door share vector is `installedShares`. -/
noncomputable def maskedRows (P : G.ProdFun) : σ.skeleton.ProdFun :=
  fun x e => σ.rows P x e.1

variable {σ}

theorem sum_maskedRows (P : G.ProdFun) (x : Σ _ : V, σ.Label) :
    ∑ e : σ.skeleton.Production x, σ.maskedRows P x e = ∑ e : σ.replicate.Production x, σ.rows P x e
        := by
  change ∑ e : {e // e ∈ σ.allowedSet x}, σ.rows P x e.1 = _
  rw [Finset.sum_coe_sort (σ.allowedSet x) (σ.rows P x)]
  exact Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
    rows_eq_zero_of_not_allowed P fun h => he (σ.mem_allowedSet.mpr h)

/-- **The masked rows are a proper law on the decorated skeleton** whenever the base row table `P`
is nonnegative. -/
theorem isProperLaw_maskedRows {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) :
    σ.skeleton.IsProperLaw (σ.maskedRows P) := by
  refine ⟨fun x e => rows_nonneg hP x e.1, fun x => ?_⟩
  rw [sum_maskedRows]
  exact (isProperLaw_rows hP).2 x

/-- **The masked rows are strictly positive** when the base row table `P` is. -/
theorem isPositiveLaw_maskedRows {P : G.ProdFun} (hP : G.IsPositiveLaw P) :
    σ.skeleton.IsPositiveLaw (σ.maskedRows P) :=
  fun x e => (rows_pos_iff hP x e.1).mpr (σ.mem_allowedSet.mp e.2)

variable (σ)

/-- **The door share vector**: the share vector the chart of the decorated skeleton at the lifted
charge reads off the masked rows. A generator draws from the draw law of the rows and does not form
it; at a positive charge and a strictly positive `P` with subcritical masked rows, the rows are its
pricing output (`chart_installedShares`). Elsewhere it inherits the junk values of `chartInv`. -/
noncomputable def installedShares (γ : ∀ R, G.Production R → ℝ) (P : G.ProdFun) : σ.skeleton.ProdFun
    :=
  σ.skeleton.chartInv (σ.liftedCharge γ) (σ.maskedRows P)

variable {σ}

/-- **The pricing output at the door share vector is the masked rows**: on a skeleton,
for a positive charge and a strictly positive law `P` whose masked rows are subcritical. -/
theorem chart_installedShares {γ : ∀ R, G.Production R → ℝ}
    (hγ : G.IsPositiveCharge γ) {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (hsub : σ.skeleton.IsSubcriticalLaw (σ.maskedRows P)) :
    σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P) = σ.maskedRows P :=
  ChargedChartBijection.chart_chartInv (σ.isPositiveCharge_liftedCharge hγ)
    (isProperLaw_maskedRows fun R p => (hP R p).le) (isPositiveLaw_maskedRows hP) hsub

/-! ### The forced law -/

variable (σ)

open Classical in
/-- **The law of the start label** at a start `s`: the entry window of its component when `s` is
cyclic, the single label `(0, switch)` when `s` is acyclic. -/
noncomputable def startLaw (s : V) (v : σ.Label) : ℝ :=
  if IsAcyclicComponent G s then labelWindow σ.switch 0 1 v else σ.entryFactor s v

theorem startLaw_nonneg (s : V) (v : σ.Label) : 0 ≤ σ.startLaw s v := by
  unfold startLaw entryFactor
  split_ifs <;> exact labelWindow_nonneg _ _ _ _

theorem sum_startLaw (s : V) : ∑ v : σ.Label, σ.startLaw s v = 1 := by
  unfold startLaw
  split_ifs
  · exact sum_labelWindow _ Nat.one_pos (by omega)
  · exact sum_labelWindow _ (σ.entryWidth_pos s) (σ.entryMin_add_entryWidth_le s)

/-- **The forced law** of a setting at a law `P` of `G`, on the derivations of `G` from `s`: the
image under forgetting the labels (`ReplicatingAnnotation.eraseValues`) of the derivation law of
the decorated skeleton's rows, averaged over the start label with the weights `startLaw`. The mass
of a derivation is a sum over its decorations (`forcedLaw_singleton`). It is the zero measure when
the rows are not subcritical (the junk value of `Skeleton.derivationMeasure`). -/
noncomputable def forcedLaw (P : G.ProdFun) (hP : G.IsProperLaw P) (s : V) :
    Measure (G.Derivation s) :=
  ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) •
    Measure.map (fun u : σ.replicate.Derivation ⟨s, v⟩ => (eraseValues u : G.Derivation s))
      (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hP.1) ⟨s, v⟩)

variable {σ}

open Classical in
/-- **The mass of a derivation is the sum over its decorations**: for a proper law `P` on the
grammar whose decorated skeleton's rows are subcritical, the forced law on the derivations from `s`
gives a derivation `τ` the sum, over the start labels `v` and the labelled derivations `u` from
`⟨s, v⟩` forgetting to `τ`, of the start weight of `v` times the likelihood of `u`. -/
theorem forcedLaw_singleton {P : G.ProdFun} (hP : G.IsProperLaw P) {s : V}
    (hsub : σ.replicate.IsSubcriticalLaw (σ.rows P)) (τ : G.Derivation s) :
    σ.forcedLaw P hP s {τ} = ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
      ∑' u : σ.replicate.Derivation ⟨s, v⟩,
        if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob (σ.rows P))
        else 0 := by
  unfold forcedLaw
  erw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Measurable.of_discrete
    (MeasurableSet.of_discrete), SizeEquipartition.derivationMeasure_eq_tsum _ hsub]
  refine congrArg _ (tsum_congr fun u => ?_)
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

/-- **Under subcritical rows the forced law of a proper law is a probability law.** -/
theorem isProbabilityMeasure_forcedLaw {P : G.ProdFun} (hP : G.IsProperLaw P) (s : V)
    (hsub : σ.replicate.IsSubcriticalLaw (σ.rows P)) :
    IsProbabilityMeasure (σ.forcedLaw P hP s) := by
  constructor
  unfold forcedLaw
  erw [Measure.finsetSum_apply]
  have h : ∀ v : σ.Label, (ENNReal.ofReal (σ.startLaw s v) •
      Measure.map (fun u : σ.replicate.Derivation ⟨s, v⟩ => (eraseValues u : G.Derivation s))
        (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hP.1) ⟨s, v⟩)) Set.univ =
      ENNReal.ofReal (σ.startLaw s v) := by
    intro v
    have := isProbabilityMeasure_derivationMeasure (isProperLaw_rows hP.1) hsub ⟨s, v⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Measurable.of_discrete
      MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  rw [Finset.sum_congr rfl fun v _ => h v, ← ENNReal.ofReal_sum_of_nonneg
    fun v _ => σ.startLaw_nonneg s v, σ.sum_startLaw, ENNReal.ofReal_one]

open PricedGrammars.DerivationNodes in
/-- **A lower bound on a forced point mass from chosen decorations**: for injectively chosen start
labels `g i` (`i ∈ I`) and node labellings `ψ i` of a derivation `τ`, the start weights times the
likelihoods of the relabellings sum to at most the forced mass of `τ`. Here `σ.rows P` is
subcritical and `P` proper. -/
theorem le_forcedLaw_singleton {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (σ : PricedGrammars.Laps.DecoratedSkeleton G) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hsub : σ.replicate.IsSubcriticalLaw (σ.rows P)) {s : V} (τ : G.Derivation s) {ι : Type*}
    (I : Finset ι) (g : ι → σ.Label) (hg : Set.InjOn g (↑I : Set ι))
    (ψ : ι → PricedGrammars.DerivationNodes.Node τ → σ.Label) : ∑ i ∈ I, ENNReal.ofReal
    (σ.startLaw s (g i)) * ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob (σ.rows P)
    (PricedGrammars.ReplicatingAnnotation.annotateWith τ (ψ i) (g i))) ≤ (σ.forcedLaw P hPp
    s : Set (G.Derivation s) → ENNReal) {τ} := by
  classical
  rw [DecoratedSkeleton.forcedLaw_singleton hPp hsub τ]
  calc _ ≤ ∑ i ∈ I, ENNReal.ofReal (σ.startLaw s (g i)) *
          ∑' u : σ.replicate.Derivation ⟨s, g i⟩,
            (if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob (σ.rows P))
              else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum
          (annotateWith (Φ := fun _ => σ.Label) τ (ψ i) (g i)))
        rw [if_pos (eraseValues_annotateWith (Φ := fun _ => σ.Label) τ _ _)]
    _ = ∑ v ∈ I.image g, ENNReal.ofReal (σ.startLaw s v) *
          ∑' u : σ.replicate.Derivation ⟨s, v⟩,
            (if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob (σ.rows P))
              else 0) := by rw [Finset.sum_image hg]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- Forgetting the labels of a labelled node over a production other than `p` does not give a
node applying `p`. -/
theorem eraseValues_node_ne {R : V} {v : σ.Label} {p p' : G.Production R} (hp : p' ≠ p)
    (c : ValueTuple G (fun _ => σ.Label) p')
    (ch' : ∀ y, Fin (σ.replicate.mult ⟨R, v⟩ ⟨p', c⟩ y) → σ.replicate.Derivation y)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (eraseValues (Derivation.node (⟨p', c⟩ : σ.replicate.Production ⟨R, v⟩) ch') :
      G.Derivation R) ≠ Derivation.node p ch := by
  intro h
  simp only [eraseValues] at h
  exact hp (Derivation.node.inj h).1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- At a copy of a rule, the rows of a production summed over its child labels are at most one. Here
`P` is proper. -/
theorem sum_rows_le_one (hPp : G.IsProperLaw P) {R : V} (v : σ.Label) (p : G.Production R) :
    ∑ c : ValueTuple G (fun _ => σ.Label) p, σ.rows P ⟨R, v⟩ ⟨p, c⟩ ≤ 1 := by
  change ∑ c, keepRow (P R) (σ.keptSet R v) p * σ.labelFactor R v p c ≤ 1
  rw [← Finset.mul_sum, sum_labelFactor, mul_one,
    ← sum_keepRow (P R) (σ.keptSet_nonempty v)]
  exact Finset.single_le_sum (fun i _ => keepRow_nonneg (hPp.1 R) _ i) (Finset.mem_univ p)

end

end

end

end

end DecoratedSkeleton

/-- **A weighted average is at most a bound met wherever the weight is nonzero**: for nonnegative
weights summing to one. -/
theorem sum_mul_le_of_ne_zero {ι : Type*} [Fintype ι] (φ g : ι → ℝ) (hφ0 : ∀ (i : ι), (0 : ℝ) ≤ φ i)
    (hφ1 : ∑ i, φ i = (1 : ℝ)) {B : ℝ} (hg : ∀ (i : ι), φ i ≠ (0 : ℝ) → g i ≤ B) : ∑ i, φ i * g i ≤
    B := by
  calc ∑ i, φ i * g i ≤ ∑ i, φ i * B := Finset.sum_le_sum fun i _ => by
          by_cases h : φ i = 0
          · rw [h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hg i h) (hφ0 i)
    _ = B := by rw [← Finset.sum_mul, hφ1, one_mul]

section

open PricedGrammars.Laps.DecoratedSkeleton
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- The base row restricted to the kept set of a node gives a production the sum of the decorated
skeleton's rows over its child labels. -/
theorem DecoratedSkeleton.keepRow_keptSet_eq_sum_rows (R : V) (v : σ.Label) (p : G.Production R) :
    keepRow (P R) (σ.keptSet R v) p = ∑ c : ValueTuple G (fun _ => σ.Label) p,
      σ.rows P ⟨R, v⟩ ⟨p, c⟩ := by
  change _ = ∑ c, keepRow (P R) (σ.keptSet R v) p * σ.labelFactor R v p c
  rw [← Finset.mul_sum, sum_labelFactor, mul_one]

/-- The row of a proper law restricted to the kept set of a node is at most one at every production.
-/
theorem DecoratedSkeleton.keepRow_keptSet_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    {R : V} (v : σ.Label) (p : G.Production R) : PricedGrammars.Laps.keepRow (P R)
    (σ.keptSet R v) p ≤ (1 : ℝ) := by
  rw [keepRow_keptSet_eq_sum_rows]
  exact sum_rows_le_one hPp v p

end

end Laps

end PricedGrammars
