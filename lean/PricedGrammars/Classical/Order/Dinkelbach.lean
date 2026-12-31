/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import PricedGrammars.Classical.Probability.ConfidenceBox
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Linear objectives over a box of rows, and Dinkelbach's reduction

A linear objective `q ↦ Σ_p q_p·a_p` is optimised over the box of
`PricedGrammars.Classical.Probability.ConfidenceBox` around a row `Phat` with radius `h`. Its box
maximum and minimum (the upward and downward corner values) are attained, bound the objective over
the box, are computed exactly by any box element of threshold shape (for the maximum, at its
coordinatewise maximum where the coefficient exceeds a threshold and at its minimum where it falls
below; for the minimum, the reverse), and lie within `h·Σ_p |a_p|` of the value at `Phat`.
Separately, Dinkelbach's reduction turns a ratio optimum over any feasible set into a linear one at
a threshold `t`.

## Main definitions

* `Dinkelbach.boxObj` — the linear objective `q ↦ Σ_p q_p·a_p`.
* `Dinkelbach.boxSup`, `Dinkelbach.boxInf` — its supremum and infimum over the box.

## Main results

* `Dinkelbach.sum_mul_le_of_threshold`, `Dinkelbach.le_sum_mul_of_threshold` — the
  exchange argument in both directions: a box element of threshold shape maximises (minimises)
  the objective over the box.
* `Dinkelbach.le_boxSup`, `Dinkelbach.boxInf_le`, `Dinkelbach.boxInf_le_boxSup`,
  `Dinkelbach.exists_isGreatest_boxImage`, `Dinkelbach.exists_isLeast_boxImage`,
  `Dinkelbach.boxSup_eq_of_threshold`, `Dinkelbach.boxInf_eq_of_threshold` — the corner
  values bound the box, are attained (for a row `IsRow Phat` and `0 ≤ h`), and equal the
  objective at a threshold element.
* `Dinkelbach.exists_extremePoints_box` — for a row `Phat` and `0 ≤ h`, the box maximum and the
  box minimum are each attained at an extreme point of the box.
* `Dinkelbach.exists_threshold_boxInf_boxSup`, `Dinkelbach.exists_threshold_ratio` — along an
  enumeration sorted by the coefficients, the corners and the extreme shares of a coordinate are
  attained at threshold rows; `Dinkelbach.finite_threshold_rows_ncard_le` — an enumeration of `n`
  coordinates has at most `n` of each kind (the attainment statements for `IsRow Phat` and `0 ≤ h`,
  the shares for positive coefficients).
* `Dinkelbach.abs_boxObj_sub_le`, `Dinkelbach.abs_boxSup_sub_le`,
  `Dinkelbach.abs_boxInf_sub_le` — `|value − value at Phat| ≤ h·Σ_p |a_p|` (the corner
  forms for `IsRow Phat`, `0 ≤ h`).
* `Dinkelbach.div_le_of_sub_mul_le`, `Dinkelbach.isGreatest_div_of_dinkelbach` —
  Dinkelbach: with positive denominators, `N − t·Den ≤ 0` on the feasible set bounds the ratio
  `N/Den` by `t`, and if the linearised objective also attains `0`, `t` is the greatest ratio.

## Modeling decisions

* The box, its bounds and the row predicate are those of
  `PricedGrammars.Classical.Probability.ConfidenceBox`; the objective's coefficients
  `a` are arbitrary reals. The corner values are defined as `sSup`/`sInf` of the image of the
  box, and are shown to be attained where the box is a nonempty compact set.
* Dinkelbach's statements hold over an arbitrary set with arbitrary real numerator and positive
  denominator; no box or finiteness is assumed there.

## Scope

* Attainment and the closeness bounds for the corner values assume `IsRow Phat` and `0 ≤ h`; for
  other data the corner values are only `sSup`/`sInf` of possibly empty sets. Ties `a_p = t` in the
  threshold shape are unconstrained, and nothing says at which position of the enumeration the
  optimum sits.
* Dinkelbach's iteration itself (updating `t`) and its convergence are not treated: only the
  one-step reduction and its exactness at a zero of the linearised objective.

## References

* W. Dinkelbach, *On nonlinear fractional programming*, Management Science 13 (1967).

## Tags

box, linear objective, threshold, exchange argument, Dinkelbach, fractional programming
-/

@[expose] public section

namespace Dinkelbach

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- Every box element's objective value is within `h·Σ_p |a_p|` of the
empirical one. -/
theorem abs_boxObj_sub_le {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} (a : ι → ℝ)
    (hq : q ∈ box Phat h) : |∑ p, q p * a p - ∑ p, Phat p * a
    p| ≤ h * ∑ p, |a p| := by
  have hrw : (∑ p, q p * a p) - ∑ p, Phat p * a p = ∑ p, (q p - Phat p) * a p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrw, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hq.2 p) (abs_nonneg _)

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective a corner optimises: a linear form in the row. -/
noncomputable def boxObj {ι : Type*} [Fintype ι] (a q : ι → ℝ) : ℝ := ∑ p, q p * a p

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The downward corner value `min_{q ∈ B} Σ_p q_p a_p` over the box `B` of radius `h` around
`Phat`; it is `0` when the box is empty. -/
noncomputable def boxInf {ι : Type*} [Fintype ι] (Phat : ι → ℝ) (h : ℝ) (a : ι → ℝ) : ℝ :=
  sInf (boxObj a '' box Phat h)

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective is bounded below on the box by `−Σ_p |a_p|`. -/
theorem neg_le_boxObj {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} (a : ι → ℝ)
    (hq : q ∈ box Phat h) : -∑ p, |a p| ≤
    Dinkelbach.boxObj a q := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  calc -|a p| = 1 * -|a p| := (one_mul _).symm
    _ ≤ q p * -|a p| := by
        have := hq.1.le_one p
        nlinarith [abs_nonneg (a p)]
    _ ≤ q p * a p := by
        have := neg_abs_le (a p)
        nlinarith [hq.1.nonneg p]

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective's image of the box is bounded below. -/
theorem bddBelow_boxImage {ι : Type*} [Fintype ι] (Phat : ι → ℝ) (h : ℝ) (a : ι → ℝ) : BddBelow
    (Dinkelbach.boxObj a '' box
    Phat h) := by
  refine ⟨-∑ p, |a p|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact neg_le_boxObj a hq

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The downward corner value is at most every box element's objective value. -/
theorem boxInf_le {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} (a : ι → ℝ)
    (hq : q ∈ box Phat h) :
    Dinkelbach.boxInf Phat h a ≤ ∑ p, q p * a p :=
  csInf_le (bddBelow_boxImage Phat h a) ⟨q, hq, rfl⟩

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective is continuous in the row. -/
theorem continuous_boxObj {ι : Type*} [Fintype ι] (a : ι → ℝ) : Continuous
    (Dinkelbach.boxObj a) :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).mul continuous_const

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **The downward corner value is attained**: the box is compact and the objective continuous, so
`boxInf` is a genuine minimum. Here `Phat` is a probability row and `0 ≤ h`. -/
theorem exists_isLeast_boxImage {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : (0 : ℝ) ≤ h) (a : ι → ℝ) : ∃ q ∈
    box Phat h, Dinkelbach.boxInf
    Phat h a = ∑ p, q p * a p := by
  obtain ⟨q, hq, hmin⟩ := (isCompact_box Phat h).exists_isMinOn
      (box_nonempty hrow hh)
    (continuous_boxObj a).continuousOn
  refine ⟨q, hq, ?_⟩
  refine le_antisymm (boxInf_le a hq) (le_csInf ⟨boxObj a q, ⟨q, hq, rfl⟩⟩ ?_)
  rintro _ ⟨q', hq', rfl⟩
  exact hmin hq'

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The downward corner value is within `h·Σ_p |a_p|` of the empirical one. Here `Phat` is a
probability row and `0 ≤ h`. -/
theorem abs_boxInf_sub_le {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : (0 : ℝ) ≤ h) (a : ι → ℝ) :
    |Dinkelbach.boxInf Phat h a - ∑ p, Phat p * a p| ≤ h * ∑ p, |a p| :=
    by
  obtain ⟨q, hq, hqe⟩ := exists_isLeast_boxImage hrow hh a
  rw [hqe]
  exact abs_boxObj_sub_le a hq

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The upward corner value `max_{q ∈ B} Σ_p q_p a_p` over the box `B` of radius `h` around `Phat`;
it is `0` when the box is empty. -/
noncomputable def boxSup {ι : Type*} [Fintype ι] (Phat : ι → ℝ) (h : ℝ) (a : ι → ℝ) : ℝ :=
  sSup (boxObj a '' box Phat h)

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective is bounded above on the box by `Σ_p |a_p|`. -/
theorem boxObj_le {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} (a : ι → ℝ)
    (hq : q ∈ box Phat h) :
    Dinkelbach.boxObj a q ≤ ∑ p, |a p| := by
  refine Finset.sum_le_sum fun p _ => ?_
  calc q p * a p ≤ q p * |a p| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (hq.1.nonneg p)
    _ ≤ 1 * |a p| := mul_le_mul_of_nonneg_right (hq.1.le_one p) (abs_nonneg _)
    _ = |a p| := one_mul _

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The objective's image of the box is bounded above. -/
theorem bddAbove_boxImage {ι : Type*} [Fintype ι] (Phat : ι → ℝ) (h : ℝ) (a : ι → ℝ) : BddAbove
    (Dinkelbach.boxObj a '' box
    Phat h) := by
  refine ⟨∑ p, |a p|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact boxObj_le a hq

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- Every box element's objective value is at most the upward corner value. -/
theorem le_boxSup {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} (a : ι → ℝ)
    (hq : q ∈ box Phat h) : ∑ p, q p * a p ≤
    Dinkelbach.boxSup Phat h a :=
  le_csSup (bddAbove_boxImage Phat h a) ⟨q, hq, rfl⟩

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **The upward corner value is attained**: the box is compact and the objective continuous, so
`boxSup` is a genuine maximum. Here `Phat` is a probability row and `0 ≤ h`. -/
theorem exists_isGreatest_boxImage {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : (0 : ℝ) ≤ h) (a : ι → ℝ) : ∃ q ∈
    box Phat h, Dinkelbach.boxSup
    Phat h a = ∑ p, q p * a p := by
  obtain ⟨q, hq, hmax⟩ := (isCompact_box Phat h).exists_isMaxOn
      (box_nonempty hrow hh)
    (continuous_boxObj a).continuousOn
  refine ⟨q, hq, ?_⟩
  refine le_antisymm (csSup_le ⟨boxObj a q, ⟨q, hq, rfl⟩⟩ ?_) (le_boxSup a hq)
  rintro _ ⟨q', hq', rfl⟩
  exact hmax hq'

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The upward corner value is within `h·Σ_p |a_p|` of the empirical one. Here `Phat` is a
probability row and `0 ≤ h`. -/
theorem abs_boxSup_sub_le {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : (0 : ℝ) ≤ h) (a : ι → ℝ) :
    |Dinkelbach.boxSup Phat h a - ∑ p, Phat p * a p| ≤ h * ∑ p, |a p| :=
    by
  obtain ⟨q, hq, hqe⟩ := exists_isGreatest_boxImage hrow hh a
  rw [hqe]
  exact abs_boxObj_sub_le a hq

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **The exchange argument, downward.** A box element that sits at its coordinatewise
minimum wherever the coefficient exceeds a threshold `t`, and at its coordinatewise maximum
wherever it falls below `t`, minimises the linear objective over the whole box. Ties at
`a p = t` are unconstrained. -/
theorem le_sum_mul_of_threshold {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} {a : ι → ℝ} {t : ℝ}
    (hq : q ∈ box Phat h)
    (hhi : ∀ (p : ι), t < a p → q p = boxLo Phat h p)
    (hlo : ∀ (p : ι), a p < t → q p = boxHi Phat h p)
    {q' : ι → ℝ} (hq' : q' ∈ box Phat h) : ∑ p, q p * a p ≤
    ∑ p, q' p * a p := by
  have hsum : ∑ p, (q' p - q p) = 0 := by
    rw [Finset.sum_sub_distrib, hq'.1.sum_eq, hq.1.sum_eq, sub_self]
  have key : 0 ≤ ∑ p, (q' p - q p) * (a p - t) := by
    refine Finset.sum_nonneg fun p _ => ?_
    rcases lt_trichotomy (a p) t with hlt | heq | hgt
    · have hqp : q p = boxHi Phat h p := hlo p hlt
      have hle : q' p ≤ q p := by rw [hqp]; exact le_boxHi_of_mem hq' p
      nlinarith
    · simp [heq]
    · have hqp : q p = boxLo Phat h p := hhi p hgt
      have hle : q p ≤ q' p := by rw [hqp]; exact boxLo_le_of_mem hq' p
      nlinarith
  have expand : ∑ p, (q' p - q p) * (a p - t)
      = (∑ p, q' p * a p) - (∑ p, q p * a p) - t * ∑ p, (q' p - q p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsum, mul_zero, sub_zero] at expand
  linarith [key, expand.symm.le, expand.le]

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **A box element of threshold shape computes the downward corner exactly.** Here `q` is in the
box and sits at its coordinatewise minimum where the coefficient exceeds a threshold `t` and at its
maximum where it falls below `t`. -/
theorem boxInf_eq_of_threshold {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} {a : ι → ℝ} {t : ℝ}
    (hq : q ∈ box Phat h)
    (hhi : ∀ (p : ι), t < a p → q p = boxLo Phat h p)
    (hlo : ∀ (p : ι), a p < t → q p = boxHi Phat h p) :
    Dinkelbach.boxInf Phat h a = ∑ p, q p * a p := by
  refine le_antisymm (boxInf_le a hq) (le_csInf ⟨boxObj a q, ⟨q, hq, rfl⟩⟩ ?_)
  rintro _ ⟨q', hq', rfl⟩
  exact le_sum_mul_of_threshold hq hhi hlo hq'

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- The downward corner value is at most the upward one. Here `Phat` is a probability row and
`0 ≤ h`. -/
theorem boxInf_le_boxSup {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : (0 : ℝ) ≤ h) (a : ι → ℝ) :
    Dinkelbach.boxInf Phat h a ≤
    Dinkelbach.boxSup Phat h a :=
  le_trans (boxInf_le a (self_mem_box hrow hh)) (le_boxSup a
      (self_mem_box hrow hh))

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **The exchange argument, upward.** A box element that sits at
its coordinatewise maximum wherever the coefficient exceeds a threshold `t`,
and at its coordinatewise minimum wherever it falls below `t`, maximises the
linear objective over the whole box. Ties at `a p = t` are unconstrained. -/
theorem sum_mul_le_of_threshold {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} {a : ι → ℝ} {t : ℝ}
    (hq : q ∈ box Phat h)
    (hhi : ∀ (p : ι), t < a p → q p = boxHi Phat h p)
    (hlo : ∀ (p : ι), a p < t → q p = boxLo Phat h p)
    {q' : ι → ℝ} (hq' : q' ∈ box Phat h) : ∑ p, q' p * a p ≤ ∑
        p,
    q p * a p := by
  have hsum : ∑ p, (q' p - q p) = 0 := by
    rw [Finset.sum_sub_distrib, hq'.1.sum_eq, hq.1.sum_eq, sub_self]
  have key : ∑ p, (q' p - q p) * (a p - t) ≤ 0 := by
    refine Finset.sum_nonpos fun p _ => ?_
    rcases lt_trichotomy (a p) t with hlt | heq | hgt
    · have hqp : q p = boxLo Phat h p := hlo p hlt
      have hle : q p ≤ q' p := by rw [hqp]; exact boxLo_le_of_mem hq' p
      nlinarith
    · simp [heq]
    · have hqp : q p = boxHi Phat h p := hhi p hgt
      have hle : q' p ≤ q p := by rw [hqp]; exact le_boxHi_of_mem hq' p
      nlinarith
  have expand : ∑ p, (q' p - q p) * (a p - t)
      = (∑ p, q' p * a p) - (∑ p, q p * a p) - t * ∑ p, (q' p - q p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsum, mul_zero, sub_zero] at expand
  linarith [key, expand.symm.le, expand.le]

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **A box element of threshold shape computes the upward corner exactly.** Here `q` is in the box
and sits at its coordinatewise maximum where the coefficient exceeds a threshold `t` and at its
minimum where it falls below `t`. -/
theorem boxSup_eq_of_threshold {ι : Type*} [Fintype ι] {Phat q : ι → ℝ} {h : ℝ} {a : ι → ℝ} {t : ℝ}
    (hq : q ∈ box Phat h)
    (hhi : ∀ (p : ι), t < a p → q p = boxHi Phat h p)
    (hlo : ∀ (p : ι), a p < t → q p = boxLo Phat h p) :
    Dinkelbach.boxSup Phat h a = ∑ p, q p * a p := by
  refine le_antisymm (csSup_le ⟨boxObj a q, ⟨q, hq, rfl⟩⟩ ?_) (le_boxSup a hq)
  rintro _ ⟨q', hq', rfl⟩
  exact sum_mul_le_of_threshold hq hhi hlo hq'

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **Dinkelbach's upper reduction.** If the linearised objective `N − t·Den` is nonpositive on the
feasible set, then `t` bounds the ratio. Here the denominators are positive on the feasible set. -/
theorem div_le_of_sub_mul_le {α : Type*} {S : Set α} {N Den : α → ℝ} {t : ℝ}
    (hDen : ∀ q ∈ S, 0 < Den q) (hl : ∀ q ∈ S, N q - t * Den q ≤ 0) :
    ∀ q ∈ S, N q / Den q ≤ t := by
  intro q hq
  rw [div_le_iff₀ (hDen q hq)]
  linarith [hl q hq]

open Filter Matrix ProbabilityTheory.ConfidenceBox in
open scoped BigOperators ENNReal NNReal Topology in
/-- **Dinkelbach's reduction.** Where `Den > 0` and the linearised objective `N − t·Den` is at most
`0` on the feasible set `S` and *attains* `0` there, `t` is the greatest value of the ratio on `S`.
-/
theorem isGreatest_div_of_dinkelbach {α : Type*} {S : Set α} {N Den : α → ℝ} {t : ℝ} {q₀ : α}
    (hDen : ∀ q ∈ S, (0 : ℝ) < Den q) (hl : ∀ q ∈ S, N q - t * Den q ≤ (0 : ℝ)) (hq₀ : q₀ ∈ S)
    (heq : N q₀ - t * Den q₀ = (0 : ℝ)) : IsGreatest ((fun q ↦ N q / Den q) '' S) t := by
  refine ⟨⟨q₀, hq₀, ?_⟩, ?_⟩
  · rw [div_eq_iff (hDen q₀ hq₀).ne']
    linarith
  · rintro _ ⟨q, hq, rfl⟩
    exact div_le_of_sub_mul_le hDen hl q hq

open ProbabilityTheory.ConfidenceBox in
/-- **The corner values are attained at vertices of the box**: for a row `Phat` and a radius
`h ≥ 0`, some extreme point of the box attains the box maximum of a linear objective, and some
extreme point attains the box minimum. -/
theorem exists_extremePoints_box {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : 0 ≤ h) (a : ι → ℝ) :
    (∃ q ∈ (box Phat h).extremePoints ℝ, boxSup Phat h a = ∑ p, q p * a p) ∧
      ∃ q ∈ (box Phat h).extremePoints ℝ, boxInf Phat h a = ∑ p, q p * a p := by
  have key : ∀ l : (ι → ℝ) →L[ℝ] ℝ, ∃ q ∈ (box Phat h).extremePoints ℝ,
      ∀ y ∈ box Phat h, l y ≤ l q := fun l => by
    have hcpt := isCompact_box Phat h
    obtain ⟨q₀, hq₀, hmax⟩ := hcpt.exists_isMaxOn (box_nonempty hrow hh) l.continuous.continuousOn
    have hexp : IsExposed ℝ (box Phat h) {x ∈ box Phat h | ∀ y ∈ box Phat h, l y ≤ l x} :=
      fun _ => ⟨l, rfl⟩
    obtain ⟨q, hq⟩ := (hexp.isCompact hcpt).extremePoints_nonempty ⟨q₀, hq₀, fun y hy => hmax hy⟩
    exact ⟨q, hexp.isExtreme.extremePoints_subset_extremePoints hq, hq.1.2⟩
  let l : (ι → ℝ) →L[ℝ] ℝ := ∑ p, a p • ContinuousLinearMap.proj p
  have hl : ∀ q, l q = ∑ p, q p * a p := fun q => by
    simp [l, mul_comm]
  constructor
  · obtain ⟨q, hq, hmax⟩ := key l
    refine ⟨q, hq, le_antisymm (csSup_le ((box_nonempty hrow hh).image _) ?_)
      (le_boxSup a hq.1)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hl y).symm.trans_le ((hmax y hy).trans_eq (hl q))
  · obtain ⟨q, hq, hmin⟩ := key (-l)
    refine ⟨q, hq, le_antisymm (boxInf_le a hq.1)
      (le_csInf ((box_nonempty hrow hh).image _) ?_)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hl q).symm.trans_le ((neg_le_neg_iff.1 (hmin y hy)).trans_eq (hl y))

/-! ### The threshold rows of an order -/

/-- Between a lower and an upper vector whose sums bracket `c` there is a vector of sum `c` that
takes the upper values before some position and the lower values after it. -/
theorem exists_split_row {n : ℕ} {l u : Fin (n + 1) → ℝ} {c : ℝ} (hlu : ∀ i, l i ≤ u i)
    (hl : ∑ i, l i ≤ c) (hu : c ≤ ∑ i, u i) :
    ∃ j : Fin (n + 1), ∃ q : Fin (n + 1) → ℝ, (∀ i, l i ≤ q i ∧ q i ≤ u i) ∧ ∑ i, q i = c ∧
      (∀ i, i < j → q i = u i) ∧ ∀ i, j < i → q i = l i := by
  induction n generalizing c with
  | zero =>
    rw [Fin.sum_univ_one] at hl hu
    have h0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by omega)
    refine ⟨0, fun _ => c, fun i => ?_, Fin.sum_univ_one _,
      fun i hi => absurd hi (Fin.not_lt_zero i), fun i hi => absurd (h0 i) hi.ne'⟩
    rw [h0 i]
    exact ⟨hl, hu⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hl hu
    by_cases h : c ≤ u 0 + ∑ i : Fin (n + 1), l i.succ
    · refine ⟨0, Fin.cons (c - ∑ i : Fin (n + 1), l i.succ) fun i => l i.succ, fun i => ?_, ?_,
        fun i hi => absurd hi (Fin.not_lt_zero i), fun i hi => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) i
        · rw [Fin.cons_zero]
          constructor <;> linarith
        · rw [Fin.cons_succ]
          exact ⟨le_rfl, hlu _⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi.ne'
        exact Fin.cons_succ _ _ _
    · obtain ⟨j, q, hq, hsum, hlt, hgt⟩ := ih (l := fun i => l i.succ) (u := fun i => u i.succ)
        (c := c - u 0) (fun i => hlu _) (by linarith) (by linarith)
      refine ⟨j.succ, Fin.cons (u 0) q, fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) i
        · rw [Fin.cons_zero]
          exact ⟨hlu 0, le_rfl⟩
        · rw [Fin.cons_succ]
          exact hq k
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hsum]
        ring
      · revert hi
        refine Fin.cases (fun _ => Fin.cons_zero _ _) (fun k hk => ?_) i
        rw [Fin.cons_succ]
        exact hlt k (Fin.succ_lt_succ_iff.1 hk)
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le _).trans_lt hi).ne'
        rw [Fin.cons_succ]
        exact hgt k (Fin.succ_lt_succ_iff.1 hi)

open ProbabilityTheory.ConfidenceBox in
/-- **Every order of the coordinates has its threshold row**: for a row `Phat`, a radius `h ≥ 0`
and an enumeration `e` of the coordinates, some row of the box sits at its coordinatewise maximum
before a position `j` of the enumeration and at its coordinatewise minimum after it. The value at
`j` is what is left of the total `1`, so an enumeration of `n` coordinates has at most `n` such
rows. -/
theorem exists_threshold_row {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ} (hrow : IsRow Phat)
    (hh : 0 ≤ h) {n : ℕ} (e : Fin (n + 1) ≃ ι) :
    ∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxHi Phat h (e i)) ∧
      ∀ i, j < i → q (e i) = boxLo Phat h (e i) := by
  have hself := self_mem_box hrow hh
  have hsum : ∀ f : ι → ℝ, ∑ i, f (e i) = ∑ p, f p := fun f => e.sum_comp f
  obtain ⟨j, q, hq, hq1, hlt, hgt⟩ := exists_split_row (l := fun i => boxLo Phat h (e i))
    (u := fun i => boxHi Phat h (e i)) (c := 1)
    (fun i => (boxLo_le_of_mem hself _).trans (le_boxHi_of_mem hself _))
    ((hsum _).trans_le ((Finset.sum_le_sum fun p _ => boxLo_le_of_mem hself p).trans_eq hrow.2))
    ((hrow.2.symm.trans_le (Finset.sum_le_sum fun p _ => le_boxHi_of_mem hself p)).trans_eq
      (hsum _).symm)
  have hqe : ∀ i, (q ∘ e.symm) (e i) = q i := fun i => congrArg q (e.symm_apply_apply i)
  refine ⟨j, q ∘ e.symm, ⟨⟨fun p => ?_, ?_⟩, fun p => ?_⟩, fun i hi => (hqe i).trans (hlt i hi),
    fun i hi => (hqe i).trans (hgt i hi)⟩
  · exact (le_max_right _ _).trans ((hq (e.symm p)).1.trans_eq rfl)
  · rw [← hsum, ← hq1]
    exact Finset.sum_congr rfl fun i _ => hqe i
  · have h1 := hq (e.symm p)
    rw [e.apply_symm_apply] at h1
    change |q (e.symm p) - Phat p| ≤ h
    exact abs_le.2 ⟨by linarith [(le_max_left _ _).trans h1.1],
      by linarith [h1.2.trans (min_le_left _ _)]⟩

open ProbabilityTheory.ConfidenceBox in
/-- The threshold row of an enumeration with minimum and maximum exchanged. -/
theorem exists_threshold_row_rev {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ} (hrow : IsRow Phat)
    (hh : 0 ≤ h) {n : ℕ} (e : Fin (n + 1) ≃ ι) :
    ∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxLo Phat h (e i)) ∧
      ∀ i, j < i → q (e i) = boxHi Phat h (e i) := by
  obtain ⟨j, q, hq, hlt, hgt⟩ := exists_threshold_row hrow hh (Fin.revPerm.trans e)
  refine ⟨j.rev, q, hq, fun i hi => ?_, fun i hi => ?_⟩
  · simpa using hgt i.rev (Fin.lt_rev_iff.1 hi)
  · simpa using hlt i.rev (Fin.rev_lt_iff.1 hi)

open ProbabilityTheory.ConfidenceBox in
/-- **The corner values are attained at threshold rows of the order of the coefficients.** Along an
enumeration that lists the coefficients in nondecreasing order, the box minimum of the linear
objective is attained at a row that takes the coordinatewise maxima before a position and the
coordinatewise minima after it, the box maximum at a row that takes the minima before a position and
the maxima after it. Here `Phat` is a probability row and `0 ≤ h`. -/
theorem exists_threshold_boxInf_boxSup {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : 0 ≤ h) {n : ℕ} (e : Fin (n + 1) ≃ ι) {a : ι → ℝ}
    (ha : Monotone (a ∘ e)) :
    (∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxHi Phat h (e i)) ∧
      (∀ i, j < i → q (e i) = boxLo Phat h (e i)) ∧ boxInf Phat h a = ∑ p, q p * a p) ∧
    ∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxLo Phat h (e i)) ∧
      (∀ i, j < i → q (e i) = boxHi Phat h (e i)) ∧ boxSup Phat h a = ∑ p, q p * a p := by
  have hlt : ∀ {j : Fin (n + 1)} {p : ι}, a p < a (e j) → e.symm p < j := fun {j p} hp =>
    lt_of_not_ge fun hle => absurd (ha hle) (by simpa using hp)
  have hgt : ∀ {j : Fin (n + 1)} {p : ι}, a (e j) < a p → j < e.symm p := fun {j p} hp =>
    lt_of_not_ge fun hle => absurd (ha hle) (by simpa using hp)
  obtain ⟨j, q, hq, h1, h2⟩ := exists_threshold_row hrow hh e
  obtain ⟨j', q', hq', h1', h2'⟩ := exists_threshold_row_rev hrow hh e
  exact ⟨⟨j, q, hq, h1, h2, boxInf_eq_of_threshold (t := a (e j)) hq
      (fun p hp => by simpa using h2 _ (hgt hp)) fun p hp => by simpa using h1 _ (hlt hp)⟩,
    ⟨j', q', hq', h1', h2', boxSup_eq_of_threshold (t := a (e j')) hq'
      (fun p hp => by simpa using h2' _ (hgt hp)) fun p hp => by simpa using h1' _ (hlt hp)⟩⟩

open ProbabilityTheory.ConfidenceBox in
/-- **The extreme shares of a coordinate over the box are attained at threshold rows.** For positive
coefficients `c`, a coordinate `p` and an enumeration that lists `p` first and the other coordinates
in nondecreasing order of `c`, the ratio `q_p·c_p / Σ_r q_r·c_r` is largest over the box at a row
that takes the coordinatewise maxima before a position and the minima after it, and smallest at a
row that takes the minima before a position and the maxima after it. Here `Phat` is a probability
row and `0 ≤ h`. -/
theorem exists_threshold_ratio {ι : Type*} [Fintype ι] {Phat : ι → ℝ} {h : ℝ}
    (hrow : IsRow Phat) (hh : 0 ≤ h) {n : ℕ} (e : Fin (n + 1) ≃ ι) {c : ι → ℝ}
    (hc : ∀ p, 0 < c p) (hmono : ∀ i j, 0 < i → i ≤ j → c (e i) ≤ c (e j)) :
    (∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxHi Phat h (e i)) ∧
      (∀ i, j < i → q (e i) = boxLo Phat h (e i)) ∧ ∀ q' ∈ box Phat h,
        q' (e 0) * c (e 0) / ∑ r, q' r * c r ≤ q (e 0) * c (e 0) / ∑ r, q r * c r) ∧
    ∃ j, ∃ q ∈ box Phat h, (∀ i, i < j → q (e i) = boxLo Phat h (e i)) ∧
      (∀ i, j < i → q (e i) = boxHi Phat h (e i)) ∧ ∀ q' ∈ box Phat h,
        q (e 0) * c (e 0) / ∑ r, q r * c r ≤ q' (e 0) * c (e 0) / ∑ r, q' r * c r := by
  classical
  have hD : ∀ q ∈ box Phat h, 0 < ∑ r, q r * c r := fun q hq => by
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hq.1.2.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hq.1.1 r) (hc r).le)
      ⟨r, Finset.mem_univ r, mul_pos ((hq.1.1 r).lt_of_ne hr.symm) (hc r)⟩
  -- the linearised objective at a ratio `t ∈ [0, 1]`
  let a : ℝ → ι → ℝ := fun t p => (if p = e 0 then c p else 0) - t * c p
  have hsum : ∀ (t : ℝ) (q : ι → ℝ),
      ∑ p, q p * a t p = q (e 0) * c (e 0) - t * ∑ r, q r * c r := fun t q => by
    simp only [a, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
  have hanti : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Antitone (a t ∘ e) := fun t h0 h1 i j hij => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Fin.le_zero_iff.1 hij]
    · have hj' : a t (e j) = -(t * c (e j)) := by
        simp [a, hj]
      rcases eq_or_ne i 0 with rfl | hi
      · have : a t (e 0) = (1 - t) * c (e 0) := by simp [a]; ring
        change a t (e j) ≤ a t (e 0)
        rw [hj', this]
        have := mul_nonneg (sub_nonneg.2 h1) (hc (e 0)).le
        have := mul_nonneg h0 (hc (e j)).le
        linarith
      · have hi' : a t (e i) = -(t * c (e i)) := by simp [a, hi]
        change a t (e j) ≤ a t (e i)
        rw [hj', hi', neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (hmono i j (Fin.pos_iff_ne_zero.2 hi) hij) h0
  have hratio : ∀ q ∈ box Phat h, 0 ≤ q (e 0) * c (e 0) / ∑ r, q r * c r ∧
      q (e 0) * c (e 0) / ∑ r, q r * c r ≤ 1 := fun q hq =>
    ⟨div_nonneg (mul_nonneg (hq.1.1 _) (hc _).le) (hD q hq).le, (div_le_one (hD q hq)).2
      (Finset.single_le_sum (f := fun r => q r * c r)
        (fun r _ => mul_nonneg (hq.1.1 r) (hc r).le) (Finset.mem_univ (e 0)))⟩
  constructor
  · obtain ⟨j, q, hq, h1, h2⟩ := exists_threshold_row hrow hh e
    refine ⟨j, q, hq, h1, h2, fun q' hq' => ?_⟩
    set t := q (e 0) * c (e 0) / ∑ r, q r * c r with ht
    have hA := hanti t (hratio q hq).1 (hratio q hq).2
    have key := sum_mul_le_of_threshold (t := a t (e j)) hq
      (fun p hp => by simpa using h1 (e.symm p) (lt_of_not_ge fun hle =>
        absurd (hA hle) (by simpa using hp)))
      (fun p hp => by simpa using h2 (e.symm p) (lt_of_not_ge fun hle =>
        absurd (hA hle) (by simpa using hp))) hq'
    rw [hsum, hsum, ht, div_mul_cancel₀ _ (hD q hq).ne', sub_self] at key
    rw [div_le_iff₀ (hD q' hq')]
    linarith
  · obtain ⟨j, q, hq, h1, h2⟩ := exists_threshold_row_rev hrow hh e
    refine ⟨j, q, hq, h1, h2, fun q' hq' => ?_⟩
    set t := q (e 0) * c (e 0) / ∑ r, q r * c r with ht
    have hA := hanti t (hratio q hq).1 (hratio q hq).2
    have key := le_sum_mul_of_threshold (t := a t (e j)) hq
      (fun p hp => by simpa using h1 (e.symm p) (lt_of_not_ge fun hle =>
        absurd (hA hle) (by simpa using hp)))
      (fun p hp => by simpa using h2 (e.symm p) (lt_of_not_ge fun hle =>
        absurd (hA hle) (by simpa using hp))) hq'
    rw [hsum, hsum, ht, div_mul_cancel₀ _ (hD q hq).ne', sub_self] at key
    rw [le_div_iff₀ (hD q' hq')]
    linarith

open ProbabilityTheory.ConfidenceBox in
/-- **An order of `n` coordinates has at most `n` threshold rows.** Along an enumeration `e` of the
coordinates, the probability rows that take the values `u` before some position and the values `l`
after it are finitely many, at most as many as there are positions: at a given position two of them
differ at one coordinate only, and there the row sum decides. -/
theorem finite_threshold_rows_ncard_le {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    (u l : ι → ℝ) :
    {q : ι → ℝ | IsRow q ∧ ∃ j, (∀ i, i < j → q (e i) = u (e i)) ∧
      ∀ i, j < i → q (e i) = l (e i)}.Finite ∧
    {q : ι → ℝ | IsRow q ∧ ∃ j, (∀ i, i < j → q (e i) = u (e i)) ∧
      ∀ i, j < i → q (e i) = l (e i)}.ncard ≤ n := by
  classical
  set A := {q : ι → ℝ | IsRow q ∧ ∃ j, (∀ i, i < j → q (e i) = u (e i)) ∧
    ∀ i, j < i → q (e i) = l (e i)} with hA
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j₀⟩⟩
  · have h0 : A = ∅ := Set.eq_empty_of_forall_notMem fun q hq => hn.elim hq.2.choose
    rw [h0]
    exact ⟨Set.finite_empty, by simp⟩
  let f : (ι → ℝ) → Fin n := fun q => if hq : q ∈ A then hq.2.choose else j₀
  have hinj : Set.InjOn f A := fun q hq q' hq' h => by
    have h1 := hq.2.choose_spec
    have h2 := hq'.2.choose_spec
    simp only [f, dif_pos hq, dif_pos hq'] at h
    rw [← h] at h2
    set j := hq.2.choose
    have hoff : ∀ p, p ≠ e j → q p = q' p := fun p hp => by
      have hne : e.symm p ≠ j := fun h' => hp (by rw [← h', e.apply_symm_apply])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa using (h1.1 _ hlt).trans (h2.1 _ hlt).symm
      · simpa using (h1.2 _ hgt).trans (h2.2 _ hgt).symm
    funext p
    by_cases hp : p = e j
    · subst hp
      have hs := hq.1.2.trans hq'.1.2.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e j)),
        ← Finset.add_sum_erase _ q' (Finset.mem_univ (e j)),
        Finset.sum_congr rfl fun p hp => hoff p (Finset.ne_of_mem_erase hp)] at hs
      exact add_right_cancel hs
    · exact hoff p hp
  refine ⟨Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) hinj Set.finite_univ, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Dinkelbach
