/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Topology.PiTsum

/-!
# The power series of a statistic

Weights `g` on a type and a statistic `u` with values in the exponents of a power series ring give
the series whose coefficient at `N` is the total weight at `u = N`. Independent choices multiply the
series, a value carried by one of the choices enters as the second part of a product of dual
numbers, and the sum of all coefficients is the total weight.

## Main definitions

* `ENNReal.statisticSeries` — the power series of a statistic with values in the exponents.
* `ENNReal.weightedSeries` — a power series with its coefficients multiplied by a function of the
  exponent.
* `ENNReal.seriesTotal` — the sum of the coefficients of a power series.

## Main results

* `ENNReal.tsum_pi_ite_sum_eq_coeff` — independent choices multiply the series.
* `ENNReal.tsum_pi_ite_sum_mul_sum_eq_coeff` — independent choices where one slot carries a value.
* `ENNReal.seriesTotal_mul` — the total of a product is the product of the totals.
* `ENNReal.seriesTotal_weighted_statisticSeries`, `ENNReal.seriesTotal_statisticSeries` — the total
  of the series of a statistic, weighted with a function of the statistic or not.

## Modeling decisions

* The coefficients are in `[0, ∞]`, where every sum converges, so no hypothesis asks that a value of
  the statistic is taken finitely often.
* The exponents are finitely supported functions to `ℕ` on any type of variables; the independent
  choices are over a finite type of slots.

## Scope

* The series are formal; nothing is stated about their values at numbers.

## Tags

power series, statistic, independent choices, dual number, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open MvPowerSeries Finset
open scoped ENNReal

namespace ENNReal

/-! ### The series of a statistic -/

/-- **The series of a statistic**: for weights `g` on a type and a statistic `u` with values in the
exponents, the power series whose coefficient at `N` is the total weight at `u = N`. -/
def statisticSeries {β σ : Type*} (g : β → ℝ≥0∞) (u : β → σ →₀ ℕ) : MvPowerSeries σ ℝ≥0∞ :=
  fun N => ∑' b, {b | u b = N}.indicator g b

theorem coeff_statisticSeries {β σ : Type*} [DecidableEq (σ →₀ ℕ)] (g : β → ℝ≥0∞)
    (u : β → σ →₀ ℕ) (N : σ →₀ ℕ) :
    coeff N (statisticSeries g u) = ∑' b, if u b = N then g b else 0 :=
  tsum_congr fun b => by simp [Set.indicator_apply]

/-- **The series of independent choices**: over finitely many slots, the products of the slot
weights, summed over the choices whose statistics add up to `M`, are the coefficient at `M` of the
product of the slot series. -/
theorem tsum_pi_ite_sum_eq_coeff {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    {β : ι → Type*} (g : ∀ i, β i → ℝ≥0∞) (u : ∀ i, β i → σ →₀ ℕ) (M : σ →₀ ℕ) :
    ∑' f : (∀ i, β i), (if ∑ i, u i (f i) = M then ∏ i, g i (f i) else 0) =
      coeff M (∏ i, statisticSeries (g i) (u i)) := by
  classical
  rw [coeff_prod]
  have h1 : ∀ l : ι →₀ σ →₀ ℕ, ∏ i, coeff (l i) (statisticSeries (g i) (u i)) =
      ∑' f : (∀ i, β i), ∏ i, if u i (f i) = l i then g i (f i) else 0 := fun l => by
    simp_rw [coeff_statisticSeries]
    exact (ENNReal.tsum_pi_prod fun i b => if u i b = l i then g i b else 0).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun f => ?_
  have h2 : ∀ l : ι →₀ σ →₀ ℕ, (∏ i, if u i (f i) = l i then g i (f i) else 0) =
      if l = Finsupp.equivFunOnFinite.symm (fun i => u i (f i)) then ∏ i, g i (f i) else 0 := by
    intro l
    by_cases hl : l = Finsupp.equivFunOnFinite.symm fun i => u i (f i)
    · rw [if_pos hl]
      exact Finset.prod_congr rfl fun i _ => if_pos (by rw [hl]; rfl)
    · rw [if_neg hl]
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hl
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  simp_rw [h2]
  rw [Finset.sum_ite_eq']
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_finsuppAntidiag]
  simp

/-- **One slot carries a value**: over finitely many slots, the products of the slot weights times
the sum of the slot values, summed over the choices whose statistics add up to `M`, are the
coefficient at `M` of the second part of the product of the pairs (series of the slot, series of the
slot weighted with its value). -/
theorem tsum_pi_ite_sum_mul_sum_eq_coeff {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    {β : ι → Type*} (g r : ∀ i, β i → ℝ≥0∞) (u : ∀ i, β i → σ →₀ ℕ) (M : σ →₀ ℕ) :
    ∑' f : (∀ i, β i), (if ∑ i, u i (f i) = M then (∏ i, g i (f i)) * ∑ i, r i (f i) else 0) =
      coeff M (TrivSqZeroExt.snd (∏ i, (TrivSqZeroExt.inl (statisticSeries (g i) (u i)) +
        TrivSqZeroExt.inr (statisticSeries (fun b => g i b * r i b) (u i)) :
          DualNumber (MvPowerSeries σ ℝ≥0∞)))) := by
  classical
  have hsnd : ∀ (s : Finset ι) (x : ι → DualNumber (MvPowerSeries σ ℝ≥0∞)),
      (∏ i ∈ s, x i).fst = ∏ i ∈ s, (x i).fst ∧ (∏ i ∈ s, x i).snd =
        ∑ i ∈ s, ∏ j ∈ s, if j = i then (x j).snd else (x j).fst := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      refine ⟨by rw [Finset.prod_insert ha, Finset.prod_insert ha, TrivSqZeroExt.fst_mul, ih.1], ?_⟩
      rw [Finset.prod_insert ha, DualNumber.snd_mul, ih.1, ih.2, Finset.sum_insert ha,
        Finset.prod_insert ha, if_pos rfl, add_comm, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg _ (Finset.prod_congr rfl fun j hj => ?_))
        (Finset.sum_congr rfl fun i hi => ?_)
      · rw [if_neg (ne_of_mem_of_not_mem hj ha)]
      · rw [Finset.prod_insert ha, if_neg (ne_of_mem_of_not_mem hi ha).symm]
  rw [(hsnd _ _).2, map_sum]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
  have h1 : ∀ i, coeff M (∏ j, if j = i then statisticSeries (fun b => g j b * r j b) (u j)
      else statisticSeries (g j) (u j)) = ∑' f : (∀ i, β i),
        (if ∑ j, u j (f j) = M then (∏ j, g j (f j)) * r i (f i) else 0) := fun i => by
    have h2 : ∀ j, (if j = i then statisticSeries (fun b => g j b * r j b) (u j)
        else statisticSeries (g j) (u j)) =
          statisticSeries (fun b => g j b * if j = i then r j b else 1) (u j) := fun j => by
      split_ifs
      · rfl
      · simp only [mul_one]
    simp_rw [h2]
    rw [← tsum_pi_ite_sum_eq_coeff (fun j b => g j b * if j = i then r j b else 1) u M]
    refine tsum_congr fun f => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun j => r j (f j),
      if_pos (Finset.mem_univ i)]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (h1 i).symm)
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun f => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · rw [Finset.sum_const_zero]

/-! ### Weighted coefficients and totals -/

/-- The coefficients of a power series, each multiplied by a function of the exponent. -/
def weightedSeries {σ : Type*} (f : (σ →₀ ℕ) → ℝ≥0∞) (φ : MvPowerSeries σ ℝ≥0∞) :
    MvPowerSeries σ ℝ≥0∞ := fun N => f N * coeff N φ

theorem coeff_weightedSeries {σ : Type*} (f : (σ →₀ ℕ) → ℝ≥0∞) (φ : MvPowerSeries σ ℝ≥0∞)
    (N : σ →₀ ℕ) : coeff N (weightedSeries f φ) = f N * coeff N φ := rfl

/-- The sum of all coefficients of a power series over `[0, ∞]`. -/
def seriesTotal {σ : Type*} (φ : MvPowerSeries σ ℝ≥0∞) : ℝ≥0∞ := ∑' N, coeff N φ

/-- The total of a product of power series is the product of the totals. -/
theorem seriesTotal_mul {σ : Type*} (φ ψ : MvPowerSeries σ ℝ≥0∞) :
    seriesTotal (φ * ψ) = seriesTotal φ * seriesTotal ψ := by
  classical
  have h1 : ∀ N : σ →₀ ℕ, coeff N (φ * ψ) =
      ∑' x : Finset.antidiagonal N, coeff x.1.1 φ * coeff x.1.2 ψ := fun N => by
    rw [coeff_mul, tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal N)
      fun x => coeff x.1 φ * coeff x.2 ψ]
  simp only [seriesTotal, h1]
  rw [← ENNReal.tsum_sigma' fun x : Σ N : σ →₀ ℕ, Finset.antidiagonal N =>
    coeff x.2.1.1 φ * coeff x.2.1.2 ψ]
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := σ →₀ ℕ)).tsum_eq
    fun y => coeff y.1 φ * coeff y.2 ψ).trans ?_
  rw [ENNReal.tsum_prod (f := fun a b => coeff a φ * coeff b ψ)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- The total of the series of a statistic, weighted with a function of the statistic. -/
theorem seriesTotal_weighted_statisticSeries {β σ : Type*} (f : (σ →₀ ℕ) → ℝ≥0∞) (g : β → ℝ≥0∞)
    (u : β → σ →₀ ℕ) :
    seriesTotal (weightedSeries f (ENNReal.statisticSeries g u)) = ∑' b, f (u b) * g b := by
  classical
  simp only [seriesTotal, coeff_weightedSeries, ENNReal.coeff_statisticSeries,
    ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single (u b) fun N hN => by rw [if_neg (Ne.symm hN), mul_zero], if_pos rfl]

/-- **The total of the series of a statistic**: the sum of all its coefficients is the total weight
`∑' b, g b`. -/
theorem seriesTotal_statisticSeries {β σ : Type*} (g : β → ℝ≥0∞) (u : β → σ →₀ ℕ) :
    seriesTotal (ENNReal.statisticSeries g u) = ∑' b, g b := by
  have h := seriesTotal_weighted_statisticSeries (fun _ => 1) g u
  simpa [seriesTotal, coeff_weightedSeries] using h

end ENNReal
