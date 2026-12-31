/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.StatisticSeries
public import PricedGrammars.Countable.IntegerCounts

/-!
# The counts of a forest of derivations

A finished derivation has an integer count vector, the uses of each production. This module defines
the power series whose coefficient at a count vector is the mass of the derivations from a rule with
these counts, and the product of such series over the roots of a forest of derivations, and splits
both at the production of one root.

## Main definitions

* `CountableSkeleton.countSeries`, `CountableSkeleton.forestSeries` — the count series of a rule and
  of a forest.

## Main results

* `CountableSkeleton.coeff_countSeries_mul` — the coefficients of the count series of a rule times a
  series, split at the root production of the tree from the rule.
* `CountableSkeleton.coeff_forestSeries_single_add` — the same for a forest.

## Modeling decisions

* The masses are those of any row function with values in `[0, ∞]`; it need not be a law.
* The roots of a forest are a finitely supported function, the number of trees from each rule.

## Scope

* The series are formal; nothing is stated about their values at numbers.

## Tags

count vector, forest, power series, derivation
-/

@[expose] public section

noncomputable section

open MvPowerSeries Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open IntegerCounts

/-! ### The series of the counts -/

section Series

variable (Q : ∀ R, G.Production R → ℝ≥0∞)

/-- **The count series of a rule** under a row function: the power series in one variable per
production whose coefficient at a count vector is the mass of the derivations from the rule with
those counts. -/
def countSeries (R : V) : MvPowerSeries (Σ R, G.Production R) ℝ≥0∞ :=
  ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ) Derivation.useVector

/-- **The count series of a forest** with `ρ S` trees from each rule `S`: the product of the count
series of its roots. Its coefficient at a count vector is the mass of the forests with those
counts in all. -/
def forestSeries (ρ : V →₀ ℕ) : MvPowerSeries (Σ R, G.Production R) ℝ≥0∞ :=
  ρ.prod fun S k => countSeries Q S ^ k

theorem forestSeries_zero : forestSeries Q (0 : V →₀ ℕ) = 1 := Finsupp.prod_zero_index

theorem forestSeries_add (ρ ρ' : V →₀ ℕ) :
    forestSeries Q (ρ + ρ') = forestSeries Q ρ * forestSeries Q ρ' := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem forestSeries_single (R : V) (k : ℕ) :
    forestSeries Q (Finsupp.single R k) = countSeries Q R ^ k :=
  Finsupp.prod_single_index (pow_zero _)

/-- The count series split at the root production. -/
theorem coeff_countSeries (R : V) (N : G.IntegerCounts) :
    coeff N (countSeries Q R) =
      ∑' p : G.Production R,
        Q R p * coeff N (monomial (oneUse p) 1 * forestSeries Q (G.mult R p)) := by
  classical
  rw [countSeries, ENNReal.coeff_statisticSeries, tsum_derivation_eq]
  refine tsum_congr fun p => ?_
  have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
      (if (Derivation.node p ((G.childrenEquiv p).symm c)).useVector = N then
        G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) else 0) =
      if oneUse p ≤ N then Q R p * (if ∑ x, (c x).useVector = N - oneUse p then
        ∏ x, G.derivMass Q (c x) else 0) else 0 := by
    intro c
    have hu : (Derivation.node p ((G.childrenEquiv p).symm c)).useVector =
        oneUse p + ∑ x, (c x).useVector := by
      rw [Derivation.useVector_node, Fintype.sum_sigma]
      conv_rhs => rw [← (G.childrenEquiv p).apply_symm_apply c]
      rw [← Finset.sum_coe_sort]
      rfl
    rw [hu, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
    by_cases hle : oneUse p ≤ N
    · rw [if_pos hle, mul_ite, mul_zero]
      refine if_congr ?_ rfl rfl
      rw [eq_tsub_iff_add_eq_of_le hle, add_comm]
    · rw [if_neg hle, if_neg fun h => hle (by rw [← h]; exact le_self_add)]
  simp_rw [hterm]
  rw [coeff_monomial_mul]
  by_cases hle : oneUse p ≤ N
  · simp only [if_pos hle, one_mul]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [ENNReal.tsum_pi_ite_sum_eq_coeff
      (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
      (fun x τ => G.derivMass Q τ) (fun x τ => τ.useVector), Fintype.prod_sigma, forestSeries,
      Finsupp.prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg _ (Finset.prod_coe_sort (G.mult R p).support fun S =>
      countSeries Q S ^ G.mult R p S)
  · simp only [if_neg hle, tsum_zero, mul_zero]

/-- **Exposing the root of one tree**: the coefficient at `N` of the count series of `R` times a
series is the sum, over the productions `p` of `R` used in `N`, of the row value of `p` times the
coefficient at `N`, less one use of `p`, of the count series of the forest of the references of `p`
times the series. -/
theorem coeff_countSeries_mul (R : V) (h : MvPowerSeries (Σ R, G.Production R) ℝ≥0∞)
    (N : G.IntegerCounts) :
    coeff N (countSeries Q R * h) = ∑ p ∈ (N.split R).support,
      Q R p * coeff (N - oneUse p) (forestSeries Q (G.mult R p) * h) := by
  classical
  have h1 : coeff N (countSeries Q R * h) = ∑' p : G.Production R,
      Q R p * coeff N (monomial (oneUse p) 1 * (forestSeries Q (G.mult R p) * h)) := by
    rw [coeff_mul]
    simp_rw [coeff_countSeries, ← mul_assoc, coeff_mul, ← ENNReal.tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun p => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [h1, tsum_eq_sum (s := (N.split R).support) fun p hp => ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_support_split] at hp
    rw [coeff_monomial_mul, if_pos (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hp)),
      one_mul]
  · rw [mem_support_split, not_not] at hp
    rw [coeff_monomial_mul, if_neg fun hle => ?_, mul_zero]
    have := Finsupp.single_le_iff.1 hle
    omega

/-- The count series of a forest with a tree from `R` is that of the tree times that of the
others. -/
theorem forestSeries_single_add (R : V) (ρ : V →₀ ℕ) :
    forestSeries Q (Finsupp.single R 1 + ρ) = countSeries Q R * forestSeries Q ρ := by
  rw [forestSeries_add, forestSeries_single, pow_one]

/-- Exposing the root of one tree of a forest: the coefficient at `N` is the sum, over the
productions `p` of `R` used in `N`, of the row value of `p` times the coefficient at `N`, less one
use of `p`, of the forest in which the tree is replaced by those of the references of `p`. -/
theorem coeff_forestSeries_single_add (R : V) (ρ : V →₀ ℕ) (N : G.IntegerCounts) :
    coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) = ∑ p ∈ (N.split R).support,
      Q R p * coeff (N - oneUse p) (forestSeries Q (G.mult R p + ρ)) := by
  rw [forestSeries_single_add, coeff_countSeries_mul]
  simp only [forestSeries_add]

end Series

end CountableSkeleton

end PricedGrammars
