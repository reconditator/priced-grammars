/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.DualNumber
public import PricedGrammars.Countable.ForestCounts
import PricedGrammars.Classical.Data.FinsuppList
import PricedGrammars.Countable.ForestCountSolution

/-!
# Node sums over the forests with given counts

Over the forests of derivations with given roots and given production counts this module adds up a
node sum over all trees, each forest times its mass. The totals are the coefficients of a power
series that obeys the product rule over the roots and splits at the root of one tree. For the charge
of the subtree at each visit to a rule `S`, and a row function with finite values, the total is at
most the visits to `S` times the least solution of the count system at `S`, times the mass of the
forests.

## Main definitions

* `CountableSkeleton.nodeSumSeries` — the series of the node sums of the forests with given roots.

## Main results

* `CountableSkeleton.nodeSumSeries_add` — the product rule over the roots.
* `CountableSkeleton.coeff_nodeSumSeries_single_add` — exposing the root of one tree.
* `CountableSkeleton.coeff_nodeSumSeries_subtreeCharge_le` — for a row function with finite values,
  the average subtree charge over the forests with given counts is at most the least solution of the
  count system.

## Modeling decisions

* A series is paired with the series of its node sums as a dual number, whose multiplication is the
  product rule.
* The masses are those of any row function; it need not be a law. The bound of the subtree charges
  asks that its values are finite.

## Scope

* Only the inequality is proved for the subtree charges.
* The counts are integers and finitely many.

## Tags

forest, node sum, power series, count system, subtree charge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset MvPowerSeries
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

open IntegerCounts

open ENNReal (weightedSeries coeff_weightedSeries)

variable {V : Type*} {G : CountableSkeleton V}

section Series

variable (Q : ∀ R, G.Production R → ℝ≥0∞) (r : ∀ R, G.Derivation R → ℝ≥0∞)

/-- The count series of a rule, paired with the series of the masses times the node sum of `r`. -/
def countSeriesPair (R : V) : DualNumber (MvPowerSeries (Σ R, G.Production R) ℝ≥0∞) :=
  TrivSqZeroExt.inl (countSeries Q R) + TrivSqZeroExt.inr (ENNReal.statisticSeries
    (fun τ : G.Derivation R => G.derivMass Q τ * τ.nodeSum r) Derivation.useVector)

/-- The count series of a forest, paired with the series of its node sums. -/
def forestSeriesPair (ρ : V →₀ ℕ) : DualNumber (MvPowerSeries (Σ R, G.Production R) ℝ≥0∞) :=
  ρ.prod fun S k => countSeriesPair Q r S ^ k

/-- **The node-sum series of a forest** with `ρ S` trees from each rule `S`: its coefficient at a
count vector is the node sum of `r` over all trees, summed over the forests with those counts
against their masses. -/
def nodeSumSeries (ρ : V →₀ ℕ) : MvPowerSeries (Σ R, G.Production R) ℝ≥0∞ :=
  (forestSeriesPair Q r ρ).snd

theorem fst_forestSeriesPair (ρ : V →₀ ℕ) : (forestSeriesPair Q r ρ).fst = forestSeries Q ρ := by
  have h := map_finsuppProd (TrivSqZeroExt.fstHom ℝ≥0∞ (MvPowerSeries (Σ R, G.Production R) ℝ≥0∞)
    (MvPowerSeries (Σ R, G.Production R) ℝ≥0∞)) ρ fun S k => countSeriesPair Q r S ^ k
  simp only [map_pow] at h
  refine h.trans (Finsupp.prod_congr fun S _ => congrArg (· ^ ρ S) ?_)
  exact (TrivSqZeroExt.fst_add _ _).trans
    ((congrArg₂ (· + ·) (TrivSqZeroExt.fst_inl _ _) (TrivSqZeroExt.fst_inr _ _)).trans (add_zero _))

theorem nodeSumSeries_zero : nodeSumSeries Q r (0 : V →₀ ℕ) = 0 := by
  rw [nodeSumSeries, forestSeriesPair, Finsupp.prod_zero_index, TrivSqZeroExt.snd_one]

/-- **The product rule over the roots for node sums**: the node-sum series of the forest with roots
`ρ + ρ'` is the count series of the forest with roots `ρ` times the node-sum series of that with
roots `ρ'`, plus the node-sum series of that with roots `ρ` times the count series of that with
roots `ρ'`. -/
theorem nodeSumSeries_add (ρ ρ' : V →₀ ℕ) :
    nodeSumSeries Q r (ρ + ρ') =
      forestSeries Q ρ * nodeSumSeries Q r ρ' + nodeSumSeries Q r ρ * forestSeries Q ρ' := by
  classical
  have h : forestSeriesPair Q r (ρ + ρ') = forestSeriesPair Q r ρ * forestSeriesPair Q r ρ' :=
    Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  rw [nodeSumSeries, h, DualNumber.snd_mul, fst_forestSeriesPair, fst_forestSeriesPair]
  rfl

theorem nodeSumSeries_single (R : V) : nodeSumSeries Q r (Finsupp.single R 1) =
    ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ * τ.nodeSum r)
      Derivation.useVector := by
  have h : forestSeriesPair Q r (Finsupp.single R 1) = countSeriesPair Q r R :=
    (Finsupp.prod_single_index (h := fun S k => countSeriesPair Q r S ^ k) (pow_zero _)).trans
      (pow_one _)
  rw [nodeSumSeries, h, countSeriesPair, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add]

/-- The node-sum series of one tree split at the root production. -/
theorem coeff_nodeSumSeries_single (R : V) (N : G.IntegerCounts) :
    coeff N (nodeSumSeries Q r (Finsupp.single R 1)) =
      coeff N (ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ * r R τ)
        Derivation.useVector) + ∑' p : G.Production R,
        Q R p * coeff N (monomial (oneUse p) 1 * nodeSumSeries Q r (G.mult R p)) := by
  classical
  rw [nodeSumSeries_single, ENNReal.coeff_statisticSeries, ENNReal.coeff_statisticSeries]
  have hsplit : ∀ τ : G.Derivation R,
      (if τ.useVector = N then G.derivMass Q τ * τ.nodeSum r else 0) =
      (if τ.useVector = N then G.derivMass Q τ * r R τ else 0) +
        if τ.useVector = N then G.derivMass Q τ * (match τ with
          | .node p ch => ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeSum r) else 0 := by
    rintro ⟨p, ch⟩
    split_ifs
    · rw [Derivation.nodeSum_node', mul_add]
    · rw [add_zero]
  rw [tsum_congr hsplit, ENNReal.tsum_add]
  congr 1
  rw [tsum_derivation_eq]
  refine tsum_congr fun p => ?_
  have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
      (if (Derivation.node p ((G.childrenEquiv p).symm c)).useVector = N then
        G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
          ∑ S ∈ (G.mult R p).support, ∑ i, ((G.childrenEquiv p).symm c S i).nodeSum r else 0) =
      if oneUse p ≤ N then Q R p * (if ∑ x, (c x).useVector = N - oneUse p then
        (∏ x, G.derivMass Q (c x)) * ∑ x, (c x).nodeSum r else 0) else 0 := by
    intro c
    have hu : (Derivation.node p ((G.childrenEquiv p).symm c)).useVector =
        oneUse p + ∑ x, (c x).useVector := by
      rw [Derivation.useVector_node, Fintype.sum_sigma]
      conv_rhs => rw [← (G.childrenEquiv p).apply_symm_apply c]
      rw [← Finset.sum_coe_sort]
      rfl
    have hr : ∑ S ∈ (G.mult R p).support, ∑ i, ((G.childrenEquiv p).symm c S i).nodeSum r =
        ∑ x, (c x).nodeSum r := by
      rw [Fintype.sum_sigma]
      conv_rhs => rw [← (G.childrenEquiv p).apply_symm_apply c]
      rw [← Finset.sum_coe_sort]
      rfl
    rw [hu, hr, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
    by_cases hle : oneUse p ≤ N
    · rw [if_pos hle, mul_ite, mul_zero, mul_assoc]
      refine if_congr ?_ rfl rfl
      rw [eq_tsub_iff_add_eq_of_le hle, add_comm]
    · rw [if_neg hle, if_neg fun h => hle (by rw [← h]; exact le_self_add)]
  refine (tsum_congr hterm).trans ?_
  rw [coeff_monomial_mul]
  by_cases hle : oneUse p ≤ N
  · simp only [if_pos hle, one_mul]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [ENNReal.tsum_pi_ite_sum_mul_sum_eq_coeff
      (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
      (fun x τ => G.derivMass Q τ) (fun x τ => τ.nodeSum r) (fun x τ => τ.useVector),
      Fintype.prod_sigma, nodeSumSeries, forestSeriesPair, Finsupp.prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (fun x : DualNumber (MvPowerSeries (Σ R, G.Production R) ℝ≥0∞) =>
      coeff (N - oneUse p) x.snd) (Finset.prod_coe_sort (G.mult R p).support fun S =>
        countSeriesPair Q r S ^ G.mult R p S)
  · simp only [if_neg hle, tsum_zero, mul_zero]

/-- **Exposing the root of one tree** in the node-sum series of a forest: the value of `r` at the
root, summed against the masses, and for each production `p` of `R` used in `N` its row value times
the node sums of the forest that is left, at the counts `N` less one use of `p`. -/
theorem coeff_nodeSumSeries_single_add (R : V) (ρ : V →₀ ℕ) (N : G.IntegerCounts) :
    coeff N (nodeSumSeries Q r (Finsupp.single R 1 + ρ)) =
      coeff N (ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ * r R τ)
        Derivation.useVector * forestSeries Q ρ) + ∑ p ∈ (N.split R).support,
        Q R p * coeff (N - oneUse p) (nodeSumSeries Q r (G.mult R p + ρ)) := by
  classical
  have h1 : coeff N (nodeSumSeries Q r (Finsupp.single R 1) * forestSeries Q ρ) =
      coeff N (ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ * r R τ)
        Derivation.useVector * forestSeries Q ρ) + ∑' p : G.Production R,
      Q R p * coeff N (monomial (oneUse p) 1 * (nodeSumSeries Q r (G.mult R p) *
        forestSeries Q ρ)) := by
    rw [coeff_mul, coeff_mul]
    simp_rw [coeff_nodeSumSeries_single, ← mul_assoc, coeff_mul, add_mul,
      ← ENNReal.tsum_mul_right]
    rw [Finset.sum_add_distrib, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    congr 1
    refine tsum_congr fun p => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [nodeSumSeries_add, forestSeries_single, pow_one, map_add, coeff_countSeries_mul, h1,
    tsum_eq_sum (s := (N.split R).support) fun p hp => ?_, add_left_comm, ← Finset.sum_add_distrib]
  · refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    rw [mem_support_split] at hp
    rw [coeff_monomial_mul, if_pos (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hp)),
      one_mul, ← mul_add, ← map_add, ← nodeSumSeries_add]
  · rw [mem_support_split, not_not] at hp
    rw [coeff_monomial_mul, if_neg fun hle => ?_, mul_zero]
    have := Finsupp.single_le_iff.1 hle
    omega

variable {Q} (hQ : ∀ R p, Q R p ≠ ⊤) (γ : ∀ R, G.Production R → ℝ≥0)
include hQ

open Classical in
/-- **The average subtree charge over the forests with given counts is at most the solution**: for a
row function with finite values, over the forests with roots `ρ` and counts `N`, the charge of the
subtree summed over the visits to `S` is on average at most the visits to `S` in `N` times the least
solution at `S` of the count system of `N`. -/
theorem coeff_nodeSumSeries_subtreeCharge_le (N : G.IntegerCounts) (ρ : V →₀ ℕ) (S : V) :
    coeff N (nodeSumSeries Q (fun T σ => if T = S then σ.accumulatedCharge γ else 0) ρ) ≤
      N.visits S * (G.countSystemSolution γ N.toCounts S * coeff N (forestSeries Q ρ)) := by
  induction hn : N.degree using Nat.strong_induction_on generalizing N ρ with
  | _ n ih =>
    by_cases hρ : ρ = 0
    · subst hρ
      rw [nodeSumSeries_zero, map_zero]
      exact zero_le
    · obtain ⟨R, ρ', rfl⟩ := Finsupp.exists_eq_single_add hρ
      rw [coeff_nodeSumSeries_single_add]
      set c := G.countSystemSolution γ N.toCounts S *
        coeff N (forestSeries Q (Finsupp.single R 1 + ρ')) with hc
      have hstep : ∀ k : ℕ, (∀ p, N ⟨R, p⟩ ≠ 0 → (N - oneUse p).visits S = k) →
          ∑ p ∈ (N.split R).support, Q R p * coeff (N - oneUse p) (nodeSumSeries Q
            (fun T σ => if T = S then σ.accumulatedCharge γ else 0) (G.mult R p + ρ')) ≤
            k * c := fun k hk => by
        refine le_trans (Finset.sum_le_sum fun p hp => mul_le_mul_right
          (ih _ (hn ▸ degree_sub_single_lt (mem_support_split.1 hp)) _ _ rfl) _) ?_
        rw [hc]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right
          (sum_mul_countSystemSolution_mul_coeff_le Q γ N R ρ' S) (k : ℝ≥0∞))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by
          rw [hk p (mem_support_split.1 hp), mul_left_comm]
      have hvis : ∀ p, N ⟨R, p⟩ ≠ 0 →
          N.visits S = (N - oneUse p).visits S + visits (oneUse p) S := fun p hp => by
        rw [← visits_add, sub_single_add_single hp]
      by_cases hRS : R = S
      · subst hRS
        have hown : ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ *
            (if R = R then τ.accumulatedCharge γ else 0)) Derivation.useVector =
            weightedSeries (IntegerCounts.charge γ) (countSeries Q R) := by
          ext M
          rw [coeff_weightedSeries, countSeries, ENNReal.coeff_statisticSeries,
            ENNReal.coeff_statisticSeries, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun τ => ?_
          rw [if_pos rfl]
          split_ifs with h
          · rw [← h, Derivation.charge_useVector, mul_comm]
          · rw [mul_zero]
        rw [hown, coeff_weighted_charge_countSeries_mul γ hQ, ← hc]
        by_cases hz : N.visits R = 0
        · have hc0 : c = 0 := by
            by_contra hne
            exact (conservesRoots_and_isAnchored_of_coeff_ne_zero Q N _
              (right_ne_zero_of_mul hne)).1.visits_ne_zero hz
          have := hstep 0 fun p hp => by have := hvis p hp; omega
          rw [hc0] at this ⊢
          simpa using this
        · refine (add_le_add le_rfl (hstep (N.visits R - 1) fun p hp => ?_)).trans (le_of_eq ?_)
          · have := hvis p hp
            rw [visits_single_self] at this
            omega
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
            rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
            push_cast
            ring
      · have hown : ENNReal.statisticSeries (fun τ : G.Derivation R => G.derivMass Q τ *
            (if R = S then τ.accumulatedCharge γ else 0)) Derivation.useVector = 0 := by
          ext M
          rw [ENNReal.coeff_statisticSeries, map_zero]
          exact ENNReal.tsum_eq_zero.2 fun τ => by rw [if_neg hRS, mul_zero, ite_self]
        rw [hown, zero_mul, map_zero, zero_add]
        refine hstep _ fun p hp => ?_
        have := hvis p hp
        rw [visits_single_of_ne (Ne.symm hRS)] at this
        omega

end Series

end CountableSkeleton

end PricedGrammars
