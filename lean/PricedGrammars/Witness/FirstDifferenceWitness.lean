/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.Combinatorics.SetPartitionCumulants
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.DerivationLaw.Moments.CardinalMomentCumulants
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.CumulantVectorGrammar
import PricedGrammars.DerivationLaw.Moments.FirstDifferencePartitionSource
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.HandOnSafety

/-!
# A nonzero cumulant source at every order from four on

For every `j ≥ 2` a three-rule skeleton `FirstDifferenceWitness.skeleton j` carries a start rule
`0` whose `j + 1` productions each reference one child: production `0` the rule `1`, every other
production the rule `2`. Rules `1` and `2` are terminal with `j + 1` productions charged
`1, 2, …, j + 1`; the start rule's productions are charged `1`. The rows priced at rules `1` and
`2` differ by a multiple of the `j`-th finite difference `p ↦ (−1)^{j−p}·C(j, p)`, which is
orthogonal to every polynomial of degree below `j`: the children's accumulated charges have the
same moments, hence the same cumulants, below order `j`, and different cumulants at order `j`.
So the start rule has equal solved charges through its productions, and by
`Skeleton.partitionSource_charge_of_const_below` its sources of orders `2j` and `2j + 1`
are nonzero (for the odd order the base row is chosen, between two candidates, so that the
cumulants of order `j + 1` differ as well). Every share gap vanishes at the start rule, so these
sources are not of share-gap form. Every order `k ≥ 4` is `2j` or `2j + 1` with `j ≥ 2`.

## Main definitions

* `FirstDifferenceWitness.skeleton j` — the three-rule skeleton.
* `FirstDifferenceWitness.charge j` — its charge.
* `FirstDifferenceWitness.baseRow j t`, `FirstDifferenceWitness.diffRow j` — the row of rule `1`
  (binomial weights skewed by `t`) and the finite-difference direction added at rule `2`.
* `FirstDifferenceWitness.rows j t` — the rows of the skeleton (proper and strictly positive for
  `1 ≤ j` and `0 ≤ t ≤ 1`).

## Main results

* `FirstDifferenceWitness.cumulantSource_every_order` — for every `k ≥ 4` there is a priced grammar
  on a productive skeleton on `Fin n`, with a rule `R` whose solved charges through its productions
  are equal, such that its source `b_k(R)` of order `k` of the accumulated charge is nonzero and no
  production function `g` gives `b_k(R') = Γ̄(R') · Gap^m_{R'}(g R')` at every rule (`Γ̄` the solved
  charge, `Gap^m` the share gap at the shares).

## Modeling decisions

* **Laws are outputs.** The rows are named first and the priced grammar is the one whose charge is
  `FirstDifferenceWitness.charge j` and whose pricing output is those rows
  (`Skeleton.exists_pricedGrammar_charge_output`); its share vector is whatever the chart reads off
  them. The rows are proper, strictly positive and subcritical for `1 ≤ j` and `0 ≤ t ≤ 1` (the
  skeleton is acyclic).
* **Finite differences.** The orthogonality of the finite difference to low powers and its value
  `j!` on the `j`-th power are mathlib's `fwdDiff_iter_pow_eq_zero_of_lt` and
  `fwdDiff_iter_eq_factorial`.
* **Cumulants of finite laws.** The cumulants at the terminal rules are read through
  `Skeleton.cumulantVector_of_forall_mult_eq_zero` and compared with
  `SetPartition.logSum_card_compare`.

## Scope

This module is a witness: a hand-built family of priced grammars showing that a cumulant source
of any order `k ≥ 4` need not be of share-gap form, even at a rule whose solved charges
through its productions are equal; nothing here is a result about every admissible grammar.

* The result is existential: one priced grammar per order, at a charge and share vector the
  construction chooses. It does not say which grammars have nonzero sources, and for the odd
  orders it does not say which of the two candidate base rows is used.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace FirstDifferenceWitness

open PricedGrammars.SetPartition _root_.SetPartition Skeleton
    Skeleton.PricedGrammar

/-- **The three-rule skeleton** `skeleton j`: rule `0` with `j + 1` productions, production `0`
referencing rule `1` and every other production referencing rule `2`; rules `1` and `2` with `j + 1`
terminal productions; zero cost. -/
abbrev skeleton (j : ℕ) : Skeleton (Fin 3) where
  Production _ := Fin (j + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ ((p = 0 ∧ S = 1) ∨ (p ≠ 0 ∧ S = 2)) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge**: `1` on the productions of rule `0`, `p + 1` on production `p` of rules `1` and
`2` of the three-rule skeleton. -/
noncomputable def charge (j : ℕ) : (skeleton j).ProdFun :=
  fun (R : Fin 3) (p : Fin (j + 1)) => if R = 0 then 1 else ((p : ℕ) : ℝ) + 1

/-- **The row of rule `1`**: the binomial weights `C(j, p)/2^j`, with `t/2^{j+2}` moved from
production `0` to production `j`. -/
noncomputable def baseRow (j : ℕ) (t : ℝ) (p : Fin (j + 1)) : ℝ :=
  (4 * (j.choose p : ℝ) +
    t * ((if p = Fin.last j then 1 else 0) - (if p = 0 then 1 else 0))) / 2 ^ (j + 2)

/-- **The finite-difference direction**: `(−1)^{j−p}·C(j, p)/2^{j+1}`. -/
noncomputable def diffRow (j : ℕ) (p : Fin (j + 1)) : ℝ :=
  2 * (-1) ^ (j - (p : ℕ)) * (j.choose p : ℝ) / 2 ^ (j + 2)

/-- **The rows** of the three-rule skeleton: uniform at rule `0`, `baseRow j t` at rule `1`, and
`baseRow j t + diffRow j` at rule `2`. -/
noncomputable def rows (j : ℕ) (t : ℝ) : (skeleton j).ProdFun :=
  fun (R : Fin 3) (p : Fin (j + 1)) =>
    if R = 0 then 1 / ((j : ℝ) + 1) else if R = 1 then baseRow j t p
    else baseRow j t p + diffRow j p

/-- The alternating binomial sum of the powers of `1, …, j + 1` is the `j`-th forward
difference of the power at `1`. -/
lemma sum_alternating_choose_pow (j i : ℕ) :
    ∑ p : Fin (j + 1), (-1 : ℝ) ^ (j - (p : ℕ)) * (j.choose p : ℝ) * (((p : ℕ) : ℝ) + 1) ^ i =
      (fwdDiff 1)^[j] (fun r : ℝ => r ^ i) 1 := by
  rw [fwdDiff_iter_eq_sum_shift, Fin.sum_univ_eq_sum_range
    (fun p : ℕ => (-1 : ℝ) ^ (j - p) * (j.choose p : ℝ) * ((p : ℝ) + 1) ^ i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, add_comm (1 : ℝ)]
  push_cast
  ring

/-- The finite-difference direction is orthogonal to the powers below `j`. -/
lemma sum_diffRow_pow_of_lt {j i : ℕ} (h : i < j) :
    ∑ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ i = 0 := by
  have e := sum_alternating_choose_pow j i
  rw [fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply] at e
  have : ∀ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ i =
      2 / 2 ^ (j + 2) * ((-1 : ℝ) ^ (j - (p : ℕ)) * (j.choose p : ℝ) *
        (((p : ℕ) : ℝ) + 1) ^ i) := fun p => by
    rw [diffRow]
    ring
  rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, e, mul_zero]

/-- The finite-difference direction against the `j`-th power is `2·j!/2^{j+2}`. -/
lemma sum_diffRow_pow_self (j : ℕ) :
    ∑ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ j =
      2 / 2 ^ (j + 2) * (j.factorial : ℝ) := by
  have e := sum_alternating_choose_pow j j
  rw [fwdDiff_iter_eq_factorial, Pi.natCast_apply] at e
  have : ∀ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ j =
      2 / 2 ^ (j + 2) * ((-1 : ℝ) ^ (j - (p : ℕ)) * (j.choose p : ℝ) *
        (((p : ℕ) : ℝ) + 1) ^ j) := fun p => by
    rw [diffRow]
    ring
  rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, e]

/-- The skew of the base row moves the mean by `j/2^{j+2}` per unit of `t`. -/
lemma sum_baseRow_succ_sub (j : ℕ) :
    ∑ p : Fin (j + 1), baseRow j 1 p * (((p : ℕ) : ℝ) + 1) -
      ∑ p : Fin (j + 1), baseRow j 0 p * (((p : ℕ) : ℝ) + 1) = (j : ℝ) / 2 ^ (j + 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [baseRow]
  rw [← Finset.sum_sub_distrib]
  have : ∀ p : Fin (j + 1), baseRow j 1 p * (((p : ℕ) : ℝ) + 1) -
      baseRow j 0 p * (((p : ℕ) : ℝ) + 1) =
        ((if p = Fin.last j then (j : ℝ) + 1 else 0) - (if p = 0 then 1 else 0)) /
          2 ^ (j + 2) := fun p => by
    rw [baseRow, baseRow]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) (by simp [Fin.ext_iff]; omega)
    · rw [h1, Fin.val_last]
      ring
    · rw [h2]
      simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]
  ring

/-- The base row sums to one. -/
lemma sum_baseRow (j : ℕ) (t : ℝ) : ∑ p : Fin (j + 1), baseRow j t p = 1 := by
  have hc : ∑ p : Fin (j + 1), (j.choose p : ℝ) = 2 ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => (j.choose p : ℝ))]
    exact_mod_cast Nat.sum_range_choose j
  simp only [baseRow, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc]
  rw [pow_add]
  field_simp
  ring

/-- The finite-difference direction sums to zero for `1 ≤ j`. -/
lemma sum_diffRow (j : ℕ) (hj : 1 ≤ j) : ∑ p : Fin (j + 1), diffRow j p = 0 := by
  have h := sum_diffRow_pow_of_lt (j := j) (i := 0) (by omega)
  simpa using h

/-- The base row is strictly positive for `0 ≤ t ≤ 1`. -/
lemma baseRow_pos (j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Fin (j + 1)) :
    0 < baseRow j t p := by
  have hc : (1 : ℝ) ≤ j.choose p := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp p.isLt)
  rw [baseRow]
  refine div_pos ?_ (by positivity)
  split_ifs <;> nlinarith

/-- The row of rule `2` is strictly positive for `0 ≤ t ≤ 1`. -/
lemma baseRow_add_diffRow_pos (j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Fin (j + 1)) :
    0 < baseRow j t p + diffRow j p := by
  have hc : (1 : ℝ) ≤ j.choose p := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp p.isLt)
  rw [baseRow, diffRow, ← add_div]
  refine div_pos ?_ (by positivity)
  rcases neg_one_pow_eq_or ℝ (j - (p : ℕ)) with h | h <;> rw [h] <;> split_ifs <;> nlinarith

/-- The three-rule skeleton is productive: rules `1` and `2` are terminal and rule `0` references
them. -/
theorem skeleton_productive (j : ℕ) : (skeleton j).Productive := by
  have hterm : ∀ R : Fin 3, R ≠ 0 → (skeleton j).IsProductive R := fun R hR =>
    IsProductive.step (0 : Fin (j + 1)) fun S hS => by simp [hR] at hS
  intro R
  by_cases hR : R = 0
  · subst hR
    refine IsProductive.step (0 : Fin (j + 1)) fun S hS => hterm S ?_
    rintro rfl
    simp at hS
  · exact hterm R hR

/-- The rows of the three-rule skeleton are proper, strictly positive and subcritical for `1 ≤ j`
and `0 ≤ t ≤ 1`. -/
theorem rows_isProperLaw_isPositiveLaw_isSubcriticalLaw (j : ℕ) (hj : 1 ≤ j) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (skeleton j).IsProperLaw (rows j t) ∧ (skeleton j).IsPositiveLaw (rows j t) ∧
      (skeleton j).IsSubcriticalLaw (rows j t) := by
  have hpos : (skeleton j).IsPositiveLaw (rows j t) := by
    intro R p
    simp only [rows]
    split_ifs
    · positivity
    · exact baseRow_pos j ht0 ht1 p
    · exact baseRow_add_diffRow_pos j ht0 ht1 p
  refine ⟨⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos, ?_⟩
  · simp only [rows]
    split_ifs
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · exact sum_baseRow j t
    · rw [Finset.sum_add_distrib, sum_baseRow, sum_diffRow j hj, add_zero]
  · refine isSubcriticalLaw_of_rankDecreasing (fun R p => (hpos R p).le)
      (rank := fun R => if R = 0 then 1 else 0) fun R p S hS => ?_
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hS
    obtain ⟨rfl, h⟩ := hS
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- **One of two base rows serves the odd orders**, for `j ≥ 2`. At one of `t = 0`, `t = 1`, the
cumulants of order `j + 1` of the rows `baseRow j t + diffRow j` and `baseRow j t` on the charges
`1, …, j + 1` differ. -/
theorem exists_skew (j : ℕ) (hj : 2 ≤ j) :
    ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
      SetPartition.logSum (fun B : Finset (Fin (j + 1)) => ∑ p : Fin (j + 1),
          (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ ≠
        SetPartition.logSum (fun B : Finset (Fin (j + 1)) => ∑ p : Fin (j + 1),
          baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ := by
  have key : ∀ t : ℝ,
      SetPartition.logSum (fun B : Finset (Fin (j + 1)) => ∑ p : Fin (j + 1),
          (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ -
        SetPartition.logSum (fun B : Finset (Fin (j + 1)) => ∑ p : Fin (j + 1),
          baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ =
      ∑ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ (j + 1) -
        ((j : ℝ) + 1) * (∑ p : Fin (j + 1), baseRow j t p * (((p : ℕ) : ℝ) + 1)) *
          (2 / 2 ^ (j + 2) * (j.factorial : ℝ)) := by
    intro t
    have hsplit : ∀ n : ℕ, ∑ p : Fin (j + 1),
        (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ n =
        ∑ p : Fin (j + 1), baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ n +
          ∑ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ n := fun n => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    obtain ⟨-, -, h3⟩ := logSum_card_compare
      (fun n => ∑ p : Fin (j + 1), (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ n)
      (fun n => ∑ p : Fin (j + 1), baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ n)
      (by simp [Finset.sum_add_distrib, sum_baseRow, sum_diffRow j (by omega)])
      (by simp [sum_baseRow]) hj
      (fun i hi => by rw [hsplit, sum_diffRow_pow_of_lt hi, add_zero])
    rw [h3, hsplit, hsplit, hsplit, sum_diffRow_pow_self, sum_diffRow_pow_of_lt (by omega : 1 < j)]
    simp only [pow_one, add_zero]
    ring
  by_contra hcon
  push Not at hcon
  have h0 := key 0
  have h1 := key 1
  rw [hcon 0 (Or.inl rfl), sub_self] at h0
  rw [hcon 1 (Or.inr rfl), sub_self] at h1
  have hd := sum_baseRow_succ_sub j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hp : (0 : ℝ) < 2 ^ (j + 2) := by positivity
  have : ((j : ℝ) + 1) * ((j : ℝ) / 2 ^ (j + 2)) * (2 / 2 ^ (j + 2) * (j.factorial : ℝ)) = 0 := by
    rw [← hd]
    linear_combination h1 - h0
  have hne : ((j : ℝ) + 1) * ((j : ℝ) / 2 ^ (j + 2)) * (2 / 2 ^ (j + 2) * (j.factorial : ℝ)) ≠ 0 :=
    by positivity
  exact hne this

/-- **A nonzero source at every order from four on, not of share-gap form.** For every `k ≥ 4` some
priced grammar on a productive skeleton on `Fin n` has a rule `R` whose solved charges through its
productions are equal and whose source `b_k(R)` of the accumulated charge is nonzero; at that priced
grammar no production function `g` gives `b_k(R') = Γ̄(R') · Gap^m_{R'}(g R')` at every rule `R'`;
here `Γ̄` is the solved charge and `Gap^m` the share gap at the shares. -/
theorem cumulantSource_every_order :
    ∀ k : ℕ, 4 ≤ k → ∃ (n : ℕ) (G : Skeleton (Fin n)) (P : G.PricedGrammar) (R : Fin n),
      G.Productive ∧
      (∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) ∧
      P.partitionSource P.charge k R ≠ 0 ∧
      ¬ ∃ g : G.ProdFun, ∀ R' : Fin n, P.partitionSource P.charge k R' =
        P.solvedCharge R' * G.shareGap P.charge P.shares P.solvedCharge R' (g R') := by
  intro k hk
  obtain ⟨j, hj, hkj⟩ : ∃ j, 2 ≤ j ∧ (k = 2 * j ∨ k = 2 * j + 1) :=
    ⟨k / 2, by omega, by omega⟩
  obtain ⟨t, ht, hodd⟩ := exists_skew j hj
  have ht0 : 0 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have ht1 : t ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨hprop, hposl, hsub⟩ :=
    rows_isProperLaw_isPositiveLaw_isSubcriticalLaw j (by omega) ht0 ht1
  have hγ : (skeleton j).IsPositiveCharge (charge j) := by
    intro R p
    simp only [charge]
    split_ifs <;> positivity
  obtain ⟨P, hPc, hPo⟩ :=
    exists_pricedGrammar_charge_output (skeleton_productive j) hγ hprop hposl hsub
  have hQ := P.output_isProperLaw
  have hsubP := P.isSubcriticalLaw_output
  -- cumulants of the terminal rules
  have hcum : ∀ (S : Fin 3), S ≠ 0 → ∀ i : ℕ, P.cumulantVector P.charge i S =
      SetPartition.logSum (fun B : Finset (Fin i) => ∑ p : Fin (j + 1),
        rows j t S p * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ := by
    intro S hS i
    rw [cumulantVector_eq, cumulantVector_of_forall_mult_eq_zero hQ hsubP _
      (fun p T => by simp [hS])]
    simp only [hPo, hPc, charge, if_neg hS]
  have hcum1 : ∀ i : ℕ, P.cumulantVector P.charge i 1 =
      SetPartition.logSum (fun B : Finset (Fin i) => ∑ p : Fin (j + 1),
        baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ := fun i => by
    rw [hcum 1 (by decide)]
    simp [rows]
  have hcum2 : ∀ i : ℕ, P.cumulantVector P.charge i 2 =
      SetPartition.logSum (fun B : Finset (Fin i) => ∑ p : Fin (j + 1),
        (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ B.card) Finset.univ := fun i => by
    rw [hcum 2 (by decide)]
    simp [rows]
  have hsplit : ∀ n : ℕ, ∑ p : Fin (j + 1),
      (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ n =
      ∑ p : Fin (j + 1), baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ n +
        ∑ p : Fin (j + 1), diffRow j p * (((p : ℕ) : ℝ) + 1) ^ n := fun n => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  obtain ⟨hbelow, hdiff, -⟩ := logSum_card_compare
    (fun n => ∑ p : Fin (j + 1), (baseRow j t p + diffRow j p) * (((p : ℕ) : ℝ) + 1) ^ n)
    (fun n => ∑ p : Fin (j + 1), baseRow j t p * (((p : ℕ) : ℝ) + 1) ^ n)
    (by simp [Finset.sum_add_distrib, sum_baseRow, sum_diffRow j (by omega)])
    (by simp [sum_baseRow]) hj
    (fun i hi => by rw [hsplit, sum_diffRow_pow_of_lt hi, add_zero])
  rw [hsplit, sum_diffRow_pow_self] at hdiff
  -- the offspring aggregates of rule `0`
  have hbrood : ∀ (i : ℕ) (p : Fin (j + 1)), P.offspringAggregate P.charge i 0 p =
      if p = 0 then P.cumulantVector P.charge i 1 else P.cumulantVector P.charge i 2 := by
    intro i p
    rw [offspringAggregate_eq, offspringAggregate_apply, Fin.sum_univ_three]
    by_cases hp : p = 0
    · simp [hp]
    · simp [hp]
  -- equal solved charges through its productions at rule `0`
  have hEC : ∀ S : Fin 3, P.solvedCharge S = P.cumulantVector P.charge 1 S := fun S => by
    rw [cumulantVector_eq, cumulantVector_one, ← P.statMean_charge_eq_solvedCharge]
    rfl
  have hmean : P.solvedCharge 1 = P.solvedCharge 2 := by
    rw [hEC, hEC, hcum1, hcum2, hbelow 1 (by omega)]
  have hpe : ∀ p : Fin (j + 1), P.prodSolvedCharge 0 p = 1 + P.solvedCharge 1 := by
    intro p
    simp only [PricedGrammar.prodSolvedCharge, prodChargeFun_apply, Fin.sum_univ_three,
      hPc, charge]
    by_cases hp : p = 0
    · simp [hp]
    · simp [hp, hmean]
  have hw : ∀ p q : (skeleton j).Production 0,
      P.prodSolvedCharge 0 p = P.prodSolvedCharge 0 q := fun p q => by rw [hpe, hpe]
  have hb : ∀ i : ℕ, 2 ≤ i → i < j → ∀ p q : (skeleton j).Production 0,
      P.offspringAggregate P.charge i 0 p = P.offspringAggregate P.charge i 0 q := by
    intro i _ hi p q
    have hall : ∀ p : Fin (j + 1),
        P.offspringAggregate P.charge i 0 p = P.cumulantVector P.charge i 1 := fun p => by
      rw [hbrood]
      split_ifs
      · rfl
      · rw [hcum2, hcum1, hbelow i hi]
    rw [hall p, hall q]
  obtain ⟨h2j, h2j1, hne2j⟩ := partitionSource_charge_of_const_below (skeleton j) P 0 hj hw hb
  have hgap := P.shareGap_eq_zero_of_prodSolvedCharge_const 0 hw
  have hjd : P.cumulantVector P.charge j 1 ≠ P.cumulantVector P.charge j 2 := by
    rw [hcum1, hcum2]
    intro h
    rw [h, sub_self] at hdiff
    have : (0 : ℝ) < 2 / 2 ^ (j + 2) * (j.factorial : ℝ) := by
      have := Nat.factorial_pos j
      positivity
    linarith
  have hk0 : P.partitionSource P.charge k 0 ≠ 0 := by
    rcases hkj with rfl | rfl
    · refine hne2j ⟨0, ⟨1, by omega⟩, ?_⟩
      rw [hbrood, hbrood, if_pos rfl, if_neg (by simp [Fin.ext_iff])]
      exact hjd
    · rw [h2j1]
      have hfun : ∀ i : ℕ, P.offspringAggregate P.charge i 0 = fun p : Fin (j + 1) =>
          if p = 0 then P.cumulantVector P.charge i 1 else P.cumulantVector P.charge i 2 :=
        fun i => funext fun p => hbrood i p
      have hcov : ∀ a b c d : ℝ, (skeleton j).pricedCov P.output 0
          (fun p : Fin (j + 1) => if p = 0 then a else b)
          (fun p : Fin (j + 1) => if p = 0 then c else d) =
            (j : ℝ) / ((j : ℝ) + 1) ^ 2 * ((a - b) * (c - d)) := by
        intro a b c d
        simp only [pricedCov, pricedAvg, hPo, rows, if_true, Fin.sum_univ_succ,
          Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
        ring
      rw [hfun j, hfun (j + 1), hcov]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (mul_ne_zero (by positivity) (mul_ne_zero (sub_ne_zero.mpr hjd) ?_))
      rw [sub_ne_zero, hcum1, hcum2]
      exact fun h => hodd h.symm
  refine ⟨3, skeleton j, P, 0, skeleton_productive j, hw, hk0, fun ⟨g, hg⟩ => ?_⟩
  have h := hg 0
  rw [hgap, mul_zero] at h
  exact hk0 h

end FirstDifferenceWitness

end PricedGrammars
