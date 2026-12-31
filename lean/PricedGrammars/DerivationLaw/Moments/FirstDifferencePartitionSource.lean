/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SetPartitionCumulants
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.Classical.Combinatorics.SmallSetPartitions
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
import PricedGrammars.DerivationLaw.Moments.RowVariance

/-!
# The partition sources at the first order where the offspring aggregates vary

The partition source of order `k` at a rule `R` sums, over the set partitions of `k` points into at
least two blocks, the row joint cumulants of the block quantities (`y` on a singleton, `U_i` on a
block of size `i ≥ 2`). Suppose the row sums to one at `R`, `y` is constant on the productions of
`R`, and so is `U_i` for every `2 ≤ i < j`, where `j ≥ 2`. A joint cumulant of order at least two
with a constant member vanishes, so only the set partitions all of whose blocks have at least `j`
points survive. Below order `2j` there is none; at order `2j` they are the `½·C(2j, j)` splittings
into two halves, and at order `2j + 1` the `C(2j + 1, j)` splittings into `j` and `j + 1` points. So
`b_k = 0` for `2 ≤ k < 2j`, `b_{2j} = ½·C(2j, j)·Var_R(U_j)` and
`b_{2j+1} = C(2j + 1, j)·Cov_R(U_j, U_{j+1})`.

## Main results

* `Skeleton.partitionSourceOf_of_const_below` — the universal form, at every row summing to
  one at `R` and every family of block quantities as above.
* `Skeleton.partitionSource_charge_of_const_below` — the reading of the universal form
  `Skeleton.partitionSourceOf_of_const_below` at a priced grammar: at a rule whose solved charges
  through its productions are equal and whose offspring aggregates of orders `2 ≤ i < j` are
  constant (`j ≥ 2`), the sources of the accumulated charge of orders `2j` and `2j + 1` are the
  variance and covariance above, and `b_{2j} ≠ 0` as soon as the offspring aggregate of order `j`
  takes two values.
* `Skeleton.partitionSourceOf_of_const_below_of_isProperLaw` — the universal form at proper rows on
  a skeleton.

## Modeling decisions

* **Block quantities as arguments.** The universal form is stated for the algebraic
  `partitionSourceOf` at arbitrary `y` and `U`; nothing is assumed of the skeleton there, and the
  rule may have any number of productions with any references.
* **The accumulated charge.** At a priced grammar the singleton quantity of the accumulated charge
  is the solved charge through the production (`PricedGrammar.condStat_charge_eq_prodSolvedCharge`),
  and the block quantity of size `i` is the offspring aggregate `PricedGrammar.offspringAggregate`
  of order `i`; equal solved charges through the productions is the constancy of `y`.

## Scope

* Only the first two orders at and after `2j` are computed; the sources of order `2j + 2` and
  beyond are not addressed.
* The nonvanishing clause at a priced grammar is for order `2j` only; nothing is said about whether
  the covariance at order `2j + 1` vanishes, and no condition for its sign is given.

## Tags

cumulant, partition source, set partition, offspring aggregate
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open SetPartition

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A constant block kills a partition term.** At a row summing to one at `R`, the term of a
set partition with at least two blocks vanishes when one of its blocks reads a block quantity that
is constant on the productions of `R`. -/
theorem logSum_blockMoment_eq_zero_of_const (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V)
    {k : ℕ} (hQ : ∑ p, Q R p = (1 : ℝ)) {P : Finset (Finset (Fin k))} (hcard : 2 ≤ P.card)
    {B : Finset (Fin k)} (hB : B ∈ P)
    (hc : ∀ p q : G.Production R, G.blockQuantity y U B.card R p = G.blockQuantity y U B.card R q) :
    SetPartition.logSum (fun D : Finset (Finset (Fin k)) =>
      G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) P = 0 := by
  set m : Finset (Finset (Fin k)) → ℝ := fun D =>
    G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p with hm
  set c := G.pricedAvg Q R (G.blockQuantity y U B.card R) with hcdef
  have hyc : ∀ p, G.blockQuantity y U B.card R p = c := fun p => by
    rw [hcdef, show G.blockQuantity y U B.card R = fun _ => G.blockQuantity y U B.card R p from
      funext fun q => hc q p, pricedAvg_const G Q R hQ]
  have hm0 : m ∅ = 1 := by
    simp only [hm, Finset.prod_empty]
    exact pricedAvg_const G Q R hQ 1
  have hT : (P.erase B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hB]
    omega
  rw [← Finset.insert_erase hB]
  refine SetPartition.logSum_insert_eq_zero_of_const m (Finset.notMem_erase _ _) hT c fun E hE => ?_
  have hBE : B ∉ E := fun h => Finset.notMem_erase B P (hE h)
  have hwe : SetPartition.withEmpty m E = m E := by
    by_cases h : E = ∅
    · rw [h, SetPartition.withEmpty_empty, hm0]
    · exact if_neg h
  rw [hwe, hm]
  simp only [Finset.prod_insert hBE, hyc]
  exact pricedAvg_const_mul G Q R c _

/-- The term of a splitting into a block and its complement is the row covariance of their block
quantities. -/
lemma logSum_blockMoment_pair (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) {k : ℕ}
    {A : Finset (Fin k)} (hne : A ≠ Finset.univ \ A) :
    SetPartition.logSum (fun D : Finset (Finset (Fin k)) =>
      G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) {A, Finset.univ \ A} =
      G.pricedCov Q R (G.blockQuantity y U A.card R)
        (G.blockQuantity y U (Finset.univ \ A).card R) := by
  rw [SetPartition.logSum_pair _ hne]
  simp only [Finset.prod_pair hne, Finset.prod_singleton]
  rfl

/-- **The partition sources at the first order where the block quantities vary.** At a row
summing to one at `R`, with `y` constant on the productions of `R` and `U_i` constant there for
every `2 ≤ i < j` (`j ≥ 2`): `b_k = 0` for `2 ≤ k < 2j`,
`b_{2j} = ½·C(2j, j)·Var_R(U_j)` and `b_{2j+1} = C(2j + 1, j)·Cov_R(U_j, U_{j+1})`.

Kept, though the proof does not read it: `2 ≤ k`. The sources start at order two: a partition into
two blocks or more needs two elements. -/
theorem partitionSourceOf_of_const_below (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) {j : ℕ}
    (hj : 2 ≤ j) (hQ : ∑ p, Q R p = (1 : ℝ)) (hy : ∀ p q : G.Production R, y R p = y R q)
    (hU : ∀ i : ℕ, 2 ≤ i → i < j → ∀ p q : G.Production R, U i R p = U i R q) :
    (∀ k : ℕ, 2 ≤ k → k < 2 * j → G.partitionSourceOf Q y U k R = 0) ∧
    G.partitionSourceOf Q y U (2 * j) R =
      (Nat.choose (2 * j) j : ℝ) / 2 * G.pricedCov Q R (U j R) (U j R) ∧
    G.partitionSourceOf Q y U (2 * j + 1) R =
      (Nat.choose (2 * j + 1) j : ℝ) * G.pricedCov Q R (U j R) (U (j + 1) R) := by
  have hconst : ∀ n : ℕ, 1 ≤ n → n < j → ∀ p q : G.Production R,
      G.blockQuantity y U n R p = G.blockQuantity y U n R q := by
    intro n hn1 hnj p q
    by_cases h1 : n = 1
    · subst h1
      exact hy p q
    · rw [G.blockQuantity_of_ne_one y U h1]
      exact hU n (by omega) hnj p q
  have hvan : ∀ {k : ℕ} {P : Finset (Finset (Fin k))},
      P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin k)) → 2 ≤ P.card → (∃ B ∈ P, B.card < j)
          →
      SetPartition.logSum (fun D : Finset (Finset (Fin k)) =>
        G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) P = 0 := by
    intro k P hP hcard ⟨B, hB, hBj⟩
    have h1 : 1 ≤ B.card :=
      Finset.card_pos.mpr ((SetPartition.mem_blockSets.mp hP).nonempty_of_mem hB)
    exact G.logSum_blockMoment_eq_zero_of_const Q y U R hQ hcard hB (hconst _ h1 hBj)
  have hbq : ∀ n : ℕ, 2 ≤ n → G.blockQuantity y U n = U n := fun n hn =>
    G.blockQuantity_of_ne_one y U (by omega)
  refine ⟨fun k hk2 hk => ?_, ?_, ?_⟩
  · rw [partitionSourceOf_eq_sum_blockSets]
    refine Finset.sum_eq_zero fun P hP => ?_
    obtain ⟨hPb, hcard⟩ := Finset.mem_filter.mp hP
    refine hvan hPb hcard ?_
    by_contra hall
    push Not at hall
    have h := Finset.card_nsmul_le_sum P Finset.card j hall
    rw [smul_eq_mul, SetPartition.sum_card_of_mem_blockSets hPb] at h
    have : 2 * j ≤ P.card * j := Nat.mul_le_mul_right j hcard
    omega
  · -- order `2j`: the splittings into two halves
    have h := SetPartition.two_nsmul_sum_blockSets_eq_sum_powersetCard (j := j) (by omega)
      (fun P => SetPartition.logSum (fun D : Finset (Finset (Fin (2 * j))) =>
        G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) P)
      (fun P hPb hcard hB => hvan hPb hcard hB)
    have hterm : ∀ A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j))),
        SetPartition.logSum (fun D : Finset (Finset (Fin (2 * j))) =>
          G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p)
          {A, Finset.univ \ A} = G.pricedCov Q R (U j R) (U j R) := by
      intro A hA
      have hA2 := (Finset.mem_powersetCard.mp hA).2
      have hc : (Finset.univ \ A).card = j := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hA2]
        omega
      have hne := (SetPartition.pair_compl_mem_blockSets
        (Finset.card_pos.mp (by omega : 0 < A.card))
        (Finset.card_pos.mp (by omega : 0 < (Finset.univ \ A).card))).2
      rw [G.logSum_blockMoment_pair Q y U R hne, hA2, hc, hbq j hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [partitionSourceOf_eq_sum_blockSets]
    linear_combination h / 2
  · -- order `2j + 1`: the splittings into `j` and `j + 1` points
    have hterm : ∀ A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j + 1))),
        SetPartition.logSum (fun D : Finset (Finset (Fin (2 * j + 1))) =>
          G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p)
          {A, Finset.univ \ A} = G.pricedCov Q R (U j R) (U (j + 1) R) := by
      intro A hA
      have hA2 := (Finset.mem_powersetCard.mp hA).2
      have hc : (Finset.univ \ A).card = j + 1 := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hA2]
        omega
      have hne := (SetPartition.pair_compl_mem_blockSets
        (Finset.card_pos.mp (by omega : 0 < A.card))
        (Finset.card_pos.mp (by omega : 0 < (Finset.univ \ A).card))).2
      rw [G.logSum_blockMoment_pair Q y U R hne, hA2, hc, hbq j hj, hbq (j + 1) (by omega)]
    rw [partitionSourceOf_eq_sum_blockSets,
      SetPartition.sum_blockSets_eq_sum_powersetCard_of_odd hj
        (fun P => SetPartition.logSum (fun D : Finset (Finset (Fin (2 * j + 1))) =>
          G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) P)
        (fun P hPb hcard hB => hvan hPb hcard hB),
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

variable [DecidableEq V]

/-- **The sources at the first order where the offspring aggregates vary, at a priced grammar.** On
a skeleton, at every priced grammar and every rule `R` whose solved charges through its productions
are equal and whose offspring aggregates of the accumulated charge of orders `2 ≤ i < j` are
constant on `R`, where `j ≥ 2`: `b_{2j} = ½·C(2j, j)·Var_R(br_j)`,
`b_{2j+1} = C(2j + 1, j)·Cov_R(br_j, br_{j+1})`, and `b_{2j} ≠ 0` when `br_j` takes two values on
the productions of `R`. -/
theorem partitionSource_charge_of_const_below (P : G.PricedGrammar) (R : V)
    {j : ℕ} (hj : 2 ≤ j)
    (hw : ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q)
    (hb : ∀ i : ℕ, 2 ≤ i → i < j → ∀ p q : G.Production R,
      P.offspringAggregate P.charge i R p = P.offspringAggregate P.charge i R q) :
    P.partitionSource P.charge (2 * j) R = (Nat.choose (2 * j) j : ℝ) / 2 *
        G.pricedCov P.output R (P.offspringAggregate P.charge j R)
          (P.offspringAggregate P.charge j R) ∧
      P.partitionSource P.charge (2 * j + 1) R = (Nat.choose (2 * j + 1) j : ℝ) *
        G.pricedCov P.output R (P.offspringAggregate P.charge j R)
          (P.offspringAggregate P.charge (j + 1) R) ∧
      ((∃ p q : G.Production R, P.offspringAggregate P.charge j R p ≠ P.offspringAggregate P.charge
          j R q) →
        P.partitionSource P.charge (2 * j) R ≠ 0) := by
  have hy : G.condStat P.output P.output_isProperLaw P.charge = P.prodSolvedCharge :=
    P.condStat_charge_eq_prodSolvedCharge
  have hQ := P.output_isProperLaw.2 R
  obtain ⟨-, h2j, h2j1⟩ := G.partitionSourceOf_of_const_below P.output
    (G.condStat P.output P.output_isProperLaw P.charge)
    (G.offspringAggregate P.output P.output_isProperLaw P.charge) R hj hQ
    (by rw [hy]; exact hw) hb
  refine ⟨h2j, h2j1, fun ⟨p, q, hpq⟩ => ?_⟩
  change G.partitionSourceOf P.output (G.condStat P.output P.output_isProperLaw P.charge)
    (G.offspringAggregate P.output P.output_isProperLaw P.charge) (2 * j) R ≠ 0
  rw [h2j]
  refine mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    two_ne_zero) fun h0 => hpq ?_
  exact (G.pricedCov_self_eq_zero_iff_of_pos P.output R _ (P.output_pos R) hQ).mp
    h0 p q

open MeasureTheory Matrix in
open scoped ENNReal in
/-- At proper rows on a skeleton, with the conditioning statistic and the aggregates below order `j`
constant on a row, where `j ≥ 2`, the partition sources vanish below `2j` and the next two are
binomial multiples of the variance of the aggregate of order `j` and of its covariance with that of
order `j + 1`.

Kept, though the proof does not read it: `2 ≤ k`. The sources start at order two: a partition into
two blocks or more needs two elements. -/
theorem partitionSourceOf_of_const_below_of_isProperLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) {j : ℕ} (hj : (2 : ℕ) ≤ j)
    (hy : ∀ (p q : G.Production R), y R p = y R q)
    (hU : ∀ (i : ℕ), (2 : ℕ) ≤ i → i < j → ∀ (p q : G.Production R), U i R p = U i R q) : (∀ (k :
    ℕ), (2 : ℕ) ≤ k → k < (2 : ℕ) * j → G.partitionSourceOf Q y U k R = (0 : ℝ)) ∧
    G.partitionSourceOf Q y U ((2 : ℕ) * j) R = (↑(((2 : ℕ) * j).choose j) : ℝ) / (2 : ℝ) *
    G.pricedCov Q R (U j R) (U j R) ∧ G.partitionSourceOf Q y U ((2 : ℕ) * j + (1 : ℕ)) R = (↑(((2 :
    ℕ) * j + (1 : ℕ)).choose j) : ℝ) * G.pricedCov Q R (U j R) (U (j + (1 : ℕ)) R) :=
  G.partitionSourceOf_of_const_below Q y U R hj (hQ.2 R) hy hU

end Skeleton

end PricedGrammars
