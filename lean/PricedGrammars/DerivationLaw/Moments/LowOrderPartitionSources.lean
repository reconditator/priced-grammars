/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SetPartitionSums
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.Classical.Combinatorics.SmallSetPartitions
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.RowVariance

/-!
# The partition sources of orders two, three and four

The partition source of order `k` at a row is the sum, over the set partitions of `k` points into
at least two blocks, of the row joint cumulants of the block quantities. At orders two, three and
four it is written in row cumulants of the singleton quantity `y` and the block quantities `U₂`,
`U₃`: `b₂ = Var(y)`, `b₃ = μ₃(y) + 3·Cov(y, U₂)`,
`b₄ = κ₄(y) + 6·κ(y, y, U₂) + 3·Var(U₂) + 4·Cov(y, U₃)`. The fourth-order combination
`κ₄(a) + 6·κ(a, a, b) + 4·Cov(a, c)` is one covariance with `a`.

## Main results

* `Skeleton.partitionSourceOf_two`, `Skeleton.partitionSourceOf_three`,
  `Skeleton.partitionSourceOf_four` — the sources of orders two, three and four.
* `Skeleton.rowJointCumulant_four_eq`, `Skeleton.rowJointCumulant_aab_eq` — the
  fourth row cumulant and the joint cumulant of `(a, a, b)` in central moments.
* `Skeleton.fourth_cumulant_combination_eq_pricedCov` — the fourth-order combination as a
  covariance with `a`.
* `Skeleton.productionCentralThird_eq_moments`, `Skeleton.pricedAvg_sub_sq`,
  `Skeleton.pricedAvg_sub_pow_four`, `Skeleton.pricedAvg_sub_sq_mul_sub` — central
  moments in raw moments.
* `Skeleton.partitionSourceOf_five_of_const` — at a row summing to one and a singleton
  quantity `y` constant on the rule's productions, the source of order five is
  `10·Cov(U₂, U₃)`.
* `Skeleton.exists_eq_pair_of_mem_blockSets_five` — a set partition of five points into at
  least two blocks, none a singleton, is a pair and its complement.
* `Skeleton.partitionSourceOf_five_of_const_of_isProperLaw`,
  `Skeleton.CutPricing.partitionSource_five_of_const` — the source of order five at proper rows and
  at the drawn rows of a cut pricing, where the conditioning statistic is constant on the rule.

## Modeling decisions

* **Any row.** The forms of order two and four hold at every real row assignment; the forms that
  use a central moment ask the row to sum to one at the rule.
* **Block quantities as arguments.** The sources are stated for the algebraic
  `partitionSourceOf` at arbitrary `y` and `U`, so they apply to every priced law.

## Scope

Orders two, three and four in general; order five only at a singleton quantity constant on the
rule's productions. The general order-five source and orders six and more are not addressed.

## Tags

cumulant, partition source, row covariance, central moment
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open SetPartition

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The source of order two** is the row variance of the block quantity `y`. -/
theorem partitionSourceOf_two (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) :
    G.partitionSourceOf Q y U 2 R = G.pricedCov Q R (y R) (y R) := by
  rw [partitionSourceOf_eq_sum_blockSets, Finset.sum_filter, Finset.univ_fin2,
    SetPartition.sum_blockSets_pair (by decide), SetPartition.logSum_pair _ (by decide)]
  simp [pricedCov]

/-- The third central moment in raw moments, at a probability row. -/
lemma productionCentralThird_eq_moments (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (g : G.Production R → ℝ) :
    G.productionCentralThird Q R g =
      G.pricedAvg Q R (fun p => g p * (g p * g p)) -
        3 * G.pricedAvg Q R (fun p => g p * g p) * G.pricedAvg Q R g +
        2 * G.pricedAvg Q R g ^ 3 := by
  set c := G.pricedAvg Q R g with hc
  have h : ∀ p, Q R p * (g p - c) ^ 3 =
      Q R p * (g p * (g p * g p)) - 3 * c * (Q R p * (g p * g p)) + 3 * c ^ 2 * (Q R p * g p) -
        c ^ 3 * Q R p := fun p => by ring
  rw [productionCentralThird, ← hc]
  simp only [pricedAvg] at hc ⊢
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hQ, ← hc]
  ring

/-- **The source of order three** is the third central moment of `y` plus three times the row
covariance of `y` with `U₂`, at a probability row. -/
theorem partitionSourceOf_three (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V)
    (hQ : ∑ p, Q R p = 1) :
    G.partitionSourceOf Q y U 3 R =
      G.productionCentralThird Q R (y R) + 3 * G.pricedCov Q R (y R) (U 2 R) := by
  have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [partitionSourceOf_eq_sum_blockSets, Finset.sum_filter, hu3,
    SetPartition.sum_blockSets_triple (by decide) (by decide) (by decide),
    productionCentralThird_eq_moments G Q R hQ,
    if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide),
    if_neg (by decide), add_zero,
    SetPartition.logSum_triple _ (a := {0}) (b := {1}) (c := {2}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_pair _ (a := {0, 1}) (b := {2}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 2}) (b := {1}) (by decide),
    SetPartition.logSum_pair _ (a := {0}) (b := {1, 2}) (by decide)]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Finset.card_singleton,
    Finset.card_insert_of_notMem, G.blockQuantity_one, Nat.reduceAdd,
    G.blockQuantity_of_ne_one]
  simp only [pricedCov, mul_comm, mul_left_comm]
  ring

/-- **The source of order four**: the fourth row cumulant of `y`, six times the row joint
cumulant of `(y, y, U₂)`, three times the row variance of `U₂` and four times the row covariance
of `y` with `U₃`. -/
theorem partitionSourceOf_four (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) :
    G.partitionSourceOf Q y U 4 R =
      G.rowJointCumulant Q R (fun _ : Fin 4 => y R) +
        6 * G.rowJointCumulant Q R ![y R, y R, U 2 R] +
        3 * G.pricedCov Q R (U 2 R) (U 2 R) + 4 * G.pricedCov Q R (y R) (U 3 R) := by
  have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [partitionSourceOf_eq_sum_blockSets, Finset.sum_filter, hu4,
    SetPartition.sum_blockSets_quad (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide),
    if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide),
    if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide),
    if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide),
    if_pos (by decide), if_pos (by decide), if_neg (by decide), add_zero,
    SetPartition.logSum_quad _ (a := {0}) (b := {1}) (c := {2}) (d := {3}) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    SetPartition.logSum_triple _ (a := {0, 1}) (b := {2}) (c := {3}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_triple _ (a := {0, 2}) (b := {1}) (c := {3}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_triple _ (a := {0, 3}) (b := {1}) (c := {2}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_triple _ (a := {0}) (b := {1, 2}) (c := {3}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_triple _ (a := {0}) (b := {1, 3}) (c := {2}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_triple _ (a := {0}) (b := {1}) (c := {2, 3}) (by decide) (by decide) (by
        decide),
    SetPartition.logSum_pair _ (a := {0, 1}) (b := {2, 3}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 2}) (b := {1, 3}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 3}) (b := {1, 2}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 1, 2}) (b := {3}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 1, 3}) (b := {2}) (by decide),
    SetPartition.logSum_pair _ (a := {0, 2, 3}) (b := {1}) (by decide),
    SetPartition.logSum_pair _ (a := {0}) (b := {1, 2, 3}) (by decide)]
  rw [rowJointCumulant_eq_logSum, rowJointCumulant_eq_logSum, hu4, hu3,
    SetPartition.logSum_quad _ (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by
        decide)
      (by decide) (by decide) (by decide),
    SetPartition.logSum_triple _ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Finset.card_singleton,
    Finset.card_insert_of_notMem, G.blockQuantity_one, Nat.reduceAdd,
    G.blockQuantity_of_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pricedCov, mul_comm, mul_left_comm, mul_assoc]
  ring

/-- The fourth central moment in raw moments, at a probability row. -/
lemma pricedAvg_sub_pow_four (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (g : G.Production R → ℝ) (c : ℝ) :
    G.pricedAvg Q R (fun p => (g p - c) ^ 4) =
      G.pricedAvg Q R (fun p => g p * (g p * (g p * g p))) -
        4 * c * G.pricedAvg Q R (fun p => g p * (g p * g p)) +
        6 * c ^ 2 * G.pricedAvg Q R (fun p => g p * g p) - 4 * c ^ 3 * G.pricedAvg Q R g +
        c ^ 4 := by
  have h : ∀ p, Q R p * (g p - c) ^ 4 =
      Q R p * (g p * (g p * (g p * g p))) - 4 * c * (Q R p * (g p * (g p * g p))) +
        6 * c ^ 2 * (Q R p * (g p * g p)) - 4 * c ^ 3 * (Q R p * g p) + c ^ 4 * Q R p :=
    fun p => by ring
  simp only [pricedAvg]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hQ, mul_one]

/-- A second central moment against a centred function, in raw moments, at a probability row. -/
lemma pricedAvg_sub_sq_mul_sub (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (a b : G.Production R → ℝ) (c d : ℝ) :
    G.pricedAvg Q R (fun p => (a p - c) ^ 2 * (b p - d)) =
      G.pricedAvg Q R (fun p => a p * (a p * b p)) - 2 * c * G.pricedAvg Q R (fun p => a p * b p)
        + c ^ 2 * G.pricedAvg Q R b - d * G.pricedAvg Q R (fun p => a p * a p)
        + 2 * c * d * G.pricedAvg Q R a - c ^ 2 * d := by
  have h : ∀ p, Q R p * ((a p - c) ^ 2 * (b p - d)) =
      Q R p * (a p * (a p * b p)) - 2 * c * (Q R p * (a p * b p)) + c ^ 2 * (Q R p * b p) -
        d * (Q R p * (a p * a p)) + 2 * c * d * (Q R p * a p) - c ^ 2 * d * Q R p :=
    fun p => by ring
  simp only [pricedAvg]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hQ, mul_one]

/-- **The fourth row cumulant in central form**: `κ₄(a) = ⟨(a − ⟨a⟩)⁴⟩ − 3·Var(a)²`, at a
probability row. -/
theorem rowJointCumulant_four_eq (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (a : G.Production R → ℝ) :
    G.rowJointCumulant Q R (fun _ : Fin 4 => a) =
      G.pricedAvg Q R (fun p => (a p - G.pricedAvg Q R a) ^ 4) -
        3 * G.pricedCov Q R a a ^ 2 := by
  have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [pricedAvg_sub_pow_four G Q R hQ, rowJointCumulant_eq_logSum, hu4,
    SetPartition.logSum_quad _ (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by
        decide)
      (by decide) (by decide) (by decide)]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton]
  simp only [pricedCov]
  ring

/-- **The row joint cumulant of `(a, a, b)` in central form**:
`κ(a, a, b) = ⟨(a − ⟨a⟩)²·(b − ⟨b⟩)⟩`, at a probability row. -/
theorem rowJointCumulant_aab_eq (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (a b : G.Production R → ℝ) :
    G.rowJointCumulant Q R ![a, a, b] =
      G.pricedAvg Q R (fun p => (a p - G.pricedAvg Q R a) ^ 2 * (b p - G.pricedAvg Q R b))
    := by
  have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [pricedAvg_sub_sq_mul_sub G Q R hQ, rowJointCumulant_eq_logSum, hu3,
    SetPartition.logSum_triple _ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [mul_comm, mul_left_comm]
  ring

/-- The second central moment in raw moments, at a probability row. -/
lemma pricedAvg_sub_sq (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (g : G.Production R → ℝ) (c : ℝ) :
    G.pricedAvg Q R (fun p => (g p - c) ^ 2) =
      G.pricedAvg Q R (fun p => g p * g p) - 2 * c * G.pricedAvg Q R g + c ^ 2 := by
  have h : ∀ p, Q R p * (g p - c) ^ 2 =
      Q R p * (g p * g p) - 2 * c * (Q R p * g p) + c ^ 2 * Q R p := fun p => by ring
  simp only [pricedAvg]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hQ, mul_one]

/-- **The fourth source in one covariance with `a`.** At a probability row, with `m = ⟨a⟩`,
`κ₄(a) + 6·κ(a, a, b) + 4·Cov(a, c)` is the covariance of `a` with
`(a − m)³ − 3·Var(a)·(a − m) + 6·(a − m)·(b − ⟨b⟩) + 4·c`. -/
theorem fourth_cumulant_combination_eq_pricedCov (Q : G.ProdFun) (R : V) (hQ : ∑ p, Q R p = 1)
    (a b c : G.Production R → ℝ) {m : ℝ} (hm : G.pricedAvg Q R a = m) :
    G.rowJointCumulant Q R (fun _ : Fin 4 => a) + 6 * G.rowJointCumulant Q R ![a, a, b] +
        4 * G.pricedCov Q R a c =
      G.pricedCov Q R a (fun p => (a p - m) ^ 3 - 3 * G.pricedCov Q R a a * (a p - m) +
        6 * (a p - m) * (b p - G.pricedAvg Q R b) + 4 * c p) := by
  set V2 := G.pricedCov Q R a a with hV2
  set β := G.pricedAvg Q R b with hβ
  have hpt : (fun p => (a p - m) * ((a p - m) ^ 3 - 3 * V2 * (a p - m) +
        6 * (a p - m) * (b p - β) + 4 * c p)) =
      fun p => ((a p - m) ^ 4 - 3 * V2 * (a p - m) ^ 2) +
        (6 * ((a p - m) ^ 2 * (b p - β)) + 4 * ((a p - m) * c p)) := by
    funext p
    ring
  conv_rhs => rw [pricedCov_eq_pricedAvg_sub_mul G Q R a _ m hm, hpt]
  rw [pricedAvg_add, pricedAvg_sub,
    pricedAvg_add, pricedAvg_const_mul, pricedAvg_const_mul, pricedAvg_const_mul,
    ← pricedCov_eq_pricedAvg_sub_mul G Q R a c m hm, rowJointCumulant_four_eq G Q R hQ,
    rowJointCumulant_aab_eq G Q R hQ, hm, ← hβ, pricedAvg_sub_sq G Q R hQ, hV2,
    pricedCov, hm]
  ring

/-- **The set partitions of five points with no singleton block.** A set partition of five points
into at least two blocks, none of them a singleton, is a block `A` of two points and its
complement. -/
theorem exists_eq_pair_of_mem_blockSets_five {P : Finset (Finset (Fin (5 : ℕ)))}
    (hP : P ∈ SetPartition.blockSets Finset.univ) (hcard : (2 : ℕ) ≤ P.card)
    (h1 : ∀ B ∈ P, B.card ≠ (1 : ℕ)) : ∃ A, A.card = (2 : ℕ) ∧ P = {A, Finset.univ \ A} := by
  have hb := SetPartition.mem_blockSets.mp hP
  have h2 : ∀ B ∈ P, 2 ≤ B.card := fun B hB => by
    have := (hb.nonempty_of_mem hB).card_pos
    have := h1 B hB
    omega
  have hsum : ∑ B ∈ P, B.card = 5 := by
    have h := Finset.card_biUnion (s := P) (t := id) fun B hB C hC hBC => hb.2.1 B hB C hC hBC
    rw [hb.2.2, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hle : 2 * P.card ≤ 5 := by
    have h := Finset.card_nsmul_le_sum P Finset.card 2 h2
    rw [smul_eq_mul, hsum] at h
    omega
  obtain ⟨x, z, hxz, rfl⟩ := Finset.card_eq_two.mp (by omega : P.card = 2)
  rw [Finset.sum_pair hxz] at hsum
  have hx2 := h2 x (by simp)
  have hz2 := h2 z (by simp)
  have hdisj : Disjoint x z := hb.2.1 x (by simp) z (by simp) hxz
  have hcover : x ∪ z = Finset.univ := by
    have := hb.2.2
    simpa [Finset.biUnion_insert] using this
  have hz : z = Finset.univ \ x := by
    rw [← hcover, Finset.union_sdiff_left, hdisj.symm.sdiff_eq_left]
  have hx : x = Finset.univ \ z := by
    rw [← hcover, Finset.union_sdiff_right, hdisj.sdiff_eq_left]
  rcases (by omega : x.card = 2 ∨ z.card = 2) with h | h
  · exact ⟨x, h, by rw [← hz]⟩
  · exact ⟨z, h, by rw [← hx, Finset.pair_comm]⟩

/-- **The source of order five at a constant singleton quantity.** At a row summing to one at `R`
and a block quantity `y` constant on the productions of `R`, every set partition with a singleton
block contributes nothing, and the ten partitions into a pair and a triple each contribute
`Cov_R(U₂, U₃)`. -/
theorem partitionSourceOf_five_of_const {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V)
    (hQ : ∑ p, Q R p = (1 : ℝ)) (hy : ∀ (p q : G.Production R), y R p = y R q) : G.partitionSourceOf
        Q y U
    (5 : ℕ) R = (10 : ℝ) * G.pricedCov Q R (U (2 : ℕ) R) (U (3 : ℕ) R) := by
  set m : Finset (Finset (Fin 5)) → ℝ := fun D =>
    G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p with hm
  set c := G.pricedAvg Q R (y R) with hc
  have hyc : ∀ p, y R p = c := fun p => by
    rw [hc, show y R = fun _ => y R p from funext fun q => hy q p, pricedAvg_const G Q R hQ]
  have hm0 : m ∅ = 1 := by
    simp only [hm, Finset.prod_empty]
    exact pricedAvg_const G Q R hQ 1
  -- a set partition with a singleton block contributes nothing
  have hzero : ∀ P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin 5)), 2 ≤ P.card →
      ∀ i : Fin 5, {i} ∈ P → SetPartition.logSum m P = 0 := by
    intro P _ hcard i hi
    have hT : (P.erase {i}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      omega
    rw [← Finset.insert_erase hi]
    refine SetPartition.logSum_insert_eq_zero_of_const m (Finset.notMem_erase _ _) hT c fun E hE
        => ?_
    have hiE : {i} ∉ E := fun h => Finset.notMem_erase {i} P (hE h)
    have hwe : SetPartition.withEmpty m E = m E := by
      by_cases h : E = ∅
      · rw [h, SetPartition.withEmpty_empty, hm0]
      · exact if_neg h
    rw [hwe, hm]
    simp only [Finset.prod_insert hiE, Finset.card_singleton, blockQuantity_one, hyc]
    exact pricedAvg_const_mul G Q R c _
  -- a partition into a pair and a triple contributes the covariance
  have hpair : ∀ A : Finset (Fin 5), A.card = 2 →
      SetPartition.logSum m {A, Finset.univ \ A} = G.pricedCov Q R (U 2 R) (U 3 R) := by
    intro A hA
    have hAc : (Finset.univ \ A).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hA]
    have hne : A ≠ Finset.univ \ A := fun h => by
      rw [← h, hA] at hAc
      exact absurd hAc (by decide)
    rw [SetPartition.logSum_pair m hne, hm]
    simp only [Finset.prod_pair hne, Finset.prod_singleton, hA, hAc,
      G.blockQuantity_of_ne_one y U (by decide : (2 : ℕ) ≠ 1),
      G.blockQuantity_of_ne_one y U (by decide : (3 : ℕ) ≠ 1)]
    rfl
  have hsub : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))).image
      (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin 5)))) ⊆
        (SetPartition.blockSets (Finset.univ : Finset (Fin 5))).filter (fun P => 2 ≤ P.card) := by
    intro P hP
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    have hA2 := (Finset.mem_powersetCard.mp hA).2
    have hAc : (Finset.univ \ A).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hA2]
    have hne : A ≠ Finset.univ \ A := fun h => by
      rw [← h, hA2] at hAc
      exact absurd hAc (by decide)
    refine Finset.mem_filter.mpr ⟨SetPartition.mem_blockSets.mpr ⟨?_, ?_, ?_⟩, by rw
        [Finset.card_pair hne]⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · rw [← h, Finset.card_empty] at hA2
        exact absurd hA2 (by decide)
      · rw [← Finset.mem_singleton.mp h, Finset.card_empty] at hAc
        exact absurd hAc (by decide)
    · intro B hB C hC hBC
      rcases Finset.mem_insert.mp hB with rfl | hB <;>
        rcases Finset.mem_insert.mp hC with rfl | hC
      · exact absurd rfl hBC
      · rw [Finset.mem_singleton.mp hC]
        exact Finset.disjoint_sdiff
      · rw [Finset.mem_singleton.mp hB]
        exact Finset.sdiff_disjoint
      · rw [Finset.mem_singleton.mp hB, Finset.mem_singleton.mp hC] at hBC
        exact absurd rfl hBC
    · simp [Finset.biUnion_insert, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hvan : ∀ P ∈ (SetPartition.blockSets (Finset.univ : Finset (Fin 5))).filter (fun P => 2
      ≤ P.card),
      P ∉ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))).image
        (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin 5)))) → SetPartition.logSum m P = 0
            := by
    intro P hP hnot
    obtain ⟨hPb, hcard⟩ := Finset.mem_filter.mp hP
    by_cases hs : ∀ B ∈ P, B.card ≠ 1
    · obtain ⟨A, hA, rfl⟩ := exists_eq_pair_of_mem_blockSets_five hPb hcard hs
      exact absurd (Finset.mem_image.mpr ⟨A, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ A, hA⟩, rfl⟩) hnot
    · push Not at hs
      obtain ⟨B, hB, hB1⟩ := hs
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB1
      exact hzero P hPb hcard i hB
  have hinj : Set.InjOn (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin 5))))
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)) : Set (Finset (Fin 5))) := by
    intro A hA A' hA' h
    have hA2 := (Finset.mem_powersetCard.mp hA).2
    have hA'2 := (Finset.mem_powersetCard.mp hA').2
    have hmem : A ∈ ({A', Finset.univ \ A'} : Finset (Finset (Fin 5))) := by
      simp only at h
      rw [← h]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact h'
    · have h3 : (Finset.univ \ A').card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ,
          Fintype.card_fin, hA'2]
      rw [← Finset.mem_singleton.mp h', hA2] at h3
      exact absurd h3 (by decide)
  rw [partitionSourceOf_eq_sum_blockSets, ← Finset.sum_subset hsub hvan,
    Finset.sum_image hinj, Finset.sum_congr rfl fun A hA =>
      hpair A (Finset.mem_powersetCard.mp hA).2, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.choose]

open MeasureTheory Matrix in
open scoped ENNReal in
/-- At proper rows on a skeleton, with the conditioning statistic constant on a row,
the fifth partition source is ten times the covariance of the second and third aggregates. -/
theorem partitionSourceOf_five_of_const_of_isProperLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V)
    (hy : ∀ (p q : G.Production R), y R p = y R q) : G.partitionSourceOf Q y U (5 : ℕ) R = (10 : ℝ)
    * G.pricedCov Q R (U (2 : ℕ) R) (U (3 : ℕ) R) :=
  G.partitionSourceOf_five_of_const Q y U R (hQ.2 R) hy

open MeasureTheory Matrix in
open scoped ENNReal in
/-- At the drawn rows of a cut pricing on a skeleton, with the conditional statistic
constant on a row, the fifth partition source is ten times the covariance of the second and third
offspring aggregates. -/
theorem CutPricing.partitionSource_five_of_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing)
    (f : G.ProdFun) (R : V)
    (hy : ∀ (p q : G.Production R), G.condStat cp.drawnRows
        (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f R p
        = G.condStat cp.drawnRows
        (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f R q) :
    G.partitionSource cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f (5 : ℕ) R = (10 :
    ℝ) * G.pricedCov cp.drawnRows R (G.offspringAggregate cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f (2 : ℕ) R)
    (G.offspringAggregate cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f (3 : ℕ) R) :=
  G.partitionSourceOf_five_of_const _ _ _ R (cp.output_isProperLaw.2 R) hy

end Skeleton

end PricedGrammars
