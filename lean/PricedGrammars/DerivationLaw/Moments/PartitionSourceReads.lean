/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.CumulantSources


/-!
# Which row data a term of the partition source reads

The partition source at order `k` is a sum over the set partitions of `{1,…,k}` into at least two
blocks; the term of a partition `π` is the row joint cumulant of the block quantities, a singleton
block reading the conditional mean statistic `y` and a block of size `j ≥ 2` reading the offspring
aggregate `U_j(p) = Σ_S c_p(S)·κ_j(S)` of a fixed family of vectors `κ`. This file measures which
row data such a term reads: with `y` and `κ` held fixed, the term depends on the row assignment
only through the mixed averages `⟨y^a·c(S_1)⋯c(S_d)⟩_R` with `a` at most `k` and `d` at most the
number of blocks of `π` of size at least two. The two counting facts that place the first order at
which a term can read a second-order mixed average (at most three points give at most one block of
size at least two, and four points allow two blocks of size two) are another module's lemmas,
`Skeleton.bigBlockCount_le_one` and `Skeleton.exists_bigBlockCount_eq_two` of
`CumulantSources`.

## Main results

* `Skeleton.partitionTerm_congr_of_pricedAvg_eq` — the factorisation: two row assignments
  that agree on every mixed average `⟨y^a·Π_i c(S_i)⟩_R` with `a ≤ k` and `i` ranging over at most
  `bigBlockCount π` indices give the same term at `π`.
* `Skeleton.pricedAvg_prod_blockQuantity` — the expansion behind it: the row average of a
  product of block quantities is a finite combination, with coefficients built from `κ` alone, of
  exactly those mixed averages.
* `Skeleton.pricedAvg_sum`, `Skeleton.pricedAvg_pow_mul_prod_reindex` — the two
  bookkeeping steps: the row average commutes with a finite sum, and a product of child counts
  indexed by any finite type is a product indexed by `Fin` of its cardinality.

## Modeling decisions

* **Rows are arbitrary.** Nothing here asks the row assignment to be a probability row, proper,
  subcritical, or nonnegative: the statements are about which entries of the row a finite algebraic
  expression touches, so they hold at every real assignment, hence at every priced law.
* **The offspring aggregates enter through a fixed family of vectors.** A block of size `j ≥ 2`
  reads `U_j(p) = Σ_S c_p(S)·κ_j(S)` for a family `κ : ℕ → V → ℝ` supplied by the caller and held
  fixed while the row varies. This is the shape the offspring aggregate has (its `κ` is the cumulant
  vector), and it is what makes the dependence on the row linear in each block of size at least
  two.
* **Counting is on the blocks, not on the points.** `bigBlockCount` counts the blocks of size at
  least two; the bound on the mixed-average order is that count, and the bound on the power of `y`
  is the number of points, since a partition has at most as many blocks as points.

## Scope

Only the reading is proved. Nothing here evaluates the partition source at any order, relates it to
the variance, third or fourth sources, exhibits any share-gap form, or proves the cumulant
system `(1 − M)·cum_k = b_k`. The mixed averages are named as they occur in the expansion; no claim
is made that fewer of them suffice, nor that the bound `bigBlockCount π` is attained.

## Tags

set partition, block quantity, joint cumulant, offspring aggregate, visit tensor, row average
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### Two bookkeeping steps for row averages -/

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The row average commutes with a finite sum.** -/
lemma pricedAvg_sum (Q : G.ProdFun) (R : V) {ι : Type*} (s : Finset ι)
    (g : ι → G.Production R → ℝ) :
    (G.pricedAvg Q R fun p => ∑ i ∈ s, g i p) = ∑ i ∈ s, G.pricedAvg Q R (g i) := by
  simp only [pricedAvg, Finset.mul_sum]
  exact Finset.sum_comm

/-- **A product of child counts over any finite index type is one over `Fin` of its cardinality.**
This is the step that presents a mixed average in the tuple form `⟨y^a·Π_i c(S_i)⟩_R`. -/
lemma pricedAvg_pow_mul_prod_reindex (Q y : G.ProdFun) (R : V) (a : ℕ) {α : Type*} [Fintype α]
    (S : α → V) :
    (G.pricedAvg Q R fun p => y R p ^ a * ∏ B : α, (G.mult R p (S B) : ℝ))
      = G.pricedAvg Q R fun p => y R p ^ a *
          ∏ i : Fin (Fintype.card α), (G.mult R p (S ((Fintype.equivFin α).symm i)) : ℝ) :=
  congrArg (G.pricedAvg Q R) (funext fun p =>
    congrArg (fun z => y R p ^ a * z)
      (Fintype.prod_equiv (Fintype.equivFin α) _ _ fun _ => by rw [Equiv.symm_apply_apply]))

/-! ### The expansion of a block-quantity product -/

/-- **The row average of a product of block quantities, expanded.** With the conditional mean
statistic `y` and the family `κ` held fixed, the average over the row at `R` of the product, over a
finite collection of blocks with sizes `n`, of the block quantities is a finite combination — the
coefficients are products of values of `κ` and do not read the row — of the mixed averages
`⟨y^a·Π c(S)⟩_R`, where `a` is the number of singleton blocks and the product of child counts is
indexed by the blocks of size other than one. -/
lemma pricedAvg_prod_blockQuantity (Q y : G.ProdFun) (κ : ℕ → V → ℝ) (R : V)
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (n : ι → ℕ) :
    (G.pricedAvg Q R fun p => ∏ B ∈ T,
        G.blockQuantity y (fun j T' p' => ∑ S, (G.mult T' p' S : ℝ) * κ j S) (n B) R p)
      = ∑ g : (↥(T.filter fun B => n B ≠ 1)) → V,
          (∏ B : ↥(T.filter fun B => n B ≠ 1), κ (n (B : ι)) (g B)) *
            G.pricedAvg Q R fun p => y R p ^ (T.filter fun B => n B = 1).card *
              ∏ B : ↥(T.filter fun B => n B ≠ 1), (G.mult R p (g B) : ℝ) := by
  have hpt : ∀ p : G.Production R,
      ∏ B ∈ T, G.blockQuantity y (fun j T' p' => ∑ S, (G.mult T' p' S : ℝ) * κ j S) (n B) R p
        = ∑ g : (↥(T.filter fun B => n B ≠ 1)) → V,
            (∏ B : ↥(T.filter fun B => n B ≠ 1), κ (n (B : ι)) (g B)) *
              (y R p ^ (T.filter fun B => n B = 1).card *
                ∏ B : ↥(T.filter fun B => n B ≠ 1), (G.mult R p (g B) : ℝ)) := by
    intro p
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun B => n B = 1)]
    have h1 : ∏ B ∈ T.filter (fun B => n B = 1),
        G.blockQuantity y (fun j T' p' => ∑ S, (G.mult T' p' S : ℝ) * κ j S) (n B) R p
          = y R p ^ (T.filter fun B => n B = 1).card := by
      rw [Finset.prod_congr rfl fun B hB => ?_, Finset.prod_const]
      rw [(Finset.mem_filter.mp hB).2]
      rfl
    have h2 : ∏ B ∈ T.filter (fun B => ¬ n B = 1),
        G.blockQuantity y (fun j T' p' => ∑ S, (G.mult T' p' S : ℝ) * κ j S) (n B) R p
          = ∏ B ∈ T.filter (fun B => ¬ n B = 1), ∑ S, (G.mult R p S : ℝ) * κ (n B) S :=
      Finset.prod_congr rfl fun _ hB => by
        rw [G.blockQuantity_of_ne_one _ _ (Finset.mem_filter.mp hB).2]
    rw [h1, h2, ← Finset.prod_attach (T.filter fun B => ¬ n B = 1)
      (fun B => ∑ S, (G.mult R p S : ℝ) * κ (n B) S), Finset.attach_eq_univ,
      Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr (by simp [Fintype.piFinset_univ]) fun g _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp only [hpt]
  rw [pricedAvg_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [pricedAvg_const_mul]

/-! ### The reading -/

/-- **A term of the partition source reads bounded mixed averages only.** Fix the conditional mean
statistic `y` and the family `κ` of vectors that the offspring aggregates are built from. If two row
assignments give the same mixed averages `⟨y^a·c(S_1)⋯c(S_d)⟩_R` for every power `a` at most the
number of points and every tuple of size `d` at most the number of blocks of `π` of size at least
two, then they give the same term at `π`. -/
theorem partitionTerm_congr_of_pricedAvg_eq (Q Q' y : G.ProdFun) (κ : ℕ → V → ℝ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (R : V)
    (h : ∀ a : ℕ, a ≤ k → ∀ d : ℕ, d ≤ bigBlockCount π → ∀ S : Fin d → V,
      (G.pricedAvg Q R fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ)) =
        G.pricedAvg Q' R fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ)) :
    G.partitionTerm Q y (fun j T p => ∑ S, (G.mult T p S : ℝ) * κ j S) π R =
      G.partitionTerm Q' y (fun j T p => ∑ S, (G.mult T p S : ℝ) * κ j S) π R := by
  simp only [partitionTerm_eq, rowJointCumulant_eq]
  refine congrArg cumulantOfMoments (funext fun T => ?_)
  rw [G.pricedAvg_prod_blockQuantity Q y κ R T (fun B => (B : Finset (Fin k)).card),
    G.pricedAvg_prod_blockQuantity Q' y κ R T (fun B => (B : Finset (Fin k)).card)]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [G.pricedAvg_pow_mul_prod_reindex Q y R _ g, G.pricedAvg_pow_mul_prod_reindex Q' y R _ g]
  have ha : (T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card = 1).card ≤ k := by
    calc (T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card = 1).card
        ≤ T.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset ↥π.parts).card := Finset.card_le_univ _
      _ = π.parts.card := by rw [Finset.card_univ, Fintype.card_coe]
      _ ≤ k := by
          have hp := π.card_parts_le_card
          rwa [Finset.card_univ, Fintype.card_fin] at hp
  have hd : Fintype.card ↥(T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card ≠ 1)
      ≤ bigBlockCount π := by
    have hsub : (T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card ≠ 1).image Subtype.val
        ⊆ π.parts.filter (fun B => 2 ≤ B.card) := by
      intro x hx
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨B.2, ?_⟩
      have hne : (B : Finset (Fin k)).card ≠ 1 := (Finset.mem_filter.mp hB).2
      have hpos : 0 < (B : Finset (Fin k)).card :=
        Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
      omega
    calc Fintype.card ↥(T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card ≠ 1)
        = (T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card ≠ 1).card := Fintype.card_coe _
      _ = ((T.filter fun B : ↥π.parts => (B : Finset (Fin k)).card ≠ 1).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (π.parts.filter fun B => 2 ≤ B.card).card := Finset.card_le_card hsub
      _ = bigBlockCount π := rfl
  exact h _ ha _ hd _

end Skeleton

end PricedGrammars
