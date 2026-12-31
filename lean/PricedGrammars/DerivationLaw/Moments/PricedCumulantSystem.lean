/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.LowOrderPartitionSources
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# The cumulant system at a priced grammar and at a cut law

At every priced grammar on a skeleton, and at the rows every cut pricing draws, the cumulants of
every real statistic solve `(I − M)·cum_k = b_k` at every order `k ≥ 2`, with `I − M` invertible and
the sources of orders two, three and four in their row-cumulant forms. For the accumulated charge at
a priced grammar the sources of orders two, three and four are share gaps of the solved charges
through the productions: `b₂ = Γ̄·Gap(Γ̄(·))`, `b₃ = Γ̄·Gap((Γ̄(·) − Γ̄)² + 3br₂)`,
`b₄ = Γ̄·Gap(Q₄) + 3·Var(br₂)` (`br_j` the offspring aggregate of order `j`, `Q₄` a function of the
productions written out at `Skeleton.PricedGrammar.partitionSource_charge_shareGap`), and at a rule
whose productions all have the same solved charge through them `b₂ = b₃ = 0` and `b₄ = 3·Var(br₂)`.
At a terminal rule (a rule whose productions carry no reference) the cumulant of every order `k ≥ 2`
is its own source and the third source of the accumulated charge is the third central moment of the
charge under the rule's pricing row.

## Main results

* `Skeleton.PricedGrammar.partitionSource_charge_shareGap` — the accumulated-charge sources
  in share-gap form.
* `Skeleton.PricedGrammar.isUnit_one_sub_meanMat`,
  `Skeleton.PricedGrammar.one_sub_meanMat_mulVec_cumulantVector`,
  `Skeleton.PricedGrammar.partitionSource_eq_rowCumulants` — at a priced grammar on a
  skeleton: `I − M` is invertible, the cumulants solve `(I − M)·cum_k = b_k`, and the
  sources of orders two to four take their row-cumulant forms.
* `Skeleton.CutPricing.isUnit_one_sub_drawnMean`,
  `Skeleton.CutPricing.one_sub_drawnMean_mulVec_cumulantVector`,
  `Skeleton.CutPricing.drawn_partitionSource_eq_rowCumulants` — the same three readings at
  the rows a cut pricing draws.
* `Skeleton.PricedGrammar.cumulantVector_eq_partitionSource_of_forall_mult_eq_zero` — on a
  skeleton, at a rule whose productions carry no reference, the cumulant of every order
  `k ≥ 2` of every statistic equals its source.
* `Skeleton.PricedGrammar.offspringAggregate_eq_zero_of_forall_mult_eq_zero` — at a rule whose
  productions carry no reference, the offspring aggregate of every order vanishes.
* `Skeleton.PricedGrammar.prodSolvedCharge_eq_charge_of_forall_mult_eq_zero` — at such a
  rule, the solved charge through every production is its charge.
* `Skeleton.PricedGrammar.partitionSource_three_of_forall_mult_eq_zero` — at such a
  rule, the third source of the accumulated charge is the third central
  moment of the charge under the rule's pricing row.

## Modeling decisions

* **Laws are outputs.** The rows are the priced grammar's output (the pricing of the solved
  charges) or the rows a cut pricing draws; the share gap is read at the output, with the identity
  `Cov_R(Γ̄(·), g) = Γ̄(R)·Gap^m_R(g)`. The vanishing of a
  covariance with a function constant on the rule's productions is another module's lemma
  (`Skeleton.pricedCov_eq_zero_of_forall_eq` of `ProductionAverages`), used here.
* **General charge, general shares.** The priced grammar carries a general positive charge and a
  general share vector; the statistic of the universal forms is any real production function.

## Scope

The accumulated-charge share-gap forms are stated at a priced grammar; at a cut law only the
universal forms are stated. Sources of order five or more are not given a closed form. The
terminal-rule readings are stated at a priced grammar only, and only at rules whose productions
carry no reference.

## Tags

cumulant, priced grammar, share gap, accumulated charge, cut law
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

namespace PricedGrammar

variable {G} [DecidableEq V]

/-- **The accumulated-charge sources in share-gap form.** At a priced grammar,
for the accumulated charge (`y = Γ̄(·)`, the solved charges through the
productions) at every rule `R`, with `d = Γ̄(·) − Γ̄(R)`: `b₂ = Γ̄(R)·Gap^m_R(Γ̄(·))`,
`b₃ = Γ̄(R)·Gap^m_R(d² + 3br₂)`, `b₄ = Γ̄(R)·Gap^m_R(Q₄) + 3·Var_R(br₂)` with
`Q₄ = d³ − 3·Var_R(Γ̄(·))·d + 6·d·(br₂ − ⟨br₂⟩_R) + 4·br₃`; and at a rule whose productions all
have the same solved charge through them, `b₂ = b₃ = 0` and `b₄ = 3·Var_R(br₂)`. -/
theorem partitionSource_charge_shareGap (P : G.PricedGrammar) (R : V) :
    P.partitionSource P.charge 2 R =
        P.solvedCharge R
            * G.shareGap P.charge P.shares P.solvedCharge R (P.prodSolvedCharge R) ∧
      P.partitionSource P.charge 3 R =
        P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (fun p =>
          (P.prodSolvedCharge R p - P.solvedCharge R) ^ 2 + 3
              * P.offspringAggregate P.charge 2 R p) ∧
      P.partitionSource P.charge 4 R =
        P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (fun p =>
          (P.prodSolvedCharge R p - P.solvedCharge R) ^ 3 -
            3 * G.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) *
              (P.prodSolvedCharge R p - P.solvedCharge R) +
            6 * (P.prodSolvedCharge R p - P.solvedCharge R) *
              (P.offspringAggregate P.charge 2 R p -
                G.pricedAvg P.output R (P.offspringAggregate P.charge 2 R)) +
            4 * P.offspringAggregate P.charge 3 R p) +
          3 * G.pricedCov P.output R (P.offspringAggregate P.charge 2 R)
            (P.offspringAggregate P.charge 2 R) ∧
      ((∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) →
        P.partitionSource P.charge 2 R = 0 ∧ P.partitionSource P.charge 3 R = 0 ∧
        P.partitionSource P.charge 4 R = 3 * G.pricedCov P.output R
          (P.offspringAggregate P.charge 2 R) (P.offspringAggregate P.charge 2 R)) := by
  have hy : G.condStat P.output P.output_isProperLaw P.charge = P.prodSolvedCharge :=
    P.condStat_charge_eq_prodSolvedCharge
  have hQ1 : ∑ p, P.output R p = 1 := P.output_isProperLaw.2 R
  have hEw : G.pricedAvg P.output R (P.prodSolvedCharge R) = P.solvedCharge R :=
    P.isChargedCoherent_output.expect_prodCharge R
  have hgap := P.pricedCov_prodSolvedCharge_eq_shareGap R
  have h2 : P.partitionSource P.charge 2 R =
      G.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) := by
    rw [partitionSource_eq, Skeleton.partitionSource_eq, partitionSourceOf_two, hy]
  have h3 : P.partitionSource P.charge 3 R =
      G.pricedCov P.output R (P.prodSolvedCharge R) (fun p =>
        (P.prodSolvedCharge R p - P.solvedCharge R) ^ 2 + 3
            * P.offspringAggregate P.charge 2 R p) := by
    rw [partitionSource_eq, Skeleton.partitionSource_eq,
      partitionSourceOf_three _ _ _ _ _ hQ1, hy, productionCentralThird_eq_pricedCov G _ R _ _ hEw,
      pricedCov_add_right, pricedCov_const_mul_right]
    rfl
  have h4 : P.partitionSource P.charge 4 R =
      G.pricedCov P.output R (P.prodSolvedCharge R) (fun p =>
          (P.prodSolvedCharge R p - P.solvedCharge R) ^ 3 -
            3 * G.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) *
              (P.prodSolvedCharge R p - P.solvedCharge R) +
            6 * (P.prodSolvedCharge R p - P.solvedCharge R) *
              (P.offspringAggregate P.charge 2 R p -
                G.pricedAvg P.output R (P.offspringAggregate P.charge 2 R)) +
            4 * P.offspringAggregate P.charge 3 R p) +
          3 * G.pricedCov P.output R (P.offspringAggregate P.charge 2 R)
            (P.offspringAggregate P.charge 2 R) := by
    rw [partitionSource_eq, Skeleton.partitionSource_eq, partitionSourceOf_four, hy,
      ← fourth_cumulant_combination_eq_pricedCov G _ R hQ1 _ _ _ hEw]
    simp only [offspringAggregate_eq]
    ring
  refine ⟨by rw [h2, hgap], by rw [h3, hgap], by rw [h4, hgap], fun hw => ?_⟩
  have h0 := G.pricedCov_eq_zero_of_forall_eq P.output R hQ1 hw
  exact ⟨by rw [h2, h0], by rw [h3, h0], by rw [h4, h0, zero_add]⟩

/-- **`I − M` is invertible at a priced grammar.** On a skeleton, at every priced
grammar, `I − M` is invertible (`M` the mean matrix of the pricing output). -/
theorem isUnit_one_sub_meanMat (P : G.PricedGrammar) :
    IsUnit (1 - P.meanMat) :=
  (P.statistic_moment_system P.charge P.charge).2.2.1

/-- **The cumulant system of a priced grammar.** On a skeleton, at every priced
grammar, for every real statistic `f` and every order `k ≥ 2` the cumulant vector solves
`(I − M)·cum_k = b_k`. -/
theorem one_sub_meanMat_mulVec_cumulantVector (P : G.PricedGrammar)
    (f : G.ProdFun) {k : ℕ} (hk : 2 ≤ k) :
    (1 - P.meanMat) *ᵥ P.cumulantVector f k = P.partitionSource f k :=
  G.one_sub_meanMatrix_mulVec_cumulantVector P.output_isProperLaw
    (P.isSubcriticalLaw_output) f hk

/-- **The low-order sources of a priced grammar.** On a skeleton, at every priced
grammar and every rule, the sources of orders two, three and four are, in row cumulants of
`y = y^f` and the offspring aggregates `br_j`, `b₂ = Var_R(y)`, `b₃ = μ₃(y) + 3·Cov_R(y, br₂)`,
`b₄ = κ₄(y) + 6·κ(y, y, br₂) + 3·Var_R(br₂) + 4·Cov_R(y, br₃)`. -/
theorem partitionSource_eq_rowCumulants (P : G.PricedGrammar)
    (f : G.ProdFun) (R : V) :
    P.partitionSource f 2 R = G.pricedCov P.output R (P.condStat f R) (P.condStat f R) ∧
      P.partitionSource f 3 R = G.productionCentralThird P.output R (P.condStat f R) +
        3 * G.pricedCov P.output R (P.condStat f R) (P.offspringAggregate f 2 R) ∧
      P.partitionSource f 4 R =
        G.rowJointCumulant P.output R (fun _ : Fin 4 => P.condStat f R) +
          6 * G.rowJointCumulant P.output R
            ![P.condStat f R, P.condStat f R, P.offspringAggregate f 2 R] +
          3 * G.pricedCov P.output R (P.offspringAggregate f 2 R) (P.offspringAggregate f 2 R) +
          4 * G.pricedCov P.output R (P.condStat f R) (P.offspringAggregate f 3 R) :=
  ⟨G.partitionSourceOf_two P.output (P.condStat f) (P.offspringAggregate f) R,
    G.partitionSourceOf_three P.output (P.condStat f) (P.offspringAggregate f) R
      (P.output_isProperLaw.2 R),
    G.partitionSourceOf_four P.output (P.condStat f) (P.offspringAggregate f) R⟩

end PricedGrammar

namespace CutPricing

variable {G} [DecidableEq V]

/-- **`I − M` is invertible at a cut law.** On a skeleton, at the rows every cut
pricing draws, `I − M` is invertible (`M` the drawn mean matrix). -/
theorem isUnit_one_sub_drawnMean (cp : G.CutPricing) :
    IsUnit (1 - cp.drawnMean) :=
  (cp.drawn_statistic_moment_system 0 0).2.2.1

/-- **The cumulant system of a cut law.** On a skeleton, at the rows every cut
pricing draws, for every real statistic and every order `k ≥ 2` the cumulant vector solves
`(I − M)·cum_k = b_k`. -/
theorem one_sub_drawnMean_mulVec_cumulantVector (cp : G.CutPricing)
    (f : G.ProdFun) {k : ℕ} (hk : 2 ≤ k) :
    (1 - cp.drawnMean) *ᵥ G.cumulantVector cp.drawnRows cp.output_isProperLaw f k =
      G.partitionSource cp.drawnRows cp.output_isProperLaw f k :=
  G.one_sub_meanMatrix_mulVec_cumulantVector cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) f hk

/-- **The low-order sources of a cut law.** On a skeleton, at the rows every cut
pricing draws, at every rule the sources of orders two, three and four take their universal
row-cumulant forms. -/
theorem drawn_partitionSource_eq_rowCumulants (cp : G.CutPricing)
    (f : G.ProdFun) (R : V) :
    G.partitionSource cp.drawnRows cp.output_isProperLaw f 2 R =
        G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
          (G.condStat cp.drawnRows cp.output_isProperLaw f R) ∧
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 3 R =
        G.productionCentralThird cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f
            R) +
          3 * G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
            (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R) ∧
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 4 R =
        G.rowJointCumulant cp.drawnRows R
            (fun _ : Fin 4 => G.condStat cp.drawnRows cp.output_isProperLaw f R) +
          6 * G.rowJointCumulant cp.drawnRows R
            ![G.condStat cp.drawnRows cp.output_isProperLaw f R,
              G.condStat cp.drawnRows cp.output_isProperLaw f R,
              G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R] +
          3 * G.pricedCov cp.drawnRows R (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f
              2 R)
            (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R) +
          4 * G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
            (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 3 R) :=
  ⟨G.partitionSourceOf_two cp.drawnRows (G.condStat cp.drawnRows cp.output_isProperLaw f)
      (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f) R,
    G.partitionSourceOf_three cp.drawnRows (G.condStat cp.drawnRows cp.output_isProperLaw f)
      (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f) R
      (cp.output_isProperLaw.2 R),
    G.partitionSourceOf_four cp.drawnRows (G.condStat cp.drawnRows cp.output_isProperLaw f)
      (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f) R⟩

end CutPricing

open Matrix in
/-- **At a terminal rule the cumulant is its source.** On a skeleton, at a rule whose
productions carry no reference, the cumulant of order `k ≥ 2` of every statistic equals the
source of that order: the rule's row of the mean matrix vanishes. -/
theorem PricedGrammar.cumulantVector_eq_partitionSource_of_forall_mult_eq_zero {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) {R : V} (hR : ∀ (p : G.Production R) (S : V), G.mult R p S = (0 : ℕ))
    (f : G.ProdFun) {k : ℕ} (hk : (2 : ℕ) ≤ k) : P.cumulantVector f k R = P.partitionSource f k R :=
    by
  have h := congrFun (P.one_sub_meanMat_mulVec_cumulantVector f hk) R
  have hM : ∀ S, P.meanMat R S = 0 := by
    intro S
    rw [meanMat_eq, meanMat_apply]
    simp [hR]
  rw [← h, Matrix.mulVec, dotProduct, Finset.sum_eq_single R]
  · simp only [Matrix.sub_apply, hM, sub_zero, Matrix.one_apply_eq, one_mul]
  · intro S _ hS
    simp only [Matrix.sub_apply, hM, sub_zero, Matrix.one_apply_ne' hS, zero_mul]
  · simp

open Matrix in
/-- The offspring aggregate of a priced grammar vanishes at a rule whose productions carry no
reference. -/
theorem PricedGrammar.offspringAggregate_eq_zero_of_forall_mult_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S = (0 : ℕ)) (f : G.ProdFun) (j : ℕ) (p :
        G.Production R) :
    P.offspringAggregate f j R p = (0 : ℝ) := by
  rw [offspringAggregate_eq, offspringAggregate_apply]
  simp [hR]

open Matrix in
/-- At a rule whose productions carry no reference, the solved charge of a priced grammar through a
production is its charge. -/
theorem PricedGrammar.prodSolvedCharge_eq_charge_of_forall_mult_eq_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) {R : V}
    (hR : ∀ (p : G.Production R) (S : V),
        G.mult R p S = (0 : ℕ)) (p : G.Production R) : P.prodSolvedCharge R p =
    P.charge R p := by
  rw [prodSolvedCharge_eq, prodChargeFun_apply]
  simp [hR]

open Matrix in
/-- **The third source at a terminal rule.** On a skeleton, at a rule whose
productions carry no reference, the third source of the accumulated charge is the third central
moment of the charge under the rule's pricing row. -/
theorem PricedGrammar.partitionSource_three_of_forall_mult_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (P : G.PricedGrammar) {R : V} (hR : ∀ (p : G.Production R) (S : V), G.mult R p S = (0 : ℕ)) :
    P.partitionSource P.charge (3 : ℕ) R = G.productionCentralThird P.output R (P.charge R) := by
  rw [(partitionSource_eq_rowCumulants P P.charge R).2.1,
    condStat_charge_eq_prodSolvedCharge P]
  have hb : P.offspringAggregate P.charge 2 R = fun _ => 0 :=
    funext (offspringAggregate_eq_zero_of_forall_mult_eq_zero P hR P.charge 2)
  have hw : P.prodSolvedCharge R = P.charge R :=
    funext (prodSolvedCharge_eq_charge_of_forall_mult_eq_zero P hR)
  rw [hb, hw]
  simp [pricedCov, pricedAvg]

end Skeleton

end PricedGrammars
