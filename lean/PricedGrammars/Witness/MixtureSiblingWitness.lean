/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Covariance
public import PricedGrammars.Witness.AnnotatedSiblingWitness
public import PricedGrammars.Witness.TwoLeafWitness
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.InformationTheory.KullbackLeiblerDiscrete
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.HandOnSafety

/-!
# Witnesses: a mixture of two pricings with dependent siblings, and one that is a pricing

Two labelled witnesses on concrete grammars, both at the unit charge.

**Dependent siblings.** On `s → ⟨R⟩⟨R⟩`, `R → a | a'` (`AnnotatedSiblingWitness.skeleton`), the
share vectors `(2/5, 8/5)` and `(8/5, 2/5)` at `R` (share `1` at `s`) price `R` at the rows
`(1/5, 4/5)` and `(4/5, 1/5)`. Mix the two derivation laws from `s` half and half. The productions
applied at the two children of the root then have the joint law `17/50` on the diagonal and `4/25`
off it, margins `(1/2, 1/2)`, covariance `9/100 = λ(1 − λ)(4/5 − 1/5)²` at `λ = 1/2`, and sibling
mutual information `(17 ln 17 + 49 ln 2 − 50 ln 5)/25 ≈ 0.06628` nats; every derivation law of
proper rows on this skeleton has zero.

**A mixture that is a pricing.** On `s → a | a'` (`ReplicatingDivergenceWitness.divGraph`), every
proper strictly positive row is the pricing output of exactly one share vector at every positive
charge; the rows `(1/5, 4/5)` and `(4/5, 1/5)` are pricing outputs at the unit charge, and their
half-half mixture, both as rows and as derivation laws, is the equal-share pricing `(1/2, 1/2)`.

## Main definitions

* `MixtureSiblingWitness.shares` — the share vector `1` at `s`, `(x, 2 − x)` at `R`.
* `MixtureSiblingWitness.rowLaw` — the law of the production index at `R` under given rows.
* `MixtureSiblingWitness.mixMass` — the joint masses `17/50`, `4/25` of the mixture.
* `MixtureSiblingWitness.row` — the row `(x, 1 − x)` on `s → a | a'`.

## Main results

* `MixtureSiblingWitness.chart_shares_one` — at the unit charge and `0 < x < 2`, the pricing
  output at `R` is half the share.
* `MixtureSiblingWitness.map_pair_derivationMeasure` — under proper subcritical rows of the
  skeleton, the two child productions are independent with the law of the row of `R`.
* `MixtureSiblingWitness.log_closed_form`, `log_closed_form_bounds` — the closed form of the
  mutual information and `0.0662 < MI < 0.0663`.
* `MixtureSiblingWitness.mixture_sibling_witness` — the first witness in one statement.
* `MixtureSiblingWitness.mixture_pricing_witness` — the second witness in one statement.

## Modeling decisions

* **The mixtures are measures named by a formula** (`ofReal (1/2) • μ_1 + ofReal (1/2) • μ_2`),
  or, in the second witness, the pointwise half-half combination of two rows stated as an
  identity; nothing is installed. The two pricings are the `chart` at the unit charge.
* **The readings** are the `AnnotatedSiblingWitness.child` (the index of the production
  applied at a child of the root, as a real number) and the pre-order-first node applying
  `s → ⟨R⟩⟨R⟩`, which is the root of every derivation, so the selection event is everything.
* **Covariance** is Mathlib's `covariance`; the mutual information is Mathlib's `klDiv`, evaluated
  on the four points `{0, 1}²` by `InformationTheory.klDiv_finsetSum_ofReal_smul_dirac`; the
  logarithms are bracketed by partial sums of the series of `log (1 − x)`.
* **Subcriticality on `s → a | a'`** holds for every nonnegative rows: no production references a
  rule (`isSubcriticalLaw_divGraph`).

## Scope

Two concrete grammars at the unit charge, labelled witnesses: the first shows that an arithmetic
mixture CAN carry sibling dependence no pricing of the skeleton carries, the second that a
mixture CAN be a pricing. Which mixtures of two pricing outputs are the law of a proper row
assignment, beyond the general obstruction of `Skeleton.mixture_not_singleton_eq_prob`,
is not addressed.

## Tags

arithmetic mixture, sibling mutual information, covariance, witness, Kullback–Leibler divergence
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace MixtureSiblingWitness

open Skeleton AnnotatedSiblingWitness

/-! ### The skeleton `s → ⟨R⟩⟨R⟩`, `R → a | a'` -/

/-- The share vector `1` at `s` and `(x, 2 - x)` on `(a, a')` of `s → ⟨R⟩⟨R⟩`, `R → a | a'`; it is a
share vector for `0 < x < 2`. -/
noncomputable def shares (x : ℝ) : skeleton.ProdFun :=
  fun R p => if R = 0 then 1 else
    if (((show Fin (![1, 2] R) from p) : ℕ) = 0) then x else 2 - x

/-- The unit charge of `s → ⟨R⟩⟨R⟩`, `R → a | a'` is positive. -/
theorem unitCharge_pos : skeleton.IsPositiveCharge skeleton.unitCharge := fun _ _ => one_pos

/-- A sum over the productions of `R` in `s → ⟨R⟩⟨R⟩`, `R → a | a'`. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ q, f q = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two f

/-- A sum over the productions of `s` in `s → ⟨R⟩⟨R⟩`, `R → a | a'`. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ q, f q = f startProd :=
  Fin.sum_univ_one f

/-- The shares `(x, 2 - x)`, `0 < x < 2`, at `R`, with `1` at `s`, form a share vector of
`s → ⟨R⟩⟨R⟩`, `R → a | a'`. -/
theorem isShareVector_shares {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    skeleton.IsShareVector (shares x) := by
  refine ⟨Fin.forall_fin_two.mpr ⟨fun _ => by simp [shares], fun p => ?_⟩,
    fun R => ?_⟩
  · fin_cases p <;> simp [shares] <;> linarith
  · revert R
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [sum_production_zero, show skeleton.n 0 = 1 from Fintype.card_fin 1]
      simp [shares]
    · rw [sum_production_one, show skeleton.n 1 = 2 from Fintype.card_fin 2]
      simp [shares]

/-- The solved charges at the unit charge: `3` at `s`, `1` at `R`. Here the grammar is `s → ⟨R⟩⟨R⟩`,
`R → a | a'`, with shares `1` at `s` and `(x, 2 - x)` at `R`, `0 < x < 2`. -/
theorem chargedLfp_shares {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    skeleton.chargedLfp skeleton.unitCharge (shares x) = ![3, 1] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      unitCharge_pos
    (isShareVector_shares hx0 hx2).1 ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R <;> norm_num
  · revert R
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [chargedPhiAtShares, prodCharge, show skeleton.n 0 = 1 from Fintype.card_fin 1]
      rw [sum_production_zero]
      simp [shares, skeleton, unitCharge]
      norm_num
    · simp only [chargedPhiAtShares, prodCharge, show skeleton.n 1 = 2 from Fintype.card_fin 2]
      rw [sum_production_one]
      simp [shares, skeleton, unitCharge]

/-- The pricing output at `R` is half the share. Here the grammar is `s → ⟨R⟩⟨R⟩`, `R → a | a'`, at
the unit charge, with shares `1` at `s` and `(x, 2 - x)` at `R`, `0 < x < 2`. -/
theorem chart_shares_one {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) (q : skeleton.Production 1) :
    skeleton.chart skeleton.unitCharge (shares x) 1 q = shares x 1 q / 2 := by
  rw [chart_eq, chargedLfp_shares hx0 hx2, pricingOutput_apply,
    show skeleton.n 1 = 2 from Fintype.card_fin 2]
  simp [prodCharge, skeleton, unitCharge]

/-- The pricing outputs of the two productions at `R`, at the unit charge and the shares
`(x, 2 - x)` with `0 < x < 2`, are `x / 2` and `(2 - x) / 2`. -/
private theorem chart_shares_one_zero_and_one {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    skeleton.chart skeleton.unitCharge (shares x) 1 (0 : Fin 2) = x / 2 ∧
      skeleton.chart skeleton.unitCharge (shares x) 1 (1 : Fin 2) = (2 - x) / 2 :=
  ⟨(chart_shares_one hx0 hx2 (0 : Fin 2)).trans (by simp [shares]),
    (chart_shares_one hx0 hx2 (1 : Fin 2)).trans (by simp [shares])⟩

/-! ### The laws of the two children of the root -/

/-- The law of the production index at `R` under rows `Q` of `s → ⟨R⟩⟨R⟩`, `R → a | a'`: mass
`Q(a|R)` at `0`, `Q(a'|R)` at `1`, on the real line; a negative entry gives mass `0`. -/
noncomputable def rowLaw (Q : skeleton.ProdFun) : Measure ℝ :=
  ∑ q : Fin 2, ENNReal.ofReal (Q 1 q) • Measure.dirac ((q : ℕ) : ℝ)

/-- Under proper subcritical rows of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, the production index at the root of
a derivation from `R` has the law of the row of `R`. -/
theorem map_childProd_derivationMeasure (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) :
    (skeleton.derivationMeasure Q hQ 1).map (fun w => childProd ⟨1, w⟩) = rowLaw Q := by
  have key : ∀ q : Fin 2, (ENNReal.ofReal (Q 1 q) • (skeleton.offspringMeasure Q hQ
      (show skeleton.Production 1 from q)).map (assembleNode (show skeleton.Production 1 from
          q))).map
        (fun w => childProd ⟨1, w⟩) =
      ENNReal.ofReal (Q 1 q) • Measure.dirac ((q : ℕ) : ℝ) := by
    intro q
    rw [Measure.map_smul, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hconst : ((fun w => childProd ⟨1, w⟩) ∘
        assembleNode (G := skeleton) (show skeleton.Production 1 from q)) =
        fun _ => ((q : ℕ) : ℝ) := by
      funext b
      rfl
    have := isProbabilityMeasure_offspringMeasure hQ hsub (show skeleton.Production 1 from q)
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  rw [derivationMeasure_eq_sum_map hQ hsub,
    Measure.map_finset_sum' Measurable.of_discrete.aemeasurable, rowLaw, sum_production_one,
    Fin.sum_univ_two, key, key]

/-- Under proper subcritical rows of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, the production applied at each
child of the root has the law of the row of `R`. -/
theorem map_child_derivationMeasure (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) (k : Fin 2) :
    (skeleton.derivationMeasure Q hQ 0).map (child k) = rowLaw Q := by
  have := isProbabilityMeasure_derivationMeasure hQ hsub 0
  have hE : skeleton.derivationMeasure Q hQ 0
      (skeleton.selectedApplies (skeleton.preorderSelection 0 startProd) startProd) ≠ 0 := by
    rw [selectedApplies_eq_univ, measure_univ]
    exact one_ne_zero
  have h := map_selectedChild_cond Q hQ _ startProd hE (ref k)
  rw [selectedApplies_eq_univ, cond_univ] at h
  have hc : child k = childProd ∘ skeleton.selectedChild
      (skeleton.preorderSelection 0 startProd) (ref k) := rfl
  rw [hc, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, h,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact map_childProd_derivationMeasure Q hQ hsub

/-- Under proper subcritical rows of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, the productions applied at the two
children of the root are independent, each with the law of the row of `R`. -/
theorem map_pair_derivationMeasure (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) :
    (skeleton.derivationMeasure Q hQ 0).map (fun τ => (child 0 τ, child 1 τ)) =
      (rowLaw Q).prod (rowLaw Q) := by
  have := isProbabilityMeasure_derivationMeasure hQ hsub 0
  have hE : skeleton.derivationMeasure Q hQ 0
      (skeleton.selectedApplies (skeleton.preorderSelection 0 startProd) startProd) ≠ 0 := by
    rw [selectedApplies_eq_univ, measure_univ]
    exact one_ne_zero
  have hind := (indepFun_selectedChild_cond Q hQ _ startProd hE ref_ne).comp
    (Measurable.of_discrete (f := childProd)) (Measurable.of_discrete (f := childProd))
  rw [selectedApplies_eq_univ, cond_univ] at hind
  have hmap : (skeleton.derivationMeasure Q hQ 0).map (fun τ => (child 0 τ, child 1 τ)) =
      ((skeleton.derivationMeasure Q hQ 0).map (child 0)).prod
        ((skeleton.derivationMeasure Q hQ 0).map (child 1)) :=
    (indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mp hind
  rw [hmap, map_child_derivationMeasure Q hQ hsub, map_child_derivationMeasure Q hQ hsub]

/-! ### The mixture of the two pricings -/

/-- The joint masses of the two child productions under the half-half mixture of the derivation laws
from `s` at the rows `(1/5, 4/5)` and `(4/5, 1/5)` at `R`: `17/50` on the diagonal, `4/25` off it.
-/
noncomputable def mixMass (q : Fin 2 × Fin 2) : ℝ := if q.1 = q.2 then 17 / 50 else 4 / 25

/-- The joint masses `17/50`, `4/25` of the mixture are nonnegative. -/
theorem mixMass_nonneg (q : Fin 2 × Fin 2) : 0 ≤ mixMass q := by
  unfold mixMass
  split_ifs <;> norm_num

/-- The closed form of the sibling mutual information of the mixture:
`(17/25) ln(34/25) + (8/25) ln(16/25) = (17 ln 17 + 49 ln 2 − 50 ln 5)/25`. -/
theorem log_closed_form :
    (17 / 25 : ℝ) * Real.log (34 / 25) + 8 / 25 * Real.log (16 / 25) =
      (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 := by
  have e1 : Real.log (34 / 25) = Real.log 17 + Real.log 2 - 2 * Real.log 5 := by
    rw [show (34 / 25 : ℝ) = 17 * 2 / 5 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (16 / 25) = 4 * Real.log 2 - 2 * Real.log 5 := by
    rw [show (16 / 25 : ℝ) = 2 ^ 4 / 5 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e1, e2]
  ring

/-- `0.0662 < MI < 0.0663` for `MI = (17 ln 17 + 49 ln 2 − 50 ln 5)/25`, the sibling mutual
information of the mixture: the logarithms are bracketed by partial sums of the series of
`log (1 - x)`. -/
theorem log_closed_form_bounds :
    (0.0662 : ℝ) < (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 ∧
      (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 < 0.0663 := by
  rw [← log_closed_form]
  have hA : Real.log (34 / 25) = -Real.log (1 - 9 / 34) := by
    rw [← Real.log_inv]
    norm_num
  have hB : Real.log (16 / 25) = Real.log (1 - 9 / 25) := by norm_num
  have eA := Real.abs_log_sub_add_sum_range_le (show |(9 / 34 : ℝ)| < 1 by norm_num) 10
  have eB := Real.abs_log_sub_add_sum_range_le (show |(9 / 25 : ℝ)| < 1 by norm_num) 14
  rw [abs_le] at eA eB
  rw [hA, hB]
  generalize Real.log (1 - 9 / 34) = A at eA ⊢
  generalize Real.log (1 - 9 / 25) = B at eB ⊢
  norm_num [Finset.sum_range_succ] at eA eB
  constructor <;> linarith [eA.1, eA.2, eB.1, eB.2]

/-- **The arithmetic mixture of two pricings has dependent siblings.** On `s → ⟨R⟩⟨R⟩`, `R → a | a'`
at the unit charge, the shares `(2/5, 8/5)` and `(8/5, 2/5)` at `R`, with `1` at `s`, are share
vectors priced at the rows `(1/5, 4/5)` and `(4/5, 1/5)`; under the half-half mixture `ν` of their
derivation laws from `s`, the child productions of the root have joint law `17/50` on the diagonal
and `4/25` off it, margins `1/2`, covariance `9/100`, and sibling mutual information
`(17 ln 17 + 49 ln 2 − 50 ln 5)/25 ∈ (0.0662, 0.0663)` nats, while every derivation law of proper
rows has sibling mutual information zero. -/
theorem mixture_sibling_witness :
    skeleton.IsShareVector (shares (2 / 5)) ∧
    skeleton.IsShareVector (shares (8 / 5)) ∧
    skeleton.chart skeleton.unitCharge (shares (2 / 5)) 1 (0 : Fin 2) = 1 / 5 ∧
    skeleton.chart skeleton.unitCharge (shares (2 / 5)) 1 (1 : Fin 2) = 4 / 5 ∧
    skeleton.chart skeleton.unitCharge (shares (8 / 5)) 1 (0 : Fin 2) = 4 / 5 ∧
    skeleton.chart skeleton.unitCharge (shares (8 / 5)) 1 (1 : Fin 2) = 1 / 5 ∧
    ∃ (hP : skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge (shares (2 / 5))))
      (hQ : skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge (shares (8 / 5)))),
      let ν : Measure (skeleton.Derivation 0) :=
        ENNReal.ofReal (1 / 2) • skeleton.derivationMeasure _ hP 0 +
          ENNReal.ofReal (1 / 2) • skeleton.derivationMeasure _ hQ 0
      ν.map (fun τ => (child 0 τ, child 1 τ)) {(0, 0)} = 17 / 50 ∧
      ν.map (fun τ => (child 0 τ, child 1 τ)) {(1, 1)} = 17 / 50 ∧
      ν.map (fun τ => (child 0 τ, child 1 τ)) {(0, 1)} = 4 / 25 ∧
      ν.map (fun τ => (child 0 τ, child 1 τ)) {(1, 0)} = 4 / 25 ∧
      (∀ k : Fin 2, ν.map (child k) {0} = 1 / 2 ∧ ν.map (child k) {1} = 1 / 2) ∧
      covariance (child 0) (child 1) ν = 9 / 100 ∧
      (9 / 100 : ℝ) = 1 / 2 * (1 - 1 / 2) * (4 / 5 - 1 / 5) ^ 2 ∧
      skeleton.siblingMutualInfo ν (skeleton.preorderSelection 0 startProd) startProd (ref 0)
          (ref 1) childProd childProd =
        ENNReal.ofReal ((17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25) ∧
      (17 / 25 : ℝ) * Real.log (34 / 25) + 8 / 25 * Real.log (16 / 25) =
        (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 ∧
      (0.0662 : ℝ) < (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 ∧
      (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 < 0.0663 ∧
      ∀ (Q' : skeleton.ProdFun) (hQ'p : skeleton.IsProperLaw Q'),
        skeleton.siblingMutualInfo (skeleton.derivationMeasure Q' hQ'p 0)
          (skeleton.preorderSelection 0 startProd) startProd (ref 0) (ref 1) childProd
          childProd = 0 := by
  have hm2 := isShareVector_shares (x := 2 / 5) (by norm_num) (by norm_num)
  have hm8 := isShareVector_shares (x := 8 / 5) (by norm_num) (by norm_num)
  obtain ⟨hPp, -, hPs⟩ :=
    ChargedChartBijection.chart_mem skeleton_productive unitCharge_pos hm2
  obtain ⟨hQp, -, hQs⟩ :=
    ChargedChartBijection.chart_mem skeleton_productive unitCharge_pos hm8
  set P := skeleton.chart skeleton.unitCharge (shares (2 / 5)) with hPdef
  set Q := skeleton.chart skeleton.unitCharge (shares (8 / 5)) with hQdef
  obtain ⟨p0, p1⟩ := chart_shares_one_zero_and_one (x := 2 / 5) (by norm_num) (by norm_num)
  obtain ⟨q0, q1⟩ := chart_shares_one_zero_and_one (x := 8 / 5) (by norm_num) (by norm_num)
  have hP0 : P 1 (0 : Fin 2) = 1 / 5 := p0.trans (by norm_num)
  have hP1 : P 1 (1 : Fin 2) = 4 / 5 := p1.trans (by norm_num)
  have hQ0 : Q 1 (0 : Fin 2) = 4 / 5 := q0.trans (by norm_num)
  have hQ1 : Q 1 (1 : Fin 2) = 1 / 5 := q1.trans (by norm_num)
  refine ⟨hm2, hm8, hP0, hP1, hQ0, hQ1, hPp, hQp, ?_⟩
  intro ν
  have hPn : ∀ q : Fin 2, 0 ≤ P 1 q := fun q => hPp.1 1 q
  have hQn : ∀ q : Fin 2, 0 ≤ Q 1 q := fun q => hQp.1 1 q
  have := isProbabilityMeasure_derivationMeasure hPp hPs 0
  have := isProbabilityMeasure_derivationMeasure hQp hQs 0
  have hνprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hJ : ν.map (fun τ => (child 0 τ, child 1 τ)) =
      ∑ q : Fin 2 × Fin 2, ENNReal.ofReal (mixMass q) • Measure.dirac (pt q) := by
    simp only [ν]
    rw [Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
      map_pair_derivationMeasure P hPp hPs, map_pair_derivationMeasure Q hQp hQs, rowLaw, rowLaw,
      Measure.prod_finsetSum_ofReal_smul_dirac (fun q : Fin 2 => ((q : ℕ) : ℝ))
        (fun q : Fin 2 => ((q : ℕ) : ℝ)) hPn (fun q => P 1 q),
      Measure.prod_finsetSum_ofReal_smul_dirac (fun q : Fin 2 => ((q : ℕ) : ℝ))
        (fun q : Fin 2 => ((q : ℕ) : ℝ)) hQn (fun q => Q 1 q),
      Measure.smul_finsetSum_ofReal_smul_dirac_add _ (by norm_num) (by norm_num)
        (fun _ => mul_nonneg (hPn _) (hPn _)) (fun _ => mul_nonneg (hQn _) (hQn _))]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    obtain ⟨a, c⟩ := q
    fin_cases a <;> fin_cases c <;>
      simp only [one_div, Fin.isValue, Fin.zero_eta, Fin.mk_one, hP0, hP1, hQ0, hQ1, mixMass,
        zero_ne_one, one_ne_zero, ↓reduceIte] <;> norm_num
  have hM : ∀ k : Fin 2, ν.map (child k) =
      ∑ q : Fin 2, ENNReal.ofReal (1 / 2) • Measure.dirac ((q : ℕ) : ℝ) := by
    intro k
    simp only [ν]
    rw [Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
      map_child_derivationMeasure P hPp hPs, map_child_derivationMeasure Q hQp hQs, rowLaw,
      rowLaw, Measure.smul_finsetSum_ofReal_smul_dirac_add _ (by norm_num) (by norm_num) hPn hQn]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    fin_cases q <;> simp only [one_div, Fin.isValue, Fin.zero_eta, Fin.mk_one, hP0, hP1,
      hQ0, hQ1] <;>
      norm_num
  have ofReal_ratio : ∀ a b : ℕ, 0 < b → ENNReal.ofReal ((a : ℝ) / b) = (a : ℝ≥0∞) / b :=
    fun a b hb => by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
  have hpt : ∀ q : Fin 2 × Fin 2, ν.map (fun τ => (child 0 τ, child 1 τ)) {pt q} =
      ENNReal.ofReal (mixMass q) := fun q => by
    rw [hJ, Measure.finsetSum_smul_dirac_apply_singleton pt_injective]
  have hdiag : ENNReal.ofReal (17 / 50) = 17 / 50 := by
    have h := ofReal_ratio 17 50 (by norm_num)
    push_cast at h
    exact h
  have hoff : ENNReal.ofReal (4 / 25) = 4 / 25 := by
    have h := ofReal_ratio 4 25 (by norm_num)
    push_cast at h
    exact h
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    have h := ofReal_ratio 1 2 (by norm_num)
    push_cast at h
    exact h
  have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ∫ τ, f (child 0 τ, child 1 τ) ∂ν = ∑ q : Fin 2 × Fin 2, mixMass q * f (pt q) := by
    intro f hf
    rw [← integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable, hJ,
      integral_finsetSum_ofReal_smul_dirac _ mixMass_nonneg]
  have hmean0 : ∫ τ, child 0 τ ∂ν = 1 / 2 := by
    have h := hint Prod.fst continuous_fst
    simp only at h
    rw [h]
    simp only [mixMass, pt, ite_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, zero_ne_one, add_zero,
      one_ne_zero, Nat.mod_succ, Nat.cast_one, mul_one, zero_add, one_div]
    norm_num
  have hmean1 : ∫ τ, child 1 τ ∂ν = 1 / 2 := by
    have h := hint Prod.snd continuous_snd
    simp only at h
    rw [h]
    simp only [mixMass, pt, ite_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, ite_self, Nat.mod_succ,
      Nat.cast_one, mul_one, zero_add, zero_ne_one, ↓reduceIte, one_div]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, log_closed_form, log_closed_form_bounds.1,
    log_closed_form_bounds.2, fun Q' hQ'p =>
      siblingMutualInfo_derivationMeasure Q' hQ'p _ startProd ref_ne _ _⟩
  · have h := hpt (0, 0)
    simp only [pt, mixMass] at h
    simpa [hdiag] using h
  · have h := hpt (1, 1)
    simp only [pt, mixMass] at h
    simpa [hdiag] using h
  · have h := hpt (0, 1)
    simp only [pt, mixMass] at h
    simpa [hoff] using h
  · have h := hpt (1, 0)
    simp only [pt, mixMass] at h
    simpa [hoff] using h
  · intro k
    have hinj : Function.Injective fun q : Fin 2 => ((q : ℕ) : ℝ) :=
      fun a b h => Fin.ext (Nat.cast_injective h)
    have h0 := Measure.finsetSum_smul_dirac_apply_singleton hinj
      (fun _ => ENNReal.ofReal (1 / 2)) (0 : Fin 2)
    have h1 := Measure.finsetSum_smul_dirac_apply_singleton hinj
      (fun _ => ENNReal.ofReal (1 / 2)) (1 : Fin 2)
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    rw [hM k]
    exact ⟨h0.trans hhalf, h1.trans hhalf⟩
  · unfold covariance
    rw [hmean0, hmean1]
    have h := hint (fun z => (z.1 - 1 / 2) * (z.2 - 1 / 2)) (by fun_prop)
    simp only at h
    rw [h]
    simp only [mixMass, pt, one_div, ite_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_sub, mul_neg,
      Nat.mod_succ, Nat.cast_one, ↓reduceIte, neg_mul, neg_neg, zero_ne_one, one_ne_zero]
    norm_num
  · rw [siblingMutualInfo_eq, selectedApplies_eq_univ, cond_univ,
      SiblingInformation.mutualInfo_eq]
    change InformationTheory.klDiv (ν.map fun τ => (child 0 τ, child 1 τ))
      ((ν.map (child 0)).prod (ν.map (child 1))) = _
    rw [hJ, hM 0, hM 1, Measure.prod_finsetSum_ofReal_smul_dirac _ _ (fun _ => by norm_num) _]
    change InformationTheory.klDiv (∑ q : Fin 2 × Fin 2, ENNReal.ofReal (mixMass q) •
        Measure.dirac (pt q)) (∑ q : Fin 2 × Fin 2, ENNReal.ofReal (1 / 2 * (1 / 2)) •
        Measure.dirac (pt q)) = _
    rw [InformationTheory.klDiv_finsetSum_ofReal_smul_dirac pt_injective mixMass_nonneg
        (fun _ => by norm_num), ← log_closed_form]
    congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, mixMass]
    norm_num
    ring

/-! ### The one-rule grammar `s → a | a'` -/

open ReplicatingDivergenceWitness

/-- The row `(x, 1 - x)` on the two terminal productions of `s → a | a'`. -/
noncomputable def row (x : ℝ) : divGraph.ProdFun :=
  fun _ p => if ((show Fin 2 from p) = 0) then x else 1 - x

/-- The grammar `s → a | a'` is productive. -/
theorem divGraph_productive : divGraph.Productive := fun _ =>
  .step (0 : Fin 2) fun _ h => absurd rfl h

/-- Every nonnegative row assignment of `s → a | a'` is subcritical: no production references a
rule. -/
theorem isSubcriticalLaw_divGraph {Q : divGraph.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    divGraph.IsSubcriticalLaw Q :=
  isSubcriticalLaw_of_rankDecreasing hQ (rank := fun _ => 0) fun _ _ _ h => absurd rfl h

/-- The row `(x, 1 - x)` on `s → a | a'` is proper for `0 ≤ x ≤ 1`. -/
theorem isProperLaw_row {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : divGraph.IsProperLaw (row x) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · unfold row
    split_ifs <;> linarith
  · change ∑ p : Fin 2, row x R p = 1
    simp [row, Fin.sum_univ_two]

/-- The row `(x, 1 - x)` on `s → a | a'` is strictly positive for `0 < x < 1`. -/
theorem isPositiveLaw_row {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : divGraph.IsPositiveLaw (row x) :=
  fun _ p => by
    unfold row
    split_ifs <;> linarith

/-- **Not every mixture fails.** On `s → a | a'`, every proper strictly positive row is the
pricing output of exactly one share vector at every positive charge; the rows `(1/5, 4/5)` and
`(4/5, 1/5)` are distinct pricing outputs at the unit charge; their half-half combination is the
equal-share pricing `(1/2, 1/2)` at the unit charge, and the half-half mixture of their derivation
laws is the derivation law of `(1/2, 1/2)`. -/
theorem mixture_pricing_witness :
    (∀ γ : divGraph.ProdFun, divGraph.IsPositiveCharge γ →
      ∀ Q' : divGraph.ProdFun, divGraph.IsProperLaw Q' → divGraph.IsPositiveLaw Q' →
        ∃! m : divGraph.ProdFun, divGraph.IsShareVector m ∧ divGraph.chart γ m = Q') ∧
    (∃ m : divGraph.ProdFun, divGraph.IsShareVector m ∧
      divGraph.chart divGraph.unitCharge m = row (1 / 5)) ∧
    (∃ m : divGraph.ProdFun, divGraph.IsShareVector m ∧
      divGraph.chart divGraph.unitCharge m = row (4 / 5)) ∧
    row (1 / 5) ≠ row (4 / 5) ∧
    (fun R p => 1 / 2 * row (1 / 5) R p + 1 / 2 * row (4 / 5) R p) =
      divGraph.chart divGraph.unitCharge divGraph.equalShares ∧
    divGraph.chart divGraph.unitCharge divGraph.equalShares = row (1 / 2) ∧
    ∃ (h₁ : divGraph.IsProperLaw (row (1 / 5))) (h₂ : divGraph.IsProperLaw (row (4 / 5)))
      (h₃ : divGraph.IsProperLaw (row (1 / 2))),
      ENNReal.ofReal (1 / 2) • divGraph.derivationMeasure _ h₁ () +
          ENNReal.ofReal (1 / 2) • divGraph.derivationMeasure _ h₂ () =
        divGraph.derivationMeasure _ h₃ () := by
  have hbij : ∀ γ : divGraph.ProdFun, divGraph.IsPositiveCharge γ →
      ∀ Q' : divGraph.ProdFun, divGraph.IsProperLaw Q' → divGraph.IsPositiveLaw Q' →
        ∃! m : divGraph.ProdFun, divGraph.IsShareVector m ∧ divGraph.chart γ m = Q' :=
    fun γ hγ Q' hQ' hpos => existsUnique_chart_eq_of_isSubcriticalLaw (G := divGraph)
      divGraph_productive hQ' hpos (isSubcriticalLaw_divGraph hQ'.1) hγ
  have hunit : divGraph.IsPositiveCharge divGraph.unitCharge := fun _ _ => one_pos
  have h₁ := isProperLaw_row (x := 1 / 5) (by norm_num) (by norm_num)
  have h₂ := isProperLaw_row (x := 4 / 5) (by norm_num) (by norm_num)
  have h₃ := isProperLaw_row (x := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hbij, (hbij _ hunit _ h₁ (isPositiveLaw_row (by norm_num) (by norm_num))).exists,
    (hbij _ hunit _ h₂ (isPositiveLaw_row (by norm_num) (by norm_num))).exists, fun h => ?_,
    ?_, ?_, h₁, h₂, h₃, ?_⟩
  · have := congrFun (congrFun h ()) (0 : Fin 2)
    norm_num [row] at this
  · funext R p
    rw [chart_divGraph]
    unfold row
    split_ifs <;> norm_num
  · funext R p
    rw [chart_divGraph]
    unfold row
    split_ifs <;> norm_num
  · refine Measure.ext_iff_singleton.mpr fun τ => ?_
    cases τ with
    | node q ch =>
      have hz : ∀ S, divGraph.mult () q S = 0 := fun _ => rfl
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        RootConditioning.derivationMeasure_singleton _ h₁ (isSubcriticalLaw_divGraph h₁.1),
        RootConditioning.derivationMeasure_singleton _ h₂ (isSubcriticalLaw_divGraph h₂.1),
        RootConditioning.derivationMeasure_singleton _ h₃ (isSubcriticalLaw_divGraph h₃.1),
        Derivation.prob_node_of_mult_eq_zero _ _ hz,
        Derivation.prob_node_of_mult_eq_zero _ _ hz,
        Derivation.prob_node_of_mult_eq_zero _ _ hz,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (h₁.1 () q))
          (mul_nonneg (by norm_num) (h₂.1 () q))]
      congr 1
      unfold row
      split_ifs <;> norm_num

end MixtureSiblingWitness

end PricedGrammars
