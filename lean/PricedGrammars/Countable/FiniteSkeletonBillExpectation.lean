/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Pricing.EqualBill
public import PricedGrammars.Pricing.ThomsonEnergy
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.Pricing.ThomsonEquality

/-!
# The energy is the expected bill of a drawn tree

Draw a tree from a rule by a proper law `Q`: a production of the rule by its row, then
independently at every reference, without end if it comes to that. Every node pays its charge times
the use ratios `Q(p|R)·n_R/m_p` of the productions from the root down to it, its own included. The
total over the nodes is the *bill of the tree*. This module shows that the expected bill is the
energy of `Q`, for every proper law and with the infinite trees counted, and that under the pricing
output the bill is the solved charge on EVERY tree, finite or not.

## Main definitions

* `Skeleton.generationBill` — the part of the bill paid at one depth of the tree read from a
  production array.
* `Skeleton.treeBill` — the bill of that tree, the sum over all depths, in `[0, ∞]`.

## Main results

* `Skeleton.lintegral_treeBill` — under the production array of a proper law `Q`, the expectation
  of the bill of the tree from `s` is the energy `E_Q(s)`, in `[0, ∞]`.
* `Skeleton.treeBill_eq_ofReal_bill` — at a nonnegative charge, nonnegative shares and nonnegative
  rows the bill of the tree is, on a finished derivation, `Skeleton.bill`.
* `Skeleton.tsum_prob_mul_bill_le_energy` — at a nonnegative charge and nonnegative shares, for a
  proper law, the sum of the bills of the finished derivations, each times its probability, is at
  most the energy.
* `Skeleton.energy_eq_tsum_prob_mul_bill` — if moreover derivations from `s` finish with
  probability one, the energy is that sum.
* `Skeleton.treeBill_pricingOutput` — at a positive charge, positive unnormalised shares and a
  nonnegative fixed point `Γ` of the pricing map, the bill under the pricing output of every tree
  from `s`, finite or infinite, is `Γ(s)`: the solved charge of `s` on a productive skeleton.

## Modeling decisions

* A tree is read from a production array: one production of every rule at every address, drawn
  independently (`CountableSkeleton.ProperLaw.productionArrayLaw`). The array also holds
  productions at addresses that are no nodes; the bill does not read them.
* The bill of a tree and the energy are in `[0, ∞]`.
* The statement at the pricing output is about every array, not almost every one.
* Finishing with probability one is `Skeleton.extinctionVector Q s = 1`.

## Scope

* When derivations may fail to finish, only the bound of the finished sum by the energy is proved
  here. That sum can lie below the solved charge
  (`BillExpectationWitness.tsum_prob_mul_bill_lt_solvedCharge`).
* The variance of the bill is not treated.

## Tags

energy, bill, derivation tree, expectation, solved charge, branching process
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace ProductionSpace

/-- The discrete σ-algebra on the productions of a rule of a finite skeleton, that of its countable
skeleton: every set of productions is an event. -/
scoped instance instMeasurableSpaceProduction {V : Type*} [Fintype V] (G : Skeleton V) (R : V) :
    MeasurableSpace (G.Production R) :=
  CountableSkeleton.ProductionSpace.instMeasurableSpaceProduction G.toCountableSkeleton R

/-- The productions of a rule carry the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceProduction {V : Type*} [Fintype V] (G : Skeleton V)
    (R : V) : DiscreteMeasurableSpace (G.Production R) :=
  CountableSkeleton.ProductionSpace.instDiscreteMeasurableSpaceProduction G.toCountableSkeleton R

/-- The row of a proper law at a rule is a probability measure. -/
scoped instance instIsProbabilityMeasureProductionMeasure {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.toCountableSkeleton.ProperLaw) (R : V) : IsProbabilityMeasure (Q.productionMeasure R) :=
  CountableSkeleton.ProperLaw.isProbabilityMeasure_productionMeasure Q R

end ProductionSpace

open scoped ProductionSpace

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}

/-! ### The bill of a tree -/

/-- The bill of the last node of a line of rules and productions: the product of the use ratios
along the line times the charge of its last production. A use ratio is `0` where `m_p = 0`, and a
negative ratio or charge is read as `0`. -/
def lineBill (Q γ m : G.ProdFun) (n : ℕ) (l : Fin (n + 1) → Σ R, G.Production R) : ℝ≥0∞ :=
  (∏ k, ENNReal.ofReal (useRatio Q m (l k).1 (l k).2)) *
    ENNReal.ofReal (γ (l (Fin.last n)).1 (l (Fin.last n)).2)

/-- **The part of the bill paid at depth `n`** of the tree from `R` read from the production array
`ω`: the sum over the nodes of generation `n` of their charge times the use ratios from the root
down to them. A use ratio is `0` where `m_p = 0`, and a negative ratio or charge is read as `0`. -/
def generationBill (Q γ m : G.ProdFun) (n : ℕ) (R : V) (ω : Sample G.Production) : ℝ≥0∞ :=
  ∑ u ∈ generation G.toCountableSkeleton.mult n R ω, lineBill Q γ m n (ancestralLine n R ω u)

/-- **The bill of the tree** from `R` read from the production array `ω`, all depths counted, in
`[0, ∞]`; the tree may be infinite. A use ratio is `0` where `m_p = 0`, and a negative ratio or
charge is read as `0`. -/
def treeBill (Q γ m : G.ProdFun) (R : V) (ω : Sample G.Production) : ℝ≥0∞ :=
  ∑' n, generationBill Q γ m n R ω

/-- The bill of a line with a node put in front: the node's use ratio multiplies it. -/
theorem lineBill_cons (n : ℕ) (e : Σ R, G.Production R) (l : Fin (n + 1) → Σ R, G.Production R) :
    lineBill Q γ m (n + 1) (Fin.cons e l) =
      ENNReal.ofReal (useRatio Q m e.1 e.2) * lineBill Q γ m n l := by
  rw [lineBill, lineBill, Fin.prod_univ_succ, mul_assoc]
  rfl

/-- The root pays its use ratio times its charge. -/
theorem generationBill_zero (R : V) (ω : Sample G.Production) :
    generationBill Q γ m 0 R ω =
      ENNReal.ofReal (useRatio Q m R (ω [] R)) * ENNReal.ofReal (γ R (ω [] R)) := by
  simp only [generationBill, generation_zero, Finset.sum_singleton, lineBill,
    Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

/-- The bill at depth `n + 1` is the use ratio of the root times the bills at depth `n` of its
subtrees. -/
theorem generationBill_succ (n : ℕ) (R : V) (ω : Sample G.Production) :
    generationBill Q γ m (n + 1) R ω = ENNReal.ofReal (useRatio Q m R (ω [] R)) *
      ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
        generationBill Q γ m n c.1 (shift [c] ω) := by
  rw [generationBill, sum_generation_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [generationBill, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ancestralLine_cons, lineBill_cons]

/-- **The first step of the bill of a tree**: the root's use ratio times the sum of its charge and
the bills of the subtrees at its references. -/
theorem treeBill_eq (R : V) (ω : Sample G.Production) :
    treeBill Q γ m R ω = ENNReal.ofReal (useRatio Q m R (ω [] R)) *
      (ENNReal.ofReal (γ R (ω [] R)) + ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
        treeBill Q γ m c.1 (shift [c] ω)) := by
  rw [treeBill, tsum_eq_zero_add' ENNReal.summable, generationBill_zero, mul_add]
  simp only [generationBill_succ, treeBill]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]

/-- The part of the bill paid at one depth is a measurable function of the array. -/
theorem measurable_generationBill (n : ℕ) (R : V) :
    Measurable (generationBill Q γ m n R) := by
  have hany : ∀ f : (Σ R, G.Production R) → ℝ≥0∞, Measurable f :=
    fun f s _ => CountableSkeleton.measurableSet_sigmaProduction (G := G.toCountableSkeleton) _
  have hl : Measurable (lineBill Q γ m n) :=
    (Finset.measurable_prod _ fun k _ => (hany fun e => ENNReal.ofReal
      (useRatio Q m e.1 e.2)).comp (measurable_pi_apply k)).mul
        ((hany fun e => ENNReal.ofReal (γ e.1 e.2)).comp (measurable_pi_apply _))
  exact measurable_sum_generation (CountableSkeleton.measurableChildren_mult
    (G := G.toCountableSkeleton)) n R (h := fun u ω => lineBill Q γ m n (ancestralLine n R ω u))
      fun u => hl.comp (measurable_ancestralLine n R u)

/-! ### The expected bill -/

/-- A constant factor leaves the mean over ancestral lines. -/
theorem pathMean_const_mul (Q : G.toCountableSkeleton.ProperLaw) (a : ℝ≥0∞) (n : ℕ) (R : V)
    (F : (Fin (n + 1) → Σ R, G.Production R) → ℝ≥0∞) :
    pathMean G.toCountableSkeleton.mult Q.productionMeasure n R (fun l => a * F l) =
      a * pathMean G.toCountableSkeleton.mult Q.productionMeasure n R F := by
  induction n generalizing R with
  | zero => exact lintegral_const_mul a Measurable.of_discrete
  | succ n ih =>
    simp only [pathMean]
    rw [← lintegral_const_mul a Measurable.of_discrete]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun S => ?_
    rw [ih S fun l => F (Fin.cons ⟨R, x⟩ l)]
    ring

/-- **The energy is the expected bill.** For every proper law `Q`, at a charge `γ` and shares `m`
(a negative value is read as `0` on both sides): the expectation, under independent draws from the
rows of `Q`, of the bill of the tree from `R` is the energy of `Q` at `R`. Infinite trees are
counted, and both sides may be infinite. -/
theorem lintegral_treeBill (hQ : G.IsProperLaw Q) (R : V) :
    ∫⁻ ω, treeBill Q γ m R ω ∂(G.toProperLaw Q hQ).productionArrayLaw = G.energy Q γ m R := by
  set L := (G.toProperLaw Q hQ).productionArrayLaw with hL
  set e : ℕ → V → ℝ≥0∞ := fun n R => ∫⁻ ω, generationBill Q γ m n R ω ∂L with he
  have hlm : ∀ n, Measurable (lineBill (G := G) Q γ m n) := fun n => by
    have hany : ∀ f : (Σ R, G.Production R) → ℝ≥0∞, Measurable f :=
      fun f s _ => CountableSkeleton.measurableSet_sigmaProduction (G := G.toCountableSkeleton) _
    exact (Finset.measurable_prod _ fun k _ => (hany fun e => ENNReal.ofReal
      (useRatio Q m e.1 e.2)).comp (measurable_pi_apply k)).mul
        ((hany fun e => ENNReal.ofReal (γ e.1 e.2)).comp (measurable_pi_apply _))
  have hpm : ∀ n R, e n R = pathMean G.toCountableSkeleton.mult
      (G.toProperLaw Q hQ).productionMeasure n R (lineBill Q γ m n) := fun n R =>
    lintegral_sum_generation_ancestralLine _ CountableSkeleton.measurableChildren_mult n R (hlm n)
  have hcoef : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Q R p) *
      ENNReal.ofReal (useRatio Q m R p) = ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) := by
    intro R p
    rw [← ENNReal.ofReal_mul (hQ.1 R p), useRatio_apply]
    congr 1
    ring
  have he0 : ∀ R, e 0 R = ∑ p : G.Production R,
      ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p) := by
    intro R
    rw [hpm]
    simp only [pathMean]
    rw [CountableSkeleton.ProperLaw.lintegral_productionMeasure, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hcoef, mul_assoc, rows_toProperLaw]
    congr 1
    simp [lineBill]
  have hes : ∀ n R, e (n + 1) R = ∑ p : G.Production R,
      ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
        ∑ S, (G.mult R p S : ℝ≥0∞) * e n S := by
    intro n R
    rw [hpm]
    simp only [pathMean]
    rw [CountableSkeleton.ProperLaw.lintegral_productionMeasure, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hcoef, mul_assoc, rows_toProperLaw]
    congr 1
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (G.mult R p S : ℝ≥0∞) * _ = _ * ((G.mult R p S : ℝ≥0∞) * _)
    simp only [lineBill_cons]
    rw [pathMean_const_mul, hpm]
    exact mul_left_comm _ _ _
  have hT : ∀ R, ∫⁻ ω, treeBill Q γ m R ω ∂L = ∑' n, e n R := fun R =>
    lintegral_tsum fun n => (measurable_generationBill n R).aemeasurable
  rw [hT]
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    induction N generalizing R with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ', he0]
      simp only [hes]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      conv_rhs => rw [← G.energyStep_energy]
      unfold energyStep
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.mul_sum, ← mul_add, add_comm, Finset.sum_comm]
      gcongr with S _
      rw [← Finset.mul_sum]
      gcongr
      exact ih S
  · refine energy_le_of_energyStep_le (e := fun R => ∑' n, e n R) (fun R => le_of_eq ?_) R
    change _ = ∑' n, e n R
    rw [tsum_eq_zero_add' ENNReal.summable, he0]
    simp only [hes]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.sum_add_distrib]
    unfold energyStep
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.tsum_mul_left, ← mul_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [ENNReal.tsum_mul_left]

/-! ### Finished derivations -/

/-- **On a finished derivation the bill of the tree is the bill of the derivation.** Here the
charge, the shares and the rows are nonnegative. -/
theorem treeBill_eq_ofReal_bill (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (hQ : ∀ R p, 0 ≤ Q R p) {R : V} (τ : G.Derivation R) {ω : Sample G.Production}
    (hω : tree G.toCountableSkeleton.mult R ω = τ.toCountable.toTree) :
    treeBill Q γ m R ω = ENNReal.ofReal (bill Q γ m τ) := by
  induction τ generalizing ω with
  | @node R p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.tree_eq_toTree_node_iff] at hω
    obtain ⟨hp, hch⟩ := hω
    have hb : ∀ c : Σ S : V, Fin (G.mult R p S), 0 ≤ bill Q γ m (ch c.1 c.2) := fun c =>
      bill_nonneg hQ hγ hm _
    rw [treeBill_eq, hp, bill_node, ENNReal.ofReal_mul (useRatio_nonneg hQ hm R p),
      ENNReal.ofReal_add (hγ R p) (Finset.sum_nonneg fun c _ => hb c),
      ENNReal.ofReal_sum_of_nonneg fun c _ => hb c, sum_slots_eq_sum_support, Fintype.sum_sigma,
      ← sum_support_toCountableSkeleton p fun S i => ENNReal.ofReal (bill Q γ m (ch S i))]
    congr 2
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ?_
    exact ih S i (hch S i)

/-- The sum over the finished derivations of the probability times the bill, as an expectation over
the production arrays. Here `Q` is a proper law. -/
theorem tsum_prob_mul_bill_eq_lintegral (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * bill Q γ m τ) =
      ∫⁻ ω, (CountableSkeleton.finishedDerivation R ω).elim 0
        (fun τ => ENNReal.ofReal (bill Q γ m (Derivation.ofCountable τ)))
          ∂(G.toProperLaw Q hQ).productionArrayLaw := by
  rw [CountableSkeleton.lintegral_finishedDerivation, ← tsum_toCountable]
  refine tsum_congr fun τ => ?_
  rw [rows_toProperLaw, derivMass_toCountable hQ.1,
    ENNReal.ofReal_mul (Derivation.prob_nonneg hQ.1 τ)]
  congr 2
  rw [show Derivation.ofCountable τ.toCountable = τ from (G.toCountableDerivation R).left_inv τ]

/-- Where the tree is a finished derivation, its bill is the bill of that derivation. Here the
charge, the shares and the rows are nonnegative. -/
theorem elim_finishedDerivation_eq (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (hQ : ∀ R p, 0 ≤ Q R p) {R : V} {ω : Sample G.Production}
    {τ : G.toCountableSkeleton.Derivation R}
    (hω : CountableSkeleton.finishedDerivation R ω = some τ) :
    treeBill Q γ m R ω = ENNReal.ofReal (bill Q γ m (Derivation.ofCountable τ)) := by
  refine treeBill_eq_ofReal_bill hγ hm hQ _ ?_
  rw [show (Derivation.ofCountable τ).toCountable = τ from
    (G.toCountableDerivation R).right_inv τ]
  exact CountableSkeleton.finishedDerivation_eq_some_iff.1 hω

/-- **The finished derivations pay at most the energy.** At a nonnegative charge and nonnegative
shares, for every proper law: the sum over the finished derivations from `R` of the probability
times the bill is at most the energy, in `[0, ∞]`. -/
theorem tsum_prob_mul_bill_le_energy (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * bill Q γ m τ) ≤ G.energy Q γ m R := by
  rw [tsum_prob_mul_bill_eq_lintegral hQ, ← lintegral_treeBill hQ R]
  refine lintegral_mono fun ω => ?_
  cases hω : CountableSkeleton.finishedDerivation R ω with
  | none => exact zero_le
  | some τ => exact (elim_finishedDerivation_eq hγ hm hQ.1 hω).ge

/-- **The energy of a law whose derivations finish.** At a nonnegative charge and nonnegative
shares, if the derivations from `R` under the proper law `Q` finish with probability one, the
energy is the sum over the derivations from `R` of the probability times the bill, in `[0, ∞]`. -/
theorem energy_eq_tsum_prob_mul_bill (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (hQ : G.IsProperLaw Q) {R : V} (hfin : G.extinctionVector Q R = 1) :
    G.energy Q γ m R = ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * bill Q γ m τ) := by
  rw [tsum_prob_mul_bill_eq_lintegral hQ, ← lintegral_treeBill hQ R]
  have h1 : (G.toProperLaw Q hQ).productionArrayLaw
      (Extinct G.toCountableSkeleton.mult R) = 1 := by
    rw [CountableSkeleton.productionArrayLaw_extinct, rows_toProperLaw,
      extinctionVector_toCountableSkeleton hQ]
    change ENNReal.ofReal (G.extinctionVector Q R) = 1
    rw [hfin, ENNReal.ofReal_one]
  have h2 : ∀ᵐ ω ∂(G.toProperLaw Q hQ).productionArrayLaw,
      ω ∈ Extinct G.toCountableSkeleton.mult R :=
    have : IsProbabilityMeasure (G.toProperLaw Q hQ).productionArrayLaw :=
      inferInstanceAs (IsProbabilityMeasure (markArrayLaw (G.toProperLaw Q hQ).productionMeasure))
    (mem_ae_iff_prob_eq_one (measurableSet_extinct
      (CountableSkeleton.measurableChildren_mult (G := G.toCountableSkeleton)) R)).2 h1
  refine lintegral_congr_ae (h2.mono fun ω hω => ?_)
  change treeBill Q γ m R ω = (CountableSkeleton.finishedDerivation R ω).elim 0 _
  cases h3 : CountableSkeleton.finishedDerivation R ω with
  | none => exact absurd hω (CountableSkeleton.finishedDerivation_eq_none_iff.1 h3)
  | some τ => exact elim_finishedDerivation_eq hγ hm hQ.1 h3

/-! ### Every tree under the pricing output -/

/-- **The equal bill of every tree.** At a positive charge, positive unnormalised shares and a
nonnegative fixed point `Γ` of the pricing map, the bill under the pricing output of EVERY tree
from `R`, finite or infinite, is `Γ(R)`. -/
theorem treeBill_pricingOutput (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) (ω : Sample G.Production) :
    treeBill (G.pricingOutput γ m Γ) γ m R ω = ENNReal.ofReal (Γ R) := by
  classical
  have hpc : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ Γ p := fun R p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hsub : ∀ (R : V) (p : G.Production R), 0 ≤ G.prodCharge γ Γ p - γ R p := fun R p => by
    rw [prodCharge, add_sub_cancel_left]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ.1 S)
  -- one factor below one bounds the part of every production charge that lies below its root
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ (R : V) (p : G.Production R),
      G.prodCharge γ Γ p - γ R p ≤ b * G.prodCharge γ Γ p := by
    have : Nonempty (Σ R : V, G.Production R) := ⟨⟨R, ω [] R⟩⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c : (Σ R : V, G.Production R) =>
      (G.prodCharge γ Γ c.2 - γ c.1 c.2) / G.prodCharge γ Γ c.2
    refine ⟨_, div_nonneg (hsub _ _) (hpc _ _).le, ?_, fun R p => (div_le_iff₀ (hpc R p)).1
      (hc ⟨R, p⟩)⟩
    rw [div_lt_one (hpc _ _)]
    linarith [hγ c.1 c.2]
  set P := G.pricingOutput γ m Γ with hP
  have hroot : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (useRatio P m R p) *
      (ENNReal.ofReal (γ R p) + ∑ c ∈ slots (G.toCountableSkeleton.mult R p),
        ENNReal.ofReal (Γ c.1)) = ENNReal.ofReal (Γ R) := by
    intro R p
    rw [sum_slots_eq_tsum _ fun S => ENNReal.ofReal (Γ S), tsum_fintype]
    change _ * (_ + ∑ S, (G.mult R p S : ℝ≥0∞) * ENNReal.ofReal (Γ S)) = _
    rw [← ofReal_prodCharge_eq hγ hΓ.1 p, hP, useRatio_pricingOutput hγ hm hΓ,
      ← ENNReal.ofReal_mul (div_nonneg (hΓ.1 R) (hpc R p).le), div_mul_cancel₀ _ (hpc R p).ne']
  have hrest : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (useRatio P m R p) *
      ∑ c ∈ slots (G.toCountableSkeleton.mult R p), ENNReal.ofReal (Γ c.1) ≤
        ENNReal.ofReal (b * Γ R) := by
    intro R p
    have h1 : ∑ c ∈ slots (G.toCountableSkeleton.mult R p), ENNReal.ofReal (Γ c.1) =
        ENNReal.ofReal (G.prodCharge γ Γ p - γ R p) := by
      rw [sum_slots_eq_tsum _ fun S => ENNReal.ofReal (Γ S), tsum_fintype,
        ENNReal.ofReal_sub _ (hγ R p).le, ofReal_prodCharge_eq hγ hΓ.1 p,
        ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
      rfl
    rw [h1, hP, useRatio_pricingOutput hγ hm hΓ,
      ← ENNReal.ofReal_mul (div_nonneg (hΓ.1 R) (hpc R p).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ Γ R / G.prodCharge γ Γ p * (b * G.prodCharge γ Γ p) :=
          mul_le_mul_of_nonneg_left (hb R p) (div_nonneg (hΓ.1 R) (hpc R p).le)
      _ = _ := by have := (hpc R p).ne'; field_simp
  have hstep : ∀ (n : ℕ) (R : V) (ω : Sample G.Production),
      ∑ j ∈ Finset.range (n + 1), generationBill P γ m j R ω =
        ENNReal.ofReal (useRatio P m R (ω [] R)) * (ENNReal.ofReal (γ R (ω [] R)) +
          ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
            ∑ j ∈ Finset.range n, generationBill P γ m j c.1 (shift [c] ω)) := by
    intro n R ω
    rw [Finset.sum_range_succ', generationBill_zero]
    simp only [generationBill_succ]
    rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm, add_comm]
  have hle : ∀ (n : ℕ) (R : V) (ω : Sample G.Production),
      ∑ j ∈ Finset.range n, generationBill P γ m j R ω ≤ ENNReal.ofReal (Γ R) := by
    intro n
    induction n with
    | zero => intro R ω; simp
    | succ n ih =>
      intro R ω
      rw [hstep, ← hroot R (ω [] R)]
      gcongr with c _
      exact ih c.1 _
  have hge : ∀ (n : ℕ) (R : V) (ω : Sample G.Production),
      ENNReal.ofReal (Γ R) ≤ ∑ j ∈ Finset.range n, generationBill P γ m j R ω +
        ENNReal.ofReal (b ^ n * Γ R) := by
    intro n
    induction n with
    | zero => intro R ω; simp
    | succ n ih =>
      intro R ω
      rw [hstep]
      calc ENNReal.ofReal (Γ R) = ENNReal.ofReal (useRatio P m R (ω [] R)) *
            (ENNReal.ofReal (γ R (ω [] R)) + ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
              ENNReal.ofReal (Γ c.1)) := (hroot R _).symm
        _ ≤ ENNReal.ofReal (useRatio P m R (ω [] R)) * (ENNReal.ofReal (γ R (ω [] R)) +
              ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
                (∑ j ∈ Finset.range n, generationBill P γ m j c.1 (shift [c] ω) +
                  ENNReal.ofReal (b ^ n * Γ c.1))) := by
            gcongr with c _
            exact ih c.1 _
        _ = ENNReal.ofReal (useRatio P m R (ω [] R)) * (ENNReal.ofReal (γ R (ω [] R)) +
              ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)),
                ∑ j ∈ Finset.range n, generationBill P γ m j c.1 (shift [c] ω)) +
              ENNReal.ofReal (b ^ n) * (ENNReal.ofReal (useRatio P m R (ω [] R)) *
                ∑ c ∈ slots (G.toCountableSkeleton.mult R (ω [] R)), ENNReal.ofReal (Γ c.1)) := by
            simp only [Finset.sum_add_distrib, ENNReal.ofReal_mul (pow_nonneg hb0 n),
              ← Finset.mul_sum]
            ring
        _ ≤ _ := by
            gcongr
            calc _ ≤ ENNReal.ofReal (b ^ n) * ENNReal.ofReal (b * Γ R) := by
                  gcongr; exact hrest R _
              _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg hb0 n)]; congr 1; ring
  apply le_antisymm
  · rw [treeBill, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n => hle n R ω
  · have h1 : ∀ n : ℕ, ENNReal.ofReal (Γ R) ≤ treeBill P γ m R ω +
        ENNReal.ofReal (b ^ n * Γ R) := fun n =>
      (hge n R ω).trans (by gcongr; exact ENNReal.sum_le_tsum _)
    have h2 : Filter.Tendsto (fun n : ℕ => treeBill P γ m R ω + ENNReal.ofReal (b ^ n * Γ R))
        Filter.atTop (nhds (treeBill P γ m R ω + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const (Γ R)
      rw [zero_mul] at h3
      simpa using ENNReal.tendsto_ofReal h3
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 h1

end Skeleton

end PricedGrammars

end
