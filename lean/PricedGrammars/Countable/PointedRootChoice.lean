/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeBiasedRootLaw
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawFamily

/-!
# The read-off at a share scale as the root law of a pointed derivation, finished or not

For a proper law `Q` on a countable skeleton, a charge `γ` and `𝔰 ∈ [0, ∞]`, mark every node `u` of
the derivation from `R`, finished or not, with `γ(p_u)𝔰^{-(depth(u)+1)}`. Read on the law of the
derivation tree (`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`): the expected
charge at depth `k` on the event that the root applies `p` is `Q(p|R)` times the charge at depth `k`
through `p`; the expected marked mass of that event is `Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰`; and divided by the
expected total marked mass `Γ̄^{γ,𝔰}_Q(R)` it is the read-off at share scale `𝔰`. So where
`Γ̄^{γ,𝔰}_Q(R)` is finite and positive the read-off is the law of the root production of a
derivation pointed at one node, the node chosen with probability proportional to its mark, for every
law, finishing or not.

## Main results

* `PricedGrammars.CountableSkeleton.lintegral_indicator_root_mul_sum_generation_charge` —
  `𝔼[charge of generation k; root applies p] = Q(p|R) · generationChargeThrough k R p`.
* `CountableSkeleton.lintegral_indicator_root_mul_tsum_inv_pow_mul_sum_generation_charge`
  — the expected marked mass on "root applies `p`" is `Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰`.
* `PricedGrammars.CountableSkeleton.lintegral_indicator_root_div_lintegral_eq_shareScaleReadOff`
  — that mass divided by the expected total marked mass is the read-off at share scale `𝔰`.

## Modeling decisions

* The derivation from `R` is the tree read from the production array; "the root applies `p`" is
  the event `markAt R ω [] = p`; the marked mass is the sum over generations `n` of
  `𝔰^{-(n+1)}` times the charge at depth `n`, which the law of the derivation tree reads as
  the discounted expected charge (`lintegral_tsum_inv_pow_mul_sum_generation_charge`).
* All values lie in `[0, ∞]`; the ratio is the division of `[0, ∞]`. The conditional form
  "`𝔼[charge of generation k | root applies p]`" is the first result divided by `Q(p|R)`.

## Scope

* The identities hold for every proper law, every charge and every `𝔰`, with countably many rules;
  no finishing, positivity or finitely many productions at every rule is used. The normalised marked
  mass is a probability on the root productions only where `Γ̄^{γ,𝔰}_Q(R)` is finite and positive
  (`tsum_shareScaleReadOff`); elsewhere the ratio is a value of `[0, ∞]` and no law is claimed.
* A random choice of the pointed node (a size-biased law on pointed derivations) is not built;
  the reading is through the expected marked masses.

## Tags

share scale, read-off, pointed derivation, discounted expected charge, derivation tree,
countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- **The charge at depth `k` on the derivations whose root applies `p`**: for every law
and every charge, the expected total charge at depth `k` of the derivation from `R`, finished
or not, on the event that its root applies `p`, is `Q(p|R)` times the charge at depth `k`
through `p`. -/
theorem lintegral_indicator_root_mul_sum_generation_charge [Countable V] (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) (k : ℕ) (R : V) (p : G.Production R) :
    ∫⁻ ω, (if markAt R ω [] = p then 1 else 0) *
        ∑ u ∈ generation G.mult k R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      Q.rows R p * G.generationChargeThrough γ Q.rows k R p := by
  have := G.countable R
  cases k with
  | zero =>
    have h := lintegral_mul_prod_slots Q.productionMeasure measurableChildren_mult R
      (g := fun x => (if x = p then 1 else 0) * (γ R x : ℝ≥0∞)) Measurable.of_discrete
      (f := fun _ _ => 1) fun _ => measurable_const
    simp only [Finset.prod_const_one, mul_one, lintegral_const, measure_univ] at h
    simp only [generation_zero, Finset.sum_singleton, typeAt_nil]
    refine h.trans ?_
    rw [ProperLaw.lintegral_productionMeasure, generationChargeThrough_zero]
    rw [tsum_eq_single p fun q hq => by simp [hq]]
    simp
  | succ k =>
    set H : V × ℕ → G.Production R → Sample G.Production → ℝ≥0∞ := fun σ x ω' =>
      (if x = p then 1 else 0) *
        ∑ v ∈ generation G.mult k σ.1 ω', (γ (typeAt σ.1 v) (markAt σ.1 ω' v) : ℝ≥0∞) with hHdef
    have hm : ∀ T : V, Measurable fun ω' : Sample G.Production =>
        ∑ v ∈ generation G.mult k T ω', (γ (typeAt T v) (markAt T ω' v) : ℝ≥0∞) := fun T =>
      measurable_sum_generation measurableChildren_mult k T fun u =>
        (Measurable.of_discrete (f := fun x => (γ (typeAt T u) x : ℝ≥0∞))).comp
          ((measurable_markAt T u).mono (filtration.le _) le_rfl)
    have hH : ∀ σ, Measurable (Function.uncurry (H σ)) := fun σ =>
      measurable_from_prod_countable_right fun x => by
        simp only [Function.uncurry_apply_pair, hHdef]
        exact (hm σ.1).const_mul _
    have e : ∀ ω : Sample G.Production, (if markAt R ω [] = p then (1 : ℝ≥0∞) else 0) *
        ∑ u ∈ generation G.mult (k + 1) R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞) =
        ∑ σ ∈ slots (G.mult R (ω [] R)), H σ (ω [] R) (shift [σ] ω) := fun ω => by
      rw [sum_generation_succ, Finset.mul_sum]
      rfl
    have hin : ∀ (σ : V × ℕ) (x : G.Production R), ∫⁻ ω', H σ x ω' ∂Q.productionArrayLaw =
        (if x = p then 1 else 0) * (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) σ.1 :=
      fun σ x => by
        rw [hHdef, lintegral_const_mul _ (hm σ.1), ProperLaw.productionArrayLaw,
          lintegral_sum_generation Q.productionMeasure measurableChildren_mult
            (f := fun S x => (γ S x : ℝ≥0∞)) (fun _ => Measurable.of_discrete) k σ.1,
          meanMatrix_offspringLaw_mult, ProperLaw.lintegral_productionMeasure_charge]
    rw [lintegral_congr e, ProperLaw.productionArrayLaw,
      lintegral_sum_slots Q.productionMeasure measurableChildren_mult R hH,
      ProperLaw.lintegral_productionMeasure, tsum_eq_single p fun q hq => ?_,
      generationChargeThrough_succ]
    · simp only [hin, if_true, one_mul]
      rw [sum_slots_eq_tsum (G.mult R p) (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows),
        tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
          rw [Finsupp.notMem_support_iff.1 hS, Nat.cast_zero, zero_mul]]
    · simp only [hin, hq, if_false, zero_mul, Finset.sum_const_zero, mul_zero]

open Classical in
/-- **The discounted marked mass on the derivations whose root applies `p`**: for every law, every
charge and every `𝔰`, mark each node `u` of the derivation from `R`, finished or not, with
`γ(p_u)𝔰^{-(depth(u)+1)}`; the expected marked mass on the event that the root applies `p` is
`Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰`, in `[0, ∞]`. -/
theorem lintegral_indicator_root_mul_tsum_inv_pow_mul_sum_generation_charge [Countable V]
    (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0∞) (R : V) (p : G.Production R) :
    ∫⁻ ω, (if markAt R ω [] = p then 1 else 0) *
        ∑' n, s⁻¹ ^ (n + 1) *
          ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      Q.rows R p * G.prodChargeAtDiscounted γ Q.rows s R p / s := by
  have hind : Measurable fun ω : Sample G.Production =>
      if markAt R ω [] = p then (1 : ℝ≥0∞) else 0 :=
    (Measurable.of_discrete (f := fun x : G.Production R => if x = p then (1 : ℝ≥0∞) else 0)).comp
      ((measurable_markAt R []).mono (filtration.le _) le_rfl)
  have hm : ∀ n, Measurable fun ω : Sample G.Production =>
      (if markAt R ω [] = p then (1 : ℝ≥0∞) else 0) *
        ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞) := fun n =>
    hind.mul (measurable_sum_generation measurableChildren_mult n R fun u =>
      (Measurable.of_discrete (f := fun x => (γ (typeAt R u) x : ℝ≥0∞))).comp
        ((measurable_markAt R u).mono (filtration.le _) le_rfl))
  have e : ∀ ω : Sample G.Production, (if markAt R ω [] = p then (1 : ℝ≥0∞) else 0) *
      ∑' n, s⁻¹ ^ (n + 1) *
        ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞) =
      ∑' n, s⁻¹ ^ (n + 1) * ((if markAt R ω [] = p then (1 : ℝ≥0∞) else 0) *
        ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)) := fun ω => by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by ring
  rw [lintegral_congr e, lintegral_tsum fun n => ((hm n).const_mul _).aemeasurable]
  simp_rw [lintegral_const_mul _ (hm _), lintegral_indicator_root_mul_sum_generation_charge]
  rw [prodChargeAtDiscounted_eq_tsum_generationChargeThrough, div_eq_mul_inv,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => by ring

open Classical in
/-- **The read-off at share scale `𝔰` is the root law of a pointed derivation**: for every law,
every charge and every `𝔰`, the expected marked mass of the derivations from `R`, finished or
not, whose root applies `p`, divided by the expected total marked mass (each node `u` marked
`γ(p_u)𝔰^{-(depth(u)+1)}`), is the read-off at share scale `𝔰`. The identity is one of `[0, ∞]`;
the normalised mass is a law at `R` where the total `Γ̄^{γ,𝔰}_Q(R)` is finite and positive. -/
theorem lintegral_indicator_root_div_lintegral_eq_shareScaleReadOff [Countable V]
    (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0∞) (R : V) (p : G.Production R) :
    (∫⁻ ω, (if markAt R ω [] = p then 1 else 0) *
        ∑' n, s⁻¹ ^ (n + 1) *
          ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw) /
      (∫⁻ ω, ∑' n, s⁻¹ ^ (n + 1) *
          ∑ u ∈ generation G.mult n R ω, (γ (typeAt R u) (markAt R ω u) : ℝ≥0∞)
        ∂Q.productionArrayLaw) =
      G.shareScaleReadOff γ s Q R p := by
  rw [lintegral_indicator_root_mul_tsum_inv_pow_mul_sum_generation_charge,
    lintegral_tsum_inv_pow_mul_sum_generation_charge, shareScaleReadOff, lawFamily_apply,
    prodChargeAtDiscounted, ← ProperLaw.rows_apply]
  simp only [div_eq_mul_inv]
  ring

end CountableSkeleton

end PricedGrammars
