/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Census.CensusShapeTheory
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The Boltzmann base as a sweep base: point masses, spread, moments

The Boltzmann base of a grammar from a start `s` is the pricing output of its Boltzmann share vector
at the unit charge; it is the size-tilted law at the tuned parameter `x_U`
(`Skeleton.boltzmannParameter`), which gives every derivation of size `n` the same mass `x_U^n / Z`.
When a cyclic component that is not rigid is reachable from `s`, a doubling pair of the component
makes at least `X` derivations of one size `n ≤ a ln X + b`, each of mass `p_n / e_n ≤ p_n / X`,
while `p_n ≥ x_U^n / Z`: the base is spread. It has an exponential moment of the size, and at most
`e^{cK + d}` derivations have size below `K`. These are the hypotheses on the base that the
law-generic sweep bounds take; `RampSweepBaseFacts` reads them.

## Main results

* `Skeleton.boltzmannBase_point_masses` — when a cyclic component is reachable from the start, the
  Boltzmann base gives each derivation of a size the same mass.
* `Skeleton.boltzmannBase_sweep_hypotheses` — when a cyclic component that is not rigid is reachable
  from the start, the base is spread, has an exponential moment and few short derivations.

## Modeling decisions

* **Admissible grammars.** Productive, preconditioned at `s`; the base's rows are
  proper, strictly positive and subcritical (they are, at the Boltzmann base, when a cyclic
  component is reachable); a set of rules is reachable when one of its rules lies in the
  down-closure of `s`.
* **Sizes and masses.** The size of a derivation is its node count
  (`DerivationLaw.nodeCount`); the derivation law is `derivationMeasure` of the base's rows;
  the constants `a, b, t, M, c, d` depend on the grammar and `s` only.
* **Laws named, not built.** The base is the pricing output of a share vector.

## Scope

Only the Boltzmann base: the point masses need a cyclic component reachable from the start, the
spread bound a non-rigid one. On a rigid reach nothing here bounds the mass of a single derivation
of a size, and no other base is treated. No sweep cost is stated here.

## Tags

Boltzmann base, doubling, spread base, exponential moment, node count, size-tilted law
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open ClassInvariantLaw Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The Boltzmann base gives each derivation of a size the same mass.** On an admissible grammar
with a cyclic component reachable from the start, the derivation law of the pricing output of the
Boltzmann share vector at the unit charge gives every derivation of size `n` the mass `x^n / Z`, for
some `x > 0` and `Z > 0`, and the derivations of size `n` carry together `e_n x^n / Z`, `e_n` their
number. Here the pricing output is proper. -/
theorem boltzmannBase_point_masses (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) (hcyc : ∃ T ∈ Condensation.downClosure G s, ¬ IsAcyclicComponent G
        T)
    {P : G.ProdFun} (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (hPp : G.IsProperLaw P) :
    ∃ x Z : ℝ, 0 < x ∧ 0 < Z ∧
      (∀ τ : G.Derivation s, G.derivationMeasure P hPp s {τ} =
        ENNReal.ofReal (x ^ DerivationLaw.nodeCount τ / Z)) ∧
      ∀ n : ℕ, G.derivationMeasure P hPp s {τ | DerivationLaw.nodeCount τ = n} =
        DerivationSizeCount.exactCount G s n * ENNReal.ofReal (x ^ n / Z) := by
  have hinf := (G.diversity_not_acyclicBelow_converse hG s hcyc).1
  have hwall := ofReal_boltzmannParameter_lt_sizeWall hG s
  set x := G.boltzmannParameter s with hxdef
  have hx : 0 < x := G.boltzmannParameter_pos s
  have hTs : BranchingGap.sizeTransform G G.unitCharge x s ≠ ⊤ :=
    sizeTransform_unitCharge_ne_top_of_reach hG hx hwall CountFlow.UsedReaches.refl
  have hT : ∀ R, BranchingGap.sizeTransform G G.unitCharge x R ≠ ⊤ :=
    sizeTransform_unitCharge_ne_top_of_start hG hpre hx hTs
  obtain ⟨hprop, hpos, hsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hwall
  have hγ : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hPeq : P = G.sizeTiltRows G.unitCharge x := by
    rw [hflat, boltzmannShares_eq, ChargedChartBijection.chart_chartInv hγ hprop hpos hsub]
  subst hPeq
  have hprob := isProbabilityMeasure_derivationMeasure hPp hsub s
  have hsing := fun τ : G.Derivation s =>
    derivationMeasure_sizeTiltRows_unitCharge_singleton hG hx hT hPp hsub τ
  set Tr := BranchingGap.sizeTransform G G.unitCharge x s with hTr
  have hTr0 : Tr ≠ 0 := by
    intro h0
    obtain ⟨τ⟩ := (inferInstance : Infinite (G.Derivation s)).nonempty
    have h1 := hsing τ
    rw [h0, ENNReal.div_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne')] at h1
    have h2 : G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s {τ} ≤ 1 := prob_le_one
    rw [h1] at h2
    exact absurd h2 (by simp)
  refine ⟨x, Tr.toReal, hx, ENNReal.toReal_pos hTr0 hTs, fun τ => ?_, fun n => ?_⟩
  · rw [hsing τ, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hTr0 hTs),
      ENNReal.ofReal_pow hx.le, ENNReal.ofReal_toReal hTs]
  · rw [derivationMeasure_sizeTiltRows_unitCharge_size hG hx hT hPp hsub s n,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hTr0 hTs), ENNReal.ofReal_pow hx.le,
      ENNReal.ofReal_toReal hTs]

/-- **The Boltzmann base is spread, has an exponential moment and few short derivations.** On an
admissible grammar with a non-rigid cyclic component reachable from `s`, the derivation law `Pm`
of the Boltzmann base (the pricing output of its share vector at the unit charge) charges every
derivation, has infinitely many sizes of positive mass, and satisfies:
* for every `X ≥ 1`, some size `n ≤ a ln X + b` of mass `p_n > 0` has every derivation of mass
  at most `p_n / X`, and `ln(1/p_n) ≤ a ln X + b` (`a ≥ 0`);
* `∫ e^{t·|τ|} dPm ≤ M` for some `t > 0`;
* at most `e^{cK + d}` derivations have size below `K`, for some `c > 0`.

Here `P` is proper, strictly positive and subcritical. -/
theorem boltzmannBase_sweep_hypotheses (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    {P : G.ProdFun} (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) :
    ¬ IsAcyclicBelow G s ∧
    (∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0) ∧
    {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0}.Infinite ∧
    (∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      -Real.log ((Pm : Measure (G.Derivation s))
        (DerivationLaw.nodeCount ⁻¹' {n})).toReal ≤ a * Real.log X + b ∧
      (n : ℝ) ≤ a * Real.log X + b) ∧
    (∃ t M : ℝ, 0 < t ∧ 0 ≤ M ∧ ∫⁻ τ, ENNReal.ofReal (Real.exp
      (t * DerivationLaw.nodeCount τ)) ∂(Pm : Measure (G.Derivation s)) ≤
        ENNReal.ofReal M) ∧
    (∃ c d : ℝ, 0 < c ∧ ∀ K : ℕ, ∑' τ : G.Derivation s,
      {τ : G.Derivation s | DerivationLaw.nodeCount τ < K}.indicator
      (fun _ => (1 : ℝ≥0∞)) τ ≤ ENNReal.ofReal (Real.exp (c * K + d))) := by
  obtain ⟨C, hC, ⟨R, hRC, hRs⟩, hnrig⟩ := hnr
  have hnac : ¬ IsAcyclicComponent G R
      := CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hRC
  have hcyc : ¬ IsAcyclicBelow G s := fun h => hnac (h R hRs)
  obtain ⟨x, Z, hx, hZ, hsing, hsize⟩ :=
    boltzmannBase_point_masses hG hpre ⟨R, hRs, hnac⟩ hflat hPp
  rw [← hPm] at hsing hsize
  have hcls : ∀ n : ℕ, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) =
      DerivationSizeCount.exactCount G s n * ENNReal.ofReal (x ^ n / Z) := hsize
  refine ⟨hcyc, fun τ => hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ,
    hPm ▸ G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub, ?_, ?_, ?_⟩
  · obtain ⟨a, b, ha, hdb⟩ := exists_exactCount_ge_of_not_isRigid hG hC ⟨R, hRC, hRs⟩ hnrig
    refine ⟨a * (1 + |Real.log x|), |b| * (1 + |Real.log x|) + |Real.log Z|, by positivity,
      fun X hX => ?_⟩
    obtain ⟨n, hXn, hn⟩ := hdb X hX
    have hxn : 0 < x ^ n / Z := by positivity
    have he1 : (1 : ℝ) ≤ DerivationSizeCount.exactCount G s n := hX.trans hXn
    have hpn : (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) =
        ENNReal.ofReal (DerivationSizeCount.exactCount G s n * (x ^ n / Z)) := by
      rw [hcls, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
    refine ⟨n, ?_, fun τ hτ => ?_, ?_, ?_⟩
    · rw [hpn, ENNReal.ofReal_ne_zero_iff]
      positivity
    · rw [hsing, hτ, hpn, ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hXn hxn.le)
    · rw [hpn, ENNReal.toReal_ofReal (by positivity)]
      have hlow : x ^ n / Z ≤ DerivationSizeCount.exactCount G s n * (x ^ n / Z) := by
        nlinarith
      have h1 := Real.log_le_log hxn hlow
      rw [Real.log_div (by positivity) hZ.ne', Real.log_pow] at h1
      have h2 : -((n : ℝ) * Real.log x) ≤ n * |Real.log x| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)
      have h3 : (n : ℝ) * |Real.log x| ≤ (a * Real.log X + b) * |Real.log x| :=
        mul_le_mul_of_nonneg_right hn (abs_nonneg _)
      have h4 := le_abs_self (Real.log Z)
      have h5 := le_abs_self b
      have h6 : 0 ≤ a * Real.log X * |Real.log x| := by positivity
      have h7 : b * |Real.log x| ≤ |b| * |Real.log x| :=
        mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      nlinarith
    · have h5 := le_abs_self b
      have h6 : 0 ≤ a * Real.log X * |Real.log x| := by positivity
      have h7 : 0 ≤ |b| * |Real.log x| := by positivity
      have h8 := abs_nonneg (Real.log Z)
      nlinarith
  · obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
    refine ⟨t, (∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
      ∂(Pm : Measure (G.Derivation s))).toReal, ht, ENNReal.toReal_nonneg, ?_⟩
    rw [ENNReal.ofReal_toReal]
    rw [hPm]
    exact hfin s
  · refine ⟨|Real.log x| + 1, Real.log Z, by positivity, fun K => ?_⟩
    calc ∑' τ : G.Derivation s,
          {τ : G.Derivation s | DerivationLaw.nodeCount τ < K}.indicator
            (fun _ => (1 : ℝ≥0∞)) τ
        ≤ ∑' τ, (Pm : Measure (G.Derivation s)) {τ} *
            ENNReal.ofReal (Real.exp ((|Real.log x| + 1) * K + Real.log Z)) := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : DerivationLaw.nodeCount τ < K
          · rw [Set.indicator_of_mem (by exact hτ), hsing, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.exp_add, Real.exp_log hZ, ← Real.rpow_natCast,
              ← Real.exp_log hx, ← Real.exp_mul, Real.exp_log hx]
            have he : Real.exp (Real.log x * (DerivationLaw.nodeCount τ : ℕ)) / Z *
                (Real.exp ((|Real.log x| + 1) * K) * Z) =
                Real.exp (Real.log x * (DerivationLaw.nodeCount τ : ℕ) +
                  (|Real.log x| + 1) * K) := by
              rw [Real.exp_add]
              field_simp
            rw [he]
            refine Real.one_le_exp ?_
            have hnK : ((DerivationLaw.nodeCount τ : ℕ) : ℝ) ≤ K := by exact_mod_cast hτ.le
            have h1 : -(|Real.log x| * (DerivationLaw.nodeCount τ : ℕ)) ≤
                Real.log x * (DerivationLaw.nodeCount τ : ℕ) := by
              rw [← neg_mul]
              exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Nat.cast_nonneg _)
            have h2 : |Real.log x| * (DerivationLaw.nodeCount τ : ℕ) ≤ |Real.log x| * K :=
              mul_le_mul_of_nonneg_left hnK (abs_nonneg _)
            have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
            nlinarith
          · rw [Set.indicator_of_notMem (by exact hτ)]
            exact zero_le
      _ = ENNReal.ofReal (Real.exp ((|Real.log x| + 1) * K + Real.log Z)) := by
          rw [ENNReal.tsum_mul_right, ProbabilityTheory.Occupancy.tsum_measure_singleton, one_mul]

end Skeleton

end PricedGrammars
