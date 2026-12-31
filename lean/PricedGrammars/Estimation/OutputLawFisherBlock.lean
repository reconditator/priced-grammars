/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.ShareGauge
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The Fisher information of the derivation law in output coordinates is block-diagonal on
  the directions that sum to zero at every rule

At an admissible charge and a share vector, on either arm (the grammar itself, or its cut skeleton),
the second moment of the gradient `cnt_τ(p)/P(p|R)` of the log-likelihood in the drawn rows, read on
row-tangent directions (directions whose entries sum to zero at every rule), is the diagonal form
`Σ_{R,p} v_s(R)·Δ(p)·Δ'(p)/P(p|R)`: the output Fisher information `F_out = ⊕_R v_s(R)·F_R`.

## Main results

* `Skeleton.integrable_outputScore_mul` — the products of two entries of the gradient in the
  rows are integrable under the law at a share vector.
* `Skeleton.outputScore_eq_pathStat` — an entry of the gradient in the rows is an additive
  statistic of the derivation (the case of a basis direction of the contraction
  `Skeleton.dotProduct_outputScore_eq_pathStat`, which is another module's,
  `ShareFisherInformation`).
* `Skeleton.dotProduct_outputLawFisher_mulVec` — on row-tangent directions the second moment
  of the gradient in the rows agrees with the output Fisher information as a bilinear form.

## Modeling decisions

* **The moments come from the linear moment system.** A row-tangent direction makes the statistic
  centred on every rule, so its mean vanishes, its second moment is its covariance, and the
  covariance is the tree-law visitation paired with the per-rule covariance source.
* **Pricing coordinates.** The drawn rows are the pricing output at the shares with the solved
  charges (the chart); no row is formed otherwise.

## Scope

Only the row-tangent directions are described; nothing is claimed about the second moment of the
gradient in the rows off them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

open Classical in
/-- An entry of the gradient in the rows is an additive statistic of the derivation. -/
theorem outputScore_eq_pathStat (Q : G.ProdFun) {R : V} (τ : G.Derivation R)
    (a : Σ T : V, G.Production T) :
    G.outputScore Q τ a = τ.pathStat fun T p =>
      (Sigma.curry (Pi.single a (1 : ℝ)) : G.ProdFun) T p / Q T p := by
  rw [← dotProduct_outputScore_eq_pathStat, Finset.sum_eq_single a]
  · simp [Sigma.curry]
  · intro b _ hb
    simp [Sigma.curry, hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

variable [DecidableEq V]

/-- **The products of two entries of the gradient in the rows are integrable** under the law at a
share vector of an admissible grammar, on either arm. -/
theorem integrable_outputScore_mul {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (a b : Σ T : V, G.Production T) :
    Integrable (fun τ => G.outputScore (G.drawnChart cut γ m) τ a *
      G.outputScore (G.drawnChart cut γ m) τ b) (G.shareLaw cut γ m s) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ]
  have hL2 : ∀ c : Σ T : V, G.Production T, MemLp (fun τ : G.Derivation s =>
      G.outputScore (G.drawnChart cut γ m) τ c) 2 (G.derivationMeasure _ hQ s) := by
    intro c
    simp only [outputScore_eq_pathStat _ _ c]
    refine (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 ?_
    exact (G.statistic_moment_system hQ hsub _ (0 : G.ProdFun)).1 s 2
  exact (hL2 a).integrable_mul (hL2 b)

/-- **On row-tangent directions the output second moment is the output Fisher information.** At a
share vector of an admissible grammar, on either arm, for two directions whose entries sum to zero
at every rule, `Δᵀ·𝔼[ℓ̇_out ℓ̇_outᵀ]·Δ' = Δᵀ·F_out·Δ'` with `F_out` the diagonal `v_s(R)/P(p|R)`. -/
theorem dotProduct_outputLawFisher_mulVec {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) {Δ Δ' : G.ProdFun}
    (hΔ : G.IsGaugeFixed Δ) (hΔ' : G.IsGaugeFixed Δ') :
    Sigma.uncurry Δ ⬝ᵥ (G.outputLawFisher cut γ m s *ᵥ Sigma.uncurry Δ') =
      Sigma.uncurry Δ ⬝ᵥ (G.outputFisher cut γ m s *ᵥ Sigma.uncurry Δ') := by
  classical
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  set Q := G.drawnChart cut γ m with hQdef
  set μ := G.shareLaw cut γ m s with hμ
  set sc := fun (τ : G.Derivation s) (a : Σ T : V, G.Production T) => G.outputScore Q τ a with hsc
  set f : G.ProdFun := fun T p => Δ T p / Q T p with hf
  set f' : G.ProdFun := fun T p => Δ' T p / Q T p with hf'
  have hint := integrable_outputScore_mul (s := s) hadm cut hm
  -- The bilinear form of the second moment is the second moment of the contracted statistics.
  have hswap : Sigma.uncurry Δ ⬝ᵥ (G.outputLawFisher cut γ m s *ᵥ Sigma.uncurry Δ') =
      ∫ τ, τ.pathStat f * τ.pathStat f' ∂μ := by
    have hprod : ∀ τ : G.Derivation s, τ.pathStat f * τ.pathStat f' =
        ∑ a, ∑ b, Δ a.1 a.2 * (Δ' b.1 b.2 * (sc τ a * sc τ b)) := by
      intro τ
      rw [← dotProduct_outputScore_eq_pathStat, ← dotProduct_outputScore_eq_pathStat,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hsc]
      ring
    simp only [hprod]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      ((hint a b).const_mul (Δ' b.1 b.2)).const_mul (Δ a.1 a.2)]
    simp only [dotProduct, Matrix.mulVec, outputLawFisher_apply, Sigma.uncurry]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ =>
      ((hint a b).const_mul (Δ' b.1 b.2)).const_mul (Δ a.1 a.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul]
    ring
  -- The contracted statistics are centred on every rule.
  have hcen : ∀ {D : G.ProdFun}, G.IsGaugeFixed D → ∀ R,
      G.pricedAvg Q R ((fun T p => D T p / Q T p) R) = 0 := by
    intro D hD R
    rw [pricedAvg_apply, ← hD R]
    exact Finset.sum_congr rfl fun p _ => mul_div_cancel₀ _ (hpos R p).ne'
  have h0 : G.statMean Q hQ f = 0 := statMean_eq_zero_of_pricedAvg hQ hsub (hcen hΔ)
  have h0' : G.statMean Q hQ f' = 0 := statMean_eq_zero_of_pricedAvg hQ hsub (hcen hΔ')
  have hcov := covariance_pathStat_eq_sum_treeLawVisitation hQ hsub f f' s
  have hmf : ∫ τ, τ.pathStat f ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, h0]; rfl
  have hmf' : ∫ τ, τ.pathStat f' ∂G.derivationMeasure Q hQ s = 0 := by
    rw [← statMean_eq, h0']; rfl
  rw [covariance, hmf, hmf', h0, h0'] at hcov
  simp only [sub_zero] at hcov
  rw [hswap, hμ, G.shareLaw_of_isProperLaw cut γ m s hQ, hcov]
  simp only [dotProduct, Matrix.mulVec, outputFisher_eq, Matrix.diagonal_apply, Sigma.uncurry,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  have e1 := hcen hΔ R
  have e2 := hcen hΔ' R
  rw [pricedAvg_apply] at e1 e2
  have hsrc : G.covSource Q f f' 0 0 R = ∑ p, Δ R p * Δ' R p / Q R p := by
    simp only [covSource, prodCharge, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e1, e2, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hq := (hpos R p).ne'
    simp only [hf, hf']
    field_simp
  rw [hsrc, Finset.mul_sum, drawnTreeLawVisitation_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Skeleton

end PricedGrammars
