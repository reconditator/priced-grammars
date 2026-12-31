/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.Analysis.Calculus.ContDiff.Operations
import PricedGrammars.Classical.Calculus.MatrixEntries
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.ResolventGap

/-!
# The path of share vectors along the share scale: the gap, analyticity and the far end

Let `Q` be a proper law on a skeleton, `γ` a positive charge, `M_Q` the mean matrix, `ρ = ρ(M_Q)`
and `d^γ_Q` the charge per node (`Skeleton.chargePerNode`). For a share scale `𝔰 > ρ` the discounted
expected charge is the resolvent applied to the charge per node, `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q`,
and the read-off `m′(𝔰) = Skeleton.shareScaleReadOff γ 𝔰 Q` is, for a strictly positive `Q`, the
share vector which the chart at share scale `𝔰` sends to `Q`
(`Skeleton.shareScaleChart_shareScaleReadOff`). This module proves three facts about this path.

## Main results

* `Skeleton.shareScale_exact_gap` — for every left Perron vector `u` of `M_Q` (reducible `M_Q`
  included) and every `𝔰 > ρ`, `(𝔰 − ρ)·⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ_Q⟩`, both pairings positive; at
  `ρ < 1`, `1 − ρ = ⟨u, d^γ_Q⟩ / ⟨u, Γ̄^γ_Q⟩`.
* `Skeleton.analyticOnNhd_shareScaleReadOff` — at every production, `𝔰 ↦ m′(𝔰)_p` is
  real-analytic on `(ρ, ∞)`.
* `Skeleton.tendsto_shareScaleReadOff_atTop` — as `𝔰 → ∞`,
  `m′(𝔰)_p → n_R Q(p|R) γ(p) / d^γ_Q(R)`: the share of the charge per node paid at the node.
* `Skeleton.tendsto_smul_discountedExpectedCharge_atTop`,
  `Skeleton.tendsto_discountedExpectedCharge_atTop` — `𝔰 Γ̄^{γ,𝔰}_Q → d^γ_Q` and
  `Γ̄^{γ,𝔰}_Q → 0` as `𝔰 → ∞`, at nonnegative rows and every charge.

## Modeling decisions

* **The pairing is `⬝ᵥ`** and a left Perron vector is `Skeleton.IsLeftPerronVector`: a
  nonnegative nonzero `u` with `uᵀ M_Q = ρ·uᵀ`; no irreducibility is assumed.
* **Analyticity is `AnalyticOnNhd ℝ`** on the open half-line `Set.Ioi ρ`, read through Cramer's
  rule: the entries of `(𝔰I − M_Q)⁻¹` are rational in `𝔰` with a determinant that does not vanish
  above `ρ`, and the read-off's denominator `𝔰·Γ̄^{γ,𝔰}_Q(R)` is positive there.
* **The far end** is the filter `atTop` on the share scale.

## Scope

* Properness of `Q` and positivity of the charge are assumed for the positivity
  and for the read-off results; neither productivity of the skeleton nor strict positivity of
  `Q` is read.
* Nothing is said here about the near end `𝔰 ↓ ρ`.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The exact gap.** For every left Perron vector `u` of `M_Q` and every share scale `𝔰 > ρ`, `(𝔰
− ρ)·⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ_Q⟩`, both pairings positive; at a safe law `1 − ρ = ⟨u, d^γ_Q⟩ / ⟨u,
Γ̄^γ_Q⟩`. Here `γ` is a positive charge and `Q` is a proper law. -/
theorem shareScale_exact_gap (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    ∀ u : V → ℝ, G.IsLeftPerronVector Q u →
      (∀ 𝔰 : ℝ, (G.meanMatrix Q).realRadius < 𝔰 →
        (𝔰 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.discountedExpectedCharge γ Q 𝔰) =
          u ⬝ᵥ G.chargePerNode γ Q ∧
        0 < u ⬝ᵥ G.chargePerNode γ Q ∧ 0 < u ⬝ᵥ G.discountedExpectedCharge γ Q 𝔰) ∧
      ((G.meanMatrix Q).realRadius < 1 →
        1 - (G.meanMatrix Q).realRadius =
          (u ⬝ᵥ G.chargePerNode γ Q) / (u ⬝ᵥ G.expectedCharge γ Q)) := by
  intro u hu
  have hvec : ∀ j, (u ᵥ* G.meanMatrix Q) j = (G.meanMatrix Q).realRadius * u j := fun j => by
    rw [hu.2.2]; rfl
  have hgap : ∀ 𝔰 : ℝ, (G.meanMatrix Q).realRadius < 𝔰 →
      (𝔰 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.discountedExpectedCharge γ Q 𝔰) =
        u ⬝ᵥ G.chargePerNode γ Q := fun 𝔰 h𝔰 => by
    rw [discountedExpectedCharge_eq_inv_mulVec γ hQ.1 h𝔰]
    exact sub_mul_dotProduct_inv_smul_one_sub_mulVec (G.meanMatrix_nonneg hQ.1) h𝔰 hvec _
  have hd := dotProduct_pos_of_nonneg_of_ne_zero hu.1 hu.2.1 (chargePerNode_pos G hγ hQ)
  refine ⟨fun 𝔰 h𝔰 => ⟨hgap 𝔰 h𝔰, hd, dotProduct_pos_of_nonneg_of_ne_zero hu.1 hu.2.1
    (discountedExpectedCharge_pos hγ hQ h𝔰)⟩, fun h1 => ?_⟩
  have h := hgap 1 h1
  have hp := dotProduct_pos_of_nonneg_of_ne_zero hu.1 hu.2.1
    (discountedExpectedCharge_pos hγ hQ h1)
  rw [discountedExpectedCharge_one] at h hp
  rw [← h, mul_div_assoc, div_self hp.ne', mul_one]

/-- **The read-off is real-analytic in the share scale** on `(ρ, ∞)`, at every production. Here `γ`
is a positive charge and `Q` proper. -/
theorem analyticOnNhd_shareScaleReadOff (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    ∀ R (p : G.Production R),
      AnalyticOnNhd ℝ (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p)
        (Set.Ioi (G.meanMatrix Q).realRadius) := by
  intro R p s₀ hs₀
  set A : ℝ → Matrix V V ℝ := fun s => s • (1 : Matrix V V ℝ) - G.meanMatrix Q
  have hA : ∀ i j, ContDiffAt ℝ ω (fun s => A s i j) s₀ := fun i j => by
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hdet : (A s₀).det ≠ 0 := ((isUnit_iff_isUnit_det _).1
    (isUnit_smul_one_sub_meanMatrix hQ.1 hs₀)).ne_zero
  set g : V → ℝ → ℝ := fun S s => ((A s)⁻¹ *ᵥ G.chargePerNode γ Q) S
  have hg : ∀ S, ContDiffAt ℝ ω (g S) s₀ := fun S => by
    simp only [g, mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.matrix_inv hA hdet S j).mul contDiffAt_const
  have hev : ∀ᶠ s in 𝓝 s₀, G.shareScaleReadOff γ s Q R p =
      (G.n R : ℝ) * Q R p * (γ R p + ∑ S, (G.mult R p S : ℝ) * g S s) / (s * g R s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs₀] with s hs
    rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply,
      discountedExpectedCharge_eq_inv_mulVec γ hQ.1 hs]
  have hden : s₀ * g R s₀ ≠ 0 := by
    have := mul_pos (lt_of_le_of_lt (realRadius_nonneg _) hs₀)
      (discountedExpectedCharge_pos hγ hQ hs₀ R)
    rw [discountedExpectedCharge_eq_inv_mulVec γ hQ.1 hs₀] at this
    exact this.ne'
  have hc : ContDiffAt ℝ ω (fun s =>
      (G.n R : ℝ) * Q R p * (γ R p + ∑ S, (G.mult R p S : ℝ) * g S s) / (s * g R s)) s₀ :=
    (contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.sum fun S _ =>
      contDiffAt_const.mul (hg S)))).div (contDiffAt_id.mul (hg R)) hden
  exact hc.analyticAt.congr (hev.mono fun _ h => h.symm)

/-- **At the far end the scaled discounted expected charge tends to the charge per node**:
`𝔰 Γ̄^{γ,𝔰}_Q → d^γ_Q` as `𝔰 → ∞`, at nonnegative rows. -/
theorem tendsto_smul_discountedExpectedCharge_atTop (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    Tendsto (fun 𝔰 => 𝔰 • G.discountedExpectedCharge γ Q 𝔰) atTop (𝓝 (G.chargePerNode γ Q)) := by
  have hinv : Tendsto (fun s : ℝ => s⁻¹ • G.meanMatrix Q) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (G.meanMatrix Q)
  have hres := tendsto_inv_one_sub (by simp) hinv
  rw [sub_zero, inv_one] at hres
  have hlim : Tendsto (fun s : ℝ => (1 - s⁻¹ • G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode γ Q) atTop
      (𝓝 (G.chargePerNode γ Q)) := by
    have hc : Continuous fun B : Matrix V V ℝ => B *ᵥ G.chargePerNode γ Q :=
      continuous_id.matrix_mulVec continuous_const
    simpa [Function.comp_def] using (hc.tendsto 1).comp hres
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (G.meanMatrix Q).realRadius] with s hs
  have hs0 : s ≠ 0 := (lt_of_le_of_lt (realRadius_nonneg _) hs).ne'
  rw [discountedExpectedCharge_eq_inv_mulVec γ hQ hs, inv_smul_one_sub_eq
    (G.meanMatrix_nonneg hQ) hs, smul_mulVec, smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- **At the far end the discounted expected charge vanishes**: `Γ̄^{γ,𝔰}_Q → 0` as `𝔰 → ∞`, at
nonnegative rows. -/
theorem tendsto_discountedExpectedCharge_atTop (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    Tendsto (fun 𝔰 => G.discountedExpectedCharge γ Q 𝔰) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.smul (tendsto_smul_discountedExpectedCharge_atTop γ hQ)
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- **The far end of the path**: as `𝔰 → ∞`, `m′(𝔰)_p → n_R Q(p|R) γ(p) / d^γ_Q(R)`, the share of
the charge per node paid at the node. Here `γ` is a positive charge and `Q` proper. -/
theorem tendsto_shareScaleReadOff_atTop (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    ∀ R (p : G.Production R),
      Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) atTop
        (𝓝 ((G.n R : ℝ) * Q R p * γ R p / G.chargePerNode γ Q R)) := by
  intro R p
  have h1 := tendsto_smul_discountedExpectedCharge_atTop γ hQ.1
  have h0 := tendsto_discountedExpectedCharge_atTop γ hQ.1
  have hnum : Tendsto (fun s => G.prodChargeAtDiscounted γ Q s R p) atTop
      (𝓝 (γ R p)) := by
    have : Tendsto (fun s => γ R p + ∑ S, (G.mult R p S : ℝ) *
        G.discountedExpectedCharge γ Q s S) atTop
        (𝓝 (γ R p + ∑ S, (G.mult R p S : ℝ) * (0 : V → ℝ) S)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ =>
        tendsto_const_nhds.mul ((continuous_apply S).continuousAt.tendsto.comp h0))
    simp only [prodChargeAtDiscounted_apply]
    simpa using this
  have hden : Tendsto (fun s => s * G.discountedExpectedCharge γ Q s R) atTop
      (𝓝 (G.chargePerNode γ Q R)) := by
    exact ((continuous_apply R).tendsto _).comp h1
  exact (tendsto_const_nhds.mul hnum).div hden (chargePerNode_pos G hγ hQ R).ne'

end Skeleton

end PricedGrammars
