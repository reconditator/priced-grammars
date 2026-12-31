/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Estimation.ShrinkMargins
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# Limit points of the drawn rows at an unproductive face of an admissible grammar

Let `G` be an admissible grammar at a start `s` and a charge `γ`, read on either arm (the priced
skeleton `G.cutIf cut`). Along a sequence of share vectors `m^{(t)}`, the drawn rows
`P_t = G.drawnChart cut γ (m^{(t)})` are proper, so they lie in a compact box and have limit
points. When the share vectors converge to a closed share vector `m^cl` whose support, read on the
priced skeleton, does not keep every rule productive, the solved charges diverge, and this
module shows what the drawn rows do: every limit point `Q` is a proper table whose mean matrix has
real spectral radius exactly one, and so no limit point is the pricing output of any share vector
at any positive charge on either arm.

## Main results

* `Skeleton.exists_mapClusterPt_drawnChart` — at an admissible grammar, on either arm, every
  sequence of share vectors has a limit point of its drawn rows.
* `Skeleton.isProperLaw_of_mapClusterPt_drawnChart` — every such limit point is a proper table.
* `Skeleton.realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart` — when the share vectors
  converge to a closed share vector whose support mask on the priced skeleton is not productive,
  every limit point `Q` of the drawn rows has `ρ(M_Q) = 1`, the radius read on `G`.
* `Skeleton.pricingOutput_ne_of_mapClusterPt_drawnChart` — under the same hypotheses, no limit
  point is a pricing output `(G.cutIf cut').pricingOutput γ' m' Γ` at any positive charge `γ'`,
  share vector `m'`, fixed point `Γ` and arm `cut'`.

## Modeling decisions

* **Limit points are cluster points.** A limit point of the drawn rows is
  `MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))` in the product topology on
  `G.ProdFun`; in this first-countable space it is the limit of a subsequence.
* **Two arms.** The approach is priced on `G.cutIf cut`, the face is gated there, and the radius
  of a limit point is read on `G`'s mean matrix; the radius of a nonnegative table does not see
  the arm (`ShrinkMargins.spectralRadius_meanMatrix_cutIf`), so it is also the radius on the priced
  skeleton.
* **The radius bound from below** is by contradiction: were `ρ(M_Q) < 1`, the solved charges
  along a subsequence tending to `Q` would be the resolvent `(1 − M_{P_t})⁻¹` applied to the
  charge per node, which converges, against the divergence of the largest solved charge
  (`Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub`).

## Scope

* The existence and properness of limit points hold along every sequence of share vectors; the
  radius and the non-pricing statements need the approach to a closed share vector whose support
  mask is not productive on the priced skeleton.
* Limit points, not limits: the drawn rows need not converge, a limit point need not be determined
  by the closed share vector, and its rows can have a zero
  (`WallOutputOscillationWitness.exists_shares_tendsto_and_not_tendsto_chart`).
* The results hold at an admissible grammar (preconditioned at the start, productive,
  positive charge on every production); the admissibility hypothesis is not dropped.
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **Limit points of the drawn rows exist.** At an admissible grammar, on either arm, the drawn
rows of every sequence of share vectors have a limit point: they lie in the compact box
`[0, 1]^{productions}`. -/
theorem exists_mapClusterPt_drawnChart (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) :
    ∃ Q : G.ProdFun, MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t)) := by
  have hbox : IsCompact (Set.univ.pi fun R : V => Set.univ.pi fun _ : G.Production R =>
      Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun R => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Q, -, hQ⟩ := hbox.exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun t => G.drawnChart cut γ (m t)) (Frequently.of_forall fun t => by
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      exact mem_Icc_of_isProperLaw (drawnChart_safe hadm cut (hm t)).1)
  exact ⟨Q, hQ⟩

/-- **Limit points of the drawn rows are proper.** At an admissible grammar, on either arm, every
limit point of the drawn rows of a sequence of share vectors is a proper table. -/
theorem isProperLaw_of_mapClusterPt_drawnChart (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) {Q : G.ProdFun}
    (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    G.IsProperLaw Q := by
  have hclosed : IsClosed {Q : G.ProdFun | G.IsProperLaw Q} := by
    change IsClosed ({Q : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ Q R p} ∩
      {Q : G.ProdFun | ∀ R, ∑ p : G.Production R, Q R p = 1})
    refine IsClosed.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun R => isClosed_iInter fun p =>
        isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun R =>
        isClosed_eq (continuous_finsetSum _ fun p _ =>
          (continuous_apply p).comp (continuous_apply R)) continuous_const
  exact hclosed.mem_of_mapClusterPt hQ
    (Eventually.of_forall fun t => (drawnChart_safe hadm cut (hm t)).1)

/-- **Limit points at an unproductive face are critical.** At an admissible grammar, on either
arm, let share vectors converge to a closed share vector whose support mask on the priced skeleton
is not productive. Then every limit point `Q` of the drawn rows has real spectral radius
`ρ(M_Q) = 1`, read on `G`. The bound `ρ ≤ 1` is the limit of subcritical radii; the bound `ρ ≥ 1`
holds because below one the resolvent would keep the solved charges bounded. -/
theorem realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mbar : G.ProdFun}
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    Matrix.realRadius (G.meanMatrix Q) = 1 := by
  have : Nonempty V := ⟨s⟩
  have hprop : G.IsProperLaw Q := isProperLaw_of_mapClusterPt_drawnChart hadm cut hm hQ
  obtain ⟨ψ, hψmono, hψ⟩ := hQ.tendsto_subseq
  have hsafe : ∀ t, G.IsSubcriticalLaw (G.drawnChart cut γ (m t)) := fun t =>
    (drawnChart_safe hadm cut (hm t)).2.2
  have hρlim : Tendsto (fun k => Matrix.realRadius (G.meanMatrix (G.drawnChart cut γ (m (ψ k)))))
      atTop (𝓝 (Matrix.realRadius (G.meanMatrix Q))) :=
    ((Matrix.continuous_toReal_spectralRadius_real.comp continuous_meanMatrix).tendsto Q).comp hψ
  have hle : Matrix.realRadius (G.meanMatrix Q) ≤ 1 :=
    le_of_tendsto' hρlim fun k => ((Matrix.realRadius_lt_one_iff _).2 (hsafe (ψ k))).le
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hsubH : ∀ t, (G.cutIf cut).IsSubcriticalLaw (G.drawnChart cut γ (m t)) := fun t => by
    change spectralRadius ℂ
      (((G.cutIf cut).meanMatrix (G.drawnChart cut γ (m t))).map Complex.ofReal) < 1
    rw [ShrinkMargins.spectralRadius_meanMatrix_cutIf G cut
      (drawnChart_safe hadm cut (hm t)).1.1]
    exact hsafe t
  have hQH : Matrix.realRadius ((G.cutIf cut).meanMatrix Q) < 1 := by
    rw [Matrix.realRadius_lt_one_iff, ShrinkMargins.spectralRadius_meanMatrix_cutIf G cut
      hprop.1]
    exact (Matrix.realRadius_lt_one_iff _).1 hlt
  have heq : ∀ t, (G.cutIf cut).chargedLfp γ (m t) =
      (1 - (G.cutIf cut).meanMatrix (G.drawnChart cut γ (m t)))⁻¹ *ᵥ
        (G.cutIf cut).chargePerNode γ (G.drawnChart cut γ (m t)) := fun t => by
    have h1 := CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec (hsubH t) γ
    have h2 := expectedCharge_chart (G.cutIf cut)
      (G.cutIf_productive cut hadm.productive) (γ := γ) (fun R p => hadm.charge_pos R p) (hm t)
    exact h2.symm.trans h1
  have hdoor : Continuous fun Q' : G.ProdFun => (G.cutIf cut).chargePerNode γ Q' := by
    have hfun : (fun Q' : G.ProdFun => (G.cutIf cut).chargePerNode γ Q') =
        fun Q' R => ∑ p : G.Production R, Q' R p * γ R p := by
      funext Q' R
      exact chargePerNode_apply (G.cutIf cut) γ Q' R
    rw [hfun]
    fun_prop
  have hM : Tendsto (fun k => (1 - (G.cutIf cut).meanMatrix (G.drawnChart cut γ (m (ψ k))))⁻¹) atTop
      (𝓝 (1 - (G.cutIf cut).meanMatrix Q)⁻¹) :=
    Matrix.tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_realRadius_lt_one hQH)
      (((continuous_meanMatrix (G := G.cutIf cut)).tendsto Q).comp hψ)
  have hd : Tendsto (fun k => (G.cutIf cut).chargePerNode γ (G.drawnChart cut γ (m (ψ k)))) atTop
      (𝓝 ((G.cutIf cut).chargePerNode γ Q)) :=
    (hdoor.tendsto Q).comp hψ
  set L := (1 - (G.cutIf cut).meanMatrix Q)⁻¹ *ᵥ (G.cutIf cut).chargePerNode γ Q with hL
  have hΓ : Tendsto (fun k => (G.cutIf cut).chargedLfp γ (m (ψ k))) atTop (𝓝 L) := by
    have hcont : Continuous fun x : Matrix V V ℝ × (V → ℝ) => x.1 *ᵥ x.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    refine ((hcont.tendsto _).comp (hM.prodMk_nhds hd)).congr fun k => ?_
    exact (heq (ψ k)).symm
  have hdiv := ((G.cutIf cut).tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
    (G.cutIf_productive cut hadm.productive) γ
    (fun R p => hadm.charge_pos R p) mbar hmbar (fun t => (hm t).1) hlim hface).comp
    hψmono.tendsto_atTop
  set C := ∑ R, |L R| + 1 with hC
  have hbd : ∀ᶠ k in atTop, ∀ R, (G.cutIf cut).chargedLfp γ (m (ψ k)) R < C := by
    rw [eventually_all]
    intro R
    have hLR : L R < C := by
      have h1 : L R ≤ |L R| := le_abs_self _
      have h2 : |L R| ≤ ∑ R', |L R'| :=
        Finset.single_le_sum (f := fun R' => |L R'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ R)
      linarith
    exact (tendsto_pi_nhds.1 hΓ R).eventually (eventually_lt_nhds hLR)
  obtain ⟨k, hk1, hk2⟩ := (hbd.and (hdiv.eventually_ge_atTop C)).exists
  obtain ⟨R, hR⟩ := exists_eq_ciSup_of_finite
    (f := fun R => (G.cutIf cut).chargedLfp γ (m (ψ k)) R)
  have hk2' : C ≤ ⨆ R, (G.cutIf cut).chargedLfp γ (m (ψ k)) R := hk2
  rw [← hR] at hk2'
  exact absurd (hk1 R) (not_lt.2 hk2')

/-- **No limit point at an unproductive face is a pricing output.** At an admissible grammar, on
either arm, let share vectors converge to a closed share vector whose support mask on the priced
skeleton is not productive. Then no limit point `Q` of the drawn rows is the pricing output of a
share vector `m'` at a positive charge `γ'` and a fixed point `Γ` of the charged operator, on either
arm `cut'`: pricing outputs are subcritical and `Q` is not. -/
theorem pricingOutput_ne_of_mapClusterPt_drawnChart
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mbar : G.ProdFun}
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    ∀ (cut' : Bool) (γ' m' : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m' →
      ∀ Γ : V → ℝ, (G.cutIf cut').IsNonnegFixedPoint γ' m' Γ →
        (G.cutIf cut').pricingOutput γ' m' Γ ≠ Q := by
  intro cut' γ' m' hγ' hm' Γ hΓ
  have hr := realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart hadm cut hmbar hface hm hlim
    hQ
  have hprop := isProperLaw_of_mapClusterPt_drawnChart hadm cut hm hQ
  refine ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw (G := G.cutIf cut') hγ' hm'
    hΓ fun hsub => ?_
  have hsub' : spectralRadius ℂ (((G.cutIf cut').meanMatrix Q).map Complex.ofReal) < 1 := hsub
  rw [ShrinkMargins.spectralRadius_meanMatrix_cutIf G cut' hprop.1] at hsub'
  have := (Matrix.realRadius_lt_one_iff _).2 hsub'
  rw [hr] at this
  exact lt_irrefl _ this

end Skeleton

end PricedGrammars
