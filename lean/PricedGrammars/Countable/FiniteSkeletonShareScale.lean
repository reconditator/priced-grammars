/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Countable.FiniteRuleShareScale -- shake: keep (example)
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The component radius as the least share scale, through the countable skeleton

On a finite skeleton `G`, read as the countable skeleton `G↑` (`Skeleton.toCountableSkeleton`), the
two forms of "the radius of the mean matrix on a component is the infimum of the share scales on it
of the shares pricing the law" speak of the same objects: the block radius on the component of a
rule is the same real number on both sides (at nonnegative rows), and, on a productive skeleton at a
positive charge, the shares of `G↑` pricing the law read in `[0, ∞]` are exactly the images
(`Skeleton.toCountableShares`, `m ↦ m / n_R`) of the shares of `G` pricing the law, with the same
share scales (`Skeleton.shareScale_toCountableShares`). So the two infima are taken over the same
set of share vectors, and the finite statement is the countable one read through the bridge.

## Main results

* `Skeleton.componentRadius_toCountableSkeleton` — for nonnegative rows, the radius of the mean
  matrix of `G↑` on the component of a rule is `ρ(M_Q|_C)` of the finite mean matrix.
* `Skeleton.image_toCountableShares_chart` — on a productive skeleton, at a positive
  charge and nonnegative rows `Q`: the unnormalised shares of `G↑` whose chart is `Q` read in
  `[0, ∞]` are exactly the images of the unnormalised shares of `G` whose chart is `Q`.

## Modeling decisions

* Rows are read in `[0, ∞]` by `ENNReal.ofReal`, charges in `ℝ≥0` by `Skeleton.toCountableCharge`,
  shares by `Skeleton.toCountableShares`; a countable shares vector is read back as
  `p ↦ m_p · n_R` in `ℝ`, which is faithful because its entries are finite and positive.
* `Skeleton.componentRadius_isInf_shareScale` is re-derived below as an `example` from
  `CountableSkeleton.componentRadius_isInf_shareScale_of_finite_of_isPositiveLaw`, at the finite
  theorem's own hypotheses (productive, positive charge, proper strictly positive law); the
  countable theorem's per-rule charge floor and finiteness of the mean matrix and of the charge per
  node are automatic there, and it asks no productivity. Both proofs stand.

## Scope

* The countable theorem says more: rules with countably many productions and the separate positive
  rule floor (RF) form; neither is read here. The finite theorem's other share-scale statements (the
  safe-law forms) are not joined.

## Tags

countable skeleton, finite skeleton, share scale, component, spectral radius, chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The block radius on a component is the same through the bridge**: for nonnegative rows `Q`,
the radius of the mean matrix of the countable skeleton on the component of `R` is the finite
`ρ(M_Q|_C)`. -/
theorem componentRadius_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (R : V) :
    ((NonnegKernel.toMatrix ((G.toCountableSkeleton).meanMatrix
      fun R p => ENNReal.ofReal (Q R p))).blockOn ((G.toCountableSkeleton).component R)
        ).realRadius = (G.meanMatrix Q).componentRadius (Condensation.component G R) := by
  rw [toMatrix_meanMatrix_toCountableSkeleton hQ, component_toCountableSkeleton R]
  rfl

omit [DecidableEq V] in
/-- **The shares pricing a law are the same through the bridge**: on a productive skeleton, at a
positive charge and nonnegative rows `Q`, the unnormalised shares of the countable
skeleton whose chart is `Q` read in `[0, ∞]` are exactly the countable readings `m / n_R` of the
unnormalised shares `m` whose chart is `Q`. -/
theorem image_toCountableShares_chart (hprod : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : ∀ R p, 0 ≤ Q R p) :
    G.toCountableShares '' {m | G.IsUnnormalizedShares m ∧ G.chart γ m = Q} =
      {m | (G.toCountableSkeleton).IsUnnormalizedShares m ∧
        (G.toCountableSkeleton).chart (G.toCountableCharge γ) m =
          fun R p => ENNReal.ofReal (Q R p)} := by
  ext m
  constructor
  · rintro ⟨m', ⟨hm', hchart⟩, rfl⟩
    refine ⟨isUnnormalizedShares_toCountableShares hm', funext fun R => funext fun p => ?_⟩
    rw [CountableSkeleton.chart_apply,
      pricingOutput_chargedLfp_toCountableSkeleton hprod hγ hm' R p, hchart]
  · rintro ⟨hm, hchart⟩
    have hn : ∀ R, (G.n R : ℝ≥0∞) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
    set m' : G.ProdFun := fun R p => (m R p).toReal * G.n R with hm'def
    have hm' : G.IsUnnormalizedShares m' := fun R p =>
      mul_pos (ENNReal.toReal_pos (hm R p).1.ne' (hm R p).2)
        (Nat.cast_pos.2 (G.n_pos R))
    have heq : G.toCountableShares m' = m := funext fun R => funext fun p => by
      rw [toCountableShares_apply, hm'def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hm R p).2, ENNReal.ofReal_natCast,
        ENNReal.mul_div_cancel_right (hn R) (ENNReal.natCast_ne_top _)]
    refine ⟨m', ⟨hm', funext fun R => funext fun p => ?_⟩, heq⟩
    have h1 := pricingOutput_chargedLfp_toCountableSkeleton hprod hγ hm' R p
    rw [heq, ← CountableSkeleton.chart_apply, hchart] at h1
    have hpos : 0 < G.chart γ m' R p := UnnormalizedSharePricing.pricingOutput_pos hγ hm'
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'
        hprod) R p
    exact ((ENNReal.ofReal_eq_ofReal_iff hpos.le (hQ R p)).1 h1.symm)

/-- The component radius as the least share scale (`Skeleton.componentRadius_isInf_shareScale`),
from the countable form, at the finite theorem's own hypotheses. -/
example (hG : G.Productive) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    (∀ R, ∀ m : G.ProdFun, G.IsUnnormalizedShares m → G.chart γ m = Q →
      ∃ T ∈ Condensation.component G R,
        (G.meanMatrix Q).componentRadius (Condensation.component G R) < G.shareScale m T) ∧
    ∀ R, ∀ ε : ℝ, 0 < ε → ∃ m : G.ProdFun, G.IsUnnormalizedShares m ∧ G.chart γ m = Q ∧
      ∀ T ∈ Condensation.component G R,
        G.shareScale m T < (G.meanMatrix Q).componentRadius (Condensation.component G R) + ε := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := hQ.1
  have hsets := image_toCountableShares_chart hG hγ hQ0
  have hc := CountableSkeleton.componentRadius_isInf_shareScale_of_finite_of_isPositiveLaw
    hγ.hasChargeFloor_toCountableCharge.hasPerRuleChargeFloor
    (hQpos.isPositiveLaw_toProperLaw hQ)
    (fun R S => by
      simp [rows_toProperLaw hQ, meanMatrix_toCountableSkeleton hQ0,
        NonnegKernel.ofMatrix])
    (fun R => by rw [rows_toProperLaw hQ, chargePerNode_toCountableSkeleton
      (fun R p => (hγ R p).le) hQ0]; exact ENNReal.ofReal_ne_top)
  simp only [rows_toProperLaw hQ, componentRadius_toCountableSkeleton hQ0] at hc
  refine ⟨fun R m hm hchart => ?_, fun R ε hε => ?_⟩
  · obtain ⟨T, hT, hlt⟩ := hc.1 R _ (isUnnormalizedShares_toCountableShares hm)
      ((Set.ext_iff.1 hsets _).1 ⟨m, ⟨hm, hchart⟩, rfl⟩).2
    rw [component_toCountableSkeleton R] at hT
    rw [shareScale_toCountableShares (fun R p => (hm R p).le)] at hlt
    exact ⟨T, hT, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Matrix.realRadius_nonneg _)).1 hlt⟩
  · obtain ⟨mc, hmc, hchart, hlt⟩ := hc.2 R ε hε
    obtain ⟨m, ⟨hm, hmchart⟩, rfl⟩ := (Set.ext_iff.1 hsets mc).2 ⟨hmc, hchart⟩
    refine ⟨m, hm, hmchart, fun T hT => ?_⟩
    have h := hlt T (by rw [component_toCountableSkeleton R]; exact hT)
    rw [shareScale_toCountableShares (fun R p => (hm R p).le)] at h
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos (Matrix.realRadius_nonneg _) hε)).1 h

end Skeleton

end PricedGrammars
