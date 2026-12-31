/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ComponentSystems
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.DerivationLaw.Moments.CutDrawnRechart
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# The cut solved charges against those the drawn rows carry on the full skeleton

A cut pricing prices the cut skeleton and its rows are then read on the full skeleton. Re-charting
those rows at the cut pricing's own charge produces a second solved charge on the full
skeleton: the same charge, the same rows, but the references the cut deleted now contribute. This
file compares the two.

## Main results

* `CutDrawnComparison.sub_eq_neumannSolve_exportSolvedCharge` — the gap between the re-charted
  solved charge and the cut solved charge is the accumulated-charge solve, on the full skeleton,
  of what the deleted references export.
* `CutDrawnComparison.solvedCharge_le_rechartChargedLfp` — the cut solved charge never
  exceeds the re-charted solved charge.
* `CutDrawnComparison.rechartChargedLfp_eq_solvedCharge_iff` — they agree at a rule exactly
  when no production of a rule of that rule's component references a rule outside the component.
* `CutDrawnComparison.rechart_eq_shares_iff` — the re-chart returns the cut pricing's own shares at
  a rule exactly when the re-charted ratio of every production of that rule equals the cut
  ratio.

## Modeling decisions

* **The comparison is at the cut pricing's own charge.** Both solved charges carry the same
  charge and the same rows; only the mean matrix differs.
* **The gap is an exported charge.** What the cut deletes is measured by the solved charge the
  deleted references carry at the cut pricing's own solved charge, propagated on the full
  skeleton.

## Scope

The standing hypothesis is that every rule of the skeleton carries a production. The equality
criterion is stated with the component of the rule read in full; nothing here is claimed about a
proper sub-collection of the component, and nothing here identifies the gap with a spectral
quantity.

## Tags

cut pricing, cut law, re-chart, component, exported charge, skeleton
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix

namespace PricedGrammars

namespace CutDrawnComparison

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **What the deleted references export**: at each rule, the solved charge the references the cut
skeleton deletes carry, priced at the cut pricing's own solved-charge vector. -/
noncomputable def exportSolvedCharge (cp : G.CutPricing) : V → ℝ :=
  fun T => ∑ S, (cp.drawnMean T S - cp.meanMat T S) * cp.solvedCharge S

/-- The exported solved charge as a difference of mean-matrix actions. -/
lemma exportSolvedCharge_eq (cp : G.CutPricing) :
    exportSolvedCharge cp = cp.drawnMean *ᵥ cp.solvedCharge - cp.meanMat
        *ᵥ cp.solvedCharge := by
  funext T
  simp only [exportSolvedCharge, Pi.sub_apply, Matrix.mulVec_apply_eq_sum,
      ← Finset.sum_sub_distrib,
    sub_mul]

/-- The exported solved charge is nonnegative. -/
lemma exportSolvedCharge_nonneg (cp : G.CutPricing) (T : V) :
    0 ≤ exportSolvedCharge cp T :=
  Finset.sum_nonneg fun S _ => mul_nonneg (sub_nonneg.2 (meanMat_le_drawnMean cp T S))
    (PricedGrammar.solvedCharge_pos cp S).le

/-- **The gap is the exported charge, accumulated on the full skeleton.** The difference between the
expected charge the drawn rows carry at the cut charge on the full skeleton and the cut pricing's
own solved charge is the accumulated-charge solve of the exported solved charge. -/
theorem sub_eq_neumannSolve_exportSolvedCharge (cp : G.CutPricing) :
    CutPricing.rechartChargedLfp (G := G) cp.charge cp - cp.solvedCharge
      = cp.drawnMean.neumannSolve (exportSolvedCharge cp) := by
  have hsub := CutPricing.isSubcriticalLaw_drawnRows cp
  have haff : CutPricing.rechartChargedLfp (G := G) cp.charge cp
      = G.chargePerNode cp.charge cp.drawnRows
        + cp.drawnMean *ᵥ CutPricing.rechartChargedLfp (G := G) cp.charge cp := by
    rw [CutDrawnRechart.rechartChargedLfp_eq_expectedCharge cp cp.charge_pos]
    exact ChargedChartBijection.expectedCharge_eq_affine hsub cp.charge
  have hcut : cp.solvedCharge = cp.chargePerNode + cp.meanMat *ᵥ cp.solvedCharge :=
    cp.solvedCharge_eq_chargePerNode_add_meanMat_mulVec
  have hsub' : spectralRadius ℂ (cp.drawnMean.map Complex.ofReal) < 1 := hsub
  refine Matrix.eq_neumannSolve_of_spectralRadius_lt_one hsub' ?_
  rw [Matrix.mulVec_sub, exportSolvedCharge_eq]
  funext R
  have h1 := congrFun haff R
  have h2 := congrFun hcut R
  have hd : cp.chargePerNode R = G.chargePerNode cp.charge cp.drawnRows R := rfl
  simp only [Pi.sub_apply, Pi.add_apply, hd] at h1 h2 ⊢
  linarith

/-- **The cut solved charge never exceeds the re-charted solved charge.** Restoring the
references the cut deleted can only raise the accumulated charge. -/
theorem solvedCharge_le_rechartChargedLfp (cp : G.CutPricing) (R : V) :
    cp.solvedCharge R ≤ CutPricing.rechartChargedLfp (G := G) cp.charge cp R := by
  have h := congrFun (sub_eq_neumannSolve_exportSolvedCharge cp) R
  have hnn : 0 ≤ cp.drawnMean.neumannSolve (exportSolvedCharge cp) R :=
    Matrix.neumannSolve_nonneg (G.meanMatrix_nonneg cp.output_isProperLaw.1)
      (exportSolvedCharge_nonneg cp) R
  have hsub : (0 : ℝ) ≤ CutPricing.rechartChargedLfp (G :=
      G) cp.charge cp R - cp.solvedCharge R := by
    rw [show CutPricing.rechartChargedLfp (G := G) cp.charge cp R - cp.solvedCharge R
      = (CutPricing.rechartChargedLfp (G := G) cp.charge cp - cp.solvedCharge) R from rfl, h]
    exact hnn
  linarith

/-- **A closed component is invisible to the deleted references.** If no production of a rule of a
component references a rule outside it, no power of the mean matrix of the drawn rows has a nonzero
entry from a rule of the component to a rule outside it. -/
lemma pow_drawnMean_eq_zero_of_closed (cp : G.CutPricing) {R : V}
    (hcl : ∀ T ∈ Condensation.component G R, ∀ (p : G.Production T) (S : V),
      S ∉ Condensation.component G R → G.mult T p S = 0) (k : ℕ) :
    ∀ T ∈ Condensation.component G R, ∀ U ∉ Condensation.component G R, (cp.drawnMean ^ k) T U = 0
        := by
  induction k with
  | zero =>
      intro T hT U hU
      have hne : T ≠ U := fun h => hU (h ▸ hT)
      simp [hne]
  | succ k ih =>
      intro T hT U hU
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun W _ => ?_
      by_cases hW : W ∈ Condensation.component G R
      · have : cp.drawnMean W U = 0 :=
          Finset.sum_eq_zero fun p _ => by
            rw [hcl W hW p U hU]
            simp
        rw [this, mul_zero]
      · rw [ih T hT W hW, zero_mul]

/-- **The gap closes exactly on a closed component.** The expected charge the drawn rows carry at
the cut charge agrees with the cut solved charge at a rule exactly when no production of a rule of
that rule's component references a rule outside the component. -/
theorem rechartChargedLfp_eq_solvedCharge_iff (cp : G.CutPricing) (R : V) :
    CutPricing.rechartChargedLfp (G := G) cp.charge cp R = cp.solvedCharge R ↔
      ∀ T ∈ Condensation.component G R, ∀ (p : G.Production T) (S : V),
        S ∉ Condensation.component G R → G.mult T p S = 0 := by
  have hpos : ∀ T (p : G.Production T), 0 < cp.drawnRows T p := fun T p =>
    cp.output_pos T p
  have hsubc := CutPricing.isSubcriticalLaw_drawnRows cp
  have hsub' : spectralRadius ℂ (cp.drawnMean.map Complex.ofReal) < 1 := hsubc
  have hgap := congrFun (sub_eq_neumannSolve_exportSolvedCharge cp) R
  have hgap' : CutPricing.rechartChargedLfp (G := G) cp.charge cp R - cp.solvedCharge R
      = ∑' k : ℕ, ((cp.drawnMean ^ k) *ᵥ exportSolvedCharge cp) R := hgap
  constructor
  · intro heq T hT p S hS
    by_contra hmult
    have hMnn : ∀ i j : V, 0 ≤ cp.drawnMean i j :=
      G.meanMatrix_nonneg fun A q => (hpos A q).le
    have hcutTS : cp.meanMat T S = 0 :=
      Finset.sum_eq_zero fun q _ => by
        rw [Condensation.cutGraph_mult_of_not_mem G q
          (by rwa [Condensation.component_eq_of_mem G hT])]
        simp
    have hdrawnTS : 0 < cp.drawnMean T S := by
      refine Finset.sum_pos' (fun q _ => mul_nonneg (hpos T q).le (Nat.cast_nonneg _))
        ⟨p, Finset.mem_univ p, mul_pos (hpos T p) ?_⟩
      exact_mod_cast Nat.pos_of_ne_zero hmult
    have hETpos : 0 < exportSolvedCharge cp T := by
      refine Finset.sum_pos' (fun U _ => mul_nonneg (sub_nonneg.2 (meanMat_le_drawnMean cp T U))
        (PricedGrammar.solvedCharge_pos cp U).le) ⟨S, Finset.mem_univ S, ?_⟩
      exact mul_pos (by rw [hcutTS, sub_zero]; exact hdrawnTS)
        (PricedGrammar.solvedCharge_pos cp S)
    obtain ⟨j, hjpos⟩ : ∃ j : ℕ, 0 < (cp.drawnMean ^ j) R T := by
      rcases (Condensation.mem_component_iff G R T).1 hT with rfl | ⟨hRT, -⟩
      · exact ⟨0, by simp⟩
      · obtain ⟨k, -, hk⟩ := reachable_meanMatrix_of_reach hpos hRT
        exact ⟨k, hk⟩
    have hnonneg : ∀ k : ℕ, 0 ≤ ((cp.drawnMean ^ k) *ᵥ exportSolvedCharge cp) R := by
      intro k
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_nonneg fun U _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn k R U)
        (exportSolvedCharge_nonneg cp U)
    have hterm : 0 < ((cp.drawnMean ^ j) *ᵥ exportSolvedCharge cp) R := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine lt_of_lt_of_le (mul_pos hjpos hETpos) ?_
      exact Finset.single_le_sum
        (f := fun U => (cp.drawnMean ^ j) R U * exportSolvedCharge cp U)
        (fun U _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn j R U)
          (exportSolvedCharge_nonneg cp U)) (Finset.mem_univ T)
    have hpostsum : 0 < ∑' k : ℕ, ((cp.drawnMean ^ k) *ᵥ exportSolvedCharge cp) R :=
      lt_of_lt_of_le hterm
        ((Matrix.summable_pow_mulVec_of_spectralRadius_lt_one hsub' _ R).le_tsum j fun k _
            => hnonneg k)
    rw [← hgap', heq, sub_self] at hpostsum
    exact absurd hpostsum (lt_irrefl 0)
  · intro hcl
    have hzero : ∀ k : ℕ, ((cp.drawnMean ^ k) *ᵥ exportSolvedCharge cp) R = 0 := by
      intro k
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_eq_zero fun U _ => ?_
      by_cases hU : U ∈ Condensation.component G R
      · have : exportSolvedCharge cp U = 0 :=
          Finset.sum_eq_zero fun S _ => by
            by_cases hS : S ∈ Condensation.component G R
            · have h1 : cp.meanMat U S = cp.drawnMean U S :=
                Finset.sum_congr rfl fun q _ => by
                  rw [Condensation.cutGraph_mult_of_mem G q
                    (by rwa [Condensation.component_eq_of_mem G hU] : S ∈ Condensation.component G
                        U)]
                  rfl
              rw [h1, sub_self, zero_mul]
            · have h1 : cp.drawnMean U S = 0 :=
                Finset.sum_eq_zero fun q _ => by rw [hcl U hU q S hS]; simp
              have h2 : cp.meanMat U S = 0 :=
                Finset.sum_eq_zero fun q _ => by
                  rw [Condensation.cutGraph_mult_of_not_mem G q
                    (by rwa [Condensation.component_eq_of_mem G hU])]
                  simp
              rw [h1, h2, sub_self, zero_mul]
        rw [this, mul_zero]
      · rw [pow_drawnMean_eq_zero_of_closed cp hcl k R (Condensation.mem_component_self G R) U hU,
          zero_mul]
    have : CutPricing.rechartChargedLfp (G := G) cp.charge cp R - cp.solvedCharge R = 0 := by
      rw [hgap']
      simp [hzero]
    linarith

/-- **The re-chart returns the cut shares exactly when the ratios agree.** At a rule, the
share vector whose chart is the drawn rows at the cut charge agrees with the cut pricing's own
shares exactly when, at every production of that rule, the ratio of the re-charted production
charge to the re-charted solved charge equals the cut ratio. -/
theorem rechart_eq_shares_iff (cp : G.CutPricing) (R : V) :
    (∀ p : G.Production R, CutPricing.rechart (G := G) cp.charge cp R p = cp.shares R p) ↔
      ∀ p : G.Production R, CutPricing.rechartProdCharge (G := G) cp.charge cp R p /
          CutPricing.rechartChargedLfp (G := G) cp.charge cp R =
        cp.prodSolvedCharge R p / cp.solvedCharge R := by
  obtain ⟨γ, hγ⟩ : ∃ γ : G.ProdFun, γ = cp.charge := ⟨cp.charge, rfl⟩
  have hγpos : G.IsPositiveCharge γ := by rw [hγ]; exact cp.charge_pos
  rw [← hγ]
  have hn : ((G.n R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hWc : cp.solvedCharge R ≠ 0 := (PricedGrammar.solvedCharge_pos cp R).ne'
  have hW' : CutPricing.rechartChargedLfp (G := G) γ cp = G.expectedCharge γ cp.drawnRows :=
    CutDrawnRechart.rechartChargedLfp_eq_expectedCharge cp hγpos
  have hwp : CutPricing.rechartProdCharge (G :=
      G) γ cp = G.prodChargeAtExpected γ cp.drawnRows := by
    rw [CutPricing.rechartProdCharge_eq (G := G) γ cp, hW']
    funext T q
    rw [G.prodChargeAtExpected_apply, G.prodChargeFun_apply]
  refine forall_congr' fun p => ?_
  have hQ : 0 < cp.drawnRows R p := cp.output_pos R p
  have hA : ((G.n R : ℕ) : ℝ) * cp.drawnRows R p ≠ 0 := by positivity
  have hlhs : CutPricing.rechart (G := G) γ cp R p
      = ((G.n R : ℕ) : ℝ) * cp.drawnRows R p *
        (CutPricing.rechartProdCharge (G := G) γ cp R p /
          CutPricing.rechartChargedLfp (G := G) γ cp R) := by
    rw [CutPricing.rechart_eq (G := G) γ cp, G.chartInv_apply, hwp, hW', mul_div_assoc]
  have hshare : cp.shares R p
      = ((G.n R : ℕ) : ℝ) * cp.drawnRows R p * (cp.prodSolvedCharge R p
          / cp.solvedCharge R) := by
    have h := cp.output_mul_prodSolvedCharge R p
    have h2 : cp.shares R p * cp.solvedCharge R
        = ((G.n R : ℕ) : ℝ) * (PricedGrammar.output cp R p
            * PricedGrammar.prodSolvedCharge cp R p) := by
      rw [h]; field_simp
    have hd : cp.drawnRows R p = PricedGrammar.output cp R p := rfl
    rw [hd]
    field_simp
    linear_combination h2
  rw [hlhs, hshare]
  exact mul_right_inj' hA


end CutDrawnComparison

end PricedGrammars
