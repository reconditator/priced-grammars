/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The law of the piece of a derivation drawn on the full skeleton

The *piece* of a derivation is what is left of it after every sub-derivation hanging at a
reference that leaves the root's component is discarded: a derivation of the cut skeleton. This
file identifies the law of the piece. Under the rows a cut pricing outputs, read on the full
skeleton, the piece of a derivation from a rule is distributed exactly as a derivation of the cut
skeleton under the same rows.

## Main results

* `CutDrawnPiece.tsum_ite_piece_eq_weight` — the total weight of the derivations whose piece is a
  given cut derivation is that cut derivation's own weight.
* `CutDrawnPiece.map_piece_derivPMF` — the push-forward of the derivation law along the piece is the
  derivation law of the cut skeleton, at subcritical offspring laws with the same production
  weights.
* `CutDrawnPiece.map_piece_derivationMeasure` — the same statement for derivation measures at proper
  rows subcritical on the skeleton and on its cut.
* `CutDrawnPiece.integrable_pathStat_piece`, `CutDrawnPiece.integral_pathStat_piece_eq` — at a cut
  pricing: integrability of the accumulated cut charge over the piece, and its mean.
* `CutDrawnPiece.map_piece_derivationMeasure_of_cutPricing` — the derivation law of the drawn rows
  of a cut pricing, cut into its pieces, is the derivation law of the cut pricing.

## Modeling decisions

* **The rows do not change.** The piece is taken of a derivation drawn under rows on the full
  skeleton, and it is compared with a derivation drawn under the very same rows on the cut
  skeleton; nothing is renormalised.
* **Almost-sure termination is a hypothesis, read as total mass one.** What makes the discarded
  sub-derivations invisible is that they finish almost surely.

## Scope

The counting statement is at an arbitrary pair of offspring laws with the same production weights,
one on the skeleton and one on its cut; the hypothesis on the ambient law is that every rule's
derivations carry total mass one. Nothing here compares the cut pricing's solved charges with a
re-chart of the drawn rows.

## Tags

cut skeleton, piece, derivation law, push-forward, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace CutDrawnPiece

open PricedGrammars.Skeleton PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The weight of the derivations with a given piece.** Under two offspring laws with the same
production weights, one on the skeleton and one on its cut, and with total mass one at every rule of
the skeleton, the total weight of the derivations from a rule whose piece is a given cut derivation
is that cut derivation's own weight. -/
theorem tsum_ite_piece_eq_weight {L : ProperLaw G}
    {Lc : ProperLaw (Condensation.cutGraph G)}
    (hew : ∀ (R : V) (p : G.Production R), L.productionLaw R p = Lc.productionLaw R p)
    (hmass : ∀ S, mass L S = 1) :
    ∀ {R : V} (σ : (Condensation.cutGraph G).Derivation R),
      ∑' τ : G.Derivation R, (if σ = G.piece τ then derivMass L τ else 0) = derivMass Lc σ := by
  classical
  intro R σ
  induction σ with
  | @node R p chc ih =>
      -- the production-indexed root split, keeping the offspring as a function on the references
      have hsplit := tsum_weight_node L
        (fun τ => if (Derivation.node p chc : (Condensation.cutGraph G).Derivation R)
          = G.piece τ then 1 else 0)
        (fun q c => if (Derivation.node p chc : (Condensation.cutGraph G).Derivation R)
          = G.piece (.node q fun S i => c ⟨S, i⟩) then 1 else 0)
        (fun q ch => rfl)
      simp only [mul_ite, mul_one, mul_zero] at hsplit
      rw [hsplit]
      refine Eq.trans (Finset.sum_eq_single_of_mem p (Finset.mem_univ p) ?_) ?_
      · intro q _ hq
        have hz : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R q U)), G.Derivation x.fst),
            (if (Derivation.node p chc : (Condensation.cutGraph G).Derivation R)
              = G.piece (.node q fun S i => c ⟨S, i⟩) then ∏ z, derivMass L (c z) else 0) = 0 := by
          intro c
          refine if_neg fun hcon => ?_
          rw [G.piece_node q _] at hcon
          simp only [Derivation.node.injEq] at hcon
          exact hq hcon.1.symm
        simp only [hz, tsum_zero, mul_zero]
      · -- the predicate at a reference: the cut child at a reference inside the component is the
            -- piece of the child
        set Pz : (z : (U : V) × Fin (G.mult R p U)) → G.Derivation z.1 → Prop :=
          fun z w => ∀ hS : z.1 ∈ Condensation.component G R,
            chc z.1 (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS).symm z.2) = G.piece w
          with hPz
        have hcond : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
            ((Derivation.node p chc : (Condensation.cutGraph G).Derivation R)
                = G.piece (.node p fun S i => c ⟨S, i⟩)) ↔ ∀ z, Pz z (c z) := by
          intro c
          refine Iff.trans (piece_node_eq_node_iff (G := G) p chc fun S i => c ⟨S, i⟩) ?_
          constructor
          · intro h z hS
            exact h z.1 hS (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS).symm z.2)
          · intro h S hS i
            exact h ⟨S, Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i⟩ hS
        have hsummand : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
            (if (Derivation.node p chc : (Condensation.cutGraph G).Derivation R)
                = G.piece (.node p fun S i => c ⟨S, i⟩) then ∏ z, derivMass L (c z) else 0)
              = ∏ z, (if Pz z (c z) then derivMass L (c z) else 0) := by
          intro c
          by_cases hall : ∀ z, Pz z (c z)
          · rw [if_pos ((hcond c).2 hall)]
            exact (Finset.prod_congr rfl fun z _ => (if_pos (hall z)).symm)
          · rw [if_neg fun h => hall ((hcond c).1 h)]
            obtain ⟨z₀, hz₀⟩ := not_forall.1 hall
            exact (Finset.prod_eq_zero (Finset.mem_univ z₀) (if_neg hz₀)).symm
        have hfactor : ∀ z : (Σ U : V, Fin (G.mult R p U)),
            (∑' w : G.Derivation z.1, if Pz z w then derivMass L w else 0)
              = if hS : z.1 ∈ Condensation.component G R then
                  derivMass Lc (chc z.1 (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS).symm
                      z.2))
                else 1 := by
          intro z
          by_cases hS : z.1 ∈ Condensation.component G R
          · rw [dif_pos hS]
            rw [← ih z.1 (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS).symm z.2)]
            exact tsum_congr fun w => by
              simp only [hPz, forall_prop_of_true hS]
          · rw [dif_neg hS]
            have : ∀ w : G.Derivation z.1, (if Pz z w then derivMass L w else 0) = derivMass L w :=
              fun w => if_pos (by simp only [hPz]; exact fun h => absurd h hS)
            simp only [this]
            exact hmass z.1
        rw [weight_node, hew R p]
        congr 1
        rw [tsum_congr hsummand, ENNReal.tsum_pi_prod
          (fun (z : (Σ U : V, Fin (G.mult R p U))) (w : G.Derivation z.1) =>
            if Pz z w then derivMass L w else 0)]
        simp only [hfactor]
        rw [← Finset.univ_sigma_univ, ← Finset.univ_sigma_univ, Finset.prod_sigma,
          Finset.prod_sigma]
        refine Finset.prod_congr rfl fun S _ => ?_
        by_cases hS : S ∈ Condensation.component G R
        · simp only [dif_pos hS]
          exact Fin.prod_congr' (fun i => derivMass Lc (chc S i))
            (Condensation.cutGraph_mult_of_mem G p hS).symm
        · simp only [dif_neg hS, Finset.prod_const_one]
          refine (Finset.prod_eq_one fun i _ => ?_).symm
          exact absurd i.isLt (by
            have h0 := Condensation.cutGraph_mult_of_not_mem G p hS
            omega)

open Classical in
/-- **The law of the piece.** The push-forward along the piece of the derivation law of a skeleton
is the derivation law of its cut skeleton, at two offspring laws with the same production weights.
Here `L` and `Lc` are subcritical. -/
theorem map_piece_derivPMF {L : ProperLaw G} {Lc : ProperLaw (Condensation.cutGraph G)}
    (hew : ∀ (R : V) (p : G.Production R), L.productionLaw R p = Lc.productionLaw R p)
    (hsub : IsSubcritical L) (hsubc : IsSubcritical Lc) (R : V) :
    PMF.map (G.piece (R := R)) (derivPMF L hsub R) = derivPMF Lc hsubc R := by
  refine PMF.ext fun σ => ?_
  rw [PMF.map_apply]
  exact tsum_ite_piece_eq_weight hew (fun S => mass_eq_one L hsub S) σ

/-- **The law of the piece, as a derivation measure.** Under proper rows on the skeleton whose mean
matrices are subcritical on the skeleton and on its cut, the push-forward along the piece of the
derivation measure is the derivation measure of the cut skeleton at the very same rows. -/
theorem map_piece_derivationMeasure (G : Skeleton V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQc : (Condensation.cutGraph G).IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hsubc : (Condensation.cutGraph G).IsSubcriticalLaw Q) (R : V) :
    MeasureTheory.Measure.map (G.piece (R := R)) (G.derivationMeasure Q hQ R)
      = (Condensation.cutGraph G).derivationMeasure Q hQc R := by
  have hL := G.isSubcritical_rowsLaw hQ hsub
  have hLc := (Condensation.cutGraph G).isSubcritical_rowsLaw hQc hsubc
  rw [G.derivationMeasure_of_isSubcritical Q hQ R hL,
    (Condensation.cutGraph G).derivationMeasure_of_isSubcritical Q hQc R hLc,
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    map_piece_derivPMF (fun T q => by
      rw [G.rowsLaw_productionLaw_apply Q hQ]; rfl)
      hL hLc R]

/-- **The accumulated cut charge over the piece is integrable.** Under the law a cut pricing draws
on the full skeleton, the accumulated cut charge over the piece of a derivation is integrable. -/
theorem integrable_pathStat_piece (cp : G.CutPricing) (R : V) :
    MeasureTheory.Integrable (fun τ : G.Derivation R => (G.piece τ).pathStat cp.charge)
      (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R) := by
  have hmap : MeasureTheory.Measure.map (G.piece (R := R))
      (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R) = cp.derivationMeasure R :=
    map_piece_derivationMeasure G cp.drawnRows_isProperLaw cp.output_isProperLaw
      (CutPricing.isSubcriticalLaw_drawnRows cp)
      (PricedGrammar.isSubcriticalLaw_output cp) R
  have hae : AEMeasurable (G.piece (R := R))
      (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R) :=
    Measurable.of_discrete.aemeasurable
  have hsm : MeasureTheory.AEStronglyMeasurable
      (fun σ : (Condensation.cutGraph G).Derivation R => σ.pathStat cp.charge)
      (MeasureTheory.Measure.map (G.piece (R := R))
        (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R)) :=
    (Measurable.of_discrete.stronglyMeasurable).aestronglyMeasurable
  have hint : MeasureTheory.Integrable
      (fun σ : (Condensation.cutGraph G).Derivation R => σ.pathStat cp.charge)
      (MeasureTheory.Measure.map (G.piece (R := R))
        (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R)) := by
    rw [hmap]
    exact PricedGrammar.integrable_pathStat cp cp.charge R
  exact (MeasureTheory.integrable_map_measure hsm hae).1 hint

/-- **The mean of the accumulated cut charge over the piece is the cut solved charge.** Under the
law a cut pricing draws on the full skeleton, the mean of the accumulated cut charge over the piece
of a derivation from `R` is the cut pricing's solved charge at `R` (the piece is distributed
as a derivation of the cut skeleton, `CutDrawnPiece.map_piece_derivationMeasure`). -/
theorem integral_pathStat_piece_eq (cp : G.CutPricing) (R : V) :
    ∫ τ, (G.piece τ).pathStat cp.charge
      ∂G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R = cp.solvedCharge R := by
  have hmap : MeasureTheory.Measure.map (G.piece (R := R))
      (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R) = cp.derivationMeasure R :=
    map_piece_derivationMeasure G cp.drawnRows_isProperLaw cp.output_isProperLaw
      (CutPricing.isSubcriticalLaw_drawnRows cp)
      (PricedGrammar.isSubcriticalLaw_output cp) R
  have hae : AEMeasurable (G.piece (R := R))
      (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R) :=
    Measurable.of_discrete.aemeasurable
  have hsm : MeasureTheory.AEStronglyMeasurable
      (fun σ : (Condensation.cutGraph G).Derivation R => σ.pathStat cp.charge)
      (MeasureTheory.Measure.map (G.piece (R := R))
        (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R)) :=
    (Measurable.of_discrete.stronglyMeasurable).aestronglyMeasurable
  have hint : MeasureTheory.Integrable
      (fun σ : (Condensation.cutGraph G).Derivation R => σ.pathStat cp.charge)
      (MeasureTheory.Measure.map (G.piece (R := R))
        (G.derivationMeasure cp.drawnRows cp.drawnRows_isProperLaw R)) := by
    rw [hmap]
    exact PricedGrammar.integrable_pathStat cp cp.charge R
  rw [← MeasureTheory.integral_map hae hsm, hmap]
  exact PricedGrammar.statMean_charge_eq_solvedCharge_apply cp R

open MeasureTheory Matrix in
/-- On a skeleton, the derivation law of the drawn rows of a cut pricing, cut into
its pieces, is the derivation law of the cut pricing. -/
theorem map_piece_derivationMeasure_of_cutPricing {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing) (R : V) :
    MeasureTheory.Measure.map G.piece (G.derivationMeasure cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) R) =
    PricedGrammars.Skeleton.PricedGrammar.derivationMeasure cp R :=
  map_piece_derivationMeasure G cp.drawnRows_isProperLaw cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp)
    (PricedGrammar.isSubcriticalLaw_output cp) R

end CutDrawnPiece

end PricedGrammars
