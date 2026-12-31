/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ChargeInference
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.TotallySplit
import PricedGrammars.Estimation.ChargeInferenceCone
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic

/-!
# The shape of the inference region

Let `Q` be strictly positive, subcritical rows on a skeleton. The inference
region `𝓔(Q) = {E > 0 : γ_E > 0}` collects the states whose candidate charge
`γ_E(p) = E(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·E(S)` is positive on every production. This file shows
that the positivity of `E` is implied by that of `γ_E`, so the region is an intersection of open
half-spaces, one per production: an open convex cone. The map `E ↦ γ_E` is linear and injective
on all of `ℝ^V`, with `Σ_p Q(p|R)·γ_E(p) = ((I − M_Q)·E)(R)`; its image of the region, the inferred
charges `𝒢(Q)`, is a convex cone spanning a space of dimension `|V|`, open inside the range of
`E ↦ γ_E`, and without interior among all charges once some rule has two productions.

## Main results

* `Skeleton.inferenceRegion_eq` — `𝓔(Q) = {E : γ_E(p) > 0 for every p}`.
* `Skeleton.isOpen_inferenceRegion`, `Skeleton.convex_inferenceRegion` — open and
  convex (a cone by `Skeleton.smul_mem_inferenceRegion`).
* `Skeleton.convex_inferredCharges`, `Skeleton.finrank_span_inferredCharges`,
  `Skeleton.inferredCharges_eq_inter_range`,
  `Skeleton.interior_inferredCharges_eq_empty` — the inferred charges.

## Modeling decisions

* **Topologies.** `ℝ^V` is `V → ℝ` and the charges are `G.ProdFun`, both with their product
  topologies; "cone" is closure under multiplication by every `c > 0`.
* **Dimension.** The dimension of the inferred charges is the dimension of their linear span, and
  is stated when the region is nonempty.
* **Relative openness** is stated as the trace, on the range of `E ↦ γ_E`, of the open set of
  positive charges; "without interior" is `interior 𝒢(Q) = ∅` among all charges.

## Scope

The shape of the region and of its image on a skeleton: openness and convexity at every `Q`, the
other statements at strictly positive, subcritical rows. Whether the region is empty is decided
elsewhere (the selection criterion).

## Tags

charge inference, inference region, convex cone, half-space, linear map, relative interior
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The inference region is open**, at every `Q`: it is cut out by finitely many strict linear
inequalities. -/
theorem isOpen_inferenceRegion (Q : G.ProdFun) : IsOpen (G.inferenceRegion Q) := by
  have h : IsOpen {E : V → ℝ | ∀ R, 0 < E R} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun R => isOpen_lt continuous_const (continuous_apply R)
  exact h.inter
    ((ChargedSolveAnalytic.isOpen_setOf_pos (G := G)).preimage (continuous_candidateCharge Q))

/-- **The inference region is convex**, at every `Q`. -/
theorem convex_inferenceRegion (Q : G.ProdFun) : Convex ℝ (G.inferenceRegion Q) := by
  intro E hE F hF a b ha hb hab
  refine ⟨fun R => convex_Ioi (0 : ℝ) (hE.1 R) (hF.1 R) ha hb hab, fun R p => ?_⟩
  rw [candidateCharge_add_smul]
  exact convex_Ioi (0 : ℝ) (hE.2 R p) (hF.2 R p) ha hb hab

/-- **The inferred charges are convex**, at every `Q`. -/
theorem convex_inferredCharges (Q : G.ProdFun) : Convex ℝ (G.inferredCharges Q) :=
  (convex_inferenceRegion Q).linear_image (G.candidateChargeMap Q)

variable [DecidableEq V]

/-- **The inference region is cut out by the productions alone.** On a skeleton, at strictly
positive, subcritical rows `Q`, a vector whose candidate charge is positive on every production is
itself positive (it is the expected `γ_E`-charge under `Q`), so
`𝓔(Q) = {E : γ_E(p) > 0 for every p}`. -/
theorem inferenceRegion_eq {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) :
    G.inferenceRegion Q = {E | ∀ (R : V) (p : G.Production R), 0 < G.candidateCharge Q E R p} := by
  ext E
  refine ⟨fun h => h.2, fun h => ⟨fun R => ?_, h⟩⟩
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  have hE := expectedCharge_candidateCharge hQpos hQsub E
  have haff := congrFun
    (ChargedChartBijection.expectedCharge_eq_affine hQsub (G.candidateCharge Q E)) R
  have hM : 0 ≤ (G.meanMatrix Q *ᵥ G.expectedCharge (G.candidateCharge Q E) Q) R :=
    Matrix.mulVec_nonneg (G.meanMatrix_nonneg hQ0)
      (ChargedChartBijection.expectedCharge_nonneg h hQ0) R
  have hd : 0 < G.chargePerNode (G.candidateCharge Q E) Q R :=
    Finset.sum_pos (fun p _ => mul_pos (hQpos R p) (h R p)) Finset.univ_nonempty
  rw [Pi.add_apply] at haff
  rw [← hE, haff]
  linarith

/-- **The inferred charges span a space of dimension `|V|`** when the region is nonempty
(strictly positive, subcritical `Q`): the region is open, so it spans `ℝ^V`, and
`E ↦ γ_E` is injective. -/
theorem finrank_span_inferredCharges {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    (hne : (G.inferenceRegion Q).Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (G.inferredCharges Q)) = Fintype.card V := by
  have hspan : Submodule.span ℝ (G.inferenceRegion Q) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    obtain ⟨E, hE⟩ := hne
    refine ⟨E, interior_mono Submodule.subset_span ?_⟩
    rw [(isOpen_inferenceRegion Q).interior_eq]
    exact hE
  have himage : G.inferredCharges Q = ⇑(G.candidateChargeMap Q) '' G.inferenceRegion Q := rfl
  rw [himage, Submodule.span_image, hspan, Submodule.map_top,
    LinearMap.finrank_range_of_inj (candidateCharge_injective hQpos hQsub),
    Module.finrank_fintype_fun_eq_card]

/-- **The inferred charges are open inside the range of `E ↦ γ_E`**: on a skeleton,
at strictly positive, subcritical rows `Q`, `𝒢(Q)` is the trace on that range of the open set
of positive charges. -/
theorem inferredCharges_eq_inter_range {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    G.inferredCharges Q =
      {γ : G.ProdFun | ∀ (R : V) (p : G.Production R), 0 < γ R p} ∩
        Set.range (G.candidateCharge Q) := by
  ext γ
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact ⟨hE.2, E, rfl⟩
  · rintro ⟨hγ, E, rfl⟩
    refine ⟨E, ?_, rfl⟩
    rw [inferenceRegion_eq hQpos hQsub]
    exact hγ

/-- **The inferred charges have no interior among all charges** once some rule has two
productions (strictly positive, subcritical `Q`): they lie in the range of `E ↦ γ_E`, of
dimension `|V|`, while the charges have dimension `Σ_R n_R > |V|`. -/
theorem interior_inferredCharges_eq_empty {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) (h2 : ∃ R : V, 2 ≤ G.n R) :
    interior (G.inferredCharges Q) = ∅ := by
  rcases Set.eq_empty_or_nonempty (interior (G.inferredCharges Q)) with h | hne
  · exact h
  exfalso
  have hsub : G.inferredCharges Q ⊆ (LinearMap.range (G.candidateChargeMap Q) : Set G.ProdFun) := by
    rintro _ ⟨E, _, rfl⟩
    exact ⟨E, rfl⟩
  have htop := Submodule.eq_top_of_nonempty_interior' _ (hne.mono (interior_mono hsub))
  have hrank : Module.finrank ℝ (LinearMap.range (G.candidateChargeMap Q)) = Fintype.card V := by
    rw [LinearMap.finrank_range_of_inj (candidateCharge_injective hQpos hQsub),
      Module.finrank_fintype_fun_eq_card]
  rw [htop, finrank_top, Module.finrank_pi_fintype] at hrank
  have hcard : ∀ R : V, Module.finrank ℝ (G.Production R → ℝ) = G.n R := fun R =>
    Module.finrank_fintype_fun_eq_card ℝ
  simp only [hcard] at hrank
  obtain ⟨R₀, hR₀⟩ := h2
  have hlt : ∑ _R : V, (1 : ℕ) < ∑ R : V, G.n R :=
    Finset.sum_lt_sum (fun R _ => Nat.one_le_iff_ne_zero.2 (G.n_ne_zero R))
      ⟨R₀, Finset.mem_univ _, hR₀⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hrank] at hlt
  exact lt_irrefl _ hlt

end Skeleton

end PricedGrammars
