/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# The bottom-up Diversity solve is one global solve

At every share vector `m` on a productive skeleton, the Diversity export vector is computed by one
order-free pass: the lagged global iteration of the export map is exact at every rule of closure
size at most `k` from pass `k` on, whatever the start, and pass `|V|` is the Diversity export
vector. At the Diversity export vector, the Diversity solved charges are the unique positive
solution of the harmonic equation `n_R / Γ̄_D(R) = Σ_p m_p / (γ(p) + inSum(p))` of the cut skeleton,
the drawn rows are strictly positive and subcritical (proved in `DiversityTicket`:
`Skeleton.isPositiveLaw_diversityRows_diversityExportVectorAt`,
`Skeleton.isSubcriticalLaw_diversityRows_diversityExportVectorAt`), and the logarithm of the
Diversity export vector on a component is the Neumann solve of the block of that component.

## Main results

* `Skeleton.exportIter_eq_diversityExportVectorAt_of_closureSize_le` — pass `j` of the lagged
  iteration, `j ≥ k`, equals the Diversity export vector at every rule of closure size at most `k`,
  from any start.
* `Skeleton.exportIter_card_eq_diversityExportVectorAt` — pass `|V|` is the Diversity export vector.
* `Skeleton.eq_diversityChargedLfp_of_harmonic` — on a skeleton, at
  positive unnormalised shares `m` and a positive export vector, a positive solution of the harmonic
  equation of the cut skeleton is the Diversity solved-charge vector.
* `Skeleton.log_diversityExportVectorAt_eq_neumannSolve` — the logarithm of the Diversity export
  vector on the component of `R` is the Neumann solve of the block of the component, on a productive
  skeleton at a share vector.
* `Skeleton.n_div_diversityChargedLfp_eq_sum_inSum` — on a productive skeleton, at a share vector
  and its Diversity export vector, the Diversity solved charges solve the harmonic equation of the
  cut skeleton.
* `Skeleton.eq_diversityChargedLfp_diversityExportVectorAt_of_harmonic` — at a share vector, on
  every skeleton, a positive harmonic solution at the Diversity export vector is the vector of its
  solved charges.

## Modeling decisions

* **No order on the components.** The bottom-up procedure is stated through its order-free form, the
  lagged iteration `exportIter`; exactness is indexed by the closure size, the number of rules in
  the down-closure (`Condensation.closureSize`).
* **Uniqueness through the fixed point.** A positive solution of the harmonic equation is a fixed
  point of the cut skeleton, and the fixed point at a positive charge and positive unnormalised
  shares is unique.

## Scope

The harmonic equation and the Neumann solve are stated on productive skeletons, at every share
vector; the exactness of the passes holds on every skeleton at any shares, and the two uniqueness
statements ask for a positive solution and not for productivity. Except for
`Skeleton.eq_diversityChargedLfp_of_harmonic`, which is at any positive export vector, the
statements are read at the Diversity export vector `diversityExportVectorAt m`; the ledger on a
component is the one of any Diversity export vector, read at that export vector.

## Tags

Diversity, export vector, one pass, harmonic equation, uniqueness, Neumann solve
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **One pass from any start**: at all shares, pass `j` of the lagged iteration from any start
equals the Diversity export vector at every rule whose closure size is at most some `k ≤ j`. -/
theorem exportIter_eq_diversityExportVectorAt_of_closureSize_le (m : G.ProdFun) (pool₀ : V → ℝ) (R :
    V)
    {k j : ℕ} (hk : Condensation.closureSize G R ≤ k) (hkj : k ≤ j) :
    G.exportIter m pool₀ j R = G.diversityExportVectorAt m R := by
  rw [diversityExportVectorAt_eq]
  exact G.exportIter_eq_exportIter_of_closureSize_le m pool₀ 1 R j (Fintype.card V) (hk.trans hkj)
    (Finset.card_le_univ _)

/-- **Pass `|V|` is the Diversity export vector**, from any start. -/
theorem exportIter_card_eq_diversityExportVectorAt (m : G.ProdFun) (pool₀ : V → ℝ) :
    G.exportIter m pool₀ (Fintype.card V) = G.diversityExportVectorAt m :=
  funext fun R => G.exportIter_eq_diversityExportVectorAt_of_closureSize_le m pool₀ R
    (Finset.card_le_univ _) le_rfl

/-- **Uniqueness of the harmonic solution.** On a skeleton, at a strictly positive
export vector and positive unnormalised shares, a strictly positive `Γ` with
`n_R / Γ(R) = Σ_p m_p / (γ(p) + inSum(p))` at every rule is the Diversity solved-charge vector. -/
theorem eq_diversityChargedLfp_of_harmonic {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : ∀ R, 0 < Γ R)
    (h : ∀ R, (G.n R : ℝ) / Γ R =
      ∑ p : G.Production R, m R p / (Condensation.charge G pool R p + Condensation.inSum G Γ R p)) :
    Γ = G.diversityChargedLfp pool m := by
  rw [diversityChargedLfp_eq]
  refine (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (G := Condensation.cutGraph G) (Condensation.charge_pos G pool hpool) hm
    ⟨fun R => (hΓ R).le, fun R => ?_⟩).symm
  have hsum : ∑ p : G.Production R, m R p * ((Condensation.cutGraph G).prodCharge
      (Condensation.charge G pool) Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
    rw [h R]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Condensation.baseProdCharge_eq_prodCharge, div_eq_mul_inv]
    rfl
  have hnR : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  unfold Skeleton.chargedPhiAtShares
  change (G.n R : ℝ) / ∑ p : G.Production R, m R p * ((Condensation.cutGraph G).prodCharge
      (Condensation.charge G pool) Γ p)⁻¹ = Γ R
  rw [hsum, div_div_cancel₀ hnR]

/-- **The logarithm of the Diversity export vector on a component is the Neumann solve of its
block**: at any shares on a productive skeleton, `ln eff|_C = (I − M_C)^{-1}(ln N_walk + P·g − P·ln
m)|_C` at the Diversity export vector. Here `m` is a share vector. -/
theorem log_diversityExportVectorAt_eq_neumannSolve (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    Real.log (G.diversityExportVectorAt m R) =
      ((G.diversityMean (G.diversityExportVectorAt m) m).blockOn (↑(Condensation.component G R) :
          Set V)
        |>.neumannSolve fun S =>
          Real.log (Condensation.walkCount G (G.diversityChargedLfp
              (G.diversityExportVectorAt m) m) S) +
          ∑ q : G.Production S, G.diversityRows (G.diversityExportVectorAt m) m S q *
            G.stayGain (G.diversityExportVectorAt m) m S q -
          ∑ q : G.Production S, G.diversityRows (G.diversityExportVectorAt m) m S q * Real.log (m S
              q)) R
              := by
  have hF := G.isDiversityExportVector_diversityExportVectorAt m
  have h := (G.exportVector_componentLedger hG m hm _ hF).2.1 R
  rwa [hF.2] at h

/-- **The harmonic equation of the cut skeleton at the Diversity export vector.** At every share
vector on a productive skeleton, the Diversity solved charges at the Diversity
export vector solve `n_R/Γ̄(R) = Σ_p m_p/(γ_D(p) + Σ_{S ∈ C(R)} c_p(S)·Γ̄(S))` at every rule (they
are its unique positive solution, `Skeleton.eq_diversityChargedLfp_of_harmonic`). -/
theorem n_div_diversityChargedLfp_eq_sum_inSum (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    (G.n R : ℝ) / G.diversityChargedLfp (G.diversityExportVectorAt m) m R =
      ∑ p : G.Production R, m R p / (G.diversityChargeAt m R p +
        Condensation.inSum G (G.diversityChargedLfp (G.diversityExportVectorAt m) m) R p) := by
  have hF := G.isDiversityExportVector_diversityExportVectorAt m
  rw [G.n_div_diversityChargedLfp_eq_sum hG hF.1 hm R]
  exact Finset.sum_congr rfl fun p _ => by rw [diversityProdCharge_eq_charge_add_inSum]; rfl

end Skeleton

open Filter Topology in
open scoped Matrix in
/-- **The ledger on a component at equal shares**: `ln eff_D` on the component of `R₀` is the
Neumann solve of the component's block of the base's mean matrix at the source `ln N_walk,D +
P_D·g_D`. Here `G` is productive. -/
theorem DiversityEnclosure.log_diversityExportVector_eq_neumannSolve_component {V : Type*} [Fintype
    V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (hG : G.Productive)
    {R₀ R : V} (hR : R ∈ PricedGrammars.Condensation.component G R₀) :
    Real.log (G.diversityExportVector R) = (G.diversityBase.mean.blockOn
    (↑(PricedGrammars.Condensation.component G R₀) : Set V)).neumannSolve (fun S ↦ Real.log
    (PricedGrammars.Condensation.walkCount G G.diversityBase.solvedCharge S) + ∑ q,
    G.diversityBase.rows S q * G.stayGain G.diversityExportVector G.equalShares S q) R := by
  have h := G.log_diversityExportVectorAt_eq_neumannSolve hG G.equalShares
    Skeleton.isShareVector_equalShares R
  rw [Condensation.component_eq_of_mem G hR] at h
  have h0 : ∀ S (q : G.Production S), Real.log (G.equalShares S q) = 0 := fun _ _ => Real.log_one
  simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h

/-- At a share vector on a skeleton, the solved charges of the diversity export
vector are the only positive solution of the harmonic equation at the diversity charge. -/
theorem Skeleton.eq_diversityChargedLfp_diversityExportVectorAt_of_harmonic {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {m : G.ProdFun} (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : ∀ (R : V), (0 : ℝ) < Γ R)
    (h : ∀ (R : V), (↑(G.n R) : ℝ) / Γ R = ∑ p, m R p / (G.diversityChargeAt m R p
        + PricedGrammars.Condensation.inSum G Γ R p)) :
    Γ = G.diversityChargedLfp (G.diversityExportVectorAt m) m :=
  G.eq_diversityChargedLfp_of_harmonic (G.isDiversityExportVector_diversityExportVectorAt
      m).1
    hm.1 hΓ h

end PricedGrammars
