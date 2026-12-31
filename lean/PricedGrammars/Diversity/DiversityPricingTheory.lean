/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.ImpliedCharge
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.Pricing.CutSkeletonChartRadius

/-!
# The Diversity pricing at a positive export vector: fixed point, rows, cut equation, and its safety
  certificate

Fix a productive skeleton, a strictly positive export vector `pool` and a share vector
`m`. The Diversity solved charges `Γ̄` are the from-zero solve of the cut skeleton at the charge
`γ_pool` and the shares `m`. This module proves the basic facts every later statement about the
Diversity pricing reads — the fixed point, the drawn rows, the cut equation and the equal-share
identification — and collects them, with the component radius bound, into one certificate that the
Diversity pricing is a safe pricing: its charge is positive, the cut skeleton is productive, the
cut solve is the unique fixed point, strictly positive and the limit of every fair iteration, the
drawn rows are proper, positive and subcritical, every component carries the cut equation
`Γ̄ = d + M_C Γ̄` with the radius bound `ρ(M_C) ≤ 1 − min_C d / max_C Γ̄ < 1`, the pricing is
share-accounted with implied charge `γ_pool`, and the radius of the mean matrix is the largest
component radius, below one.

## Main results

The basic facts (productive, every positive export vector, every share vector):

* `Skeleton.diversityChargedLfp_isNonnegFixedPoint_and_pos` — `Γ̄` is a fixed
  point of the cut skeleton at `(γ_pool, m)` and is strictly positive.
* `Skeleton.diversityRows_isProperLaw_and_summable` — the rows drawn on the full skeleton
  are proper, strictly positive and subcritical, and the entropy family of their derivation law
  is summable from every rule.
* `Skeleton.diversityChargedLfp_eq_chargePerNode_add_sum_component` — the cut equation
  `Γ̄(R) = d(R) + Σ_{S ∈ C(R)} M(R,S)·Γ̄(S)`, with `d` the charge per node and `M` the
  mean matrix of the rows on the full skeleton.
* `Skeleton.n_div_diversityChargedLfp_eq_sum` — `n_R / Γ̄(R) = Σ_p m_p / Γ̄(p)`.
* `Skeleton.diversityChargedLfp_equalShares_eq_baseChargedLfp`,
  `Skeleton.diversityRows_equalShares_eq_baseAssign` — at equal shares the Diversity
  solved charges and rows are the base solved charges and base assignment at the export vector.

The certificate:

* `Skeleton.diversityPricing_certificate` — the full certificate of the Diversity pricing
  at `(pool, m)`, every clause listed above.

## Modeling decisions

* **Everything is read in pricing coordinates.** The rows are the pricing output of the cut skeleton
  at the solved charges; no probability row is formed otherwise or edited.
* **General export vector, general shares.** Every statement holds at every strictly positive export
  vector and every share vector (the fixed-point clause needs only positive unnormalised shares).
* **The cut equation keeps only in-component references.** The mean matrix `M` counts every
  reference of the full skeleton, but the cut equation sums it only over the component of the rule:
  references leaving a component are not part of the solved charges through the productions of the
  cut skeleton.
* **The component radius is read on the block.** The mean matrix of the drawn rows carries mass out
  of a component, so `C` is not forward closed for it; the bound is proved for the block `M_C`,
  which is forward closed on `C` and has the same block, through the block bound
  `Matrix.componentRadius_le_of_sum_comp_le` of `ComponentSystems`.
* **Minima and maxima over a component** are the finset infimum and supremum over `C(R)`, nonempty
  because it contains `R`. The lower bound on `d` is stated against every lower bound of the
  charge on the productions of the component.

## Scope

The basic facts are packagings of the fixed-point, chart and ledger theory of the cut skeleton at
the charge `γ_pool`, plus one summation identity for the cut equation. No Diversity-export-vector
property of `pool` is used: everything here is about the pricing at a given export vector, not about
which export vector the export map reproduces. The radius bound is strict but stated through the
component minimum of `d` and maximum of `Γ̄`, not as a closed number.

## Tags

diversity, cut skeleton, nonnegative fixed point, drawn rows, cut equation, certificate,
component radius, share accounted, subcritical
-/

@[expose] public section
section PricingFacts

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The Diversity from-zero solve is a positive fixed point of the cut skeleton.** On a
productive skeleton, at a strictly positive export vector and positive unnormalised
shares, the from-zero solve of the cut skeleton is a fixed point at `(γ_pool, m)` and is strictly
positive. -/
theorem diversityChargedLfp_isNonnegFixedPoint_and_pos (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m
        (G.diversityChargedLfp pool m) ∧
      ∀ R, 0 < G.diversityChargedLfp pool m R := by
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G := Condensation.cutGraph G) (Condensation.charge_pos G pool hpool) hm
    (Condensation.cutGraph_productive G hG)
  exact ⟨hW, UnnormalizedSharePricing.nonnegFixedPoint_pos (G := Condensation.cutGraph G)
    (Condensation.charge_pos G pool hpool) hm hW⟩

/-- **The Diversity rows are proper, strictly positive and subcritical**, and the entropy family
of their derivation law is summable from every rule: on a productive skeleton, at a
strictly positive export vector and a share vector. -/
theorem diversityRows_isProperLaw_and_summable (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.IsProperLaw (G.diversityRows pool m) ∧ G.IsPositiveLaw (G.diversityRows pool m) ∧
      G.IsSubcriticalLaw (G.diversityRows pool m) ∧
      ∀ S, Summable fun τ : G.Derivation S =>
        Real.negMulLog (τ.prob (G.diversityRows pool m)) := by
  obtain ⟨h1, h2, h3⟩ :=
    (G.bijOn_chart_cutGraph hG (Condensation.charge_pos G pool hpool)).mapsTo hm
  exact ⟨h1, h2, h3, fun S => EntropyLedger.summable_negMulLog_prob G h1 h3 S⟩

/-- **The cut equation** `Γ̄(R) = d(R) + Σ_{S ∈ C(R)} M(R,S)·Γ̄(S)`: the Diversity solved charge of
a rule is its charge per node plus the mean-weighted Diversity solved charges of its component. Here
`G` is productive, `m` is a share vector and `pool` is strictly positive. -/
theorem diversityChargedLfp_eq_chargePerNode_add_sum_component (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    G.diversityChargedLfp pool m R = G.diversityChargePerNode pool m R +
      ∑ S ∈ Condensation.component G R,
          G.diversityMean pool m R S * G.diversityChargedLfp pool m S := by
  obtain ⟨-, hpos⟩ :=
      G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  have hw : ∀ p : G.Production R, 0 < G.diversityProdCharge pool m R p := by
    intro p
    rw [diversityProdCharge_eq_charge_add_inSum]
    exact add_pos_of_pos_of_nonneg (Condensation.charge_pos G pool hpool R p)
      (Condensation.inSum_nonneg G (fun S => (hpos S).le) R p)
  have h1 := sum_chargedPAtShares_mul_prodCharge (G := Condensation.cutGraph G)
    (γ := Condensation.charge G pool) (m := m) (x := G.diversityChargedLfp pool m) (R := R)
    (fun p => (hw p).ne')
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  have hsum : ∑ p : G.Production R, m R p = (G.n R : ℝ) := hm.2 R
  change ∑ p : G.Production R, G.diversityRows pool m R p * G.diversityProdCharge pool m R p
      =
    (∑ p : G.Production R, m R p) / (G.n R : ℝ) * G.diversityChargedLfp pool m R at h1
  rw [hsum, div_self hn, one_mul] at h1
  rw [← h1]
  simp only [diversityProdCharge_eq_charge_add_inSum, diversityInSum_apply, mul_add,
    Finset.sum_add_distrib, diversityChargePerNode_apply, diversityMean_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_)
  ring

/-- **The harmonic identity** `n_R / Γ̄(R) = Σ_p m_p / Γ̄(p)` of the Diversity pricing. Here `G` is
productive, `m` is a share vector and `pool` is strictly positive. -/
theorem n_div_diversityChargedLfp_eq_sum (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    (G.n R : ℝ) / G.diversityChargedLfp pool m R =
      ∑ p : G.Production R, m R p / G.diversityProdCharge pool m R p := by
  obtain ⟨hW, -⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  have hadm := (Condensation.cutGraph G).isShareAccounted_prodChargeFun
    (Condensation.charge_pos G pool hpool) hm hW
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  rw [show G.diversityChargedLfp pool m R = _ from hadm.harmonic R]
  exact div_div_cancel₀ hn

/-- **The equal-share bridge, solved charges**: at equal shares the Diversity solved charges are
the base solved charges `Condensation.baseChargedLfp` at the export vector, on a productive
skeleton, at a positive export vector. -/
theorem diversityChargedLfp_equalShares_eq_baseChargedLfp {V : Type*} [Fintype V]
    [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ (S : V),
        (0 : ℝ) < pool S) : G.diversityChargedLfp pool G.equalShares =
    PricedGrammars.Condensation.baseChargedLfp G pool := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact funext fun R => isEmptyElim R
  obtain ⟨hW, hpos⟩ :=
    G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
        hpool isShareVector_equalShares.1
  refine (Condensation.baseChargedLfp_eq_of_fixedPoint G pool hpool hG
    (fun S => (hpos S).le) fun R => ?_).symm
  rw [(Condensation.chargedBase_eq_cutSolve G pool).1]
  exact (congrFun (congrFun ((Condensation.cutGraph G).chargedPhiAtShares_one
    (Condensation.charge G pool)) _) R).symm.trans (hW.2 R)

/-- **The equal-share bridge, rows**: at equal shares the Diversity rows are the base assignment
`Condensation.baseAssign` at the export vector, on a productive skeleton, at a
positive export vector. -/
theorem diversityRows_equalShares_eq_baseAssign {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ (S : V), (0 : ℝ) < pool S) : G.diversityRows pool G.equalShares =
    PricedGrammars.Condensation.baseAssign G pool := by
  funext R p
  rw [Condensation.baseAssign_eq_chargedP,
      ← G.diversityChargedLfp_equalShares_eq_baseChargedLfp hG
    hpool]
  exact (Condensation.cutGraph G).chargedPAtShares_one (Condensation.charge G pool) _ p

end Skeleton

end PricedGrammars

end PricingFacts

section PricingCertificate

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Skeleton

variable (G : Skeleton V)

/-- **The Diversity pricing at any positive export vector and any shares is a safe pricing.** On a
productive skeleton, at a strictly positive export vector `pool` and a share vector
`m`: the charge is positive and the cut skeleton productive; the cut operator has exactly one fixed
point, the Diversity solved charges, strictly positive and the limit of every fair iteration from
every nonnegative start; the drawn rows are proper and strictly positive; every component carries
the cut equation, the lower bound of `d` by the charge, and the radius bound; the pricing is
share-accounted with implied charge `γ_pool`; the cut law is subcritical and the radius of its mean
matrix is the supremum of the component radii, below one. -/
theorem diversityPricing_certificate (hG : G.Productive) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∀ R (p : G.Production R), 0 < Condensation.charge G pool R p) ∧
    (Condensation.cutGraph G).Productive ∧
    (∃! W : V → ℝ,
      (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m W) ∧
    (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m
      (G.diversityChargedLfp pool m) ∧
    (∀ R, 0 < G.diversityChargedLfp pool m R) ∧
    (∀ U : ℕ → Finset V, Skeleton.IsFair U → ∀ x₀ : V → ℝ, (∀ S, 0 ≤ x₀ S) →
      Tendsto
        (fun t => (Condensation.cutGraph G).chargedIter (Condensation.charge G pool) m U x₀ t)
        atTop (𝓝 (G.diversityChargedLfp pool m))) ∧
    G.IsProperLaw (G.diversityRows pool m) ∧ G.IsPositiveLaw (G.diversityRows pool m) ∧
    (∀ R, G.diversityChargedLfp pool m R = G.diversityChargePerNode pool m R +
      ∑ S ∈ Condensation.component G R, G.diversityMean pool m R S * G.diversityChargedLfp pool
          m S)
          ∧
    (∀ R (c : ℝ), (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      c ≤ Condensation.charge G pool S q) → c ≤ G.diversityChargePerNode pool m R) ∧
    (∀ R, Matrix.componentRadius (G.diversityMean pool m) (Condensation.component G R) ≤
        1 - (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m) ∧
      0 < (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m)) ∧
    (Condensation.cutGraph G).IsShareAccounted (G.diversityChargedLfp pool m)
      (G.diversityProdCharge pool m) m ∧
    (Condensation.cutGraph G).impliedCharge (G.diversityChargedLfp pool m)
      (G.diversityProdCharge pool m) = Condensation.charge G pool ∧
    G.IsSubcriticalLaw (G.diversityRows pool m) ∧
    Matrix.realRadius (G.diversityMean pool m) =
      ⨆ R, Matrix.componentRadius (G.diversityMean pool m) (Condensation.component G R) ∧
    Matrix.realRadius (G.diversityMean pool m) < 1 := by
  have hγ := Condensation.charge_pos G pool hpool
  obtain ⟨hΓ, hΓpos⟩ :=
      G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  obtain ⟨hP, hPpos, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool hm
  have heq := G.diversityChargedLfp_eq_chargePerNode_add_sum_component hG hpool hm
  have hMnn : ∀ i j, 0 ≤ G.diversityMean pool m i j := fun i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hP.1 i p) (Nat.cast_nonneg _)
  have hd : ∀ R, 0 < G.diversityChargePerNode pool m R := G.chargePerNode_pos hγ hP
  -- the lower bound of `d` by the charge on the component
  have hlow : ∀ R (c : ℝ), (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      c ≤ Condensation.charge G pool S q) → c ≤ G.diversityChargePerNode pool m R := by
    intro R c hc
    rw [diversityChargePerNode_apply]
    calc c = ∑ p : G.Production R, G.diversityRows pool m R p * c := by
          rw [← Finset.sum_mul, hP.2 R, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hc R (Condensation.mem_component_self G R) p) (hP.1 R p)
  -- the radius bound on each component
  have hrad : ∀ R, Matrix.componentRadius (G.diversityMean pool m) (Condensation.component G R) ≤
        1 - (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m) ∧
      0 < (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m) := by
    intro R
    set C := Condensation.component G R with hCdef
    have hne : C.Nonempty := ⟨R, Condensation.mem_component_self G R⟩
    set a := C.inf' hne (G.diversityChargePerNode pool m) with ha
    set b := C.sup' hne (G.diversityChargedLfp pool m) with hb
    have ha0 : 0 < a := (Finset.lt_inf'_iff hne).mpr fun S _ => hd S
    have hb0 : 0 < b :=
      lt_of_lt_of_le (hΓpos R) (Finset.le_sup' _ (Condensation.mem_component_self G R))
    have hsumnn : ∀ S, 0 ≤ ∑ T ∈ Condensation.component G S,
        G.diversityMean pool m S T * G.diversityChargedLfp pool m T := fun S =>
      Finset.sum_nonneg fun T _ => mul_nonneg (hMnn S T) (hΓpos T).le
    -- in-component image of `Γ̄` at a rule of `C`
    have hstep : ∀ S ∈ C, ∑ T ∈ C, G.diversityMean pool m S T * G.diversityChargedLfp pool m T ≤
        (1 - a / b) * G.diversityChargedLfp pool m S := by
      intro S hS
      have hcS : Condensation.component G S = C := Condensation.component_eq_of_mem G hS
      have hS' := heq S
      rw [hcS] at hS'
      have haS : a ≤ G.diversityChargePerNode pool m S := Finset.inf'_le _ hS
      have hbS : G.diversityChargedLfp pool m S ≤ b := Finset.le_sup' _ hS
      have hfrac : a / b * G.diversityChargedLfp pool m S ≤ a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
        exact mul_le_mul_of_nonneg_left hbS ha0.le
      nlinarith
    have hab : a / b ≤ 1 := by
      rw [div_le_one hb0]
      have h1 : a ≤ G.diversityChargePerNode pool m R :=
        Finset.inf'_le _ (Condensation.mem_component_self G R)
      have h2 := heq R
      have h3 := hsumnn R
      have h4 : G.diversityChargedLfp pool m R ≤ b :=
          Finset.le_sup' _ (Condensation.mem_component_self G R)
      linarith
    exact ⟨Matrix.componentRadius_le_of_sum_comp_le hMnn hne (fun T _ => hΓpos T)
      (by linarith) hstep, div_pos ha0 hb0⟩
  have hadm := (Condensation.cutGraph G).isShareAccounted_prodChargeFun hγ hm hΓ
  refine ⟨hγ, Condensation.cutGraph_productive G hG,
    ⟨G.diversityChargedLfp pool m, hΓ, fun Γ hΓ' =>
      ChargedSolveDynamics.isNonnegFixedPoint_unique (G :=
          Condensation.cutGraph G) hγ hm.1 hΓ'
        hΓ⟩,
    hΓ, hΓpos, fun U hU x₀ hx₀ =>
      ChargedSolveDynamics.tendsto_chargedIter (G := Condensation.cutGraph G) hγ hm.1 hΓ hU
        hx₀,
    hP, hPpos, heq, hlow, hrad, hadm,
    (Condensation.cutGraph G).impliedCharge_prodCharge _ _, hsub,
    G.realRadius_meanMatrix_eq_iSup_componentRadius hP.1,
    (Matrix.realRadius_lt_one_iff _).mpr hsub⟩

end Skeleton

end PricedGrammars

end PricingCertificate
