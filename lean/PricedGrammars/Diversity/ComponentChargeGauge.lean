/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.ComponentSupplied.ComponentCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.ChargedMagnitudes
import PricedGrammars.Charge.ComponentSupplied.ExportChargeOrder
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# What the charge of the cut solve responds to

The Diversity pricing solves the cut skeleton `Condensation.cutGraph G` at the charge
`γ_pool = 1 / below_pool`. This file records how that solve responds to its charge.

## Main results

* `Skeleton.cutGraph_componentGauge` — multiplying a positive charge on one component `C` by `λ > 0`
  multiplies the cut solve on `C` by `λ`, leaves it alone off `C`, and changes neither the rows, nor
  the mean matrix, nor the diversity of the cut law.
* `Skeleton.cutGraph_chart_congr_on_component` — the rows of the cut solve at a rule read the
  charge only on the productions of the component of that rule.
* `Skeleton.cutGraph_chargedLfp_componentCharge`, `Skeleton.cutGraph_chart_componentCharge` — the
  from-zero solve and the chart of a skeleton at a positive charge are those of its cut skeleton at
  the charge shifted by what the solve assigns outside each component.
* `Skeleton.diversityPricing_mono_below` — raising the export vector strictly below a component does
  not raise the charge or the Diversity solved charges on the component; within a rule, at equal
  in-component continuation, a larger count below means a smaller solved charge through the
  production and, where the two shares are equal, a larger probability.
* `Skeleton.diversityRows_eq_chart_unitCharge_of_outsideUniform` — on a component whose
  outside references do not depend on the rule or the production, the Diversity rows equal the
  unit-charge rows of the whole skeleton.
* `Skeleton.exists_chargedLfp_unitCharge_eq_mul_of_outsideUniform` — on such a component the solved
  charges of the two pricings differ by one positive scale.

## Modeling decisions

* **The gauge is proved by a candidate fixed point.** The scaled solution is written down and
  checked to be a fixed point; uniqueness of the positive fixed point of a productive skeleton
  (`ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`) identifies
  it with the solve.
* **The unit-charge chart is read on the cut** through `Condensation.componentCharge`, the charge
  shifted by the outside part of the production charge; on an outside-uniform component that shifted
  charge is constant, as is the Diversity charge, so the two differ by one scale on the component.

## Scope

Every main result but `Skeleton.cutGraph_chart_congr_on_component` assumes a productive skeleton and
positive unnormalised shares, and those on the Diversity pricing a strictly positive export vector.
The gauge is stated for the cut skeleton, whose components do not talk to each other; the scale is
per component. Monotonicity is proved in the export vector below one component; nothing is claimed
about export vectors raised inside the component. The outside-uniform identification uses of the
export vector only its positivity.

## Tags

diversity, cut skeleton, gauge, monotonicity, outside-uniform
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

open Condensation

omit [DecidableEq V] in
/-- If every production charge of a rule is multiplied by one factor, the charged operator at shares
is multiplied by that factor at the rule. -/
lemma chargedPhiAtShares_eq_mul_of_prodCharge_eq_mul {γ γ' m : G.ProdFun} {x x' : V
    → ℝ} {S : V} {s : ℝ}
    (h : ∀ q : G.Production S, G.prodCharge γ' x' q = s * G.prodCharge γ x q) :
    G.chargedPhiAtShares γ' m x' S = s * G.chargedPhiAtShares γ m x S := by
  unfold chargedPhiAtShares
  have hsum : ∑ q : G.Production S, m S q * (G.prodCharge γ' x' q)⁻¹ =
      s⁻¹ * ∑ q : G.Production S, m S q * (G.prodCharge γ x q)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h q, mul_inv]
    ring
  rw [hsum, div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- **The component gauge of the cut solve.** Multiplying a positive charge by `λ > 0` on the
productions of the component `C` of `R` multiplies the cut solve by `λ` on `C`, leaves it alone off
`C`, and leaves the rows, the mean matrix and the diversity of the cut law unchanged. Here `G` is
productive and `m` unnormalised shares. -/
theorem cutGraph_componentGauge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : (cutGraph G).IsPositiveCharge γ) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V)
    {lam : ℝ} (hlam : 0 < lam) (γ' : G.ProdFun)
    (hγ' : ∀ S (q : G.Production S), γ' S q = if S ∈ component G R then lam * γ S q else γ S q) :
    (∀ S ∈ component G R,
        (cutGraph G).chargedLfp γ' m S = lam * (cutGraph G).chargedLfp γ m S) ∧
    (∀ S ∉ component G R,
        (cutGraph G).chargedLfp γ' m S = (cutGraph G).chargedLfp γ m S) ∧
    (cutGraph G).chart γ' m = (cutGraph G).chart γ m ∧
    G.meanMatrix ((cutGraph G).chart γ' m) = G.meanMatrix ((cutGraph G).chart γ m) ∧
    ∀ S, G.derivationDiversity ((cutGraph G).chart γ' m) S =
      G.derivationDiversity ((cutGraph G).chart γ m) S := by
  have hap : ∀ (γ m : G.ProdFun) (S : V) (q : G.Production S),
      (cutGraph G).chart γ m S q = m S q * (cutGraph G).chargedLfp γ m S /
        ((G.n S : ℝ) * (cutGraph G).prodCharge γ ((cutGraph G).chargedLfp γ m) q) :=
    fun _ _ _ _ => rfl
  set Γ := (cutGraph G).chargedLfp γ m with hΓdef
  have hΓ : (cutGraph G).IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
        (cutGraph_productive G hG)
  let sc : V → ℝ := fun S => if S ∈ component G R then lam else 1
  have hsc : ∀ S, 0 < sc S := fun S => by
    by_cases hS : S ∈ component G R
    · simp only [sc, if_pos hS, hlam]
    · simp only [sc, if_neg hS, one_pos]
  let Γ' : V → ℝ := fun S => sc S * Γ S
  have hγsc : ∀ S (q : G.Production S), γ' S q = sc S * γ S q := fun S q => by
    rw [hγ' S q]
    by_cases hS : S ∈ component G R
    · simp only [sc, if_pos hS]
    · simp only [sc, if_neg hS, one_mul]
  have hΓ'sc : ∀ S, ∀ T ∈ component G S, Γ' T = sc S * Γ T := fun S T hT => by
    by_cases hS : S ∈ component G R
    · have hTR : T ∈ component G R := component_eq_of_mem G hS ▸ hT
      simp only [Γ', sc, if_pos hS, if_pos hTR]
    · have hTR : T ∉ component G R := fun hTR => hS
          (G.mem_component_of_mem_component_of_mem_component hT
          hTR)
      simp only [Γ', sc, if_neg hS, if_neg hTR]
  have hmean : ∀ S (q : G.Production S),
      (cutGraph G).prodCharge γ' Γ' q = sc S * (cutGraph G).prodCharge γ Γ q := fun S q => by
    rw [prodCharge_cut_eq, prodCharge_cut_eq, hγsc, mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun T hT => ?_)
    rw [hΓ'sc S T hT]
    ring
  have hfix : (cutGraph G).IsNonnegFixedPoint γ' m Γ' := by
    refine ⟨fun S => mul_nonneg (hsc S).le (hΓ.1 S), fun S => ?_⟩
    exact ((cutGraph G).chargedPhiAtShares_eq_mul_of_prodCharge_eq_mul (γ := γ) (γ' := γ') (m := m)
      (x := Γ) (x' := Γ') (hmean S)).trans (congrArg _ (hΓ.2 S))
  have hγ'pos : (cutGraph G).IsPositiveCharge γ' := fun S q =>
    (mul_pos (hsc S) (hγ S q)).trans_eq (hγsc S q).symm
  have hsolve : (cutGraph G).chargedLfp γ' m = Γ' :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
        hγ'pos hm hfix
  have hchart : (cutGraph G).chart γ' m = (cutGraph G).chart γ m := by
    funext S q
    refine (hap γ' m S q).trans
      (Eq.trans ?_ (hap γ m S q).symm)
    rw [hsolve, hmean S q]
    change m S q * (sc S * Γ S) / ((G.n S : ℝ) * (sc S * _)) = _
    rw [show m S q * (sc S * Γ S) = sc S * (m S q * Γ S) by ring,
      show (G.n S : ℝ) * (sc S * (cutGraph G).prodCharge γ Γ q) =
        sc S * ((G.n S : ℝ) * (cutGraph G).prodCharge γ Γ q) by ring,
      mul_div_mul_left _ _ (hsc S).ne']
  refine ⟨fun S hS => ?_, fun S hS => ?_, hchart, by rw [hchart], fun S => by rw [hchart]⟩
  · rw [hsolve]
    simp only [Γ', sc, if_pos hS]
  · rw [hsolve]
    simp only [Γ', sc, if_neg hS, one_mul]

/-- **The cut rows at a rule read the charge only on its component**: two charges agreeing on the
productions of the component of `S` give the same rows of the cut solve at `S`. -/
theorem cutGraph_chart_congr_on_component {γ γ' m : G.ProdFun} {S : V}
    (h : ∀ T ∈ component G S, ∀ q : G.Production T, γ T q = γ' T q) (q : G.Production S) :
    (cutGraph G).chart γ m S q = (cutGraph G).chart γ' m S q := by
  have hap : ∀ (γ m : G.ProdFun) (S : V) (q : G.Production S),
      (cutGraph G).chart γ m S q = m S q * (cutGraph G).chargedLfp γ m S /
        ((G.n S : ℝ) * (cutGraph G).prodCharge γ ((cutGraph G).chargedLfp γ m) q) :=
    fun _ _ _ _ => rfl
  have hW : ∀ T ∈ component G S,
      (cutGraph G).chargedLfp γ m T = (cutGraph G).chargedLfp γ' m T :=
          fun T hT => by
    have hc := component_eq_of_mem G hT
    exact G.cutGraph_chargedLfp_congr_charge_shares (fun U hU p => h U (hc ▸ hU) p)
      (fun _ _ _ => rfl)
  refine (hap γ m S q).trans
    (Eq.trans ?_ (hap γ' m S q).symm)
  rw [prodCharge_cut_eq, prodCharge_cut_eq, hW S (mem_component_self G S), h S (mem_component_self G
      S)
      q]
  congr 3
  exact Finset.sum_congr rfl fun T hT => by rw [hW T hT]

/-- **The solve of a skeleton, read on its cut skeleton**: at a positive charge and positive
unnormalised shares on a productive skeleton, the from-zero solve is that of the cut skeleton at the
shifted charge: the charge of a production plus the solved charges of its references outside the
component of its rule, with multiplicity. -/
theorem cutGraph_chargedLfp_componentCharge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (cutGraph G).chargedLfp (componentCharge G γ (G.chargedLfp γ m)) m = G.chargedLfp γ m := by
  set U := G.chargedLfp γ m
  have hU : G.IsNonnegFixedPoint γ m U :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hpos : (cutGraph G).IsPositiveCharge (componentCharge G γ U) :=
    componentCharge_pos G hγ hU.1
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hpos hm ⟨hU.1, fun S => ?_⟩
  have e : ∀ q : G.Production S,
      (cutGraph G).prodCharge (componentCharge G γ U) U q = G.prodCharge γ U q :=
    fun q => prodCharge_cut_componentCharge_self G γ U q
  refine Eq.trans ?_ (hU.2 S)
  change ((G.n S : ℝ) / ∑ q : G.Production S,
      m S q * ((cutGraph G).prodCharge (componentCharge G γ U) U q)⁻¹) =
    ((G.n S : ℝ) / ∑ q : G.Production S, m S q * (G.prodCharge γ U q)⁻¹)
  simp only [e]

/-- **The chart of a skeleton, read on its cut skeleton**: at a positive charge and positive
unnormalised shares on a productive skeleton, the chart equals the chart of the cut skeleton at the
shifted charge: the charge of a production plus the solved charges of its references outside the
component of its rule, with multiplicity. -/
theorem cutGraph_chart_componentCharge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (cutGraph G).chart (componentCharge G γ (G.chargedLfp γ m)) m = G.chart γ m := by
  have hap : ∀ (γ m : G.ProdFun) (S : V) (q : G.Production S),
      (cutGraph G).chart γ m S q = m S q * (cutGraph G).chargedLfp γ m S /
        ((G.n S : ℝ) * (cutGraph G).prodCharge γ ((cutGraph G).chargedLfp γ m) q) :=
    fun _ _ _ _ => rfl
  funext S q
  refine (hap (componentCharge G γ (G.chargedLfp γ m)) m S q).trans ?_
  rw [G.cutGraph_chargedLfp_componentCharge hG hγ hm,
    prodCharge_cut_componentCharge_self G γ (G.chargedLfp γ m) q]
  rfl

/-- **Monotonicity of the Diversity pricing in the export vector below a component.** If `pool ≤
pool'` at every rule strictly below the component `C` of `R`, then `γ_{pool'} ≤ γ_pool` and `Γ̄′ ≤
Γ̄` on `C`; and at `R`, of two productions with equal in-component continuation, the one with the
larger count below has the strictly smaller solved charge through the production and, at equal
shares, the strictly larger probability. Here `G` is productive, both export vectors are strictly
positive and `m` is a vector of unnormalised shares. -/
theorem diversityPricing_mono_below (hG : G.Productive) {pool pool' : V → ℝ}
    (hpool : ∀ S, 0 < pool S) (hpool' : ∀ S, 0 < pool' S) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (R : V) (hle : ∀ S, StrictlyBelow G S R → pool S ≤ pool' S) :
    (∀ S ∈ component G R, ∀ q : G.Production S, charge G pool' S q ≤ charge G pool S q) ∧
    (∀ S ∈ component G R, G.diversityChargedLfp pool' m S ≤ G.diversityChargedLfp pool m S)
        ∧
    ∀ p p' : G.Production R,
      inSum G (G.diversityChargedLfp pool m) R p
          = inSum G (G.diversityChargedLfp pool m) R p' →
      below G pool R p < below G pool R p' →
      G.diversityProdCharge pool m R p' < G.diversityProdCharge pool m R p ∧
        (m R p = m R p' → G.diversityRows pool m R p < G.diversityRows pool m R p') := by
  have h1 : ∀ S ∈ component G R, ∀ q : G.Production S, charge G pool' S q ≤ charge G pool S q := by
    intro S hS q
    refine Skeleton.charge_le_charge_of_export_le G pool pool' hpool q fun T hT hmT => ?_
    rw [component_eq_of_mem G hS] at hT
    exact hle T (strictlyBelow_of_mult_ne_zero G hS hmT hT)
  refine ⟨h1, fun S hS => ?_, fun p p' hin hlt => ?_⟩
  · let γm : G.ProdFun := fun T q => min (charge G pool' T q) (charge G pool T q)
    have hγm : (cutGraph G).IsPositiveCharge γm := fun T q =>
      lt_min (charge_pos G pool' hpool' T q) (charge_pos G pool hpool T q)
    have hmono := SolveSensitivity.chargedLfp_mono_charge (cutGraph_productive G hG) hγm
      (charge_pos G pool hpool) hm (fun T q => min_le_right _ _) S
    have hc := component_eq_of_mem G hS
    rw [diversityChargedLfp_eq, diversityChargedLfp_eq,
      ← G.cutGraph_chargedLfp_congr_charge_shares (γ := γm) (γ' := charge G pool')
        (fun T hT q => min_eq_left (h1 T (hc ▸ hT) q)) (fun _ _ _ => rfl)]
    exact hmono
  · obtain ⟨-, hWpos⟩ :=
      G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
    have hw : G.diversityProdCharge pool m R p'
        < G.diversityProdCharge pool m R p := by
      rw [diversityProdCharge_eq_baseProdCharge,
          diversityProdCharge_eq_baseProdCharge]
      exact baseProdCharge_lt_baseProdCharge_of_below_lt G pool hpool p' p
          hin.symm hlt
    refine ⟨hw, fun hmm => ?_⟩
    have hw' : 0 < G.diversityProdCharge pool m R p' := by
      rw [diversityProdCharge_eq_charge_add_inSum]
      exact add_pos_of_pos_of_nonneg (charge_pos G pool hpool R p')
        (inSum_nonneg G (fun S => (hWpos S).le) R p')
    have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [diversityRows_apply, diversityRows_apply, hmm]
    exact div_lt_div_of_pos_left (mul_pos (hm R p') (hWpos R)) (mul_pos hn hw')
      (mul_lt_mul_of_pos_left hw hn)

/-- **On an outside-uniform component the two effective charges are proportional.** On a component
`C` whose multiplicities outside `C` depend neither on the rule of `C` nor on the production, the
unit charge with the rules below priced in is, on the productions of `C`, one positive multiple of
the charge read from any positive export vector: both are constant there. Here `G` is productive and
`m` unnormalised shares. -/
theorem exists_componentCharge_unitCharge_eq_mul_charge (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) (R : V)
    (hou : IsOutsideUniform G (component G R)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ S ∈ component G R, ∀ q : G.Production S,
      componentCharge G G.unitCharge (G.chargedLfp G.unitCharge m) S q =
        lam * charge G pool S q := by
  have hunit : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hU := ChargedLfp.isNonnegFixedPoint_chargedLfp hunit hm hG
  obtain ⟨r0⟩ : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (G.n_pos R)
  refine ⟨componentCharge G G.unitCharge (G.chargedLfp G.unitCharge m) R r0 * below G pool R r0,
    mul_pos (componentCharge_pos G hunit hU.1 R r0) (below_pos G pool hpool R r0),
    fun S hS q => ?_⟩
  have h1 : componentCharge G G.unitCharge (G.chargedLfp G.unitCharge m) S q =
      componentCharge G G.unitCharge (G.chargedLfp G.unitCharge m) R r0 := by
    rw [componentCharge, componentCharge, component_eq_of_mem G hS]
    refine congrArg _ (Finset.sum_congr rfl fun T hT => ?_)
    rw [hou S hS R (mem_component_self G R) q r0 T (Finset.mem_compl.mp hT)]
  have h2 : below G pool S q = below G pool R r0 := by
    unfold below
    rw [component_eq_of_mem G hS]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [hou S hS R (mem_component_self G R) q r0 T (Finset.mem_filter.mp hT).2]
  rw [h1, charge, h2]
  field_simp [(below_pos G pool hpool R r0).ne']

/-- **On an outside-uniform component the solved charges at the unit charge are one positive
multiple of the Diversity solved charges**: the solve of the whole skeleton at the unit charge and
the solve of the Diversity pricing at a positive export vector differ on `C` by one scale. Here `G`
is productive and `m` unnormalised shares. -/
theorem exists_chargedLfp_unitCharge_eq_mul_of_outsideUniform (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) (R : V) (hou : IsOutsideUniform G (component G R)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ S ∈ component G R,
      G.chargedLfp G.unitCharge m S = lam * G.diversityChargedLfp pool m S := by
  obtain ⟨lam, hlam, hprop⟩ :=
    G.exists_componentCharge_unitCharge_eq_mul_charge hG hm hpool R hou
  refine ⟨lam, hlam, fun S hS => ?_⟩
  rw [← G.cutGraph_chargedLfp_componentCharge hG (γ := G.unitCharge) (fun _ _ => one_pos) hm,
    diversityChargedLfp_eq,
    ← (G.cutGraph_componentGauge hG (charge_pos G pool hpool) hm R hlam
      (fun S q => if S ∈ component G R then lam * charge G pool S q else charge G pool S q)
      (fun _ _ => rfl)).1 S hS]
  refine G.cutGraph_chargedLfp_congr_charge_shares (fun T hT q => ?_) (fun _ _ _ => rfl)
  have hTR : T ∈ component G R := component_eq_of_mem G hS ▸ hT
  exact (hprop T hTR q).trans (if_pos hTR).symm

/-- **Outside-uniform components are priced as at the unit charge.** On a component `C` whose
multiplicities outside `C` depend neither on the rule of `C` nor on the production, the Diversity
rows at a positive export vector equal, at the rules of `C`, the rows of the whole skeleton at the
unit charge. Here `G` is productive and `m` unnormalised shares. -/
theorem diversityRows_eq_chart_unitCharge_of_outsideUniform (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) (R : V) (hou : IsOutsideUniform G (component G R)) :
    ∀ S ∈ component G R, ∀ q : G.Production S,
      G.diversityRows pool m S q = G.chart G.unitCharge m S q := by
  obtain ⟨lam, hlam, hprop⟩ :=
    G.exists_componentCharge_unitCharge_eq_mul_charge hG hm hpool R hou
  intro S hS q
  rw [← G.cutGraph_chart_componentCharge hG (γ := G.unitCharge) (fun _ _ => one_pos) hm,
    ← G.cutGraph_chart_congr_on_component (γ := fun S q =>
        if S ∈ component G R then lam * charge G pool S q else charge G pool S q)
      (fun T hT q' => ?_) q,
    (G.cutGraph_componentGauge hG (charge_pos G pool hpool) hm R hlam
      (fun S q => if S ∈ component G R then lam * charge G pool S q else charge G pool S q)
      (fun _ _ => rfl)).2.2.1]
  · rfl
  · have hTR : T ∈ component G R := component_eq_of_mem G hS ▸ hT
    exact (if_pos hTR).trans (hprop T hTR q').symm

end Skeleton

end PricedGrammars
