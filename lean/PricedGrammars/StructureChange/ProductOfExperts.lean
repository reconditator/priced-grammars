/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.GrammarProduct
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The product of experts is a safe law on the product

Two grammars `G₁` and `G₂` run in lock-step along a synchronisation; their product has the
pairs of rules as rules and the synchronised pairs of productions as productions. Draw a derivation
of `G₁` from rows `P₁` and one of `G₂` from rows `P₂`, independently, and keep the pair only when
it is synchronised. The kept pairs are the derivations of the product, and their law has rows
`P₁(p₁)·P₂(p₂)·Π_j Z(child_j) / Z(R₁, R₂)`, where `Z` is the agreement probability: the total
mass of the product's derivations under the pair rows `P₁ · P₂`.

This file proves that, on an unrefused product and for proper, strictly positive factor rows, the
agreement probability is exactly that total mass and is strictly positive, and that, when the first
factor's rows are subcritical, the product-of-experts rows are proper, strictly positive and
subcritical, with expected size at most the expected size under `P₁` divided by `Z` at the start. A
derivation of the product has, under these rows, the product of its two projections' probabilities
divided by `Z` at its root. Being a safe law, the product of experts is the pricing of the product
at exactly one share vector at every positive charge.

## Main results

* `Synchronization.agreement_eq_tsum` — `Z(x)` is the total mass of the derivations of the product
  from `x` under the pair rows, on an unrefused product and for proper factor rows.
* `Synchronization.agreement_pos` — `Z > 0` on an unrefused product, for proper, strictly positive
  factor rows.
* `Synchronization.expertRows_safe` — on an unrefused product, for proper, strictly positive factor
  rows with the first subcritical, the product-of-experts rows are proper, strictly positive and
  subcritical, and their expected size at `x` is at most `𝔼_{P₁}|τ| / Z(x)`, with `𝔼_{P₁}|τ|` the
  expected size from `x₁` under `P₁`.
* `Synchronization.prob_expertRows` — on an unrefused product, for proper, strictly positive factor
  rows, the likelihood of a derivation of the product under the product-of-experts rows is the
  product of its projections' likelihoods divided by `Z`.
* `Synchronization.isShareVector_expertShares`, `Synchronization.chart_expertShares`,
  `Synchronization.eq_expertShares_of_chart_eq` — on an unrefused product, for proper, strictly
  positive factor rows with the first subcritical, at every positive charge, the share vector
  `Synchronization.expertShares` (defined in `GrammarProduct`) prices to the product-of-experts
  rows, and is the only one that does.
* `Synchronization.expertRows_chart_safe` — at two pricings of admissible grammars, on an unrefused
  product, the product-of-experts rows are proper, strictly positive and subcritical, and their
  expected size at every product rule is at most the first pricing's expected size divided by the
  agreement there.
* `Synchronization.prob_expertRows_chart` — in the same setting, the likelihood of a derivation of
  the product is the product of its projections' likelihoods under the two pricings, divided by the
  agreement.
* `Synchronization.expertShares_chart_unique` — in the same setting, at every positive charge of the
  product the share vector `Synchronization.expertShares` prices to the product-of-experts rows and
  is the only share vector that does.

## Modeling decisions

* **The factor rows are general laws.** The results are stated for proper, strictly positive rows of
  the factors (and a subcritical first factor for subcriticality, the size bound and the share
  vector), not only for pricings; a pricing at a share vector of an admissible grammar is one.
* **Expected size** is the law's expected charge at the unit charge: the expected number
  of production nodes.
* **Subcriticality from one certificate.** The vector `x ↦ 𝔼_{P₁}|τ| / Z(x)` (expected size from
  `x₁` under `P₁`) is a supersolution of the law's operator at the product-of-experts rows and the
  unit charge (the affine map `y ↦ d^{γ_u}_Q + M_Q·y`, `Q` those rows); it certifies both
  subcriticality and the size bound.

## Scope

Only unrefused products are treated (the product is formed only when it is not refused). The
identification of the product's derivations with the synchronised pairs of factor derivations is
not used here.

## Tags

product of experts, agreement probability, synchronisation, subcritical law, tilt operator
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁}
  {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) [DecidableEq V₁] [DecidableEq V₂]
  (s₁ : V₁) (s₂ : V₂)

/-- **The agreement probability is the total mass of the product's derivations** under the pair
rows: on an unrefused product, for proper factor rows, `Z(x) = Σ_τ Π_{u ∈ τ} P₁(p₁ᵘ)·P₂(p₂ᵘ)`
over the derivations `τ` of the product from `x`. -/
theorem agreement_eq_tsum (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (x : sy.ProductRule s₁ s₂ hnr) :
    sy.agreement s₁ s₂ hnr P₁ P₂ x
      = ∑' τ : (sy.product s₁ s₂ hnr).Derivation x,
          τ.prob (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) := by
  set H := sy.product s₁ s₂ hnr with hH
  set ρ := sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) with hρ
  set Z := sy.agreement s₁ s₂ hnr P₁ P₂ with hZ
  have hsum : ∀ {V : Type} [Fintype V] (G : Skeleton V) (Q : G.ProdFun),
      G.IsProperLaw Q → ∀ R, ∑ p, Q R p ≤ 1 := by
    intro V _ G Q hQ R
    exact (hQ.2 R).le
  have hρ0 : ∀ y (e : H.Production y), 0 ≤ ρ y e := fun _ _ => mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)
  have hb := sy.tiltOp_pairRows_one_le_one s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁) (hsum G₂ P₂ hP₂)
  have hZ0 : ∀ y, 0 ≤ Z y := sy.agreement_nonneg s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁)
    (hsum G₂ P₂ hP₂)
  have hfix : ∀ y, H.tiltOp ρ 1 Z y = Z y :=
    H.tiltOp_tiltStar hρ0 zero_le_one (b := 1) (fun _ => zero_le_one) hb
  -- the size transform at multiplier one is below `Z`
  have hle : ∀ y, BranchingGap.sizeTransform H ρ 1 y ≤ ENNReal.ofReal (Z y) := by
    refine BranchingGap.sizeTransform_le_of_supersolution H hρ0 zero_le_one
      fun y => le_of_eq ?_
    have hy' := hfix y
    unfold tiltOp at hy'
    rw [← hy', ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hρ0 y e) zero_le_one) (H.heightProd_nonneg hZ0 e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hρ0 y e) zero_le_one),
      ENNReal.ofReal_mul (hρ0 y e), ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hZ0 S) _]
    rw [mul_comm (ENNReal.ofReal (ρ y e)) (ENNReal.ofReal 1)]
    congr 1
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (hZ0 S) _).symm
  have hfin : ∀ y, BranchingGap.sizeTransform H ρ 1 y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle y)
  set T : sy.ProductRule s₁ s₂ hnr → ℝ := fun y => (BranchingGap.sizeTransform H ρ 1 y).toReal
    with hT
  have hTfix : ∀ y, H.tiltOp ρ 1 T y = T y := by
    intro y
    unfold tiltOp
    have hprodne : ∀ e : H.Production y,
        (∏ S, BranchingGap.sizeTransform H ρ 1 S ^ (H.mult y e S)) ≠ ⊤ := fun e =>
      ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hfin S)
    rw [hT]
    simp only
    rw [BranchingGap.sizeTransform_node hρ0 1 y, ENNReal.toReal_sum fun e _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (hprodne e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (hρ0 y e), ENNReal.toReal_prod]
    simp only [ENNReal.toReal_pow]
    ring
  have hZT : Z x ≤ T x :=
    H.tiltStar_least hρ0 zero_le_one (fun _ => ENNReal.toReal_nonneg) hTfix x
  have hTZ : T x ≤ Z x := ENNReal.toReal_le_of_le_ofReal (hZ0 x) (hle x)
  rw [le_antisymm hZT hTZ, hT]
  simp only [BranchingGap.sizeTransform, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hρ0 τ)

/-- **The agreement probability is positive** on an unrefused product, for proper, strictly
positive factor rows: every rule of the product is productive, and a production all of whose
references have positive agreement contributes a positive term to the fixed-point equation. -/
theorem agreement_pos (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (x : sy.ProductRule s₁ s₂ hnr) :
    0 < sy.agreement s₁ s₂ hnr P₁ P₂ x := by
  set H := sy.product s₁ s₂ hnr with hH
  set ρ := sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) with hρ
  set Z := sy.agreement s₁ s₂ hnr P₁ P₂ with hZ
  have hprod : H.Productive :=
    (restrictToKept_isPreconditioned_productive sy.pairGraph sy.pairedKept
      ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)).2
  have hsum : ∀ {V : Type} [Fintype V] (G : Skeleton V) (Q : G.ProdFun),
      G.IsProperLaw Q → ∀ R, ∑ p, Q R p ≤ 1 := by
    intro V _ G Q hQ R
    exact (hQ.2 R).le
  have hρ0 : ∀ y (e : H.Production y), 0 ≤ ρ y e := fun _ _ => mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)
  have hb := sy.tiltOp_pairRows_one_le_one s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁) (hsum G₂ P₂ hP₂)
  have hZ0 : ∀ y, 0 ≤ Z y := sy.agreement_nonneg s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁)
    (hsum G₂ P₂ hP₂)
  have hfix : ∀ y, H.tiltOp ρ 1 Z y = Z y :=
    H.tiltOp_tiltStar hρ0 zero_le_one (b := 1) (fun _ => zero_le_one) hb
  induction hprod x with
  | @step y e _ ih =>
    rw [← hfix y]
    unfold tiltOp
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun e' : H.Production y => ρ y e' * 1 * ∏ S, Z S ^ H.mult y e' S)
      (fun e' _ => mul_nonneg (mul_nonneg (hρ0 y e') zero_le_one) (H.heightProd_nonneg hZ0 e'))
      (Finset.mem_univ e))
    refine mul_pos (mul_pos (mul_pos (hq₁ _ _) (hq₂ _ _)) one_pos)
      (Finset.prod_pos fun S _ => ?_)
    by_cases hm : H.mult y e S = 0
    · rw [hm, pow_zero]; exact one_pos
    · exact pow_pos (ih S hm) _

/-- **The references of a production of an unrefused product, read on the first factor**: summing a
function of the first rule over the references of a production of the product, with multiplicity, is
summing it over the references of its first production. -/
theorem sum_product_mult_mul_fst (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) (e : (sy.product s₁ s₂ hnr).Production x)
    (f : V₁ → ℝ) :
    ∑ S : sy.ProductRule s₁ s₂ hnr, ((sy.product s₁ s₂ hnr).mult x e S : ℝ) * f S.1.1
      = ∑ S₁ : V₁, (G₁.mult x.1.1 e.1.1 S₁ : ℝ) * f S₁ := by
  classical
  have hsig : ∀ {β : Type} [Fintype β] (k : β → ℕ) (F : β → ℝ),
      ∑ σ : Σ b : β, Fin (k b), F σ.1 = ∑ b, (k b : ℝ) * F b := by
    intro β _ k F
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  set A := sy.pairGraph.keptReachSet sy.pairedKept (s₁, s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)
  have h1 : ∑ S : sy.ProductRule s₁ s₂ hnr, ((sy.product s₁ s₂ hnr).mult x e S : ℝ) * f S.1.1
      = ∑ T ∈ A, (sy.pairGraph.mult x.1 e.1 T : ℝ) * f T.1 :=
    Finset.sum_coe_sort A (fun T => (sy.pairGraph.mult x.1 e.1 T : ℝ) * f T.1)
  have h2 : ∑ T ∈ A, (sy.pairGraph.mult x.1 e.1 T : ℝ) * f T.1
      = ∑ T, (sy.pairGraph.mult x.1 e.1 T : ℝ) * f T.1 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
    have hm : sy.pairGraph.mult x.1 e.1 T = 0 := by
      by_contra hm
      exact hT (sy.mem_keptReachSet_of_product_mult s₁ s₂ hnr x e T ⟨0, Nat.pos_of_ne_zero hm⟩)
    rw [hm, Nat.cast_zero, zero_mul]
  have h3 : ∑ T, (sy.pairGraph.mult x.1 e.1 T : ℝ) * f T.1
      = ∑ j : G₁.ChildRef e.1.1, f j.1 := by
    rw [← hsig (fun T => sy.pairGraph.mult x.1 e.1 T) (fun T => f T.1)]
    exact (Equiv.sum_comp (sy.refFst e.1) (fun σ => f σ.1.1)).symm
  rw [h1, h2, h3, hsig]

/-- A nonnegative function of the pairs of productions of two factor rules, summed over the
productions of their rule in an unrefused product, is at most its sum over all the pairs. -/
theorem sum_product_production_le (hnr : ¬ sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr)
    (F : G₁.Production x.1.1 × G₂.Production x.1.2 → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ e : (sy.product s₁ s₂ hnr).Production x, F e.1 ≤ ∑ y : G₁.Production x.1.1 × G₂.Production
        x.1.2, F y := by
  classical
  calc ∑ e : (sy.product s₁ s₂ hnr).Production x, F e.1
      = ∑ y ∈ sy.pairGraph.keptProductiveMask sy.pairedKept x.1, F y :=
        Finset.sum_coe_sort (sy.pairGraph.keptProductiveMask sy.pairedKept x.1) F
    _ ≤ ∑ y : G₁.Production x.1.1 × G₂.Production x.1.2, F y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hF _

/-- **The product of experts is a safe law**: on an unrefused product, for proper, strictly positive
factor rows with the first subcritical, the product-of-experts rows are proper, strictly positive
and subcritical, and their expected size (the expected charge at the unit charge) at every rule `x`
is at most the expected size of `P₁` at the first rule of `x` divided by the agreement probability
at `x`. -/
theorem expertRows_safe (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (hs₁ : G₁.IsSubcriticalLaw P₁) :
    (sy.product s₁ s₂ hnr).IsProperLaw (sy.expertRows s₁ s₂ hnr P₁ P₂) ∧
    (sy.product s₁ s₂ hnr).IsPositiveLaw (sy.expertRows s₁ s₂ hnr P₁ P₂) ∧
    (sy.product s₁ s₂ hnr).IsSubcriticalLaw (sy.expertRows s₁ s₂ hnr P₁ P₂) ∧
    ∀ x : sy.ProductRule s₁ s₂ hnr,
      (sy.product s₁ s₂ hnr).expectedCharge (sy.product s₁ s₂ hnr).unitCharge (sy.expertRows
          s₁ s₂ hnr P₁ P₂) x
        ≤ G₁.expectedCharge G₁.unitCharge P₁ x.1.1 / sy.agreement s₁ s₂ hnr P₁ P₂ x := by
  set H := sy.product s₁ s₂ hnr with hH
  set ρ := sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) with hρ
  set Z := sy.agreement s₁ s₂ hnr P₁ P₂ with hZ
  set Q := sy.expertRows s₁ s₂ hnr P₁ P₂ with hQ
  have hsum : ∀ {V : Type} [Fintype V] (G : Skeleton V) (Q : G.ProdFun),
      G.IsProperLaw Q → ∀ R, ∑ p, Q R p ≤ 1 := by
    intro V _ G Q hQ R
    exact (hQ.2 R).le
  have hρ0 : ∀ y (e : H.Production y), 0 ≤ ρ y e := fun _ _ => mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)
  have hρpos : ∀ y (e : H.Production y), 0 < ρ y e := fun _ _ => mul_pos (hq₁ _ _) (hq₂ _ _)
  have hb := sy.tiltOp_pairRows_one_le_one s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁) (hsum G₂ P₂ hP₂)
  have hfix : ∀ y, H.tiltOp ρ 1 Z y = Z y :=
    H.tiltOp_tiltStar hρ0 zero_le_one (b := 1) (fun _ => zero_le_one) hb
  have hZpos : ∀ y, 0 < Z y := sy.agreement_pos s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂
  have hZ1 : ∀ y, Z y ≤ 1 := sy.agreement_le_one s₁ s₂ hnr hP₁.1 hP₂.1 (hsum G₁ P₁ hP₁)
    (hsum G₂ P₂ hP₂)
  have hproper : H.IsProperLaw Q :=
    ⟨fun y e => H.tiltProb_nonneg hρ0 zero_le_one (fun S => (hZpos S).le) e,
      fun y => H.sum_tiltProb (hZpos y).ne' (hfix y)⟩
  have hpos : H.IsPositiveLaw Q := fun y e => H.tiltProb_pos hρpos one_pos hZpos e
  -- the expected size under `P₁`
  set E := G₁.expectedCharge G₁.unitCharge P₁ with hEdef
  have hE0 : ∀ R, 0 ≤ E R :=
    ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hP₁.1
  have hE : ∀ R (p : G₁.Production R),
      ∑ p', P₁ R p' * ∑ S, (G₁.mult R p' S : ℝ) * E S = E R - 1 := by
    intro R _
    have haff := congrFun (ChargedChartBijection.expectedCharge_eq_affine hs₁ G₁.unitCharge) R
    have hcm := sum_mul_prodCharge P₁ G₁.unitCharge E R
    have hone : ∑ p', P₁ R p' = 1 := hP₁.2 R
    have hsplit : ∑ p', P₁ R p' * G₁.prodCharge G₁.unitCharge E p'
        = ∑ p', P₁ R p' + ∑ p', P₁ R p' * ∑ S, (G₁.mult R p' S : ℝ) * E S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p' _ => ?_
      simp only [prodCharge, unitCharge]
      ring
    have h2 : ∑ p', P₁ R p' * G₁.prodCharge G₁.unitCharge E p' = E R := by
      rw [hcm]
      exact haff.symm
    linarith
  set w : sy.ProductRule s₁ s₂ hnr → ℝ := fun y => E y.1.1 / Z y with hw
  have hw0 : 0 ≤ w := fun y => div_nonneg (hE0 _) (hZpos y).le
  have hcert : ∀ y, ∑ e : H.Production y, Q y e * H.prodChargeFun H.unitCharge w y e ≤ w y
      := by
    intro y
    -- the first-factor references of a production
    set c₁ : G₁.Production y.1.1 → ℝ := fun p => ∑ S, (G₁.mult y.1.1 p S : ℝ) * E S with hc₁
    have hc₁0 : ∀ p, 0 ≤ c₁ p := fun p =>
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hE0 S)
    -- one production
    have hterm : ∀ e : H.Production y,
        Q y e * ∑ S, (H.mult y e S : ℝ) * w S ≤ ρ y e * c₁ e.1.1 / Z y := by
      intro e
      have hfib := sy.sum_product_mult_mul_fst s₁ s₂ hnr y e E
      rw [Finset.mul_sum]
      calc ∑ S, Q y e * ((H.mult y e S : ℝ) * w S)
          ≤ ∑ S, ρ y e * ((H.mult y e S : ℝ) * E S.1.1) / Z y := by
            refine Finset.sum_le_sum fun S _ => ?_
            by_cases hm : H.mult y e S = 0
            · rw [hm]; simp
            · have hPi : ∏ T, Z T ^ H.mult y e T ≤ Z S := by
                rw [← Finset.mul_prod_erase Finset.univ (fun T => Z T ^ H.mult y e T)
                  (Finset.mem_univ S)]
                calc Z S ^ H.mult y e S * ∏ T ∈ Finset.univ.erase S, Z T ^ H.mult y e T
                    ≤ Z S * 1 := by
                      refine mul_le_mul (pow_le_of_le_one (hZpos S).le (hZ1 S) hm)
                        (Finset.prod_le_one (fun T _ => pow_nonneg (hZpos T).le _)
                          fun T _ => pow_le_one₀ (hZpos T).le (hZ1 T))
                        (Finset.prod_nonneg fun T _ => pow_nonneg (hZpos T).le _)
                        (hZpos S).le
                  _ = Z S := mul_one _
              have hQe : Q y e = ρ y e * 1 * (∏ T, Z T ^ H.mult y e T) / Z y := rfl
              rw [hQe]
              have hZS := hZpos S
              have hZy := hZpos y
              have hrest : 0 ≤ ρ y e * ((H.mult y e S : ℝ) * E S.1.1) / Z y :=
                div_nonneg (mul_nonneg (hρ0 y e) (mul_nonneg (Nat.cast_nonneg _) (hE0 _)))
                  hZy.le
              calc ρ y e * 1 * (∏ T, Z T ^ H.mult y e T) / Z y * ((H.mult y e S : ℝ) * w S)
                  = ρ y e * ((H.mult y e S : ℝ) * E S.1.1) / Z y
                      * ((∏ T, Z T ^ H.mult y e T) / Z S) := by
                    rw [hw]; field_simp
                _ ≤ ρ y e * ((H.mult y e S : ℝ) * E S.1.1) / Z y * 1 :=
                    mul_le_mul_of_nonneg_left ((div_le_one hZS).2 hPi) hrest
                _ = ρ y e * ((H.mult y e S : ℝ) * E S.1.1) / Z y := mul_one _
        _ = ρ y e * c₁ e.1.1 / Z y := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hfib]
    -- all productions
    have hall : ∑ e : H.Production y, ρ y e * c₁ e.1.1 ≤ E y.1.1 - 1 := by
      obtain ⟨e₀⟩ : Nonempty (H.Production y) := inferInstance
      calc ∑ e : H.Production y, ρ y e * c₁ e.1.1
          = ∑ e : H.Production y, (fun q : G₁.Production y.1.1 × G₂.Production y.1.2 =>
              P₁ y.1.1 q.1 * P₂ y.1.2 q.2 * c₁ q.1) e.1 := rfl
        _ ≤ ∑ q : G₁.Production y.1.1 × G₂.Production y.1.2, P₁ y.1.1 q.1 * P₂ y.1.2 q.2 * c₁ q.1 :=
            sy.sum_product_production_le s₁ s₂ hnr y _ fun q =>
              mul_nonneg (mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)) (hc₁0 _)
        _ = (∑ p, P₁ y.1.1 p * c₁ p) * ∑ q, P₂ y.1.2 q := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            ring
        _ ≤ (∑ p, P₁ y.1.1 p * c₁ p) * 1 :=
            mul_le_mul_of_nonneg_left (hsum G₂ P₂ hP₂ _)
              (Finset.sum_nonneg fun p _ => mul_nonneg (hP₁.1 _ _) (hc₁0 p))
        _ = E y.1.1 - 1 := by rw [mul_one]; exact hE _ e₀.1.1
    have hQsum : ∑ e : H.Production y, Q y e = 1 := hproper.2 y
    have hZy := hZpos y
    calc ∑ e : H.Production y, Q y e * H.prodChargeFun H.unitCharge w y e
        = ∑ e : H.Production y, Q y e + ∑ e : H.Production y, Q y e * ∑ S, (H.mult y e S : ℝ) * w S
            := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [prodChargeFun, prodCharge, unitCharge]
          ring
      _ ≤ 1 + ∑ e : H.Production y, ρ y e * c₁ e.1.1 / Z y := by
          rw [hQsum]
          exact (add_le_add_iff_left 1).2 (Finset.sum_le_sum fun e _ => hterm e)
      _ ≤ 1 + (E y.1.1 - 1) / Z y := by
          rw [← Finset.sum_div]
          exact (add_le_add_iff_left 1).2 (div_le_div_of_nonneg_right hall hZy.le)
      _ ≤ w y := by
          have key : E y.1.1 / Z y - (1 + (E y.1.1 - 1) / Z y) = (1 - Z y) / Z y := by
            field_simp
            ring
          have hnn : 0 ≤ (1 - Z y) / Z y := div_nonneg (by linarith [hZ1 y]) hZy.le
          change 1 + (E y.1.1 - 1) / Z y ≤ E y.1.1 / Z y
          linarith
  have hunit : H.IsPositiveCharge H.unitCharge := fun _ _ => one_pos
  exact ⟨hproper, hpos,
    H.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hunit hproper hw0 hcert,
    fun y => H.expectedCharge_le_of_sum_mul_prodChargeFun_le hunit hproper hw0 hcert y⟩

/-- **The likelihood under the product of experts**: on an unrefused product, for proper, strictly
positive factor rows, a derivation of the product from `x` has the product of its two projections'
likelihoods divided by the agreement probability at `x`, which is the probability that independent
draws from the two factor laws are synchronised (`Synchronization.agreement_eq_tsum_synced`). -/
theorem prob_expertRows (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (x : sy.ProductRule s₁ s₂ hnr)
    (τ : (sy.product s₁ s₂ hnr).Derivation x) :
    τ.prob (sy.expertRows s₁ s₂ hnr P₁ P₂)
      = ((sy.fstCoarsening s₁ s₂ hnr).forget x τ).prob P₁
          * ((sy.sndCoarsening s₁ s₂ hnr).forget x τ).prob P₂
          / sy.agreement s₁ s₂ hnr P₁ P₂ x := by
  rw [expertRows, Derivation.prob_tiltProb
    (fun S => (sy.agreement_pos s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ S).ne'), one_pow, one_mul,
    sy.prob_productProdFun_pairRows s₁ s₂ hnr]

/-- **The product-of-experts share vector is a share vector**: on an unrefused product, for proper,
strictly positive factor rows with the first subcritical, at every positive charge `γ'` of the
product. -/
theorem isShareVector_expertShares (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (hs₁ : G₁.IsSubcriticalLaw P₁)
    {γ' : (sy.product s₁ s₂ hnr).ProdFun} (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') :
    (sy.product s₁ s₂ hnr).IsShareVector (sy.expertShares s₁ s₂ hnr γ' P₁ P₂) := by
  obtain ⟨hpr, hpo, hsu, -⟩ := sy.expertRows_safe s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ hs₁
  exact ChargedChartBijection.isShareVector_chartInv hγ' hpr hpo hsu

/-- **The product-of-experts share vector prices to the product-of-experts rows** at every
positive charge of an unrefused product (proper, strictly positive factor rows, the first
subcritical). -/
theorem chart_expertShares (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (hs₁ : G₁.IsSubcriticalLaw P₁)
    {γ' : (sy.product s₁ s₂ hnr).ProdFun} (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') :
    (sy.product s₁ s₂ hnr).chart γ' (sy.expertShares s₁ s₂ hnr γ' P₁ P₂) =
      sy.expertRows s₁ s₂ hnr P₁ P₂ := by
  obtain ⟨hpr, hpo, hsu, -⟩ := sy.expertRows_safe s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ hs₁
  exact ChargedChartBijection.chart_chartInv hγ' hpr hpo hsu

/-- **The product-of-experts share vector is the only share vector pricing to the
product-of-experts rows** at a positive charge of an unrefused product. -/
theorem eq_expertShares_of_chart_eq (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} {γ' : (sy.product s₁ s₂ hnr).ProdFun}
    (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') {m' : (sy.product s₁ s₂ hnr).ProdFun}
    (hm' : (sy.product s₁ s₂ hnr).IsShareVector m')
    (h : (sy.product s₁ s₂ hnr).chart γ' m' = sy.expertRows s₁ s₂ hnr P₁ P₂) :
    m' = sy.expertShares s₁ s₂ hnr γ' P₁ P₂ :=
  ImportedLaw.eq_chartInv_of_chart_eq
    (restrictToKept_isPreconditioned_productive sy.pairGraph sy.pairedKept
      ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)).2 hγ' hm' h

/-- **The product of experts of two pricings is a safe law**: at pricings `χ_{γ₁}(m₁)` and
`χ_{γ₂}(m₂)` of admissible grammars, on an unrefused product, the product-of-experts rows are
proper, strictly positive and subcritical, with expected size at every product rule at most the
first pricing's expected size divided by the agreement there. Here `m₁` and `m₂` are share vectors.
-/
theorem expertRows_chart_safe {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : PricedGrammars.Skeleton V₁}
    {G₂ : PricedGrammars.Skeleton V₂} (sy : G₁.Synchronization G₂) [DecidableEq V₁]
    [DecidableEq V₂] (s₁ : V₁) (s₂ : V₂) {γ₁ m₁ : G₁.ProdFun} {γ₂ m₂ : G₂.ProdFun}
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (hnr : ¬sy.IsProductRefused s₁ s₂) :
    (sy.product s₁ s₂ hnr).IsProperLaw
        (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) ∧
      (sy.product s₁ s₂ hnr).IsPositiveLaw
        (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) ∧
      (sy.product s₁ s₂ hnr).IsSubcriticalLaw
        (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) ∧
      ∀ (x : sy.ProductRule s₁ s₂ hnr),
        (sy.product s₁ s₂ hnr).expectedCharge (sy.product s₁ s₂ hnr).unitCharge
            (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) x ≤
          G₁.expectedCharge G₁.unitCharge (G₁.chart γ₁ m₁) (↑x : V₁ × V₂).1 /
            sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) x := by
  obtain ⟨hp₁, hq₁, hs₁⟩ :=
    ChargedChartBijection.chart_mem hadm₁.productive hadm₁.charge_pos hm₁
  obtain ⟨hp₂, hq₂, -⟩ :=
    ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂
  exact sy.expertRows_safe s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ hs₁

/-- **The likelihood under the product of experts of two pricings**: at pricings of admissible
grammars, on an unrefused product, a derivation of the product has the product of its two
projections' likelihoods under the pricings, divided by the agreement probability at its root. Here
`m₁` and `m₂` are share vectors. -/
theorem prob_expertRows_chart {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : PricedGrammars.Skeleton V₁}
    {G₂ : PricedGrammars.Skeleton V₂} (sy : G₁.Synchronization G₂) [DecidableEq V₁]
    [DecidableEq V₂] (s₁ : V₁) (s₂ : V₂) {γ₁ m₁ : G₁.ProdFun} {γ₂ m₂ : G₂.ProdFun}
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (hnr : ¬sy.IsProductRefused s₁ s₂)
    (x : sy.ProductRule s₁ s₂ hnr) (τ : (sy.product s₁ s₂ hnr).Derivation x) :
    PricedGrammars.Skeleton.Derivation.prob (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁)
    (G₂.chart γ₂ m₂)) τ = PricedGrammars.Skeleton.Derivation.prob (G₁.chart γ₁ m₁)
    ((sy.fstCoarsening s₁ s₂ hnr).forget x τ) * PricedGrammars.Skeleton.Derivation.prob (G₂.chart
    γ₂ m₂) ((sy.sndCoarsening s₁ s₂ hnr).forget x τ) / sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁)
    (G₂.chart γ₂ m₂) x := by
  obtain ⟨hp₁, hq₁, -⟩ :=
    ChargedChartBijection.chart_mem hadm₁.productive hadm₁.charge_pos hm₁
  obtain ⟨hp₂, hq₂, -⟩ :=
    ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂
  exact sy.prob_expertRows s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ x τ

/-- **The product of experts of two pricings is priced by exactly one share vector**: at pricings of
admissible grammars at share vectors, on an unrefused product, at every positive charge `γ'` of the
product the share vector `expertShares` is a share vector whose chart at `γ'` is the
product-of-experts rows, and every share vector with that chart is it. -/
theorem expertShares_chart_unique {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : PricedGrammars.Skeleton V₁}
    {G₂ : PricedGrammars.Skeleton V₂} (sy : G₁.Synchronization G₂) [DecidableEq V₁]
    [DecidableEq V₂] (s₁ : V₁) (s₂ : V₂) {γ₁ m₁ : G₁.ProdFun} {γ₂ m₂ : G₂.ProdFun}
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (hnr : ¬sy.IsProductRefused s₁ s₂)
    {γ' : (sy.product s₁ s₂ hnr).ProdFun} (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') :
    (sy.product s₁ s₂ hnr).IsShareVector
        (sy.expertShares s₁ s₂ hnr γ' (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) ∧
      (sy.product s₁ s₂ hnr).chart γ'
          (sy.expertShares s₁ s₂ hnr γ' (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) =
        sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) ∧
      ∀ (m' : (sy.product s₁ s₂ hnr).ProdFun), (sy.product s₁ s₂ hnr).IsShareVector m' →
        (sy.product s₁ s₂ hnr).chart γ' m' =
          sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) →
        m' = sy.expertShares s₁ s₂ hnr γ' (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) := by
  obtain ⟨hp₁, hq₁, hs₁⟩ :=
    ChargedChartBijection.chart_mem hadm₁.productive hadm₁.charge_pos hm₁
  obtain ⟨hp₂, hq₂, -⟩ :=
    ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂
  exact ⟨sy.isShareVector_expertShares s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ hs₁ hγ',
    sy.chart_expertShares s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ hs₁ hγ',
    fun _ hm' h => sy.eq_expertShares_of_chart_eq s₁ s₂ hnr hγ' hm' h⟩

end Synchronization

end Skeleton

end PricedGrammars
