/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.GrammarProduct
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ProductOfExperts

/-!
# The product of experts as a named law

Two grammars `G₁` and `G₂` run in lock-step along a synchronisation; on their product (the pair
graph restricted along the paired family at the start pair) the *pair weights* of two laws `P₁`,
`P₂` value a synchronised pair production `(p₁, p₂)` at `P₁(p₁)·P₂(p₂)`. This module reads the
product of experts through the installable named law: on an unrefused product, for proper, strictly
positive factor laws, the tree total of the pair weights at every rule of the product is the
agreement probability `Z`, the rows of the named law of the pair weights are exactly the
product-of-experts rows, and, when the first law is subcritical, the size-weighted total of the pair
weights is finite from every rule of the product. The chart theorem for named laws (`NamedLaw.door`)
then applies to the pair weights as they stand.

## Main results

* `Skeleton.Synchronization.treeTotal_pairRows_eq_agreement` — on an unrefused product, for
  proper, strictly positive factor laws: the tree total of the pair weights at every rule of
  the product is the agreement probability, read in `[0, ∞]`.
* `Skeleton.Synchronization.namedRows_pairRows_eq_expertRows` — under the same
  hypotheses: the rows of the named law of the pair weights are the product-of-experts rows.
* `Skeleton.Synchronization.sizeTotal_pairRows_ne_top` — under the same hypotheses and a
  subcritical first law: the size-weighted total of the pair weights is finite from every rule
  of the product.
* `Skeleton.Synchronization.expertRows_named_door` — the four facts together (the pair
  weights are strictly positive; their tree total is the agreement probability; their named
  law is the product of experts; their size-weighted total is finite from the start pair), for
  proper, strictly positive factor laws with the first subcritical.
* `Skeleton.Synchronization.expertRows_chart_named_door` — the same at the pricings
  `G₁.chart γ₁ m₁`, `G₂.chart γ₂ m₂` of two admissible grammars at share vectors.

## Modeling decisions

* **Weights, not rows.** The pair weights are `sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)`,
  the product of the two factor values at a synchronised pair production, read on the restricted
  product. They only name the product-of-experts law; what is installed is the share vector
  `Synchronization.expertShares` that the chart reads off it.
* **The agreement probability** `Synchronization.agreement` is a real number (the least fixed
  point of the tilt operator of the pair weights); the tree total `NamedLaw.treeTotal` lives
  in `[0, ∞]`. They are compared through `ENNReal.ofReal`, which is faithful since the agreement
  probability is nonnegative.
* **The factor laws are general.** The statements at general rows ask for proper, strictly
  positive factor laws (and a subcritical first law for the size statement); the pricing of an
  admissible grammar at a share vector is such a law, which gives the chart form.
* **Size.** The size-weighted total is finite because the product of experts is subcritical
  (`Synchronization.expertRows_safe`) and, at strictly positive weights with a finite tree
  total, finite size is subcriticality of the named law
  (`NamedLaw.sizeTotal_ne_top_iff_isSubcriticalLaw`).

## Scope

* Only unrefused products are treated: the product is formed only under the proof that it is not
  refused (the start pair derives).
* The factor laws must be strictly positive; zero factor values (a law positive only on a
  support) are not treated here.
* The size statement uses the subcriticality of the first law only; no bound in terms of the
  second law is stated.
* The chart form needs both grammars admissible at their starts and the share vectors to be
  share vectors; the charges are arbitrary positive charges of admissible grammars.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁}
  {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) [DecidableEq V₁] [DecidableEq V₂]
  (s₁ : V₁) (s₂ : V₂)

/-- **The pair weights of two strictly positive laws are strictly positive** at every production
of an unrefused product. -/
theorem productProdFun_pairRows_pos (hnr : ¬ sy.IsProductRefused s₁ s₂)
    {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun} (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂)
    (x : sy.ProductRule s₁ s₂ hnr)
    (e : (sy.product s₁ s₂ hnr).Production x) :
    0 < sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) x e :=
  mul_pos (hq₁ _ _) (hq₂ _ _)

/-- **The tree total of the pair weights is the agreement probability**: on an unrefused
product, for proper, strictly positive factor laws, the tree total of the pair weights from every
rule of the product is the agreement probability there. -/
theorem treeTotal_pairRows_eq_agreement (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (x : sy.ProductRule s₁ s₂ hnr) :
    NamedLaw.treeTotal (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) x =
      ENNReal.ofReal (sy.agreement s₁ s₂ hnr P₁ P₂ x) := by
  have hρ0 : ∀ y (e : (sy.product s₁ s₂ hnr).Production y),
      0 ≤ sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) y e := fun _ _ =>
    mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)
  have hZ := sy.agreement_eq_tsum s₁ s₂ hnr hP₁ hP₂ x
  have hpos := sy.agreement_pos s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ x
  have hsum : Summable fun τ : (sy.product s₁ s₂ hnr).Derivation x =>
      τ.prob (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) := by
    by_contra h
    rw [hZ, tsum_eq_zero_of_not_summable h] at hpos
    exact lt_irrefl _ hpos
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hρ0 x, hZ,
    ENNReal.ofReal_tsum_of_nonneg (fun τ => Derivation.prob_nonneg hρ0 τ) hsum]

/-- **The named law of the pair weights is the product of experts**: on an unrefused product,
for proper, strictly positive factor laws, the rows of the named law of the pair weights are
the product-of-experts rows. -/
theorem namedRows_pairRows_eq_expertRows (hnr : ¬ sy.IsProductRefused s₁ s₂)
    {P₁ : G₁.ProdFun} {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) :
    (sy.product s₁ s₂ hnr).namedRows (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) =
      sy.expertRows s₁ s₂ hnr P₁ P₂ := by
  have hρ0 : ∀ y (e : (sy.product s₁ s₂ hnr).Production y),
      0 ≤ sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) y e := fun _ _ =>
    mul_nonneg (hP₁.1 _ _) (hP₂.1 _ _)
  have hZ : (fun R => (BranchingGap.sizeTransform (sy.product s₁ s₂ hnr)
      (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) 1 R).toReal) =
        sy.agreement s₁ s₂ hnr P₁ P₂ := by
    funext R
    rw [← NamedLaw.treeTotal_eq_sizeTransform _ hρ0,
      sy.treeTotal_pairRows_eq_agreement s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ R,
      ENNReal.toReal_ofReal (sy.agreement_pos s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ R).le]
  rw [namedRows, sizeTiltRows, hZ, expertRows]

/-- **The size-weighted total of the pair weights is finite**: on an unrefused product, for
proper, strictly positive factor laws with the first subcritical, the size-weighted total of the
pair weights is finite from every rule of the product. -/
theorem sizeTotal_pairRows_ne_top (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (hs₁ : G₁.IsSubcriticalLaw P₁)
    (x : sy.ProductRule s₁ s₂ hnr) :
    NamedLaw.sizeTotal (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) x ≠ ⊤ := by
  have hprod : (sy.product s₁ s₂ hnr).Productive :=
    (restrictToKept_isPreconditioned_productive sy.pairGraph sy.pairedKept
      ((sy.not_isProductRefused_iff s₁ s₂).mp hnr)).2
  have hsub := (sy.expertRows_safe s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ hs₁).2.2.1
  rw [← sy.namedRows_pairRows_eq_expertRows s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂] at hsub
  refine (NamedLaw.sizeTotal_ne_top_iff_isSubcriticalLaw hprod
    (sy.productProdFun_pairRows_pos s₁ s₂ hnr hq₁ hq₂) fun R => ?_).2 hsub x
  rw [sy.treeTotal_pairRows_eq_agreement s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ R]
  exact ENNReal.ofReal_ne_top

/-- **The product of experts through the chart**: on an unrefused product, for proper, strictly
positive factor laws with the first subcritical, the pair weights are strictly positive, their
tree total is the agreement probability at every rule of the product, their named law is the
product of experts, and their size-weighted total from the start pair is finite. -/
theorem expertRows_named_door (hnr : ¬ sy.IsProductRefused s₁ s₂) {P₁ : G₁.ProdFun}
    {P₂ : G₂.ProdFun} (hP₁ : G₁.IsProperLaw P₁) (hP₂ : G₂.IsProperLaw P₂)
    (hq₁ : G₁.IsPositiveLaw P₁) (hq₂ : G₂.IsPositiveLaw P₂) (hs₁ : G₁.IsSubcriticalLaw P₁) :
    (∀ x (e : (sy.product s₁ s₂ hnr).Production x),
      0 < sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂) x e) ∧
    (∀ x, NamedLaw.treeTotal (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) x =
      ENNReal.ofReal (sy.agreement s₁ s₂ hnr P₁ P₂ x)) ∧
    (sy.product s₁ s₂ hnr).namedRows (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂)) =
      sy.expertRows s₁ s₂ hnr P₁ P₂ ∧
    NamedLaw.sizeTotal (sy.productProdFun s₁ s₂ hnr (sy.pairRows P₁ P₂))
        (sy.productStart s₁ s₂ hnr) ≠ ⊤ :=
  ⟨sy.productProdFun_pairRows_pos s₁ s₂ hnr hq₁ hq₂,
    sy.treeTotal_pairRows_eq_agreement s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂,
    sy.namedRows_pairRows_eq_expertRows s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂,
    sy.sizeTotal_pairRows_ne_top s₁ s₂ hnr hP₁ hP₂ hq₁ hq₂ hs₁ _⟩

/-- **The product of experts through the chart, at the pricings of two admissible grammars**: on
an unrefused product, at the pricings `P₁`, `P₂` of two admissible grammars at share vectors, the
pair weights `P₁ · P₂` are strictly positive, their tree total is the agreement probability
at every rule of the product, their named law is the product of experts, and their size-weighted
total from the start pair is finite. -/
theorem expertRows_chart_named_door (G₁ : Skeleton V₁) (G₂ : Skeleton V₂)
    (s₁ : V₁) (s₂ : V₂) (γ₁ m₁ : G₁.ProdFun) (γ₂ m₂ : G₂.ProdFun)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (sy : Synchronization G₁ G₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂) :
    (∀ x (e : (sy.product s₁ s₂ hnr).Production x),
      0 < sy.productProdFun s₁ s₂ hnr (sy.pairRows (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) x e) ∧
    (∀ x, NamedLaw.treeTotal
        (sy.productProdFun s₁ s₂ hnr (sy.pairRows (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂))) x =
      ENNReal.ofReal (sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) x)) ∧
    (sy.product s₁ s₂ hnr).namedRows
        (sy.productProdFun s₁ s₂ hnr (sy.pairRows (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂))) =
      sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) ∧
    NamedLaw.sizeTotal
        (sy.productProdFun s₁ s₂ hnr (sy.pairRows (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)))
        (sy.productStart s₁ s₂ hnr) ≠ ⊤ := by
  obtain ⟨hp₁, hq₁, hs₁⟩ := ChargedChartBijection.chart_mem hadm₁.productive
    hadm₁.charge_pos hm₁
  obtain ⟨hp₂, hq₂, -⟩ := ChargedChartBijection.chart_mem hadm₂.productive
    hadm₂.charge_pos hm₂
  exact sy.expertRows_named_door s₁ s₂ hnr hp₁ hp₂ hq₁ hq₂ hs₁

end Synchronization

end Skeleton

end PricedGrammars
