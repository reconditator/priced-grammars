/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Expected counts through an injective forgetting: the counting bridge

Let `G` be a grammar with start `s` and `ν` a measure on its derivations from `s`, and let a
second skeleton `H` with start `h` carry a forgetting map `F : Der_H(h) → Der_G(s)` that is
injective, such that `ν` is the derivation measure of a proper, strictly positive, subcritical law
`Q` of `H` carried along `F` (the mass of `F t` is the mass of `t`, and `ν` puts no mass off the
image of `F`). When the uses of a production `p` of `G` in `F t` are the accumulated charge of `t`
under a nonnegative production function `f` of `H` (the carried indicator of `p`), the expected
count of `p` under `ν` is `Σ_e f(e) · u(e)`, where `u(e)` is the expected uses of the production
`e` of `H` at the share vector `χ_{γ'}⁻¹(Q)` that the chart at `γ'` reads off `Q` (one linear solve
on `H`) at any positive charge `γ'`
of `H`.

## Main results

* `Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective` — the counting bridge: on a
  skeleton `H` preconditioned at `h`, productive, at a positive charge `γ'`, for a
  proper, strictly positive, subcritical `Q`, an injective `F` carrying the derivation measure of
  `Q` onto `ν`, and a nonnegative `f` whose accumulated charge counts the uses of `p` through `F`,
  `G.expectedCountsUnder ν R p = Σ_y Σ_e f y e · H.drawnUses false γ' (H.chartInv γ' Q) h y e`.
* `Skeleton.derivProductionCount_eq_ofReal_derivCharge` — the uses of a production are the
  accumulated charge of its indicator.

## Modeling decisions

* The expected counts are the real expected counts `expectedCountsUnder` (the E-step object); the
  expected uses on `H` are `drawnUses false` at the shares the chart reads off `Q`, which the chart
  prices back to `Q` (`ChargedChartBijection.chart_chartInv`), so the right-hand side is a pricing
  output of `H`.
* The carried production function `f` is any nonnegative production function of `H`; the identity
  needs only that its accumulated charge on `t` is the use count of `p` in `F t` (read in `[0, ∞]`
  through `ENNReal.ofReal`).
* The indicator of a production is stated at any decision procedure for equality of the pairs
  `⟨R', p'⟩` (a classical one included).

## Scope

The bridge needs the derivation measure of `Q` on `H` to be carried exactly onto `ν` by an
injective map; it says nothing about a measure that also charges derivations outside the image, and
nothing about a forgetting that is not injective. The positivity of `γ'` and the admissibility
conditions on `H` (preconditioned, productive) are used to read the expected uses as the
pricing output's linear solve. The nonnegativity of `f` is used.

## Tags

counting bridge, expected counts, forgetting, expected uses
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

/-- **The uses of a production are the accumulated charge of its indicator**: the number of
nodes of `τ` applying `p` of `R`, in `[0, ∞]`, is the accumulated charge of `τ` at the production
function that is `1` at `p` and `0` elsewhere (at any decision procedure for equality of the
pairs `⟨R', p'⟩`). -/
theorem derivProductionCount_eq_ofReal_derivCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [DecidableEq (Σ T : V, G.Production T)] (R : V) (p : G.Production R)
    {S : V} (τ : G.Derivation S) :
    DerivationLaw.derivProductionCount G p τ =
      ENNReal.ofReal (BlockLift.derivCharge
        (fun R' p' => if (⟨R', p'⟩ : Σ T : V, G.Production T) = ⟨R, p⟩ then (1 : ℝ) else 0) τ) := by
  rw [BlockLift.derivCharge_eq_sum_prodCount, Finset.sum_eq_single ⟨R, p⟩]
  · simp [ResidualLedger.prodCount_cast]
  · intro b _ hb
    simp [hb]
  · simp

/-- **The counting bridge through an injective forgetting.** Let `H` (start `h`) be
preconditioned at `h` and productive, `γ'` a positive charge of `H`, and `Q` a proper, strictly
positive, subcritical law of `H`. Let `F` be an injective map from the derivations of `H` from `h`
to those of `G` from `s`, carrying the derivation measure of `Q` onto `ν` (`ν {F t}` is the mass of
`t`, and `ν` has no mass off the image), and let the uses of `p` in `F t` be the accumulated charge
of `t` under a nonnegative production function `f` of `H`. Then the expected count of `p` under `ν`
is the sum over the productions `e` of `H` of `f e` times the expected uses of `e` at the share
vector `χ_{γ'}⁻¹(Q)`. -/
theorem expectedCountsUnder_eq_sum_drawnUses_of_injective {V U : Type*} [Fintype V]
    [DecidableEq V] [Fintype U] [DecidableEq U] {G : Skeleton V} {s : V}
    {H : Skeleton U} {h : U} {γ' : H.ProdFun} (hpre : H.IsPreconditioned h)
    (hprod : H.Productive) (hγ : H.IsPositiveCharge γ') {Q : H.ProdFun} (hP : H.IsProperLaw Q)
    (hpos : H.IsPositiveLaw Q) (hsub : H.IsSubcriticalLaw Q) (ν : Measure (G.Derivation s))
    (F : H.Derivation h → G.Derivation s) (hF : Function.Injective F)
    (hν : ∀ t, ν {F t} = H.derivationMeasure Q hP h {t})
    (hoff : ∀ τ, τ ∉ Set.range F → ν {τ} = 0) {R : V} (p : G.Production R) (f : H.ProdFun)
    (hf : ∀ y e, 0 ≤ f y e)
    (hcount : ∀ t, DerivationLaw.derivProductionCount G p (F t) =
      ENNReal.ofReal (BlockLift.derivCharge f t)) :
    G.expectedCountsUnder ν R p =
      ∑ y, ∑ e, f y e * H.drawnUses false γ' (H.chartInv γ' Q) h y e := by
  have hadm : H.IsAdmissibleGrammar h γ' := ⟨hpre, hprod, hγ.isActiveCharge h⟩
  have hchart : H.chart γ' (H.chartInv γ' Q) = Q :=
    ChargedChartBijection.chart_chartInv hγ hP hpos hsub
  have hsl : H.shareLaw false γ' (H.chartInv γ' Q) h = H.derivationMeasure Q hP h := by
    have hP' : H.IsProperLaw (H.drawnChart false γ' (H.chartInv γ' Q)) := by
      change H.IsProperLaw (H.chart γ' (H.chartInv γ' Q))
      rw [hchart]
      exact hP
    rw [shareLaw, dif_pos hP']
    congr 1
  have hm' := ChargedChartBijection.isShareVector_chartInv hγ hP hpos hsub
  have huse : ∀ e : Σ y, H.Production y, ∑' t, (Derivation.useCount e t : ℝ≥0∞) *
      H.derivationMeasure Q hP h {t} =
        ENNReal.ofReal (H.drawnUses false γ' (H.chartInv γ' Q) h e.1 e.2) := by
    intro e
    rw [← lintegral_countable', ← hsl]
    exact lintegral_useCount_shareLaw hadm false hm' e.1 e.2
  have hnn : ∀ y e, 0 ≤ H.drawnUses false γ' (H.chartInv γ' Q) h y e :=
    fun y e => (drawnUses_pos hadm false hm' y e).le
  rw [expectedCountsUnder_apply, lintegral_countable',
    ← hF.tsum_eq (f := fun τ => DerivationLaw.derivProductionCount G p τ * ν {τ})]
  · have key : ∀ t, DerivationLaw.derivProductionCount G p (F t) * ν {F t} =
        ∑ e : Σ y, H.Production y, ENNReal.ofReal (f e.1 e.2) *
          ((Derivation.useCount e t : ℝ≥0∞) * H.derivationMeasure Q hP h {t}) := by
      intro t
      rw [hcount, hν, BlockLift.derivCharge_eq_sum_prodCount,
        ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hf _ _)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ← VisitationNeumann.useCount_eq]
      ring
    simp_rw [key]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp_rw [ENNReal.tsum_mul_left, huse, ← ENNReal.ofReal_mul (hf _ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (hf _ _) (hnn _ _)),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun e _ => mul_nonneg (hf _ _) (hnn _ _)),
      Fintype.sum_sigma]
  · intro τ hτ
    by_contra hr
    exact hτ (by simp [hoff τ hr])

end Skeleton

end PricedGrammars
