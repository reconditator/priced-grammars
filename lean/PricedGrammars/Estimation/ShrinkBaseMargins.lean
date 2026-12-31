/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ShareCeilingFence
import PricedGrammars.Estimation.ShrinkMarginBounds
import PricedGrammars.Estimation.ShrinkMargins
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Margins of a share shrink toward a base

A share shrink replaces a closed share vector `m` by `m^sh_λ = (1 − λ)·m + λ·m⁰`, with a base share
vector `m⁰` and `λ ∈ (0, 1]`. This file assembles, at a general base, the safety of the pricing at
`m^sh_λ` and its three margins: the leak margin `δ_ret(λ·m^wit_{m⁰})` of the scaled witness share of
the base, the structural bound `bnd_{γ,λ·m⁰}` on the solved charges, and the Collatz–Wielandt
margin read from it. It then reads a radius bound at the leak margin of the equal shares as one
at the charge-free margin `δ_ret(λ/n_max)`, through the comparison
`δ_ret(λ/n_max) ≤ δ_ret(λ·m^wit_𝟙)` on a productive skeleton, which is another module's lemma
(`ShrinkMargins.retirementMargin_le_adaptMargin_equalShares` of `ShrinkMarginBounds`).

## Main results

* `ShrinkMargins.shrinkToward_base_margins` — for a closed share vector `m`, a base share vector
  `m⁰` and `λ ∈ (0, 1]`: `λ·m⁰ ≤ m^sh_λ` with `λ·m⁰ > 0`, `m^sh_λ` is a share vector, and at every
  admissible charge, on either priced skeleton, the from-zero solves at `m^sh_λ` are a
  fixed point and the drawn rows are proper, strictly positive and subcritical;
  `ρ ≤ 1 − δ_ret(λ·m^wit_{m⁰})`; `Γ̄_{γ,m^sh_λ} ≤ bnd_{γ,λ·m⁰}`; and `ρ ≤ 1 − c/B_max` for every
  lower bound `c` of the charge and every upper bound `B_max` of `bnd_{γ,λ·m⁰}`.
* `ShrinkMargins.spectralRadius_le_retirement_of_le_adaptMargin` — for `λ ∈ (0, 1]`, at every
  admissible charge and on either arm, a radius bound `ρ ≤ 1 − δ_ret(λ·m^wit_𝟙)` for the drawn rows
  at the shrink toward the equal shares implies `ρ ≤ 1 − δ_ret(λ/n_max)`.

## Modeling decisions

* **The base is a share vector on the same skeleton.** The base enters only through its shares.
* **Extrema without instances.** The least charge and the largest structural bound enter as
  arbitrary lower and upper bounds.
* **The comparison needs a productive skeleton.** With no witness production the witness share is
  its junk value `0`, and the leak margin at the scaled base is then `0`; the comparison with the
  charge-free margin is therefore stated on a productive skeleton, which every admissible charge
  supplies.

## Scope

This file only assembles the general-base margins proved elsewhere; the margins are explicit, not
sharp. Nothing here forms or modifies a probability row: shares, charges and solved charges are
the inputs, and the drawn rows are read as the pricing output.

## Tags

share shrink, base shares, leak margin, structural bound, Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace ShrinkMargins

open Skeleton ShareCeilingFence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The margins of a shrink toward a base.** For a closed share vector `m`, a base share vector
`m⁰` and `λ ∈ (0, 1]`, with `m^sh_λ = (1 − λ)·m + λ·m⁰`:
* `λ·m⁰ ≤ m^sh_λ` and `λ·m⁰ > 0`, and `m^sh_λ` is a share vector;
* at every admissible charge, on either priced skeleton, the from-zero solves at `m^sh_λ`
  are a fixed point and the drawn rows are proper, strictly positive and subcritical;
* the mean matrix of the drawn rows has `ρ ≤ 1 − δ_ret(λ·m^wit_{m⁰})`;
* `Γ̄_{γ,m^sh_λ} ≤ bnd_{γ,λ·m⁰}` on the priced skeleton, and `ρ ≤ 1 − c/B_max` for every lower bound
  `c` of the charge and every upper bound `B_max` of `bnd_{γ,λ·m⁰}`. -/
theorem shrinkToward_base_margins (G : Skeleton V) (s : V)
    (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (m : G.ProdFun) (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ((∀ R (p : G.Production R), lam * m0 R p ≤ G.shrinkToward m0 lam m R p ∧ 0 < lam * m0 R p) ∧
      G.IsShareVector (G.shrinkToward m0 lam m) ∧
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        (G.cutIf cut).IsNonnegFixedPoint γ (G.shrinkToward m0 lam m)
            ((G.cutIf cut).chargedLfp γ (G.shrinkToward m0 lam m)) ∧
          G.IsProperLaw (G.drawnChart cut γ (G.shrinkToward m0 lam m)) ∧
          G.IsPositiveLaw (G.drawnChart cut γ (G.shrinkToward m0 lam m)) ∧
          G.IsSubcriticalLaw (G.drawnChart cut γ (G.shrinkToward m0 lam m))) ∧
    (∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward m0 lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - G.adaptMargin m0 lam)) ∧
    (∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward m0 lam m) R ≤
        (G.cutIf cut).shrinkStructuralBound γ m0 lam R) ∧
      ∀ cmin Bmax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) →
        (∀ R, (G.cutIf cut).shrinkStructuralBound γ m0 lam R ≤ Bmax) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward m0 lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - cmin / Bmax)) := by
  have hv := isShareVector_shrinkToward G hm hm0 hlam0 hlam1
  refine ⟨⟨fun R p => ⟨mul_le_shrinkToward G hm.1 hlam1 R p, mul_pos hlam0 (hm0.1 R p)⟩, hv,
    fun cut γ hadm =>
        ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
            hadm.charge_pos hv.1
      (G.cutIf_productive cut hadm.productive), G.drawnChart_safe hadm cut hv⟩⟩,
    fun cut γ hadm => ?_, fun cut γ hadm => ?_⟩
  · classical
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [spectrum.SpectralRadius.of_subsingleton]
      exact bot_le
    have hG : G.Productive := hadm.productive
    have hθ0 : 0 < G.witnessShare m0 := witnessShare_pos hG hm0.1
    have hlow : lam * G.witnessShare m0 ≤ G.witnessShare (G.shrinkToward m0 lam m) :=
      mul_witnessShare_le_witnessShare_shrinkToward hG hm.1 hlam0.le hlam1
    refine le_trans (spectralRadius_drawnChart_le_leakBound hadm cut hv) ?_
    rw [adaptMargin, retirementMargin, sub_sub_cancel]
    exact ENNReal.ofReal_le_ofReal
      (leakBound_anti (mul_pos hlam0 hθ0).le hlow (witnessShare_le_one G hv) _)
  · have hWB : ∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward m0 lam m) R ≤
        (G.cutIf cut).shrinkStructuralBound γ m0 lam R :=
      chargedLfp_shrinkToward_le hadm cut hm.1 hm0.1 hlam0 hlam1
    refine ⟨hWB, fun cmin Bmax hcmin hB => ?_⟩
    exact spectralRadius_drawnChart_le_one_sub_div hadm cut hv
      (fun R => le_sum_mul_charge_of_isProperLaw G (G.drawnChart_safe hadm cut hv).1
        (hcmin R))
      fun R => (hWB R).trans (hB R)

/-- **A leak-margin bound at the equal shares implies the charge-free bound.** At every admissible
charge, on either arm, `ρ ≤ 1 − δ_ret(λ·m^wit_𝟙)` for the drawn rows at the shrink toward the equal
shares implies `ρ ≤ 1 − δ_ret(λ/n_max)`. Here `0 < λ ≤ 1`, `ρ` is the spectral radius of the mean
matrix, `δ_ret` the retirement margin, `m^wit_𝟙` the witness share of the equal shares and `n_max`
the largest out-degree. -/
theorem spectralRadius_le_retirement_of_le_adaptMargin (G : Skeleton V) (s : V)
    (m : G.ProdFun) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - G.adaptMargin G.equalShares lam) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - retirementMargin V (lam / G.maxDeg)) :=
  fun _ _ hadm h => h.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (retirementMargin_le_adaptMargin_equalShares G hadm.productive hlam0.le hlam1) 1))

end ShrinkMargins

end PricedGrammars
