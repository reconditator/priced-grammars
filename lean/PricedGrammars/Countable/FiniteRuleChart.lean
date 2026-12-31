/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.WidenedChart

/-!
# The chart with finitely many rules and countably many productions at each rule

On a countable skeleton with finitely many rules (each rule may have countably many productions), at
a charge positive on every production, a law has finite expected charge exactly when its mean matrix
has finite entries, its spectral radius is below one and its charge per node is finite. Under a
per-rule charge floor on a productive skeleton, the chart `sp ↦ P_sp` is then a bijection from all
the share profiles onto the proper strictly positive laws with these three properties, inverted by
the exact read-off; every profile is exact, and every fibre of the widened chart is `{0}`. With a
positive charge and no floor, the exact read-off of such a law has exactly one solved charge, the
law's expected charge, and two profiles that price one law at solved charges are equal.

## Main results

Throughout: finitely many rules (`[Finite V]`, or `[Fintype V]` with `[DecidableEq V]` where the
spectral radius `Matrix.realRadius` is read).
* `CountableSkeleton.hasFiniteExpectedCharge_iff_of_finite`,
  `CountableSkeleton.lawsOfFiniteExpectedCharge_eq_of_finite` — at a charge positive on every
  production: finite expected charge iff `M_Q` has finite entries, `ρ(M_Q) < 1` and `d^γ_Q < ∞`.
* `CountableSkeleton.bijOn_chart_of_finite` — productive, a per-rule charge floor: the chart is a
  bijection from the share profiles onto the proper strictly positive laws with `M_Q` finite,
  `ρ(M_Q) < 1` and `d^γ_Q` finite;
  `CountableSkeleton.bijOn_chart_lawsOfFiniteExpectedCharge_of_finite` — the same onto `Lfc_γ`.
* `CountableSkeleton.chart_chartInv_of_finite`,
  `CountableSkeleton.chartInv_eq_of_chart_eq_of_finite`,
  `CountableSkeleton.readOffPricedLaw_eq_self_of_finite` — a per-rule charge floor: at a law of
  finite expected charge the chart at its exact read-off is the law; with a productive skeleton as
  well, the exact read-off inverts the chart on every profile.
* `CountableSkeleton.isSolvedCharge_chartInv_iff_of_finite` — at a positive charge and no floor,
  for a law of finite expected charge: the solved charges of its exact read-off are exactly
  `Γ̄^γ_Q`.
* `CountableSkeleton.IsSolvedCharge.eq_of_pricingOutput_eq_of_finite` — at a positive charge and no
  floor: two closed profiles with solved charges and one output are equal.
* `CountableSkeleton.eq_zero_of_isHarmonic_meanMatrix_of_finite` — at a positive charge, for a law
  of finite expected charge, every finite nonnegative `M_Q`-harmonic function is zero.

## Modeling decisions

* **The spectral radius** of `M_Q` is `Matrix.realRadius` of `NonnegKernel.toMatrix M_Q`, which
  reads each entry through `ENNReal.toReal`; an infinite entry reads as `0`, so the finiteness of
  the entries is a separate clause of every statement.
* **Per-rule floor.** A per-rule charge floor gives (RF) at every share profile and at the exact
  read-off (share scale one); this is all the chart needs beyond a positive charge and a productive
  skeleton.

## Scope

* The share-scale charts, the spectral radius as the least share scale per component and the
  Collatz–Wielandt bounds read off unnormalised shares of share scale other than one are not stated
  here. The witnesses that the two finiteness clauses are needed, that the region depends on the
  charge, that the least fixed point can vanish without (RF), and the one-rule skeleton with
  countably many productions and exactly one profile, are in
  `PricedGrammars/Witness/CountableChartWitness.lean`.

## Tags

countable skeleton, finitely many rules, countably many productions at each rule, chart, spectral
radius, exact profile, finite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### Finite expected charge with finitely many rules -/

/-- **Finite expected charge with finitely many rules**: at a charge positive on every production,
a law has finite expected charge iff its mean matrix has finite entries, its spectral radius is
below one and its charge per node is finite. -/
theorem hasFiniteExpectedCharge_iff_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) :
    G.HasFiniteExpectedCharge γ Q.rows ↔
      (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 ∧
          ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤ := by
  constructor
  · intro hQ
    have hx := isSolvedCharge_chartInv hγ hQ
    have hms : ∀ R, G.shareScale (G.chartInv γ Q) R ≤ 1 := fun R =>
      (isClosedShareProfile_chartInv hγ hQ R).le
    have hP : G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) = Q.rows :=
      pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hQ
    refine ⟨fun R S => ?_, ?_, chargePerNode_ne_top_of_hasFiniteExpectedCharge hQ⟩
    · rw [← hP]
      exact hx.meanMatrix_ne_top_of_shareScale_le_one hms R S
    · rw [← hP]
      exact hx.realRadius_lt_one hγ hms
  · rintro ⟨hM, hρ, hd⟩ R
    have hg := (NonnegKernel.realRadius_toMatrix_lt_one_iff hM).mp hρ
    rw [expectedCharge, ← NonnegKernel.green_smul, NonnegKernel.smul_apply, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (hg R S) (hd S)

/-- **`Lfc_γ` with finitely many rules**: at a charge positive on every production, the proper
strictly positive laws of finite expected charge are those with finite mean matrix, spectral radius
below one and finite charge per node. -/
theorem lawsOfFiniteExpectedCharge_eq_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) :
    G.lawsOfFiniteExpectedCharge γ =
      {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 ∧
          ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤} := by
  ext Q
  exact and_congr_right fun _ => hasFiniteExpectedCharge_iff_of_finite hγ Q

/-- **No harmonic part with finitely many rules**: at a charge positive on every production, for a
law of finite expected charge, every finite nonnegative harmonic function of its mean matrix is
zero. -/
theorem eq_zero_of_isHarmonic_meanMatrix_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows) {h : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic h) (hfin : ∀ R, h R ≠ ⊤) : h = 0 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hM, hρ, -⟩ := (hasFiniteExpectedCharge_iff_of_finite hγ Q).mp hQ
  exact NonnegKernel.eq_zero_of_isHarmonic_of_realRadius_lt_one hM hρ hh hfin

/-! ### The chart under a per-rule charge floor -/

/-- **Pricing after read-off is the identity**: finitely many rules, a per-rule charge floor; for a
law of finite expected charge, the chart at its exact read-off is the law. -/
theorem chart_chartInv_of_finite [Finite V] (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) : G.chart γ (G.chartInv γ Q) = Q.rows := by
  have hγ := hfl.isPositiveCharge
  have hcl := isClosedShareProfile_chartInv hγ hQ
  exact pricingOutput_chargedLfp_chartInv_of_finite hγ hQ
    (hfl.hasPositiveRuleFloor fun R => by rw [hcl R]; exact ENNReal.one_ne_top)

/-- **Every profile is its own read-off of the priced law**: finitely many rules, productive, a
per-rule charge floor. -/
theorem readOffPricedLaw_eq_self_of_finite [Finite V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) (hm : G.IsShareProfile m) : G.readOffPricedLaw γ m = m := by
  have hγ := hfl.isPositiveCharge
  have hrf := hfl.hasPositiveRuleFloor_of_isShareProfile hm
  exact readOffPricedLaw_eq_self_of_isExactProfile hγ
    (isSolvedCharge_chargedLfp hG hm.1 hrf) hm.isClosedShareProfile
    (isExactProfile_of_finite_of_isPositiveCharge hγ hm.1 fun R => (hm.2 R).le)

/-- **The exact read-off inverts the chart**: finitely many rules, productive, a per-rule charge
floor; the exact read-off of the law priced by a profile is the profile. -/
theorem chartInv_eq_of_chart_eq_of_finite [Finite V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) (hm : G.IsShareProfile m) {Q : G.ProperLaw}
    (hQ : G.chart γ m = Q.rows) : G.chartInv γ Q = m := by
  rw [← readOffPricedLaw_eq_chartInv hQ]
  exact readOffPricedLaw_eq_self_of_finite hG hfl hm

/-- **The chart onto `Lfc_γ` with finitely many rules**: productive, a per-rule charge floor; the
chart is a bijection from all the share profiles onto `Lfc_γ`. -/
theorem bijOn_chart_lawsOfFiniteExpectedCharge_of_finite [Finite V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareProfile m}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ) := by
  have hγ := hfl.isPositiveCharge
  refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ h => ?_, fun P hP => ?_⟩
  · have hx := isSolvedCharge_chargedLfp hG (hm : G.IsShareProfile m).1
      (hfl.hasPositiveRuleFloor_of_isShareProfile hm)
    exact ⟨hx.pricedLaw, hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1
      fun R => (hm.2 R).le, rfl⟩
  · rw [← readOffPricedLaw_eq_self_of_finite hG hfl hm₁,
      ← readOffPricedLaw_eq_self_of_finite hG hfl hm₂]
    exact readOffPricedLaw_congr h
  · obtain ⟨Q, hQ, rfl⟩ := hP
    exact ⟨G.chartInv γ Q, isShareProfile_chartInv hγ hQ.1 hQ.2, chart_chartInv_of_finite hfl hQ.2⟩

/-- **The chart with finitely many rules and countably many productions at each rule**: productive,
a per-rule charge floor; the chart is a bijection from the share profiles onto the proper strictly
positive laws whose mean matrix has finite entries and spectral radius below one and whose charge
per node is finite. -/
theorem bijOn_chart_of_finite [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareProfile m}
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 ∧
          ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤}) := by
  rw [← lawsOfFiniteExpectedCharge_eq_of_finite hfl.isPositiveCharge]
  exact bijOn_chart_lawsOfFiniteExpectedCharge_of_finite hG hfl

/-! ### At a positive charge, without a floor -/

/-- **The exact read-off has exactly one solved charge**: finitely many rules, a charge positive on
every production and no floor; for a law of finite expected charge, the solved charges of its exact
read-off are exactly `Γ̄^γ_Q`. -/
theorem isSolvedCharge_chartInv_iff_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows) {y : V → ℝ≥0∞} :
    G.IsSolvedCharge γ (G.chartInv γ Q) y ↔ y = G.expectedCharge γ Q.rows := by
  refine ⟨fun hy => hy.eq_of_finite (isSolvedCharge_chartInv hγ hQ) hγ
    fun R => (isClosedShareProfile_chartInv hγ hQ R).le, ?_⟩
  rintro rfl
  exact isSolvedCharge_chartInv hγ hQ

/-- **Two profiles with one output are equal**: finitely many rules, a charge positive on every
production and no floor; two closed profiles with solved charges at which their pricing outputs
agree are equal. -/
theorem IsSolvedCharge.eq_of_pricingOutput_eq_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    {m₁ m₂ : ∀ R, G.Production R → ℝ≥0∞} {x₁ x₂ : V → ℝ≥0∞} (hm₁ : G.IsClosedShareProfile m₁)
    (hm₂ : G.IsClosedShareProfile m₂) (hx₁ : G.IsSolvedCharge γ m₁ x₁)
    (hx₂ : G.IsSolvedCharge γ m₂ x₂) (h : G.pricingOutput γ m₁ x₁ = G.pricingOutput γ m₂ x₂) :
    m₁ = m₂ := by
  have hxx : x₁ = x₂ := by
    rw [← hx₁.expectedCharge_pricingOutput_of_finite hγ hm₁,
      ← hx₂.expectedCharge_pricingOutput_of_finite hγ hm₂, h]
  subst hxx
  exact hx₁.eq_of_pricingOutput_eq hγ hx₂ h

end CountableSkeleton

end PricedGrammars

end
