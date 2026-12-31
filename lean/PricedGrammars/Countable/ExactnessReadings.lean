/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Escort
public import PricedGrammars.Countable.GeometricMixture
import PricedGrammars.Countable.CoreShareScaleShortfall
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Countable.SpineLaw
import PricedGrammars.Countable.SpineRootChoice

/-!
# Which readings of a priced law need exactness on countable skeletons

On a productive countable skeleton, at a share profile `sp` under a charge floor, the solved
charge `x = Γ̄_sp` prices a law `P = P_sp` whose own expected charge `y = Γ̄^γ_P` satisfies
`x = y + 𝔥`, `𝔥` the harmonic part. A reading that identifies `x` with an expectation of
accumulated charge under `P` therefore holds exactly at an exact profile, and at every profile it
holds at the read-off of the priced law, `rtr(sp)`, with `y` in the place of `x`. This module
packages that statement, the re-chart reading of the read-off (a rule keeps its shares iff the
law's expected-charge ratios agree with the solved charge's), and the closure of the laws of finite
expected charge under the geometric mixture and the escort.

Without a charge floor, at a positive charge where the least fixed point is a solved charge, the
read-off agrees with the profile exactly where `y = x`; there `x` need not be the mean charge of the
finite derivations, since the priced law need not finish.

## Main results

* `CountableSkeleton.exactnessReadings` — productive, charge floor, share profile: the expected
  charge under `P` plus the harmonic part is `x` at every rule; `x = y` iff `sp` is
  exact; `rtr(sp)` is an exact profile with the same law and least fixed point `y`.
* `CountableSkeleton.readOffPricedLaw_apply_eq_iff` — productive, charge floor, share profile:
  `rtr(sp) = sp` at a rule `R` iff `y(p)/y(R) = x(p)/x(R)` at every production of `R`.
* `CountableSkeleton.rechartReadings` — the re-chart at the profile's own charge is `rtr(sp)`, the
  per-rule criterion above, and agreement at every rule gives `Φ_sp(y) = y` and `x = y`.
* `CountableSkeleton.IsSolvedCharge.rechartReadings` — the same readings with no charge floor and no
  productive skeleton, at a positive charge and a share profile whose least fixed point is a solved
  charge.
* `CountableSkeleton.IsSolvedCharge.tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_lt` — at a
  positive charge and a solved charge of a closed share profile, at a rule where the priced law
  finishes with probability below one, the mean charge of the finite derivations plus the harmonic
  part is strictly below the solved charge.
* `CountableSkeleton.lawsOfFiniteExpectedCharge_closure` — productive: the geometric mixture of two
  strictly positive laws of finite expected charge at an order in `[0, 1]` is one, with
  `Γ̄^γ ≤ (α Γ̄^γ_P + (1 − α) Γ̄^γ_Q)/Z^{(α)}`, `0 < Z^{(α)} ≤ 1`; the escort of one at an order
  `β ≥ 1` is one, with `Γ̄^γ ≤ Γ̄^γ_P/Y_β`, `0 < Y_β ≤ 1`.

## Modeling decisions

* **The law's expected charge** is `CountableSkeleton.expectedCharge γ P`, the potential of
  the charge per node under the mean matrix; under a floor the priced law finishes and this is also
  the series over finite derivations of the mass times the accumulated charge.
* **The re-chart** of a law at a charge is its exact read-off `CountableSkeleton.chartInv`; at the
  profile's own charge and the law `P_sp` it is `CountableSkeleton.readOffPricedLaw γ sp`.
* **The geometric mixture** is `CountableSkeleton.geometricMixtureRows`, the named law of the
  mixture weights (no row is mixed or renormalised on its own); its segment between two laws is
  the segment of the log-weight line through them. **The escort** is
  `CountableSkeleton.escortRows`.

## Scope

* The individual readings of the accumulated-charge clauses (moments, cumulant sources, the
  expected size read as the expected charge) are not restated; each identifies `x` with `y`, which
  is the statement here.
* The exact profiles need not be convex in profile coordinates
  (`PricedGrammars/Witness/CountableExactProfilesConvexityWitness.lean`), and the log-weight
  lines are read only as the segment between two laws (the geometric mixture), not beyond it.

## Tags

countable skeleton, exact profile, harmonic part, read-off of the priced law, re-chart, geometric
mixture, escort, finite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **What needs exactness, packaged.** On a productive skeleton under a charge floor, at a share
profile `sp` with `x = Γ̄_sp` and its law `P = P_sp`: at every rule the expected charge
of a derivation under `P` plus the harmonic part is `x`; the law's expected charge `y` equals `x`
iff `sp` is exact; and the read-off of the priced law `rtr(sp)` is an exact profile with the same
law and least fixed point `y`. -/
theorem exactnessReadings (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) :
    (∀ s, ∑' τ : G.Derivation s, G.derivMass (G.chart γ sp) τ * τ.accumulatedCharge γ +
        G.harmonicPart γ sp (G.chargedLfp γ sp) s = G.chargedLfp γ sp s) ∧
    (G.IsExactProfile γ sp ↔
      G.expectedCharge γ (G.chart γ sp) = G.chargedLfp γ sp) ∧
    G.IsShareProfile (G.readOffPricedLaw γ sp) ∧ G.IsExactProfile γ (G.readOffPricedLaw γ sp) ∧
    G.chart γ (G.readOffPricedLaw γ sp) = G.chart γ sp ∧
    G.chargedLfp γ (G.readOffPricedLaw γ sp) = G.expectedCharge γ (G.chart γ sp) := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl
  have hfin := (safe_pricing_finishing_of_hasChargeFloor hG hsp hfl).2.1
  have hfinish := (safe_pricing_finishing_of_hasChargeFloor hG hsp hfl).2.2.2.2
  refine ⟨fun s => tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_eq
      hsp.isClosedShareProfile hx (congrFun hfinish s),
    hx.isExactAt_iff_expectedCharge_eq hsp.isClosedShareProfile,
    isShareProfile_readOffPricedLaw hG hfl hsp, isExactProfile_readOffPricedLaw hG hfl hsp,
    chart_readOffPricedLaw hG hfl hsp, ?_⟩
  rw [readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) hx.pricedLaw_rows.symm]
  rw [chargedLfp_chartInv hfl (hx.pricedLaw_rows ▸ hfin)]
  rw [hx.pricedLaw_rows]
  rfl

/-- **The re-chart criterion at one rule**: on a productive skeleton under a charge floor, at a
share profile, `rtr(sp)` and `sp` agree at a rule `R` iff at every production of `R` the ratio of
the production charge at the law's expected charge to its expected charge at `R` equals the ratio of
the solved charge through the production to the solved charge at `R`. -/
theorem readOffPricedLaw_apply_eq_iff (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (R : V) :
    G.readOffPricedLaw γ sp R = sp R ↔
      ∀ p, G.prodChargeAtExpected γ (G.chart γ sp) R p /
          G.expectedCharge γ (G.chart γ sp) R =
        G.prodCharge γ (G.chargedLfp γ sp) p / G.chargedLfp γ sp R := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl
  set x := G.chargedLfp γ sp
  have hP : ∀ p, G.chart γ sp R p ≠ 0 ∧ G.chart γ sp R p ≠ ⊤ := fun p => by
    rw [chart_apply, pricingOutput_apply]
    exact ⟨(ENNReal.div_pos (ENNReal.mul_pos (hsp.1 R p).1.ne' (hx.pos R).ne').ne'
      (prodCharge_ne_top γ hx.ne_top p)).ne',
      ENNReal.div_ne_top (ENNReal.mul_ne_top (hsp.1 R p).2 (hx.ne_top R))
        (hx.prodCharge_ne_zero (hsp.1 R p).1.ne')⟩
  have hsp_eq : ∀ p, sp R p = G.chart γ sp R p * (G.prodCharge γ x p / x R) := fun p => by
    rw [← mul_div_assoc, chart_apply, hx.pricingOutput_mul_prodCharge p,
      ENNReal.mul_div_cancel_right (hx.pos R).ne' (hx.ne_top R)]
  rw [readOffPricedLaw_eq_chart, funext_iff]
  refine forall_congr' fun p => ?_
  rw [hsp_eq p]
  dsimp only
  rw [mul_div_assoc]
  exact (ENNReal.mul_right_inj (hP p).1 (hP p).2)

/-- **The re-chart is the read-off of the priced law, packaged.** On a productive skeleton under a
charge floor, at a share profile `sp` with law `P = P_sp`: the re-chart of `P` at the charge `γ`
(its exact read-off) is `rtr(sp)`; `rtr(sp)` and `sp` agree at a rule iff the expected-charge
ratios of the law and of the solved charge agree on its productions; and agreement at every rule
gives `Φ_sp(y) = y` and `x = y`. -/
theorem rechartReadings (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) :
    (∀ hx : G.IsSolvedCharge γ sp (G.chargedLfp γ sp),
      G.chartInv γ hx.pricedLaw = G.readOffPricedLaw γ sp) ∧
    (∀ R, G.readOffPricedLaw γ sp R = sp R ↔
      ∀ p, G.prodChargeAtExpected γ (G.chart γ sp) R p /
          G.expectedCharge γ (G.chart γ sp) R =
        G.prodCharge γ (G.chargedLfp γ sp) p / G.chargedLfp γ sp R) ∧
    ((∀ R, G.readOffPricedLaw γ sp R = sp R) →
      G.chargedPhiAtShares γ sp (G.expectedCharge γ (G.chart γ sp)) =
          G.expectedCharge γ (G.chart γ sp) ∧
        G.expectedCharge γ (G.chart γ sp) = G.chargedLfp γ sp) := by
  refine ⟨fun hx => (readOffPricedLaw_eq_chartInv hx.pricedLaw_rows.symm).symm,
    readOffPricedLaw_apply_eq_iff hG hfl hsp, fun h => ?_⟩
  have heq : G.readOffPricedLaw γ sp = sp := funext h
  have hex : G.IsExactProfile γ sp := (readOffPricedLaw_eq_self_iff hG hfl hsp).mp heq
  have hy := (exactnessReadings hG hfl hsp).2.1.mp hex
  rw [hy]
  exact ⟨chargedPhiAtShares_chargedLfp γ sp, rfl⟩

/-- **The laws of finite expected charge are closed under the geometric mixture and the escort,
packaged.** On a productive skeleton, for two laws `P`, `Q` of finite expected charge and an order
`α ∈ [0, 1]`, the geometric mixture is a law of finite expected charge whose expected charge is at
most `(α Γ̄^γ_P + (1 − α) Γ̄^γ_Q)/Z^{(α)}`, with `0 < Z^{(α)} ≤ 1`; and for an order `β ≥ 1` the
escort of `P` is a law of finite expected charge whose expected charge is at most `Γ̄^γ_P/Y_β`,
with `0 < Y_β ≤ 1`. -/
theorem lawsOfFiniteExpectedCharge_closure (hG : G.Productive) {P Q : G.ProperLaw}
    (hP : P ∈ G.lawsOfFiniteExpectedCharge γ) (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.geometricMixtureRows P.rows Q.rows α) ∧
      (∀ R, G.expectedCharge γ (G.geometricMixtureRows P.rows Q.rows α) R ≤
        (ENNReal.ofReal α * G.expectedCharge γ P.rows R +
          ENNReal.ofReal (1 - α) * G.expectedCharge γ Q.rows R) /
          G.twoLawPoweredSum P.rows Q.rows α R) ∧
      ∀ R, 0 < G.twoLawPoweredSum P.rows Q.rows α R ∧ G.twoLawPoweredSum P.rows Q.rows α R ≤ 1) ∧
    ∀ β : ℝ, 1 ≤ β →
      (∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.escortRows P.rows β) ∧
      (∀ R, G.expectedCharge γ (G.escortRows P.rows β) R ≤
        G.expectedCharge γ P.rows R / G.poweredSum P.rows β R) ∧
      ∀ R, 0 < G.poweredSum P.rows β R ∧ G.poweredSum P.rows β R ≤ 1 :=
  ⟨fun _ hα0 hα1 => ⟨exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows γ hG hP hQ hα0 hα1,
      fun R => expectedCharge_geometricMixtureRows_le γ hP.1 hQ.1 hG hα0 hα1 R,
      fun R => ⟨twoLawPoweredSum_pos hP.1 hQ.1 _ (hG R), twoLawPoweredSum_le_one P Q hα0 hα1 R⟩⟩,
    fun _ hβ => ⟨exists_mem_lawsOfFiniteExpectedCharge_escortRows γ hG hP hβ,
      fun R => expectedCharge_escortRows_le γ hP.1 hG hβ R,
      fun R => ⟨poweredSum_pos hP.1 _ (hG R), poweredSum_le_one P hβ R⟩⟩⟩

end CountableSkeleton

end PricedGrammars

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **The read-off of the priced law without a charge floor.** At a positive charge and a share
profile `sp` whose least fixed point `x` is a solved charge, with `y` the expected charge of the
priced law: the read-off of the priced law is the exact read-off of that law; it agrees with `sp`
at a rule `R` iff at every production of `R` the ratio of the production charge at `y` to `y(R)`
equals the ratio of the production charge at `x` to `x(R)`; and agreement at every rule makes `y` a
fixed point of the charged operator, equal to `x`. No productive skeleton is asked. -/
theorem IsSolvedCharge.rechartReadings (hγ : G.IsPositiveCharge γ) (hsp : G.IsShareProfile sp)
    (hx : G.IsSolvedCharge γ sp (G.chargedLfp γ sp)) :
    G.chartInv γ hx.pricedLaw = G.readOffPricedLaw γ sp ∧
    (∀ R, G.readOffPricedLaw γ sp R = sp R ↔
      ∀ p, G.prodChargeAtExpected γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R p /
          G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R =
        G.prodCharge γ (G.chargedLfp γ sp) p / G.chargedLfp γ sp R) ∧
    ((∀ R, G.readOffPricedLaw γ sp R = sp R) →
      G.chargedPhiAtShares γ sp
          (G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) =
          G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) ∧
        G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) = G.chargedLfp γ sp) := by
  set x := G.chargedLfp γ sp with hxdef
  set y := G.expectedCharge γ (G.pricingOutput γ sp x) with hydef
  have hy : ∀ R, 0 < y R ∧ y R ≠ ⊤ := hx.expectedCharge_pos_ne_top hγ hsp.isClosedShareProfile
  have hP : ∀ R p, G.pricingOutput γ sp x R p ≠ 0 ∧ G.pricingOutput γ sp x R p ≠ ⊤ := fun R p => by
    rw [pricingOutput_apply]
    exact ⟨(ENNReal.div_pos (ENNReal.mul_pos (hsp.1 R p).1.ne' (hx.pos R).ne').ne'
      (prodCharge_ne_top γ hx.ne_top p)).ne',
      ENNReal.div_ne_top (ENNReal.mul_ne_top (hsp.1 R p).2 (hx.ne_top R))
        (hx.prodCharge_ne_zero (hsp.1 R p).1.ne')⟩
  have hsp_eq : ∀ R p, sp R p = G.pricingOutput γ sp x R p * (G.prodCharge γ x p / x R) :=
    fun R p => by
      rw [← mul_div_assoc, hx.pricingOutput_mul_prodCharge p,
        ENNReal.mul_div_cancel_right (hx.pos R).ne' (hx.ne_top R)]
  have hro : ∀ R p, G.readOffPricedLaw γ sp R p =
      G.pricingOutput γ sp x R p * (G.prodChargeAtExpected γ (G.pricingOutput γ sp x) R p / y R) :=
    fun R p => mul_div_assoc _ _ _
  refine ⟨(readOffPricedLaw_eq_chartInv hx.pricedLaw_rows.symm).symm, fun R => ?_, fun h => ?_⟩
  · rw [funext_iff]
    refine forall_congr' fun p => ?_
    rw [hro, hsp_eq R p]
    exact ENNReal.mul_right_inj (hP R p).1 (hP R p).2
  · have hfix : G.chargedPhiAtShares γ sp y = y := by
      funext R
      have hterm : ∀ p, sp R p / G.prodCharge γ y p = G.pricingOutput γ sp x R p / y R :=
          fun p => by
        have h1 := congrFun (h R) p
        have hc0 : G.prodCharge γ y p ≠ 0 :=
          (lt_of_lt_of_le (ENNReal.coe_pos.mpr (hγ R p)) (le_prodCharge γ y p)).ne'
        have hct : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ (fun S => (hy S).2) p
        rw [← h1, hro R p, prodChargeAtExpected, ← hydef, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, mul_assoc, mul_right_comm _ _ (G.prodCharge γ y p)⁻¹,
          ENNReal.mul_inv_cancel hc0 hct, one_mul]
      rw [chargedPhiAtShares_apply]
      simp only [hterm, div_eq_mul_inv]
      have hrow : ∑' p, G.pricingOutput γ sp x R p = 1 := by
        rw [← hx.pricedLaw_rows]
        exact hx.pricedLaw.tsum_rows R
      rw [ENNReal.tsum_mul_right, hrow, one_mul, inv_inv]
    refine ⟨hfix, le_antisymm ?_ (chargedLfp_le_of_isSupersolution hfix.le)⟩
    have hsplit :=
      CountableSkeleton.expectedCharge_add_harmonicPart hγ hsp.isClosedShareProfile hx.ne_top
    calc y ≤ y + G.harmonicPart γ sp x := le_self_add
      _ = x := hsplit

/-- **Where the priced law does not finish, the finite derivations fall short of the split**: at a
positive charge, a closed share profile and a solved charge `x`, at a rule whose tree under the
priced law is finite with probability below one, the sum over the finite derivations of mass times
accumulated charge plus the harmonic part is strictly less than `x`. -/
theorem IsSolvedCharge.tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_lt
    (hγ : G.IsPositiveCharge γ) (hsp : G.IsClosedShareProfile sp) {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : G.extinctionVector (G.pricingOutput γ sp x) s < 1) :
    ∑' τ : G.Derivation s, G.derivMass (G.pricingOutput γ sp x) τ * τ.accumulatedCharge γ +
      G.harmonicPart γ sp x s < x s := by
  have hsplit := congrFun (CountableSkeleton.expectedCharge_add_harmonicPart hγ hsp hx.ne_top) s
  rw [Pi.add_apply] at hsplit
  have hh : G.harmonicPart γ sp x s ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top s) (hsplit ▸ le_add_self)
  have h := tsum_derivMass_mul_accumulatedCharge_lt hγ hx.pricedLaw (R := s)
    (by rw [hx.pricedLaw_rows]; exact (hx.expectedCharge_pos_ne_top hγ hsp s).2)
    (by rw [hx.pricedLaw_rows]; exact hs)
  rw [hx.pricedLaw_rows] at h
  calc _ < _ := ENNReal.add_lt_add_right hh h
    _ = x s := hsplit

end CountableSkeleton

end PricedGrammars
