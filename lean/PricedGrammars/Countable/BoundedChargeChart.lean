/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.Chart
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The chart on the bounded-charge profiles

On a productive countable skeleton with a charge floor, the bounded-charge profiles `𝔗_γ` (share
profiles whose least fixed point is bounded over the rules) are exact, so the chart `sp ↦ P_sp` is
injective on them; their outputs are exactly the strictly positive laws whose expected charge
`Γ̄^γ_Q` is bounded over the rules. With charges also bounded above, a proper law has bounded
expected charge exactly when its mean matrix is a bounded operator on bounded vectors
(`‖M_Q‖_∞ < ∞`) whose `ℓ∞` spectral radius is below one. The boundedness of `M_Q` cannot be dropped:
a two-rule witness (`PricedGrammars/Witness/CountableBoundedChargeChartWitness.lean`) has
`ρ_∞(M_Q) = 0` and an infinite expected charge, because one mean entry is infinite and `M_Q^2 = 0`.

## Main results

* `CountableSkeleton.linftyNorm_meanMatrix_ne_top_of_iSup_ne_top`,
  `CountableSkeleton.linftySpectralRadius_meanMatrix_lt_one_of_iSup_ne_top` — a charge floor: a
  proper law with bounded expected charge has a bounded mean matrix of `ℓ∞` spectral radius below
  one.
* `CountableSkeleton.iSup_expectedCharge_ne_top_of_linftySpectralRadius_lt_one` — bounded
  charges: a proper law whose mean matrix is bounded with `ℓ∞` spectral radius below one has
  bounded expected charge.
* `CountableSkeleton.iSup_expectedCharge_ne_top_iff` — charges in `[γ_min, γ_max]`: the two
  conditions are equivalent.
* `CountableSkeleton.bijOn_chart_boundedChargeProfiles_iSup` — productive, a charge floor: the
  chart is a bijection from `𝔗_γ` onto the strictly positive laws with bounded expected charge.
* `CountableSkeleton.bijOn_chart_boundedChargeProfiles` — productive, charges in
  `[γ_min, γ_max]`: the chart is a bijection from `𝔗_γ` onto the strictly positive laws with
  `‖M_Q‖_∞ < ∞` and `ρ_∞(M_Q) < 1`.
* `CountableSkeleton.existsUnique_mem_boundedChargeProfiles_chart_eq`,
  `CountableSkeleton.existsUnique_isExactProfile_chart_eq` — productive, a charge floor: a strictly
  positive law with bounded expected charge is priced by exactly one bounded-charge profile, and a
  law of `Lfc_γ` by exactly one exact profile.

## Modeling decisions

* **Bounded charges.** A charge floor is `CountableSkeleton.HasChargeFloor` (`γ_min > 0`); a bound
  above is `CountableSkeleton.IsBoundedCharge` (`γ_max < ∞`); "charges in `[γ_min, γ_max]`" is both.
* **Bounded expected charge** is `⨆ R, Γ̄^γ_Q(R) ≠ ⊤`. The rates are those of
  `NonnegKernel.linftyNorm` (`sup_R Σ_S M(R,S)`) and `NonnegKernel.linftySpectralRadius`
  (`inf_n ‖M^{n+1}‖_∞^{1/(n+1)}`), read in `[0, ∞]`; the latter is a spectral radius on bounded
  vectors only where `‖M‖_∞ < ∞`, which is why that clause is stated.
* **The image** is written through rows, `ProperLaw.rows '' {Q | …}`, as for the chart on the exact
  profiles.

## Scope

* `ρ_∞(M_Q) < 1` alone does not give bounded expected charge: the mean matrix must be bounded
  (witness above). The bounded-charge profiles may be empty
  (`CountableSkeleton.BoundaryWalkWitness.boundedChargeProfiles_eq_empty`); nothing here assumes
  them nonempty.
* With charges not bounded above, bounded expected charge still gives `‖M_Q‖_∞ < ∞` and
  `ρ_∞(M_Q) < 1` under a floor; the converse is not claimed.

## Tags

countable skeleton, chart, bounded-charge profile, bounded expected charge, `ℓ∞` spectral radius,
Neumann series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*}

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### Bounded expected charge -/

/-- At a charge floor, a proper law of bounded expected charge lowers it by a factor below one:
`M_Q Γ̄ ≤ (1 − γ_min/sup Γ̄)·Γ̄`. -/
theorem meanMatrix_smul_expectedCharge_le (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hX : ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    G.meanMatrix Q.rows • G.expectedCharge γ Q.rows ≤
      (1 - G.leastCharge γ / ⨆ R, G.expectedCharge γ Q.rows R) •
        G.expectedCharge γ Q.rows := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hQ : G.HasFiniteExpectedCharge γ Q.rows := fun R =>
    ne_top_of_le_ne_top hX (le_iSup (fun R => G.expectedCharge γ Q.rows R) R)
  have hx := isSolvedCharge_chartInv hγ hQ
  have hP : G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) = Q.rows :=
    pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hQ
  have h := meanMatrix_smul_le_of_isSolvedCharge hx
    (fun R => (isClosedShareProfile_chartInv hγ hQ R).le) hX
  rwa [hP] at h

/-- At every charge, the expected charge of a proper law is at least the least charge. -/
theorem leastCharge_le_expectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (R : V) : G.leastCharge γ ≤ G.expectedCharge γ Q.rows R := by
  rw [expectedCharge_eq, Pi.add_apply]
  exact (ProperLaw.leastCharge_le_chargePerNode γ Q R).trans le_self_add

/-- **Bounded expected charge gives a bounded mean matrix**: at a charge floor, `‖M_Q‖_∞ < ∞`. -/
theorem linftyNorm_meanMatrix_ne_top_of_iSup_ne_top (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} (hX : ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    (G.meanMatrix Q.rows).linftyNorm ≠ ⊤ := by
  have hc := (hasChargeFloor_iff_leastCharge_pos γ).mp hfl
  set X := ⨆ R, G.expectedCharge γ Q.rows R
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top hX hc.ne') (iSup_le fun R => ?_)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inr hX), ← ENNReal.tsum_mul_right]
  have hE := expectedCharge_eq γ Q.rows
  calc ∑' S, G.meanMatrix Q.rows R S * G.leastCharge γ
      ≤ ∑' S, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S :=
        ENNReal.tsum_le_tsum fun S => by
          gcongr
          exact leastCharge_le_expectedCharge γ Q S
    _ = (G.meanMatrix Q.rows • G.expectedCharge γ Q.rows) R := rfl
    _ ≤ G.expectedCharge γ Q.rows R := by
        conv_rhs => rw [hE]
        exact le_add_self
    _ ≤ X := le_iSup (fun R => G.expectedCharge γ Q.rows R) R

/-- **Bounded expected charge gives `ρ_∞ < 1`**: at a charge floor, the `ℓ∞` spectral radius of the
mean matrix is below one. -/
theorem linftySpectralRadius_meanMatrix_lt_one_of_iSup_ne_top (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} (hX : ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    (G.meanMatrix Q.rows).linftySpectralRadius < 1 := by
  have hc := (hasChargeFloor_iff_leastCharge_pos γ).mp hfl
  exact (NonnegKernel.linftySpectralRadius_le_of_smul_le
    (meanMatrix_smul_expectedCharge_le hfl hX) (leastCharge_le_expectedCharge γ Q)
    (fun R => le_iSup (fun R => G.expectedCharge γ Q.rows R) R) hc.ne' hX).trans_lt
    (one_sub_leastCharge_div_lt_one hfl hX)

/-- **A bounded mean matrix of `ℓ∞` spectral radius below one gives bounded expected charge**, at a
charge bounded above (no floor needed). -/
theorem iSup_expectedCharge_ne_top_of_linftySpectralRadius_lt_one
    (hb : G.IsBoundedCharge γ) {Q : G.ProperLaw} (hK : (G.meanMatrix Q.rows).linftyNorm ≠ ⊤)
    (hρ : (G.meanMatrix Q.rows).linftySpectralRadius < 1) :
    ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤ := by
  obtain ⟨C, hC, hpot⟩ := NonnegKernel.potential_le_mul_iSup hK hρ
  obtain ⟨c, hc⟩ := hb
  have hd : ⨆ R, G.chargePerNode γ Q.rows R ≤ c := iSup_le fun R => by
    calc G.chargePerNode γ Q.rows R = ∑' p, Q.rows R p * γ R p := rfl
      _ ≤ ∑' p, Q.rows R p * c := ENNReal.tsum_le_tsum fun p => by
          gcongr
          exact hc R p
      _ = c := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.coe_ne_top (r := c)))
    (iSup_le fun R => ?_)
  exact (hpot _ R).trans (by gcongr)

/-- **Bounded expected charge, at charges in `[γ_min, γ_max]`**: a proper law has bounded expected
charge iff its mean matrix is bounded with `ℓ∞` spectral radius below one. -/
theorem iSup_expectedCharge_ne_top_iff (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (Q : G.ProperLaw) :
    ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤ ↔
      (G.meanMatrix Q.rows).linftyNorm ≠ ⊤ ∧ (G.meanMatrix Q.rows).linftySpectralRadius < 1 :=
  ⟨fun hX => ⟨linftyNorm_meanMatrix_ne_top_of_iSup_ne_top hfl hX,
    linftySpectralRadius_meanMatrix_lt_one_of_iSup_ne_top hfl hX⟩,
    fun h => iSup_expectedCharge_ne_top_of_linftySpectralRadius_lt_one hb h.1 h.2⟩

/-! ### The chart on the bounded-charge profiles -/

/-- **The chart on `𝔗_γ`**: on a productive skeleton with a charge floor, the chart is a bijection
from the bounded-charge profiles onto the strictly positive laws with bounded expected charge. -/
theorem bijOn_chart_boundedChargeProfiles_iSup (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    Set.BijOn (G.chart γ) (G.boundedChargeProfiles γ)
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤}) := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hex : ∀ m ∈ G.boundedChargeProfiles γ, G.IsShareProfile m ∧ G.IsExactProfile γ m :=
    fun m hm => ⟨hm.1, harmonicPart_eq_zero_of_mem_boundedChargeProfiles hfl hm⟩
  refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ h => (bijOn_chart hG hfl).injOn (hex m₁ hm₁)
    (hex m₂ hm₂) h, fun P hP => ?_⟩
  · have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm.1 hfl
    have he : G.expectedCharge γ (G.chart γ m) = G.chargedLfp γ m :=
      (hx.isExactAt_iff_expectedCharge_eq hm.1.isClosedShareProfile).mp (hex m hm).2
    refine ⟨hx.pricedLaw, ⟨hx.isPositiveLaw_pricedLaw hm.1.1, ?_⟩, rfl⟩
    rw [hx.pricedLaw_rows]
    change ⨆ R, G.expectedCharge γ (G.chart γ m) R ≠ ⊤
    rw [he]
    exact hm.2.ne
  · obtain ⟨Q, ⟨hQ, hX⟩, rfl⟩ := hP
    have hfin : G.HasFiniteExpectedCharge γ Q.rows := fun R =>
      ne_top_of_le_ne_top hX (le_iSup (fun R => G.expectedCharge γ Q.rows R) R)
    refine ⟨G.chartInv γ Q, ⟨isShareProfile_chartInv hγ hQ hfin, ?_⟩, chart_chartInv hfl hfin⟩
    rw [chargedLfp_chartInv hfl hfin]
    exact lt_top_iff_ne_top.mpr hX

/-- **The chart on `𝔗_γ`, by rates**: on a productive skeleton with charges in `[γ_min, γ_max]`,
the chart is a bijection from the bounded-charge profiles onto the strictly positive laws whose
mean matrix is bounded with `ℓ∞` spectral radius below one. -/
theorem bijOn_chart_boundedChargeProfiles (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hb : G.IsBoundedCharge γ) :
    Set.BijOn (G.chart γ) (G.boundedChargeProfiles γ)
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).linftyNorm ≠ ⊤ ∧
        (G.meanMatrix Q.rows).linftySpectralRadius < 1}) := by
  have h : {Q : G.ProperLaw | IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).linftyNorm ≠ ⊤ ∧
      (G.meanMatrix Q.rows).linftySpectralRadius < 1} =
      {Q | IsPositiveLaw Q ∧ ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤} := by
    ext Q
    exact and_congr_right fun _ => (iSup_expectedCharge_ne_top_iff hfl hb Q).symm
  rw [h]
  exact bijOn_chart_boundedChargeProfiles_iSup hG hfl

/-- **Exactly one bounded-charge profile**: on a productive skeleton with a charge floor, a
strictly positive law with bounded expected charge is the output of exactly one bounded-charge
profile. -/
theorem existsUnique_mem_boundedChargeProfiles_chart_eq (hG : G.Productive)
    (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hX : ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    ∃! m, m ∈ G.boundedChargeProfiles γ ∧ G.chart γ m = Q.rows := by
  have hb := bijOn_chart_boundedChargeProfiles_iSup hG hfl
  obtain ⟨m, hm, hc⟩ := hb.surjOn ⟨Q, ⟨hQ, hX⟩, rfl⟩
  exact ⟨m, ⟨hm, hc⟩, fun m' ⟨hm', hc'⟩ => hb.injOn hm' hm (hc'.trans hc.symm)⟩

/-- **Exactly one exact profile**: on a productive skeleton with a charge floor, a law of `Lfc_γ`
is the output of exactly one exact profile. -/
theorem existsUnique_isExactProfile_chart_eq (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) :
    ∃! m, (G.IsShareProfile m ∧ G.IsExactProfile γ m) ∧ G.chart γ m = Q.rows := by
  have hb := bijOn_chart hG hfl
  obtain ⟨m, hm, hc⟩ := hb.surjOn ⟨Q, hQ, rfl⟩
  exact ⟨m, ⟨hm, hc⟩, fun m' ⟨hm', hc'⟩ => hb.injOn hm' hm (hc'.trans hc.symm)⟩

end CountableSkeleton

end PricedGrammars

end
