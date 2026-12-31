/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ParkCertificates
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The chart on countable skeletons

On a countable skeleton, the *chart* sends a share profile `sp` to its pricing output
`P_sp = P_{Γ̄_sp}` at the least fixed point `Γ̄_sp` of its charged operator. Under a charge floor on
a productive skeleton, every profile prices a proper, strictly positive law of finite expected
charge, and this module reads the chart against the set `Lfc_γ` of those laws:

* the exact read-off `sp^{Γ̄^γ_Q}` of a law `Q ∈ Lfc_γ` is a share profile whose least fixed point
  is `Γ̄^γ_Q` and whose pricing output is `Q` (pricing after read-off is the identity);
* the image of the chart is exactly `Lfc_γ`;
* on the exact profiles (harmonic part zero) the chart is a bijection onto `Lfc_γ`, inverted by
  the exact read-off; the read-off of the priced law `rtr` maps every profile onto the exact ones,
  is idempotent, and fixes exactly the exact profiles;
* comparable charges have the same `Lfc_γ`;
* canonicity: at an exact profile, the contributions `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` of its output are
  its shares, and no other law of `Lfc_γ` has these contributions.

## Main definitions

* `CountableSkeleton.chart` — the chart `sp ↦ P_sp`, the pricing output at the least fixed point.

## Main results

* `CountableSkeleton.chargedLfp_chartInv`, `CountableSkeleton.chart_chartInv` — under a
  charge floor, for `Q ∈ Lfc_γ`: the least fixed point at the exact read-off is `Γ̄^γ_Q`, and the
  chart at the exact read-off is `Q`. That the exact read-off is a share profile is
  `CountableSkeleton.isShareProfile_chartInv`.
* `CountableSkeleton.isExactProfile_chartInv` — under a charge floor, the exact read-off of a law
  of finite expected charge is an exact profile; `CountableSkeleton.isSolvedCharge_chartInv`,
  `CountableSkeleton.isClosedShareProfile_chartInv` — at a positive charge, `Γ̄^γ_Q` is a solved
  charge of the exact read-off, whose share scale is one.
* `CountableSkeleton.image_chart` — productive, a charge floor: the image of the profiles is
  `Lfc_γ`.
* `CountableSkeleton.bijOn_chart` — productive, a charge floor: the chart is a bijection from the
  exact profiles onto `Lfc_γ`; `CountableSkeleton.chartInv_eq_of_isExactProfile` — it is inverted
  by the exact read-off.
* `CountableSkeleton.readOffPricedLaw_eq_self_iff`,
  `CountableSkeleton.isShareProfile_readOffPricedLaw`,
  `CountableSkeleton.isExactProfile_readOffPricedLaw`,
  `CountableSkeleton.chart_readOffPricedLaw`,
  `CountableSkeleton.readOffPricedLaw_readOffPricedLaw`,
  `CountableSkeleton.image_readOffPricedLaw` — productive, a charge floor: `rtr(sp) = sp` iff `sp`
  is exact; `rtr` maps every profile onto the exact profiles, keeps the output, and
  `rtr ∘ rtr = rtr`.
* `CountableSkeleton.lawsOfFiniteExpectedCharge_eq_of_le_of_le` — comparable charges
  `c₁γ ≤ γ′ ≤ c₂γ` (`c₁ > 0`) have the same `Lfc`; no floor and no productivity.
* `CountableSkeleton.chartInv_eq_iff_chart_eq` — canonicity: productive, a charge floor; at an exact
  profile `sp`, a law `Q ∈ Lfc_γ` has contributions `sp` iff `Q = P_sp`;
  `CountableSkeleton.readOffPricedLaw_eq_chartInv` — at every profile whose output is a law the
  contributions of `P_sp` are `rtr(sp)`.
* `CountableSkeleton.hasFiniteExpectedSize_of_chart_eq` — under a charge floor, at shares of
  share scale at most one at every rule, a law that is the chart has finite expected size.
* `CountableSkeleton.exists_hasChargeFloor_chart_eq_iff` — for a strictly positive law: it is the
  chart of some share profile at some charge with a charge floor iff it has finite expected size;
  such a law finishes from every rule.

## Modeling decisions

* **The chart is a row function.** `chart γ m` is `pricingOutput γ m (chargedLfp γ m)`,
  defined at all shares (a law where the least fixed point is a solved charge). A law of `Lfc_γ`
  enters the image through its rows `ProperLaw.rows`, which determine it.
* **The exact read-off** is `CountableSkeleton.chartInv`, the family of `Q` at `Γ̄^γ_Q`; the
  read-off of the priced law `rtr` is the total `CountableSkeleton.readOffPricedLaw`, which reads
  `chart γ m` only.
* **Hypotheses are those each result uses.** The charge floor enters through the uniqueness of the
  solved charge at share scale at most one (the least fixed point of the exact read-off is
  `Γ̄^γ_Q`); productivity enters through the existence of the solved charge of every profile.
  Results that need neither carry neither.
* **Outputs at some floored charge.** In `exists_hasChargeFloor_chart_eq_iff` the reverse
  direction takes the unit charge (floor one), whose expected charge is the expected size, and its
  exact read-off; strict positivity of the law is used only there. No finiteness of the rows, no
  irreducibility and no productivity is used: a proper output forces the least fixed point to be
  a solved charge (`CountableSkeleton.isSolvedCharge_of_tsum_pricingOutput_eq_one`).

## Scope

* Without a floor pricing after read-off can miss a law
  (`CountableSkeleton.SolvedChargeContinuumWitness.gfpLaw_not_mem_image_chart`), and an inexact
  profile can differ from the contributions of its output
  (`CountableSkeleton.BoundaryWalkWitness.readOffPricedLaw_third_ne`). A one-rule witness that
  charges which are not comparable can have different `Lfc` is in
  `PricedGrammars/Witness/CountableChartWitness.lean`
  (`CountableSkeleton.ChartWitness.image_chart_unitCharge_ne_doublingCharge`).
* The widened chart (profiles against pairs of a law and a harmonic function) is
  `PricedGrammars/Countable/WidenedChart.lean`; finitely many rules are
  `PricedGrammars/Countable/FiniteRuleChart.lean`.
* `exists_hasChargeFloor_chart_eq_iff` claims only some floored charge: at a given floored charge a
  law of finite expected size may have infinite expected charge and then is not that charge's chart
  (`CountableSkeleton.ChartWitness.halvingLaw_rows_not_mem_image_chart_doublingCharge`). Laws with a
  production of probability zero are not covered by its reverse direction.

## Tags

countable skeleton, chart, exact read-off, exact profile, read-off of the priced law, finite
expected charge, canonicity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

variable (G) in
/-- **The chart** `sp ↦ P_sp`: the pricing output of the shares at the least fixed point of their
charged operator. It is a law where the least fixed point is a solved charge (under a charge floor
on a productive skeleton, at every share profile). -/
def chart (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  G.pricingOutput γ m (G.chargedLfp γ m)

theorem chart_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.chart γ m R p = G.pricingOutput γ m (G.chargedLfp γ m) R p := rfl

/-- The read-off of the priced law reads the chart only: `rtr(sp)` is the formula of the exact
read-off applied to `P_sp`. -/
theorem readOffPricedLaw_eq_chart (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.readOffPricedLaw γ m = fun R p => G.chart γ m R p *
      G.prodChargeAtExpected γ (G.chart γ m) R p / G.expectedCharge γ (G.chart γ m) R :=
  rfl

/-- **The contributions of the output are `rtr(sp)`**: where the chart at `m` is the law `Q`, the
read-off of the priced law at `m` is the exact read-off of `Q`. -/
theorem readOffPricedLaw_eq_chartInv {Q : G.ProperLaw} (h : G.chart γ m = Q.rows) :
    G.readOffPricedLaw γ m = G.chartInv γ Q := by
  rw [readOffPricedLaw_eq_chart, h]
  rfl

/-- Two shares with the same chart have the same read-off of the priced law. -/
theorem readOffPricedLaw_congr {m₁ m₂ : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.chart γ m₁ = G.chart γ m₂) : G.readOffPricedLaw γ m₁ = G.readOffPricedLaw γ m₂ := by
  rw [readOffPricedLaw_eq_chart, readOffPricedLaw_eq_chart, h]

/-- A law is determined by its rows. -/
theorem ProperLaw.rows_injective : Function.Injective (ProperLaw.rows (G := G)) :=
  fun _ _ h => ProperLaw.ext <| funext fun R => PMF.ext fun p => congrFun (congrFun h R) p

/-- **The output of a solved charge lies in `Lfc_γ`**: at positive unnormalised shares of share
scale at most one, the law priced at a solved charge is strictly positive and of finite expected
charge. No floor and no productivity. -/
theorem IsSolvedCharge.pricedLaw_mem_lawsOfFiniteExpectedCharge (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1) :
    hx.pricedLaw ∈ G.lawsOfFiniteExpectedCharge γ :=
  ⟨hx.isPositiveLaw_pricedLaw hm, hx.hasFiniteExpectedCharge_pricingOutput hms⟩

/-! ### Read-off -/

/-- **The exact read-off has share scale one**: at a charge positive on every production, for a
law of finite expected charge (strictly positive or not). -/
theorem isClosedShareProfile_chartInv (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) : G.IsClosedShareProfile (G.chartInv γ Q) :=
  fun R => by
    rw [chartInv, shareScale_lawFamily, ← expectedCharge_eq,
      ENNReal.div_self (expectedCharge_pos hγ Q R).ne' (hQ R)]

/-- **The law's expected charge is a solved charge of its exact read-off**: at a charge positive on
every production, for a law of finite expected charge. -/
theorem isSolvedCharge_chartInv (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) :
    G.IsSolvedCharge γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) :=
  (isParkCertificate_expectedCharge_rows hγ hQ).isSolvedCharge_lawFamily hγ

/-- **The least fixed point at the exact read-off is the law's expected charge**: under a charge
floor, for a law of finite expected charge, `Γ̄_{sp^{Γ̄^γ_Q}} = Γ̄^γ_Q`. -/
theorem chargedLfp_chartInv (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) :
    G.chargedLfp γ (G.chartInv γ Q) = G.expectedCharge γ Q.rows :=
  (isParkCertificate_expectedCharge_rows hfl.hasPerRuleChargeFloor.isPositiveCharge
    hQ).chargedLfp_lawFamily hfl

/-- **Pricing after read-off is the identity**: under a charge floor, for a law of finite expected
charge, the chart at its exact read-off is the law. -/
theorem chart_chartInv (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) : G.chart γ (G.chartInv γ Q) = Q.rows := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  rw [chart, chargedLfp_chartInv hfl hQ]
  exact pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hQ

/-- At a solved charge of a closed profile, the solved charge is exact iff it is the expected
charge of its output. -/
theorem IsSolvedCharge.isExactAt_iff_expectedCharge_eq (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    G.IsExactAt γ m x ↔ G.expectedCharge γ (G.pricingOutput γ m x) = x := by
  have h := hx.expectedCharge_add_harmonicPart hm
  constructor
  · intro hex
    rw [IsExactAt] at hex
    rw [hex, add_zero] at h
    exact h
  · intro he
    funext R
    have hR := congrFun h R
    rw [Pi.add_apply, congrFun he R] at hR
    exact (ENNReal.add_right_inj (hx.ne_top R)).mp (hR.trans (add_zero _).symm)

/-- **The exact read-off is an exact profile**: under a charge floor, for a law of finite expected
charge. -/
theorem isExactProfile_chartInv (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) : G.IsExactProfile γ (G.chartInv γ Q) := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  rw [IsExactProfile, chargedLfp_chartInv hfl hQ,
    (isSolvedCharge_chartInv hγ hQ).isExactAt_iff_expectedCharge_eq
      (isClosedShareProfile_chartInv hγ hQ)]
  have hP : G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) = Q.rows :=
    pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hQ
  rw [hP]

/-! ### The image -/

/-- **The image of the chart is `Lfc_γ`**: on a productive skeleton with a charge floor, the
outputs of the share profiles are exactly the proper, strictly positive laws of finite expected
charge. -/
theorem image_chart (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    G.chart γ '' {m | G.IsShareProfile m} = ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  ext P
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
    exact ⟨hx.pricedLaw,
      hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨G.chartInv γ Q, isShareProfile_chartInv hγ hQ.1 hQ.2, chart_chartInv hfl hQ.2⟩

/-! ### The exact profiles and the read-off of the priced law -/

/-- At a solved least fixed point of a closed profile, a charge positive on every production: an
exact profile is its own read-off of the priced law (at any solved charge:
`CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_of_isExactAt`). -/
theorem readOffPricedLaw_eq_self_of_isExactProfile (hγ : G.IsPositiveCharge γ)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) (hm : G.IsClosedShareProfile m)
    (hex : G.IsExactProfile γ m) : G.readOffPricedLaw γ m = m := by
  have he := (hx.isExactAt_iff_expectedCharge_eq hm).mp hex
  rw [← hx.readOffPricedLaw_eq, IsSolvedCharge.readOffPricedLaw, chartInv,
    hx.pricedLaw_rows, he]
  exact hx.lawFamily_pricedLaw hγ

/-- **`rtr(sp) = sp` iff `sp` is exact**: on a productive skeleton with a charge floor, at a share
profile (at any solved charge and a charge positive on every production:
`CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt`; on the reach of a rule:
`CountableSkeleton.IsSolvedCharge.forall_reach_readOffPricedLaw_eq_iff`). -/
theorem readOffPricedLaw_eq_self_iff (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) : G.readOffPricedLaw γ m = m ↔ G.IsExactProfile γ m := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  refine ⟨fun h => ?_, readOffPricedLaw_eq_self_of_isExactProfile hγ hx hm.isClosedShareProfile⟩
  have hQ := hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le
  rw [← h, readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) rfl]
  exact isExactProfile_chartInv hfl hQ.2

/-- **`rtr(sp)` is a share profile**: productive, a charge floor, at a share profile (wherever the
least fixed point is a solved charge, at a charge positive on every production:
`CountableSkeleton.IsSolvedCharge.isShareProfile_readOffPricedLaw`). -/
theorem isShareProfile_readOffPricedLaw (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) : G.IsShareProfile (G.readOffPricedLaw γ m) := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hQ := hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le
  rw [readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) rfl]
  exact isShareProfile_chartInv hfl.hasPerRuleChargeFloor.isPositiveCharge hQ.1 hQ.2

/-- **`rtr(sp)` is exact**: productive, a charge floor, at a share profile. -/
theorem isExactProfile_readOffPricedLaw (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) : G.IsExactProfile γ (G.readOffPricedLaw γ m) := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hQ := hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le
  rw [readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) rfl]
  exact isExactProfile_chartInv hfl hQ.2

/-- **`rtr(sp)` prices the same law as `sp`**: productive, a charge floor, at a share profile. -/
theorem chart_readOffPricedLaw (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) : G.chart γ (G.readOffPricedLaw γ m) = G.chart γ m := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hQ := hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le
  rw [readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) rfl, chart_chartInv hfl hQ.2]
  rfl

/-- **`rtr ∘ rtr = rtr`**: productive, a charge floor, at a share profile. -/
theorem readOffPricedLaw_readOffPricedLaw (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) :
    G.readOffPricedLaw γ (G.readOffPricedLaw γ m) = G.readOffPricedLaw γ m :=
  (readOffPricedLaw_eq_self_iff hG hfl (isShareProfile_readOffPricedLaw hG hfl hm)).mpr
    (isExactProfile_readOffPricedLaw hG hfl hm)

/-- **`rtr` maps the profiles onto the exact profiles**: productive, a charge floor. -/
theorem image_readOffPricedLaw (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    G.readOffPricedLaw γ '' {m | G.IsShareProfile m} =
      {m | G.IsShareProfile m ∧ G.IsExactProfile γ m} := by
  ext m'
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨isShareProfile_readOffPricedLaw hG hfl hm, isExactProfile_readOffPricedLaw hG hfl hm⟩
  · rintro ⟨hm, hex⟩
    exact ⟨m', hm, (readOffPricedLaw_eq_self_iff hG hfl hm).mpr hex⟩

/-- **The exact read-off inverts the chart on the exact profiles**: productive, a charge floor; at
an exact profile `sp`, the exact read-off of a law priced by `sp` is `sp`. -/
theorem chartInv_eq_of_isExactProfile (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) (hex : G.IsExactProfile γ m) {Q : G.ProperLaw}
    (hQ : G.chart γ m = Q.rows) : G.chartInv γ Q = m := by
  rw [← readOffPricedLaw_eq_chartInv hQ]
  exact (readOffPricedLaw_eq_self_iff hG hfl hm).mpr hex

/-- **The chart on the exact profiles is a bijection onto `Lfc_γ`**: on a productive skeleton with
a charge floor. -/
theorem bijOn_chart (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareProfile m ∧ G.IsExactProfile γ m}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ) := by
  refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ h => ?_, fun P hP => ?_⟩
  · rw [← image_chart hG hfl]
    exact ⟨m, hm.1, rfl⟩
  · rw [← (readOffPricedLaw_eq_self_iff hG hfl hm₁.1).mpr hm₁.2,
      ← (readOffPricedLaw_eq_self_iff hG hfl hm₂.1).mpr hm₂.2]
    exact readOffPricedLaw_congr h
  · obtain ⟨Q, hQ, rfl⟩ := hP
    exact ⟨G.chartInv γ Q,
      ⟨isShareProfile_chartInv hfl.hasPerRuleChargeFloor.isPositiveCharge hQ.1 hQ.2,
        isExactProfile_chartInv hfl hQ.2⟩, chart_chartInv hfl hQ.2⟩

/-! ### Canonicity -/

/-- **Canonicity on the exact profiles**: productive, a charge floor; at an exact profile `sp`, a
law `Q ∈ Lfc_γ` has contributions `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` equal to the shares `sp_p` iff
`Q` is the output `P_sp`. -/
theorem chartInv_eq_iff_chart_eq (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) (hex : G.IsExactProfile γ m) {Q : G.ProperLaw}
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) : G.chartInv γ Q = m ↔ G.chart γ m = Q.rows :=
  ⟨fun h => h ▸ chart_chartInv hfl hQ.2, chartInv_eq_of_isExactProfile hG hfl hm hex⟩

/-! ### Comparable charges -/

/-- At a charge `γ′ ≤ c·γ`, the expected `γ′`-charge of a row function is at most `c` times its
expected `γ`-charge. -/
theorem expectedCharge_le_smul {γ' : ∀ R, G.Production R → ℝ≥0} {c : ℝ≥0}
    (h : ∀ R p, γ' R p ≤ c * γ R p) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.expectedCharge γ' Q ≤ (c : ℝ≥0∞) • G.expectedCharge γ Q := by
  refine NonnegKernel.potential_le_of_le _ ?_
  have hd : G.chargePerNode γ' Q ≤ (c : ℝ≥0∞) • G.chargePerNode γ Q := fun R => by
    rw [Pi.smul_apply, chargePerNode_apply, chargePerNode_apply, smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [mul_left_comm]
    gcongr
    exact_mod_cast h R p
  calc G.chargePerNode γ' Q + G.meanMatrix Q • ((c : ℝ≥0∞) • G.expectedCharge γ Q)
      ≤ (c : ℝ≥0∞) • G.chargePerNode γ Q + (c : ℝ≥0∞) • (G.meanMatrix Q •
        G.expectedCharge γ Q) := by
        rw [smul_comm]
        exact add_le_add hd le_rfl
    _ = (c : ℝ≥0∞) • G.expectedCharge γ Q := by
        rw [← smul_add, ← expectedCharge_eq]

/-- At a charge `γ′ ≤ c·γ`, finite expected `γ`-charge gives finite expected `γ′`-charge. -/
theorem HasFiniteExpectedCharge.of_le_mul {γ' : ∀ R, G.Production R → ℝ≥0} {c : ℝ≥0}
    (h : ∀ R p, γ' R p ≤ c * γ R p) {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hQ : G.HasFiniteExpectedCharge γ Q) : G.HasFiniteExpectedCharge γ' Q := fun R =>
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hQ R))
    (expectedCharge_le_smul h Q R)

/-- **Comparable charges have the same laws of finite expected charge**: if `c₁γ ≤ γ′ ≤ c₂γ` with
`c₁ > 0`, then `Lfc_γ = Lfc_{γ′}`. No floor and no productivity. -/
theorem lawsOfFiniteExpectedCharge_eq_of_le_of_le {γ' : ∀ R, G.Production R → ℝ≥0}
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : ∀ R p, c₁ * γ R p ≤ γ' R p)
    (h₂ : ∀ R p, γ' R p ≤ c₂ * γ R p) :
    G.lawsOfFiniteExpectedCharge γ = G.lawsOfFiniteExpectedCharge γ' := by
  have h₁' : ∀ R p, γ R p ≤ c₁⁻¹ * γ' R p := fun R p => by
    rw [← mul_le_mul_iff_of_pos_left hc₁, ← mul_assoc, mul_inv_cancel₀ hc₁.ne', one_mul]
    exact h₁ R p
  ext Q
  exact and_congr_right fun _ => ⟨HasFiniteExpectedCharge.of_le_mul h₂,
    HasFiniteExpectedCharge.of_le_mul h₁'⟩

/-- **A chart under a charge floor has finite expected size**: at shares of share scale at most
one at every rule and a charge with a floor, a law that is the chart is of finite expected
size. -/
theorem hasFiniteExpectedSize_of_chart_eq (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {Q : G.ProperLaw} (h : G.chart γ m = Q.rows) :
    G.HasFiniteExpectedSize Q.rows := by
  have hx : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    isSolvedCharge_of_tsum_pricingOutput_eq_one (chargedPhiAtShares_chargedLfp γ m)
      fun R => by
        change ∑' p, G.chart γ m R p = 1
        rw [h]
        exact Q.tsum_rows R
  have hfs := hx.hasFiniteExpectedSize_pricingOutput hms hfl
  rwa [← chart, h] at hfs

/-- **A strictly positive law is a pricing output at a floored charge iff it has finite expected
size, and it then finishes**: for a strictly positive law `Q`, some share profile `sp` and some
charge `γ` with a charge floor have chart `P_sp = Q` exactly when `Q` has finite expected size;
and any such `Q` finishes from every rule. -/
theorem exists_hasChargeFloor_chart_eq_iff (Q : G.ProperLaw) (hQ : IsPositiveLaw Q) :
    ((∃ (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞),
        G.HasChargeFloor γ ∧ G.IsShareProfile sp ∧ G.chart γ sp = Q.rows) ↔
      G.HasFiniteExpectedSize Q.rows) ∧
    ((∃ (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞),
        G.HasChargeFloor γ ∧ G.IsShareProfile sp ∧ G.chart γ sp = Q.rows) →
      G.IsFinishing Q.rows) := by
  have hfwd : (∃ (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞),
      G.HasChargeFloor γ ∧ G.IsShareProfile sp ∧ G.chart γ sp = Q.rows) →
      G.HasFiniteExpectedSize Q.rows := fun ⟨_, _, hfl, hsp, h⟩ =>
    hasFiniteExpectedSize_of_chart_eq hfl (fun R => (hsp.2 R).le) h
  refine ⟨⟨hfwd, fun hfs => ?_⟩, fun h => isFinishing_of_hasFiniteExpectedSize Q (hfwd h)⟩
  have hΓ : G.HasFiniteExpectedCharge G.unitCharge Q.rows := by
    rw [HasFiniteExpectedCharge, expectedCharge_unitCharge]
    exact hfs
  exact ⟨G.unitCharge, G.chartInv G.unitCharge Q, hasChargeFloor_unitCharge,
    isShareProfile_chartInv isPositiveCharge_unitCharge hQ hΓ,
    chart_chartInv hasChargeFloor_unitCharge hΓ⟩

end CountableSkeleton

end PricedGrammars

end
