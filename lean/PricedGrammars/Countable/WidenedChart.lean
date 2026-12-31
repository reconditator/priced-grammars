/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.StopEscapeSplit

/-!
# The widened chart

On a productive countable skeleton with a charge floor, a share profile `sp` has a solved charge
`Γ̄_sp`, its least fixed point, which splits as `Γ̄_sp = Γ̄^γ_{P_sp} + 𝔥_sp`: the expected charge of
its output plus a finite nonnegative harmonic function of the output's mean matrix, the harmonic
part. The *widened chart* `sp ↦ (P_sp, 𝔥_sp)` is a bijection from the profiles onto the pairs
`(Q, 𝔥)` of a law `Q ∈ Lfc_γ` and a finite nonnegative `M_Q`-harmonic `𝔥`, inverted by
`(Q, 𝔥) ↦ sp^{Γ̄^γ_Q + 𝔥}`, the family of `Q` at `Γ̄^γ_Q + 𝔥`. The fibre over a law is the cone
of finite nonnegative harmonic functions of its mean matrix, with apex the exact read-off.

## Main results

* `CountableSkeleton.bijOn_chart_harmonicPart` — productive, a charge floor: the widened chart is a
  bijection from the share profiles onto the pairs.
* `CountableSkeleton.chart_lawFamily_add`, `CountableSkeleton.harmonicPart_lawFamily_add` — the
  inverse: under a charge floor, for `Q ∈ Lfc_γ` and `𝔥` finite and `M_Q`-harmonic, the share
  profile `sp^{Γ̄^γ_Q + 𝔥}` (`CountableSkeleton.isShareProfile_lawFamily_expectedCharge_add`)
  has output `Q` and harmonic part `𝔥`.
* `CountableSkeleton.eq_lawFamily_add_harmonicPart` — productive, a charge floor: every profile is
  `sp^{Γ̄^γ_P + 𝔥}` at its own output `P` and harmonic part `𝔥`.
* `CountableSkeleton.harmonicPart_fibre_eq` — productive, a charge floor: the harmonic parts of the
  profiles pricing `Q ∈ Lfc_γ` are exactly the finite nonnegative `M_Q`-harmonic functions.
* `CountableSkeleton.isExactProfile_iff_eq_chartInv` — productive, a charge floor: among the
  profiles pricing `Q`, the apex `𝔥 = 0` is the exact read-off.
* `CountableSkeleton.IsSolvedCharge.eq_of_pricingOutput_eq` — two shares with solved charges at one
  vector and with one pricing output there are equal (a charge positive on every production).

## Modeling decisions

* **Pairs are pairs of row functions and vectors.** The target is the set of pairs `(P, 𝔥)` with
  `P` the rows of a law of `Lfc_γ`, `𝔥` finite at every rule (nonnegative by its type
  `V → ℝ≥0∞`), and `M_P 𝔥 = 𝔥` in `NonnegKernel.IsHarmonic`.
* **The harmonic part** of a profile is `CountableSkeleton.harmonicPart γ sp Γ̄_sp`,
  `lim_n M^n Γ̄_sp`, read at the least fixed point.

## Scope

* The description of the cone by the minimal Martin boundary is not stated here; it is
  `CountableSkeleton.harmonicCone_martinRepresentation` (a rule reaching every rule). A fibre of
  dimension two is in `CountableSkeleton.ThirdFixedPointWitness.chart_eq_conditionedLaw_iff`, and a
  continuum of exact fixed points of one profile without a floor in
  `CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_eq_Icc`,
  `CountableSkeleton.SolvedChargeContinuumWitness.isExactAt`.
* With finitely many rules every fibre is `{0}`:
  `CountableSkeleton.eq_zero_of_isHarmonic_meanMatrix_of_finite` in
  `PricedGrammars/Countable/FiniteRuleChart.lean`.

## Tags

countable skeleton, widened chart, harmonic part, harmonic function, Riesz decomposition, fibre
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **One vector and one output determine the shares**: at a charge positive on every production,
two shares with solved charges at the same vector and the same pricing output there are equal. -/
theorem IsSolvedCharge.eq_of_pricingOutput_eq (hγ : G.IsPositiveCharge γ)
    {m₁ m₂ : ∀ R, G.Production R → ℝ≥0∞} (hx₁ : G.IsSolvedCharge γ m₁ x)
    (hx₂ : G.IsSolvedCharge γ m₂ x) (h : G.pricingOutput γ m₁ x = G.pricingOutput γ m₂ x) :
    m₁ = m₂ := by
  rw [← hx₁.lawFamily_pricedLaw hγ, ← hx₂.lawFamily_pricedLaw hγ]
  funext R p
  simp only [lawFamily, hx₁.pricedLaw_productionLaw, hx₂.pricedLaw_productionLaw, h]

/-- The vector `Γ̄^γ_Q + 𝔥` for a law of finite expected charge and a finite `M_Q`-harmonic `𝔥`
is a Park certificate of `Q` (a charge positive on every production). -/
theorem isParkCertificate_expectedCharge_add (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) {h : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic h) (hfin : ∀ R, h R ≠ ⊤) :
    G.IsParkCertificate γ Q.rows (G.expectedCharge γ Q.rows + h) :=
  ⟨fun R => (expectedCharge_pos hγ Q R).trans_le le_self_add,
    fun R => ENNReal.add_ne_top.mpr ⟨hQ R, hfin R⟩,
    (NonnegKernel.potential_add_eq_of_isHarmonic _ _ hh).symm.le⟩

/-- **The inverse prices `Q`**: under a charge floor, the chart at `sp^{Γ̄^γ_Q + 𝔥}` is `Q`. Here
`Q` has finite expected charge and `𝔥` is finite and `M_Q`-harmonic. -/
theorem chart_lawFamily_add (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) {h : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic h) (hfin : ∀ R, h R ≠ ⊤) :
    G.chart γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) = Q.rows := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hy := isParkCertificate_expectedCharge_add hγ hQ hh hfin
  rw [chart, chargedLfp_lawFamily_expectedCharge_add hfl hQ hh hfin]
  exact pricingOutput_lawFamily hγ Q hy.pos hy.ne_top

/-- **The inverse has harmonic part `𝔥`**: under a charge floor, for `Q` of finite expected charge
and `𝔥` finite and harmonic for the mean matrix of `Q`, the shares read off at `Γ̄^γ_Q + 𝔥` have
harmonic part `𝔥`. -/
theorem harmonicPart_lawFamily_add (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) {h : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic h) (hfin : ∀ R, h R ≠ ⊤) :
    G.harmonicPart γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
      (G.chargedLfp γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))) = h := by
  have hc := chart_lawFamily_add hfl hQ hh hfin
  rw [chart] at hc
  rw [harmonicPart, hc, chargedLfp_lawFamily_expectedCharge_add hfl hQ
    hh hfin]
  exact NonnegKernel.harmonicPart_potential_add hQ hh

/-- **Every profile is the family of its output at the output's expected charge plus its harmonic
part**: productive, a charge floor. -/
theorem eq_lawFamily_add_harmonicPart (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) {Q : G.ProperLaw} (hQ : G.chart γ m = Q.rows) :
    m = G.lawFamily γ Q
      (G.expectedCharge γ Q.rows + G.harmonicPart γ m (G.chargedLfp γ m)) := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hsplit := hx.expectedCharge_add_harmonicPart hm.isClosedShareProfile
  have hQ' : hx.pricedLaw = Q := ProperLaw.ext <| funext fun R => PMF.ext fun p =>
    congrFun (congrFun hQ R) p
  rw [chart] at hQ
  rw [← hQ, hsplit, ← hQ']
  exact (hx.lawFamily_pricedLaw hγ).symm

/-- **The widened chart is a bijection**: on a productive skeleton with a charge floor,
`sp ↦ (P_sp, 𝔥_sp)` maps the share profiles bijectively onto the pairs of a law of `Lfc_γ` and a
finite nonnegative harmonic function of its mean matrix. -/
theorem bijOn_chart_harmonicPart (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    Set.BijOn (fun m => (G.chart γ m, G.harmonicPart γ m (G.chargedLfp γ m)))
      {m | G.IsShareProfile m}
      {Ph | (∃ Q ∈ G.lawsOfFiniteExpectedCharge γ, Q.rows = Ph.1) ∧ (∀ R, Ph.2 R ≠ ⊤) ∧
        (G.meanMatrix Ph.1).IsHarmonic Ph.2} := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ h => ?_, fun Ph hPh => ?_⟩
  · have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
    have hD := NonnegKernel.riesz_decomposition
      (eq_chargePerNode_add_meanMatrix_smul_pricingOutput hγ hm.isClosedShareProfile hx.ne_top)
      hx.ne_top
    exact ⟨⟨hx.pricedLaw, hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1
      fun R => (hm.2 R).le, rfl⟩, hD.2.1, hD.1⟩
  · simp only [Prod.mk.injEq] at h
    have hx₁ := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm₁ hfl
    have hx₂ := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm₂ hfl
    have h₁ := hx₁.expectedCharge_add_harmonicPart
      (hm₁ : G.IsShareProfile m₁).isClosedShareProfile
    have h₂ := hx₂.expectedCharge_add_harmonicPart
      (hm₂ : G.IsShareProfile m₂).isClosedShareProfile
    have hc : G.pricingOutput γ m₁ (G.chargedLfp γ m₁) =
        G.pricingOutput γ m₂ (G.chargedLfp γ m₂) := h.1
    have hxx : G.chargedLfp γ m₁ = G.chargedLfp γ m₂ := by
      rw [← h₁, ← h₂, hc, h.2]
    rw [hxx] at hx₁ hc
    exact hx₁.eq_of_pricingOutput_eq hγ hx₂ hc
  · obtain ⟨⟨Q, hQ, hQP⟩, hfin, hh⟩ := hPh
    rw [← hQP] at hh
    refine ⟨G.lawFamily γ Q (G.expectedCharge γ Q.rows + Ph.2),
      isShareProfile_lawFamily_expectedCharge_add hγ hQ hh hfin, ?_⟩
    simp only
    rw [chart_lawFamily_add hfl hQ.2 hh hfin, harmonicPart_lawFamily_add hfl hQ.2 hh hfin, hQP]

/-- **The fibre over a law is the harmonic cone**: productive, a charge floor; for `Q ∈ Lfc_γ`, the
harmonic parts of the profiles pricing `Q` are exactly the finite nonnegative `M_Q`-harmonic
functions. -/
theorem harmonicPart_fibre_eq (hG : G.Productive) (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) :
    {h | ∃ m, G.IsShareProfile m ∧ G.chart γ m = Q.rows ∧
        G.harmonicPart γ m (G.chargedLfp γ m) = h} =
      {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} := by
  ext h
  constructor
  · rintro ⟨m, hm, hc, rfl⟩
    obtain ⟨-, hfin, hh⟩ := (bijOn_chart_harmonicPart hG hfl).mapsTo (hm : G.IsShareProfile m)
    simp only [hc] at hh hfin
    exact ⟨hh, hfin⟩
  · rintro ⟨hh, hfin⟩
    exact ⟨_, isShareProfile_lawFamily_expectedCharge_add
      hfl.hasPerRuleChargeFloor.isPositiveCharge hQ hh hfin,
      chart_lawFamily_add hfl hQ.2 hh hfin, harmonicPart_lawFamily_add hfl hQ.2 hh hfin⟩

/-- **The apex of the fibre is the exact read-off**: productive, a charge floor; a profile pricing
`Q` is exact (harmonic part zero) iff it is the exact read-off of `Q`. -/
theorem isExactProfile_iff_eq_chartInv (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hm : G.IsShareProfile m) {Q : G.ProperLaw} (hQ : G.chart γ m = Q.rows) :
    G.IsExactProfile γ m ↔ m = G.chartInv γ Q := by
  refine ⟨fun hex => (chartInv_eq_of_isExactProfile hG hfl hm hex hQ).symm, fun h => ?_⟩
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hQ' : Q ∈ G.lawsOfFiniteExpectedCharge γ := by
    have h' : hx.pricedLaw = Q := ProperLaw.ext <| funext fun R => PMF.ext fun p =>
      congrFun (congrFun hQ R) p
    exact h' ▸ hx.pricedLaw_mem_lawsOfFiniteExpectedCharge hm.1 fun R => (hm.2 R).le
  rw [h]
  exact isExactProfile_chartInv hfl hQ'.2

end CountableSkeleton

end PricedGrammars

end
