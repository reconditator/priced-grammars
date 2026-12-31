/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.FiniteRuleFamily
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Safety read off the share scale, and the dial's copy, with finitely many rules

On a countable skeleton with finitely many rules, unnormalised shares that price a proper law have a
solved charge at their least fixed point; the inversion of the chart at a share scale at a law's
read-off and the spectral radius as the least share scale follow with no productive skeleton, while
the bijection of the chart at a share scale assumes one
(`PricedGrammars.Countable.FiniteRuleShareScale`). This module adds what is read off them: the
safety of a law by the share scales that price it, the family point under a per-rule charge floor,
and the dial's copy at a share scale above the spectral radius.

## Main results

* `CountableSkeleton.chargedLfp_lawFamily_of_hasPerRuleChargeFloor_of_isPositiveLaw` — finitely
  many rules, a per-rule charge floor, a strictly positive law with `M_Q`, `d^γ_Q` finite,
  `y ∈ (0, ∞)^V`: the family point's least fixed point is `y`.
* `isSafeLaw_iff_exists_shareScale_le_one_of_isPositiveLaw_of_hasPositiveRuleFloor`,
  `CountableSkeleton.isSafeLaw_iff_exists_shareScale_le_one_of_finite_of_isPositiveLaw`,
  `CountableSkeleton.exists_one_lt_shareScale_of_not_isSafeLaw_of_chart_eq_rows`,
  `CountableSkeleton.exists_one_lt_shareScale_of_isSafeLaw_of_hasPositiveRuleFloor`,
  `CountableSkeleton.exists_one_lt_shareScale_of_finite_of_isSafeLaw` — safety read off the share
  scale, with finitely many rules.
* `CountableSkeleton.chargedLfp_depthUnrolled_shareScaleReadOff_of_isPositiveLaw`,
  `CountableSkeleton.pricingOutput_depthUnrolled_shareScaleReadOff_of_isPositiveLaw` — under a
  per-rule charge floor, at a strictly positive law with `M_Q`, `d^γ_Q` finite, the dial's copy at a
  share scale above the spectral radius has least fixed point `𝔰^{−k}Γ̄^{γ,𝔰}_Q(R)` and output rows
  `Q` at every depth.

## Modeling decisions

* **Pricing coordinates.** "Shares `m` price `Q`" is `G.chart γ m = Q.rows` at unnormalised shares;
  every law is the pricing output at the least fixed point, read, never installed.

## Scope

* Every statement needs finitely many rules.
* The strictly positive law is assumed where a statement names it.

## Tags

countable skeleton, finitely many rules, chart, solved charge, least fixed point, law family,
share scale, spectral radius, safe law, depth unrolling
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### Row mass one forces a solved charge -/

/-! ### The family of a law -/

/-- **Under a per-rule charge floor the family point's least fixed point is `y`**, at `y` finite and
positive at every rule, for a strictly positive law with finite charge per node and finite mean
matrix, finitely many rules, on every countable skeleton. -/
theorem chargedLfp_lawFamily_of_hasPerRuleChargeFloor_of_isPositiveLaw [Finite V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤)
    {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) :
    G.chargedLfp γ (G.lawFamily γ Q y) = y :=
  chargedLfp_lawFamily_of_finite_of_isPositiveLaw hfl.isPositiveCharge hQ hpos hfin
    (hfl.hasPositiveRuleFloor (shareScale_lawFamily_ne_top_of_finite hM hd hpos hfin))

/-! ### The spectral radius as the least share scale, per component -/

/-! ### Safety read off the share scale -/

/-- **Safety read off the share scale, under the positive rule floor (RF) along the family**, on
every countable skeleton with finitely many rules: at a positive charge, a strictly positive law
with `M_Q` and `d^γ_Q` finite and (RF) at one family point `sp^{y₀}` is safe iff some unnormalised
shares of share scale at most one at every rule price it. -/
theorem isSafeLaw_iff_exists_shareScale_le_one_of_isPositiveLaw_of_hasPositiveRuleFloor [Finite V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {y₀ : V → ℝ≥0∞} (hpos₀ : ∀ R, 0 < y₀ R)
    (hfin₀ : ∀ R, y₀ R ≠ ⊤) (hRF : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y₀)) :
    G.IsSafeLaw Q ↔ ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q.rows ∧ ∀ R, G.shareScale m R ≤ 1 := by
  have := Fintype.ofFinite V
  classical
  rw [isSafeLaw_iff_realRadius_lt_one_of_finite hQ hM]
  constructor
  · intro hρ
    have hΓ := (hasFiniteExpectedCharge_iff_of_finite hγ Q).2 ⟨hM, hρ, hd⟩
    have hsp := isShareProfile_chartInv hγ hQ hΓ
    have hD := expectedCharge_pos hγ Q
    refine ⟨_, hsp.1, ?_, fun R => (hsp.2 R).le⟩
    rw [chart, chartInv, chargedLfp_lawFamily_of_finite_of_isPositiveLaw hγ hQ hD hΓ
      (hasPositiveRuleFloor_lawFamily_of_finite Q hD hΓ hpos₀ hfin₀ hRF)]
    exact pricingOutput_lawFamily hγ Q hD hΓ
  · rintro ⟨m, hm, hchart, hle⟩
    have hx := isSolvedCharge_chargedLfp_of_chart_eq_rows hm hchart
    have hsub : G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • G.chargedLfp γ m ≤
        G.chargedLfp γ m := fun R => by
      have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
      rw [← chart, hchart] at h
      rw [h]
      exact mul_le_of_le_one_left zero_le (hle R)
    have hΓ : G.HasFiniteExpectedCharge γ Q.rows := fun R =>
      ne_top_of_le_ne_top (hx.ne_top R) (expectedCharge_le_of_le hsub R)
    exact ((hasFiniteExpectedCharge_iff_of_finite hγ Q).1 hΓ).2.1

/-- **Safety read off the share scale**, on every countable skeleton with finitely many rules:
under a per-rule charge floor, a strictly positive law with `M_Q` and `d^γ_Q` finite is safe iff
some unnormalised shares of share scale at most one at every rule price it. -/
theorem isSafeLaw_iff_exists_shareScale_le_one_of_finite_of_isPositiveLaw [Finite V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) :
    G.IsSafeLaw Q ↔ ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q.rows ∧ ∀ R, G.shareScale m R ≤ 1 :=
  isSafeLaw_iff_exists_shareScale_le_one_of_isPositiveLaw_of_hasPositiveRuleFloor
    hfl.isPositiveCharge hQ hM hd (y₀ := fun _ => 1) (fun _ => one_pos)
    (fun _ => ENNReal.one_ne_top)
    (hfl.hasPositiveRuleFloor (shareScale_lawFamily_ne_top_of_finite hM hd (fun _ => one_pos)
      (fun _ => ENNReal.one_ne_top)))

/-- **A share scale above one on a component of radius at least one is necessary**, on every
countable skeleton with finitely many rules: at a positive charge, for a strictly positive law
with `M_Q` finite that is not safe, all unnormalised shares pricing `Q` have share scale above one
at some rule whose component has `ρ(M_Q|_C) ≥ 1`. -/
theorem exists_one_lt_shareScale_of_not_isSafeLaw_of_chart_eq_rows [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hns : ¬ G.IsSafeLaw Q)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hchart : G.chart γ m = Q.rows) :
    ∃ R, 1 ≤ ((NonnegKernel.toMatrix (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius ∧
      1 < G.shareScale m R := by
  rw [isSafeLaw_iff_realRadius_lt_one_of_finite hQ hM, not_lt] at hns
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [Matrix.realRadius_eq_zero_of_isEmpty] at hns
    exact absurd hns (by norm_num)
  obtain ⟨R₀, hR₀⟩ := Matrix.exists_realRadius_blockOn_eq_of_subset
    (NonnegKernel.toMatrix_nonneg (G.meanMatrix Q.rows))
    (condensationClass_toMatrix_meanMatrix_subset_component hQ hM)
  obtain ⟨T, hT, hlt⟩ := exists_componentRadius_lt_shareScale_of_chart_eq_rows hγ hm hchart R₀
  have hCT : G.component T = G.component R₀ := by
    rw [← Component.rules_toComponent, ← Component.rules_toComponent,
      toComponent_eq_toComponent_iff.2 hT]
  refine ⟨T, by rw [hCT, hR₀]; exact hns, ?_⟩
  rw [hR₀] at hlt
  exact lt_of_le_of_lt (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hns) hlt

/-- **A share scale above one everywhere is not sufficient, under the positive rule floor (RF) along
the family**, on every countable skeleton with finitely many rules: at a positive charge, every safe
law with `M_Q` and `d^γ_Q` finite and (RF) at one family point `sp^{y₀}` is priced by unnormalised
shares of share scale above one at every rule (the family point at half the law's expected charge).
-/
theorem exists_one_lt_shareScale_of_isSafeLaw_of_hasPositiveRuleFloor [Finite V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hsafe : G.IsSafeLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤)
    {y₀ : V → ℝ≥0∞} (hpos₀ : ∀ R, 0 < y₀ R)
    (hfin₀ : ∀ R, y₀ R ≠ ⊤) (hRF : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y₀)) :
    ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧ G.chart γ m = Q.rows ∧
      ∀ T, 1 < G.shareScale m T := by
  have := Fintype.ofFinite V
  classical
  have hQ := hsafe.1
  have hρ := (isSafeLaw_iff_realRadius_lt_one_of_finite hQ hM).1 hsafe
  have hΓ := (hasFiniteExpectedCharge_iff_of_finite hγ Q).2 ⟨hM, hρ, hd⟩
  set Γ := G.expectedCharge γ Q.rows with hΓdef
  set y : V → ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ • Γ with hy
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  have h2' : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
  have hpos : ∀ S, 0 < y S := fun S =>
    ENNReal.mul_pos h2 (expectedCharge_pos hγ Q S).ne'
  have hfin : ∀ S, y S ≠ ⊤ := fun S => ENNReal.mul_ne_top h2' (hΓ S)
  refine ⟨G.lawFamily γ Q y, (lawFamily_prices hγ hQ hpos hfin).1.shares, ?_, fun T => ?_⟩
  · rw [chart, chargedLfp_lawFamily_of_finite_of_isPositiveLaw hγ hQ hpos hfin
      (hasPositiveRuleFloor_lawFamily_of_finite Q hpos hfin hpos₀ hfin₀ hRF)]
    exact pricingOutput_lawFamily hγ Q hpos hfin
  rw [shareScale_lawFamily, ENNReal.lt_div_iff_mul_lt (Or.inl (hpos T).ne') (Or.inl (hfin T)),
    one_mul, Pi.add_apply, smul_comm, Pi.smul_apply, smul_eq_mul]
  have hsplit := congrFun (expectedCharge_eq γ Q.rows) T
  rw [Pi.add_apply] at hsplit
  have hdT := chargePerNode_pos hγ Q T
  have hdfin := hd T
  have hMfin := meanMatrix_smul_expectedCharge_ne_top hΓ T
  rw [hy, Pi.smul_apply, smul_eq_mul, hΓdef, hsplit, mul_add]
  refine ENNReal.add_lt_add_right (ENNReal.mul_ne_top h2' hMfin) ?_
  calc (2 : ℝ≥0∞)⁻¹ * G.chargePerNode γ Q.rows T < 1 * G.chargePerNode γ Q.rows T :=
        ENNReal.mul_lt_mul_left hdT.ne' hdfin ENNReal.one_half_lt_one
    _ = G.chargePerNode γ Q.rows T := one_mul _

/-- **A share scale above one everywhere is not sufficient**, on every countable skeleton with
finitely many rules: under a per-rule charge floor, every safe law with `M_Q` and `d^γ_Q` finite is
priced by unnormalised shares of share scale above one at every rule. -/
theorem exists_one_lt_shareScale_of_finite_of_isSafeLaw [Finite V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw} (hsafe : G.IsSafeLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) :
    ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧ G.chart γ m = Q.rows ∧
      ∀ T, 1 < G.shareScale m T :=
  exists_one_lt_shareScale_of_isSafeLaw_of_hasPositiveRuleFloor hfl.isPositiveCharge hsafe hM hd
    (y₀ := fun _ => 1) (fun _ => one_pos) (fun _ => ENNReal.one_ne_top)
    (hfl.hasPositiveRuleFloor (shareScale_lawFamily_ne_top_of_finite hM hd (fun _ => one_pos)
      (fun _ => ENNReal.one_ne_top)))

/-! ### The chart at a share scale and the dial's copy -/

/-- **The copy's least fixed point at the read-off, with finitely many rules**, on every countable
skeleton: under a per-rule charge floor, at a strictly positive law with finite means and charge
per node, at `(R, k)` it is `𝔰^{−k}Γ̄^{γ,𝔰}_Q(R)` at every share scale `𝔰 > ρ(M_Q)`. -/
theorem chargedLfp_depthUnrolled_shareScaleReadOff_of_isPositiveLaw [Fintype V] [DecidableEq V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤)
    {s : ℝ≥0} (hs0 : s ≠ 0)
    (hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s)
    (R : V) (k : ℕ) :
    G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s)
        (G.depthUnrolledRows (G.shareScaleReadOff γ s Q)) (R, k) =
      ((s : ℝ≥0∞)⁻¹) ^ k * G.discountedExpectedCharge γ Q.rows s R := by
  have hs0' : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs0
  obtain ⟨hsp, hchart⟩ := shareScaleChart_shareScaleReadOff_of_finite_of_isPositiveLaw hfl hQ hM hd
    hs0' ENNReal.coe_ne_top hρ
  rw [chargedLfp_depthUnrolled γ hs0,
    chargedLfp_smul_eq_discountedExpectedCharge_of_chart_eq_rows hfl.isPositiveCharge hs0'
      ENNReal.coe_ne_top hsp hchart]

/-- **The copy's output rows at its least fixed point are the law's**, at every depth, on every
countable skeleton with finitely many rules, under a per-rule charge floor, at a strictly positive
law with `M_Q` and `d^γ_Q` finite and at every share scale `𝔰 > ρ(M_Q)`. -/
theorem pricingOutput_depthUnrolled_shareScaleReadOff_of_isPositiveLaw [Fintype V] [DecidableEq V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤)
    {s : ℝ≥0} (hs0 : s ≠ 0)
    (hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s)
    (R : V) (k : ℕ) (p : G.Production R) :
    G.depthUnrolled.pricingOutput (G.depthUnrolledCharge γ s)
        (G.depthUnrolledRows (G.shareScaleReadOff γ s Q))
        (G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s)
          (G.depthUnrolledRows (G.shareScaleReadOff γ s Q))) (R, k) p = Q.rows R p := by
  have hs0' : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs0
  obtain ⟨-, hchart⟩ := shareScaleChart_shareScaleReadOff_of_finite_of_isPositiveLaw hfl hQ hM hd
    hs0' ENNReal.coe_ne_top hρ
  rw [chargedLfp_depthUnrolled γ hs0, pricingOutput_depthUnrolled_levelScaled γ hs0]
  exact congrFun (congrFun hchart R) p

end CountableSkeleton

end PricedGrammars

end
