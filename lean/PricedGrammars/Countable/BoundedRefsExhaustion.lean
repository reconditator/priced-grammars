/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Exhaustion under boundedly many references per production: every law is the output of a solved
pair at a finite share scale

Under at most `bd` references per production, the mean matrix of a law has row sums at most `bd`, so
its generation means grow at most like `bd^n`: the global rate at every rule and the bounded
spectral radius are at most `bd`. At a charge with a ceiling `γ_max` and a share scale `𝔰 > bd` the
discounted expected charge is then bounded by `γ_max 𝔰⁻¹ (1 − bd/𝔰)⁻¹`, and, where the charge is
also positive, the family of a strictly positive law at that vector is a solved pair with output the
law and share scale exactly `𝔰` at every rule. So the images of the pricing at finite share scales
exhaust the proper strictly positive laws, in the sense of the solved pairs.

## Main results

* `CountableSkeleton.linftyNorm_meanMatrix_le_of_refsBoundedBy` — at most `bd` references per
  production, a law: the row sums of `M_Q` are at most `bd`.
* `CountableSkeleton.boundedSpectralRadius_le_of_refsBoundedBy`,
  `CountableSkeleton.globalRate_le_of_refsBoundedBy` — `ρ_∞ ≤ bd` and `ρ_glob(R) ≤ bd` at every
  rule.
* `CountableSkeleton.discountedExpectedCharge_le_of_refsBoundedBy` — at most `bd` references per
  production, a law, a charge at most `C`, `𝔰 > bd`: `Γ̄^{γ,𝔰}_Q ≤ C 𝔰⁻¹ (1 − bd 𝔰⁻¹)⁻¹ < ∞` at
  every rule.
* `CountableSkeleton.exists_isSolvedPair_shareScale_eq_of_refsBoundedBy` — at most `bd` references
  per production, a positive charge with a ceiling, a strictly positive law, `𝔰 ∈ (bd, ∞)`: a solved
  pair with a bounded solved charge, output the law and share scale `𝔰` at every rule.

## Modeling decisions

* **Exhaustion as solved pairs.** "Every law is priced at a finite share scale" is read as the
  existence of a solved pair `(m, y)` with output `Q` and share scale `𝔰` at every rule, the reading
  of the family of a law (`CountableSkeleton.lawFamily_prices`): `m = 𝔰 · m′` with `m′` the
  read-off at share scale `𝔰`, a share profile. The solved charge `y` is `Γ̄^{γ,𝔰}_Q`, the least
  point of the slice `ms ≡ 𝔰` of the family.
* **Charges.** A positive charge with a ceiling; no charge floor is used.

## Scope

* That `y` is the least fixed point of the charged operator at `m` is not claimed: at share scale
  above one the solved charge of given shares need not be unique
  (`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`), and the least
  fixed point is not identified here.
* Exhaustion is proved under boundedly many references per production; without them it is not
  treated here.

## Tags

countable skeleton, boundedly many references per production, global rate, exhaustion, share scale,
solved pair
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The row sums of the mean matrix are at most `bd`** under at most `bd` references per
production, for a law. -/
theorem linftyNorm_meanMatrix_le_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) : (G.meanMatrix Q.rows).linftyNorm ≤ bd := by
  refine iSup_le fun R => ?_
  simp_rw [meanMatrix_apply]
  rw [ENNReal.tsum_comm]
  calc ∑' p, ∑' S, Q.rows R p * (G.mult R p S : ℝ≥0∞)
      = ∑' p, Q.rows R p * ∑' S, (G.mult R p S : ℝ≥0∞) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' p, Q.rows R p * (bd : ℝ≥0∞) := ENNReal.tsum_le_tsum fun p => by
        gcongr
        rw [tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
          rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero], ← Nat.cast_sum,
          ← Finsupp.degree_apply]
        exact_mod_cast hbd R p
    _ = bd := by rw [ENNReal.tsum_mul_right, ProperLaw.tsum_rows, one_mul]

/-- **Under at most `bd` references per production the bounded spectral radius is at most `bd`**,
for a law. -/
theorem boundedSpectralRadius_le_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) : G.boundedSpectralRadius Q.rows ≤ bd := by
  have h := linftyNorm_meanMatrix_le_of_refsBoundedBy hbd Q
  rw [boundedSpectralRadius_eq, boundedSpectralRadius_eq_linftySpectralRadius
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top bd) h)]
  exact (linftySpectralRadius_le_linftyNorm _).trans h

/-- **Under at most `bd` references per production the global rate is at most `bd`** at every rule,
for a law. -/
theorem globalRate_le_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    (R : V) : G.globalRate Q.rows R ≤ bd :=
  (rowGrowthRate_le_boundedSpectralRadius _ R).trans
    (boundedSpectralRadius_le_of_refsBoundedBy hbd Q)

/-- **The discounted expected charge above `bd`**: under at most `bd` references per production, for
a law, a charge at most `C` and `𝔰 > bd`, `Γ̄^{γ,𝔰}_Q(R) ≤ C 𝔰⁻¹ (1 − bd 𝔰⁻¹)⁻¹` at every rule, a
finite bound. -/
theorem discountedExpectedCharge_le_of_refsBoundedBy {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C)
    {s : ℝ≥0∞} (hs : (bd : ℝ≥0∞) < s) :
    (∀ R, G.discountedExpectedCharge γ Q.rows s R ≤ C * s⁻¹ * (1 - bd * s⁻¹)⁻¹) ∧
      C * s⁻¹ * (1 - bd * s⁻¹)⁻¹ ≠ ⊤ := by
  have hs0 : s ≠ 0 := (pos_of_gt hs).ne'
  have hd : ∀ S, G.chargePerNode γ Q.rows S ≤ C := fun S => by
    rw [chargePerNode_apply]
    calc ∑' p, Q.rows S p * (γ S p : ℝ≥0∞) ≤ ∑' p, Q.rows S p * (C : ℝ≥0∞) :=
          ENNReal.tsum_le_tsum fun p => by gcongr; exact_mod_cast hC S p
      _ = C := by rw [ENNReal.tsum_mul_right, ProperLaw.tsum_rows, one_mul]
  have hM := linftyNorm_meanMatrix_le_of_refsBoundedBy hbd Q
  have hn : ∀ R n, (G.meanMatrix Q.rows ^ n • G.chargePerNode γ Q.rows) R ≤ (bd : ℝ≥0∞) ^ n * C :=
    fun R n => (smul_apply_le_linftyNorm_mul _ _ R).trans (by
      gcongr
      · exact (linftyNorm_pow_le _ n).trans (by gcongr)
      · exact iSup_le hd)
  have hlt : (bd : ℝ≥0∞) * s⁻¹ < 1 := by
    rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hs0) (Or.inr (ENNReal.natCast_ne_top bd)),
      one_mul]
    exact hs
  refine ⟨fun R => ?_, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.inv_ne_top.mpr hs0)) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')⟩
  rw [discountedExpectedCharge_apply, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc s⁻¹ ^ (n + 1) * (G.meanMatrix Q.rows ^ n • G.chargePerNode γ Q.rows) R
      ≤ s⁻¹ ^ (n + 1) * ((bd : ℝ≥0∞) ^ n * C) := by gcongr; exact hn R n
    _ = C * s⁻¹ * ((bd : ℝ≥0∞) * s⁻¹) ^ n := by ring

/-- **Every strictly positive law is priced at every share scale above `bd`**: under at most
`bd` references per production, at a positive charge with a ceiling `C`, for a strictly positive law
and `𝔰 ∈ (bd, ∞)`, there is a solved pair `(m, y)` with `y` bounded, pricing output `Q` and share
scale `𝔰` at every rule. -/
theorem exists_isSolvedPair_shareScale_eq_of_refsBoundedBy {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {s : ℝ≥0∞}
    (hs : (bd : ℝ≥0∞) < s) (hst : s ≠ ⊤) :
    ∃ (m : ∀ R, G.Production R → ℝ≥0∞) (y : V → ℝ≥0∞), G.IsSolvedPair γ m y ∧
      G.pricingOutput γ m y = Q.rows ∧ (∀ R, G.shareScale m R = s) ∧ (⨆ R, y R) ≠ ⊤ := by
  have hs0 : s ≠ 0 := (pos_of_gt hs).ne'
  set Y := G.discountedExpectedCharge γ Q.rows s
  obtain ⟨hb, hbt⟩ := discountedExpectedCharge_le_of_refsBoundedBy hbd Q hC hs
  have hfin : ∀ R, Y R ≠ ⊤ := fun R => ne_top_of_le_ne_top hbt (hb R)
  have hpos : ∀ R, 0 < Y R := discountedExpectedCharge_pos hγ Q hst
  obtain ⟨hp, hout⟩ := lawFamily_prices hγ hQ hpos hfin
  refine ⟨_, Y, hp, hout, shareScale_lawFamily_discountedExpectedCharge hγ Q hs0 hst hfin, ?_⟩
  exact ne_top_of_le_ne_top hbt (iSup_le hb)

end CountableSkeleton

end PricedGrammars
