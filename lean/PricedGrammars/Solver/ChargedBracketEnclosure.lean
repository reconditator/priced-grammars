/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# Enclosing the pricing output between two states

The pricing output at a state `Γ̄` is `P(p∣R) = m_p·Γ̄(R)/(n_R·γ_{Γ̄}(p))`:
increasing in the state's value at the rule through the numerator and decreasing in the
production charge through the denominator. A pair of states enclosing the state `Γ̄`,
`y ≤ Γ̄ ≤ x`, therefore encloses the output between two formulas that do not mention `Γ̄` at all —
the numerator read at `y` against the production charge read at `x` below, the numerator read at `x`
against the production charge read at `y` above. This file proves the enclosure, transports it to
the mean matrices, and reads the consequence for the real spectral radius: the upper enclosure
dominates the mean matrix entrywise, so it dominates its radius, and any strictly positive vector it
moves by at most a factor `ϑ` certifies that factor for the mean matrix without ever computing `Γ̄`.

## Main results

* `Skeleton.bracketLower_le_pricingOutput`, `Skeleton.pricingOutput_le_bracketUpper` —
  the two halves of the enclosure, production by production.
* `Skeleton.meanMat_le_bracketMatrix` — the mean matrix is dominated entrywise by the upper
  enclosure's matrix.
* `Skeleton.realRadius_meanMat_le_realRadius_bracketMatrix` — hence the real spectral radii
  compare.
* `Skeleton.realRadius_meanMat_le_of_bracketMatrix_mulVec_le` — a strictly positive vector
  scaled by at most `ϑ` under the upper enclosure certifies `ρ(M) ≤ ϑ`.

## Modeling decisions

* **The enclosing states are the only data**: no fixed-point hypothesis is used for the enclosure
  or for the entrywise domination, only `0 ≤ y`, `y ≤ Γ̄` and `Γ̄ ≤ x`; nonnegativity of `Γ̄` and of
  `x` is derived, not assumed.
* **The charge is positive and the unnormalised shares are positive**, which is what makes every
  production charge strictly positive and every denominator harmless; no share normalisation is
  needed.
* **The output is only read**, never edited: the enclosure is a pair of inequalities about the
  `pricingOutput`, and no row of numbers is reweighted or normalised anywhere here.
* **The empty rule type is carried** in the radius comparison, where both radii are `0`; the
  Collatz–Wielandt certificate names a strictly positive vector and therefore asks for a nonempty
  rule type, without which the conclusion `ρ(M) ≤ ϑ` would assert `0 ≤ ϑ` for an arbitrary `ϑ`.

## Scope

Only the upper enclosure is used spectrally: the lower enclosure is proved but no lower bound on
the radius is derived from it. Nothing here claims the enclosure is tight away from `y = Γ̄ = x`,
bounds the gap between the two enclosures, or relates `ϑ` to any particular choice of test vector.

## Tags

pricing output, bracket, mean matrix, Perron monotonicity, Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The enclosure of the output -/

/-- **The lower enclosure of the pricing output**: from `0 ≤ y`, `y ≤ Γ ≤ x`, `m_p·y(R)/(n_R·γ_x(p))
≤ P(p∣R)`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem bracketLower_le_pricingOutput (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyΓ : ∀ S, y S ≤ Γ S) (hΓx : ∀ S, Γ S ≤ x S)
    (R : V) (p : G.Production R) : G.bracketLower γ m y x R p ≤ G.pricingOutput γ m Γ R p := by
  have hΓ0 : ∀ S, 0 ≤ Γ S := fun S => le_trans (hy S) (hyΓ S)
  have hx0 : ∀ S, 0 ≤ x S := fun S => le_trans (hΓ0 S) (hΓx S)
  have hwΓ : 0 < G.prodCharge γ Γ p := prodCharge_pos_of_pos_charge hγ hΓ0 p
  have hwx : 0 < G.prodCharge γ x p := prodCharge_pos_of_pos_charge hγ hx0 p
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    have hpos : 0 < G.n R := Fintype.card_pos_iff.2 ⟨p⟩
    exact_mod_cast hpos
  rw [bracketLower_apply, pricingOutput_apply,
    div_le_div_iff₀ (mul_pos hn hwx) (mul_pos hn hwΓ)]
  have h1 : m R p * y R ≤ m R p * Γ R := mul_le_mul_of_nonneg_left (hyΓ R) (hm R p).le
  have h2 : (G.n R : ℝ) * G.prodCharge γ Γ p ≤ (G.n R : ℝ) * G.prodCharge γ x p :=
    mul_le_mul_of_nonneg_left (prodCharge_mono hΓx p) hn.le
  have h3 : 0 ≤ m R p * y R := mul_nonneg (hm R p).le (hy R)
  exact mul_le_mul h1 h2 (mul_pos hn hwΓ).le (le_trans h3 h1)

/-- **The upper enclosure of the pricing output**: from `0 ≤ y`, `y ≤ Γ ≤ x`, `P(p∣R) ≤
m_p·x(R)/(n_R·γ_y(p))`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem pricingOutput_le_bracketUpper (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyΓ : ∀ S, y S ≤ Γ S) (hΓx : ∀ S, Γ S ≤ x S)
    (R : V) (p : G.Production R) : G.pricingOutput γ m Γ R p ≤ G.bracketUpper γ m y x R p := by
  have hΓ0 : ∀ S, 0 ≤ Γ S := fun S => le_trans (hy S) (hyΓ S)
  have hx0 : ∀ S, 0 ≤ x S := fun S => le_trans (hΓ0 S) (hΓx S)
  have hwΓ : 0 < G.prodCharge γ Γ p := prodCharge_pos_of_pos_charge hγ hΓ0 p
  have hwy : 0 < G.prodCharge γ y p := prodCharge_pos_of_pos_charge hγ hy p
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    have hpos : 0 < G.n R := Fintype.card_pos_iff.2 ⟨p⟩
    exact_mod_cast hpos
  rw [bracketUpper_apply, pricingOutput_apply,
    div_le_div_iff₀ (mul_pos hn hwΓ) (mul_pos hn hwy)]
  have h1 : m R p * Γ R ≤ m R p * x R := mul_le_mul_of_nonneg_left (hΓx R) (hm R p).le
  have h2 : (G.n R : ℝ) * G.prodCharge γ y p ≤ (G.n R : ℝ) * G.prodCharge γ Γ p :=
    mul_le_mul_of_nonneg_left (prodCharge_mono hyΓ p) hn.le
  have h3 : 0 ≤ m R p * Γ R := mul_nonneg (hm R p).le (hΓ0 R)
  exact mul_le_mul h1 h2 (mul_pos hn hwy).le (le_trans h3 h1)

/-! ### The enclosure of the mean matrix -/

/-- **The mean matrix is dominated by the upper enclosure's matrix**, entrywise. Here `γ` is a
positive charge, `m` unnormalised shares and `0 ≤ y ≤ Γ ≤ x`. -/
theorem meanMat_le_bracketMatrix (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyΓ : ∀ S, y S ≤ Γ S) (hΓx : ∀ S, Γ S ≤ x S) (R S : V) :
    G.meanMat γ m Γ R S ≤ G.bracketMatrix γ m y x R S := by
  change G.meanMatrix (G.pricingOutput γ m Γ) R S
    ≤ G.meanMatrix (G.bracketUpper γ m y x) R S
  rw [G.meanMatrix_apply, G.meanMatrix_apply]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (pricingOutput_le_bracketUpper hγ hm hy hyΓ hΓx R p)
      (Nat.cast_nonneg _)

/-- **The mean matrix is entrywise nonnegative** at positive unnormalised shares and an enclosed
state. Here `γ` is a positive charge and the state `x` is nonnegative. -/
theorem meanMat_nonneg_of_le (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (R S : V) : 0 ≤ G.meanMat γ m x R S :=
  G.meanMatrix_nonneg
    (fun _ q => chargedPAtShares_nonneg (fun U r => (hm U r).le) hx
      (fun _ r => (prodCharge_pos_of_pos_charge hγ hx r).le) q) R S

/-- **The upper enclosure's matrix is entrywise nonnegative** at unnormalised shares and nonnegative
enclosing states. Here `γ` is a positive charge. -/
theorem bracketMatrix_nonneg (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hx : ∀ S, 0 ≤ x S) (R S : V) :
    0 ≤ G.bracketMatrix γ m y x R S :=
  G.meanMatrix_nonneg
    (fun T q => div_nonneg (mul_nonneg (hm T q).le (hx T))
      (mul_nonneg (Nat.cast_nonneg _) (prodCharge_pos_of_pos_charge hγ hy q).le)) R S

section Radius

variable [DecidableEq V]

/-- **Perron monotonicity through the enclosure**: the real spectral radius of the mean matrix is at
most that of the upper enclosure's matrix. Here `γ` is a positive charge, `m` unnormalised shares
and `0 ≤ y ≤ Γ ≤ x`. -/
theorem realRadius_meanMat_le_realRadius_bracketMatrix (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyΓ : ∀ S, y S ≤ Γ S)
    (hΓx : ∀ S, Γ S ≤ x S) :
    Matrix.realRadius (G.meanMat γ m Γ) ≤ Matrix.realRadius (G.bracketMatrix γ m y x) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, Matrix.realRadius_eq_zero_of_isEmpty]
  · exact Matrix.realRadius_mono
      (meanMat_nonneg_of_le hγ hm (fun S => le_trans (hy S) (hyΓ S)))
      (meanMat_le_bracketMatrix hγ hm hy hyΓ hΓx)

/-- **A spectral certificate that never mentions the enclosed state**: a strictly positive vector
that the upper enclosure's matrix scales by at most `ϑ` certifies `ρ(M) ≤ ϑ` for the mean matrix.
Here `γ` is a positive charge, `m` is a vector of unnormalised shares, `y` is nonnegative and the
state `Γ` lies between `y` and `x`. -/
theorem realRadius_meanMat_le_of_bracketMatrix_mulVec_le [Nonempty V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyΓ : ∀ S, y S ≤ Γ S)
    (hΓx : ∀ S, Γ S ≤ x S) (z : V → ℝ) (ϑ : ℝ) (hz : ∀ R, 0 < z R)
    (hbz : ∀ R, (G.bracketMatrix γ m y x *ᵥ z) R ≤ ϑ * z R) :
    Matrix.realRadius (G.meanMat γ m Γ) ≤ ϑ := by
  have hΓ0 : ∀ S, 0 ≤ Γ S := fun S => le_trans (hy S) (hyΓ S)
  have hx0 : ∀ S, 0 ≤ x S := fun S => le_trans (hΓ0 S) (hΓx S)
  have hbnn : ∀ i j, 0 ≤ G.bracketMatrix γ m y x i j := bracketMatrix_nonneg hγ hm hy hx0
  have hϑ : 0 ≤ ϑ := by
    rcases le_or_gt 0 ϑ with hpos | hneg
    · exact hpos
    have h0 : 0 ≤ (G.bracketMatrix γ m y x *ᵥ z) (Classical.arbitrary V) :=
      Matrix.mulVec_nonneg hbnn (fun j => (hz j).le) _
    have h1 := hbz (Classical.arbitrary V)
    have h2 : ϑ * z (Classical.arbitrary V) < 0 :=
      mul_neg_of_neg_of_pos hneg (hz (Classical.arbitrary V))
    linarith
  refine Matrix.realRadius_le_of_mulVec_le (meanMat_nonneg_of_le hγ hm hΓ0) hz hϑ fun i => ?_
  refine le_trans ?_ (hbz i)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_right (meanMat_le_bracketMatrix hγ hm hy hyΓ hΓx i S) (hz S).le

end Radius

end Skeleton

end PricedGrammars
