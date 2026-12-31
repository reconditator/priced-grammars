/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.WeightedHarmonicMean
public import PricedGrammars.Witness.CountableInlinedSizeTailWitness
public import PricedGrammars.Witness.CountableTiltedPricingWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# Pricing at the tilted rows: the harmonic mean, the endpoints and the swap

The equation `CountableSkeleton.TiltedPricingWitness.IsSolution` of pricing at the tilted rows on
`R → a | ⟨R⟩⟨R⟩` is the weighted harmonic mean the charged operator is built from, taken at the
charge-tilt factor. On the one-rule countable skeleton `o → ⟨o⟩⟨o⟩ | a`
(`CountableSkeleton.InlinedSizeTailWitness.branchHalt`) at the unit charge, with shares `σ` on
`⟨o⟩⟨o⟩` and `1 − σ` on `a`, for `x > 0` and `0 ≤ σ ≤ 1`, a real `L > 0` solves it exactly when `L`
is the weighted harmonic mean, with the shares as weights, of the values `x^{γ(p)}·Π_S L^{c_p(S)}` —
the factor of the charge tilt `CountableSkeleton.chargeTiltRows` — in place of the production
charges `γ_x(p)` through the productions, of which the charged operator is the weighted harmonic
mean (`CountableSkeleton.chargedPhiAtShares_apply_eq_weightedHarmonicMean`). Its pricing output
`m_p·L/(x^{γ(p)}Π_S L^{c_p(S)})` is the row `σ/(xL)` on `⟨o⟩⟨o⟩`, `(1 − σ)L/x` on `a`. The module
adds the endpoint shares `σ ∈ {0, 1}` and the swap of the two outputs at any two distinct solutions.

## Main results

All in `PricedGrammars.CountableSkeleton.TiltedPricingWitness`.
* `isSolution_iff_eq_weightedHarmonicMean` — `0 < x`, `0 ≤ σ ≤ 1`: `IsSolution σ x L` iff `L > 0`
  and `L` is the weighted harmonic mean of the charge-tilt factors with the shares as weights.
* `tiltedOutput_branch`, `tiltedOutput_halt` — the pricing output of that mean is
  `σ/(xL)` on `⟨o⟩⟨o⟩` and `(1 − σ)L/x` on `a`.
* `isSolution_zero_iff`, `isSolution_one_iff`, `exists_solution_iff_of_le` — for `x > 0`, the
  endpoint shares `σ = 0` (`L = x`) and `σ = 1` (`L = 1/x`), and existence iff `σ(1 − σ) ≤ x²/4` on
  `[0, 1]`.
* `output_swap` — any two distinct solutions at the same `(σ, x)`, `x > 0`, have swapped outputs.

## Modeling decisions

* The weights are `ENNReal.ofReal σ`, `ENNReal.ofReal (1 − σ)` and the values
  `ENNReal.ofReal x ^ γ(p)·Π_S (ENNReal.ofReal L)^{c_p(S)}` at the unit charge `γ ≡ 1`, read on
  the countable skeleton itself (production `0` is `⟨o⟩⟨o⟩`, production `1` is `a`).
* The charged operator `CountableSkeleton.chargedPhiAtShares` takes the weighted harmonic mean of
  the additive production charges `γ(p) + Σ_S c_p(S) x(S)`; pricing at the tilted rows keeps the
  mean and changes the values to the multiplicative tilt factor, so its solutions are the fixed
  points of this mean; no relation to the fixed points of `CountableSkeleton.chargedPhiAtShares` is
  stated here.

## Scope

* Only this one-rule grammar at the unit charge is treated.

## Tags

witness, charge tilt, pricing, harmonic mean, Harris dual
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars.CountableSkeleton.TiltedPricingWitness

open InlinedSizeTailWitness

/-- The shares `(σ, 1 − σ)` on `(⟨o⟩⟨o⟩, a)` of the one-rule skeleton, in `[0, ∞]`, a negative entry
as `0`. -/
def tiltedShares (σ : ℝ) : branchHalt.Production () → ℝ≥0∞ :=
  fun p => ENNReal.ofReal (![σ, 1 - σ] p)

/-- The charge-tilt factor `x^{γ(p)}·Π_S L^{c_p(S)}` at the unit charge, at the value `L` of the
rule of `o → ⟨o⟩⟨o⟩ | a`, with `x` and `L` read in `[0, ∞]`, a negative one as `0`. -/
def tiltFactor (x L : ℝ) : branchHalt.Production () → ℝ≥0∞ :=
  fun p => ENNReal.ofReal x ^ (branchHalt.unitCharge () p : ℝ) *
    (branchHalt.mult () p).prod fun _ k => ENNReal.ofReal L ^ k

theorem tiltFactor_branch (x L : ℝ) :
    tiltFactor x L 0 = ENNReal.ofReal x * ENNReal.ofReal L ^ 2 := by
  rw [tiltFactor, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
  simp [unitCharge]

theorem tiltFactor_halt (x L : ℝ) : tiltFactor x L 1 = ENNReal.ofReal x := by
  rw [tiltFactor, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
  simp [unitCharge]

/-- **Pricing at the tilted rows is the harmonic mean of the tilt factors**: for `0 < x` and
`0 ≤ σ ≤ 1`, `L` solves the tilted pricing equation iff `L > 0` and `L` is the weighted harmonic
mean, with the shares `(σ, 1 − σ)` as weights, of the charge-tilt factors `x^{γ(p)}Π_S L^{c_p(S)}`
at the unit charge. -/
theorem isSolution_iff_eq_weightedHarmonicMean {σ x L : ℝ} (hx : 0 < x) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    IsSolution σ x L ↔
      0 < L ∧ ENNReal.ofReal L =
        ENNReal.weightedHarmonicMean (tiltedShares σ) (tiltFactor x L) := by
  unfold IsSolution
  refine and_congr_right fun hL => ?_
  rw [ENNReal.weightedHarmonicMean_def, tsum_fintype]
  change _ ↔ _ = (∑ p : Fin 2, tiltedShares σ p / tiltFactor x L p)⁻¹
  rw [Fin.sum_univ_two, tiltFactor_branch, tiltFactor_halt, tiltedShares, tiltedShares]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos : 0 < σ / (x * L ^ 2) + (1 - σ) / x := by
    rcases hσ0.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by linarith) hx.le)
    · rw [← h]
      simp only [zero_div, sub_zero, zero_add]
      positivity
  rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos hx,
    ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hx.le),
    ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_eq_ofReal_iff hL.le (by positivity)]
  constructor
  · intro h
    rw [add_comm, ← h, inv_inv]
  · intro h
    have h' := congrArg (·⁻¹) h
    simp only [inv_inv] at h'
    rw [h', add_comm]

/-- **The pricing output on `⟨o⟩⟨o⟩`** at a value `L`: share times `L` over the tilt factor is
`σ/(xL)`, for `x > 0`, `L > 0` and `σ ≥ 0`. -/
theorem tiltedOutput_branch {σ x L : ℝ} (hx : 0 < x) (hL : 0 < L) (hσ0 : 0 ≤ σ) :
    tiltedShares σ 0 * ENNReal.ofReal L / tiltFactor x L 0 = ENNReal.ofReal (σ / (x * L)) := by
  rw [tiltFactor_branch, tiltedShares]
  simp only [Matrix.cons_val_zero]
  rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul hσ0,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **The pricing output on `a`** at a value `L`: share times `L` over the tilt factor is
`(1 − σ)L/x`, for `x > 0` and `σ ≤ 1`. -/
theorem tiltedOutput_halt {σ x L : ℝ} (hx : 0 < x) (hσ1 : σ ≤ 1) :
    tiltedShares σ 1 * ENNReal.ofReal L / tiltFactor x L 1 =
      ENNReal.ofReal ((1 - σ) * L / x) := by
  rw [tiltFactor_halt, tiltedShares]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_div_of_pos hx]

/-- **At the share `σ = 0` the only solution is `L = x`**, for `x > 0`. -/
theorem isSolution_zero_iff {x L : ℝ} (hx : 0 < x) : IsSolution 0 x L ↔ L = x := by
  rw [isSolution_iff hx]
  constructor
  · rintro ⟨hL, h⟩
    have : L * (L - x) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · rintro rfl
    exact ⟨hx, by ring⟩

/-- **At the share `σ = 1` the only solution is `L = 1/x`**, for `x > 0`. -/
theorem isSolution_one_iff {x L : ℝ} (hx : 0 < x) : IsSolution 1 x L ↔ L = x⁻¹ := by
  rw [isSolution_iff hx]
  constructor
  · rintro ⟨hL, h⟩
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · rintro rfl
    refine ⟨inv_pos.2 hx, ?_⟩
    field_simp
    ring

/-- **Existence on the closed interval of shares**: for `0 ≤ σ ≤ 1` and `x > 0` a positive
solution exists iff `σ(1 − σ) ≤ x²/4` (both endpoints included). -/
theorem exists_solution_iff_of_le {σ x : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hx : 0 < x) :
    (∃ L, IsSolution σ x L) ↔ σ * (1 - σ) ≤ x ^ 2 / 4 := by
  rcases hσ0.lt_or_eq with h0 | h0
  · rcases hσ1.lt_or_eq with h1 | h1
    · exact exists_solution_iff h0 h1 hx
    · subst h1
      exact ⟨fun _ => by nlinarith, fun _ => ⟨x⁻¹, (isSolution_one_iff hx).2 rfl⟩⟩
  · subst h0
    exact ⟨fun _ => by nlinarith, fun _ => ⟨x, (isSolution_zero_iff hx).2 rfl⟩⟩

/-- **Two distinct solutions have swapped outputs**: if `L₁ ≠ L₂` both solve the equation at
`(σ, x)` with `x > 0`, the output on `a` at `L₂` is the output on `⟨R⟩⟨R⟩` at `L₁` (a law and its
Harris dual). -/
theorem output_swap {σ x L₁ L₂ : ℝ} (hx : 0 < x) (h₁ : IsSolution σ x L₁)
    (h₂ : IsSolution σ x L₂) (hne : L₁ ≠ L₂) : (1 - σ) * L₂ / x = σ / (x * L₁) := by
  obtain ⟨hL₁, e₁⟩ := (isSolution_iff hx).1 h₁
  obtain ⟨hL₂, e₂⟩ := (isSolution_iff hx).1 h₂
  have hsub : (L₁ - L₂) * ((1 - σ) * (L₁ + L₂) - x) = 0 := by linear_combination e₁ - e₂
  have hsum : (1 - σ) * (L₁ + L₂) = x := by
    rcases mul_eq_zero.1 hsub with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have hprod : (1 - σ) * L₁ * L₂ = σ := by nlinarith
  field_simp
  nlinarith

end PricedGrammars.CountableSkeleton.TiltedPricingWitness

end
