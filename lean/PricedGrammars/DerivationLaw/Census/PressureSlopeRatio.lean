/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Census.PressureWeightForm

/-!
# The pressure per unit grade, and the slope it settles to

The pressure `𝒫(β)` of a row assignment at a start rule is the exponential growth rate of the
grade sums `S_n(β) = Σ_{|τ| = n} w(τ)^β`. This file reads one monotonicity about it that
convexity does not supply at the rows of a priced law, and derives the consequence the
tangent bounds need: **the pressure per unit grade `𝒫(β)/β` is non-increasing on the positive
grades**, so it converges as the grade grows without bound, and the pressure stays above the
linear function that limit determines.

The mechanism is elementary and belongs to the grade sums, not to the growth rate. A grade sum is
a sum of powers of one family of weights, and raising such a sum to a power at least one dominates
the sum of the raised terms — each term is at most the whole sum, so the excess power of each term
is at most the excess power of the sum. That is the inequality `S_n(β₂) ≤ S_n(β₁)^{β₂/β₁}` for
`0 < β₁ ≤ β₂`, the monotonicity of the power means of a fixed family in their order. Growth rates
respect it: the growth rate of a real power is that power times the growth rate, so
`𝒫(β₂) ≤ (β₂/β₁)·𝒫(β₁)`, which is the ratio statement. The power-mean inequality and its
growth-rate form are lemmas of other modules (`ENNReal.tsum_rpow_le_rpow_tsum`, of `RpowSums`;
`PressureSlopeRatio.gradedSum_le_rpow_gradedSum`, `PressureSlopeRatio.gradedPressure_le_mul_div`,
of `GradedMass`).

The limit is then forced: the ratio is non-increasing, and a production floor keeps the pressure
above `β·log q_min` (`Skeleton.coe_le_pressure`, of `PressureWeightForm`), so the ratio is
bounded below by `log q_min` and converges to its infimum.
Because the limit is an infimum and not merely a limit, every positive grade satisfies
`β·b_∞ ≤ 𝒫(β)` — the pressure dominates its own asymptote. That is exactly the hypothesis the
convex-analysis bounds on the tangent intercept carry and do not prove, since it is false for a
general convex non-increasing function (a function falling to `-∞` sublinearly has its asymptote
above it), and it is what makes the tangent intercept nonnegative.

## Main results

* `Skeleton.realPressure_div_le_div` — the pressure per unit grade is non-increasing on the
  positive grades: `𝒫(β₂)/β₂ ≤ 𝒫(β₁)/β₁` for `0 < β₁ ≤ β₂`, at priced rows on a
  skeleton with a cycle in the reach.
* `Skeleton.exists_asymptSlope` — under the same hypotheses, the pressure per unit grade converges,
  and its limit is a lower bound for it: `β·b_∞ ≤ 𝒫(β)` at every positive grade.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms or edits a law: the rows are the caller's, the grade
  sums are the ones the census already defines, and the only quantity read off the rows is their
  least output, which the pricing fixes.
* **Where the hypotheses sit.** The power-mean inequality used here (in `GradedMass`) is stated for
  an arbitrary offspring law and needs no floor, no finiteness and no positivity. The floor and
  the reachable cycle enter only where the growth rate is read in `ℝ`, which is where they are
  needed to know it is finite.
* **The limit is an infimum.** The asymptotic slope is produced as the infimum of the ratio rather
  than as an abstract limit, because the two statements that consume it — the pressure dominating
  its asymptote, and the mass gap being nonnegative — are statements about the infimum.

## Scope

1. **No differentiability.** Nothing here differentiates the pressure or identifies the limit of
   the ratio with a limit of slopes; the comparison with the one-sided derivatives is convexity's
   business and is done where those derivatives live.
2. **Positive grades only.** The ratio statement is about `β > 0`; at `β = 0` the ratio is not the
   quantity of interest and nothing is claimed about negative grades.
3. **No rate.** The convergence of the ratio carries no speed, and no claim is made that the
   asymptote is attained or approached at any particular order.
4. **The floor is the least output.** The lower bound uses the least output of the assignment as
   its floor; no claim is made that it is the best floor or that the bound is sharp.
5. **A cycle-free reach is excluded, not described.** Where no cycle is reachable the growth rate
   is the constant `⊥` and its real reading is junk; every statement read in `ℝ` carries the
   reachable cycle as a hypothesis.

## Tags

skeleton, pressure, power mean, asymptotic slope, grade sum, production floor
-/

@[expose] public section

open Filter Set

open scoped Topology ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw ConvexPressure PressureWeightForm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The affine lower bound on the pressure -/

/-! ### The pressure per unit grade -/

/-- **The pressure per unit grade is non-increasing on the positive grades**, read as the inequality
between two grades. Here `Q` is priced rows and a cyclic component is reachable from `s`. -/
theorem realPressure_div_le_div [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : β₁ ≤ β₂) :
    G.realPressure Q s β₂ / β₂ ≤ G.realPressure Q s β₁ / β₁ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have h₂0 : 0 < β₂ := lt_of_lt_of_le h₁ h₂
  have hkey : G.realPressure Q s β₂ ≤ β₂ / β₁ * G.realPressure Q s β₁ := by
    have h := PressureSlopeRatio.gradedPressure_le_mul_div (G.rowsLaw Q hQp) h₁ h₂ s
    rw [← G.pressure_eq_gradedPressure Q hQp s β₂, ← G.pressure_eq_gradedPressure Q hQp s β₁,
      ← coe_realPressure hQ hcyc β₂, ← coe_realPressure hQ hcyc β₁,
      ← EReal.coe_mul] at h
    exact_mod_cast h
  have hne : β₁ ≠ 0 := ne_of_gt h₁
  have heq : β₂ / β₁ * G.realPressure Q s β₁ * β₁ = β₂ * G.realPressure Q s β₁ := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hkey h₁.le
  rw [heq] at hmul
  rw [div_le_div_iff₀ h₂0 h₁]
  linarith

/-! ### The asymptotic slope -/

/-- **The pressure per unit grade converges, and the pressure dominates the line its limit
determines.** The ratio is non-increasing and bounded below by the logarithm of the least output, so
it converges to its infimum; being the infimum, the limit satisfies `β·b_∞ ≤ 𝒫(β)` at every positive
grade. That domination is not a consequence of convexity — a convex non-increasing function may fall
below its own asymptote — and it is what the tangent bounds need. Here `Q` is priced rows and
a cyclic component is reachable from `s`. -/
theorem exists_asymptSlope [Nonempty ((R : V) × G.Production R)] {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ binf : ℝ, Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 binf) ∧
      ∀ β : ℝ, 0 < β → β * binf ≤ G.realPressure Q s β := by
  have hmax1 : ∀ x : ℝ, (1 : ℝ) ≤ max x 1 := fun x => le_max_right x 1
  have hmax0 : ∀ x : ℝ, (0 : ℝ) < max x 1 := fun x => lt_of_lt_of_le zero_lt_one (hmax1 x)
  have hanti : Antitone fun x : ℝ => G.realPressure Q s (max x 1) / max x 1 := fun x y hxy =>
    realPressure_div_le_div hQ hcyc (hmax0 x) (max_le_max hxy le_rfl)
  have hval : ∀ x : ℝ, 1 ≤ x →
      (fun y : ℝ => G.realPressure Q s (max y 1) / max y 1) x = G.realPressure Q s x / x := by
    intro x hx
    simp only [max_eq_left hx]
  have hbdd : BddBelow (Set.range fun x : ℝ => G.realPressure Q s (max x 1) / max x 1) := by
    refine ⟨Real.log (G.leastCharge Q), ?_⟩
    rintro y ⟨x, hx⟩
    have hle := mul_log_leastCharge_le_realPressure hQ hcyc (max x 1)
    rw [abs_of_pos (hmax0 x)] at hle
    have hy : y = G.realPressure Q s (max x 1) / max x 1 := hx.symm
    rw [hy, le_div_iff₀ (hmax0 x), mul_comm]
    exact hle
  refine ⟨⨅ x, G.realPressure Q s (max x 1) / max x 1, ?_, ?_⟩
  · refine (tendsto_atTop_ciInf hanti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx using hval x hx
  · intro β hβ
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hkey : (⨅ x, G.realPressure Q s (max x 1) / max x 1) ≤ G.realPressure Q s β / β := by
      rcases le_or_gt 1 β with hβ1 | hβ1
      · exact (ciInf_le hbdd β).trans (le_of_eq (hval β hβ1))
      · exact ((ciInf_le hbdd 1).trans (le_of_eq (hval 1 le_rfl))).trans
          (realPressure_div_le_div hQ hcyc hβ hβ1.le)
    have hcancel : β * (G.realPressure Q s β / β) = G.realPressure Q s β := by field_simp
    linarith [mul_le_mul_of_nonneg_left hkey hβ.le]

end Skeleton

end PricedGrammars
