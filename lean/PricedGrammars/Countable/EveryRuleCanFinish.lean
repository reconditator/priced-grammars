/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.NamedLaw

/-!
# Every rule can finish: the productive skeleton, and the end of the charge tilt

A law under which every rule finishes with positive probability (`q(R) > 0` at every rule) lives
on a productive skeleton: a rule with no finite derivation has finishing probability `0`. At a
strictly positive law the converse holds, so there "every rule can finish" and "a productive
skeleton" are one condition.

Where every rule can finish, with no strict positivity, the charge transform `L_x` is positive at
every `x > 0`, and the expected charge of the charge tilt `Q^{(x)}` tends to that of the
conditioned law `Q_fin` as `x ↑ 1`.

## Main results

* `CountableSkeleton.productive_of_forall_extinctionVector_ne_zero` — any row function with
  `q(R) ≠ 0` at every rule lives on a productive skeleton.
* `CountableSkeleton.IsPositiveLaw.productive_iff_forall_extinctionVector_pos` — at a strictly
  positive law, a productive skeleton iff `q > 0` at every rule.
* `CountableSkeleton.chargeTransform_ne_zero_of_extinctionVector_ne_zero` — any row function,
  `q(R) ≠ 0` and `x ≠ 0`: `L_x(R) ≠ 0`.
* `CountableSkeleton.tendsto_expectedCharge_chargeTiltRows_of_extinctionVector_ne_zero` —
  a law with `q ≠ 0` at every rule: `𝔼_{Q^{(x)}}[Γ] → 𝔼_{Q_fin}[Γ]` as `x ↑ 1`, at every rule.

## Modeling decisions

* "Every rule can finish" is `∀ R, G.extinctionVector Q R ≠ 0` (equivalently `0 <`).
* The expected charge of a row function is `CountableSkeleton.expectedCharge`; the charge
  tilt is `CountableSkeleton.chargeTiltRows`, the conditioned rows
  `CountableSkeleton.extinctionDualRows`.

## Scope

* Where some rule cannot finish the charge tilt and the conditioned rows at that rule are `0/0` and
  not laws (`CountableSkeleton.extinctionDualRows_eq_zero_of_extinctionVector_eq_zero` for the
  conditioned rows); the limit statement is not claimed there.

## Tags

productive, finishing, charge tilt, conditioned law, expected charge
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Every rule can finish ⇒ a productive skeleton**: if the tree total of a row function
is nonzero at every rule, every rule has a finite derivation. -/
theorem productive_of_forall_extinctionVector_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : ∀ R, G.extinctionVector Q R ≠ 0) : G.Productive := fun R =>
  isProductive_of_extinctionVector_ne_zero (h R)

/-- **At a strictly positive law, a productive skeleton is every rule can finish.** -/
theorem IsPositiveLaw.productive_iff_forall_extinctionVector_pos {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) : G.Productive ↔ ∀ R, 0 < G.extinctionVector Q.rows R :=
  ⟨fun hG R => hQ.extinctionVector_pos (hG R),
    fun h => productive_of_forall_extinctionVector_ne_zero fun R => (h R).ne'⟩

/-- **Where a rule can finish, the charge transform at `x ≠ 0` is nonzero there**: some finite
derivation has positive mass, and it carries `x^Γ > 0`. -/
theorem chargeTransform_ne_zero_of_extinctionVector_ne_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V} (hR : G.extinctionVector Q R ≠ 0) {x : ℝ≥0∞}
    (hx : x ≠ 0) : G.chargeTransform γ Q x R ≠ 0 := by
  rw [← tsum_derivMass, Ne, ENNReal.tsum_eq_zero, not_forall] at hR
  obtain ⟨τ, hτ⟩ := hR
  rw [chargeTransform_apply, Ne, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨τ, mul_ne_zero hτ (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hx)
    ENNReal.toReal_nonneg).ne'⟩

/-- **The expected charge of the charge tilt tends to that of the conditioned law** as `x ↑ 1`,
for a law under which every rule can finish (no strict positivity, no other hypothesis):
`𝔼_{Q^{(x)}}[Γ] → 𝔼_{Q_fin}[Γ]` at every rule, in `[0, ∞]`. -/
theorem tendsto_expectedCharge_chargeTiltRows_of_extinctionVector_ne_zero
    (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw}
    (hq0 : ∀ R, G.extinctionVector Q.rows R ≠ 0) (R : V) :
    Tendsto (fun x => G.expectedCharge γ (G.chargeTiltRows γ Q.rows x) R) (𝓝[<] 1)
      (𝓝 (G.expectedCharge γ (G.extinctionDualRows Q.rows) R)) := by
  have hqtop : ∀ R, G.extinctionVector Q.rows R ≠ ⊤ := extinctionVector_ne_top Q
  rw [expectedCharge_extinctionDualRows γ _ hq0 hqtop]
  have hnum := tendsto_tsum_mul_rpow_accumulatedCharge γ
    (fun τ : G.Derivation R => G.derivMass Q.rows τ * τ.accumulatedCharge γ)
  have hden := tendsto_chargeTransform_extinctionVector γ Q.rows R
  refine (ENNReal.Tendsto.div hnum (Or.inr (hq0 R)) hden (Or.inl (hqtop R))).congr' ?_
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ≥0∞), 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [self_mem_nhdsWithin, hpos] with x hx1 hx0
  rw [expectedCharge_chargeTiltRows γ
    (fun S => chargeTransform_ne_zero_of_extinctionVector_ne_zero γ (hq0 S) hx0.ne')
    (chargeTransform_ne_top_of_le_one γ Q (le_of_lt hx1)) R]
  congr 1
  exact tsum_congr fun τ => by ring

end CountableSkeleton

end PricedGrammars
