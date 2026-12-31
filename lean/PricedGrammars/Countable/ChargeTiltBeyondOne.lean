/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt

/-!
# The charge tilt at any parameter where the charge transform is finite and positive

The charge tilt `Q^{(x)}(p|R) = Q(p|R)·x^{γ(p)}·Π_S L_x(S)^{c_p(S)}/L_x(R)` of a law `Q`
(`CountableSkeleton.chargeTiltRows`) is a probability row at every rule where the charge transform
`L_x` is positive and finite, at any `x ∈ [0, ∞]`. The law
`CountableSkeleton.ProperLaw.chargeTiltLaw` is read at `x ≤ 1`, where `L_x ≤ q ≤ 1` gives the
finiteness; beyond `x = 1` the finiteness of `L_x` is a hypothesis. At the unit charge
(`CountableSkeleton.unitCharge`) the accumulated charge of a finite derivation is its number of
nodes, so `L_x` is the size generating function and the law is the size tilt at `x`.

## Main definitions

* `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop` — the charge tilt at `x`, as a law, where
  `L_x` is positive and finite at every rule.

## Main results

* `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop_rows` — its rows are the charge-tilt rows.
* `CountableSkeleton.chargeTransform_ne_top_of_le_one` — for a law, `L_x` is finite at `x ≤ 1`.
* `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop_eq_chargeTiltLaw` — at `x ≤ 1` it is
  `CountableSkeleton.ProperLaw.chargeTiltLaw`, with no finiteness hypothesis.

## Modeling decisions

* **A reading.** The law is read from `Q`, the charge and `x`; nothing installs it, and no share
  vector prices it here.
* **`x ∈ [0, ∞]`** with the hypotheses `0 < L_x(R)` and `L_x(R) ≠ ∞` at every rule; under these
  every row of the charge tilt is a probability row (`CountableSkeleton.tsum_chargeTiltRows`).

## Scope

* Nothing here proves that `L_x` is finite or positive for a given `x > 1`, nor any property
  (finishing, expected size, safety) of the tilted law; those are statements about this object.

## Tags

countable skeleton, charge tilt, size tilt, Esscher tilt, Laplace transform
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge tilt of a law at any `x`**, as a law, where the charge transform `L_x` is
positive and finite at every rule: the row at `R` is
`Q(p|R)·x^{γ(p)}·Π_S L_x(S)^{c_p(S)}/L_x(R)`. At the unit charge it is the size tilt at `x`. -/
def ProperLaw.chargeTiltLawOfNeTop (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (x : ℝ≥0∞) (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) : G.ProperLaw where
  productionLaw R := ⟨G.chargeTiltRows γ Q.rows x R, ENNReal.summable.hasSum_iff.mpr
    (tsum_chargeTiltRows γ Q.rows (h0 R).ne' (htop R))⟩

/-- **The rows of the charge tilt of a law at any `x`**, formed where the charge transform `L_x` is
positive and finite at every rule, are the charge-tilt rows. -/
@[simp]
theorem ProperLaw.chargeTiltLawOfNeTop_rows (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (x : ℝ≥0∞) (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) :
    (Q.chargeTiltLawOfNeTop γ x h0 htop).rows = G.chargeTiltRows γ Q.rows x := rfl

/-- **For a law the charge transform is finite at `x ≤ 1`**: it lies below the finishing
probabilities. -/
theorem chargeTransform_ne_top_of_le_one (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {x : ℝ≥0∞} (hx : x ≤ 1) (R : V) : G.chargeTransform γ Q.rows x R ≠ ⊤ :=
  ne_top_of_le_ne_top (extinctionVector_ne_top Q R)
    (chargeTransform_le_extinctionVector γ Q.rows hx R)

/-- **At `x ≤ 1`, where `L_x` is positive at every rule, the charge tilt at any parameter is
`ProperLaw.chargeTiltLaw`**, its finiteness hypothesis supplied by
`chargeTransform_ne_top_of_le_one`. -/
theorem ProperLaw.chargeTiltLawOfNeTop_eq_chargeTiltLaw (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {x : ℝ≥0∞} (hx : x ≤ 1) (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R) :
    Q.chargeTiltLawOfNeTop γ x h0 (chargeTransform_ne_top_of_le_one γ Q hx) =
      Q.chargeTiltLaw γ hx h0 := rfl

end CountableSkeleton

end PricedGrammars

end
