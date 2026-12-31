/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.NonnegKernel.LeftInvariantMeasure

/-!
# A left eigenvector of the mean matrix paired with the expected charge at a share scale

For a row function `Q` on a countable skeleton, a charge `γ` and a share scale `𝔰 ∈ (0, ∞)`, the
expected charge at share scale `𝔰`, `Γ̄^{γ,𝔰}_Q = CountableSkeleton.discountedExpectedCharge γ Q 𝔰`,
solves `d^γ + M_Q Γ̄ = 𝔰 Γ̄`, with `d^γ` the charge per node (`CountableSkeleton.chargePerNode`) and
`M_Q` the mean matrix. A left eigenvector `u` of `M_Q` at `ρ` (`u M_Q = ρ u`) therefore pairs as
`𝔰 ⟨u, Γ̄⟩ = ⟨u, d^γ⟩ + ρ ⟨u, Γ̄⟩`, and `(𝔰 − ρ) ⟨u, Γ̄⟩ = ⟨u, d^γ⟩` where `ρ` and `⟨u, Γ̄⟩` are
finite: the identity of the finite case at countably many rules.

## Main results

* `CountableSkeleton.mul_tsum_mul_discountedExpectedCharge_eq_add` — the additive form, for any
  row function, charge, `𝔰 ∈ (0, ∞)` and left eigenvector.
* `CountableSkeleton.sub_mul_tsum_mul_discountedExpectedCharge` — `(𝔰 − ρ) ⟨u, Γ̄⟩ = ⟨u, d^γ⟩`
  at finite `ρ` and finite `⟨u, Γ̄⟩`.

## Modeling decisions

* The left action of the mean matrix on `u` is `NonnegKernel.transpose (G.meanMatrix Q) • u`; the
  pairing is `Σ_R u(R) Γ̄(R)` in `[0, ∞]`.
* No law is asked of `Q` and no hypothesis of the charge is used: the resolvent equation holds at
  every row function (`CountableSkeleton.isLeast_discountedExpectedCharge`).

## Scope

* The existence and the summability of a left eigenvector are not claimed here: at an
  R-recurrent rule the taboo measure of
  `NonnegKernel.transpose_smul_firstPassageVector_eq_of_isRRecurrent` is one, of total mass the
  taboo row-sum series at `1 / ρ` (`NonnegKernel.tsum_firstPassageVector_transpose`), which may be
  infinite.
* The limit of `(𝔰 − ρ) Γ̄` as `𝔰` decreases to `ρ` is not proved here.

## Tags

countable skeleton, left eigenvector, expected charge, share scale, pairing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The pairing, additive form**: for a left eigenvector `u` of the mean matrix at `ρ` and a
share scale `𝔰 ∈ (0, ∞)`, `𝔰 ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩ + ρ ⟨u, Γ̄^{γ,𝔰}_Q⟩`. -/
theorem mul_tsum_mul_discountedExpectedCharge_eq_add (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {u : V → ℝ≥0∞} {ρ s : ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q) • u = ρ • u) (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    s * ∑' R, u R * G.discountedExpectedCharge γ Q s R =
      ∑' R, u R * G.chargePerNode γ Q R + ρ * ∑' R, u R * G.discountedExpectedCharge γ Q s R :=
  NonnegKernel.mul_tsum_mul_eq_add_of_transpose_smul_eq hu
    (isLeast_discountedExpectedCharge γ Q hs0 hs).1

/-- **The pairing of a left eigenvector with the expected charge at a share scale**: for a left
eigenvector `u` of the mean matrix at a finite `ρ`, a share scale `𝔰 ∈ (0, ∞)` and a finite
pairing, `(𝔰 − ρ) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩`. -/
theorem sub_mul_tsum_mul_discountedExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {u : V → ℝ≥0∞} {ρ s : ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q) • u = ρ • u) (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hρ : ρ ≠ ⊤) (hfin : ∑' R, u R * G.discountedExpectedCharge γ Q s R ≠ ⊤) :
    (s - ρ) * ∑' R, u R * G.discountedExpectedCharge γ Q s R =
      ∑' R, u R * G.chargePerNode γ Q R :=
  NonnegKernel.sub_mul_tsum_mul_eq_of_transpose_smul_eq hu
    (isLeast_discountedExpectedCharge γ Q hs0 hs).1 hρ hfin

end CountableSkeleton

end PricedGrammars
