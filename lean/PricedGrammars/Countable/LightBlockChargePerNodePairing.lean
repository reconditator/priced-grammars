/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LightBlock

/-!
# The pairing of a summable vector with the charge per node under a charge ceiling is finite

At a proper law and a charge `γ ≤ C`, the charge per node `d^γ_Q(R) = Σ_p Q(p|R) γ(p)` is at most
`C` at every rule, so the pairing `⟨u, d^γ_Q⟩ = Σ_R u(R) d^γ_Q(R)` of any nonnegative vector `u` is
at most `C · Σ_R u(R)`. At a law that is light-block at `o` with finitely many productions at every
rule, the left eigenvector `u` at the local rate (the first-passage vector to `o` of the transposed
mean matrix) is summable
(`CountableSkeleton.IsLightBlock.tsum_firstPassageVector_transpose_ne_top`), so its pairing with the
charge per node is finite.

## Main results

* `CountableSkeleton.tsum_mul_chargePerNode_le_of_ceiling` — a proper law, a charge ceiling `C`,
  any `u ≥ 0`: `⟨u, d^γ_Q⟩ ≤ C · Σ u`.
* `CountableSkeleton.IsLightBlock.tsum_firstPassageVector_transpose_mul_chargePerNode_ne_top` —
  finitely many productions at every rule, light-block at `o`, a charge ceiling: the pairing of the
  left eigenvector with the charge per node is finite.

## Modeling decisions

* The charge per node is `CountableSkeleton.chargePerNode`; the left eigenvector is
  `(M_Q)ᵀ.firstPassageVector o (1/ρ_loc(o))`, as in
  `CountableSkeleton.IsLightBlock.sub_mul_tsum_firstPassageVector_mul_discountedExpectedCharge`.

## Scope

* A ceiling on the charge is assumed.

## Tags

countable skeleton, light block, left eigenvector, charge per node, charge ceiling
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge per node pairing under a charge ceiling.** At a proper law and a charge at most
`C`, the pairing of any nonnegative vector `u` with the charge per node is at most `C · Σ u`. -/
theorem tsum_mul_chargePerNode_le_of_ceiling (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0}
    {C : ℝ≥0} (hC : ∀ R (p : G.Production R), γ R p ≤ C) (u : V → ℝ≥0∞) :
    ∑' R, u R * G.chargePerNode γ Q.rows R ≤ C * ∑' R, u R := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun R => ?_
  have h := chargePerNode_le_of_ceiling Q hC R
  rw [chargePerNode_unitCharge, Pi.one_apply, mul_one] at h
  rw [mul_comm (C : ℝ≥0∞)]
  exact mul_le_mul_right h _

/-- **The left eigenvector's pairing with the charge per node.** With finitely many productions at
every rule, at a law light-block at `o` and a charge with a ceiling, the pairing of the left
eigenvector at the local rate with the charge per node is finite. -/
theorem IsLightBlock.tsum_firstPassageVector_transpose_mul_chargePerNode_ne_top
    (hrow : G.HasFiniteProductions) {Q : G.ProperLaw} {o : V} (hlb : G.IsLightBlock Q.rows o)
    {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0} (hC : ∀ R (p : G.Production R), γ R p ≤ C) :
    ∑' R, (G.meanMatrix Q.rows).transpose.firstPassageVector o (G.localRate Q.rows o)⁻¹ R *
      G.chargePerNode γ Q.rows R ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hlb.tsum_firstPassageVector_transpose_ne_top hrow))
    (tsum_mul_chargePerNode_le_of_ceiling Q hC _)

end CountableSkeleton

end PricedGrammars
