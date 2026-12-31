/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.DiscountedRootChoice
import PricedGrammars.Countable.PointedRootChoice

/-!
# The dial's copy under its tree law: the expected charge from `(R, 0)` is `Γ̄^{γ,𝔰}_Q(R)`

The dial's copy `G^{[∞]}` (`CountableSkeleton.depthUnrolled`) has the rules `(R, k)`, the copied
law (`CountableSkeleton.ProperLaw.depthUnrolled`) and the level-scaled charge
`γ(p)·𝔰^{−(k+1)}` at level `k` (`CountableSkeleton.depthUnrolledCharge`). Under the tree law of the
copied law from `(R, 0)`, the expected total charge of the derivation, finished or not, is the
copy's expected charge at `(R, 0)` (`CountableSkeleton.lintegral_tsum_sum_generation_charge` on
the copy), which is `Γ̄^{γ,𝔰}_Q(R)` (`CountableSkeleton.expectedCharge_depthUnrolled`).

## Main results

* `CountableSkeleton.lintegral_tsum_sum_generation_depthUnrolledCharge` — countable rules, a
  proper law, any charge and `𝔰 ∈ (0, ∞)`: the expectation over a derivation of the copy from
  `(R, 0)` of `Σ_u γ^{[∞]}(p_u)` is `Γ̄^{γ,𝔰}_Q(R)`, in `[0, ∞]`.
* `CountableSkeleton.lintegral_indicator_root_mul_tsum_sum_generation_depthUnrolledCharge` — the
  same on the trees whose root applies `p`: `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)/𝔰`.

## Modeling decisions

* The derivation of the copy is a tree of the copy's tree law (`ProperLaw.productionArrayLaw` of
  `ProperLaw.depthUnrolled`); the sum runs over all its nodes, generation by generation.

## Scope

* Only the start `(R, 0)` at level zero is read; `𝔰` is finite and positive.

## Tags

countable skeleton, dial, copy, tree law, expected charge
-/

@[expose] public section

noncomputable section

open MarkedGaltonWatson
open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The dial's copy under its tree law.** For a proper law `Q`, a charge `γ` and `𝔰 ∈ (0, ∞)`,
the expectation, under the tree law of the copied law from `(R, 0)`, of the total level-scaled
charge `Σ_u γ(p_u)𝔰^{−(level(u)+1)}` of the copy's derivation is `Γ̄^{γ,𝔰}_Q(R)`. -/
theorem lintegral_tsum_sum_generation_depthUnrolledCharge [Countable V] (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0) (R : V) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation G.depthUnrolled.mult n (R, 0) ω,
        (G.depthUnrolledCharge γ s (typeAt (R, 0) u) (markAt (R, 0) ω u) : ℝ≥0∞)
        ∂Q.depthUnrolled.productionArrayLaw =
      G.discountedExpectedCharge γ Q.rows s R := by
  rw [lintegral_tsum_sum_generation_charge, ProperLaw.depthUnrolled_rows,
    expectedCharge_depthUnrolled γ hs, pow_zero, one_mul]

open Classical in
/-- **The root marginal on the dial's copy.** For a proper law `Q`, a charge `γ`, `𝔰 ∈ (0, ∞)` and
a production `p` of `R`, the expectation, under the tree law of the copied law from `(R, 0)`, of the
total level-scaled charge on the trees whose root applies `p` is `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)/𝔰`. -/
theorem lintegral_indicator_root_mul_tsum_sum_generation_depthUnrolledCharge [Countable V]
    (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0) (R : V)
    (p : G.Production R) :
    ∫⁻ ω, (if markAt (R, 0) ω [] = p then 1 else 0) *
        ∑' n, ∑ u ∈ generation G.depthUnrolled.mult n (R, 0) ω,
          (G.depthUnrolledCharge γ s (typeAt (R, 0) u) (markAt (R, 0) ω u) : ℝ≥0∞)
        ∂Q.depthUnrolled.productionArrayLaw =
      Q.rows R p * G.prodChargeAtDiscounted γ Q.rows s R p / s := by
  have h := lintegral_indicator_root_mul_tsum_inv_pow_mul_sum_generation_charge
    (G := G.depthUnrolled) Q.depthUnrolled (G.depthUnrolledCharge γ s) 1 (R, 0) p
  simp only [inv_one, one_pow, one_mul, div_one] at h
  have e1 : G.depthUnrolled.prodChargeAtDiscounted (G.depthUnrolledCharge γ s)
      Q.depthUnrolled.rows 1 (R, 0) p =
      (s : ℝ≥0∞)⁻¹ * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) p := by
    change G.depthUnrolled.prodCharge _ (G.depthUnrolled.discountedExpectedCharge _ _ 1) _ = _
    rw [discountedExpectedCharge_one, ProperLaw.depthUnrolled_rows,
      expectedCharge_depthUnrolled_eq γ hs]
    exact (prodCharge_depthUnrolled_levelScaled γ hs _ R 0 p).trans (by rw [zero_add, pow_one])
  have e2 : Q.depthUnrolled.rows (R, 0) p = Q.rows R p := by
    rw [ProperLaw.depthUnrolled_rows]; rfl
  rw [h, e1, e2, prodChargeAtDiscounted_apply, div_eq_mul_inv]
  ring

end CountableSkeleton

end PricedGrammars
