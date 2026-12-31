/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalkActiveCharge
import PricedGrammars.Classical.NonnegKernel.ChainPathLawClosedSet
import PricedGrammars.Countable.SecantWalkPreconditionAgreement

/-!
# The secant walk of a skeleton and of its reachable part are one law on paths

At a fixed point `x` of the pricing map and any vector `x′` the kernel of the secant walk of
`(x, x′)` is substochastic at every rule, whatever the charge and the shares: the walk draws by the
pricing output at `x`, whose row sums are at most one at a fixed point, and then steps with total
probability at most one. So the walk of a skeleton at its least fixed point exists at every rule,
on the rules a start reaches and off them. From a rule the start reaches it never leaves the reach,
and it is, as a law on paths, the walk of the skeleton preconditioned at that start.

## Main results

* `CountableSkeleton.isSubstochastic_secantWalkKernel_of_fixed` — at a fixed point `x` in
  `[0, ∞]^V` and any `x′` the kernel of `(x, x′)` is substochastic at every rule; any charge, any
  shares.
* `CountableSkeleton.map_secantWalkLaw_precondition` — where the kernel of a pair is substochastic,
  the walk on the preconditioned skeleton, read back in the skeleton, has the path law of the
  skeleton's own walk.
* `CountableSkeleton.secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge'` — the skeleton's own
  walk of `(Γ̄, x′)`, two solved charges on the reach, at a charge positive on the active
  productions and shares positive and finite on the reach, never stops from a rule of the reach with
  probability `1 − Γ̄/x′`, with nothing asked off the reach.
* `CountableSkeleton.forall_isSolvedCharge_apply_eq_iff_secantWalkLaw` — at a positive charge and
  unnormalised shares, where the least fixed point is a solved charge, the solved charges agree at a
  rule exactly when every secant walk from the least fixed point stops almost surely there.

## Modeling decisions

* The conventions `0 · ∞ = 0`, `x/0 = ∞` at `x ≠ 0` and `x/∞ = 0` of `[0, ∞]` are those of the
  pricing output and of the Doob transform; no value off the reach is assumed positive or finite.

## Scope

* The rules are countable where a path law enters.

## Tags

countable skeleton, secant walk, path law, preconditioning, substochastic
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {s : V}

/-- **At a fixed point the pricing output has row sums at most one**, at every charge and all
shares. -/
theorem tsum_pricingOutput_le_one_of_fixed {x : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) (R : V) : ∑' p, G.pricingOutput γ m x R p ≤ 1 := by
  have h : ∑' p, G.pricingOutput γ m x R p = x R * (x R)⁻¹ := by
    have h1 := congrFun hx R
    rw [chargedPhiAtShares_apply] at h1
    have h2 : (x R)⁻¹ = ∑' p, m R p / G.prodCharge γ x p := by rw [← h1, inv_inv]
    rw [h2, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [h]
  exact ENNReal.mul_inv_le_one _

/-- **The secant walk of a fixed point and any vector is substochastic at every rule**: at a fixed
point `x` in `[0, ∞]^V` of the pricing map and any `x′`, at every charge and all shares. -/
theorem isSubstochastic_secantWalkKernel_of_fixed {x : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) (x' : V → ℝ≥0∞) :
    (G.secantWalkKernel γ m x x').IsSubstochastic := by
  intro R
  have hstep : ∀ p : G.Production R,
      (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x' S) * (G.prodCharge γ x' p)⁻¹ ≤ 1 :=
    fun p => (mul_le_mul' (le_add_self : _ ≤ G.prodCharge γ x' p) le_rfl).trans
      (ENNReal.mul_inv_le_one _)
  calc ∑' S, G.secantWalkKernel γ m x x' R S
      = ∑' S, ∑' p, G.pricingOutput γ m x R p * (x' R * (x' R)⁻¹) *
          ((G.mult R p S : ℝ≥0∞) * x' S * (G.prodCharge γ x' p)⁻¹) := by
        refine tsum_congr fun S => ?_
        rw [secantWalkKernel, NonnegKernel.doobTransform_apply, secantMap, meanMatrix_apply,
          mul_div_assoc, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun p => ?_
        rw [secantRow, pricingOutput_apply]
        simp only [div_eq_mul_inv]
        ring
    _ = ∑' p, ∑' S, G.pricingOutput γ m x R p * (x' R * (x' R)⁻¹) *
          ((G.mult R p S : ℝ≥0∞) * x' S * (G.prodCharge γ x' p)⁻¹) := ENNReal.tsum_comm
    _ ≤ ∑' p, G.pricingOutput γ m x R p := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
            rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]]
        calc _ ≤ G.pricingOutput γ m x R p * 1 * 1 := by
              gcongr
              · exact ENNReal.mul_inv_le_one _
              · exact hstep p
          _ = _ := by rw [mul_one, mul_one]
    _ ≤ 1 := tsum_pricingOutput_le_one_of_fixed hx R

/-- **One walk, as laws on paths**: where the kernel of the pair is substochastic, the secant walk
on the skeleton preconditioned at `s`, from a rule `s` reaches, read back in the skeleton with the
cemetery kept, has the path law of the skeleton's own secant walk. -/
theorem map_secantWalkLaw_precondition [Countable V] {x x' : V → ℝ≥0∞}
    (hK : (G.secantWalkKernel γ m x x').IsSubstochastic) {R : V} (hR : G.Reach s R) :
    ((G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val) ⟨R, hR⟩).map
        (fun ω n => (ω n).map Subtype.val) =
      G.secantWalkLaw γ m x x' R := by
  rw [secantWalkLaw_of_isSubstochastic (isSubstochastic_secantWalkKernel_precondition hK),
    secantWalkLaw_of_isSubstochastic hK]
  exact (congrArg (Measure.map fun ω n => (ω n).map Subtype.val)
    (NonnegKernel.pathLaw_congr (isSubstochastic_secantWalkKernel_precondition hK)
      (hK.restrict {R | G.Reach s R}) (secantWalkKernel_precondition_eq_restrict γ m x x')
      _)).trans
    (NonnegKernel.map_pathLaw_restrict_of_noExit hK
      (fun a b ha hb => secantWalkKernel_eq_zero_of_reach γ m x x' ha hb) ⟨R, hR⟩)

/-- **The gap as the skeleton's own walk, with nothing asked off the reach**: the charge positive
and the shares positive and finite on the rules `s` reaches, `Γ̄` and `x'` solved charges there;
from a rule `R` that `s` reaches the skeleton's own secant walk of `(Γ̄, x')` never stops with
probability `1 − Γ̄(R)/x'(R)`. -/
theorem secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge' [Countable V]
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedChargeOnReach s γ m x') {R : V} (hR : G.Reach s R) :
    G.secantWalkLaw γ m (G.chargedLfp γ m) x' R {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / x' R :=
  secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge_of_isSubstochastic hγ hm hΓ hx'
    (isSubstochastic_secantWalkKernel_of_fixed (chargedPhiAtShares_chargedLfp γ m) x') hR

/-- **Uniqueness at a rule, read by the walks from the least fixed point**: at a positive charge and
unnormalised shares, where the least fixed point is a solved charge, all solved charges take one
value at `R` exactly when the secant walk of `(Γ̄, x')` stops almost surely from `R` for every
solved charge `x'`. -/
theorem forall_isSolvedCharge_apply_eq_iff_secantWalkLaw [Countable V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) (R : V) :
    (∀ x y, G.IsSolvedCharge γ m x → G.IsSolvedCharge γ m y → x R = y R) ↔
      ∀ x', G.IsSolvedCharge γ m x' →
        G.secantWalkLaw γ m (G.chargedLfp γ m) x' R {ω | ∀ n, ω n ≠ none} = 0 :=
  ⟨fun h _ hx' => (eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero hγ hm hΓ hx' R).mp
      (h _ _ hx' hΓ),
    fun h x y hx hy =>
      ((eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero hγ hm hΓ hx R).mpr (h x hx)).trans
        ((eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero hγ hm hΓ hy R).mpr (h y hy)).symm⟩

end CountableSkeleton

end PricedGrammars
