/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.PricingLumping
public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Countable.SoftmaxProfile
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestrictionDerivations

/-!
# The one-rule loop against the pricing statements of productive skeletons

The loop `o → ⟨o⟩` (`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) at the unit charge
and the share `1` (`CountableSkeleton.ProductiveSkeletonNeededWitness.loopShares`) meets the
following hypotheses on the charge and the shares: a charge floor (so a per-rule floor), the rule
floor (RF), a share profile, path divergence, finitely many rules (so the well-founded class), one
production per rule. It is not productive. Its charged operator is `x ↦ 1 + x`, which has no finite
fixed point: the least fixed point is `∞`, no solved charge exists, the iterates from `0` and from
`∞` both read `∞`, and the pricing output at the least fixed point is the zero row (its chart is the
zero row function, the rows of no law). The profile is exact: the harmonic part at `∞` of the zero
mean matrix is zero.

From these facts each refutation below denies the conclusion of one statement proved on productive
skeletons while every other hypothesis of that statement holds: the least fixed point as the one
solved charge, the safe pricing of a share profile (rows of mass one, a finite least fixed point,
finishing, the one-step identity), the charts onto the laws of finite expected charge, the bounded
profiles on finitely many rules, the lumpable pricing, and the productive truncations.

## Main results

* `loop_facts` — the loop's pricing facts: (RF), path divergence, a per-rule floor, the least fixed
  point `∞`, no solved charge, the zero chart, an exact profile.
* `loop_not_forall_isSolvedCharge_iff_eq_chargedLfp` — "the solved charges are exactly the least
  fixed point" fails; `loop_not_isSolvedCharge_chargedLfp` — the least fixed point is no solved
  charge; `loop_not_existsUnique_iff_iterates_eq` — "one solved charge iff the iterates from `0`
  and `∞` agree" fails.
* `loop_tsum_chart_ne_one`, `loop_chargedLfp_eq_top`, `loop_not_isFinishing`,
  `loop_ranking_identity_fails` — the four safe-pricing readings fail; `loop_mixture_eq`,
  `loop_softmaxShare_eq`, `loop_rowAssembly_eq` — the mixed, assembled and softmax shares are the
  loop's shares.
* `loop_chart_not_mapsTo` — the chart and the chart at share scale `1` send a share profile to no
  law's rows; `loop_image_chart_ne` — the image of the chart is not the rows of the laws of finite
  expected charge.
* `loop_boundedChargeProfiles_ne`, `loop_isPricingLumpable_not_bounded` — the bounded profiles
  are not all share profiles, also at a lumpable pricing.
* `loop_not_isProductiveWithin`, `loop_not_mem_truncationKept` — no rule becomes productive
  within any level, and no production is kept.

## Modeling decisions

* The loop, its law and its share are those of the modules
  `PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness` and
  `PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness`; its least fixed point `∞` is
  `CountableSkeleton.ProductiveSkeletonNeededWitness.loop_not_mem_boundedChargeProfiles`.
* The pricing output at `∞` is `1·∞/(1 + ∞) = 0` in `[0, ∞]`: the zero row, not a law.
* A refutation states the failing conclusion as a negation, beside the hypotheses that hold; the
  statement it bounds is named in its docstring as mathematics.

## Scope

A witness: one skeleton, one charge, one share. Where a statement's conclusion holds on the loop
(the rescaled productive truncations' convergence: both sides `∞`) no theorem is stated. Nothing
here is a result about every admissible grammar.

## Tags

witness, countable skeleton, loop, productive, solved charge, least fixed point, chart, safe pricing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopPricingReadingsWitness

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness

/-! ### The loop's pricing facts -/

/-- **The loop's charged operator** is `x ↦ 1 + x`. Here the charge is the unit charge and the share
is `1`. -/
theorem chargedPhiAtShares_loop (x : Unit → ℝ≥0∞) (R : Unit) :
    loop.chargedPhiAtShares loop.unitCharge loopShares x R = 1 + x () := by
  change (∑' p : Unit, loopShares R p / loop.prodCharge loop.unitCharge x p)⁻¹ = _
  simp [loopShares, prodCharge, unitCharge]

/-- The loop's share `1` is an unnormalised share. -/
theorem isUnnormalizedShares_loopShares : loop.IsUnnormalizedShares loopShares :=
  isShareProfile_loopShares.isUnnormalizedShares

/-- The loop's share scale at the share `1` is at most one. -/
theorem shareScale_loopShares_le_one (R : Unit) : loop.shareScale loopShares R ≤ 1 :=
  (isShareProfile_loopShares.2 R).le

/-- The loop's share `1` meets the rule floor (RF) at the unit charge. -/
theorem hasPositiveRuleFloor_loop : loop.HasPositiveRuleFloor loop.unitCharge loopShares :=
  fun R => by simp [loopShares, unitCharge]

/-- Every production path of the loop has divergent charge. Here the charge is the unit charge and
the share is `1`. -/
theorem isPathDivergent_loop : loop.IsPathDivergent loop.unitCharge loopShares :=
  ⟨hasPositiveRuleFloor_loop, fun _ _ _ => by simp [unitCharge]⟩

/-- **The loop's least fixed point is `∞`.** Here the charge is the unit charge and the share is
`1`. -/
theorem chargedLfp_loop : loop.chargedLfp loop.unitCharge loopShares = ⊤ :=
  funext fun _ => loop_not_mem_boundedChargeProfiles.2.2.2.2.2.2.1

/-- **The loop has no solved charge.** Here the charge is the unit charge and the share is `1`. -/
theorem not_isSolvedCharge_loop (x : Unit → ℝ≥0∞) :
    ¬ loop.IsSolvedCharge loop.unitCharge loopShares x := fun h => by
  have hle := chargedLfp_le_of_isSupersolution (G := loop) (γ := loop.unitCharge)
    (m := loopShares) (y := x) h.fixed.le
  rw [chargedLfp_loop] at hle
  exact h.ne_top () (top_le_iff.1 (hle ()))

/-- The iterates of the loop's charged operator from `∞` stay at `∞`. Here the charge is the unit
charge and the share is `1`. -/
theorem iterate_top_loop (n : ℕ) :
    (⇑(loop.chargedPhiAtShares loop.unitCharge loopShares))^[n] ⊤ = ⊤ := by
  refine Function.iterate_fixed ?_ n
  funext R
  rw [chargedPhiAtShares_loop]
  simp

/-- **The loop's chart is the zero row function**: the pricing output at `∞`. Here the charge is the
unit charge and the share is `1`. -/
theorem chart_loop : loop.chart loop.unitCharge loopShares = 0 := by
  funext R p
  rw [chart, pricingOutput, chargedLfp_loop]
  simp [loopShares, prodCharge, unitCharge]

/-- The zero row function is the rows of no law of the loop. -/
theorem zero_ne_rows (Q : loop.ProperLaw) : (0 : ∀ R, loop.Production R → ℝ≥0∞) ≠ Q.rows :=
  fun h => by
    have h1 := (Q.productionLaw ()).tsum_coe
    have h2 : ∑' p, Q.rows () p = 0 := by rw [← h]; simp
    change ∑' p, Q.rows () p = 1 at h1
    rw [h2] at h1
    exact zero_ne_one h1

/-- **The loop's profile is exact**: the harmonic part at `∞` of the zero mean matrix is zero. Here
the charge is the unit charge and the share is `1`. -/
theorem isExactProfile_loop : loop.IsExactProfile loop.unitCharge loopShares := by
  unfold IsExactProfile IsExactAt
  funext R
  rw [harmonicPart_apply]
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) zero_le
  have h0 : loop.pricingOutput loop.unitCharge loopShares
      (loop.chargedLfp loop.unitCharge loopShares) = 0 := chart_loop
  rw [h0, pow_one, NonnegKernel.smul_apply]
  simp [meanMatrix_apply]

/-- **The loop's pricing facts**: the positive rule floor (RF), path divergence, a per-rule charge
floor, the least fixed point `∞`, no solved charge, the zero chart and an exact profile. Here the
charge is the unit charge and the share is `1`. -/
theorem loop_facts :
    ¬ loop.Productive ∧ loop.IsShareProfile loopShares ∧ loop.HasChargeFloor loop.unitCharge ∧
      loop.HasPerRuleChargeFloor loop.unitCharge ∧
      loop.HasPositiveRuleFloor loop.unitCharge loopShares ∧
      loop.IsPathDivergent loop.unitCharge loopShares ∧
      loop.chargedLfp loop.unitCharge loopShares = ⊤ ∧
      (∀ x, ¬ loop.IsSolvedCharge loop.unitCharge loopShares x) ∧
      loop.chart loop.unitCharge loopShares = 0 ∧ loop.IsExactProfile loop.unitCharge loopShares :=
  ⟨not_productive_loop, isShareProfile_loopShares, hasChargeFloor_unitCharge,
    hasChargeFloor_unitCharge.hasPerRuleChargeFloor, hasPositiveRuleFloor_loop,
    isPathDivergent_loop, chargedLfp_loop, not_isSolvedCharge_loop, chart_loop,
    isExactProfile_loop⟩

/-! ### The least fixed point as the one solved charge -/

/-- **"The solved charges are exactly the least fixed point" needs a productive skeleton**: on the
loop, at the unit charge (a charge floor), the positive rule floor (RF), path divergence and the
share profile `1`, the least fixed point `∞` is no solved charge. -/
theorem loop_not_forall_isSolvedCharge_iff_eq_chargedLfp :
    ¬ ∀ y, loop.IsSolvedCharge loop.unitCharge loopShares y ↔
      y = loop.chargedLfp loop.unitCharge loopShares :=
  fun h => not_isSolvedCharge_loop _ ((h _).2 rfl)

/-- **"The least fixed point is a solved charge" needs a productive skeleton** (under the positive
rule floor (RF), at a share profile). Here the skeleton is the loop `o → ⟨o⟩` at the unit charge and
the share `1`. -/
theorem loop_not_isSolvedCharge_chargedLfp :
    ¬ loop.IsSolvedCharge loop.unitCharge loopShares (loop.chargedLfp loop.unitCharge loopShares) :=
  not_isSolvedCharge_loop _

/-- **"Exactly one solved charge iff the iterates from `0` and from `∞` agree" needs a productive
skeleton**: on the loop under the positive rule floor (RF) the two limits agree at every rule, and
there is not exactly one solved charge (there is none, `loop_facts`). Here the charge is the unit
charge and the share is `1`. -/
theorem loop_not_existsUnique_iff_iterates_eq :
    (∀ R, ⨆ n : ℕ, (⇑(loop.chargedPhiAtShares loop.unitCharge loopShares))^[n] 0 R =
        ⨅ n : ℕ, (⇑(loop.chargedPhiAtShares loop.unitCharge loopShares))^[n] ⊤ R) ∧
      ¬ ∃! x : Unit → ℝ≥0∞, loop.IsSolvedCharge loop.unitCharge loopShares x := by
  refine ⟨fun R => ?_, fun ⟨x, hx, _⟩ => not_isSolvedCharge_loop x hx⟩
  have h0 := congrFun (chargedLfp_eq_iSup_iterate hasPositiveRuleFloor_loop) R
  rw [chargedLfp_loop, iSup_apply] at h0
  simp only [iterate_top_loop, Pi.top_apply, iInf_const]
  exact h0.symm

/-! ### Safe pricing -/

/-- **The rows priced at the least fixed point do not add to one**: they are the zero row. Here the
skeleton is the loop `o → ⟨o⟩` at the unit charge and the share `1`. -/
theorem loop_tsum_chart_ne_one (R : Unit) :
    ∑' p, loop.pricingOutput loop.unitCharge loopShares
      (loop.chargedLfp loop.unitCharge loopShares) R p ≠ 1 := by
  change ∑' p, loop.chart loop.unitCharge loopShares R p ≠ 1
  rw [chart_loop]
  simp

/-- **The least fixed point is not finite.** Here the skeleton is the loop `o → ⟨o⟩` at the unit
charge and the share `1`. -/
theorem loop_chargedLfp_eq_top (R : Unit) :
    loop.chargedLfp loop.unitCharge loopShares R = ⊤ := congrFun chargedLfp_loop R

/-- **No row function finishes on the loop.** -/
theorem loop_not_isFinishing (Q : ∀ R, loop.Production R → ℝ≥0∞) : ¬ loop.IsFinishing Q :=
  fun h => by
    have h0 := congrFun h ()
    rw [extinctionVector_eq_zero_of_not_isProductive Q fun hR => not_productive_loop fun _ => hR]
      at h0
    exact zero_ne_one h0

/-- **The one-step identity at the least fixed point fails**: the zero row gives `0` on the left,
`∞` on the right. Here the skeleton is the loop `o → ⟨o⟩` at the unit charge and the share `1`. -/
theorem loop_ranking_identity_fails (R : Unit) :
    ∑' p, loop.pricingOutput loop.unitCharge loopShares
        (loop.chargedLfp loop.unitCharge loopShares) R p *
        ∑ S ∈ (loop.mult R p).support, ((loop.mult R p S : ℕ) : ℝ≥0∞) *
          loop.chargedLfp loop.unitCharge loopShares S ≠
      loop.chargedLfp loop.unitCharge loopShares R -
        loop.chargePerNode loop.unitCharge (loop.pricingOutput loop.unitCharge loopShares
          (loop.chargedLfp loop.unitCharge loopShares)) R := by
  have h0 : loop.pricingOutput loop.unitCharge loopShares
      (loop.chargedLfp loop.unitCharge loopShares) = 0 := chart_loop
  rw [h0, chargedLfp_loop]
  simp [chargePerNode]

/-- The mixture of the loop's share `1` with itself, at any weight at most one, is that share. -/
theorem loop_mixture_eq (lam : ℝ≥0∞) (hlam : lam ≤ 1) :
    (1 - lam) • loopShares + lam • loopShares = loopShares := by
  rw [← add_smul, tsub_add_cancel_of_le hlam, one_smul]

/-- The row assembly of the one-member family of the loop's share `1` is that share. -/
theorem loop_rowAssembly_eq (a : Unit → Unit) :
    (fun R p => (fun _ : Unit => loopShares) (a R) R p) = loopShares := rfl

/-- The softmax of the zero scores on the loop is the loop's share. -/
theorem loop_softmaxShare_eq : loop.softmaxShare (fun _ _ => 0) = loopShares := by
  funext R p
  rw [softmaxShare_apply]
  simp [loopShares]

/-- The exponentials of the zero scores are summable on the loop. -/
theorem loop_summable_exp (R : Unit) :
    Summable fun p : loop.Production R => Real.exp ((fun _ _ => (0 : ℝ)) R p) :=
  (hasSum_fintype _).summable

/-! ### The charts -/

/-- **The chart sends a share profile to no law's rows**, at share scale `1` too: so no chart of the
loop maps the share profiles into the rows of a set of laws. Here the charge is the unit charge. -/
theorem loop_chart_not_mapsTo (S : Set loop.ProperLaw) :
    ¬ Set.MapsTo (loop.chart loop.unitCharge) {sp | loop.IsShareProfile sp}
        (ProperLaw.rows '' S) ∧
      ¬ Set.MapsTo (loop.shareScaleChart loop.unitCharge 1) {sp | loop.IsShareProfile sp}
        (ProperLaw.rows '' S) := by
  have key : loop.chart loop.unitCharge loopShares ∉ ProperLaw.rows '' S := by
    rintro ⟨Q, -, hQ⟩
    exact zero_ne_rows Q (chart_loop ▸ hQ.symm)
  refine ⟨fun h => key (h isShareProfile_loopShares), fun h => key ?_⟩
  have := h isShareProfile_loopShares
  rwa [shareScaleChart, one_smul] at this

/-- **The image of the chart is not the rows of the laws of finite expected charge**: it holds the
zero row. Here the skeleton is the loop `o → ⟨o⟩` at the unit charge. -/
theorem loop_image_chart_ne :
    loop.chart loop.unitCharge '' {sp | loop.IsShareProfile sp} ≠
      ProperLaw.rows '' loop.lawsOfFiniteExpectedCharge loop.unitCharge := fun h => by
  have hmem : loop.chart loop.unitCharge loopShares ∈
      loop.chart loop.unitCharge '' {sp | loop.IsShareProfile sp} :=
    ⟨loopShares, isShareProfile_loopShares, rfl⟩
  rw [h] at hmem
  obtain ⟨Q, -, hQ⟩ := hmem
  exact zero_ne_rows Q (chart_loop ▸ hQ.symm)

/-- **No law of finite expected charge has the loop's chart as rows.** Here the charge is the unit
charge and the share is `1`.

Kept, though the proof does not read it: that the law has finite expected charge. What is denied is
the claim that the chart of a share profile is the rows of a law of finite expected charge, and the
claim is written out whole. -/
theorem loop_not_exists_rows_eq_chart :
    ¬ ∃ Q ∈ loop.lawsOfFiniteExpectedCharge loop.unitCharge,
      Q.rows = loop.chart loop.unitCharge loopShares :=
  fun ⟨Q, _, hQ⟩ => zero_ne_rows Q (chart_loop ▸ hQ.symm)

/-! ### Bounded profiles -/

/-- **The bounded profiles are not all share profiles** on the loop, a skeleton with finitely many
rules under the unit charge (a charge floor). -/
theorem loop_boundedChargeProfiles_ne :
    loop.boundedChargeProfiles loop.unitCharge ≠ {sp | loop.IsShareProfile sp} := fun h =>
  loop_not_mem_boundedChargeProfiles.2.2.2.2.2.2.2 (h ▸ isShareProfile_loopShares)

/-- **A lumpable pricing need not be bounded**: the loop's pricing is lumpable along the identity
onto the one class, and its profile is not bounded. Here the charge is the unit charge and the share
is `1`. -/
theorem loop_isPricingLumpable_not_bounded :
    loop.IsPricingLumpable loop.unitCharge loopShares id ∧
      loopShares ∉ loop.boundedChargeProfiles loop.unitCharge :=
  ⟨fun R R' _ _ => by rw [Subsingleton.elim R R'],
    loop_not_mem_boundedChargeProfiles.2.2.2.2.2.2.2⟩

/-! ### Productive truncations -/

/-- **No rule of the loop is productive within any level.** -/
theorem loop_not_isProductiveWithin (e : Unit → ℕ) (N : ℕ) (R : Unit) :
    ¬ loop.IsProductiveWithin e N R := fun h => by
  induction h with
  | step _ p _ ih => exact ih () (by simp)

/-- **No production of the loop is kept by the rule truncation at any level.** -/
theorem loop_not_mem_truncationKept (e : Unit → ℕ) (N : ℕ) (R : Unit) (p : loop.Production R) :
    p ∉ loop.truncationKept e N R :=
  fun h => loop_not_isProductiveWithin e N () (h () (by simp))

end LoopPricingReadingsWitness

end CountableSkeleton

end PricedGrammars
