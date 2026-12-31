/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.RuleTruncation
import PricedGrammars.Witness.CountableFixedPointUniquenessWitness

/-!
# Where the rule truncations do not read the greatest fixed point

The rule truncations decrease to the greatest fixed point of the charged operator under the rule
floor (RF), at shares of share scale at most one where that point is infinite, for an indexing with
finite levels (`CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_gfp`). Two one-rule skeletons
show that (RF) and the bound on the share scale are each needed. On one rule every truncation from
the rule's own index on holds nothing, so the truncations read the least fixed point.

* **Without (RF).** `R → a | ⟨R⟩ | ⟨R⟩ | …`, the stop `a` with share `1/2` and charge `1`, the
  `k`-th loop with share `2^{−(k+1)}` and charge `4^{−k}`: productive, a share profile, a positive
  charge, finitely many rules, but (RF) fails. The least fixed point is `0`, the greatest is at
  least `1`, and the truncations read `0`.
* **Share scale above one.** The loop `R → ⟨R⟩` at the unit charge and the share `2`: a positive
  charge, (RF), finitely many rules and productions, share scale `2`. The charged operator is
  `x ↦ (1 + x)/2`; its least fixed point is `1` and its greatest is `∞`, and the truncations read
  `1`. This skeleton is not productive.

## Main definitions

* `CountableSkeleton.TruncationGreatestFixedPointWitness.stopOrLoops` — the skeleton
  `R → a | ⟨R⟩ | ⟨R⟩ | …`, with its share profile `loopsShares` and charge `loopsCharge`.
* `CountableSkeleton.TruncationGreatestFixedPointWitness.twoShares` — the share `2` on the loop.

## Main results

* `CountableSkeleton.TruncationGreatestFixedPointWitness.witness_stopOrLoops_truncation_ne_gfp` —
  without (RF), every other hypothesis holding, the truncations' limit is `0`, below the greatest
  fixed point.
* `CountableSkeleton.TruncationGreatestFixedPointWitness.witness_loop_truncation_ne_gfp` — at
  share scale two, every other hypothesis holding, the truncations' limit is `1`, below the greatest
  fixed point `∞`.

## Modeling decisions

* The loop is `CountableSkeleton.LocalExtinctionCertificateWitness.loop`; the skeleton
  `R → a | ⟨R⟩ | ⟨R⟩ | …` is built here, its productions `Option ℕ`: `none` is the stop `a`,
  `some k` the `(k+1)`-th loop.
* Any indexing of the one rule has finite levels.

## Scope

This module is a witness: two hand-built skeletons; nothing here is a result about every
admissible grammar. On a productive
skeleton, at positive finite shares, the share scale may have any value
(`CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_gfp`); with a zero share it may not
(`CountableSkeleton.UpperSystemLimitWitness.witness_passRule_zero_share_upperSystem`).

## Tags

witness, countable skeleton, rule truncation, greatest fixed point, rule floor, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TruncationGreatestFixedPointWitness

/-- On one rule, the truncation at the rule's own index holds nothing: it is the charged
operator. -/
theorem layerPhiAtShares_unit {G : CountableSkeleton Unit} (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (e : Unit → ℕ) :
    G.layerPhiAtShares γ m {R | e () < e R} (fun _ => ⊤) = G.chargedPhiAtShares γ m := by
  have h : {R : Unit | e () < e R} = ∅ := Set.eq_empty_of_forall_notMem fun R hR => by
    obtain rfl : R = () := rfl
    exact lt_irrefl _ (show e () < e () from hR)
  ext x R
  rw [layerPhiAtShares_apply, h, Set.piecewise_empty, Set.piecewise_empty]

/-- On one rule, the truncations' limit lies below the least fixed point. -/
theorem iInf_lfp_layerPhiAtShares_top_le_chargedLfp {G : CountableSkeleton Unit}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (e : Unit → ℕ) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) ≤
      G.chargedLfp γ m := by
  refine (iInf_le _ (e ())).trans ?_
  rw [layerPhiAtShares_unit]
  rfl

/-! ### Without the rule floor -/

/-- **One rule, a stop and infinitely many loops** `R → a | ⟨R⟩ | ⟨R⟩ | …`: the production
`none` is the stop `a`, the production `some k` the `(k+1)`-th loop. -/
abbrev stopOrLoops : CountableSkeleton Unit where
  Production _ := Option ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ p := p.elim 0 fun _ => Finsupp.single () 1

/-- **The share profile**: `1/2` at the stop, `2^{−(k+2)}` at the `(k+1)`-th loop. -/
def loopsShares : ∀ R, stopOrLoops.Production R → ℝ≥0∞ :=
  fun _ p => p.elim 2⁻¹ fun k => 2⁻¹ ^ (k + 2)

/-- **The charge**: `1` at the stop, `4^{−(k+1)}` at the `(k+1)`-th loop. -/
def loopsCharge : ∀ R, stopOrLoops.Production R → ℝ≥0 :=
  fun _ p => p.elim 1 fun k => 4⁻¹ ^ (k + 1)

theorem productive_stopOrLoops : stopOrLoops.Productive := fun _ =>
  IsProductive.step (none : Option ℕ) fun _ h => absurd rfl h

theorem isShareProfile_loopsShares : stopOrLoops.IsShareProfile loopsShares := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p with
    | none => exact ⟨by simp [loopsShares], by simp [loopsShares]⟩
    | some k => exact ⟨ENNReal.pow_pos (by norm_num) _, by simp [loopsShares]⟩
  · rw [shareScale_apply]
    change ∑' p : Option ℕ, loopsShares () p = 1
    rw [ENNReal.tsum_option]
    change 2⁻¹ + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) = 1
    simp_rw [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
      ENNReal.inv_two_add_inv_two]

theorem isPositiveCharge_loopsCharge : stopOrLoops.IsPositiveCharge loopsCharge := fun _ p => by
  cases p <;> simp [loopsCharge]

/-- The production charge of the stop is `1`; that of a loop is its charge plus the vector. Here the
skeleton is `R → a | ⟨R⟩ | ⟨R⟩ | …` with its charge. -/
theorem prodCharge_stopOrLoops (x : Unit → ℝ≥0∞) (p : Option ℕ) :
    stopOrLoops.prodCharge loopsCharge x (R := ()) p =
      p.elim 1 fun k => ((4⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) + x () := by
  cases p <;> simp [prodCharge, loopsCharge]

/-- **The series of the rule floor diverges**: `Σ_p sp(p)/γ(p) = ∞`. Here the skeleton is
`R → a | ⟨R⟩ | ⟨R⟩ | …` with its charge and share profile. -/
theorem tsum_loopsShares_div_loopsCharge :
    ∑' p : stopOrLoops.Production (), loopsShares () p / (loopsCharge () p : ℝ≥0∞) = ⊤ := by
  change ∑' p : Option ℕ, loopsShares () p / (loopsCharge () p : ℝ≥0∞) = ⊤
  rw [ENNReal.tsum_option]
  refine top_le_iff.mp (le_add_left ((ENNReal.tsum_const_eq_top_of_ne_zero
    one_ne_zero).symm.trans_le (ENNReal.tsum_le_tsum fun k : ℕ => ?_)))
  change 1 ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 2) / (((4⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul,
    show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_pow]
  refine ENNReal.coe_le_coe.mpr ?_
  rw [show (4⁻¹ : ℝ≥0) = 2⁻¹ ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

/-- **The positive rule floor (RF) fails.** Here the skeleton is `R → a | ⟨R⟩ | ⟨R⟩ | …` with its
charge and share profile. -/
theorem not_hasPositiveRuleFloor_loopsCharge :
    ¬ stopOrLoops.HasPositiveRuleFloor loopsCharge loopsShares :=
  fun h => h () tsum_loopsShares_div_loopsCharge

/-- **The least fixed point is `0`**: the charged operator vanishes at `0`. Here the skeleton is
`R → a | ⟨R⟩ | ⟨R⟩ | …` with its charge and share profile. -/
theorem chargedLfp_loopsCharge : stopOrLoops.chargedLfp loopsCharge loopsShares = 0 := by
  refine le_antisymm (chargedLfp_le_of_isSupersolution fun R => ?_) zero_le
  obtain rfl : R = () := rfl
  rw [chargedPhiAtShares_apply]
  have h : ∀ p : stopOrLoops.Production (),
      loopsShares () p / stopOrLoops.prodCharge loopsCharge 0 p =
        loopsShares () p / (loopsCharge () p : ℝ≥0∞) := fun p => by
    cases p <;> simp [prodCharge, loopsCharge]
  rw [tsum_congr h, tsum_loopsShares_div_loopsCharge, ENNReal.inv_top]
  exact zero_le

/-- **The greatest fixed point is at least `1`**: the vector `1` is a post-fixed point. Here the
skeleton is `R → a | ⟨R⟩ | ⟨R⟩ | …` with its charge and share profile. -/
theorem one_le_gfp_loopsCharge :
    1 ≤ (stopOrLoops.chargedPhiAtShares loopsCharge loopsShares).gfp := by
  refine OrderHom.le_gfp _ fun R => ?_
  obtain rfl : R = () := rfl
  rw [chargedPhiAtShares_apply, Pi.one_apply, ENNReal.one_le_inv]
  calc ∑' p, loopsShares () p / stopOrLoops.prodCharge loopsCharge 1 p
      ≤ ∑' p, loopsShares () p := ENNReal.tsum_le_tsum fun p => by
        refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
        rw [prodCharge_stopOrLoops]
        cases p with
        | none => exact le_rfl
        | some k => exact le_add_self
    _ = 1 := isShareProfile_loopsShares.2 ()

/-- **Without the rule floor the truncations do not read the greatest fixed point**: the skeleton
`R → a | ⟨R⟩ | ⟨R⟩ | …` is productive, its shares a share profile, its charge positive, and any
indexing of its one rule has finite levels; (RF) fails. The truncations' limit is the least fixed
point `0`, while the greatest fixed point is at least `1`. -/
theorem witness_stopOrLoops_truncation_ne_gfp (e : Unit → ℕ) :
    stopOrLoops.Productive ∧ stopOrLoops.IsShareProfile loopsShares ∧
      stopOrLoops.IsPositiveCharge loopsCharge ∧ (∀ N, {R | e R ≤ N}.Finite) ∧
      ¬ stopOrLoops.HasPositiveRuleFloor loopsCharge loopsShares ∧
      ⨅ N, OrderHom.lfp (stopOrLoops.layerPhiAtShares loopsCharge loopsShares {R | N < e R}
        (fun _ => ⊤)) = 0 ∧
      1 ≤ (stopOrLoops.chargedPhiAtShares loopsCharge loopsShares).gfp ∧
      ⨅ N, OrderHom.lfp (stopOrLoops.layerPhiAtShares loopsCharge loopsShares {R | N < e R}
        (fun _ => ⊤)) ≠ (stopOrLoops.chargedPhiAtShares loopsCharge loopsShares).gfp := by
  have h0 : ⨅ N, OrderHom.lfp (stopOrLoops.layerPhiAtShares loopsCharge loopsShares
      {R | N < e R} (fun _ => ⊤)) = 0 :=
    le_antisymm ((iInf_lfp_layerPhiAtShares_top_le_chargedLfp _ _ e).trans_eq
      chargedLfp_loopsCharge) zero_le
  refine ⟨productive_stopOrLoops, isShareProfile_loopsShares, isPositiveCharge_loopsCharge,
    fun _ => Set.toFinite _, not_hasPositiveRuleFloor_loopsCharge, h0, one_le_gfp_loopsCharge,
    fun h => ?_⟩
  have h1 := one_le_gfp_loopsCharge ()
  rw [← h, h0] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

/-! ### Share scale above one -/

open LocalExtinctionCertificateWitness

/-- **The share `2`** at the loop's only production. -/
def twoShares : ∀ R, loop.Production R → ℝ≥0∞ := fun _ _ => 2

/-- **At share scale two the truncations do not read the greatest fixed point**: the loop at the
unit charge and the share `2` has a positive charge, the positive rule floor (RF), finitely many
productions, unnormalised shares, and any indexing of its one rule has finite levels; its share
scale is `2`, and it is not productive. The truncations' limit is `1`, while the greatest fixed
point is `∞`. -/
theorem witness_loop_truncation_ne_gfp (e : Unit → ℕ) :
    loop.IsPositiveCharge loop.unitCharge ∧ loop.HasPositiveRuleFloor loop.unitCharge twoShares ∧
      loop.HasFiniteProductions ∧ loop.IsUnnormalizedShares twoShares ∧
      (∀ N, {R | e R ≤ N}.Finite) ∧ loop.shareScale twoShares () = 2 ∧ ¬ loop.Productive ∧
      ⨅ N, OrderHom.lfp (loop.layerPhiAtShares loop.unitCharge twoShares {R | N < e R}
        (fun _ => ⊤)) = 1 ∧
      (loop.chargedPhiAtShares loop.unitCharge twoShares).gfp = ⊤ ∧
      ⨅ N, OrderHom.lfp (loop.layerPhiAtShares loop.unitCharge twoShares {R | N < e R}
        (fun _ => ⊤)) ≠ (loop.chargedPhiAtShares loop.unitCharge twoShares).gfp := by
  have hscale : loop.shareScale twoShares () = 2 := by
    rw [shareScale_apply, tsum_fintype, Fintype.sum_unique]
    rfl
  have htwo : ∀ x : Unit → ℝ≥0∞,
      loop.chargedPhiAtShares loop.unitCharge twoShares x () = (2 / (1 + x ()))⁻¹ :=
    FixedPointUniquenessWitness.chargedPhiAtShares_loop_apply
  have hlfp : loop.chargedLfp loop.unitCharge twoShares = 1 :=
    FixedPointUniquenessWitness.chargedLfp_loop_twoShares
  have hgfp : (loop.chargedPhiAtShares loop.unitCharge twoShares).gfp = ⊤ :=
    top_le_iff.mp (OrderHom.le_gfp _ fun R => by
      obtain rfl : R = () := rfl
      rw [htwo]
      simp)
  have hinf := ((iInf_lfp_layerPhiAtShares_top_le_chargedLfp loop.unitCharge twoShares e).antisymm
    (le_iInf fun _ => chargedLfp_le_lfp_layerPhiAtShares_top _ _ _)).trans hlfp
  refine ⟨isPositiveCharge_unitCharge, fun R => ?_, fun _ => inferInstance,
    fun _ _ => ⟨by simp [twoShares], by simp [twoShares]⟩, fun _ => Set.toFinite _, hscale,
    not_productive_loop, hinf, hgfp, fun h => ?_⟩
  · rw [tsum_fintype, Fintype.sum_unique]
    simp [twoShares, unitCharge]
  · rw [h, hgfp] at hinf
    exact ENNReal.top_ne_one (congrFun hinf ())

end TruncationGreatestFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
