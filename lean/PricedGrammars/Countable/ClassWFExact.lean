/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.RuleCutLowerEnd
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PhantomShare
import PricedGrammars.Countable.ValueRefinement
import PricedGrammars.Countable.WellFoundedClass

/-!
# Class WF: every profile is exact, at productive rules and at the others

On a skeleton whose components are finite and descend in no infinite chain, at a positive charge and
unnormalised shares of share scale at most one with a positive rule floor, the harmonic part at the
least fixed point is `0` at every rule. A rule that is not productive has `Γ̄ = ∞` and the zero row,
so no charge escapes there; from the rules where `Γ̄` is finite the pricing output never enters such
a rule, and the well-founded argument applies to them.

## Main results

* `CountableSkeleton.isClassWF_withTailStop` — adding a terminal production at every rule keeps the
  class.
* `CountableSkeleton.isExactAt_chargedLfp_of_isClassWF` — the harmonic part at the least fixed point
  vanishes, at any shares of share scale at most one with a positive rule floor.
* `CountableSkeleton.isExactProfile_of_isClassWF_of_hasPositiveRuleFloor` — every profile with a
  positive rule floor is exact.

## Modeling decisions

* The proof gives every rule with `Γ̄ = ∞` a terminal production of share and charge one, on the
  skeleton `CountableSkeleton.withTailStop`, and compares the two kernels from the other rules.
* Zero shares are allowed; the positive rule floor makes `Γ̄` positive.

## Scope

* The chart need not be injective where the skeleton is not productive
  (`PricedGrammars.CountableSkeleton.PhantomReceiverWitness.phantomSkeleton_chart_not_injective`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **A terminal production added at every rule keeps class WF.** -/
theorem isClassWF_withTailStop (hWF : G.IsClassWF) : G.withTailStop.IsClassWF := by
  have := hWF.2
  have hrefs : ∀ R S, G.withTailStop.Refs R S → G.Refs R S := by
    rintro R S ⟨o, ho⟩
    cases o with
    | none => exact absurd rfl ho
    | some p => exact ⟨p, ho⟩
  refine isClassWF_of_rank_le G.toComponent
    (fun R S h => toComponent_le_toComponent_iff.2 (Relation.ReflTransGen.single (hrefs R S h)))
    fun R => (hWF.1 R).subset fun S hS => toComponent_eq_toComponent_iff.1 hS.2.symm

/-- **On class WF the harmonic part at the least fixed point vanishes**, at a positive charge and
shares of share scale at most one with a positive rule floor; the skeleton need not be
productive. -/
theorem isExactAt_chargedLfp_of_isClassWF (hWF : G.IsClassWF) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hRF : G.HasPositiveRuleFloor γ m) :
    G.IsExactAt γ m (G.chargedLfp γ m) := by
  classical
  set x := G.chargedLfp γ m with hx
  have hfix : G.chargedPhiAtShares γ m x = x := chargedPhiAtShares_chargedLfp γ m
  have hpos : ∀ R, 0 < x R := fun R => by
    rw [← congrFun hfix R, chargedPhiAtShares_apply, ENNReal.inv_pos]
    exact ne_top_of_le_ne_top (hRF R) (ENNReal.tsum_le_tsum fun p =>
      ENNReal.div_le_div_left (le_prodCharge γ x p) _)
  set K := G.meanMatrix (G.pricingOutput γ m x) with hK
  -- the row vanishes at a rule of infinite value
  have htop : ∀ R, x R = ⊤ → ∀ p, G.pricingOutput γ m x R p = 0 := fun R hR p => by
    have h := congrFun hfix R
    rw [hR, chargedPhiAtShares_apply, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at h
    rw [pricingOutput_apply, hR]
    rcases ENNReal.div_eq_zero_iff.1 (h p) with h0 | h0
    · simp [h0]
    · simp [h0]
  -- the comparison skeleton
  set γ' := G.tailStopCharge γ (fun _ => 1) with hγ'
  set m' : ∀ R, G.withTailStop.Production R → ℝ≥0∞ :=
    fun R (o : Option (G.Production R)) =>
      if x R = ⊤ then o.elim 1 fun _ => 0
      else o.elim 0 fun p => if G.prodCharge γ x p = ⊤ then 0 else m R p with hm'
  set x' : V → ℝ≥0∞ := fun R => if x R = ⊤ then 1 else x R with hx'
  have hP : ∀ R (p : G.Production R), G.prodCharge γ x p ≠ ⊤ →
      G.withTailStop.prodCharge γ' x' (some p) = G.prodCharge γ x p := fun R p hp => by
    refine congrArg ((γ R p : ℝ≥0∞) + ·) (Finset.sum_congr rfl fun S hS => ?_)
    have : x S ≠ ⊤ := fun h => hp ((isPhantom_iff (γ := γ) x p).2
      ⟨S, Finsupp.mem_support_iff.1 hS, h⟩)
    simp only [hx', if_neg this]
    rfl
  have hP0 : ∀ R, G.withTailStop.prodCharge γ' x' (none : Option (G.Production R)) = 1 := by
    intro R
    simp [prodCharge, withTailStop, hγ', tailStopCharge]
  -- the comparison shares have the solved charge `x'`
  have hfix' : G.withTailStop.chargedPhiAtShares γ' m' x' = x' := by
    funext R
    rw [chargedPhiAtShares_apply]
    refine (congrArg _ (ENNReal.tsum_option (α := G.Production R) _)).trans ?_
    rw [hP0 R]
    by_cases hR : x R = ⊤
    · simp [hm', hx', hR]
    · simp only [hm', hx', if_neg hR, Option.elim_none, Option.elim_some, ENNReal.zero_div,
        zero_add]
      rw [← congrFun hfix R, chargedPhiAtShares_apply]
      refine congrArg _ (tsum_congr fun p => ?_)
      by_cases hp : G.prodCharge γ x p = ⊤
      · simp [hp]
      · rw [if_neg hp]
        exact congrArg _ (hP R p hp)
  have hsol : G.withTailStop.IsSolvedCharge γ' m' x' := by
    refine ⟨fun R => ?_, fun R => ?_, hfix'⟩
    · by_cases hR : x R = ⊤
      · simp [hx', hR]
      · simpa [hx', hR] using hpos R
    · by_cases hR : x R = ⊤
      · simp [hx', hR]
      · simp [hx', hR]
  have hms' : ∀ R, G.withTailStop.shareScale m' R ≤ 1 := fun R => by
    rw [shareScale_apply]
    refine (ENNReal.tsum_option (α := G.Production R) _).trans_le ?_
    by_cases hR : x R = ⊤
    · simp [hm', hR]
    · simp only [hm', if_neg hR, Option.elim_none, Option.elim_some, zero_add]
      refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (hms R)
      split_ifs
      exacts [zero_le, le_rfl]
  have hγpos : G.withTailStop.IsPositiveCharge γ' := fun R o => by
    cases o with
    | none => exact one_pos
    | some p => exact hγ R p
  have hexact := hsol.isExactAt_of_isClassWF (isClassWF_withTailStop hWF) hγpos hms'
  -- from the rules of finite value the two kernels act alike
  set K' := G.withTailStop.meanMatrix (G.withTailStop.pricingOutput γ' m' x') with hK'
  have hstep : ∀ y y' : V → ℝ≥0∞, (∀ S, x S ≠ ⊤ → y S = y' S) → ∀ R, x R ≠ ⊤ →
      (K • y) R = (K' • y') R := fun y y' hy R hR => by
    rw [hK, hK', meanMatrix_smul_apply, meanMatrix_smul_apply]
    refine Eq.trans ?_ (ENNReal.tsum_option (α := G.Production R) _).symm
    have hnone : G.withTailStop.pricingOutput γ' m' x' R (none : Option (G.Production R)) = 0 := by
      change m' R (none : Option (G.Production R)) * x' R / _ = 0
      simp [hm', hR]
    have hsome : ∀ p : G.Production R, G.withTailStop.pricingOutput γ' m' x' R (some p) =
        G.pricingOutput γ m x R p := fun p => by
      change m' R (some p) * x' R / G.withTailStop.prodCharge γ' x' (some p) = _
      rw [pricingOutput_apply]
      by_cases hp : G.prodCharge γ x p = ⊤
      · simp [hm', hR, hp]
      · rw [hP R p hp]
        simp only [hm', hx', if_neg hR, if_neg hp, Option.elim_some]
    rw [hnone, zero_mul, zero_add]
    refine tsum_congr fun p => ?_
    refine Eq.trans ?_ (congrArg (· * _) (hsome p)).symm
    by_cases hp : G.prodCharge γ x p = ⊤
    · rw [pricingOutput_apply, hp, ENNReal.div_top, zero_mul, zero_mul]
    · refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
      rw [hy S fun h => hp ((isPhantom_iff (γ := γ) x p).2
        ⟨S, Finsupp.mem_support_iff.1 hS, h⟩)]
      rfl
  have hpow : ∀ n : ℕ, ∀ R, x R ≠ ⊤ → (K ^ n • x) R = (K' ^ n • x') R := fun n => by
    induction n with
    | zero => exact fun R hR => by simp [hx', hR]
    | succ n ih =>
      intro R hR
      rw [pow_succ', pow_succ', mul_smul, mul_smul]
      exact hstep _ _ ih R hR
  funext R
  by_cases hR : x R = ⊤
  · refine le_antisymm ((NonnegKernel.harmonicPart_le_pow_smul K x 1 R).trans_eq ?_) zero_le
    rw [pow_one, hK, meanMatrix_smul_apply]
    exact ENNReal.tsum_eq_zero.2 fun p => by rw [htop R hR p, zero_mul]
  · have h := congrFun hexact R
    rw [harmonicPart, NonnegKernel.harmonicPart_apply] at h ⊢
    rw [← h]
    exact iInf_congr fun n => hpow n R hR

/-- **Every profile with a positive rule floor is exact on class WF**, at a positive charge; the
skeleton need not be productive. -/
theorem isExactProfile_of_isClassWF_of_hasPositiveRuleFloor (hWF : G.IsClassWF)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hRF : G.HasPositiveRuleFloor γ m) :
    G.IsExactProfile γ m :=
  isExactAt_chargedLfp_of_isClassWF hWF hγ (fun R => (hm.2 R).le) hRF

end CountableSkeleton

end PricedGrammars
