/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.Countable.ValueRefinement
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ValueSharesForgetting

/-!
# Exactness through a fresh start and on the rooted labelled copy

A fresh start with one production, a reference to one rule, neither makes nor destroys exactness.
The rooted labelled copy with its value shares lumps onto the skeleton with such a start, so its
profile is exact if and only if the profile of the skeleton is, on every countable skeleton.

## Main results

* `CountableSkeleton.isExactProfile_addStart_iff` — a skeleton with a fresh start of one production
  is exact if and only if the skeleton is.
* `CountableSkeleton.LabeledCopy.isPricingLumpingOf_valueShares` — forgetting the labels is a
  pricing lumping of the copy onto the skeleton with a fresh start.
* `CountableSkeleton.LabeledCopy.isExactProfile_valueShares_iff` — the copy with the value shares is
  exact if and only if the skeleton is.

## Modeling decisions

* The value shares split the share of a production over the labels of the root by a weight `ν` of
  total mass one at every rule; the charge of the copy is the charge of the skeleton read under the
  labels, with any charge `γ₀` at the start.
* Lumping is `CountableSkeleton.IsPricingLumpingOf`; no hypothesis is made on the charge or on the
  shares of the skeleton.

## Scope

* Copies whose shares are the value shares. Other share vectors of the copy are not treated here.

## Tags

labelled copy, value shares, exact profile, pricing lumping, fresh start
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section FreshStart

universe u v w
variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- **A skeleton lumps into the skeleton with a fresh start** along `some`, at the charge and the
shares read off at the old rules. -/
theorem isPricingLumpingOf_addStart_some {ι : Type v} [Countable ι] [Nonempty ι] (target : ι → V)
    (γ : ∀ x, (G.addStart target).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart target).Production x → ℝ≥0∞) :
    G.IsPricingLumpingOf (G.addStart target) some (fun R => γ (some R)) (fun R => m (some R))
      γ m := by
  intro R x
  refine tsum_congr fun p => ?_
  have h : (G.addStart target).mult (some R) p = (G.mult R p).mapDomain some :=
    Finsupp.embDomain_eq_mapDomain _ _
  rw [h]

/-- **A rule with one production, one reference to `t`, is exact where `t` is**: a zero harmonic
part of the least fixed point at `t` gives a zero harmonic part at the rule, at every charge and
every row. -/
theorem harmonicPart_chargedLfp_eq_zero_of_unique {W : Type*} {H : CountableSkeleton W}
    {γ : ∀ R, H.Production R → ℝ≥0} {m : ∀ R, H.Production R → ℝ≥0∞} {o t : W}
    [Unique (H.Production o)] (hmult : H.mult o default = Finsupp.single t 1)
    (h : H.harmonicPart γ m (H.chargedLfp γ m) t = 0) :
    H.harmonicPart γ m (H.chargedLfp γ m) o = 0 := by
  set x := H.chargedLfp γ m with hxdef
  set K := H.meanMatrix (H.pricingOutput γ m x) with hK
  rw [harmonicPart_apply] at h
  rw [harmonicPart_apply, ← nonpos_iff_eq_zero, ← h]
  refine le_iInf fun n => (iInf_le _ (n + 1)).trans ?_
  rw [← hK, (NonnegKernel.pow_succ_smul _ _ _).2]
  have hstep : (K • (K ^ n • x)) o = H.pricingOutput γ m x o default * (K ^ n • x) t := by
    rw [hK, meanMatrix_smul_apply, tsum_eq_single default
      fun p hp => absurd (Unique.eq_default p) hp, hmult,
      Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
      Nat.cast_one, one_mul]
  have hP : H.pricingOutput γ m x o default ≤ 1 := by
    have hx : x o = (m o default / H.prodCharge γ x (R := o) default)⁻¹ := by
      have := congrFun (chargedPhiAtShares_chargedLfp (G := H) γ m) o
      rw [chargedPhiAtShares_apply, tsum_eq_single default
        fun p hp => absurd (Unique.eq_default p) hp] at this
      exact this.symm
    rw [pricingOutput_apply, ENNReal.mul_div_right_comm, hx]
    exact ENNReal.mul_inv_le_one _
  rw [hstep]
  exact mul_le_of_le_one_left zero_le hP

/-- **A fresh start with one production keeps and reflects exactness**: the profile with the start
is exact if and only if its restriction to the old rules is. -/
theorem isExactProfile_addStart_iff (s : V)
    (γ : ∀ x, (G.addStart fun _ : PUnit.{v + 1} => s).Production x → ℝ≥0)
    (m : ∀ x, (G.addStart fun _ : PUnit.{v + 1} => s).Production x → ℝ≥0∞) :
    (G.addStart fun _ : PUnit.{v + 1} => s).IsExactProfile γ m ↔
      G.IsExactProfile (fun R => γ (some R)) fun R => m (some R) := by
  have hl := isPricingLumpingOf_addStart_some (G := G) (fun _ : PUnit.{v + 1} => s) γ m
  rw [isExactProfile_iff, isExactProfile_iff, hl.chargedLfp_eq_comp, hl.harmonicPart_comp]
  refine ⟨fun h0 => by rw [h0]; rfl, fun h0 => funext fun o => ?_⟩
  cases o with
  | some R => exact congrFun h0 R
  | none =>
    have : Unique ((G.addStart fun _ : PUnit.{v + 1} => s).Production none) :=
      inferInstanceAs (Unique PUnit)
    exact harmonicPart_chargedLfp_eq_zero_of_unique (t := some s) rfl (congrFun h0 s)

end FreshStart

section Values

universe u v w
variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **Forgetting the labels lumps the rooted labelled copy with its value shares** onto the skeleton
with a fresh start of share one, when the label weights sum to one at every rule. -/
theorem LabeledCopy.isPricingLumpingOf_valueShares (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1) (s : V) :
    (rootedCopy G Φ s).IsPricingLumpingOf (G.addStart fun _ : PUnit.{v + 1} => s)
      (Option.map Sigma.fst) (copyCharge Φ γ s γ₀) (valueShares Φ sp ν s)
      (G.addStartRows (fun _ : PUnit.{v + 1} => s) γ fun _ => γ₀)
      (G.addStartRows (fun _ : PUnit.{v + 1} => s) sp fun _ => 1) := by
  intro x k
  cases x with
  | none =>
    have hm : ∀ a : ULift.{max u v, w} (Φ s), ((rootedCopy G Φ s).mult none a).mapDomain
        (Option.map Sigma.fst) = Finsupp.single (some s) 1 := fun a =>
      Finsupp.mapDomain_single
    by_cases hk : (γ₀, Finsupp.single (some s) 1) = k
    · refine (tsum_congr fun a => if_pos ?_).trans
        (Eq.trans ?_ (tsum_congr fun p => if_pos ?_).symm)
      · exact (congrArg (Prod.mk γ₀) (hm a)).trans hk
      · refine ((Equiv.ulift.{max u v, w}.tsum_eq (ν s)).trans (hν s)).trans ?_
        have h1 : ∑' _ : PUnit.{v + 1}, (1 : ℝ≥0∞) = 1 := by rw [tsum_fintype]; simp
        exact h1.symm
      · exact hk
    · refine (tsum_congr fun a => if_neg ?_).trans
        (Eq.trans ?_ (tsum_congr fun p => if_neg ?_).symm)
      · exact fun h => hk ((congrArg (Prod.mk γ₀) (hm a)).symm.trans h)
      · rw [tsum_zero, tsum_zero]
      · exact hk
  | some x =>
    obtain ⟨R, a⟩ := x
    refine Eq.trans ?_ ((tsum_ite_valueShares_some γ γ₀ sp ν hν s R a k).trans
      (tsum_congr fun p => ?_))
    · exact tsum_congr fun e => by congr
    · have hm : (G.addStart fun _ : PUnit.{v + 1} => s).mult (some R) p =
          ∑ z : Σ S : (G.mult R p).support, Fin (G.mult R p S),
            Finsupp.single (some (z.1.1 : V)) 1 :=
        (Finsupp.embDomain_eq_mapDomain _ _).trans (mapDomain_some_mult G p)
      by_cases hk : (γ R p, ∑ z : Σ S : (G.mult R p).support, Fin (G.mult R p S),
          Finsupp.single (some (z.1.1 : V)) 1) = k
      · exact (if_pos hk).trans (if_pos ((congrArg (Prod.mk (γ R p)) hm).trans hk)).symm
      · exact (if_neg hk).trans
          (if_neg fun h => hk ((congrArg (Prod.mk (γ R p)) hm).symm.trans h)).symm

/-- **The rooted labelled copy with its value shares is exact if and only if the skeleton is**, on
every countable skeleton, at every charge and every row, when the label weights sum to one at every
rule. -/
theorem LabeledCopy.isExactProfile_valueShares_iff (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1) (s : V) :
    (rootedCopy G Φ s).IsExactProfile (copyCharge Φ γ s γ₀) (valueShares Φ sp ν s) ↔
      G.IsExactProfile γ sp := by
  refine ((LabeledCopy.isPricingLumpingOf_valueShares γ γ₀ sp ν hν s).isExactProfile_iff ?_).trans
    (isExactProfile_addStart_iff s _ _)
  rintro (_ | R)
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨R, Classical.arbitrary _⟩, rfl⟩

end Values

end CountableSkeleton

end PricedGrammars
