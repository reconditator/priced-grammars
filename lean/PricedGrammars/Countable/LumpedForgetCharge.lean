/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LumpedPricing
public import PricedGrammars.Countable.LumpedQuotient

/-!
# The two lumped skeletons: forgetting the charge

Lump the rules of a countable skeleton along a surjection `π` onto the classes. The pricing side
(`CountableSkeleton.lumpedSkeleton`) keeps at a class the pairs (charge, class counts) of
positive share mass at a chosen rule of the class; the law side
(`CountableSkeleton.ProperLaw.lumpedSkeleton`) keeps the class-count vectors of positive mass
under the law at a chosen rule. Both choose the same rule. Where the shares and the law have the
same support, forgetting the charge maps the productions of the pricing side onto those of the law
side at every class, keeping the references (the class counts).

## Main definitions

* `CountableSkeleton.lumpedForgetCharge` — a production (charge, class counts) of the pricing-side
  lumped skeleton, sent to its class counts as a production of the law-side one.

## Main results

* `CountableSkeleton.lumpedSkeleton_mult_lumpedForgetCharge` — forgetting the charge keeps the
  references.
* `CountableSkeleton.lumpedForgetCharge_surjective` — it is onto at every class.

## Modeling decisions

* **Shares and law are separate data.** The pricing side reads a charge `γ` and shares `m`, the law
  side a proper law `Q`; the map takes one hypothesis joining them, that `m R p ≠ 0` exactly when
  `Q` gives `p` positive mass (as at a pricing output with finite positive expected charges).

## Scope

* Injectivity is not stated: a production of the pricing side is a pair (charge, class counts),
  one of the law side a class-count vector, and the map forgets the charge.
* Nothing is said about the lumped charges, shares or laws themselves.

## Tags

countable skeleton, lumping, lumped skeleton, quotient law, pricing, forgetting the charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

variable [Countable W]

open Classical in
/-- **Forgetting the charge**: a production (charge, class counts) of the pricing-side lumped
skeleton, read as its class counts, a production of the law-side lumped skeleton, where the shares
and the law have the same support. -/
def lumpedForgetCharge (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {π : V → W} (hπ : Function.Surjective π) (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0)
    (Q : G.ProperLaw) (hsupp : ∀ R (p : G.Production R), m R p ≠ 0 ↔ Q.rows R p ≠ 0) (a : W)
    (x : (G.lumpedSkeleton γ m hπ hm).Production a) : (Q.lumpedSkeleton π).Production a :=
  ⟨x.1.2, by
    obtain ⟨x, hx⟩ := x
    obtain ⟨p, hp⟩ : ∃ p, (if (γ _ p, (G.mult _ p).mapDomain π) = x then m _ p else 0) ≠ 0 := by
      by_contra h
      exact hx (ENNReal.tsum_eq_zero.2 fun p => not_not.1 fun hne => h ⟨p, hne⟩)
    have hpx : (γ _ p, (G.mult _ p).mapDomain π) = x := by
      by_contra h
      exact hp (if_neg h)
    rw [if_pos hpx] at hp
    rw [PMF.mem_support_iff, lumpedRow_surjInv Q hπ, ProperLaw.classCountLaw_apply]
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 ((hsupp _ p).1 hp)) ?_)
    refine le_of_eq_of_le ?_ (ENNReal.le_tsum p)
    rw [if_pos (congrArg Prod.snd hpx)]⟩

/-- **Forgetting the charge keeps the class counts**, for a surjective `π` where the shares and the
law have the same support. -/
theorem lumpedSkeleton_mult_lumpedForgetCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {π : V → W} (hπ : Function.Surjective π)
    (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) (Q : G.ProperLaw)
    (hsupp : ∀ R (p : G.Production R), m R p ≠ 0 ↔ Q.rows R p ≠ 0) (a : W)
    (x : (G.lumpedSkeleton γ m hπ hm).Production a) :
    (Q.lumpedSkeleton π).mult a (lumpedForgetCharge γ m hπ hm Q hsupp a x) =
      (G.lumpedSkeleton γ m hπ hm).mult a x :=
  rfl

/-- **The law-side lumped skeleton is the image of the pricing-side one**: forgetting the charge is
onto at every class, for a surjective `π`, where the shares and the law have the same support. -/
theorem lumpedForgetCharge_surjective (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {π : V → W} (hπ : Function.Surjective π)
    (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) (Q : G.ProperLaw)
    (hsupp : ∀ R (p : G.Production R), m R p ≠ 0 ↔ Q.rows R p ≠ 0) (a : W) :
    Function.Surjective (lumpedForgetCharge γ m hπ hm Q hsupp a) := by
  classical
  rintro ⟨c, hc⟩
  rw [PMF.mem_support_iff, lumpedRow_surjInv Q hπ, ProperLaw.classCountLaw_apply] at hc
  obtain ⟨p, hp⟩ : ∃ p, (if (G.mult _ p).mapDomain π = c then Q.rows _ p else 0) ≠ 0 := by
    by_contra h
    exact hc (ENNReal.tsum_eq_zero.2 fun p => not_not.1 fun hne => h ⟨p, hne⟩)
  have hpc : (G.mult _ p).mapDomain π = c := by
    by_contra h
    exact hp (if_neg h)
  rw [if_pos hpc] at hp
  exact ⟨⟨_, jointMass_ne_zero_of_ne_zero ((hsupp _ p).2 hp)⟩, Subtype.ext hpc⟩

end CountableSkeleton

end PricedGrammars
