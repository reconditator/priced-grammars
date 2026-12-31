/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingLumping
import PricedGrammars.Countable.FixedPointExactFiniteRules

/-!
# The lumped pricing on the classes of a partition

Let `π : V → W` send each rule of a countable skeleton `G` onto its class, `γ` be a charge and `m`
shares, with a nonzero share on some production of every rule. The *joint mass* at a rule `R` of a
pair `x = (charge, class counts)` is the total share at `R` of the productions with that charge and
that vector of class counts of the references. When the pricing `(γ, m)` is lumpable over `π` (the
joint masses depend only on the class), its *lumped pricing* is the countable skeleton on the
classes whose productions at a class are the pairs of positive joint mass there, each with that
charge, a reference multiset of those class counts, and its joint mass as its share. The pricing
`(γ, m)` lumps onto it, so its least fixed point is the lumped pricing's least fixed point lifted
along `π`; the lumped shares of a share profile are a share profile.

## Main definitions

* `CountableSkeleton.jointMass` — the joint mass of a pair (charge, class counts) at a rule.
* `CountableSkeleton.lumpedSkeleton` — the skeleton of the lumped pricing on the classes.
* `CountableSkeleton.lumpedCharge`, `CountableSkeleton.lumpedShares` — its charge and shares.

## Main results

* `CountableSkeleton.IsPricingLumpable.isPricingLumpingOf_lumpedSkeleton` — a lumpable pricing
  lumps onto its lumped pricing; any charge, any shares with a positive share at every rule.
* `CountableSkeleton.IsPricingLumpable.chargedLfp_eq_lumpedSkeleton_comp` — its least
  fixed point is the lumped pricing's lifted along `π`.
* `CountableSkeleton.isShareProfile_lumpedShares` — the lumped shares of a share profile are a
  share profile.
* `CountableSkeleton.IsPricingLumpable.isExactProfile_of_isPositiveCharge` — with finitely many
  classes, at a positive charge and unnormalised shares of share scale at most one at every rule, a
  lumpable pricing is exact: no charge floor, no productive skeleton, and `π` need not be onto.
* `CountableSkeleton.IsPricingLumpable.lumpedPricing_spec` — with finitely many classes, on a
  productive skeleton at a share profile and a positive charge: the lumping onto the lumped
  pricing, the lifted fixed point, bounded, exact, the pricing output lumpable, together.

## Modeling decisions

* **A class read at a representative.** The lumped pricing reads the joint masses at a chosen
  rule of each class (`Function.surjInv`); for a lumpable pricing every rule of the class gives
  the same masses, so the choice is immaterial to the lumping. The map `π` is onto.
* **Pairs as productions.** Two productions of `G` with one charge and one vector of class counts
  become one production of the lumped pricing; at the zero function in place of the charge its
  productions at a class are the class-count vectors of positive mass there.
* **Read, not formed.** The lumped shares are joint masses of the given shares; nothing is read
  from a law.

## Scope

Boundedness is that of `PricedGrammars.Countable.PricingLumping`, read here only in the packaged
statement, which assumes finitely many classes, a productive skeleton, a share profile and a
positive charge. Exactness is stated with finitely many classes only. Nothing is claimed for
pricings that are not lumpable (the lumped pricing is still defined, at the chosen representatives).

## Tags

lumpable, lumped pricing, quotient, joint mass, charge, share profile, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} (G : CountableSkeleton V)

open Classical in
/-- **The joint mass** at `R` of a pair `x = (charge, class counts)`: the total share of the
productions of `R` with that charge and that vector of class counts of the references. -/
def jointMass (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (π : V → W)
    (R : V) (x : ℝ≥0 × (W →₀ ℕ)) : ℝ≥0∞ :=
  ∑' p, if (γ R p, (G.mult R p).mapDomain π) = x then m R p else 0

variable {G}

/-- A pair of positive joint mass is the pair of some production. -/
theorem jointMass_ne_zero_mem_range {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {π : V → W} {R : V} {x : ℝ≥0 × (W →₀ ℕ)}
    (hx : G.jointMass γ m π R x ≠ 0) :
    x ∈ Set.range fun p : G.Production R => (γ R p, (G.mult R p).mapDomain π) := by
  by_contra hno
  refine hx (ENNReal.tsum_eq_zero.2 fun p => ?_)
  rw [if_neg fun hp => hno ⟨p, hp⟩]

/-- A production of positive share gives its pair a positive joint mass. -/
theorem jointMass_ne_zero_of_ne_zero {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {π : V → W} {R : V} {p : G.Production R}
    (hp : m R p ≠ 0) : G.jointMass γ m π R (γ R p, (G.mult R p).mapDomain π) ≠ 0 := by
  classical
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hp) ?_)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum p)
  rw [if_pos rfl]

variable (G) in
/-- **The skeleton of the lumped pricing**: the classes as rules; at a class, the pairs (charge,
class counts) of positive joint mass at a chosen rule of the class, each with its class counts as
its reference multiset. Here the map `π` from the rules to the classes is onto and every rule has a
production of nonzero share. -/
def lumpedSkeleton (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {π : V → W}
    (hπ : Function.Surjective π) (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) :
    CountableSkeleton W where
  Production a := {x : ℝ≥0 × (W →₀ ℕ) // G.jointMass γ m π (Function.surjInv hπ a) x ≠ 0}
  countable a :=
    ((Set.countable_range _).mono fun _ hx => jointMass_ne_zero_mem_range hx).to_subtype
  nonempty a := by
    obtain ⟨p, hp⟩ := hm (Function.surjInv hπ a)
    exact ⟨⟨_, jointMass_ne_zero_of_ne_zero hp⟩⟩
  mult _ x := x.1.2

/-- **The charge of the lumped pricing**: the charge of the pair. Here the map `π` from the rules to
the classes is onto and every rule has a production of nonzero share. -/
def lumpedCharge (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {π : V → W}
    (hπ : Function.Surjective π) (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) :
    ∀ a, (G.lumpedSkeleton γ m hπ hm).Production a → ℝ≥0 :=
  fun _ x => x.1.1

/-- **The shares of the lumped pricing**: the joint mass of the pair. Here the map `π` from the
rules to the classes is onto and every rule has a production of nonzero share. -/
def lumpedShares (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {π : V → W}
    (hπ : Function.Surjective π) (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) :
    ∀ a, (G.lumpedSkeleton γ m hπ hm).Production a → ℝ≥0∞ :=
  fun a x => G.jointMass γ m π (Function.surjInv hπ a) x.1

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {π : V → W}

open Classical in
/-- **A lumpable pricing lumps onto its lumped pricing**: at every rule the joint masses of (charge,
class counts) are those of the lumped pricing's productions at its class. Here the map `π` from the
rules to the classes is onto and every rule has a production of nonzero share. -/
theorem IsPricingLumpable.isPricingLumpingOf_lumpedSkeleton (h : G.IsPricingLumpable γ m π)
    (hπ : Function.Surjective π) (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) :
    G.IsPricingLumpingOf (G.lumpedSkeleton γ m hπ hm) π γ m (G.lumpedCharge γ m hπ hm)
      (G.lumpedShares γ m hπ hm) := by
  intro R x
  set R₀ := Function.surjInv hπ (π R)
  have hR₀ : π R₀ = π R := Function.surjInv_eq hπ (π R)
  change G.jointMass γ m π R x = ∑' x' : {x' // G.jointMass γ m π R₀ x' ≠ 0},
    (if (x'.1.1, x'.1.2) = x then G.jointMass γ m π R₀ x'.1 else 0)
  have hJ : G.jointMass γ m π R₀ x = G.jointMass γ m π R x := h R₀ R hR₀ x
  simp only [Prod.mk.eta]
  by_cases hx : G.jointMass γ m π R₀ x = 0
  · rw [← hJ, hx, eq_comm]
    refine ENNReal.tsum_eq_zero.2 fun x' => ?_
    split_ifs with hx'
    · rw [hx', hx]
    · rfl
  · rw [tsum_eq_single ⟨x, hx⟩, if_pos rfl, hJ]
    intro x' hne
    rw [if_neg fun heq => hne (Subtype.ext heq)]

/-- **The least fixed point of a lumpable pricing is the lumped pricing's, lifted along `π`.** Here
the map `π` from the rules to the classes is onto and every rule has a production of nonzero share.
-/
theorem IsPricingLumpable.chargedLfp_eq_lumpedSkeleton_comp
    (h : G.IsPricingLumpable γ m π) (hπ : Function.Surjective π)
    (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) :
    G.chargedLfp γ m = (G.lumpedSkeleton γ m hπ hm).chargedLfp
      (G.lumpedCharge γ m hπ hm) (G.lumpedShares γ m hπ hm) ∘ π :=
  (h.isPricingLumpingOf_lumpedSkeleton hπ hm).chargedLfp_eq_comp

open Classical in
/-- The joint masses at a rule add up to its share scale. -/
theorem tsum_jointMass (R : V) : ∑' x, G.jointMass γ m π R x = G.shareScale m R := by
  rw [shareScale_apply]
  unfold jointMass
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  simp only [eq_comm (a := (γ R p, (G.mult R p).mapDomain π))]
  exact tsum_ite_eq _ _

/-- **The lumped shares of a share profile are a share profile.** Here the map `π` from the rules to
the classes is onto. -/
theorem isShareProfile_lumpedShares (hπ : Function.Surjective π)
    (hm : ∀ R, ∃ p : G.Production R, m R p ≠ 0) (hsp : G.IsShareProfile m) :
    (G.lumpedSkeleton γ m hπ hm).IsShareProfile (G.lumpedShares γ m hπ hm) := by
  have hsum : ∀ a, ∑' x : (G.lumpedSkeleton γ m hπ hm).Production a,
      G.lumpedShares γ m hπ hm a x = 1 := fun a => by
    change ∑' x : ↥{x | G.jointMass γ m π (Function.surjInv hπ a) x ≠ 0},
      G.jointMass γ m π (Function.surjInv hπ a) x.1 = 1
    rw [tsum_subtype_eq_of_support_subset (s := {x | G.jointMass γ m π (Function.surjInv hπ a) x
      ≠ 0}) fun x hx => hx, tsum_jointMass, hsp.2]
  refine ⟨fun a x => ⟨pos_iff_ne_zero.2 x.2, ne_top_of_le_ne_top ENNReal.one_ne_top ?_⟩, hsum⟩
  rw [← hsum a]
  exact ENNReal.le_tsum x

/-- A share profile has a positive share at every rule. -/
theorem IsShareProfile.exists_ne_zero (hsp : G.IsShareProfile m) (R : V) :
    ∃ p : G.Production R, m R p ≠ 0 :=
  ⟨Classical.arbitrary _, (hsp.1 R _).1.ne'⟩

/-- With finitely many classes and a map `π` onto them, at a positive charge and unnormalised shares
of share scale at most one at every rule, a lumpable pricing has harmonic part zero at its least
fixed point. -/
private theorem isExactProfile_of_isPositiveCharge_of_surjective [Finite W]
    (h : G.IsPricingLumpable γ m π) (hπ : Function.Surjective π)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) : G.IsExactProfile γ m := by
  have hne : ∀ R, ∃ p : G.Production R, m R p ≠ 0 := fun R =>
    ⟨Classical.arbitrary _, (hm R _).1.ne'⟩
  have hle : ∀ a, (G.lumpedSkeleton γ m hπ hne).shareScale (G.lumpedShares γ m hπ hne) a ≤ 1 :=
    fun a => by
      rw [shareScale_apply]
      exact ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_eq
        (tsum_jointMass (Function.surjInv hπ a))).trans (hs _)
  refine ((h.isPricingLumpingOf_lumpedSkeleton hπ hne).isExactProfile_iff hπ).2
    (isExactProfile_of_finite_of_isPositiveCharge (fun a x => ?_) (fun a x =>
      ⟨pos_iff_ne_zero.2 x.2, ne_top_of_le_ne_top ENNReal.one_ne_top ?_⟩) hle)
  · obtain ⟨p, hp⟩ := jointMass_ne_zero_mem_range x.2
    change 0 < x.1.1
    rw [← hp]
    exact hγ _ p
  · have := hle a
    rw [shareScale_apply] at this
    exact (ENNReal.le_tsum x).trans this

/-- **Exact at a positive charge**: with finitely many classes, at a positive charge and
unnormalised shares of share scale at most one at every rule, a lumpable pricing has harmonic part
zero at its least fixed point; no charge floor and no productive skeleton. -/
theorem IsPricingLumpable.isExactProfile_of_isPositiveCharge [Finite W]
    (h : G.IsPricingLumpable γ m π) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) : G.IsExactProfile γ m := by
  classical
  refine isExactProfile_of_isPositiveCharge_of_surjective
    (π := Set.rangeFactorization π) (fun R R' hRR' x => ?_)
    Set.rangeFactorization_surjective hγ hm hs
  have hv : Function.Injective (Finsupp.mapDomain (M := ℕ) (Subtype.val : Set.range π → W)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  have key : ∀ (S : V) (p : G.Production S),
      ((γ S p, (G.mult S p).mapDomain (Set.rangeFactorization π)) = x ↔
        (γ S p, (G.mult S p).mapDomain π) = (x.1, x.2.mapDomain Subtype.val)) := fun S p => by
    have e : (G.mult S p).mapDomain π =
        ((G.mult S p).mapDomain (Set.rangeFactorization π)).mapDomain Subtype.val := by
      rw [← Finsupp.mapDomain_comp]; rfl
    rw [e, Prod.ext_iff, Prod.ext_iff]
    exact and_congr Iff.rfl hv.eq_iff.symm
  have := h R R' (congrArg Subtype.val hRR') (x.1, x.2.mapDomain Subtype.val)
  simpa only [key] using this

/-- **A lumpable pricing lumps onto its lumped pricing, with its fixed point lifted.** On a
productive skeleton with a partition onto finitely many classes, at a share profile and a positive
charge that lump along it: the pricing lumps onto its lumped pricing (one production per
pair of positive joint mass at a class, with that charge, those class counts and that joint mass
as its share), whose shares are a share profile; the least fixed point is the lumped pricing's
lifted along `π`, and likewise at every pricing on the classes onto which the pricing lumps; it is
bounded, the profile is exact, and the pricing output at it is lumpable. -/
theorem IsPricingLumpable.lumpedPricing_spec [Finite W] (h : G.IsPricingLumpable γ m π)
    (hπ : Function.Surjective π) (hG : G.Productive) (hsp : G.IsShareProfile m)
    (hγ : G.IsPositiveCharge γ) :
    G.IsPricingLumpingOf (G.lumpedSkeleton γ m hπ hsp.exists_ne_zero) π γ m
        (G.lumpedCharge γ m hπ hsp.exists_ne_zero) (G.lumpedShares γ m hπ hsp.exists_ne_zero) ∧
      (G.lumpedSkeleton γ m hπ hsp.exists_ne_zero).IsShareProfile
        (G.lumpedShares γ m hπ hsp.exists_ne_zero) ∧
      G.chargedLfp γ m = (G.lumpedSkeleton γ m hπ hsp.exists_ne_zero).chargedLfp
        (G.lumpedCharge γ m hπ hsp.exists_ne_zero) (G.lumpedShares γ m hπ hsp.exists_ne_zero) ∘ π ∧
      (∀ (G' : CountableSkeleton W) (γ' : ∀ a, G'.Production a → ℝ≥0)
        (m' : ∀ a, G'.Production a → ℝ≥0∞), G.IsPricingLumpingOf G' π γ m γ' m' →
          G.chargedLfp γ m = G'.chargedLfp γ' m' ∘ π) ∧
      m ∈ G.boundedChargeProfiles γ ∧ G.IsExactProfile γ m ∧
      G.IsLumpable (G.pricingOutput γ m (G.chargedLfp γ m)) π :=
  ⟨h.isPricingLumpingOf_lumpedSkeleton hπ hsp.exists_ne_zero,
    isShareProfile_lumpedShares hπ hsp.exists_ne_zero hsp,
    h.chargedLfp_eq_lumpedSkeleton_comp hπ hsp.exists_ne_zero,
    fun _ _ _ hL => hL.chargedLfp_eq_comp,
    ⟨hsp, lt_top_iff_ne_top.2 <| ne_of_eq_of_ne
      (Equiv.iSup_comp (g := G.chargedLfp γ m) (Equiv.subtypeUnivEquiv hG)).symm
      (h.iSup_chargedLfp_ne_top hsp.1)⟩,
    h.isExactProfile_of_isPositiveCharge hγ hsp.1 fun R => (hsp.2 R).le,
    h.isLumpable_pricingOutput_chargedLfp⟩

end CountableSkeleton

end PricedGrammars
