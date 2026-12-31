/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Charge
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.Shares

/-!
# Masks on a countable skeleton, and class WF under masks

A *mask* on a countable skeleton keeps, at every rule, a nonempty set `A R` of its productions.
The *masked skeleton* has the same rules, the kept productions and their references. Every reference
of the masked skeleton is one of the skeleton's, so reach only shrinks and every component of the
masked skeleton lies inside a component of the skeleton. Class WF passes to the masked skeleton:
its components are subsets of finite components, and an infinite strictly descending chain of
masked components would, by well-foundedness of the skeleton's components, eventually sit inside
one finite component of the skeleton while its members stay distinct, which is impossible.

## Main definitions

* `CountableSkeleton.maskSub` — the masked skeleton of a mask `A` with nonempty kept rows.

## Main results

* `CountableSkeleton.Refs.of_maskSub`, `CountableSkeleton.reach_of_reach_maskSub` — a reference,
  and reach, in the masked skeleton are a reference, and reach, in the skeleton.
* `CountableSkeleton.component_maskSub_subset` — every component of the masked skeleton lies in
  the component of the skeleton through the same rule.
* `CountableSkeleton.IsClassWF.maskSub` — class WF is closed under masks; no hypothesis beyond
  nonempty kept rows.
* `CountableSkeleton.IsPositiveCharge.maskSub`, `CountableSkeleton.HasPositiveRuleFloor.maskSub`,
  `CountableSkeleton.IsUnnormalizedShares.maskSub`, `CountableSkeleton.shareScale_maskSub_le` — a
  charge positive on every production, the positive rule floor (RF) and unnormalised shares pass to
  the kept productions, whose share scale is at most the skeleton's.

## Modeling decisions

* **A mask is a set of kept productions per rule**, `A R : Set (G.Production R)`, mirroring the
  finite library's `Skeleton.maskSub` (there a `Finset`); the kept sets of productions must be
  nonempty because a countable skeleton has a production at every rule.
* **Charges and shares are read on the kept productions** as `fun R p => γ R p.1` and
  `fun R p => m R p.1`: nothing is renormalised, so the shares of a profile restricted to a mask
  are unnormalised shares of share scale at most one.

## Scope

* No productivity of the masked skeleton is claimed (a mask can drop every production through
  which a rule finishes), and no pricing on the masked skeleton is compared with the skeleton's.
* Class WF reads the skeleton alone: a law on the skeleton (a pricing output, a conditioned law)
  leaves it unchanged, so closure under those readings needs no statement.

## Tags

countable skeleton, mask, sub-skeleton, component, class WF, well-founded
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The masked skeleton** of a mask `A`, which keeps at every rule a nonempty set `A R` of its
productions: the same rules, the kept productions, and their references. -/
def maskSub (A : ∀ R, Set (G.Production R)) (hA : ∀ R, (A R).Nonempty) : CountableSkeleton V where
  Production R := A R
  countable _ := Subtype.countable
  nonempty R := (hA R).to_subtype
  mult R p := G.mult R p.1

variable {G} {A : ∀ R, Set (G.Production R)} {hA : ∀ R, (A R).Nonempty}

@[simp]
theorem maskSub_mult (R : V) (p : (G.maskSub A hA).Production R) :
    (G.maskSub A hA).mult R p = G.mult R p.1 := rfl

/-- A reference of the masked skeleton is a reference of the skeleton. -/
theorem Refs.of_maskSub {R S : V} (h : (G.maskSub A hA).Refs R S) : G.Refs R S :=
  let ⟨p, hp⟩ := h
  ⟨p.1, hp⟩

/-- **Reach only shrinks under a mask**: reach in the masked skeleton is reach in the skeleton. -/
theorem reach_of_reach_maskSub {R S : V} (h : (G.maskSub A hA).Reach R S) : G.Reach R S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (Refs.of_maskSub hbc)

/-- **The components of a masked skeleton refine the skeleton's**: the component of `R` in the
masked skeleton lies in the component of `R` in the skeleton. -/
theorem component_maskSub_subset (R : V) : (G.maskSub A hA).component R ⊆ G.component R :=
  fun _ h => ⟨reach_of_reach_maskSub h.1, reach_of_reach_maskSub h.2⟩

/-- The order of components passes from the masked skeleton to the skeleton. -/
theorem toComponent_le_toComponent_of_maskSub {R S : V}
    (h : (G.maskSub A hA).toComponent R ≤ (G.maskSub A hA).toComponent S) :
    G.toComponent R ≤ G.toComponent S :=
  toComponent_le_toComponent_iff.mpr (reach_of_reach_maskSub (toComponent_le_toComponent_iff.mp h))

/-- **Class WF is closed under masks**: the masked skeleton of a skeleton in class WF is in class
WF. -/
theorem IsClassWF.maskSub (hWF : G.IsClassWF) (A : ∀ R, Set (G.Production R))
    (hA : ∀ R, (A R).Nonempty) : (G.maskSub A hA).IsClassWF := by
  refine ⟨fun R => (hWF.1 R).subset (component_maskSub_subset R), ?_⟩
  have := hWF.2
  refine ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => ?_⟩⟩
  have hsa : StrictAnti f := strictAnti_nat_of_succ_lt hf
  choose r hr using fun n => Quotient.exists_rep (f n)
  have hr' : ∀ n, (G.maskSub A hA).toComponent (r n) = f n := hr
  have hanti : Antitone fun n => G.toComponent (r n) := antitone_nat_of_succ_le fun n => by
    refine toComponent_le_toComponent_of_maskSub (hA := hA) ?_
    rw [hr', hr']
    exact (hf n).le
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition hanti
  have hmem : ∀ n, r (N + n) ∈ G.component (r N) := fun n =>
    toComponent_eq_toComponent_iff.mp (hN (N + n) (Nat.le_add_right N n))
  have := (hWF.1 (r N)).to_subtype
  refine not_injective_infinite_finite (fun n => (⟨r (N + n), hmem n⟩ : G.component (r N))) ?_
  intro a b hab
  have hrab : r (N + a) = r (N + b) := congrArg Subtype.val hab
  have hfab : f (N + a) = f (N + b) := by rw [← hr', ← hr', hrab]
  exact Nat.add_left_cancel (hsa.injective hfab)

/-! ### Charges and shares on the kept productions -/

/-- A charge positive on every production is positive on every kept production. -/
theorem IsPositiveCharge.maskSub {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) :
    (G.maskSub A hA).IsPositiveCharge fun R p => γ R p.1 :=
  fun R p => hγ R p.1

/-- Unnormalised shares stay unnormalised shares on the kept productions. -/
theorem IsUnnormalizedShares.maskSub {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) : (G.maskSub A hA).IsUnnormalizedShares fun R p => m R p.1 :=
  fun R p => hm R p.1

/-- The share scale on the kept productions is at most the skeleton's. -/
theorem shareScale_maskSub_le (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    (G.maskSub A hA).shareScale (fun R p => m R p.1) R ≤ G.shareScale m R :=
  ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

/-- **The positive rule floor (RF) passes to a mask**: the kept productions' series `Σ m_p/γ(p)` is
at most the series over the rule's productions. -/
theorem HasPositiveRuleFloor.maskSub {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hrf : G.HasPositiveRuleFloor γ m) :
    (G.maskSub A hA).HasPositiveRuleFloor (fun R p => γ R p.1) fun R p => m R p.1 :=
  fun R => ne_top_of_le_ne_top (hrf R)
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun p => m R p / (γ R p : ℝ≥0∞)))

end CountableSkeleton

end PricedGrammars

end
