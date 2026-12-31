/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryFormShape
public import PricedGrammars.Countable.ChoiceTrie
public import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Structure changes on countable skeletons: finitely many productions at every rule of the binary
forms, the killed region of the binary form, and the pricing along a bisimulation merge

The binary form along a production enumeration and the binarised choice trie of a prefix code have
finitely many productions at every rule (so their bound of two productions is a real bound). The
killed region of the binary form at its original rules has no cycle, on every countable skeleton.
Along a bisimulation merge with a pulled-back charge and share-consistent shares the pricing lumps:
the tree system, the harmonic sums, the positive rule floor, the least fixed point and the mean
matrix of the pricing output all read through the rule map; and onto a skeleton with finitely many
productions at every rule and a positive charge, the positive rule floor holds at finite shares.

## Main results

* `PricedGrammars.CountableSkeleton.finite_production_binaryForm`,
  `PricedGrammars.CountableSkeleton.PrefixCode.finite_production_choiceTrie`,
  `PricedGrammars.CountableSkeleton.PrefixCode.finite_production_binarize_choiceTrie` — finitely
  many productions at every rule.
* `PricedGrammars.CountableSkeleton.ProductionEnumeration.not_transGen_killedRegion_binaryForm` —
  the killed region of the binary form has no cycle; every production enumeration.
* `PricedGrammars.CountableSkeleton.IsBisimulationMerge.pricing_readings` — the pricing along a
  merge, whole; no finiteness, floor, productivity or normalisation.
* `CountableSkeleton.IsBisimulationMerge.hasPositiveRuleFloor_of_hasFiniteProductions` —
  (RF) onto a skeleton with finitely many productions at every rule and a positive charge, at finite
  shares.

## Modeling decisions

* A merge is `CountableSkeleton.IsBisimulationMerge`; the charge is pulled back
  (`γ R p = γ' (π R) (f R p)`) and the shares share-consistent (`sp R p = sp' (π R) (f R p)`).

## Scope

* The positive rule floor uses only finitely many productions at every rule of the merged skeleton,
  not finitely many rules.

## Tags

binary form, choice trie, killed region, bisimulation merge, pricing lumping
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The binary form has finitely many productions at every rule.** -/
theorem finite_production_binaryForm {e : G.ProductionEnumeration} (r : (choiceChain e).FactorRule)
    :
    Finite ((binaryForm e).Production r) := by
  rcases r with r | f
  · change Finite (Option {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1})
    infer_instance
  · change Finite Unit
    infer_instance

namespace PrefixCode

/-- **The choice trie of a prefix code has finitely many productions at every rule.** -/
theorem finite_production_choiceTrie (C : G.PrefixCode) (r : C.TrieRule) :
    Finite ((choiceTrie C).Production r) := by
  classical
  let f : C.TrieProduction r → Bool := fun q => match q with
    | Sum.inl b => b.1
    | Sum.inr _ => false
  have hinj : Function.Injective f := by
    have hmix : ∀ (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
        (p : {p : G.Production r.1 // C.code r.1 p = r.2.1}), False := by
      rintro ⟨b, p', hb⟩ ⟨p, hp⟩
      have h1 : C.code r.1 p <+: C.code r.1 p' :=
        hp ▸ (List.prefix_append _ _).trans hb
      have h2 := C.code_eq_of_prefix h1
      subst h2
      have := hb.length_le
      rw [List.length_append, hp] at this
      simp at this
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hmix a b).elim
    · exact (hmix b a).elim
    · exact congrArg Sum.inr (Subtype.ext (C.injective _ (a.2.trans b.2.symm)))
  exact Finite.of_injective f hinj

/-- **The binarised choice trie has finitely many productions at every rule.** -/
theorem finite_production_binarize_choiceTrie (C : G.PrefixCode)
    (r : (choiceTrie C).FactorRule) : Finite ((binarize (choiceTrie C)).Production r) := by
  rcases r with r | f
  · exact C.finite_production_choiceTrie r
  · change Finite Unit
    infer_instance

end PrefixCode

namespace ProductionEnumeration

/-- **The killed region of the binary form has no cycle**: no rule outside the original rules
reaches itself in the killed region at the original rules; every production enumeration. -/
theorem not_transGen_killedRegion_binaryForm (e : G.ProductionEnumeration)
    (a : (choiceChain e).FactorRule) :
    ¬ Relation.TransGen ((binaryForm e).killedRegion (binaryCore e)).Refs a a := by
  intro h
  have key : ∀ x y, ((binaryForm e).killedRegion (binaryCore e)).Refs x y →
      (binaryForm e).Refs x y ∧ y ∉ binaryCore e := by
    intro x y hxy
    obtain ⟨q, hq⟩ := hxy
    rw [killedRegion_mult_apply] at hq
    by_cases hy : y ∈ binaryCore e
    · rw [if_pos hy] at hq
      exact absurd rfl hq
    · rw [if_neg hy] at hq
      exact ⟨⟨q, hq⟩, hy⟩
  have lift : ∀ {x y}, Relation.TransGen ((binaryForm e).killedRegion (binaryCore e)).Refs x y →
      Relation.TransGen (fun a b => (binaryForm e).Refs a b ∧ b ∉ binaryCore e) x y := by
    intro x y hxy
    induction hxy with
    | single hab => exact .single (key _ _ hab)
    | tail _ hbc ih => exact ih.tail (key _ _ hbc)
  exact not_transGen_refs_outside_binaryCore e a (lift h)

end ProductionEnumeration

namespace IsBisimulationMerge

variable {W : Type*} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)} {γ : ∀ R, G.Production R → ℝ≥0}
  {γ' : ∀ a, G'.Production a → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞}
  {sp' : ∀ a, G'.Production a → ℝ≥0∞}

/-- **The pricing along a bisimulation merge**, whole: with the charge pulled back and the shares
share-consistent, the tree system at `x ∘ π` reads through `π`, the harmonic sums of the rows agree,
the positive rule floor (RF) holds on one side iff on the other, the least fixed point of `G` is
that of `G'` read through `π`, and the mean matrix of the pricing output at `x ∘ π` lumps onto that
of `G'` at `x`. -/
theorem pricing_readings (h : G.IsBisimulationMerge G' s π f)
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hsp : ∀ R p, sp R p = sp' (π R) (f R p)) :
    (∀ x : W → ℝ≥0∞, G.chargedPhiAtShares γ sp (x ∘ π) = G'.chargedPhiAtShares γ' sp' x ∘ π) ∧
      (∀ R, ∑' p, sp R p / (γ R p : ℝ≥0∞) = ∑' p', sp' (π R) p' / (γ' (π R) p' : ℝ≥0∞)) ∧
      (G.HasPositiveRuleFloor γ sp ↔ G'.HasPositiveRuleFloor γ' sp') ∧
      G.chargedLfp γ sp = G'.chargedLfp γ' sp' ∘ π ∧
      ∀ x : W → ℝ≥0∞, NonnegKernel.IsLumpingOf π (G.meanMatrix (G.pricingOutput γ sp (x ∘ π)))
        (G'.meanMatrix (G'.pricingOutput γ' sp' x)) := by
  have hL := h.isPricingLumpingOf hγ hsp
  exact ⟨hL.chargedPhiAtShares_comp, h.tsum_div_eq hγ hsp, h.hasPositiveRuleFloor_iff hγ hsp,
    hL.chargedLfp_eq_comp,
    fun x => (hL.isLumpingOf_pricingOutput x).isLumpingOf_meanMatrix⟩

/-- **(RF) along a merge onto a skeleton with finitely many productions at every rule**: onto a
skeleton with finitely many productions at every rule and a positive charge, finite share-consistent
shares have a positive rule floor at the pulled-back charge. -/
theorem hasPositiveRuleFloor_of_hasFiniteProductions (h : G.IsBisimulationMerge G' s π f)
    (hG' : G'.HasFiniteProductions) (hγ' : G'.IsPositiveCharge γ')
    (hγ : ∀ R p, γ R p = γ' (π R) (f R p)) (hfin : ∀ R p, sp R p ≠ ⊤)
    (hsp' : ∀ R p, sp R p = sp' (π R) (f R p)) : G.HasPositiveRuleFloor γ sp := by
  refine (h.hasPositiveRuleFloor_iff hγ hsp').2
    (CountableSkeleton.hasPositiveRuleFloor_of_hasFiniteProductions hG' hγ' fun a p' => ?_)
  obtain ⟨R, rfl⟩ := h.surjective a
  obtain ⟨p, rfl⟩ := (h.bijective R).2 p'
  rw [← hsp']
  exact hfin R p

end IsBisimulationMerge

end CountableSkeleton

end PricedGrammars
