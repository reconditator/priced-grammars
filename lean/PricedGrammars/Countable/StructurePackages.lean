/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryFormShape
public import PricedGrammars.Countable.ChoiceTrie
public import PricedGrammars.Countable.FragmentLimitIso
public import PricedGrammars.Countable.FragmentStepOrder
import PricedGrammars.Countable.BinaryFormInlining
import PricedGrammars.Countable.FragmentInliningClauses

/-!
# Structure changes on countable skeletons, stated whole

Three statements on GROUP, FACTOR and INLINE taken to the limit, each one conjunction of facts
proved in the modules it imports.

* The binary form has at most two productions per rule and at most two references per production,
  along a production enumeration and along any prefix code.
* The binary form of a skeleton along an enumeration: its core rule set is finite when the rules
  are; no cycle avoids the core rule set; along a rule with infinitely many productions each pass
  chain helper references the next in the killed region at the core rule set.
* INLINE at rules with countably many productions: each step a lift and a mask; each depth one lift
  and one mask; the limit is the set of stable fragments, isomorphic to the grammar inlined onto the
  core rule set where every rule of that set has a block; the lift half keeps reach, the mask half
  only removes references; the steps are order-free.

## Main results

* `CountableSkeleton.binaryForm_le_two_readings` — every countable skeleton; every enumeration and
  every prefix code.
* `CountableSkeleton.ProductionEnumeration.binaryForm_core_and_passChains` — every countable
  skeleton; the finiteness of the core rule set under finitely many rules; the pass chain at a rule
  with infinitely many productions.
* `CountableSkeleton.FragmentSystem.inline_limit_readings` — every countable skeleton, every set
  `V₀`; a block at every rule of `V₀` for the isomorphism with the inlined grammar.

## Modeling decisions

* Each package states its parts as they are proved, hypotheses where the parts have them; nothing
  is added. That the chain profile at a point of the harmonic ray is exact iff the point is the
  origin is `CountableSkeleton.isExactProfile_passStopRayProfile_iff`, beside the ray.

## Scope

* The transitivity of inlining (`V_0 ⊆ V_0′`) is stated by
  `NonnegKernel.firstEntranceKernel_firstEntranceKernel` and
  `CountableSkeleton.inlineOntoBlockEquiv` and is not repeated here.
* The comb shape of the binary form ("finite binary trees hanging off the pass chains") is not
  stated beyond the two-reference bound.

## Tags

countable skeleton, binary form, choice trie, inlining, fragment system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section BinaryForm

variable {V : Type*} {G : CountableSkeleton V}

/-- **The binary form has at most two productions per rule and two references per production**,
along every production enumeration (GROUP along the chain, then FACTOR) and along every prefix code
(GROUP along the choice trie, then FACTOR). -/
theorem binaryForm_le_two_readings :
    (∀ (e : G.ProductionEnumeration) (r : (choiceChain e).FactorRule),
      Nat.card ((binaryForm e).Production r) ≤ 2 ∧
        ∀ p : (binaryForm e).Production r, (binaryForm e).refCount p ≤ 2) ∧
    (∀ (C : G.PrefixCode) (r : (choiceTrie C).FactorRule),
      Nat.card ((binarize (choiceTrie C)).Production r) ≤ 2) ∧
    ∀ (C : G.PrefixCode) (r : (choiceTrie C).FactorRule)
      (p : (binarize (choiceTrie C)).Production r), (binarize (choiceTrie C)).refCount p ≤ 2 :=
  ⟨fun e r => ⟨natCard_production_binaryForm_le_two e r, refCount_binaryForm_le_two e r⟩,
    fun C r => C.natCard_production_binarize_choiceTrie_le_two r,
    fun C r p => C.refCount_binarize_choiceTrie_le_two r p⟩

namespace ProductionEnumeration

variable (e : G.ProductionEnumeration)

/-- **The core rule set and the pass chains of the binary form.** The core rule set (the original
rules) is finite when the rules are; no cycle of references avoids the core rule set; and along a
rule with infinitely many productions each pass chain helper references the next in the killed
region at the core rule set, where no rule lies on a cycle. -/
theorem binaryForm_core_and_passChains :
    (Finite V → (binaryCore e).Finite) ∧
    (∀ a : (choiceChain e).FactorRule,
      ¬ Relation.TransGen (fun a b => (binaryForm e).Refs a b ∧ b ∉ binaryCore e) a a) ∧
    ∀ {R : V} (hR : e.len R = ⊤),
      (∀ k : ℕ, ((binaryForm e).killedRegion (binaryCore e)).Refs
        (Sum.inl ⟨R, k, by simp [hR]⟩) (Sum.inl ⟨R, k + 1, by simp [hR]⟩)) ∧
      ∀ a, ¬ Relation.TransGen ((binaryForm e).killedRegion (binaryCore e)).Refs a a :=
  ⟨fun _ => binaryCore_finite e, not_transGen_refs_outside_binaryCore e,
    fun hR => e.binaryForm_descendingPassChain hR⟩

end ProductionEnumeration

end BinaryForm

section Inline

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace FragmentSystem

/-- **INLINE at rules with countably many productions, whole.** The steps (each a lift and then a
mask, keeping tiling; the expansion carries the mass), the depth systems (one lift and one mask
each, tiling), the limit (the stable fragments; isomorphic to the grammar inlined onto `V₀` given a
block at every rule of `V₀`; a marked production of a rule outside `V₀` whose only reference is that
rule stays a unit relation at every depth while every limit fragment has its holes in `V₀`); the
lift half keeps the transitive references (on a system over all rules that holds every production)
and every reference of a fragment skeleton is a path of `G`, the mask half only removes references;
and the order-freedom (lifts commute, steps at independent fragments of a tiling on productive rules
commute, the limit names no order). -/
theorem inline_limit_readings (V₀ : Set V) :
    ((∀ {W : Set V} (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R) (i : F.1.Hole),
      (K.inlineAt F i).frags =
        (K.lift (K.graftsAt F i) (K.graftsAt_isNode F i) (K.graftsAt_holeRule_mem F i)).frags \
          {⟨R, F.1⟩} ∧
      (K.IsTiling → (K.inlineAt F i).IsTiling)) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) (Q : ∀ R, G.Production R → ℝ≥0∞) {R : W}
      (d : (fragmentSkeleton K).Derivation R),
      G.derivMass Q (fragmentExpand K d) = (fragmentSkeleton K).derivMass (fragmentRows Q K) d) ∧
    (∀ h : ℕ, (depthSystem (G := G) V₀ (h + 1)).frags =
      ((depthSystem V₀ h).frags ∪ (depthSystem V₀ (h + 1)).frags) \
        {x | x ∈ (depthSystem V₀ h).frags ∧ ¬ Fragment.IsClosed V₀ x.2}) ∧
    (∀ h : ℕ, (depthSystem (G := G) V₀ h).IsTiling) ∧
    liminf (depthSystem (G := G) V₀) = {x | Fragment.IsBlockFragment V₀ x.2} ∧
    (∀ (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀}
      (σ : (G.inlineOnto V₀ hne).Derivation R),
      fragmentExpand (inlineOntoSystem V₀ hne) ((inlineOntoSystemIso hne).mapDerivation σ) =
        G.inlineOntoExpand V₀ hne σ) ∧
    (∀ (U : ∀ R, Set (G.Production R)) {T : V} (_ : T ∉ V₀) {p : G.Production T} (_ : p ∈ U T)
      (_ : G.mult T p = Finsupp.single T 1) (h : ℕ),
      unitRel U (depthSystem V₀ h) ⟨T, trivial⟩ ⟨T, trivial⟩) ∧
    (∀ x ∈ liminf (depthSystem (G := G) V₀), Fragment.IsClosed V₀ x.2)) ∧
    ((∀ (K : G.FragmentSystem Set.univ)
      (_ : ∀ R, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags)
      (R S : (Set.univ : Set V)),
      Relation.TransGen (fragmentSkeleton K).Refs R S ↔ Relation.TransGen G.Refs R S) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) {R S : W}, (fragmentSkeleton K).Refs R S →
      Relation.TransGen G.Refs R S) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) (M : Set (Σ R : V, G.Fragment R))
      (hM : ∀ R ∈ W, ∃ F : G.Fragment R, ⟨R, F⟩ ∈ K.frags \ M) {R S : W},
      (fragmentSkeleton (K.mask M hM)).Refs R S → (fragmentSkeleton K).Refs R S)) ∧
    ((∀ {W : Set V} (K : G.FragmentSystem W) (B₁ B₂ : Set (Σ R : V, G.Fragment R))
      (h₁ : ∀ x ∈ B₁, x.2.IsNode) (h₁W : ∀ x ∈ B₁, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W)
      (h₂ : ∀ x ∈ B₂, x.2.IsNode) (h₂W : ∀ x ∈ B₂, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W),
      ((K.lift B₁ h₁ h₁W).lift B₂ h₂ h₂W).frags = ((K.lift B₂ h₂ h₂W).lift B₁ h₁ h₁W).frags) ∧
    (∀ {W : Set V} {K : G.FragmentSystem W} (_ : K.IsTiling) (_ : ∀ S ∈ W, G.IsProductive S)
      {R₁ R₂ : W} (F₁ : K.FragmentSet R₁) (i₁ : F₁.1.Hole) (F₂ : K.FragmentSet R₂) (i₂ : F₂.1.Hole)
      (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1, F₁.1⟩),
      F₁.1.holeRule i₁ ≠ R₂.1 → F₂.1.holeRule i₂ ≠ R₁.1 →
      (K.inlineAt F₁ i₁).inlineAt (FragmentSet.ofInlineAt F₁ i₁ F₂ hF) i₂ =
        (K.inlineAt F₂ i₂).inlineAt (FragmentSet.ofInlineAt F₂ i₂ F₁ (Ne.symm hF)) i₁) ∧
    liminf (depthSystem (G := G) V₀) = {x | Fragment.IsBlockFragment V₀ x.2}) :=
  ⟨inline_steps_and_limit V₀, inline_lift_and_mask_halves, inline_order_free V₀⟩

end FragmentSystem

end Inline

end CountableSkeleton

end PricedGrammars

end
