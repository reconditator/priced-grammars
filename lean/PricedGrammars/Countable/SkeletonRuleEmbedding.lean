/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.PricingLumping

/-!
# Embeddings of countable skeletons

A countable skeleton `G` *embeds* in a countable skeleton `G'` when its rules go injectively to
rules of `G'`, the productions of every rule correspond to those of its image, and corresponding
productions have the reference multiset read along the map of rules. The image is then closed
under references: a production of an image rule references only image rules. The rules of `G'`
outside the image play no part in what is read at the image: productivity, the least fixed point
of the charged operator and the pricing output at it are the same at a rule and at its image,
for a charge and shares that agree at corresponding productions.

## Main definitions

* `CountableSkeleton.RuleEmbedding` — an embedding of countable skeletons: an injective map of the
  rules and bijections of the productions of every rule onto those of its image, carrying the
  reference multisets.

## Main results

* `CountableSkeleton.RuleEmbedding.isProductive_iff` — a rule is productive exactly when its
  image is; no hypothesis.
* `CountableSkeleton.RuleEmbedding.isPricingLumpingOf` — with a charge and shares agreeing at
  corresponding productions, `G'` is a pricing lumping of `G` along the map of rules.
* `CountableSkeleton.RuleEmbedding.chargedLfp_ruleEmb` — the least fixed point at the image of a
  rule is the least fixed point at the rule, `Γ̄'(ι R) = Γ̄(R)`.
* `CountableSkeleton.RuleEmbedding.pricingOutput_ruleEmb`,
  `CountableSkeleton.RuleEmbedding.chart_ruleEmb` — the pricing output at a vector read through
  the map, and the chart (the pricing output at the least fixed point), agree at corresponding
  productions.

## Modeling decisions

* **Data, as for an isomorphism.** The map of rules is an embedding `V ↪ V'` and the productions
  correspond by bijections, as in `CountableSkeleton.SkeletonRuleIso` with the bijection of rules
  weakened to an injection; the references are carried as reference multisets
  (`Finsupp.mapDomain`), which is all that productivity and the pricing read.
* **Correspondence as a hypothesis.** The charge and the shares on the two skeletons are given
  separately with the hypothesis that they agree at corresponding productions; nothing is asked
  of them at the rules of `G'` outside the image.
* **The least fixed point through the lumping theory.** An embedding is a pricing lumping along
  the map of rules (`CountableSkeleton.IsPricingLumpingOf`), whose least fixed point identity
  `CountableSkeleton.IsPricingLumpingOf.chargedLfp_eq_comp` needs no surjectivity.

## Scope

Only productivity, the least fixed point and the pricing output are carried here; the greatest
fixed point, the harmonic part, exactness and the laws over derivations are not stated. Nothing is
said about the rules of `G'` outside the image.

## Tags

countable skeleton, embedding, productive rule, least fixed point, pricing output, chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V V' : Type*}

/-- An **embedding of countable skeletons**: an injective map of the rules, and for every rule a
bijection of its productions onto those of its image, such that corresponding productions have the
reference multiset read along the map of rules. -/
structure RuleEmbedding (G : CountableSkeleton V) (G' : CountableSkeleton V') where
  /-- The injective map of the rules. -/
  ruleEmb : V ↪ V'
  /-- The bijection of the productions of a rule onto those of its image. -/
  productionEquiv : ∀ R, G.Production R ≃ G'.Production (ruleEmb R)
  /-- Corresponding productions have the reference multiset read along the map of rules. -/
  mult_eq : ∀ R p, G'.mult (ruleEmb R) (productionEquiv R p) = (G.mult R p).mapDomain ruleEmb

namespace RuleEmbedding

variable {G : CountableSkeleton V} {G' : CountableSkeleton V'} (e : RuleEmbedding G G')

/-- Corresponding productions reference corresponding rules equally often. -/
theorem mult_apply (R : V) (p : G.Production R) (S : V) :
    G'.mult (e.ruleEmb R) (e.productionEquiv R p) (e.ruleEmb S) = G.mult R p S := by
  rw [e.mult_eq, Finsupp.mapDomain_apply e.ruleEmb.injective]

/-- **The image is closed under references**: a rule referenced by the production corresponding
to `p` is the image of a rule referenced by `p`. -/
theorem exists_eq_ruleEmb_of_mult_ne_zero {R : V} (p : G.Production R) {T : V'}
    (h : G'.mult (e.ruleEmb R) (e.productionEquiv R p) T ≠ 0) :
    ∃ S, e.ruleEmb S = T ∧ G.mult R p S ≠ 0 := by
  classical
  rw [e.mult_eq] at h
  obtain ⟨S, hS, rfl⟩ :=
    Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
  exact ⟨S, rfl, Finsupp.mem_support_iff.1 hS⟩

/-- **Productivity is carried**: a rule is productive exactly when its image is. -/
theorem isProductive_iff (R : V) : G'.IsProductive (e.ruleEmb R) ↔ G.IsProductive R := by
  constructor
  · intro h
    suffices H : ∀ T, G'.IsProductive T → ∀ R, e.ruleEmb R = T → G.IsProductive R from
      H _ h R rfl
    intro T hT
    induction hT with
    | step p' _ ih =>
      intro R hR
      subst hR
      obtain ⟨p, rfl⟩ := (e.productionEquiv R).surjective p'
      exact .step p fun S hS ↦ ih (e.ruleEmb S) (by rwa [e.mult_apply]) S rfl
  · intro h
    induction h with
    | step p _ ih =>
      refine .step (e.productionEquiv _ p) fun T hT ↦ ?_
      obtain ⟨S, rfl, hS⟩ := e.exists_eq_ruleEmb_of_mult_ne_zero p hT
      exact ih S hS

variable {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ R, G'.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {m' : ∀ R, G'.Production R → ℝ≥0∞}

/-- **An embedding is a pricing lumping**: with a charge and shares agreeing at corresponding
productions, `G'` is a pricing lumping of `G` along the map of rules. -/
theorem isPricingLumpingOf (hγ : ∀ R p, γ' (e.ruleEmb R) (e.productionEquiv R p) = γ R p)
    (hm : ∀ R p, m' (e.ruleEmb R) (e.productionEquiv R p) = m R p) :
    G.IsPricingLumpingOf G' e.ruleEmb γ m γ' m' := fun R x ↦ by
  rw [← (e.productionEquiv R).tsum_eq]
  exact tsum_congr fun p ↦ by rw [hγ, hm, e.mult_eq]

/-- **The least fixed point is carried**: `Γ̄'(ι R) = Γ̄(R)`, for a charge and shares that agree at
corresponding productions. -/
theorem chargedLfp_ruleEmb (hγ : ∀ R p, γ' (e.ruleEmb R) (e.productionEquiv R p) = γ R p)
    (hm : ∀ R p, m' (e.ruleEmb R) (e.productionEquiv R p) = m R p) (R : V) :
    G'.chargedLfp γ' m' (e.ruleEmb R) = G.chargedLfp γ m R :=
  (congrFun (e.isPricingLumpingOf hγ hm).chargedLfp_eq_comp R).symm

/-- The production charge at corresponding productions, at a vector read through the map, for
charges that agree at corresponding productions. -/
theorem prodCharge_ruleEmb (hγ : ∀ R p, γ' (e.ruleEmb R) (e.productionEquiv R p) = γ R p)
    (x' : V' → ℝ≥0∞) (R : V) (p : G.Production R) :
    G'.prodCharge γ' x' (e.productionEquiv R p) = G.prodCharge γ (x' ∘ e.ruleEmb) p := by
  rw [prodCharge_comp, prodCharge_eq_tsum, hγ, e.mult_eq]

/-- **The pricing output is carried** at a vector read through the map of rules, for a charge and
shares that agree at corresponding productions. -/
theorem pricingOutput_ruleEmb (hγ : ∀ R p, γ' (e.ruleEmb R) (e.productionEquiv R p) = γ R p)
    (hm : ∀ R p, m' (e.ruleEmb R) (e.productionEquiv R p) = m R p) (x' : V' → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G'.pricingOutput γ' m' x' (e.ruleEmb R) (e.productionEquiv R p) =
      G.pricingOutput γ m (x' ∘ e.ruleEmb) R p := by
  rw [pricingOutput_apply, pricingOutput_apply, hm, e.prodCharge_ruleEmb hγ]
  rfl

/-- **The chart is carried**: the pricing output at the least fixed point agrees at corresponding
productions, for a charge and shares that agree at corresponding productions. -/
theorem chart_ruleEmb (hγ : ∀ R p, γ' (e.ruleEmb R) (e.productionEquiv R p) = γ R p)
    (hm : ∀ R p, m' (e.ruleEmb R) (e.productionEquiv R p) = m R p) (R : V)
    (p : G.Production R) :
    G'.chart γ' m' (e.ruleEmb R) (e.productionEquiv R p) = G.chart γ m R p := by
  rw [chart_apply, chart_apply, e.pricingOutput_ruleEmb hγ hm,
    (e.isPricingLumpingOf hγ hm).chargedLfp_eq_comp]

end RuleEmbedding

end CountableSkeleton

end PricedGrammars
