/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.ConditionedKeptLikelihood
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.FactoringDerivations
import PricedGrammars.StructureChange.GroupingCarriedLaw
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.StructureChange.ProductOfExperts
import PricedGrammars.StructureChange.ReferenceInliningTheory
import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.StructureChange.UnionMixtureLaw
import PricedGrammars.StructureChange.UnionPricing

/-!
# The law vector of a structure change keeps the carried law

A structure change offers, besides the keep vector, a *law vector*: the chart's read-off, at a
charge `γ'` of the new skeleton `G'`, of a target law `Q` read off the old pricing `chart γ m` of
`G` (`ShareRules.law = some (G'.lawShares γ' Q)`). This file shows, change by change, that the law
vector does what it is named for: it is a share vector, the pricing of `G'` at `γ'` at it is exactly
`Q`, it is the only share vector with that pricing, and `Q` gives every derivation the probability
the old law gives the derivation it came from (the likelihood identity along the change's derivation
map; for a mask, a constraint and a depth limit the old probability is divided by the start's kept
mass, for a union it is multiplied by the summand's entry of the start row, and for a product it is
the product of the two old probabilities divided by the agreement at the start). Where a change
offers no law vector, it shows that no share vector could keep the carried law.

## Main results

* The kept law, change by change, with its likelihood identity: duplication
  (`law_keeps_duplicate_spreadRows`), annotation (`law_keeps_annotation_spreadRows`, with the
  replicas equally likely and the push-forward of the derivation measure), a bisimulation merge
  whose rows agree (`Merge.law_keeps_descendCharge`), factoring (`Factoring.law_keeps_liftProdFun`),
  grouping (`Grouping.law_keeps_carriedLaw`), inlining (`InlineSite.law_keeps_preconditionedRows`),
  the product (`Synchronization.law_keeps_expertRows`), a mask (`law_keeps_maskConditionedRowsAt`),
  the union (`law_keeps_unionProdFun`), a constraint (`TreeAutomaton.law_keeps_conditionalRows`) and
  a depth limit (`law_keeps_depthConditionedRows`).
* The changes without a law vector: a lift (`BlockLift.liftShareRules_law_none`), an unmask
  (`ChangeRecord.unmaskShareRules_law_none`), an unmask with pruned rules
  (`ChangeRecord.reinstateShareRules_law_none`) — every added production has positive probability at
  every share vector — and a bisimulation merge whose rows differ
  (`Merge.law_none_of_not_chargeConsistent`) — no share vector of the merged grammar gives every
  derivation its old probability through the tree map.

## Modeling decisions

* **Pricing coordinates.** The target rows only name a law; what a grammar is handed is a share
  vector, the chart's read-off of the target.
* **Safety read off the chart.** Each target is shown proper, strictly positive and subcritical,
  either as a pricing of the new skeleton at some positive charge and share vector (`chart_mem`),
  or by the change's own safety lemmas; `isShareVector_lawShares`, `chart_lawShares` and
  `ImportedLaw.eq_chartInv_of_chart_eq` then give the share vector, its pricing and its
  uniqueness.
* **The rows-differ merge.** If some share vector of the merged grammar gave every derivation from
  the start its old probability through the tree map, the two derivation measures would agree, so
  the rows would agree at every rule the start reaches (all of them, on an admissible grammar);
  the old pricing would then be a pullback, hence consistent with the merge.

## Scope

The kept laws and the merge whose rows differ are stated at a general positive charge of the new
skeleton and a general share vector of an admissible old grammar; the lift and the two unmasks ask
only that the new skeleton is productive and its charge positive. Admissibility of the new skeleton
is assumed where the statement names it (productive) and derived from the change's own admissibility
lemma elsewhere.

## Tags

structure change, law vector, share vector, chart, read-off, carried law, likelihood, uniqueness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Changes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Grouping keeps the carried law.** The law vector of a grouping prices the grouped skeleton to
the carried law of the old pricing, uniquely at every positive charge, and the carried law gives the
image of every derivation its old probability. Here `G` is admissible from `s` at the charge `γ` and
`m` is a share vector. -/
theorem Grouping.law_keeps_carriedLaw (G : Skeleton V) {s : V} (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (g : G.Grouping)
    (γ' : g.graph.ProdFun) (hγ' : g.graph.IsPositiveCharge γ') :
    (∃ m' : g.graph.ProdFun, (g.shareRules γ' γ m).law = some m' ∧ g.graph.IsShareVector m' ∧
      g.graph.chart γ' m' = g.carriedLaw (G.chart γ m) ∧
      ∀ m'' : g.graph.ProdFun, g.graph.IsShareVector m'' →
        g.graph.chart γ' m'' = g.carriedLaw (G.chart γ m) → m'' = m') ∧
    ∀ (R : V) (τ : G.Derivation R),
      (g.embed τ).prob (g.carriedLaw (G.chart γ m)) = τ.prob (G.chart γ m) := by
  obtain ⟨hP, hPos, hSub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hne : g.groupedMass (G.chart γ m) ≠ 0 := (g.groupedMass_pos hPos).ne'
  obtain ⟨⟨-, hp'⟩, -⟩ := g.graph_isAdmissibleGrammar hadm
  exact ⟨keepsLaw_of_law_eq_lawShares hp' hγ' (g.isProperLaw_carriedLaw hP hne)
    (g.isPositiveLaw_carriedLaw hPos) (g.isSubcriticalLaw_carriedLaw hP hPos hSub) rfl,
    fun _ τ => g.prob_embed_carriedLaw _ hne τ⟩

/-- **Inlining keeps the carried law** on the preconditioned result: the law vector prices it to the
carried rows, uniquely at every positive charge, and the tree map keeps every derivation's
probability. Here `G` is admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem InlineSite.law_keeps_preconditionedRows (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ι : G.InlineSite) (γ' : (ι.graph.precondition s).ProdFun)
    (hγ' : (ι.graph.precondition s).IsPositiveCharge γ') :
    (∃ m' : (ι.graph.precondition s).ProdFun, (ι.shareRules s γ' γ m).law = some m' ∧
      (ι.graph.precondition s).IsShareVector m' ∧
      (ι.graph.precondition s).chart γ' m' = ι.preconditionedRows s (G.chart γ m) ∧
      ∀ m'' : (ι.graph.precondition s).ProdFun, (ι.graph.precondition s).IsShareVector m'' →
        (ι.graph.precondition s).chart γ' m'' = ι.preconditionedRows s (G.chart γ m) →
          m'' = m') ∧
    ∀ τ : G.Derivation s,
      (ι.treeMap s τ).prob (ι.preconditionedRows s (G.chart γ m)) = τ.prob (G.chart γ m) := by
  obtain ⟨hp', hP, hPos, hSub⟩ := ι.preconditionedRows_safe hadm hm
  refine ⟨keepsLaw_of_law_eq_lawShares hp' hγ' hP hPos hSub rfl, ?_⟩
  exact fun τ => ι.prob_treeMap_preconditionedRows s _ τ

/-- **A product keeps the product of experts.** The law vector of a synchronised product prices it
to the product of experts, uniquely at every positive charge; a derivation of the product has the
product of the probabilities of its two projections divided by the agreement at the start. Here `G₁`
is admissible from `s₁` at the charge `γ₁` and `G₂` from `s₂` at `γ₂`, `m₁` and `m₂` are share
vectors, and the product is not refused at `(s₁, s₂)`. -/
theorem Synchronization.law_keeps_expertRows {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : Skeleton V₁) (G₂ : Skeleton V₂)
    (s₁ : V₁) (s₂ : V₂) (γ₁ m₁ : G₁.ProdFun) (γ₂ m₂ : G₂.ProdFun)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (sy : Synchronization G₁ G₂)
    (hnr : ¬ sy.IsProductRefused s₁ s₂) (γ' : (sy.product s₁ s₂ hnr).ProdFun)
    (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') :
    (∃ m' : (sy.product s₁ s₂ hnr).ProdFun,
      (sy.shareRules s₁ s₂ hnr γ' γ₁ m₁ γ₂ m₂).law = some m' ∧
      (sy.product s₁ s₂ hnr).IsShareVector m' ∧
      (sy.product s₁ s₂ hnr).chart γ' m' =
        sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) ∧
      ∀ m'' : (sy.product s₁ s₂ hnr).ProdFun, (sy.product s₁ s₂ hnr).IsShareVector m'' →
        (sy.product s₁ s₂ hnr).chart γ' m'' =
          sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) → m'' = m') ∧
    ∀ τ : (sy.product s₁ s₂ hnr).Derivation (sy.productStart s₁ s₂ hnr),
      τ.prob (sy.expertRows s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) =
        ((sy.fstCoarsening s₁ s₂ hnr).forget
            (sy.productStart s₁ s₂ hnr) τ).prob (G₁.chart γ₁ m₁) *
          ((sy.sndCoarsening s₁ s₂ hnr).forget
            (sy.productStart s₁ s₂ hnr) τ).prob (G₂.chart γ₂ m₂) /
          sy.agreement s₁ s₂ hnr (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂) (sy.productStart s₁ s₂ hnr) := by
  obtain ⟨hP₁, hPos₁, hSub₁⟩ :=
    ChargedChartBijection.chart_mem hadm₁.productive hadm₁.charge_pos hm₁
  obtain ⟨hP₂, hPos₂, -⟩ :=
    ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂
  exact ⟨⟨_, rfl, sy.isShareVector_expertShares s₁ s₂ hnr hP₁ hP₂ hPos₁ hPos₂ hSub₁ hγ',
      sy.chart_expertShares s₁ s₂ hnr hP₁ hP₂ hPos₁ hPos₂ hSub₁ hγ',
      fun _ hm' h => sy.eq_expertShares_of_chart_eq s₁ s₂ hnr hγ' hm' h⟩,
    sy.prob_expertRows s₁ s₂ hnr hP₁ hP₂ hPos₁ hPos₂ _⟩

/-- **A constraint keeps the law conditioned on acceptance.** For a constraint that is not refused,
the law vector prices the constrained grammar (on its surviving copies) to the conditional rows,
uniquely at every positive charge; a derivation from the constrained start with an image has the
image's probability divided by the acceptance probability. Here `G` is admissible from `s` at the
charge `γ`, `m` is a share vector and the constrained grammar is productive. -/
theorem TreeAutomaton.law_keeps_conditionalRows (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hnr : ¬ 𝒜.IsConstrainRefused s) (γ' : (𝒜.constrainedGrammar s hnr).ProdFun)
    (hp' : (𝒜.constrainedGrammar s hnr).Productive)
    (hγ' : (𝒜.constrainedGrammar s hnr).IsPositiveCharge γ') :
    (∃ m' : (𝒜.constrainedGrammar s hnr).ProdFun,
      (𝒜.shareRules s hnr γ' γ m).law = some m' ∧
      (𝒜.constrainedGrammar s hnr).IsShareVector m' ∧
      (𝒜.constrainedGrammar s hnr).chart γ' m' = 𝒜.conditionalRows s hnr (G.chart γ m) ∧
      ∀ m'' : (𝒜.constrainedGrammar s hnr).ProdFun,
        (𝒜.constrainedGrammar s hnr).IsShareVector m'' →
        (𝒜.constrainedGrammar s hnr).chart γ' m'' = 𝒜.conditionalRows s hnr (G.chart γ m) →
          m'' = m') ∧
    ∀ (τ' : (𝒜.constrainedGrammar s hnr).Derivation (𝒜.constrainedStart s hnr))
      (τ : G.Derivation s),
      𝒜.constrainedForget s hnr τ' = some τ →
        τ'.prob (𝒜.conditionalRows s hnr (G.chart γ m)) =
          τ.prob (G.chart γ m) / ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q := by
  obtain ⟨hP, hPos, hSub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact ⟨keepsLaw_of_law_eq_lawShares hp' hγ'
    (𝒜.isProperLaw_conditionalRows hP hSub hnr hPos)
    (𝒜.isPositiveLaw_conditionalRows hP hSub hnr hPos)
    (𝒜.isSubcriticalLaw_conditionalRows hP hSub hnr hPos) rfl,
    fun _ _ h => 𝒜.prob_conditionalRows_of_constrainedForget hP hSub hPos s _ h⟩

/-- **Factoring keeps the carried law.** The law vector prices the factored skeleton to the old
pricing with probability one at the fresh rule, uniquely at every positive charge, and the tree map
keeps every derivation's probability. Here `G` is admissible from `s` at the charge `γ` and `m` is a
share vector. -/
theorem Factoring.law_keeps_liftProdFun (G : Skeleton V) {s : V}
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (f : G.Factoring) (γ' : f.graph.ProdFun) (hγ' : f.graph.IsPositiveCharge γ') :
    (∃ m' : f.graph.ProdFun, (f.shareRules γ' γ m).law = some m' ∧ f.graph.IsShareVector m' ∧
      f.graph.chart γ' m' = f.liftProdFun (G.chart γ m) 1 ∧
      ∀ m'' : f.graph.ProdFun, f.graph.IsShareVector m'' →
        f.graph.chart γ' m'' = f.liftProdFun (G.chart γ m) 1 → m'' = m') ∧
    ∀ (R : V) (τ : G.Derivation R),
      (f.embed τ).prob (f.liftProdFun (G.chart γ m) 1) = τ.prob (G.chart γ m) := by
  obtain ⟨hP, hPos, hSub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨⟨-, hp'⟩, -⟩ := Factoring.graph_isAdmissibleGrammar hadm f
  exact ⟨keepsLaw_of_law_eq_lawShares hp' hγ' (f.isProperLaw_liftProdFun_one hP)
    (f.isPositiveLaw_liftProdFun_one hPos) (f.isSubcriticalLaw_liftProdFun_one hP hSub) rfl,
    fun _ τ => f.prob_embed_liftProdFun _ τ⟩

/-- **A mask keeps the law conditioned on the kept derivations**, on the mask at the start (the
restriction along the family `K` at a start `s` that derives within `K`; it is productive): the law
vector prices it to the conditioned rows, uniquely at every positive charge, and a derivation of the
restriction read back to `τ` in `G` has `τ`'s probability divided by the kept probability of the
start. Here `G` is admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem law_keeps_maskConditionedRowsAt (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (K : ∀ R, Finset (G.Production R)) (hs : G.IsMaskProductive K s)
    (γ' : (G.restrictToKept K s hs).ProdFun)
    (hγ' : (G.restrictToKept K s hs).IsPositiveCharge γ') :
    (∃ m' : (G.restrictToKept K s hs).ProdFun,
      (G.maskShareRulesAt s K hs γ' γ m).law = some m' ∧
      (G.restrictToKept K s hs).IsShareVector m' ∧
      (G.restrictToKept K s hs).chart γ' m' = G.maskConditionedRowsAt s (G.chart γ m) K hs ∧
      ∀ m'' : (G.restrictToKept K s hs).ProdFun,
        (G.restrictToKept K s hs).IsShareVector m'' →
        (G.restrictToKept K s hs).chart γ' m'' = G.maskConditionedRowsAt s (G.chart γ m) K hs →
          m'' = m') ∧
    ∀ (τ' : (G.restrictToKept K s hs).Derivation (G.keptStart K s hs)) (τ : G.Derivation s),
      (G.restrictToKeptCoarsening K s hs).forget (G.keptStart K s hs) τ' = τ →
        τ'.prob (G.maskConditionedRowsAt s (G.chart γ m) K hs) =
          τ.prob (G.chart γ m) / (G.keptProb (G.chart γ m) K s).toReal := by
  obtain ⟨hP, hPos, -⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨-, hp'⟩ := Skeleton.restrictToKept_isPreconditioned_productive G K hs
  obtain ⟨h1, h2, h3⟩ := maskConditionedRowsAt_chart_safe hadm.productive
    hadm.charge_pos hm s K hs
  exact ⟨keepsLaw_of_law_eq_lawShares hp' hγ' h1 h2 h3 rfl,
    fun τ' τ h => prob_maskConditionedRowsAt_of_maskForget hP hPos s K hs τ' τ h⟩

/-- **A depth limit keeps the law conditioned on height at most the bound.** The law vector prices
the grow skeleton to the conditioned rows, uniquely at every positive charge, and a derivation of
the grow skeleton has the probability of its image in `G` divided by the height-bounded mass of the
start. Here `G` is admissible from `s` at the charge `γ`, the grow skeleton is not refused at `s`,
and `m` is a share vector. -/
theorem law_keeps_depthConditionedRows (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (K : ℕ)
    [NeZero K] (hnr : ¬ G.IsGrowRefused s K) (γ' : (G.growGrammar s K hnr).ProdFun)
    (hγ' : (G.growGrammar s K hnr).IsPositiveCharge γ') :
    (∃ m' : (G.growGrammar s K hnr).ProdFun, (G.depthShareRules s K hnr γ' γ m).law = some m' ∧
      (G.growGrammar s K hnr).IsShareVector m' ∧
      (G.growGrammar s K hnr).chart γ' m' = G.depthConditionedRows s K hnr (G.chart γ m) ∧
      ∀ m'' : (G.growGrammar s K hnr).ProdFun, (G.growGrammar s K hnr).IsShareVector m'' →
        (G.growGrammar s K hnr).chart γ' m'' = G.depthConditionedRows s K hnr (G.chart γ m) →
          m'' = m') ∧
    ∀ τ' : (G.growGrammar s K hnr).Derivation (G.growStart s K hnr),
      τ'.prob (G.depthConditionedRows s K hnr (G.chart γ m)) =
        (GrammarCoarsening.relabel rfl
            ((G.growForget s K hnr).forget (G.growStart s K hnr) τ')).prob (G.chart γ m) /
          G.heightMass (G.chart γ m) K s := by
  obtain ⟨-, hPos, -⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hgrow := growGrammar_isAdmissibleGrammar s hadm.activeCharge hnr
  refine ⟨keepsLaw_of_law_eq_lawShares hgrow.productive hγ'
    (isProperLaw_depthConditionedRows hPos hnr)
    (isPositiveLaw_depthConditionedRows hPos hnr)
    (isSubcriticalLaw_of_rankDecreasing
      (fun R p => (isPositiveLaw_depthConditionedRows hPos hnr R p).le)
      (growGrammar_rankDecreasing s K hnr)) rfl, fun τ' => ?_⟩
  rw [prob_relabel]
  exact (prob_depthConditionedRows_forget hPos hnr τ').1

end Changes

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- **A union keeps the mixture.** The law vector prices the union to the summands' pricings below
the start row `ν`, uniquely at every positive charge, and the derivation of a summand with the root
prepended has `ν i` times its probability. Here every `G i` is admissible from `s i` at the charge
`γ i`, every `m i` is a share vector, and the start row `ν` is a strictly positive probability
vector. -/
theorem law_keeps_unionProdFun (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    (γ m : ∀ i, (G i).ProdFun) (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) (m₀ ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (hνs : ∑ i, ν i = 1) (γ' : (unionGraph G s).ProdFun)
    (hγ' : (unionGraph G s).IsPositiveCharge γ') :
    (∃ m' : (unionGraph G s).ProdFun, (unionShareRules G s γ' γ m m₀ ν).law = some m' ∧
      (unionGraph G s).IsShareVector m' ∧
      (unionGraph G s).chart γ' m' = unionProdFun G s (fun i => (G i).chart (γ i) (m i)) ν ∧
      ∀ m'' : (unionGraph G s).ProdFun, (unionGraph G s).IsShareVector m'' →
        (unionGraph G s).chart γ' m'' = unionProdFun G s (fun i => (G i).chart (γ i) (m i)) ν →
          m'' = m') ∧
    ∀ (i : ι) (τ : (G i).Derivation (s i)),
      (unionEmbed G s i τ).prob (unionProdFun G s (fun i => (G i).chart (γ i) (m i)) ν) =
        ν i * τ.prob ((G i).chart (γ i) (m i)) := by
  have hp := unionGraph_productive G s fun i => (hadm i).productive
  have hγ := ((unionGraph_keeps_pricing G s γ hadm (fun _ => 1) (fun _ => one_pos)).1).charge_pos
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp hγ
    (isShareVector_unionProdFun G s hm
      (startShares_componentStartChargedLfp_pos G s γ m hadm hm (fun _ => one_pos) hν)
      (sum_startShares_componentStartChargedLfp G s γ m hadm hm (fun _ => one_pos) hν))
  rw [← unionProdFun_chart_eq_chart G s hadm hm hν hνs] at h1 h2 h3
  refine ⟨keepsLaw_of_law_eq_lawShares hp hγ' h1 h2 h3 rfl, fun i τ => ?_⟩
  rw [prob_unionEmbed G s i (fun R p => unionProdFun_some G s _ ν i R p) τ, unionProdFun_none]

end Union

section Duplicate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A duplication keeps the carried law.** The law vector prices the duplicated skeleton to the
spread rows of the old pricing (the pullback, as every fiber is one production), uniquely at every
positive charge, and forgetting the copies keeps every derivation's probability. Here `G` is
admissible from `s` at the charge `γ`, `m` is a share vector, the duplicated skeleton is productive
and the duplicated rule `A` is not the start `s`. -/
theorem law_keeps_duplicate_spreadRows (G : Skeleton V)
    {s : V} (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (γ' : (G.duplicate A F featOut featSelf).ProdFun)
    (hp' : (G.duplicate A F featOut featSelf).Productive)
    (hγ' : (G.duplicate A F featOut featSelf).IsPositiveCharge γ') :
    (∃ m' : (G.duplicate A F featOut featSelf).ProdFun,
      ((G.duplicationCoarsening A F featOut featSelf).shareRules γ' γ m).law = some m' ∧
      (G.duplicate A F featOut featSelf).IsShareVector m' ∧
      (G.duplicate A F featOut featSelf).chart γ' m' =
        (G.duplicationCoarsening A F featOut featSelf).spreadRows (G.chart γ m) ∧
      ∀ m'' : (G.duplicate A F featOut featSelf).ProdFun,
        (G.duplicate A F featOut featSelf).IsShareVector m'' →
        (G.duplicate A F featOut featSelf).chart γ' m'' =
          (G.duplicationCoarsening A F featOut featSelf).spreadRows (G.chart γ m) → m'' = m') ∧
    ∀ τ' : (G.duplicate A F featOut featSelf).Derivation (dupStart A F hs),
      τ'.prob ((G.duplicationCoarsening A F featOut featSelf).spreadRows (G.chart γ m)) =
        ((G.duplicationCoarsening A F featOut featSelf).forget (dupStart A F hs) τ').prob
          (G.chart γ m) := by
  set c := G.duplicationCoarsening A F featOut featSelf
  have hsurj : ∀ R', Function.Surjective (c.emap R') := fun _ p => ⟨p, rfl⟩
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp'
    (c.isPositiveCharge_pullProdFun hadm.charge_pos) (c.isShareVector_tiedShareLift hsurj hm)
  rw [← c.spreadRows_chart hsurj] at h1 h2 h3
  refine ⟨keepsLaw_of_law_eq_lawShares hp' hγ' h1 h2 h3 rfl, fun τ' => ?_⟩
  rw [c.prob_forget, c.spreadRows_eq_pullProdFun fun _ _ _ h => h]

end Duplicate

end Skeleton

section Merge

open Skeleton

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]

/-- **A merge whose rows agree keeps the carried law.** When the old pricing is consistent with a
bisimulation merge, the law vector prices the merged grammar to the descended rows, uniquely at
every positive charge, and the tree map keeps every derivation's probability. Here `G` is admissible
from `s` at the charge `γ`, `H` is productive and `m` is a share vector. -/
theorem Merge.law_keeps_descendCharge (G : Skeleton V) {s : V} (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (H : Skeleton W)
    (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcons : μ.ChargeConsistent (G.chart γ m)) (γ' : H.ProdFun)
    (hp' : H.Productive) (hγ' : H.IsPositiveCharge γ') :
    (∃ m' : H.ProdFun, (μ.shareRules γ' γ m).law = some m' ∧ H.IsShareVector m' ∧
      H.chart γ' m' = μ.descendCharge (G.chart γ m) ∧
      ∀ m'' : H.ProdFun, H.IsShareVector m'' → H.chart γ' m'' = μ.descendCharge (G.chart γ m) →
        m'' = m') ∧
    ∀ τ : G.Derivation s,
      (μ.forget s τ).prob (μ.descendCharge (G.chart γ m)) = τ.prob (G.chart γ m) := by
  classical
  obtain ⟨hP, hPos, hSub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  refine ⟨keepsLaw_of_law_eq_lawShares hp' hγ' (μ.isProperLaw_descendCharge hbis hP hcons)
    (μ.isPositiveLaw_descendCharge hPos hcons) (μ.isSubcriticalLaw_descendCharge hbis hP hcons hSub)
    (by rw [Merge.shareRules_law, if_pos hcons]), fun τ => ?_⟩
  rw [μ.prob_forget]
  congr 1
  funext R p
  exact μ.descendCharge_apply hcons R p

open MeasureTheory in
/-- **A merge whose rows differ has no law-keeping share vector.** The offer names none, and at
every positive charge no share vector of the merged grammar gives every derivation from the start
its old probability through the tree map. Here `G` is admissible from `s` at the charge `γ`, `m` is
a share vector, the old probability is that of the pricing output at `γ` and `m`, the merge is a
bisimulation, and its rows differ: the old probabilities are not consistent with the merge, two
productions of `G` with one image having different ones. -/
theorem Merge.law_none_of_not_chargeConsistent (G : Skeleton V) {s : V}
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (H : Skeleton W) (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hdiff : ¬ μ.ChargeConsistent (G.chart γ m)) (γ' : H.ProdFun) (hγ' : H.IsPositiveCharge γ') :
    (μ.shareRules γ' γ m).law = none ∧
    ∀ m' : H.ProdFun, H.IsShareVector m' →
      ∃ τ : G.Derivation s, (μ.forget s τ).prob (H.chart γ' m') ≠ τ.prob (G.chart γ m) := by
  classical
  refine ⟨by rw [Merge.shareRules_law, if_neg hdiff], fun m' hm' => ?_⟩
  by_contra hall
  push Not at hall
  apply hdiff
  have hsurj : ∀ R, Function.Surjective (μ.emap R) := fun R => (hbis R).2
  have hQ' : μ.pullProdFun (H.chart γ' m') =
      G.chart (μ.pullProdFun γ') (μ.tiedShareLift m') := by
    rw [← μ.spreadRows_eq_pullProdFun fun R => (hbis R).1, μ.spreadRows_chart hsurj]
  obtain ⟨hP', hPos', hSub'⟩ := ChargedChartBijection.chart_mem hadm.productive
    (μ.isPositiveCharge_pullProdFun hγ') (μ.isShareVector_tiedShareLift hsurj hm')
  rw [← hQ'] at hP' hPos' hSub'
  obtain ⟨hP, hPos, hSub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hmeas : G.derivationMeasure (G.chart γ m) hP s =
      G.derivationMeasure (μ.pullProdFun (H.chart γ' m')) hP' s := by
    rw [Measure.ext_iff_singleton]
    intro τ
    rw [RootConditioning.derivationMeasure_singleton G hP hSub,
        RootConditioning.derivationMeasure_singleton G hP'
      hSub', ← μ.prob_forget, hall τ]
  have hrow : G.chart γ m = fun R p => H.chart γ' m' (μ.vmap R) (μ.emap R p) :=
    funext fun R => funext fun p => rows_eq_of_derivationMeasure_eq hP hSub hP' hSub' hmeas
      (DivergenceRigidity.expectedVisits_pos_of_reach hP hPos hSub (hadm.preconditioned R)) p
  rw [hrow]
  exact μ.chargeConsistent_pullback _

end Merge

namespace Skeleton

section Annotate

variable {V : Type} [Fintype V] [DecidableEq V]

open MeasureTheory in
/-- **An annotation keeps the law with the replicas equally likely.** The law vector prices the
replicating skeleton to the spread rows, uniquely at every positive charge; the spread rows are the
replica law, and forgetting the values takes its derivation measure from every root value back to
the law of `G`. Here `G` is admissible from `s` at the charge `γ`, `m` is a share vector and the
replicating skeleton is productive. -/
theorem law_keeps_annotation_spreadRows (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (γ' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun)
    (hp' : (ReplicatingDuplication.replicateGraph G Φ).Productive)
    (hγ' : (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ') :
    (∃ m' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun,
      ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m).law = some m' ∧
      (ReplicatingDuplication.replicateGraph G Φ).IsShareVector m' ∧
      (ReplicatingDuplication.replicateGraph G Φ).chart γ' m' =
        (ReplicatingAnnotation.eraseCoarsening G Φ).spreadRows (G.chart γ m) ∧
      ∀ m'' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun,
        (ReplicatingDuplication.replicateGraph G Φ).IsShareVector m'' →
        (ReplicatingDuplication.replicateGraph G Φ).chart γ' m'' =
          (ReplicatingAnnotation.eraseCoarsening G Φ).spreadRows (G.chart γ m) → m'' = m') ∧
    ReplicatingLaw.IsReplicaLaw G Φ (G.chart γ m)
      ((ReplicatingAnnotation.eraseCoarsening G Φ).spreadRows (G.chart γ m)) ∧
    ∃ (hP : G.IsProperLaw (G.chart γ m))
      (hQ : (ReplicatingDuplication.replicateGraph G Φ).IsProperLaw
        ((ReplicatingAnnotation.eraseCoarsening G Φ).spreadRows (G.chart γ m))),
      ∀ j : Φ s,
        Measure.map ((ReplicatingAnnotation.eraseCoarsening G Φ).forget ⟨s, j⟩)
            ((ReplicatingDuplication.replicateGraph G Φ).derivationMeasure _ hQ ⟨s, j⟩) =
          G.derivationMeasure (G.chart γ m) hP s := by
  set c := ReplicatingAnnotation.eraseCoarsening G Φ
  have hsurj := ReplicatingPricing.eraseCoarsening_emap_surjective G Φ
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp'
    (c.isPositiveCharge_pullProdFun hadm.charge_pos) (c.isShareVector_tiedShareLift hsurj hm)
  rw [← c.spreadRows_chart hsurj] at h1 h2 h3
  have hP := (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1
  have hrep := ReplicatingAnnotation.isReplicaLaw_spreadRows (Φ := Φ) (G.chart γ m)
  refine ⟨keepsLaw_of_law_eq_lawShares hp' hγ' h1 h2 h3 rfl, hrep, hP, h1, fun j => ?_⟩
  have hf : c.forget ⟨s, j⟩ = fun u => ReplicatingAnnotation.eraseValues u :=
    funext fun u => ReplicatingAnnotation.forget_eraseCoarsening u
  rw [hf]
  exact ReplicatingLaw.map_eraseValues_derivationMeasure hrep hP h1 s j

end Annotate

end Skeleton

section None

open Skeleton

/-- **A lift has no law-keeping share vector.** The offer names none; at every share vector every
lifted production has positive probability, so no share vector prices to the old rows extended by
zero once there is a block. Here the lifted skeleton is productive and `γ'` a positive charge of it.
-/
theorem BlockLift.liftShareRules_law_none {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun) (ℬ : BlockLift.BlockSet G)
    (γ' : (BlockLift.liftGraph G ℬ).ProdFun)
    (hp' : (BlockLift.liftGraph G ℬ).Productive)
    (hγ' : (BlockLift.liftGraph G ℬ).IsPositiveCharge γ') :
    (BlockLift.liftShareRules G ℬ m).law = none ∧
    (∀ m' : (BlockLift.liftGraph G ℬ).ProdFun, (BlockLift.liftGraph G ℬ).IsShareVector m' →
      ∀ (R : V) (β : BlockLift.blocksAt G ℬ R),
        0 < (BlockLift.liftGraph G ℬ).chart γ' m' R (Sum.inr β)) ∧
    ((∃ R : V, Nonempty (BlockLift.blocksAt G ℬ R)) →
      ∀ m' : (BlockLift.liftGraph G ℬ).ProdFun, (BlockLift.liftGraph G ℬ).IsShareVector m' →
        (BlockLift.liftGraph G ℬ).chart γ' m' ≠
          fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e) := by
  have hpos : ∀ m' : (BlockLift.liftGraph G ℬ).ProdFun,
      (BlockLift.liftGraph G ℬ).IsShareVector m' →
      ∀ (R : V) (β : BlockLift.blocksAt G ℬ R),
        0 < (BlockLift.liftGraph G ℬ).chart γ' m' R (Sum.inr β) :=
    fun m' hm' R β => (ChargedChartBijection.chart_mem hp' hγ' hm').2.1 R (Sum.inr β)
  refine ⟨rfl, hpos, ?_⟩
  rintro ⟨R, ⟨β⟩⟩ m' hm' heq
  exact (hpos m' hm' R β).ne' (congrFun (congrFun heq R) (Sum.inr β))

/-- **An unmask has no law-keeping share vector.** The offer names none; at every share vector every
restored production has positive probability, so no share vector prices to the old rows extended by
zero once a production is restored. Here the unmasked skeleton is productive and `γ''` a positive
charge of it. -/
theorem ChangeRecord.unmaskShareRules_law_none {U : Type} [Fintype U] (H : Skeleton U)
    (r : ChangeRecord.DeletedProductions U) (ρ : ChangeRecord.ShareRecord r) (γH mH : H.ProdFun)
    (γ'' : (ChangeRecord.unmask H r).ProdFun)
    (hp'' : (ChangeRecord.unmask H r).Productive)
    (hγ'' : (ChangeRecord.unmask H r).IsPositiveCharge γ'') :
    (ChangeRecord.unmaskShareRules H r ρ mH).law = none ∧
    (∀ m'' : (ChangeRecord.unmask H r).ProdFun, (ChangeRecord.unmask H r).IsShareVector m'' →
      ∀ (R : U) (d : r.Del R), 0 < (ChangeRecord.unmask H r).chart γ'' m'' R (Sum.inr d)) ∧
    ((∃ R : U, Nonempty (r.Del R)) →
      ∀ m'' : (ChangeRecord.unmask H r).ProdFun, (ChangeRecord.unmask H r).IsShareVector m'' →
        (ChangeRecord.unmask H r).chart γ'' m'' ≠
          fun R e => Sum.elim (H.chart γH mH R) (fun _ => 0) e) := by
  classical
  have hpos : ∀ m'' : (ChangeRecord.unmask H r).ProdFun,
      (ChangeRecord.unmask H r).IsShareVector m'' →
      ∀ (R : U) (d : r.Del R), 0 < (ChangeRecord.unmask H r).chart γ'' m'' R (Sum.inr d) :=
    fun m'' hm'' R d => (ChargedChartBijection.chart_mem hp'' hγ'' hm'').2.1 R (Sum.inr d)
  refine ⟨rfl, hpos, ?_⟩
  rintro ⟨R, ⟨d⟩⟩ m'' hm'' heq
  exact (hpos m'' hm'' R d).ne' (congrFun (congrFun heq R) (Sum.inr d))

/-- **An unmask with pruned rules has no law-keeping share vector.** The offer names none; at every
share vector every restored production, and every production of a restored rule, has positive
probability. Here the reinstated skeleton is productive and `γ''` a positive charge of it. -/
theorem ChangeRecord.reinstateShareRules_law_none {U : Type} [Fintype U] (H : Skeleton U)
    {D : Type} [Fintype D] (r : ChangeRecord.RestrictionRecord H D)
    (ρ : ChangeRecord.RestrictionShareRecord r) (mH : H.ProdFun)
    (γ'' : (ChangeRecord.reinstate H r).ProdFun)
    (hp'' : (ChangeRecord.reinstate H r).Productive)
    (hγ'' : (ChangeRecord.reinstate H r).IsPositiveCharge γ'') :
    (ChangeRecord.reinstateShareRules H r ρ mH).law = none ∧
    ∀ m'' : (ChangeRecord.reinstate H r).ProdFun, (ChangeRecord.reinstate H r).IsShareVector m'' →
      (∀ (x : U ⊕ D) (d : r.prods.Del x),
        0 < (ChangeRecord.reinstate H r).chart γ'' m'' x (Sum.inr d)) ∧
      ∀ (R : D) (e : (ChangeRecord.reinstate H r).Production (Sum.inr R)),
        0 < (ChangeRecord.reinstate H r).chart γ'' m'' (Sum.inr R) e := by
  classical
  refine ⟨rfl, fun m'' hm'' => ?_⟩
  have h := (ChargedChartBijection.chart_mem hp'' hγ'' hm'').2.1
  exact ⟨fun x d => h x (Sum.inr d), fun R e => h (Sum.inr R) e⟩

end None

end PricedGrammars
