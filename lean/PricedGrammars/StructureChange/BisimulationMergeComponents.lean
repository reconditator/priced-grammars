/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.ChargedSplit
import PricedGrammars.Diversity.DiversityLocality
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.CutPreservingCoarsening

/-!
# A bisimulation merge that fuses no components: stays, descent, the skeletons chosen by the cut
flag, the family charge, the Diversity base and the shape of components

A merge `μ : Merge G s H` sends the components of the fine grammar into components of the coarse one
(images of components lie in components, along every coarsening). A bisimulation merge that fuses no
components (two fine rules whose images share a component already share a component) keeps the
component structure of the grammar: it preserves the condensation, components map onto components, a
production stays in its component exactly when its image does, and inside corresponding components
the descent steps, levels, ranks and faces correspond. The from-zero solves of both skeletons chosen
by the cut flag (the grammar and its cut skeleton) pull back at pulled-back charges and shares. When
the merge also keeps the surcharge field it is a merge of skeletons, so every cost family satisfying
the contract (merge invariance) charges a productive fine grammar with the pullback of its charge of
the coarse one, and the family's base readout and base rows pull back. On a productive fine grammar
the Diversity field and the Diversity charge pull back in the same way.

The module also compares the shape of a rule's component (acyclic, linear, branching) with that
of its image's component. In the image direction a merge never lowers the shape, in the order
acyclic, linear, branching: a rule on a cycle maps to a rule on a cycle, a production keeping two or
more reference occurrences inside its component maps to one doing the same, a rule with finitely
many derivations maps to one with finitely many, and the merge of a grammar whose components are all
acyclic has only acyclic components. When the merge fuses no components, the shape of every
component is preserved in both directions.

## Main definitions

* `Merge.toSkeletonMerge` — a bisimulation merge keeping the surcharge field, as a merge of
  skeletons.

## Main results

### Components and the Diversity base

* `Merge.preservesCondensation` — a merge that fuses no components preserves the
  condensation.
* `Merge.diversity_pullback` — the Diversity field and charge pull back across a
  bisimulation merge that fuses no components, on a productive fine grammar.

### Stays, descent, skeletons chosen by the cut flag and the family charge

* `GrammarCoarsening.Coarsening.stayMult_le_stayMult_vmap` — along any coarsening, the stay
  multiplicity of a fine production is at most that of its image.
* `GrammarCoarsening.Coarsening.isCutPreserving_of_forall_isAcyclicComponent` — every coarsening
  onto
  a skeleton all of whose components are acyclic is cut-preserving.
* `Merge.isAcyclicComponent_of_forall_isAcyclicComponent` — along a bisimulation merge (fusing
  components allowed), if every component of the fine grammar is acyclic, so is every component of
  the coarse grammar.
* `Merge.isStay_iff`, `Merge.component_vmap_eq_image`, `Merge.reach_self_iff` — stays, components
  and self-reach correspond (merge fusing no components; for self-reach, a bisimulation merge).
* `Merge.mem_descentLevel_iff`, `Merge.descentRank_eq`, `Merge.mem_descentFace_iff` — descent
  levels, ranks and faces correspond inside corresponding components (bisimulation merge fusing no
  components; for ranks and faces, a productive fine grammar).
* `Merge.cutIf_chargedLfp_pullProdFun` — the from-zero solves of the skeletons chosen by the cut
  flag pull back (bisimulation merge fusing no components).
* `Merge.charge_eq_pullProdFun`, `Merge.familyReadout_solvedCharge_eq`,
  `Merge.familyBaseRows_pullProdFun` — the family charge, base readout and base rows pull back
  (bisimulation merge fusing no components and keeping the surcharge field, productive fine grammar,
  family satisfying the contract).
* `GrammarCoarsening.Coarsening.familyReadout_solvedCharge_tied` — along a cut-preserving
  coarsening with bijective production maps, a pulled-back family charge carries the base readout.

### Shape of components

* `Merge.not_isAcyclicComponent_vmap`, `Merge.two_le_stayMult_vmap_emap` — along any merge:
  cyclic maps to cyclic, and a production of stay multiplicity at least two maps to one.
* `Merge.finite_derivation_vmap` — along a bisimulation merge, finitely many derivations map to
  finitely many (and acyclic everywhere maps to acyclic everywhere, above).
* `Merge.isAcyclicComponent_vmap_iff`, `Merge.isLinearComponent_vmap_iff`,
  `Merge.isBranchingComponent_vmap_iff` — along a bisimulation merge that fuses no components,
  acyclic, linear and branching are each preserved in both directions.

## Modeling decisions

* **Merges.** A merge is `Merge`; a bisimulation merge is one whose production map at
  every fine rule is a bijection (`Merge.IsBisimulation`). The image of a component always lies
  in a component, and the merge is onto.
* **Fusing no components** is a hypothesis stated directly on the components:
  `∀ R S, μ.vmap S ∈ component H (μ.vmap R) → S ∈ component G R`.
* **Components and shapes** are those of `Condensation.component`,
  `Condensation.IsAcyclicComponent`,
  `Condensation.IsLinearComponent`, `Condensation.IsBranchingComponent` and `Condensation.stayMult`;
  the
  shape statements read no charge, share or law. The equality of stay multiplicities under a
  condensation-preserving coarsening is
  `GrammarCoarsening.Coarsening.stayMult_vmap_eq_of_preservesCondensation` (module
  `ChargedSplit`).
* **The coarse hypotheses are derived, not assumed.** The tied-field results ask the coarse grammar
  to be productive; this transfers from the fine grammar across a bisimulation merge
  (`Merge.productive_iff`), so the Diversity statement asks it of the fine grammar only.
* **Charges are compared as production functions**: the fine charge equals the pullback of the
  coarse charge, production by production.
* The descent ranks are compared inside a component, on a productive grammar, where
  they are finite; outside the component the rank is a junk value.

## Scope

* Apart from `GrammarCoarsening.Coarsening.stayMult_le_stayMult_vmap` (any coarsening),
  `Merge.isAcyclicComponent_of_forall_isAcyclicComponent` (any bisimulation merge),
  `GrammarCoarsening.Coarsening.isCutPreserving_of_forall_isAcyclicComponent` (any coarsening onto a
  skeleton with only acyclic components), `Merge.exists_reach_of_reach` (any bisimulation merge),
  `GrammarCoarsening.Coarsening.familyReadout_solvedCharge_tied` (any cut-preserving coarsening with
  bijective production maps) and the image-direction shape clauses, a merge that fuses components is
  not covered; there a re-based charge, and the Diversity field of a fused component, is re-solved
  on the coarse grammar and need not pull back.
* The image-direction shape statements are one-sided: a merge that fuses components can raise
  the shape (a linear component can become branching; see `FusingMergeWitness`), so no converse is
  claimed without the hypothesis that the merge fuses no components.
* The cyclic-to-cyclic and stay-multiplicity statements hold for every merge; the statements on
  finitely many derivations, on acyclic grammars and on the shape of components under a merge that
  fuses none take the bisimulation hypothesis.
* The shape statements assume no productivity or start-reachability, so they
  cover every grammar, admissible or not.

## Tags

bisimulation, merge, coarsening, condensation, descent, cost family, Diversity, shape

-/

@[expose] public section
section DiversityPullback

namespace PricedGrammars

namespace Merge

open GrammarCoarsening

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A merge that fuses no components preserves the condensation**: if two fine rules whose images
share a component already share a component, a fine rule lies in the component of another exactly
when its image lies in the component of the other's image. -/
theorem preservesCondensation (μ : Merge G s H)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R) :
    Condensation.PreservesCondensation G H μ.toCoarsening :=
  fun R S => ⟨μ.vmap_mem_component, hcomp R S⟩

/-- **The Diversity base pulls back across a bisimulation merge that fuses no components**: on a
productive fine grammar, the fine Diversity field is the coarse one read at the
image rules, and the fine Diversity charge is the pullback of the coarse one. -/
theorem diversity_pullback (μ : Merge G s H) (hprod : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R) :
    G.diversityExportVector = H.diversityExportVector ∘ μ.vmap ∧
      G.diversityCharge = μ.pullProdFun H.diversityCharge := by
  have hpres := μ.preservesCondensation hcomp
  have hH : H.Productive := (μ.productive_iff hbis).mp hprod
  refine ⟨G.diversityExportVector_tied H μ.toCoarsening hbis hpres hH, ?_⟩
  funext R p
  exact (G.diversityCharge_tied H μ.toCoarsening hbis hpres hH R p).symm

end Merge

end PricedGrammars

end DiversityPullback

section ComponentCorrespondence

open scoped BigOperators

universe u

namespace PricedGrammars

namespace Merge

open GrammarCoarsening

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A stay is a stay of the image**, across a merge that fuses no components. -/
theorem isStay_iff (μ : Merge G s H)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R : V) (p : G.Production R) :
    Condensation.IsStay G R p ↔ Condensation.IsStay H (μ.vmap R) (μ.emap R p) :=
  Condensation.isStay_iff G H μ.toCoarsening (μ.preservesCondensation hcomp) R p

omit [DecidableEq V] [DecidableEq U] in
/-- **Reach lifts** along a bisimulation merge: a rule reached from the image of `R` is the image of
a rule reached from `R`. -/
theorem exists_reach_of_reach (μ : Merge G s H) (hbis : μ.IsBisimulation) {R : V}
    {T' : U} (h : Condensation.ReachByStep H (μ.vmap R) T') :
    ∃ T : V, μ.vmap T = T' ∧ Condensation.ReachByStep G R T := by
  have hstep : ∀ {A : V} {B' : U}, Condensation.Refs H (μ.vmap A) B' →
      ∃ B : V, μ.vmap B = B' ∧ Condensation.Refs G A B := by
    intro A B' ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := (hbis A).2 q
    obtain ⟨B, hB, hm⟩ := μ.exists_mult_ne_zero_of_mult_ne_zero p hq
    exact ⟨B, hB, p, hm⟩
  induction h with
  | single hab =>
    obtain ⟨B, hB, hr⟩ := hstep hab
    exact ⟨B, hB, Relation.TransGen.single hr⟩
  | tail _ hbc ih =>
    obtain ⟨B, rfl, hRB⟩ := ih
    obtain ⟨C, hC, hr⟩ := hstep hbc
    exact ⟨C, hC, hRB.tail hr⟩

/-- **The component of the image is the image of the component**, across a merge that fuses no
components. -/
theorem component_vmap_eq_image (μ : Merge G s H)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R : V) : Condensation.component H (μ.vmap R) = (Condensation.component G R).image μ.vmap := by
  ext T'
  rw [Finset.mem_image]
  constructor
  · intro hT'
    obtain ⟨T, rfl⟩ := μ.vmap_surjective T'
    exact ⟨T, hcomp R T hT', rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact μ.vmap_mem_component hT

/-- A rule reaches itself exactly when its image does, across a bisimulation merge that fuses no
components. -/
theorem reach_self_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R : V) :
    Condensation.ReachByStep G R R ↔ Condensation.ReachByStep H (μ.vmap R) (μ.vmap R) := by
  refine ⟨fun h => μ.reach_vmap h, fun h => ?_⟩
  obtain ⟨T, hT, hRT⟩ := μ.exists_reach_of_reach hbis h
  have hmem : T ∈ Condensation.component G R := by
    apply hcomp
    rw [hT]
    exact (Condensation.mem_component_iff H _ _).mpr (Or.inl rfl)
  rcases (Condensation.mem_component_iff G R T).mp hmem with rfl | ⟨_, hTR⟩
  · exact hRT
  · exact hRT.trans hTR

/-- **The from-zero solve of a skeleton chosen by the cut flag pulls back**: across a
bisimulation merge that fuses no components, the from-zero solve of either skeleton chosen by the
cut flag of `G` at pulled-back charge and shares is that of `H` read at the image rules (junk values
included). -/
theorem cutIf_chargedLfp_pullProdFun (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (cut : Bool) (γ' m' : H.ProdFun) :
    (G.cutIf cut).chargedLfp (μ.pullProdFun γ') (μ.pullProdFun m') =
      (H.cutIf cut).chargedLfp γ' m' ∘ μ.vmap := by
  funext R
  cases cut
  · exact μ.toCoarsening.chargedLfp_pullProdFun_of_bijective hbis γ' m' R
  · exact μ.toCoarsening.cut_chargedLfp_pullProdFun hbis
      (Coarsening.isCutPreserving_of_component_iff _ (μ.preservesCondensation hcomp)) γ' m' R

/-- One descent step corresponds, inside corresponding components and for sets that correspond,
across a bisimulation merge that fuses no components. -/
theorem mem_descentStep_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R : V) {X : Finset V} {Y : Finset U} (hXY : ∀ T, T ∈ X ↔ μ.vmap T ∈ Y) (S : V) :
    S ∈ Condensation.descentStep G (Condensation.component G R) X ↔
      μ.vmap S ∈ Condensation.descentStep H (Condensation.component H (μ.vmap R)) Y := by
  have hC := μ.preservesCondensation hcomp R
  rw [Condensation.mem_descentStep, Condensation.mem_descentStep, ← hC S]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    refine ⟨μ.emap S p, fun T' hT' hm => ?_⟩
    obtain ⟨T, rfl, hm'⟩ := μ.exists_mult_ne_zero_of_mult_ne_zero p hm
    exact (hXY T).mp (hp T ((hC T).mpr hT') hm')
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := (hbis S).2 q
    exact ⟨p, fun T hT hm => (hXY T).mpr (hq _ ((hC T).mp hT) (μ.mult_vmap_ne_zero p hm))⟩

/-- **The descent levels correspond** inside corresponding components, across a bisimulation merge
that fuses no components. -/
theorem mem_descentLevel_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R : V) (k : ℕ) (S : V) :
    S ∈ Condensation.descentLevel G (Condensation.component G R) k ↔
      μ.vmap S ∈ Condensation.descentLevel H (Condensation.component H (μ.vmap R)) k := by
  induction k generalizing S with
  | zero =>
    rw [Condensation.descentLevel_zero, Condensation.descentLevel_zero]
    exact μ.mem_descentStep_iff hbis hcomp R (fun T => by simp) S
  | succ k ih =>
    rw [Condensation.descentLevel_succ, Condensation.descentLevel_succ]
    exact μ.mem_descentStep_iff hbis hcomp R ih S

/-- **The descent ranks correspond** inside corresponding components, across a bisimulation merge
that fuses no components, on a productive fine grammar. -/
theorem descentRank_eq (μ : Merge G s H) (hprod : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R S : V) (hS : S ∈ Condensation.component G R) :
    Condensation.descentRank G (Condensation.component G R) S =
      Condensation.descentRank H (Condensation.component H (μ.vmap R)) (μ.vmap S) := by
  have hex := Condensation.exists_mem_descentLevel G hprod _ hS
  have hex' : ∃ k, μ.vmap S ∈ Condensation.descentLevel H (Condensation.component H (μ.vmap R)) k :=
    hex.imp fun k h => (μ.mem_descentLevel_iff hbis hcomp R k S).mp h
  refine le_antisymm (Condensation.descentRank_le_of_mem G _ ((μ.mem_descentLevel_iff hbis hcomp
    R _ S).mpr (Condensation.mem_descentLevel_descentRank H _ hex')))
    (Condensation.descentRank_le_of_mem H _ ((μ.mem_descentLevel_iff hbis hcomp R _ S).mp
      (Condensation.mem_descentLevel_descentRank G _ hex)))

/-- **The descent faces correspond** inside corresponding components, across a bisimulation merge
that fuses no components, on a productive fine grammar. -/
theorem mem_descentFace_iff (μ : Merge G s H) (hprod : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (R R₁ : V) (hR₁ : R₁ ∈ Condensation.component G R) (p : G.Production R₁) :
    p ∈ Condensation.descentFace G (Condensation.component G R) R₁ ↔
      μ.emap R₁ p ∈ Condensation.descentFace H (Condensation.component H (μ.vmap R)) (μ.vmap R₁)
          := by
  have hC := μ.preservesCondensation hcomp R
  rw [Condensation.mem_descentFace, Condensation.mem_descentFace]
  constructor
  · intro h T' hT' hm
    obtain ⟨T, rfl, hm'⟩ := μ.exists_mult_ne_zero_of_mult_ne_zero p hm
    have hT := (hC T).mpr hT'
    rw [← μ.descentRank_eq hprod hbis hcomp R T hT,
      ← μ.descentRank_eq hprod hbis hcomp R R₁ hR₁]
    exact h T hT hm'
  · intro h T hT hm
    rw [μ.descentRank_eq hprod hbis hcomp R T hT,
      μ.descentRank_eq hprod hbis hcomp R R₁ hR₁]
    exact h _ ((hC T).mp hT) (μ.mult_vmap_ne_zero p hm)

omit [DecidableEq V] [DecidableEq U] in
/-- **The merge as a merge of skeletons**: a bisimulation merge keeping the surcharge field. -/
noncomputable def toSkeletonMerge (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p) :
    G.SkeletonMerge H s (μ.vmap s) :=
  ⟨μ.toCoarsening, μ.vmap_surjective, rfl, μ.start_fiber, hbis, hcost⟩

end Merge

open PricedGrammars.Condensation in
/-- **A coarsening never lowers a stay multiplicity**: the reference occurrences of a fine
production inside its component map into the component of the image production. -/
theorem GrammarCoarsening.Coarsening.stayMult_le_stayMult_vmap {V : Type*} {V' : Type*} [Fintype V]
    [DecidableEq V] [Fintype V'] [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) (R' : V') (p' : G'.Production
        R') :
    PricedGrammars.Condensation.stayMult G' R' p' ≤
    PricedGrammars.Condensation.stayMult G (c.vmap R') (c.emap R' p') := by
  rw [stayMult_vmap_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S' hS' => ?_) fun _ _ _ => Nat.zero_le _
  simpa using c.vmap_mem_component hS'

open PricedGrammars.Condensation PricedGrammars.GrammarCoarsening in
/-- **The merge of an acyclic grammar is acyclic**: along a bisimulation merge, if no rule of the
fine grammar lies on a cycle, no rule of the coarse grammar does, by lifting a coarse cycle to
an unending fine path through the fiber over its rule. -/
theorem Merge.isAcyclicComponent_of_forall_isAcyclicComponent {V : Type*} {U : Type*} [Fintype V]
    [DecidableEq V] [Fintype U] [DecidableEq U] {G : PricedGrammars.Skeleton V}
    {s : V} {H : PricedGrammars.Skeleton U}
    (μ : PricedGrammars.Merge G s H) (hbis : μ.IsBisimulation)
    (h : ∀ (R : V), PricedGrammars.Condensation.IsAcyclicComponent G R) (A : U) :
    PricedGrammars.Condensation.IsAcyclicComponent H A := by
  rw [isAcyclicComponent_iff_not_reach_self]
  intro hA
  have : IsTrans V (flip (ReachByStep G)) := ⟨fun _ _ _ hab hbc => Relation.TransGen.trans hbc hab⟩
  have : Std.Irrefl (flip (ReachByStep G)) :=
    ⟨fun T => (isAcyclicComponent_iff_not_reach_self G T).mp (h T)⟩
  obtain ⟨R, hR⟩ := μ.vmap_surjective A
  obtain ⟨T, hT, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (flip (ReachByStep G))).has_min
    {T | μ.vmap T = A} ⟨R, hR⟩
  rw [← (hT : μ.vmap T = A)] at hA
  obtain ⟨T', hT', hTT'⟩ := μ.exists_reach_of_reach hbis hA
  exact hmin T' (hT'.trans hT) hTT'

section Family

namespace Merge

variable {V U : Type u} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **The family charge pulls back** across a bisimulation merge that fuses no components and keeps
the surcharge field, on a productive fine grammar, for every cost family satisfying
the contract (merge invariance is the clause used). -/
theorem charge_eq_pullProdFun (μ : Merge G s H) (hprod : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract) :
    (𝓕.family V).charge G = μ.pullProdFun ((𝓕.family U).charge H) := by
  funext R p
  exact (h𝓕.isMergeInvariant V U G H s (μ.vmap s) hprod
    ((μ.productive_iff hbis).mp hprod) (μ.toSkeletonMerge hbis hcost)
    (μ.preservesCondensation hcomp) R p).symm

/-- **The base readout pulls back** across a bisimulation merge that fuses no components and keeps
the surcharge field, on a productive fine grammar, for every cost family satisfying the contract:
the base readout solved charges of the fine grammar (cut solved charges at the family's charge and
equal shares) are those of the coarse grammar read at the image rules. -/
theorem familyReadout_solvedCharge_eq (μ : Merge G s H) (hprod
    : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract) :
    (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge =
      (PricingReadout.familyReadout (𝓕.family U) H).solvedCharge ∘ μ.vmap := by
  have heq : G.equalShares = μ.pullProdFun H.equalShares := rfl
  rw [PricingReadout.familyReadout_solvedCharge, PricingReadout.familyReadout_solvedCharge,
    μ.charge_eq_pullProdFun hprod hbis hcomp hcost 𝓕 h𝓕, heq]
  exact funext fun R => μ.toCoarsening.cut_chargedLfp_pullProdFun hbis
    (GrammarCoarsening.Coarsening.isCutPreserving_of_component_iff _ (μ.preservesCondensation
        hcomp))
    _ _ R

section

open PricedGrammars.GrammarCoarsening

/-- **The base rows pull back** across a bisimulation merge that fuses no components and keeps the
surcharge, on a productive fine grammar, for a family satisfying the contract. -/
theorem familyBaseRows_pullProdFun (μ : Merge G s H)
    (hprod : G.Productive) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract) :
    PricingReadout.familyBaseRows (𝓕.family V) G =
      μ.pullProdFun (PricingReadout.familyBaseRows (𝓕.family U) H) := by
  have heq : G.equalShares = μ.pullProdFun H.equalShares := rfl
  rw [PricingReadout.familyBaseRows_eq, PricingReadout.familyBaseRows_eq,
    μ.charge_eq_pullProdFun hprod hbis hcomp hcost 𝓕 h𝓕,
    μ.familyReadout_solvedCharge_eq hprod hbis hcomp hcost 𝓕 h𝓕, heq]
  exact funext fun R => funext fun p => μ.toCoarsening.cut_pricingOutput_pullProdFun hbis
    (Coarsening.isCutPreserving_of_component_iff _ (μ.preservesCondensation hcomp)) _ _ _ R p

end

end Merge

open PricedGrammars.Condensation in
/-- Onto a skeleton all of whose components are acyclic, every coarsening is cut-preserving: no
reference of either skeleton stays inside a component. -/
theorem GrammarCoarsening.Coarsening.isCutPreserving_of_forall_isAcyclicComponent {V : Type*}
    [Fintype V]
    [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G H)
    (hac : ∀ (S : V'), PricedGrammars.Condensation.IsAcyclicComponent H S) :
        c.IsCutPreserving :=
    by
  have hacG : ∀ S, IsAcyclicComponent G S := fun S =>
    (isAcyclicComponent_iff_not_reach_self G S).2 fun h =>
      (isAcyclicComponent_iff_not_reach_self H _).1 (hac (c.vmap S)) (c.reach_vmap h)
  refine ⟨fun R S hS => ?_, fun R p S hm => ?_⟩
  · rw [(hacG R).1, Finset.mem_singleton] at hS
    rw [hS]
    exact mem_component_self H _
  · rw [(hacG R).1, (hac (c.vmap R)).1, Finset.mem_singleton, Finset.mem_singleton]
    refine ⟨fun h => absurd ⟨p, ?_⟩ (hacG R).2, fun h => absurd ⟨c.emap R p, ?_⟩ (hac (c.vmap R)).2⟩
    · rwa [h] at hm
    · have := c.mult_vmap_ne_zero p hm
      rwa [h] at this

open PricedGrammars.Skeleton in
/-- **The base readout is carried.** Along a cut-preserving coarsening with bijective production
maps, when the fine family's charge is the pullback of the coarse family's charge, the base
readout solved charges of the fine grammar are the coarse ones read at the image rule. -/
theorem GrammarCoarsening.Coarsening.familyReadout_solvedCharge_tied {V : Type*} {V' : Type*}
    [Fintype V] [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} [DecidableEq V] [DecidableEq V']
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hbij : ∀ (R' : V'), Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (F : PricedGrammars.CostFamily V) (F' : PricedGrammars.CostFamily V')
    (hcharge : F'.charge G' = c.pullProdFun (F.charge G)) :
    (PricedGrammars.PricingReadout.familyReadout F' G').solvedCharge
        = c.tiedState
    (PricedGrammars.PricingReadout.familyReadout F G).solvedCharge := by
  funext R'
  rw [PricingReadout.familyReadout_solvedCharge, PricingReadout.familyReadout_solvedCharge,
      hcharge,
    tiedState_apply]
  exact c.cut_chargedLfp_pullProdFun hbij hcut _ G.equalShares R'

end Family

end PricedGrammars

end ComponentCorrespondence

section MergeShape

open scoped BigOperators

namespace PricedGrammars

namespace Merge

open Condensation GrammarCoarsening

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A merge never makes a cyclic component acyclic**: a rule on a cycle maps to a rule on a
cycle. -/
theorem not_isAcyclicComponent_vmap (μ : Merge G s H) {R : V} (hR : ¬ IsAcyclicComponent G R) :
    ¬ IsAcyclicComponent H (μ.vmap R) := by
  rw [isAcyclicComponent_iff_not_reach_self, not_not] at hR ⊢
  exact μ.reach_vmap hR

/-- **A merge keeps a branching stay branching**: a production with two or more reference
occurrences in its component maps to a production with the same property. -/
theorem two_le_stayMult_vmap_emap (μ : Merge G s H) {R : V} {p : G.Production R}
    (h2 : 2 ≤ stayMult G R p) : 2 ≤ stayMult H (μ.vmap R) (μ.emap R p) :=
  h2.trans (μ.toCoarsening.stayMult_le_stayMult_vmap R p)

omit [DecidableEq V] [DecidableEq U] in
/-- **A bisimulation merge keeps finitely many derivations finite**: a rule with finitely many
derivations maps to a rule with finitely many. -/
theorem finite_derivation_vmap (μ : Merge G s H) (hbis : μ.IsBisimulation) {R : V}
    (hR : Finite (G.Derivation R)) : Finite (H.Derivation (μ.vmap R)) :=
  Finite.of_surjective _ (μ.forget_bijective hbis R).2

/-- **A bisimulation merge that fuses no components preserves acyclicity**: when two fine rules
whose images share a component always share a component, a component is acyclic exactly when the
component of its image is. -/
theorem isAcyclicComponent_vmap_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ component H (μ.vmap R) → S ∈ component G R) (R : V) :
    IsAcyclicComponent G R ↔ IsAcyclicComponent H (μ.vmap R) := by
  rw [isAcyclicComponent_iff_not_reach_self, isAcyclicComponent_iff_not_reach_self,
    μ.reach_self_iff hbis hcomp]

/-- **A bisimulation merge that fuses no components preserves linear components**: when two fine
rules whose images share a component always share a component, a component is linear exactly when
the component of its image is. -/
theorem isLinearComponent_vmap_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ component H (μ.vmap R) → S ∈ component G R) (R : V) :
    IsLinearComponent G R ↔ IsLinearComponent H (μ.vmap R) := by
  have hst : ∀ (S : V) (p : G.Production S), stayMult H (μ.vmap S) (μ.emap S p) = stayMult G S p :=
    μ.toCoarsening.stayMult_vmap_eq_of_preservesCondensation (μ.preservesCondensation hcomp)
  have hmem : ∀ {T : U}, T ∈ component H (μ.vmap R) → ∃ S ∈ component G R, μ.vmap S = T := fun hT =>
    Finset.mem_image.mp (μ.component_vmap_eq_image hcomp R ▸ hT)
  refine and_congr (not_congr (isAcyclicComponent_vmap_iff μ hbis hcomp R))
    ⟨fun h T hT q => ?_, fun h S hS p => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := hmem hT
    obtain ⟨p, rfl⟩ := (hbis S).2 q
    exact hst S p ▸ h S hS p
  · exact hst S p ▸ h _ (μ.vmap_mem_component hS) _

/-- **A bisimulation merge that fuses no components preserves branching components**: when two fine
rules whose images share a component always share a component, a component is branching exactly when
the component of its image is. -/
theorem isBranchingComponent_vmap_iff (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ component H (μ.vmap R) → S ∈ component G R) (R : V) :
    IsBranchingComponent G R ↔ IsBranchingComponent H (μ.vmap R) := by
  have hst : ∀ (S : V) (p : G.Production S), stayMult H (μ.vmap S) (μ.emap S p) = stayMult G S p :=
    μ.toCoarsening.stayMult_vmap_eq_of_preservesCondensation (μ.preservesCondensation hcomp)
  have hmem : ∀ {T : U}, T ∈ component H (μ.vmap R) → ∃ S ∈ component G R, μ.vmap S = T := fun hT =>
    Finset.mem_image.mp (μ.component_vmap_eq_image hcomp R ▸ hT)
  constructor
  · rintro ⟨S, hS, p, hp⟩
    exact ⟨_, μ.vmap_mem_component hS, μ.emap S p, (hst S p).symm ▸ hp⟩
  · rintro ⟨T, hT, q, hq⟩
    obtain ⟨S, hS, rfl⟩ := hmem hT
    obtain ⟨p, rfl⟩ := (hbis S).2 q
    exact ⟨S, hS, p, hst S p ▸ hq⟩

end Merge

end PricedGrammars

end MergeShape
