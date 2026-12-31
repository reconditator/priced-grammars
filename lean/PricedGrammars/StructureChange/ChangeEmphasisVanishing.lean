/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.StructureChange.ChangeCorrespondences
public import PricedGrammars.StructureChange.LiftLaw
public import PricedGrammars.StructureChange.ReplicatingWitnesses
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.StructureChange.AddedProductions
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Where the emphasis of a change vanishes

A change of skeleton pairs the productions of the new skeleton with those of the old one they
come from (`ProdCorrespondence`), and its emphasis at a pair is `ln(γ'(p')/γ(p))`. This file
shows where that emphasis vanishes, and what it is at a re-charge and at a lift.

* **A charge read off the production data.** If a family charges every production by a fixed
  function of its surcharge and its number of references, and a correspondence pairs only
  productions with the same surcharge and the same number of references, the two charges agree at
  every pair and the emphasis there is zero. Every elementary construction (adding productions,
  grafting rules referenced by nothing old, a fresh start, a duplication, a merge keeping the
  surcharge, a mask, a pruning, a restriction along a kept family) and every named composite
  (split, replication by values — the replication by the depths among them — lift, restriction
  to the productive part, union from a summand, composition from the outer grammar, constrained
  grammar, depth limits, factoring) pairs productions in this way, and the property passes along
  composites.
* **Locality.** A local family charges the productions of the sub-skeleton reachable from a rule
  alike on two skeletons that agree there; so, when every rule of both
  skeletons is productive, the emphasis vanishes at every rule from which the change is
  invisible. The Diversity family is local; on the three-rule chain `s → ⟨T⟩ | c`,
  `T → ⟨R⟩ | b`, `R → a | a'` annotating `R`
  by two values gives the replica of `s → ⟨T⟩` the emphasis `ln(3/5)`, above the changed rule.
* **Re-charge and lift.** At the identity correspondence the emphasis of `γ·e^h` over a charge `γ`
  vanishing nowhere is `h` (`ProdCorrespondence.emphasis_refl_rechargedCharge`); at a lift the new
  productions report their charge, and the expansion-neutral emphasis is, at an admissible grammar
  under a family holding the skeleton ticket, the unique emphasis vanishing on the inherited
  productions at which a lifted production carries its block's node sum.

## Main results

* `ProdCorrespondence.dataCharge_keepsCharge_primitives`,
  `ProdCorrespondence.dataCharge_keepsCharge_named`,
  `ProdCorrespondence.dataCharge_keepsCharge_productiveRestriction` — the elementary constructions,
  the named ones and the restriction to the productive part without a start, under a family whose
  charge is read off the production data.
* `ProdCorrespondence.local_emphasis_eq_zero`, `ProdCorrespondence.emphasis_replicaChain_eq_log`
  — locality, for two skeletons each with every rule productive (the Diversity
  family is local, `UniformCostFamily.diversity_isLocal`), and the chain
  witness where the Diversity charge moves above an altered rule.
* `ProdCorrespondence.emphasis_refl_eq_rechargeEmphasis`,
  `ProdCorrespondence.eq_familyLiftNeutralDegree` — the re-charge (the emphasis at the identity is
  the re-charge emphasis) and the lift (the expansion-neutral emphasis is unique, at an admissible
  grammar under a family holding the skeleton ticket).

## Modeling decisions

* **Production data.** A skeleton forgets tokens; what a production carries besides its references
  is its surcharge. A relabelling of the referenced rules, merges included, keeps the count of the
  references (`ProdCorrespondence.sum_mult_emap`), so a charge read off the production data is taken
  to be a function of these two numbers.
* **No positivity.** The emphasis at equal charges is `ln(x/x)`, zero at every real `x` (with
  `ln 0 = 0`), so the vanishing needs no positivity of either charge.

## Scope

Where the emphasis does not vanish nothing is claimed beyond the one chain witness: no converse of
locality is stated. The new productions of a change (added, grafted, lifted, redirected) are paired
with nothing and carry no emphasis; their charges are what the change registers.

## Tags

witness, structure change, emphasis, production correspondence, data charge, locality, lift
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

universe u

namespace ProdCorrespondence

open GrammarCoarsening Skeleton

/-! ### Kept charges and kept data -/

/-! ### Coarsenings keep the number of references -/

/-! ### The elementary constructions -/

section Primitives

/-- **An addition keeps the data** of every old production. -/
theorem keepsData_add {U : Type} [Fintype U] (H : Skeleton U)
    (r : ChangeRecord.DeletedProductions U) : (add H r).KeepsData := by
  rintro e' e rfl
  exact ⟨ChangeRecord.unmask_cost_inl H r e.1 e.2,
    Finset.sum_congr rfl fun S _ => ChangeRecord.unmask_mult_inl H r e.1 e.2 S⟩

/-- **A graft of rules referenced by nothing old keeps the data** of every old production. -/
theorem keepsData_graft {U : Type} [Fintype U] (H : Skeleton U) {D : Type} [Fintype D]
    (r : ChangeRecord.RuleRecord H D) (hout : ∀ R p T, r.out R p T = 0) :
    (graft H r).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  change ∑ S : U ⊕ D, (ChangeRecord.reinstateRules H r).mult (Sum.inl e.1) e.2 S = _
  rw [Fintype.sum_sum_type]
  change ∑ S, H.mult e.1 e.2 S + ∑ T, r.out e.1 e.2 T = _
  simp only [hout, Finset.sum_const_zero, add_zero]

/-- **A fresh start keeps the data** of every old production. -/
theorem keepsData_addStart {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V) : (addStart G target).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  rw [Fintype.sum_option, addStart_mult_some_none, zero_add]
  exact Finset.sum_congr rfl fun S _ => addStart_mult_some G target e.1 e.2 S

/-- **A duplication keeps the data**: a copy of a production has its surcharge and its number of
references. -/
theorem keepsData_duplication {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (A : V) (F : Type*) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    (duplication G A F featOut featSelf).KeepsData := by
  rw [duplication_eq_ofCoarsening]
  exact keepsData_ofCoarsening _ fun R' p' => (duplicate_cost G A featOut featSelf R' p').symm

/-- **A merge keeping the surcharge keeps the data**. -/
theorem keepsData_merge {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {s : V}
    {H : Skeleton W} (μ : Merge G s H)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p) :
    (merge μ).KeepsData :=
  keepsData_ofCoarseningImage μ.toCoarsening hcost

/-- **A mask keeps the data** of every kept production. -/
theorem keepsData_mask {V : Type*} [Fintype V] (G : Skeleton V)
    (A : G.KeptSet) : (mask G A).KeepsData := by
  rintro e' e rfl
  exact ⟨rfl, rfl⟩

/-- **The references of a reachable rule are reachable**: summing the multiplicities of a
production of a rule reachable from `s` over the rules reachable from `s` counts all its child
references. -/
theorem sum_mult_reachSet {V : Type*} [Fintype V] (G : Skeleton V) (s : V) {R : V}
    (hR : R ∈ G.reachSet s) (q : G.Production R) :
    ∑ S : {S : V // S ∈ G.reachSet s}, G.mult R q S.1 = ∑ S, G.mult R q S := by
  rw [← Finset.sum_subtype (G.reachSet s) (fun _ => Iff.rfl) (fun S => G.mult R q S)]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  by_contra h
  exact hS ((G.mem_reachSet).2 (reach_of_reach_of_mult_ne_zero G ((G.mem_reachSet).1 hR) q h))

/-- **A pruning to the reach of a start keeps the data** of every surviving production: the
references of a reachable rule are reachable. -/
theorem keepsData_precondition {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    (precondition G s).KeepsData := by
  rintro e' e rfl
  exact ⟨rfl, sum_mult_reachSet G s e'.1.2 e'.2⟩

end Primitives

/-! ### The named composite constructions -/

section Named

/-- **A split keeps the data**. -/
theorem keepsData_split {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (A : V)
    (F : Type*) [Fintype F] [DecidableEq F]
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    (split G A F feat).KeepsData :=
  keepsData_duplication G A F feat fun p x _ => feat A p x

/-- **A replication by values keeps the data**: a replica has its original's surcharge, and its
references are its original's, each labelled by a value. -/
theorem keepsData_annotation {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] :
    (annotation G Φ).KeepsData := by
  rintro ⟨⟨R, j⟩, ⟨p, c⟩⟩ e rfl
  refine ⟨rfl, ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun S _ =>
    ReplicatingDuplication.sum_replicateGraph_mult G Φ R j p c S

/-- **A lift keeps the data** of every base production. -/
theorem keepsData_lift {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (ℬ : BlockLift.BlockSet G) : (lift G ℬ).KeepsData := by
  rintro e' e rfl
  exact ⟨rfl, rfl⟩

/-- **The restriction to the productive part at a productive start keeps the data**: the
references of a kept production of a surviving rule are surviving rules. -/
theorem keepsData_restrictToProductive {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (hs : G.IsProductive s) : (restrictToProductive G s hs).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  change ∑ S : {S : V // S ∈ G.productiveReachSet s hs}, G.mult e'.1.1 e'.2.1 S.1 = _
  rw [← Finset.sum_subtype (G.productiveReachSet s hs) (fun _ => Iff.rfl)
    (fun S => G.mult e'.1.1 e'.2.1 S)]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  by_contra h
  exact hS ((G.mem_productiveReachSet hs).2
    (((G.mem_productiveReachSet hs).1 e'.1.2).step e'.2.1 e'.2.2 h))

/-- **The restriction to the productive part without a start keeps the data**: the references of a
kept production are productive rules. -/
theorem keepsData_productiveRestriction {V : Type*} [Fintype V] (G : Skeleton V) :
    (productiveRestriction G).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  change ∑ S : {S : V // S ∈ G.productiveSet}, G.mult e'.1.1 e'.2.1 S.1 = _
  rw [← Finset.sum_subtype G.productiveSet (fun _ => Iff.rfl) (fun S => G.mult e'.1.1 e'.2.1 S)]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  by_contra h
  exact hS (G.mem_productiveSet.2 (G.mem_productiveMask.1 e'.2.2 S h))

/-- **A disjoint sum keeps the data** of every production of a summand. -/
theorem keepsData_sigmaSummand {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, Skeleton (V i)) (i : ι) :
    (sigmaSummand G i).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun S _ => sigmaGraph_mult_self G i e.1 e.2 S
  · intro j _ hj
    exact Finset.sum_eq_zero fun S _ => sigmaGraph_mult_of_ne G hj e.1 e.2 S
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **A union keeps the data** of every production of a summand. -/
theorem keepsData_unionSummand {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i))
    (s : ∀ i, V i) (i : ι) : (unionSummand G s i).KeepsData :=
  (keepsData_sigmaSummand G i).comp (keepsData_addStart _ _)

/-- **A composition keeps the number of references** of an outer production: the references to
the replaced rule become references to the inner start. -/
theorem sum_composeGraph_mult_inl {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (R : {R : V₁ // R ≠ X}) (p : G₁.Production R.1) :
    ∑ S, (composeGraph G₁ X G₂ s₂).mult (Sum.inl R) p S = ∑ S, G₁.mult R.1 p S := by
  have hsplit : ∑ a : {R : V₁ // R ≠ X}, G₁.mult R.1 p a.1 +
      ∑ T : V₂, (if T = s₂ then G₁.mult R.1 p X else 0) = ∑ S, G₁.mult R.1 p S := by
    rw [Finset.sum_ite_eq' Finset.univ s₂, if_pos (Finset.mem_univ _),
      ← Finset.sum_subtype (Finset.univ.erase X) (fun S => by simp) (fun S => G₁.mult R.1 p S)]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ X)
  exact (Fintype.sum_sum_type _).trans hsplit

/-- **A composition keeps the data** of every outer production referencing no replaced rule. -/
theorem keepsData_compose {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂) :
    (compose G₁ X G₂ s₂).KeepsData := by
  refine keepsData_ofPartialMap fun e' e he => ?_
  obtain ⟨R | R, p⟩ := e'
  · by_cases hX : G₁.mult R.1 p X = 0
    · rw [composeProdOrigin_inl_of_mult_eq_zero G₁ X G₂ s₂ R p hX] at he
      obtain rfl := Option.some.inj he
      exact ⟨rfl, sum_composeGraph_mult_inl G₁ X G₂ s₂ R p⟩
    · simp [composeProdOrigin, hX] at he
  · simp [composeProdOrigin] at he

/-- **The restriction along a kept family at a start that derives within it keeps the data**:
the references of a kept productive production of a surviving rule are surviving rules. -/
theorem keepsData_restrictToKept {V : Type*} [Fintype V] (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) :
    (restrictToKept G K s hs).KeepsData := by
  rintro e' e rfl
  refine ⟨rfl, ?_⟩
  change ∑ S : {S : V // S ∈ G.keptReachSet K s hs}, G.mult e'.1.1 e'.2.1 S.1 = _
  rw [← Finset.sum_subtype (G.keptReachSet K s hs) (fun _ => Iff.rfl)
    (fun S => G.mult e'.1.1 e'.2.1 S)]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  by_contra h
  exact hS ((G.mem_keptReachSet K hs).2
    (((G.mem_keptReachSet K hs).1 e'.1.2).step e'.2.1 e'.2.2 h))

/-- **The constrained grammar of a tree automaton keeps the data** of every production at a
surviving state copy, at a start whose constraint is not refused. -/
theorem keepsData_constrain {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) : (constrain 𝒜 s hs).KeepsData :=
  ((keepsData_annotation G fun _ => Q).comp (keepsData_addStart _ _)).comp
    (keepsData_restrictToKept _ _ _ _)

/-- **The grow skeleton keeps the data** of every depth copy. Here the grow skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem keepsData_grow {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (K : ℕ) [NeZero K] (hs : ¬ G.IsGrowRefused s K) : (grow G s K hs).KeepsData :=
  (keepsData_annotation G fun _ => Fin K).comp (keepsData_restrictToKept _ _ _ _)

/-- **The full skeleton keeps the data** of every depth copy. Here the full skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem keepsData_full {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (K : ℕ) [NeZero K] (hs : ¬ G.IsFullRefused s K) : (full G s K hs).KeepsData :=
  (keepsData_annotation G fun _ => Fin K).comp (keepsData_restrictToKept _ _ _ _)

/-- **The ramped grow skeleton keeps the data** of every depth copy at every bound. Here the grow
skeleton from the start `s` is not refused at the first bound `K₁ ≥ 1`, and the last bound `K₂` is
at least `K₁`. -/
theorem keepsData_rampedGrow {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (K₁ K₂ : ℕ) [NeZero K₁] (hle : K₁ ≤ K₂) (hr : ¬ G.IsGrowRefused s K₁) :
    (rampedGrow G s K₁ K₂ hle hr).KeepsData := by
  have : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  rintro ⟨_ | ⟨i, x⟩, p⟩ e he
  · exact absurd he (isNew_rampedGrow_none G s K₁ K₂ hle hr p e)
  · have hg := keepsData_grow G s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i)
      ⟨x, p⟩ e
      ((rampedGrow_pairs_some G s K₁ K₂ hle hr i x p e).1 he)
    have hu := keepsData_unionSummand
      (fun i => G.growGrammar s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
      (fun i => G.growStart s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
      i ⟨some ⟨i, x⟩, p⟩ ⟨x, p⟩
      ((unionSummand_pairs _ _ i _ _).2 rfl)
    exact ⟨hu.1.trans hg.1, hu.2.trans hg.2⟩

/-- **The ramped full skeleton keeps the data** of every depth copy at every bound. -/
theorem keepsData_rampedFull {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (K₁ K₂ : ℕ) [NeZero K₁] (hle : K₁ ≤ K₂)
    (hr : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc K₁ K₂ → ¬ G.IsFullRefused s K) :
    (rampedFull G s K₁ K₂ hle hr).KeepsData := by
  have : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  rintro ⟨_ | ⟨i, x⟩, p⟩ e he
  · exact absurd he (isNew_rampedFull_none G s K₁ K₂ hle hr p e)
  · have hg := keepsData_full G s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)) ⟨x, p⟩ e
      ((rampedFull_pairs_some G s K₁ K₂ hle hr i x p e).1 he)
    have hu := keepsData_unionSummand
      (fun i => G.fullGrammar s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
      (fun i => G.fullStart s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
      i ⟨some ⟨i, x⟩, p⟩ ⟨x, p⟩
      ((unionSummand_pairs _ _ i _ _).2 rfl)
    exact ⟨hu.1.trans hg.1, hu.2.trans hg.2⟩

/-- **An old production other than the factored one keeps its number of references**. -/
theorem sum_graph_mult_of_not_isFactored {V : Type*} [Fintype V] {G : Skeleton V}
    (f : G.Factoring) {R : V} {p : G.Production R} (hf : ¬ f.IsFactored R p) :
    ∑ S, f.graph.mult (some R) (f.oldProduction p) S = ∑ S, G.mult R p S := by
  rw [Fintype.sum_option, f.graph_mult_some_none_of_not hf, zero_add]
  exact Finset.sum_congr rfl fun S _ => f.graph_mult_some_some_of_not hf S

/-- **A factoring keeps the data** of every production other than the factored one. -/
theorem keepsData_factoring {V : Type*} [Fintype V] {G : Skeleton V}
    (f : G.Factoring) : (factoring f).KeepsData := by
  rintro ⟨_ | R, p⟩ e he
  · exact absurd he (isNew_factoring_fresh f e)
  · by_cases hf : f.IsFactored R p
    · exfalso
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hf
      obtain rfl := eq_of_heq hp
      exact isNew_factoring_factored f e he
    · obtain rfl := (factoring_pairs_of_not_isFactored f p hf e).1 he
      exact ⟨rfl, sum_graph_mult_of_not_isFactored f hf⟩

end Named

/-! ### A charge read off the production data, at every construction -/

section DataCharge

/-- **Under a charge read off the production data, every elementary change keeps the charge**:
for a family charging every production by `φ` of its surcharge and its number of references, the
emphasis vanishes at every pair of an addition (and an added production carrying the multiplicities
and surcharge of an old production of its rule has that production's charge), of a graft of rules
referenced by nothing old, of a fresh start, of a duplication, of a merge keeping the surcharge, of
a mask and of a pruning; and the vanishing passes along composites. -/
theorem dataCharge_keepsCharge_primitives (𝓕 : UniformCostFamily.{0}) (φ : ℝ → ℕ → ℝ)
    (hdata : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W) (R : W)
      (p : H.Production R), (𝓕.family W).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    (∀ (U : Type) [Fintype U] [DecidableEq U] (H : Skeleton U)
        (r : ChangeRecord.DeletedProductions U),
      KeepsCharge (ProdCorrespondence.add H r) ((𝓕.family U).charge H)
          ((𝓕.family U).charge (ChangeRecord.unmask H r)) ∧
        ∀ (R : U) (d : r.Del R) (q : H.Production R), (∀ S, r.delMult R d S = H.mult R q S) →
          r.delCost R d = H.cost R q →
            (𝓕.family U).charge (ChangeRecord.unmask H r) R (Sum.inr d) =
                (𝓕.family U).charge H R q ∧
              ProdCorrespondence.emphasis ((𝓕.family U).charge H)
                ((𝓕.family U).charge (ChangeRecord.unmask H r)) ⟨R, Sum.inr d⟩ ⟨R, q⟩ = 0) ∧
    (∀ (U : Type) [Fintype U] [DecidableEq U] (H : Skeleton U) (D : Type) [Fintype D]
        [DecidableEq D] (r : ChangeRecord.RuleRecord H D), (∀ R p T, r.out R p T = 0) →
      KeepsCharge (ProdCorrespondence.graft H r) ((𝓕.family U).charge H)
        ((𝓕.family (U ⊕ D)).charge (ChangeRecord.reinstateRules H r))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (ι : Type) [Fintype ι]
        [Nonempty ι] (target : ι → V),
      KeepsCharge (ProdCorrespondence.addStart G target) ((𝓕.family V).charge G)
        ((𝓕.family (Option V)).charge (G.addStart target))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (A : V) (F : Type)
        [Fintype F] [DecidableEq F]
        (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
        (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F),
      KeepsCharge (ProdCorrespondence.duplication G A F featOut featSelf)
        ((𝓕.family V).charge G)
        ((𝓕.family (SplitGrammar.SplitRule V A F)).charge (G.duplicate A F featOut featSelf))) ∧
    (∀ (V U : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : Skeleton V) (s : V) (H : Skeleton U) (μ : Merge G s H),
      (∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p) →
      KeepsCharge (ProdCorrespondence.merge μ) ((𝓕.family V).charge G)
        ((𝓕.family U).charge H)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (A : G.KeptSet),
      KeepsCharge (ProdCorrespondence.mask G A) ((𝓕.family V).charge G)
        ((𝓕.family V).charge (G.maskSub A))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V),
      KeepsCharge (ProdCorrespondence.precondition G s) ((𝓕.family V).charge G)
        ((𝓕.family _).charge (G.precondition s))) ∧
    ∀ (V V' V'' : Type) [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype V'']
      [DecidableEq V''] (G : Skeleton V) (G' : Skeleton V')
      (G'' : Skeleton V'') (c₁ : ProdCorrespondence G G') (c₂ : ProdCorrespondence G' G''),
      KeepsCharge c₁ ((𝓕.family V).charge G) ((𝓕.family V').charge G') →
      KeepsCharge c₂ ((𝓕.family V').charge G') ((𝓕.family V'').charge G'') →
      KeepsCharge (c₁.comp c₂) ((𝓕.family V).charge G) ((𝓕.family V'').charge G'') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U _ _ H r
    refine ⟨(keepsData_add H r).keepsCharge (hdata U H) (hdata U _), fun R d q hm hc => ?_⟩
    have h1 : (𝓕.family U).charge (ChangeRecord.unmask H r) R (Sum.inr d) =
        (𝓕.family U).charge H R q := by
      have e1 := hdata U (ChangeRecord.unmask H r) R (Sum.inr d)
      have e2 := hdata U H R q
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg₂ φ ((ChangeRecord.unmask_cost_inr H r R d).trans hc)
        (Finset.sum_congr rfl fun S _ => (ChangeRecord.unmask_mult_inr H r R d S).trans (hm S))
    exact ⟨h1, emphasis_eq_zero_of_eq h1⟩
  · intro U _ _ H D _ _ r hout
    exact (keepsData_graft H r hout).keepsCharge (hdata U H) (hdata _ _)
  · intro V _ _ G ι _ _ target
    exact (keepsData_addStart G target).keepsCharge (hdata V G) (hdata _ _)
  · intro V _ _ G A F _ _ featOut featSelf
    exact (keepsData_duplication G A F featOut featSelf).keepsCharge (hdata V G) (hdata _ _)
  · intro V U _ _ _ _ G s H μ hcost
    exact (keepsData_merge μ hcost).keepsCharge (hdata V G) (hdata U H)
  · intro V _ _ G A
    exact (keepsData_mask G A).keepsCharge (hdata V G) (hdata V _)
  · intro V _ _ G s
    exact (keepsData_precondition G s).keepsCharge (hdata V G) (hdata _ _)
  · intro V V' V'' _ _ _ _ _ _ G G' G'' c₁ c₂ h₁ h₂
    exact h₁.comp h₂

/-- **Under a charge read off the production data, every named change keeps the charge**: a split, a
replication by values, a lift, the restriction to the productive part at a productive start, a union
seen from a summand, a composition seen from the outer grammar, the constrained grammar of a tree
automaton, the depth limits and a factoring. The replication by the depths is the replication by
values at `Fin K`, carried by the replication conjunct. Here the constrained grammar and the depth
limits are taken where they are not refused, and the ramped depth limits run over the bounds from
`K₁` to `K₂` with `1 ≤ K₁ ≤ K₂`. -/
theorem dataCharge_keepsCharge_named (𝓕 : UniformCostFamily.{0}) (φ : ℝ → ℕ → ℝ)
    (hdata : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W) (R : W)
      (p : H.Production R), (𝓕.family W).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (A : V) (F : Type)
        [Fintype F] [DecidableEq F]
        (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F),
      KeepsCharge (ProdCorrespondence.split G A F feat) ((𝓕.family V).charge G)
        ((𝓕.family (SplitGrammar.SplitRule V A F)).charge (G.split A F feat))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
        [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)],
      KeepsCharge (ProdCorrespondence.annotation G Φ) ((𝓕.family V).charge G)
        ((𝓕.family (Σ R : V, Φ R)).charge (ReplicatingDuplication.replicateGraph G Φ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockLift.BlockSet G),
      KeepsCharge (ProdCorrespondence.lift G ℬ) ((𝓕.family V).charge G)
        ((𝓕.family V).charge (BlockLift.liftGraph G ℬ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (hs : G.IsProductive s),
      KeepsCharge (ProdCorrespondence.restrictToProductive G s hs) ((𝓕.family V).charge G)
        ((𝓕.family _).charge (G.restrictToProductive s hs))) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (V : ι → Type)
        [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i))
        (s : ∀ i, V i) (i : ι),
      KeepsCharge (ProdCorrespondence.unionSummand G s i) ((𝓕.family (V i)).charge (G i))
        ((𝓕.family _).charge (unionGraph G s))) ∧
    (∀ (V₁ V₂ : Type) [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
        (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂),
      KeepsCharge (ProdCorrespondence.compose G₁ X G₂ s₂) ((𝓕.family V₁).charge G₁)
        ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (Q : Type) [Fintype Q]
        [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
        (hs : ¬ 𝒜.IsConstrainRefused s),
      KeepsCharge (ProdCorrespondence.constrain 𝒜 s hs) ((𝓕.family V).charge G)
        ((𝓕.family _).charge (𝒜.constrainedGrammar s hs))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (K : ℕ) [NeZero K],
      (∀ hg : ¬ G.IsGrowRefused s K, KeepsCharge (ProdCorrespondence.grow G s K hg)
          ((𝓕.family V).charge G) ((𝓕.family _).charge (G.growGrammar s K hg))) ∧
        ∀ hf : ¬ G.IsFullRefused s K, KeepsCharge (ProdCorrespondence.full G s K hf)
          ((𝓕.family V).charge G) ((𝓕.family _).charge (G.fullGrammar s K hf))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (K₁ K₂ : ℕ)
        [NeZero K₁] (hle : K₁ ≤ K₂),
      (∀ hg : ¬ G.IsGrowRefused s K₁,
        KeepsCharge (ProdCorrespondence.rampedGrow G s K₁ K₂ hle hg) ((𝓕.family V).charge G)
          ((𝓕.family _).charge (G.rampedGrow s K₁ K₂ hle hg))) ∧
        ∀ hf : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc K₁ K₂ → ¬ G.IsFullRefused s K,
          KeepsCharge (ProdCorrespondence.rampedFull G s K₁ K₂ hle hf) ((𝓕.family V).charge G)
            ((𝓕.family _).charge (G.rampedFull s K₁ K₂ hle hf))) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (f : G.Factoring),
      KeepsCharge (ProdCorrespondence.factoring f) ((𝓕.family V).charge G)
        ((𝓕.family (Option V)).charge f.graph) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G A F _ _ feat
    exact (keepsData_split G A F feat).keepsCharge (hdata V G) (hdata _ _)
  · intro V _ _ G Φ _ _ _
    exact (keepsData_annotation G Φ).keepsCharge (hdata V G) (hdata _ _)
  · intro V _ _ G ℬ
    exact (keepsData_lift G ℬ).keepsCharge (hdata V G) (hdata V _)
  · intro V _ _ G s hs
    exact (keepsData_restrictToProductive G s hs).keepsCharge (hdata V G) (hdata _ _)
  · intro ι _ _ _ V _ _ G s i
    exact (keepsData_unionSummand G s i).keepsCharge (hdata _ (G i)) (hdata _ _)
  · intro V₁ V₂ _ _ _ _ G₁ X G₂ s₂
    exact (keepsData_compose G₁ X G₂ s₂).keepsCharge (hdata V₁ G₁) (hdata _ _)
  · intro V _ _ G Q _ _ _ 𝒜 s hs
    exact (keepsData_constrain 𝒜 s hs).keepsCharge (hdata V G) (hdata _ _)
  · intro V _ _ G s K _
    exact ⟨fun hg => (keepsData_grow G s K hg).keepsCharge (hdata V G) (hdata _ _),
      fun hf => (keepsData_full G s K hf).keepsCharge (hdata V G) (hdata _ _)⟩
  · intro V _ _ G s K₁ K₂ _ hle
    exact ⟨fun hg => (keepsData_rampedGrow G s K₁ K₂ hle hg).keepsCharge (hdata V G) (hdata _ _),
      fun hf => (keepsData_rampedFull G s K₁ K₂ hle hf).keepsCharge (hdata V G) (hdata _ _)⟩
  · intro V _ _ G f
    exact (keepsData_factoring f).keepsCharge (hdata V G) (hdata _ _)

/-- **Under a charge read off the production data, the restriction to the productive part without a
start keeps the charge**: a kept production of a productive rule has the charge it had. -/
theorem dataCharge_keepsCharge_productiveRestriction (𝓕 : UniformCostFamily.{0}) (φ : ℝ → ℕ → ℝ)
    (hdata : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W) (R : W)
      (p : H.Production R), (𝓕.family W).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) :
    KeepsCharge (ProdCorrespondence.productiveRestriction G) ((𝓕.family V).charge G)
      ((𝓕.family _).charge G.productiveRestriction) :=
  (keepsData_productiveRestriction G).keepsCharge (hdata V G) (hdata _ _)

end DataCharge

/-! ### Locality -/

section Locality

/-- **A local family keeps the charge where the change is invisible**: if the sub-skeleton of `G`
reachable from `R` agrees with the sub-skeleton of `G'` reachable from `R'`, and a change acts
through that agreement at every rule reachable from `R'`, then at every pair at such a rule the
family's charges agree and the emphasis vanishes. Here `G` and `G'` are productive. -/
theorem local_emphasis_eq_zero (𝓕 : UniformCostFamily.{u}) (hloc : 𝓕.IsLocal)
    {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V')
    (hprod : G.Productive) (hprod' : G'.Productive)
    (c : ProdCorrespondence G G') (R : V) (R' : V') (a : G.ReachAgreement G' R R')
    (hca : ∀ (e' : Prods G') (e : Prods G), G'.Reach R' e'.1 → c.Pairs e' e →
      ∃ (S : {S : V // G.Reach R S}) (p : G.Production S.1),
        e = ⟨S.1, p⟩ ∧ e' = ⟨(a.ruleEquiv S).1, a.productionEquiv S p⟩) :
    ∀ (e' : Prods G') (e : Prods G), G'.Reach R' e'.1 → c.Pairs e' e →
      (𝓕.family V').charge G' e'.1 e'.2 = (𝓕.family V).charge G e.1 e.2 ∧
        ProdCorrespondence.emphasis ((𝓕.family V).charge G) ((𝓕.family V').charge G') e' e =
          0 := by
  intro e' e hR he
  obtain ⟨S, p, rfl, rfl⟩ := hca e' e hR he
  have h := hloc.charge_eq_of_reach hprod hprod' a S.2 p
  exact ⟨h, emphasis_eq_zero_of_eq h⟩

/-- **At the start of the three-rule chain a production references the middle rule once**, so the
count below it is the Diversity export of the middle rule, `3`. -/
theorem replicaChain_below_start :
    Condensation.below ReplicatingWitnesses.replicaChainGraph
      ReplicatingWitnesses.replicaChainGraph.diversityExportVector 0 (0 : Fin 2) = 3 := by
  obtain ⟨h3, -, -, -⟩ := ReplicatingWitnesses.replicaChain_witness
  have hA := isAcyclicBelow_of_isAcyclic _ ReplicatingWitnesses.chain_isAcyclic
    ReplicatingWitnesses.chain_productive
  have hAC : Condensation.IsAcyclicComponent ReplicatingWitnesses.replicaChainGraph 0 :=
    (Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ 0).1 (hA 0) 0
      (Skeleton.self_mem_downClosure_singleton _ 0)
  have hm : ReplicatingWitnesses.replicaChainGraph.mult 0 (0 : Fin 2) 1 = 1 := rfl
  have h1 : (1 : Fin 3) ∈ Finset.univ.filter
      (fun S => S ∉ Condensation.component ReplicatingWitnesses.replicaChainGraph 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent _ hAC (p := (0 : Fin
          2))
        (by rw [hm]; exact one_ne_zero)⟩
  unfold Condensation.below
  rw [Finset.prod_eq_single_of_mem 1 h1 fun b _ hb => ?_, hm, pow_one, h3]
  have : ReplicatingWitnesses.replicaChainGraph.mult 0 (0 : Fin 2) b = 0 := by
    fin_cases b <;> first | exact absurd rfl hb | rfl
  rw [this, pow_zero]

/-- **After annotating the last rule of the three-rule chain by two values**, a replica of the start
production references the one copy of the middle rule once, so the count below it is that copy's
Diversity export, `5`. -/
theorem replicaChain_below_replica
    (c : ReplicatingDuplication.ValueTuple ReplicatingWitnesses.replicaChainGraph
      ReplicatingWitnesses.replicaChainValues (R := 0) (0 : Fin 2)) :
    Condensation.below (ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph
        ReplicatingWitnesses.replicaChainValues)
      (ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph
        ReplicatingWitnesses.replicaChainValues).diversityExportVector ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩ = 5
            := by
  obtain ⟨-, h5, -, -⟩ := ReplicatingWitnesses.replicaChain_witness
  have hA := isAcyclicBelow_of_isAcyclic _
    (ReplicatingDerivationCount.isAcyclic_replicate _ ReplicatingWitnesses.replicaChainValues
      ReplicatingWitnesses.chain_isAcyclic)
    (ReplicatingDerivationCount.productive_replicate _ ReplicatingWitnesses.replicaChainValues
      ReplicatingWitnesses.chain_productive)
  have hAC : Condensation.IsAcyclicComponent (ReplicatingDuplication.replicateGraph
      ReplicatingWitnesses.replicaChainGraph ReplicatingWitnesses.replicaChainValues) ⟨0, 0⟩ :=
    (Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ _).1 (hA _) _
      (Skeleton.self_mem_downClosure_singleton _ _)
  have hsub : ∀ k : ReplicatingWitnesses.replicaChainValues 1, k = 0 := fun k =>
    Fin.ext (by have := k.isLt; simp at this ⊢; omega)
  have hm : (ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph
      ReplicatingWitnesses.replicaChainValues).mult ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩ ⟨1, 0⟩ = 1 := by
    refine (ReplicatingDuplication.replicateGraph_mult ReplicatingWitnesses.replicaChainGraph
      ReplicatingWitnesses.replicaChainValues (0 : Fin 3) 0 (0 : Fin 2) c 1 0).trans ?_
    rw [Finset.filter_true_of_mem fun i _ => hsub _]
    rfl
  have h1 : (⟨1, 0⟩ : Σ R : Fin 3, ReplicatingWitnesses.replicaChainValues R) ∈
      Finset.univ.filter (fun S => S ∉ Condensation.component (ReplicatingDuplication.replicateGraph
        ReplicatingWitnesses.replicaChainGraph ReplicatingWitnesses.replicaChainValues) ⟨0, 0⟩) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent _ hAC (p := ⟨(0 : Fin
          2),
          c⟩)
        (by rw [hm]; exact one_ne_zero)⟩
  unfold Condensation.below
  rw [Finset.prod_eq_single_of_mem _ h1 fun b _ hb => ?_, hm, pow_one, h5]
  obtain ⟨S, k⟩ := b
  by_cases hS : S = 1
  · subst hS
    exact absurd (by rw [hsub k]) hb
  · have h0 : ReplicatingWitnesses.replicaChainGraph.mult 0 (0 : Fin 2) S = 0 :=
      if_neg fun h => hS (Fin.ext (by have := h.2.2; simpa using this))
    have : (ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph
        ReplicatingWitnesses.replicaChainValues).mult ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩ ⟨S, k⟩ = 0 := by
      refine (ReplicatingDuplication.replicateGraph_mult ReplicatingWitnesses.replicaChainGraph
        ReplicatingWitnesses.replicaChainValues (0 : Fin 3) 0 (0 : Fin 2) c S k).trans ?_
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ =>
        absurd (i.isLt.trans_eq h0) (Nat.not_lt_zero _))
    rw [this, pow_zero]

/-- **The Diversity family does not keep the charge above an altered rule in general**: on the
three-rule chain `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`, `R → a | a'`, annotating `R` by two values gives
every replica of `s → ⟨T⟩` the emphasis `ln(3/5)` over `s → ⟨T⟩`. -/
theorem emphasis_replicaChain_eq_log
    (c : ReplicatingDuplication.ValueTuple ReplicatingWitnesses.replicaChainGraph
      ReplicatingWitnesses.replicaChainValues (R := 0) (0 : Fin 2)) :
    ProdCorrespondence.emphasis ReplicatingWitnesses.replicaChainGraph.diversityCharge
        (ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph
          ReplicatingWitnesses.replicaChainValues).diversityCharge
        ⟨⟨0, 0⟩, ⟨(0 : Fin 2), c⟩⟩ ⟨0, (0 : Fin 2)⟩ =
      Real.log (3 / 5) := by
  rw [emphasis_eq, diversityCharge_eq, diversityCharge_eq]
  unfold Condensation.charge
  rw [replicaChain_below_replica c, replicaChain_below_start]
  norm_num

end Locality

/-! ### The re-charge and the lift -/

section RechargeLift

/-- **At the identity correspondence the emphasis is the re-charge emphasis**: the emphasis of a
charge `γ'` over `γ` at a pair of the identity correspondence is `rechargeEmphasis γ γ'`, the `h`
with `γ·e^h = γ'` (for positive charges, `ProdCorrespondence.rechargedCharge_rechargeEmphasis`). -/
theorem emphasis_refl_eq_rechargeEmphasis {V : Type*} [Fintype V] (G : Skeleton V)
    (γ γ' : G.ProdFun) {e' e : Prods G} (he : (ProdCorrespondence.refl G).Pairs e' e) :
    ProdCorrespondence.emphasis γ γ' e' e = ProdCorrespondence.rechargeEmphasis γ γ' e'.1 e'.2 := by
  obtain rfl := (refl_pairs e' e).1 he
  exact emphasis_self γ γ' e'

/-- **The expansion-neutral emphasis is unique**: at an admissible `G` under a family holding the
skeleton ticket, the expansion-neutral emphasis is the only emphasis vanishing on the inherited
productions that re-charges every lifted production to its block's node sum. -/
theorem eq_familyLiftNeutralDegree {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ₀ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ₀) (ℬ : BlockLift.BlockSet G)
    (F : CostFamily V) (hF : F.HasSkeletonTicket) (h : (BlockLift.liftGraph G ℬ).ProdFun)
    (h0 : ∀ (R : V) (p : G.Production R), h R (Sum.inl p) = 0)
    (hβ : ∀ (R : V) (β : BlockLift.blocksAt G ℬ R),
      Recharge.rechargedCharge (BlockLift.liftFamilyCharge G ℬ F) h R (Sum.inr β) =
        (β.1).nodeSum fun S q => BlockLift.liftFamilyCharge G ℬ F S (Sum.inl q)) :
    h = BlockLift.familyLiftNeutralDegree F G ℬ := by
  have hl := BlockLift.liftGraph_isPreconditioned_productive G ℬ
    hadm.preconditioned hadm.productive
  have hLpos : ∀ R (e : (BlockLift.liftGraph G ℬ).Production R),
      0 < BlockLift.liftFamilyCharge G ℬ F R e := by
    rw [BlockLift.liftFamilyCharge_eq]
    exact (hF.isAdmissibleGrammar hl.1 hl.2).charge_pos
  have hmod := fun (R : V) (β : BlockLift.blocksAt G ℬ R) =>
    Recharge.rechargedCharge_familyLiftNeutralDegree_inr F G ℬ hF
      hadm.preconditioned hadm.productive β
  funext R e
  cases e with
  | inl p => exact (h0 R p).trans (BlockLift.familyLiftNeutralDegree_inl F G ℬ p).symm
  | inr β =>
    have h2 := (Recharge.rechargedCharge_apply (BlockLift.liftFamilyCharge G ℬ F) h R
      (Sum.inr β)).symm.trans (((hβ R β).trans (hmod R β).symm).trans
        (Recharge.rechargedCharge_apply (BlockLift.liftFamilyCharge G ℬ F)
          (BlockLift.familyLiftNeutralDegree F G ℬ) R (Sum.inr β)))
    exact Real.exp_injective (mul_left_cancel₀ (hLpos R _).ne' h2)

end RechargeLift

end ProdCorrespondence

end PricedGrammars
