/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Diversity.DiversityTicket
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.StructureChange.AddedProductions

/-!
# The base charge of a lifted skeleton

Lifting a finite set of blocks adds to each root rule `R` one production per block `β`, whose
references are the block's frontier: the rule `S` is referenced `β.frontierMult S` times. The
skeleton so obtained is `liftGraph G ℬ`. A family charges it like any skeleton, on the whole
lifted skeleton (`liftFamilyCharge`; under the Diversity family a new base solved there). This
module also records the Diversity formula read on the new production's own content at the export
field of `G` itself (`liftBaseCharge`, the fixed-field formula), rather than by summing the base
charge over the block's production nodes, and says when the two agree.

The two differ. The node sum `Fragment.nodeSum` of the Diversity charge is the lifted-block
charge `liftCharge G ℬ G.diversityCharge`; the family's charge on the lifted production is

`γ̄(p_β) = 1 / ∏_{S ∉ component G R} eff_D(S) ^ β.frontierMult S`,

the reciprocal of what the block's frontier exports, with the references inside the root rule's
component contributing nothing — those are stays, carried by the in-component sum of the base
solved charge and not by the charge. Where both readings are positive charges on the same
skeleton, each is the other times `exp` of a degree (`Recharge.rechargedCharge`); the degree
relating them is the **unfolding-neutral degree** `ln(Σ_{v ∈ β} γ_D(p_v) / γ̄(p_β))`.

That the component exclusion is already the base's is a theorem, not a convention: lifting adds to
the dependency graph only shortcuts of paths it already has, so `component (liftGraph G ℬ) R` is
`component G R` (`component_liftGraph`) and `Condensation.charge (liftGraph G ℬ)
G.diversityExportVector`, taken
at face value on the lifted skeleton, is exactly the formula above. No separate construction
on a cut of the lifted skeleton is needed.

## Main definitions

* `BlockLift.liftBaseCharge` — the base charge `γ̄` on the lifted skeleton: the charge built
  from the base's own export vector `G.diversityExportVector` on the lifted skeleton's productions.
* `BlockLift.unfoldingNeutralDegree` — the degree `ln(nodeSum / γ̄)` on a lifted production and
  `0` on an inherited one.
* `BlockLift.liftFamilyCharge` — the charge a cost family puts on the lifted skeleton: the
  family's own charge, evaluated there.

## Main results

* `BlockLift.component_liftGraph`, `BlockLift.reach_liftGraph_iff` — the lift changes no component
  of the dependency graph, because a block's frontier is reachable from its root in the base.
* `BlockLift.liftBaseCharge_inl` — the base charge is the Diversity charge on an inherited
  production.
* `BlockLift.below_liftGraph_inl`, `BlockLift.below_liftGraph_inr` — the count below an
  inherited production is the base's, and below a lifted one it is what the block's frontier
  exports outside the root rule's component.
* `BlockLift.liftCharge_diversityCharge_pos` — the lifted-block charge at the Diversity charge
  (the node sum) is positive on every production of the lifted skeleton.
* `BlockLift.liftFamilyCharge_diversity` — the Diversity family's charge on the lifted skeleton
  is the base charge as soon as the lifted skeleton's field agrees with the base's off the
  rule's component; `BlockLift.liftFamilyCharge_diversity_inr_eq` — on a lifted production it is
  the inverse frontier product of the lifted skeleton's own export vector.
* `BlockLift.liftGraph_isAdmissibleGrammar_liftFamilyCharge` — for `G` admissible at a charge `γ`
  from `s`, any block set `ℬ` and any cost family `F` holding the skeleton ticket, the lift `G[ℬ]`
  is admissible from `s` at the charge `liftFamilyCharge G ℬ F`.

## Modeling decisions

* **The formula, not the node sum.** `liftBaseCharge` reads the
  frontier multiplicities of the lifted production and the field of `G`; it never reads
  the block's interior. The accumulated charge `liftCharge G ℬ G.diversityCharge` is kept
  beside it, not replaced.
* **Two fields, kept apart.** `liftBaseCharge` is built from `G.diversityExportVector`, the field of
  the skeleton before the lift; the lift's own charge `liftFamilyCharge` re-reads the field on
  the lifted skeleton. `liftFamilyCharge_diversity` says what it takes for the two to coincide
  (the fields agree off the root rule's component), and assumes it rather than proving it.
* **No cut is taken.** `Condensation.charge` reads `G.mult` and excludes the references in the
  rule's component through the filter inside `Condensation.below`, so it is already blind to the
  in-component references; `Condensation.cutGraph` is the carrier of a solve, not of a charge. With
  `component_liftGraph` the exclusion on the lifted skeleton is the base's exclusion.
* **Degrees are reals.** The unfolding-neutral degree is the logarithm of the ratio of the node
  sum (positive on a block of positive charges, `nodeSum_pos`) to the base charge, and is `0` on
  inherited productions, where both readings are the Diversity charge.

## Scope

The lifted skeleton is shown admissible only at the charge of a cost family holding the skeleton
ticket, from an admissible `G` (`BlockLift.liftGraph_isAdmissibleGrammar_liftFamilyCharge`); for a
family without the ticket nothing is claimed, and whether the blocks of the block set are blocks
of derivations of `G` is not read. Nothing here shows the base charge is active on the lifted
skeleton; only positivity of the accumulated charge is proved, and neither
positivity nor a bound of the base charge `liftBaseCharge` on a lifted production is stated
here. The field of the lifted skeleton is not computed:
`liftFamilyCharge_diversity` assumes it agrees with the base's off the rule's component and draws
the consequence. Nothing relates the accumulated charge of a derivation of the lifted skeleton
to that of its unfold, and no solved charge, share or row of either skeleton is touched.

## Tags

grammar, block, lift, charge, frontier, degree, modulation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

/-! ### Node sums of positive charges -/

section NodeSum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The node sum of a positive production function over a fragment with at least one
production node is positive; a block has two, so its node sum is positive. -/
theorem nodeSum_pos {γ : ∀ R : V, G.Production R → ℝ} (hγ : ∀ (R : V) (p : G.Production R), 0 < γ R
    p)
    {R : V} {β : Fragment G R} (hβ : β.order ≠ 0) : 0 < β.nodeSum γ := by
  cases β with
  | hole T => simp at hβ
  | node p ch =>
    rw [Fragment.nodeSum_node]
    exact add_pos_of_pos_of_nonneg (hγ _ p)
      (Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun i _ =>
        nodeSum_nonneg (fun T q => (hγ T q).le) _)

end NodeSum

/-! ### The lift changes no component of the dependency graph -/

section Classes

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- A rule carrying a hole of a fragment is the fragment's root, the fragment being that very
hole, or else it is reachable from the root in the dependency graph: the frontier of a
fragment lies below its root. -/
theorem reach_of_frontierMult : ∀ {R : V} (β : Fragment G R) {S : V},
    β.frontierMult S ≠ 0 → (β.order = 0 ∧ S = R) ∨ Condensation.ReachByStep G R S := by
  intro R β
  induction β with
  | hole T =>
    intro S h
    rw [Fragment.frontierMult_hole] at h
    split_ifs at h with hTS
    · exact Or.inl ⟨Fragment.order_hole T, hTS.symm⟩
    · exact absurd rfl h
  | node p ch ih =>
    intro S h
    refine Or.inr ?_
    rw [Fragment.frontierMult_node] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    have hrefs : Condensation.Refs G _ T := ⟨p, i.pos.ne'⟩
    rcases ih T i hi with ⟨-, rfl⟩ | hreach
    · exact Relation.TransGen.single hrefs
    · exact (Relation.TransGen.single hrefs).trans hreach

/-- Every rule on the frontier of a block is reachable from the block's root. -/
theorem reach_of_frontierMult_of_isBlock {R : V} {β : Fragment G R} (hβ : β.IsBlock) {S : V}
    (h : β.frontierMult S ≠ 0) : Condensation.ReachByStep G R S := by
  rcases reach_of_frontierMult G β h with ⟨h0, -⟩ | hr
  · have h2 : 2 ≤ β.order := hβ
    omega
  · exact hr

end Classes

section Lift

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-- A reference of the base skeleton is a reference of the lifted skeleton. -/
theorem refs_liftGraph_of_refs {R S : V} (h : Condensation.Refs G R S) :
    Condensation.Refs (liftGraph G ℬ) R S := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.inl p, hp⟩

/-- A reference of the lifted skeleton is a path of the base skeleton: an inherited production
references what it referenced, and a lifted production references the frontier of its block,
which lies below the block's root. -/
theorem reach_of_refs_liftGraph {R S : V} (h : Condensation.Refs (liftGraph G ℬ) R S) :
    Condensation.ReachByStep G R S := by
  obtain ⟨e, he⟩ := h
  cases e with
  | inl p => exact Relation.TransGen.single ⟨p, he⟩
  | inr β => exact reach_of_frontierMult_of_isBlock G ((mem_blocksAt G).1 β.2).2 he

/-- **The lift adds no reachability**: lifting a block set inserts shortcuts of paths the base
skeleton already has, so the dependency graphs have the same reachability relation. -/
theorem reach_liftGraph_iff {R S : V} :
    Condensation.ReachByStep (liftGraph G ℬ) R S ↔ Condensation.ReachByStep G R S := by
  constructor
  · intro h
    induction h with
    | single hb => exact reach_of_refs_liftGraph G ℬ hb
    | tail _ hbc ih => exact ih.trans (reach_of_refs_liftGraph G ℬ hbc)
  · intro h
    induction h with
    | single hb => exact Relation.TransGen.single (refs_liftGraph_of_refs G ℬ hb)
    | tail _ hbc ih =>
      exact ih.trans (Relation.TransGen.single (refs_liftGraph_of_refs G ℬ hbc))

/-- **The lift keeps every component**: the component of a rule in the lifted skeleton is its
component in the base skeleton. The stay/exit dichotomy, and with it the set of references a charge
reads, is therefore the base's. -/
theorem component_liftGraph (R : V) :
    Condensation.component (liftGraph G ℬ) R = Condensation.component G R := by
  ext S
  simp only [Condensation.mem_component_iff, reach_liftGraph_iff]

/-! ### The base charge on the lifted skeleton -/

/-- The count below an inherited production is the base's. -/
theorem below_liftGraph_inl (pool : V → ℝ) {R : V} (p : G.Production R) :
    Condensation.below (liftGraph G ℬ) pool R (.inl p) = Condensation.below G pool R p := by
  classical
  unfold Condensation.below
  refine Finset.prod_congr ?_ fun S _ => rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, component_liftGraph]

/-- The count below a lifted production is what the block's frontier exports, the references
inside the root rule's component contributing nothing. -/
theorem below_liftGraph_inr (pool : V → ℝ) {R : V} (β : blocksAt G ℬ R) :
    Condensation.below (liftGraph G ℬ) pool R (.inr β) =
      ∏ S ∈ Finset.univ.filter (fun S => S ∉ Condensation.component G R),
        pool S ^ (β.1).frontierMult S := by
  classical
  unfold Condensation.below
  refine Finset.prod_congr ?_ fun S _ => rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, component_liftGraph]

/-- **The base's export formula on the lifted skeleton, at the fixed field of `G`**: the charge
the Diversity formula puts on the productions of `liftGraph G ℬ` when the export vector it reads
is held at `G.diversityExportVector`, the Diversity field of the unlifted skeleton. -/
noncomputable def liftBaseCharge : (liftGraph G ℬ).ProdFun :=
  Condensation.charge (liftGraph G ℬ) G.diversityExportVector

/-- **On an inherited production the base charge is the base's Diversity charge**: same rule,
same production, same value. -/
@[simp]
theorem liftBaseCharge_inl {R : V} (p : G.Production R) :
    liftBaseCharge G ℬ R (.inl p) = G.diversityCharge R p := by
  rw [G.diversityCharge_eq]
  unfold liftBaseCharge Condensation.charge
  rw [below_liftGraph_inl]

/-- **The lifted-block charge at the Diversity charge is positive**: the Diversity charge on an
inherited production, and a sum of Diversity charges over at least two nodes on a lifted one. -/
theorem liftCharge_diversityCharge_pos (R : V) (p : (liftGraph G ℬ).Production R) :
    0 < liftCharge G ℬ G.diversityCharge R p := by
  cases p with
  | inl q => exact G.diversityCharge_pos R q
  | inr β =>
    rw [liftCharge_inr]
    have hb : (2 : ℕ) ≤ (β.1).order := ((mem_blocksAt G).1 β.2).2
    exact nodeSum_pos (fun T q => G.diversityCharge_pos T q) (by omega)

/-! ### The unfolding-neutral degree -/

/-- **The unfolding-neutral degree** `h_β = ln(Σ_{v ∈ β} γ_D(p_v) / γ̄(p_β))` on a lifted production
`p_β`, `γ_D` the Diversity charge of `G` and `γ̄` the base charge `liftBaseCharge`, and `0` on an
inherited one: the degree at which the base charge reproduces the accumulated charge
`liftCharge G ℬ G.diversityCharge`. JUNK VALUE: `0` where `γ̄(p_β) = 0` or `Σ_{v ∈ β} γ_D(p_v) = 0`.
-/
noncomputable def unfoldingNeutralDegree : (liftGraph G ℬ).ProdFun
  | _, .inl _ => 0
  | R, .inr β =>
      Real.log ((β.1).nodeSum G.diversityCharge / liftBaseCharge G ℬ R (.inr β))

/-- An inherited production carries no unfolding-neutral degree. -/
@[simp]
theorem unfoldingNeutralDegree_inl {R : V} (p : G.Production R) :
    unfoldingNeutralDegree G ℬ R (.inl p) = 0 := rfl

/-- The unfolding-neutral degree of a lifted production. -/
@[simp]
theorem unfoldingNeutralDegree_inr {R : V} (β : blocksAt G ℬ R) :
    unfoldingNeutralDegree G ℬ R (.inr β) =
      Real.log ((β.1).nodeSum G.diversityCharge / liftBaseCharge G ℬ R (.inr β)) := rfl

/-! ### The family's charge on the lifted skeleton -/

/-- **The charge a cost family puts on the lifted skeleton**: the family's own charge, read on
the new skeleton. A structure change yields a new grammar, and the family charges it. -/
noncomputable def liftFamilyCharge (F : CostFamily V) : (liftGraph G ℬ).ProdFun :=
  F.charge (liftGraph G ℬ)

/-- Unfolding the family's charge on the lifted skeleton. -/
theorem liftFamilyCharge_eq (F : CostFamily V) :
    liftFamilyCharge G ℬ F = F.charge (liftGraph G ℬ) := rfl

/-- **The Diversity family's charge on the lifted skeleton is the base charge** at every
production of a rule off whose component the lifted skeleton's field agrees with the base's. The
hypothesis — the lifted skeleton's field agrees with `G`'s off the component — is assumed, not
proved here. -/
theorem liftFamilyCharge_diversity {R : V} (p : (liftGraph G ℬ).Production R)
    (hfield : ∀ S, S ∉ Condensation.component G R →
      (liftGraph G ℬ).diversityExportVector S = G.diversityExportVector S) :
    liftFamilyCharge G ℬ (diversityFamily V) R p = liftBaseCharge G ℬ R p := by
  classical
  rw [liftFamilyCharge_eq, diversityFamily_charge, (liftGraph G ℬ).diversityCharge_eq]
  unfold liftBaseCharge Condensation.charge Condensation.below
  refine congrArg _ (Finset.prod_congr rfl fun S hS => ?_)
  rw [hfield S (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, component_liftGraph]
    using hS)]

/-- **The Diversity charge of a lifted production** is the inverse product, over the rules outside
the component of the block's root rule, of the lifted skeleton's export vector raised to the block's
frontier multiplicity. -/
theorem liftFamilyCharge_diversity_inr_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) {R : V}
    (β : ↥(PricedGrammars.BlockLift.blocksAt G ℬ R)) :
    PricedGrammars.BlockLift.liftFamilyCharge G ℬ (PricedGrammars.diversityFamily
    V) R (Sum.inr β) = (∏ S with S ∉ PricedGrammars.Condensation.component G R,
    (PricedGrammars.BlockLift.liftGraph G ℬ).diversityExportVector S ^ (↑β :
    PricedGrammars.BlockLift.Fragment G R).frontierMult S)⁻¹ := by
  rw [liftFamilyCharge_eq, diversityFamily_charge, (liftGraph G ℬ).diversityCharge_eq]
  exact congrArg Inv.inv (below_liftGraph_inr G ℬ _ β)

/-- **The lift is admissible at a ticketed family's charge.** If `G` is admissible from `s` at some
charge, then for every block set `ℬ` and every cost family `F` holding the skeleton ticket, the
lift `G[ℬ]` is admissible from `s` at the family's charge on it. -/
theorem liftGraph_isAdmissibleGrammar_liftFamilyCharge {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (ℬ : PricedGrammars.BlockLift.BlockSet G)
    (F : PricedGrammars.CostFamily V) (hF : F.HasSkeletonTicket) :
    (PricedGrammars.BlockLift.liftGraph G ℬ).IsAdmissibleGrammar s
    (PricedGrammars.BlockLift.liftFamilyCharge G ℬ F) := by
  obtain ⟨h2, h3⟩ := liftGraph_isPreconditioned_productive G ℬ
    hadm.preconditioned hadm.productive
  rw [liftFamilyCharge_eq]
  exact hF.isAdmissibleGrammar h2 h3

end Lift

end BlockLift

end PricedGrammars
