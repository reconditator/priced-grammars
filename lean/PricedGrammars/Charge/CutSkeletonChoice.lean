/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.Masks

/-!
# The skeleton chosen by the cut flag and the cyclic components as an index type

A pricing can be read on the grammar itself or on its cut skeleton `Condensation.cutGraph G`, in
which every reference leaving a rule's component is deleted, so that each component is priced on its
own. This file names the skeleton chosen by one flag, and the cyclic components of a grammar as an
index type; it proves that the skeleton inherits productivity (also
productivity within any family of productions) and keeps no reference the grammar lacks.

## Main definitions

* `Skeleton.cutIf G cut` — the cut skeleton when `cut` holds, `G` otherwise (the productions of `G`;
  the surcharge field is `0` on the cut and `G`'s otherwise).
* `Skeleton.CycComponent G` — the cyclic components of `G`, as a subtype of
  `Condensation.cycComponents G`.

## Main results

* `Skeleton.cutIf_false` — without the flag the skeleton is `G` itself.
* `Skeleton.cutIf_productive`,
  `Skeleton.productive_cutIf_maskSub` — productive, and productive within a family of
  productions (`Skeleton.MaskProductive`, any family) whenever `G` is.
* `Skeleton.cutIf_mult_le` — its multiplicities are at most those of `G`.
* `Skeleton.exists_pos_le_of_pos` — a positive production function has a positive lower
  bound at most `1`.

## Modeling decisions

* One flag rather than two objects, so that a statement covering both readings is stated once.

## Scope

Only the skeleton and the index type; the pricings read on the skeleton are those of
`Skeleton`.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The skeleton chosen by the cut flag**: the productions of `G`, with the multiplicities of the
cut skeleton `Condensation.cutGraph G` when `cut` holds (every reference leaving a rule's component
deleted) and those of `G` otherwise. The surcharge field is `0` on the cut and `G`'s otherwise. -/
noncomputable def cutIf (cut : Bool) : Skeleton V where
  Production := G.Production
  eFin := G.eFin
  nonempty := fun _ => inferInstance
  mult R p S := cond cut ((Condensation.cutGraph G).mult R p S) (G.mult R p S)
  cost R p := cond cut 0 (G.cost R p)
  cost_nonneg R p := by
    cases cut
    · exact G.cost_nonneg R p
    · exact le_rfl

/-- The skeleton chosen by the cut flag set to `false` is the skeleton itself. -/
lemma cutIf_false : G.cutIf false = G := rfl

/-- **The cyclic components as an index type**: the subtype of `Condensation.cycComponents G`. -/
abbrev CycComponent : Type _ := {C : Finset V // C ∈ Condensation.cycComponents G}

end Skeleton

/-- **A positive lower bound of a positive production function**, at most `1`. -/
theorem exists_pos_le_of_pos {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    {f : G.ProdFun} (hf : ∀ (R : V) (p : G.Production R), (0 : ℝ) < f R p) : ∃ c, (0 : ℝ) < c ∧ c
        ≤ (1 :
    ℝ) ∧ ∀ (R : V) (p : G.Production R), c ≤ f R p := by
  classical
  by_cases hne : (Finset.univ : Finset ((R : V) × G.Production R)).Nonempty
  · have hmin := Finset.exists_min_image Finset.univ
      (fun q : (R : V) × G.Production R => f q.1 q.2) hne
    obtain ⟨q₀, _, hq₀⟩ := hmin
    exact ⟨min (f q₀.1 q₀.2) 1, lt_min (hf _ _) one_pos, min_le_right _ _,
      fun R p => (min_le_left _ _).trans (hq₀ ⟨R, p⟩ (Finset.mem_univ _))⟩
  · exact ⟨1, one_pos, le_rfl, fun R p => absurd ⟨⟨R, p⟩, Finset.mem_univ _⟩ hne⟩

open PricedGrammars.DerivationLaw in
/-- **Productivity within a family on either arm.** For any family of productions `F` (no rule
need keep a production), if every rule of `G` is productive through the productions of `F` only,
so is every rule of the priced skeleton `G.cutIf cut` (the two skeletons having the same
productions): the cut skeleton has the productions of `G` and deletes references only. -/
theorem productive_cutIf_maskSub {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cut : Bool) {F : ∀ R, Finset (G.Production R)}
    (hF : G.MaskProductive F) : (G.cutIf cut).MaskProductive F := by
  intro R
  induction hF R with
  | @step T p hp _ ih =>
    refine .step p hp fun S hS => ih S ?_
    cases cut
    · exact hS
    · by_cases h : S ∈ Condensation.component G T
      · rwa [show (G.cutIf true).mult T p S = G.mult T p S from
          Condensation.cutGraph_mult_of_mem G p h] at hS
      · exact absurd (Condensation.cutGraph_mult_of_not_mem G p h) hS

open MeasureTheory Filter Topology in
open scoped ENNReal Matrix in
/-- The priced skeleton of a productive grammar is productive. -/
theorem cutIf_productive {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cut : Bool) (hG : G.Productive) :
    (G.cutIf cut).Productive := by
  cases cut
  · exact hG
  · exact Condensation.cutGraph_productive G hG

open MeasureTheory in
open scoped ENNReal in
/-- The priced skeleton keeps no reference the grammar lacks. -/
theorem cutIf_mult_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cut : Bool) {R : V} (p : G.Production R) (S : V)
        :
    (G.cutIf cut).mult R p S ≤ G.mult R p S := by
  cases cut
  · exact le_rfl
  · change (Condensation.cutGraph G).mult R p S ≤ G.mult R p S
    by_cases h : S ∈ Condensation.component G R
    · rw [Condensation.cutGraph_mult_of_mem G p h]
    · rw [Condensation.cutGraph_mult_of_not_mem G p h]
      exact Nat.zero_le _

end Skeleton

end PricedGrammars
