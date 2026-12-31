/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Charge.ExportCharge


/-!
# Deleting unreferenced rules moves no surviving component or charge

Two grammars that carry the same productions and multiplicity rows on a set of rules closed
under reference agree, at every rule of that set, on reachability, on the component, on the count
below a production and on its charge at a common export vector.

The step that needs an argument is the component. `component G R` is defined from mutual
reachability in the dependency graph, and reachability is not local: it reads
the whole skeleton. What makes it local here is the closure hypothesis. From a rule
of a reference-closed set `L`, every reference lands back in `L`
(`mem_of_reach_of_reachClosed`), so a path out of `R` never leaves `L`, and the
two skeletons agree on every step such a path can take. Reachability out of `L`'s
rules therefore agrees between the skeletons (`reach_iff_of_reachClosed`), and so
does the component (`component_eq_of_reachClosed`). The count below and the charge read only
the component and the multiplicity row, which are then given.

The hypotheses are a production relabelling on `L` that preserves multiplicities, and
closure of `L` under reference. The relabelling need not be an equivalence of skeletons, and
nothing is assumed about either skeleton outside `L`.

## Main results

* `mem_of_reach_of_reachClosed` — reach from a rule of a reference-closed set
  stays inside it.
* `reach_iff_of_reachClosed`, `component_eq_of_reachClosed` — reachability, and hence
  the component, agree at every rule of the set.
* `below_eq_of_reachClosed`, `charge_eq_of_reachClosed` — the count below a production and
  its charge agree there, at a common export vector.
* `Skeleton.silenceOutside`, `Skeleton.component_silenceOutside`, `Skeleton.charge_silenceOutside`,
  `Skeleton.cutGraph_mult_silenceOutside` — the grammar with the references of every rule outside a
  set deleted agrees with the original on the components, charges and cut-skeleton references of a
  reference-closed set.

## Modeling decisions

* **Two grammars, one rule type.** Both are `Skeleton`s over the same finite rule type;
  a reference-closed `Finset` of rules `L` is the part that survives, with a per-rule
  equivalence of production types on `L` preserving the multiplicity rows.
* **Common export vector.** The count below and the charge are compared at one export vector `pool`
  supplied to both grammars.
* **Silencing.** `Skeleton.silenceOutside` is the canonical second grammar: the references
  of rules outside a set are deleted and their productions become terminal.

## Scope

Pointwise agreement of the component, the count below and the charge at a given export vector, at
every rule of the closed set; no positivity or productivity is assumed, and none is
needed. No solved object is compared here: nothing identifies the base from-zero solve, the base
assignment, or a self-consistent export vector of the pruned grammar with that of the original.
Rules outside the closed set are not described at all.

## Implementation notes

**The statement is over the reals.** What is proved is that the surviving rules'
*numbers* do not move. A claim about the bits of a floating-point computation is
not a statement of this library and is not made here.

**The closure hypothesis is carried on the first skeleton only.** It transfers to
the second through the relabelling (`mult_ne_zero_mem_of_reachClosed`), so the
caller supplies it once.

## Tags

pruning, reference closure, charged base, component, charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reachability out of a reference-closed set -/

omit [DecidableEq V] in
/-- **Reach from a rule of a reference-closed set stays inside it.** Each step of
a path is a reference, and a reference out of `L` lands in `L`. -/
theorem mem_of_reach_of_reachClosed (G : Skeleton V) {L : Finset V}
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) : ∀ {S : V}, ReachByStep G R S → S ∈ L := by
  intro S hS
  induction hS with
  | single hb =>
      obtain ⟨p, hp⟩ := hb
      exact hclosed R hR p _ hp
  | tail hab hbc ih =>
      obtain ⟨p, hp⟩ := hbc
      exact hclosed _ ih p _ hp

omit [DecidableEq V] in
/-- The closure of `L` under reference transfers to the second skeleton through a relabelling of the
productions on `L` that preserves multiplicities. -/
theorem mult_ne_zero_mem_of_reachClosed (G G' : Skeleton V) {L : Finset V}
    (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L) :
    ∀ R ∈ L, ∀ (p : G'.Production R) (S : V), G'.mult R p S ≠ 0 → S ∈ L := by
  intro R hR p S hp
  refine hclosed R hR ((ε R hR).symm p) S ?_
  rw [← hmult R hR ((ε R hR).symm p) S, Equiv.apply_symm_apply]
  exact hp

omit [DecidableEq V] in
/-- One direction of the reachability transfer, stated so that the two skeletons can be exchanged.
Here the rule lies in a set `L` closed under reference in the first skeleton, and the productions on
`L` are relabelled preserving multiplicities. -/
theorem reach_of_reach_of_reachClosed (G G' : Skeleton V) {L : Finset V}
    (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) : ∀ {S : V}, ReachByStep G R S → ReachByStep G' R S := by
  intro S hS
  induction hS with
  | single hb =>
      obtain ⟨p, hp⟩ := hb
      refine Relation.TransGen.single ⟨ε R hR p, ?_⟩
      rw [hmult R hR p]
      exact hp
  | tail hab hbc ih =>
      obtain ⟨p, hp⟩ := hbc
      have hb := mem_of_reach_of_reachClosed G hclosed hR hab
      refine ih.tail ⟨ε _ hb p, ?_⟩
      rw [hmult _ hb p]
      exact hp

omit [DecidableEq V] in
/-- **Reachability agrees at every rule of a reference-closed set.** Neither
skeleton is constrained outside `L`, and neither needs to be: no path out of a rule
of `L` ever leaves `L`. -/
theorem reach_iff_of_reachClosed (G G' : Skeleton V) {L : Finset V}
    (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) {S : V} : ReachByStep G R S ↔ ReachByStep G' R S := by
  have hmult' : ∀ (T : V) (hT : T ∈ L) (p : G'.Production T) (U : V),
      G.mult T ((ε T hT).symm p) U = G'.mult T p U := fun T hT p U => by
    rw [← hmult T hT ((ε T hT).symm p) U, Equiv.apply_symm_apply]
  constructor
  · exact reach_of_reach_of_reachClosed G G' ε hmult hclosed hR
  · exact reach_of_reach_of_reachClosed G' G (fun T hT => (ε T hT).symm) hmult'
      (mult_ne_zero_mem_of_reachClosed G G' ε hmult hclosed) hR

/-- **The component of a surviving rule is unmoved.** Membership of `Condensation.component` is
mutual reachability, and both legs of it transfer: the outward leg because `R` lies in
`L`, the return leg because the far end does too. -/
theorem component_eq_of_reachClosed (G G' : Skeleton V) {L : Finset V}
    (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) : component G R = component G' R := by
  have hclosed' := mult_ne_zero_mem_of_reachClosed G G' ε hmult hclosed
  have hmult' : ∀ (T : V) (hT : T ∈ L) (p : G'.Production T) (U : V),
      G.mult T ((ε T hT).symm p) U = G'.mult T p U := fun T hT p U => by
    rw [← hmult T hT ((ε T hT).symm p) U, Equiv.apply_symm_apply]
  refine Finset.ext fun S => ?_
  rw [mem_component_iff, mem_component_iff]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · have hS := mem_of_reach_of_reachClosed G hclosed hR h1
      exact Or.inr ⟨(reach_iff_of_reachClosed G G' ε hmult hclosed hR).mp h1,
        (reach_iff_of_reachClosed G G' ε hmult hclosed hS).mp h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · have hS := mem_of_reach_of_reachClosed G' hclosed' hR h1
      exact Or.inr ⟨(reach_iff_of_reachClosed G G' ε hmult hclosed hR).mpr h1,
        (reach_iff_of_reachClosed G G' ε hmult hclosed hS).mpr h2⟩

/-! ### The count below and the charge on the survivors -/

/-- **The count below a surviving production is unmoved**, for a production of a rule in a set `L`
closed under reference, on which the two skeletons carry the same productions with the same
multiplicities. The off-component references are the same set, and the multiplicities on it are the
same row. -/
theorem below_eq_of_reachClosed (G G' : Skeleton V) (pool : V → ℝ)
    {L : Finset V} (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) (p : G.Production R) :
    below G' pool R (ε R hR p) = below G pool R p := by
  classical
  rw [below, below, ← component_eq_of_reachClosed G G' ε hmult hclosed hR]
  exact Finset.prod_congr rfl fun S _ => by rw [hmult R hR p S]

/-- **The charge of a surviving production is unmoved.** Here the production is one of a rule in a
set closed under reference in `G`, its productions are relabelled preserving multiplicities, and
both charges are read at the same export vector. -/
theorem charge_eq_of_reachClosed (G G' : Skeleton V) (pool : V → ℝ)
    {L : Finset V} (ε : ∀ R ∈ L, G.Production R ≃ G'.Production R)
    (hmult : ∀ (R : V) (hR : R ∈ L) (p : G.Production R) (S : V),
      G'.mult R (ε R hR p) S = G.mult R p S)
    (hclosed : ∀ R ∈ L, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ L)
    {R : V} (hR : R ∈ L) (p : G.Production R) :
    charge G' pool R (ε R hR p) = charge G pool R p := by
  rw [charge, charge, below_eq_of_reachClosed G G' pool ε hmult hclosed hR p]

end Condensation

/-- **The skeleton silenced outside `D`**: the rules and productions of `G`, the references of
the productions of the rules of `D` kept, and those of every other rule deleted (its productions
become terminal). It is reducible: its productions are those of `G`, definitionally. -/
abbrev Skeleton.silenceOutside {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (D : Finset V) :
    PricedGrammars.Skeleton V where
  Production := G.Production
  eFin := G.eFin
  nonempty := fun _ => inferInstance
  mult T p S := if T ∈ D then G.mult T p S else 0
  cost := G.cost
  cost_nonneg := G.cost_nonneg

/-- Inside `D` the silenced skeleton keeps the references. -/
theorem Skeleton.silenceOutside_mult_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {D : Finset V} {T : V} (hT : T ∈ D)
    (p : G.Production T) (S : V) : (G.silenceOutside D).mult T p S = G.mult T p S := if_pos hT

/-- Outside `D` the silenced skeleton has no references. -/
theorem Skeleton.silenceOutside_mult_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {D : Finset V} {T : V} (hT : T ∉ D)
    (p : G.Production T) (S : V) : (G.silenceOutside D).mult T p S = (0 : ℕ) := if_neg hT

/-- The set stays reference-closed in the silenced skeleton. -/
theorem Skeleton.silenceOutside_reachClosed {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {D : Finset V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D) :
    ∀ T ∈ D, ∀ (p : (G.silenceOutside D).Production T) (S : V),
      (G.silenceOutside D).mult T p S ≠ 0 → S ∈ D := fun T hT p S hp =>
  hD T hT p S (by rwa [silenceOutside_mult_of_mem hT] at hp)

/-- Inside a reference-closed set the silenced skeleton `silenceOutside D` has the components of the
original. -/
theorem Skeleton.component_silenceOutside {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {D : Finset V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ D) {T : V} (hT : T ∈
        D) :
    PricedGrammars.Condensation.component (G.silenceOutside D) T =
    PricedGrammars.Condensation.component G T :=
  (Condensation.component_eq_of_reachClosed G (G.silenceOutside D) (fun R _ => Equiv.refl
      (G.Production R))
    (fun _ hR p S => silenceOutside_mult_of_mem hR p S) hD hT).symm

/-- Inside a reference-closed set `D` the charges of `G.silenceOutside D` and of `G` agree, at any
export vector. -/
theorem Skeleton.charge_silenceOutside {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {D : Finset V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ D) (pool : V → ℝ) {T
        : V}
    (hT : T ∈ D) (p : G.Production T) : PricedGrammars.Condensation.charge
        (G.silenceOutside D)
    pool T p = PricedGrammars.Condensation.charge G pool T p :=
  Condensation.charge_eq_of_reachClosed G (G.silenceOutside D) pool
    (fun R _ => Equiv.refl (G.Production R)) (fun _ hR p S => silenceOutside_mult_of_mem hR p S) hD
        hT p

/-- Inside a reference-closed set the cut skeletons have the same references. -/
theorem Skeleton.cutGraph_mult_silenceOutside {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {D : Finset V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ D) {T : V} (hT : T ∈
        D)
    (p : G.Production T) (S : V) : (PricedGrammars.Condensation.cutGraph (G.silenceOutside
    D)).mult T p S = (PricedGrammars.Condensation.cutGraph G).mult T p S := by
  by_cases hS : S ∈ Condensation.component G T
  · have hS' : S ∈ Condensation.component (G.silenceOutside D) T := by
      rw [component_silenceOutside hD hT]; exact hS
    exact (Condensation.cutGraph_mult_of_mem (G.silenceOutside D) p hS').trans
      ((silenceOutside_mult_of_mem hT p S).trans (Condensation.cutGraph_mult_of_mem G p hS).symm)
  · have hS' : S ∉ Condensation.component (G.silenceOutside D) T := by
      rw [component_silenceOutside hD hT]; exact hS
    exact (Condensation.cutGraph_mult_of_not_mem (G.silenceOutside D) p hS').trans
      (Condensation.cutGraph_mult_of_not_mem G p hS).symm

end PricedGrammars
