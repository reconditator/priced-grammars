/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.StructureChange.BlockLift
public import PricedGrammars.StructureChange.Merge

/-!
# What a coarsening carries on derivations, and what a bisimulation merge carries back

A coarsening `c : Coarsening G' G` relabels every rule and production of a fine grammar `G'` by
a rule and production of a coarse grammar `G`, matching references one for one. This file
collects what that relabelling carries **forward** for every coarsening, and what it carries
**back** when every production map is onto (in particular for a bisimulation merge, whose
production maps are bijections).

Forward, along any coarsening: a reference of a fine production is a reference of its image
production, so reach in the dependency graph, the components of that digraph, and reach from a
start all map forward; the image of a derivation has the same number of production nodes, and
its accumulated charge under a coarse production function is the accumulated charge of the fine
derivation under the pulled-back function; productive rules map to productive rules.

Back, when every production map is onto: every coarse derivation at the image of a fine rule is the
image of a fine derivation over it (derivations lift), so the tree map is onto, and a bijection when
the production maps are bijections; a fine rule whose image is productive is itself productive.

## Main results

* `GrammarCoarsening.Coarsening.mult_vmap_ne_zero`,
  `GrammarCoarsening.Coarsening.exists_mult_ne_zero_of_mult_ne_zero` — references map forward,
  and a reference of an image production comes from a reference of the fine production.
* `GrammarCoarsening.Coarsening.reach_vmap`, `GrammarCoarsening.Coarsening.vmap_mem_component`,
  `GrammarCoarsening.Coarsening.startReach_vmap` — reach, components and reach from a start map
  forward.
* `GrammarCoarsening.Coarsening.nodeCount_forget`,
  `GrammarCoarsening.Coarsening.derivCharge_forget` — the tree map keeps the size of a
  derivation and turns accumulated charge into accumulated pulled-back charge.
* `GrammarCoarsening.Coarsening.exists_relabel_forget_eq`,
  `GrammarCoarsening.Coarsening.forget_surjective`,
  `GrammarCoarsening.Coarsening.forget_bijective` — derivations lift along onto production maps;
  the tree map is onto, and bijective along bijective production maps.
* `GrammarCoarsening.Coarsening.isProductive_iff_isProductive_vmap` — productive rules
  correspond along onto production maps.
* `Merge.forget_bijective`, `Merge.productive_iff`,
  `Merge.isPreconditioned_vmap` — the bisimulation-merge readings: the derivation set is
  preserved rule by rule, productivity transfers in both directions, and reach
  from the start transfers to the image start.

## Modeling decisions

* **Derivations, not strings.** Every statement is about complete derivations of the grammars
  (the inductive `Derivation`), read through the tree map `Coarsening.forget`.
* **Lifting is stated as an existence.** A lifted derivation is only determined up to the choice
  of fine productions over each coarse one; along onto production maps its existence is what the
  surjectivity of the tree map needs, and along bijective ones injectivity (`forget_inj`) makes it
  unique.
* **No charge is read.** The accumulated-charge identity holds for every real production
  function; no positivity or admissibility enters.

## Scope

Surjectivity of the tree map needs every production map to be onto; nothing is claimed along a
coarsening whose image misses a coarse production. That every coarse rule is productive when every
fine rule is needs the rule map to be onto. Reach from the start transfers forward only; its
converse is not claimed.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-! ### References, reach and components map forward -/

/-- **A reference maps forward**: if a fine production references a fine rule, its image
production references the image rule. -/
theorem mult_vmap_ne_zero (c : Coarsening G' G) {R' : V'} (p' : G'.Production R') {S' : V'}
    (h : G'.mult R' p' S' ≠ 0) : G.mult (c.vmap R') (c.emap R' p') (c.vmap S') ≠ 0 := by
  set x := (c.ref R' p').symm ⟨S', ⟨0, Nat.pos_of_ne_zero h⟩⟩ with hx
  have hfst : c.vmap S' = x.1 := by
    have := c.ref_fst R' p' x
    rwa [hx, Equiv.apply_symm_apply] at this
  have hpos : 0 < G.mult (c.vmap R') (c.emap R' p') x.1 := Fin.pos x.2
  rw [hfst]
  exact hpos.ne'

/-- **A reference of an image production comes from a reference of the fine production**: if
the image of a fine production references a coarse rule, the fine production references a fine
rule over it. -/
theorem exists_mult_ne_zero_of_mult_ne_zero (c : Coarsening G' G) {R' : V'} (p' : G'.Production R')
    {S : V} (h : G.mult (c.vmap R') (c.emap R' p') S ≠ 0) :
    ∃ S' : V', c.vmap S' = S ∧ G'.mult R' p' S' ≠ 0 := by
  set y := c.ref R' p' ⟨S, ⟨0, Nat.pos_of_ne_zero h⟩⟩
  exact ⟨y.1, c.ref_fst R' p' _, (Fin.pos y.2).ne'⟩

/-- A reference in the fine dependency graph is a reference between the images. -/
theorem refs_vmap (c : Coarsening G' G) {R' S' : V'} (h : Condensation.Refs G' R' S') :
    Condensation.Refs G (c.vmap R') (c.vmap S') := by
  obtain ⟨p', hp'⟩ := h
  exact ⟨c.emap R' p', c.mult_vmap_ne_zero p' hp'⟩

/-- **Reach maps forward**: reach in the fine dependency graph is reach between the images. -/
theorem reach_vmap (c : Coarsening G' G) {R' S' : V'} (h : Condensation.ReachByStep G' R' S') :
    Condensation.ReachByStep G (c.vmap R') (c.vmap S') :=
  Relation.TransGen.lift c.vmap (fun _ _ hab => c.refs_vmap hab) _ _ h

/-- **Components map forward**: a rule of the component of `R'` has its image in the component of
the image of `R'`. -/
theorem vmap_mem_component [DecidableEq V] [DecidableEq V'] (c : Coarsening G' G) {R' S' : V'}
    (h : S' ∈ Condensation.component G' R') : c.vmap S' ∈ Condensation.component G (c.vmap R') := by
  rcases (Condensation.mem_component_iff G' R' S').mp h with rfl | ⟨h₁, h₂⟩
  · exact (Condensation.mem_component_iff G _ _).mpr (Or.inl rfl)
  · exact (Condensation.mem_component_iff G _ _).mpr (Or.inr ⟨c.reach_vmap h₁, c.reach_vmap h₂⟩)

/-- **Reach from a start maps forward** to reach from the image start. -/
theorem startReach_vmap (c : Coarsening G' G) {s' R' : V'} (h : G'.Reach s' R') :
    G.Reach (c.vmap s') (c.vmap R') := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q _ hm ih =>
    exact CountFlow.UsedReaches.step ih (c.emap _ q) trivial (c.mult_vmap_ne_zero q hm)

/-! ### Size and accumulated charge under the tree map -/

/-- Relabelling a derivation along an equality of rules keeps the number of production nodes. -/
theorem nodeCount_relabel {U S : V} (h : U = S) (t : G.Derivation U) :
    DerivationLaw.nodeCount (relabel h t) = DerivationLaw.nodeCount t := by
  subst h; rfl

/-- Relabelling a derivation along an equality of rules keeps the accumulated charge. -/
theorem derivCharge_relabel (γ : ∀ R : V, G.Production R → ℝ) {U S : V} (h : U = S)
    (t : G.Derivation U) : BlockLift.derivCharge γ (relabel h t) = BlockLift.derivCharge γ t := by
  subst h; rfl

/-- **The tree map keeps the size of a derivation**, node for node. -/
theorem nodeCount_forget (c : Coarsening G' G) :
    ∀ {R' : V'} (t : G'.Derivation R'), DerivationLaw.nodeCount (c.forget R' t) =
      DerivationLaw.nodeCount t := by
  intro R' t
  induction t with
  | @node R₀ p' ch' ih =>
    rw [forget_node, DerivationLaw.nodeCount_node_sum, DerivationLaw.nodeCount_node_sum]
    congr 1
    have e := Fintype.sum_equiv (c.ref R₀ p')
      (fun x => DerivationLaw.nodeCount (relabel (c.ref_fst R₀ p' x)
        (c.forget (c.ref R₀ p' x).1 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2))))
      (fun y => DerivationLaw.nodeCount (ch' y.1 y.2)) fun x => by rw [nodeCount_relabel, ih]
    rw [Fintype.sum_sigma, Fintype.sum_sigma] at e
    exact e

/-- **Accumulated charge under the tree map**: the image of a fine derivation accumulates, under
a coarse production function, what the fine derivation accumulates under its pullback. -/
theorem derivCharge_forget (c : Coarsening G' G) (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ {R' : V'} (t : G'.Derivation R'), BlockLift.derivCharge γ (c.forget R' t) =
      BlockLift.derivCharge (c.pullProdFun γ) t := by
  intro R' t
  induction t with
  | @node R₀ p' ch' ih =>
    rw [forget_node, BlockLift.derivCharge_node, BlockLift.derivCharge_node, pullProdFun_apply]
    congr 1
    have e := Fintype.sum_equiv (c.ref R₀ p')
      (fun x => BlockLift.derivCharge γ (relabel (c.ref_fst R₀ p' x)
        (c.forget (c.ref R₀ p' x).1 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2))))
      (fun y => BlockLift.derivCharge (c.pullProdFun γ) (ch' y.1 y.2))
      fun x => by rw [derivCharge_relabel, ih]
    rw [Fintype.sum_sigma, Fintype.sum_sigma] at e
    exact e

/-! ### Lifting derivations -/

/-- **Derivations lift along onto production maps**: every coarse derivation at a rule is, up to
relabelling along `c.vmap R' = R`, the image of a fine derivation at `R'`. -/
theorem exists_relabel_forget_eq (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) :
    ∀ {R : V} (t : G.Derivation R) (R' : V') (h : c.vmap R' = R),
      ∃ t' : G'.Derivation R', relabel h (c.forget R' t') = t := by
  intro R t
  induction t with
  | @node R₀ p ch ih =>
    intro R' h
    subst h
    obtain ⟨p', rfl⟩ := hsurj R' p
    have hfst : ∀ y : Σ S' : V', Fin (G'.mult R' p' S'),
        c.vmap y.1 = ((c.ref R' p').symm y).1 := fun y => by
      have := c.ref_fst R' p' ((c.ref R' p').symm y)
      rwa [Equiv.apply_symm_apply] at this
    choose ch' hch' using fun (S' : V') (i : Fin (G'.mult R' p' S')) =>
      ih ((c.ref R' p').symm ⟨S', i⟩).1 ((c.ref R' p').symm ⟨S', i⟩).2 S' (hfst ⟨S', i⟩)
    refine ⟨.node p' ch', ?_⟩
    rw [relabel_rfl, forget_node]
    congr 1
    funext S i
    have key : ∀ (x : Σ T : V, Fin (G.mult (c.vmap R') (c.emap R' p') T))
        (_ : x = ⟨S, i⟩) (h : c.vmap (c.ref R' p' ⟨S, i⟩).1 = x.1),
        relabel h (c.forget _ (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)) =
          ch x.1 x.2 →
        relabel (c.ref_fst R' p' ⟨S, i⟩)
            (c.forget _ (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)) = ch S i := by
      rintro x rfl h e
      exact e
    exact key _ (Equiv.symm_apply_apply _ _) _ (hch' _ _)

/-- **The tree map is onto** along onto production maps. -/
theorem forget_surjective (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (R' : V') :
    Function.Surjective (c.forget R') := fun t => by
  obtain ⟨t', ht'⟩ := c.exists_relabel_forget_eq hsurj t R' rfl
  exact ⟨t', by rwa [relabel_rfl] at ht'⟩

/-- **The tree map is a bijection** along bijective production maps: the derivation set of every
fine rule is that of its image. -/
theorem forget_bijective (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (R' : V') :
    Function.Bijective (c.forget R') :=
  ⟨fun a b h => c.forget_inj (fun R'' => (hbij R'').1) a b h,
    c.forget_surjective (fun R'' => (hbij R'').2) R'⟩

/-! ### Productive rules -/

/-- **Productive rules map to productive rules**, along every coarsening. -/
theorem isProductive_vmap (c : Coarsening G' G) {R' : V'} (h : G'.IsProductive R') :
    G.IsProductive (c.vmap R') := by
  obtain ⟨t⟩ := (G'.nonempty_derivation_iff R').mpr h
  exact (G.nonempty_derivation_iff _).mp ⟨c.forget R' t⟩

/-- **A fine rule is productive exactly when its image is**, along onto production maps. -/
theorem isProductive_iff_isProductive_vmap (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (R' : V') :
    G'.IsProductive R' ↔ G.IsProductive (c.vmap R') := by
  refine ⟨c.isProductive_vmap, fun h => ?_⟩
  obtain ⟨t⟩ := (G.nonempty_derivation_iff _).mpr h
  obtain ⟨t', -⟩ := c.forget_surjective hsurj R' t
  exact (G'.nonempty_derivation_iff R').mp ⟨t'⟩

end Coarsening

end GrammarCoarsening

/-! ### The bisimulation-merge readings -/

namespace Merge

open GrammarCoarsening

variable {V U : Type*} [Fintype V] [Fintype U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A bisimulation merge preserves the derivation set**, rule by rule: the tree map at every
fine rule is a bijection onto the derivations of its image. -/
theorem forget_bijective (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V) :
    Function.Bijective (μ.forget R) :=
  μ.toCoarsening.forget_bijective hbis R

/-- **Productivity transfers across a bisimulation merge**, in both directions. -/
theorem productive_iff (μ : Merge G s H) (hbis : μ.IsBisimulation) :
    G.Productive ↔ H.Productive := by
  refine ⟨fun h A => ?_, fun h R => ?_⟩
  · obtain ⟨R, rfl⟩ := μ.vmap_surjective A
    exact μ.isProductive_vmap (h R)
  · exact (μ.isProductive_iff_isProductive_vmap (fun R' => (hbis R').2) R).mpr (h _)

/-- **Reach from the start transfers to the image start**: a merge of a grammar preconditioned
at its start is preconditioned at the image of the start. -/
theorem isPreconditioned_vmap (μ : Merge G s H) (h : G.IsPreconditioned s) :
    H.IsPreconditioned (μ.vmap s) := fun A => by
  obtain ⟨R, rfl⟩ := μ.vmap_surjective A
  exact μ.startReach_vmap (h R)

end Merge

end PricedGrammars
