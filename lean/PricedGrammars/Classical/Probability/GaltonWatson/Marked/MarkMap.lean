/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable

/-!
# The marked branching process read through a mark map

For the marked branching process of `MarkedGaltonWatson.markArrayLaw`, let `f R : P R → P' R` be
measurable maps of the marks and `c'` children counts on the new marks with `c' R (f R x) ≤ c R x`:
a new mark never has a child slot its old mark lacks. Reading every mark of the sample through `f`
and building the tree with `c'` gives the old tree read through `f`, with every node dropped that
lies at or below a lost slot. This module proves that the result is again a marked branching
process: its law is the tree law with children `c'` and mark laws the images `(μ R).map (f R)`.

## Main definitions

* `MarkedGaltonWatson.mapSample` — the sample with every mark read through `f`.
* `MarkedGaltonWatson.mapTree` — a labelled tree read through `f`, a node kept while every slot
  above it is a child slot of the mapped mark under `c'`.

## Main results

* `MarkedGaltonWatson.tree_mapSample` — when `c' R (f R x) ≤ c R x` for every mark, the tree of
  the mapped sample with children `c'` is the tree of the sample read through `mapTree c' f`.
* `MarkedGaltonWatson.tree_mapSample_of_eq`, `MarkedGaltonWatson.isNode_mapSample_iff` — when every
  new mark has exactly the children of its old mark, the trees have the same nodes and the marks
  are relabelled; `MarkedGaltonWatson.isNode_of_isNode_mapSample` — in general the nodes of the
  mapped tree are nodes of the tree.
* `MarkedGaltonWatson.markArrayLaw_map` — with probability mark laws and measurable `f`, the
  mapped sample has the law of the sample under the image mark laws.
* `MarkedGaltonWatson.treeLaw_map` — **the tree law under a mark map**: with measurable children
  counts on both sides, probability mark laws, measurable `f` and `c' R (f R x) ≤ c R x`,
  `treeLaw c' (fun R => (μ R).map (f R)) R₀ = (treeLaw c μ R₀).map (mapTree c' f)`.
* `MarkedGaltonWatson.measurable_mapSample`, `MarkedGaltonWatson.measurable_mapTree` — the two
  maps are measurable.

## Modeling decisions

* The new children counts are bounded by the old ones mark by mark, not equal to them: a map that
  sends some marks to a mark with no children (a mark recording that a node is not followed) is
  covered, and the subtrees below such nodes are dropped.
* Labelled trees carry `none` off the tree; `mapTree` reads only the labels of the tree it is
  given, so it acts on the image of the tree map and needs no sample.

## Scope

* The types are not changed: the map acts on the marks of each type separately.
* Only the law of the labelled tree is identified; the law of the mapped sample off the tree is
  the product of the image mark laws (`MarkedGaltonWatson.markArrayLaw_map`) and nothing more is
  said of it.

## Tags

branching process, marked tree, mark map, pruning
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P P' : V → Type*}

/-- **The sample read through a mark map**: the mark of type `R` at every address replaced by its
image under `f R`. -/
def mapSample (f : ∀ R, P R → P' R) (ω : Sample P) : Sample P' := fun a R => f R (ω a R)

@[simp] theorem mapSample_apply (f : ∀ R, P R → P' R) (ω : Sample P) (a : Address V) (R : V) :
    mapSample f ω a R = f R (ω a R) := rfl

theorem shift_mapSample (f : ∀ R, P R → P' R) (u : Address V) (ω : Sample P) :
    shift u (mapSample f ω) = mapSample f (shift u ω) := rfl

open Classical in
/-- **A labelled tree read through a mark map**: the root keeps its type and carries the image of
its mark; below the root, the subtree at a slot `(S, i)` is kept, read through the map, when `i`
is below the number of `S`-children of the mapped root mark under `c'`, and is dropped otherwise. -/
def mapTree (c' : ∀ R, P' R → V →₀ ℕ) (f : ∀ R, P R → P' R) :
    (Address V → Option (Σ R, P R)) → Address V → Option (Σ R, P' R)
  | t, [] => (t []).map fun y => ⟨y.1, f y.1 y.2⟩
  | t, (S, i) :: u =>
    if (t []).elim False fun y => i < c' y.1 (f y.1 y.2) S then
      mapTree c' f (fun v => t ((S, i) :: v)) u
    else none

variable {c : ∀ R, P R → V →₀ ℕ} {c' : ∀ R, P' R → V →₀ ℕ} {f : ∀ R, P R → P' R}

/-- **The tree of the mapped sample is the tree read through the map**: when no new mark has a
child slot its old mark lacks, the tree of the mapped sample with children `c'` is
`mapTree c' f` of the tree of the sample. -/
theorem tree_mapSample (hle : ∀ R x, c' R (f R x) ≤ c R x) (R₀ : V) (ω : Sample P) :
    tree c' R₀ (mapSample f ω) = mapTree c' f (tree c R₀ ω) := by
  funext u
  induction u generalizing R₀ ω with
  | nil => simp [mapTree]
  | cons x u ih =>
    obtain ⟨S, i⟩ := x
    rw [tree_cons]
    simp only [mapTree, tree_nil, Option.elim, mapSample_apply]
    by_cases h : i < c' R₀ (f R₀ (ω [] R₀)) S
    · simp only [h, ↓reduceIte]
      rw [shift_mapSample, ih]
      congr 1
      funext v
      rw [tree_cons, if_pos (lt_of_lt_of_le h (hle R₀ (ω [] R₀) S))]
    · simp only [h, ↓reduceIte]

/-- **Every node of the mapped sample's tree is a node of the sample's tree**, when no new mark has
a child slot its old mark lacks. -/
theorem isNode_of_isNode_mapSample (hle : ∀ R x, c' R (f R x) ≤ c R x) {R₀ : V} {ω : Sample P}
    {u : Address V} (h : IsNode c' R₀ (mapSample f ω) u) : IsNode c R₀ ω u := by
  induction u generalizing R₀ ω with
  | nil => trivial
  | cons x u ih =>
    obtain ⟨S, i⟩ := x
    obtain ⟨h1, h2⟩ := (isNode_cons _ _ _ _ _).1 h
    exact (isNode_cons _ _ _ _ _).2 ⟨lt_of_lt_of_le h1 (hle R₀ (ω [] R₀) S), ih h2⟩

/-- When every new mark has exactly the children of its old mark, the mapped sample has the same
nodes. -/
theorem isNode_mapSample_iff (heq : ∀ R x, c' R (f R x) = c R x) {R₀ : V} {ω : Sample P}
    {u : Address V} : IsNode c' R₀ (mapSample f ω) u ↔ IsNode c R₀ ω u := by
  induction u generalizing R₀ ω with
  | nil => exact Iff.rfl
  | cons x u ih =>
    obtain ⟨S, i⟩ := x
    rw [isNode_cons, isNode_cons, shift_mapSample, ih, mapSample_apply, heq]

/-- **A mark map that keeps the children relabels the tree**: when every new mark has exactly the
children of its old mark, the tree of the mapped sample is the tree of the sample with every mark
read through the map. -/
theorem tree_mapSample_of_eq (heq : ∀ R x, c' R (f R x) = c R x) (R₀ : V) (ω : Sample P) :
    tree c' R₀ (mapSample f ω) =
      fun u => (tree c R₀ ω u).map fun y => ⟨y.1, f y.1 y.2⟩ := by
  funext u
  by_cases h : IsNode c R₀ ω u
  · rw [tree_of_isNode ((isNode_mapSample_iff heq).2 h), tree_of_isNode h]
    rfl
  · rw [tree_of_not_isNode (fun h' => h ((isNode_mapSample_iff heq).1 h')),
      tree_of_not_isNode h]
    rfl

variable [∀ R, MeasurableSpace (P R)] [∀ R, MeasurableSpace (P' R)]

/-- **The mapped sample is measurable**: `mapSample f` is measurable when every mark map `f R` is.
-/
theorem measurable_mapSample (hf : ∀ R, Measurable (f R)) : Measurable (mapSample (P := P) f) :=
  measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun R =>
    (hf R).comp ((measurable_pi_apply R).comp (measurable_pi_apply a))

/-- **The mapped sample has the law of the sample under the image mark laws.** -/
theorem markArrayLaw_map (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    (hf : ∀ R, Measurable (f R)) :
    (markArrayLaw μ).map (mapSample f) = markArrayLaw fun R => (μ R).map (f R) := by
  have hg : ∀ _ : Address V, Measurable fun x : (∀ R, P R) => fun R => f R (x R) := fun _ =>
    measurable_pi_lambda _ fun R => (hf R).comp (measurable_pi_apply R)
  rw [markArrayLaw, show mapSample f = fun (ω : Sample P) (a : Address V) =>
    (fun x : (∀ R, P R) => fun R => f R (x R)) (ω a) from rfl,
    Measure.infinitePi_map_pi _ hg]
  congr 1
  funext _
  exact Measure.infinitePi_map_pi μ hf

/-- `mapTree c' f` is measurable when the new children counts and the mark maps are. -/
theorem measurable_mapTree (hc' : MeasurableChildren c') (hf : ∀ R, Measurable (f R)) :
    Measurable (mapTree (P := P) c' f) := by
  classical
  refine measurable_pi_lambda _ fun u => ?_
  induction u with
  | nil =>
    have hF : Measurable fun y : (Σ R, P R) => (⟨y.1, f y.1 y.2⟩ : Σ R, P' R) :=
      measurable_sigma fun R => (measurable_sigmaMk R).comp (hf R)
    exact (show Measurable (Option.map fun y : (Σ R, P R) => (⟨y.1, f y.1 y.2⟩ : Σ R, P' R))
      from fun _ hB => hF hB).comp (measurable_pi_apply [])
  | cons x u ih =>
    obtain ⟨S, i⟩ := x
    have hC : MeasurableSet {t : Address V → Option (Σ R, P R) |
        (t []).elim False fun y => i < c' y.1 (f y.1 y.2) S} := by
      have hy : MeasurableSet {y : Σ R, P R | i < c' y.1 (f y.1 y.2) S} :=
        measurable_sigma (f := fun y : Σ R, P R => c' y.1 (f y.1 y.2) S)
          (fun R => (hc' R S).comp (hf R)) MeasurableSet.of_discrete
      have ho : MeasurableSet {o : Option (Σ R, P R) |
          o.elim False fun y => i < c' y.1 (f y.1 y.2) S} := hy
      exact MeasurableSet.preimage ho (measurable_pi_apply [])
    exact Measurable.ite hC (ih.comp (measurable_pi_lambda _ fun v => measurable_pi_apply _))
      measurable_const

/-- **The tree law under a mark map**: when no new mark has a child slot its old mark lacks, the
labelled tree of the marked branching process read through the map is the marked branching process
with children `c'` and the image mark laws. -/
theorem treeLaw_map (hc : MeasurableChildren c) (hc' : MeasurableChildren c')
    (hf : ∀ R, Measurable (f R)) (hle : ∀ R x, c' R (f R x) ≤ c R x) (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (R₀ : V) :
    treeLaw c' (fun R => (μ R).map (f R)) R₀ = (treeLaw c μ R₀).map (mapTree c' f) := by
  rw [treeLaw, treeLaw, ← markArrayLaw_map μ hf,
    Measure.map_map (measurable_tree hc' R₀) (measurable_mapSample hf),
    Measure.map_map (measurable_mapTree hc' hf) (measurable_tree hc R₀)]
  congr 1
  funext ω
  exact tree_mapSample hle R₀ ω

end MarkedGaltonWatson
