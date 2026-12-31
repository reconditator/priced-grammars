/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionPowLimit

/-!
# Local extinction at the empty set: the limit-count functional is the product limit

For a marked branching process, the event that the empty set of types is met at finitely many
generations is the whole sample space. Hence the local limit-count functional at the empty set,
`F_s = 𝟙_{LE_∅} · limsup_n s^{|Z_n|}`, is the upper limit of the products of the constant `s` over
the generations, on every sample: the two functionals agree pathwise, with no hypothesis on the
process.

## Main results

* `MarkedGaltonWatson.locallyExtinct_empty` — local extinction at `∅` is the sure event.
* `MarkedGaltonWatson.localExtinctionPowLimit_empty` — `localExtinctionPowLimit c ∅ s` is
  `prodGenerationLimit c (fun _ => s)`, pathwise.

## Modeling decisions

* Both functionals are the declared ones (`MarkedGaltonWatson.localExtinctionPowLimit`,
  `MarkedGaltonWatson.prodGenerationLimit`); the equality is of functions of the type and the
  sample.

## Scope

* Only the empty set; at a nonempty set `localExtinctionPowLimit` is `0` off local extinction, by
  its definition.

## Tags

branching process, local extinction, multiplicative functional, limit count
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*}

/-- **Local extinction at the empty set is sure**: no node has its type in `∅`. -/
theorem locallyExtinct_empty (c : ∀ R, P R → V →₀ ℕ) (R : V) :
    LocallyExtinct c (∅ : Set V) R = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨0, fun _ _ _ _ => Set.notMem_empty _⟩

/-- **At the empty set the limit-count functional is the product limit**: `F_s` at `A = ∅` is
`limsup_n s^{|Z_n|}` on every sample. -/
theorem localExtinctionPowLimit_empty (c : ∀ R, P R → V →₀ ℕ) (s : ℝ≥0∞) :
    localExtinctionPowLimit c (∅ : Set V) s = prodGenerationLimit c (fun _ => s) := by
  funext R ω
  rw [localExtinctionPowLimit, locallyExtinct_empty, Set.indicator_univ]

end MarkedGaltonWatson
