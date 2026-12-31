/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket

/-!
# Data families

A cost family is a *data family* when it charges every production of every skeleton by one
function of that production's own content: its surcharge `cost` and its number of references
`∑ S, mult R p S`. A production keeps its value under every change of structure that keeps its
content, because nothing else enters its charge. This file names that property and shows that
the step charge `1 + cost` is data. That the Diversity charge is not is
`UniformCostFamily.not_isDataFamily_diversity` of
`PricedGrammars.Diversity.DiversityFrozenWitnesses`.

## Main definitions

* `CostFamily.IsDataWith` — a cost family on one type of rules charges every production of every
  skeleton by the given function `φ` of its surcharge and reference count.
* `UniformCostFamily.IsDataFamily` — a cost family on every type of rules is data: one `φ` serves
  every type of rules and every skeleton.

## Main results

* `UniformCostFamily.isDataFamily_iff` — the unfolded form: some `φ : ℝ → ℕ → ℝ` with
  `(𝓕.family V).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)` for every finite type of rules
  `V` with decidable equality, every skeleton `H` on `V`, every rule `R` and production `p`.
* `UniformCostFamily.IsDataFamily.charge_eq_of_content_eq` — under a data family, two productions
  (on any two skeletons, over any two types of rules in the universe) with equal surcharge and
  equal reference count carry equal charges.
* `stepFamily_isDataWith` — the step family is data on every type of rules, with
  `φ c k = 1 + c`.

## Modeling decisions

* The content of a production is its surcharge (the real `H.cost R p`, the reading of its tokens)
  and its reference count (the natural number `∑ S, H.mult R p S`). Tokens are not modelled beyond
  the surcharge, so "one function of the production's own content" is a function `ℝ → ℕ → ℝ`.
* `UniformCostFamily.IsDataFamily` asks for ONE `φ` across all types of rules of the universe, so
  that a change of structure that also changes the type of rules (adding a rule, adding a start)
  carries the charge. `CostFamily.IsDataWith` is the per-type form with `φ` fixed; it is exactly
  the hypothesis quantified over one type of rules.
* No positivity of `φ` is part of the definition: whether a data family is a legitimate family on a
  skeleton (positive on its active productions) is a separate question.

## Scope

* The step charge is shown data as a `CostFamily` on each type of rules (`stepFamily`); no uniform
  step family is defined here.
* Nothing here concerns pricing beyond the charge: no solved charge, expected charge, share vector
  or law is read.
-/

@[expose] public section

namespace PricedGrammars

namespace CostFamily

variable {V : Type*} [Fintype V]

/-- A cost family on one type of rules is **data with `φ`** when on every skeleton it charges every
production by `φ` of the production's surcharge and its number of references. -/
def IsDataWith (F : CostFamily V) (φ : ℝ → ℕ → ℝ) : Prop :=
  ∀ (H : Skeleton V) (R : V) (p : H.Production R),
    F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)

end CostFamily

/-- **The step charge is data**: the step family charges every production by `1 + cost`, a function
of its surcharge alone. -/
theorem stepFamily_isDataWith (V : Type*) [Fintype V] :
    (stepFamily V).IsDataWith fun c _ => 1 + c :=
  fun _ _ _ => rfl

namespace UniformCostFamily

universe u

/-- A cost family on every type of rules is a **data family** when one function `φ` of a
production's surcharge and reference count gives its charge on every skeleton over every type of
rules. -/
def IsDataFamily (𝓕 : UniformCostFamily.{u}) : Prop :=
  ∃ φ : ℝ → ℕ → ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V], (𝓕.family V).IsDataWith φ

/-- A data family unfolded: one `φ` with the charge of every production of every skeleton, over
every type of rules, equal to `φ` of its surcharge and its reference count. -/
theorem isDataFamily_iff (𝓕 : UniformCostFamily.{u}) :
    𝓕.IsDataFamily ↔ ∃ φ : ℝ → ℕ → ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (H : Skeleton V) (R : V) (p : H.Production R),
        (𝓕.family V).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S) :=
  Iff.rfl

/-- **A data family keeps the charge of a production with the same content**: two productions,
on any two skeletons over any two types of rules, with equal surcharge and equal reference count
are charged alike. -/
theorem IsDataFamily.charge_eq_of_content_eq {𝓕 : UniformCostFamily.{u}} (h𝓕 : 𝓕.IsDataFamily)
    {V : Type u} [Fintype V] [DecidableEq V] {V' : Type u} [Fintype V'] [DecidableEq V']
    (H : Skeleton V) (H' : Skeleton V') {R : V} {R' : V'} (p : H.Production R)
    (p' : H'.Production R') (hc : H.cost R p = H'.cost R' p')
    (hk : ∑ S, H.mult R p S = ∑ S, H'.mult R' p' S) :
    (𝓕.family V).charge H R p = (𝓕.family V').charge H' R' p' := by
  obtain ⟨φ, hφ⟩ := h𝓕
  rw [hφ V H R p, hφ V' H' R' p', hc, hk]

end UniformCostFamily

end PricedGrammars
