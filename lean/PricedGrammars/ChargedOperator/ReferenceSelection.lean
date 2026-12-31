/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PricedGrammars.Skeleton.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Reference selections and the rule matrix of the `κ`-fence

The rule form of the `κ`-fence reads a grammar through **pure per-production reference
selections** `σ` — a choice, for each production, of one of its references — and the
matrices

    `E_σ[R,S] = #{p ∈ out(R) : σ(p) = S}/n_R`

that count the productions of `R` that `σ` sends to the rule `S`. This file builds those
objects: the selection matrix, its strictly positive perturbation, the predicate of a pure
selection, the repair of an arbitrary selection into a pure one, and the transport of selections
along a bijection of the productions.

## Main definitions

* `ReferenceSelection.selSet`, `ReferenceSelection.selMatrix`, `ReferenceSelection.IsSel` — the
  selection matrix `E_σ` and the pure per-production reference selections.
* `ReferenceSelection.selPert` — the selection matrix pushed strictly inside the positive orthant,
  `E_σ + ε` with `ε > 0`.

## Main results

* `exists_isSel_ge` — every selection is dominated entrywise, in its selection matrix, by a pure
  one.
* `exists_isSel` — a pure selection exists on every skeleton with a nonempty rule type.
* `isSel_transport_iff` — selections carried along a bijection of the
  productions that preserves the referenced sets.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` over a finite rule type; a selection `σ` picks,
  for each production, one of its references, and `ReferenceSelection.selMatrix` counts the
  productions of a rule that `σ` sends to each rule, over the out-degree. A production
  whose selected reference is not one of its own references is counted
  nowhere.
* **Skeleton only.** The selection matrix is a function of the skeleton: it reads no cost,
  charge, share or law.

## Scope

Objects and their elementary facts only. No bound of a mean matrix's spectral radius by the
selection matrices, no identification with the equal-share reference matrix, and no statement
about the spectral radius of `E_σ` is proved here.

## Tags

fence, reference selection, selection matrix, spectral radius
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace ReferenceSelection

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.Skeleton
open PricedGrammars.Skeleton PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The selection matrix -/

/-- The productions of `R` that the selection `σ` sends to the rule `S`.
A production whose selected reference is not one of its own
references is counted nowhere. -/
def selSet (G : Skeleton V) (σ : (R : V) → G.Production R → V) (R S : V) :
    Finset (G.Production R) :=
  Finset.univ.filter fun p => σ R p = S ∧ G.mult R p S ≠ 0

/-- **`E_σ[R,S] = #{p ∈ out(R) : σ(p) = S}/n_R`** — the rule matrix:
the number of productions of `R` that the selection `σ` sends to `S`, over the
out-degree. -/
noncomputable def selMatrix (G : Skeleton V) (σ : (R : V) → G.Production R → V) :
    Matrix V V ℝ :=
  Matrix.of fun R S => ((selSet G σ R S).card : ℝ) / (G.n R : ℝ)

/-- **A pure per-production reference selection**: `σ R p` is a
reference of `p` whenever `p` has one. -/
def IsSel (G : Skeleton V) (σ : (R : V) → G.Production R → V) : Prop :=
  ∀ (R : V) (p : G.Production R), (∃ S, G.mult R p S ≠ 0) → G.mult R p (σ R p) ≠ 0

section Selection

variable {G : Skeleton V} {σ : (R : V) → G.Production R → V}

/-- The entries of the selection matrix. -/
@[simp] lemma selMatrix_apply (R S : V) :
    selMatrix G σ R S = ((selSet G σ R S).card : ℝ) / (G.n R : ℝ) := rfl

/-- Membership in a selection's production set, unfolded. -/
lemma mem_selSet {R S : V} {p : G.Production R} :
    p ∈ selSet G σ R S ↔ σ R p = S ∧ G.mult R p S ≠ 0 := by
  rw [selSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ p, h⟩⟩

end Selection

/-! ### Repairing a selection -/

/-- **Repairing a selection.** Every selection is dominated entrywise by a pure
one: where `σ` already picks a reference of the production it is kept,
and elsewhere it is replaced by one (or by anything, if the production has
none). -/
theorem exists_isSel_ge (G : Skeleton V) (σ : (R : V) → G.Production R → V) :
    ∃ τ : (R : V) → G.Production R → V, IsSel G τ ∧
      ∀ R S, selMatrix G σ R S ≤ selMatrix G τ R S := by
  classical
  have key : ∀ (R : V) (p : G.Production R), ∃ T : V,
      (G.mult R p (σ R p) ≠ 0 → T = σ R p) ∧
      ((∃ S, G.mult R p S ≠ 0) → G.mult R p T ≠ 0) := by
    intro R p
    by_cases hgood : G.mult R p (σ R p) ≠ 0
    · exact ⟨σ R p, fun _ => rfl, fun _ => hgood⟩
    · by_cases hex : ∃ S, G.mult R p S ≠ 0
      · obtain ⟨S, hS⟩ := hex
        exact ⟨S, fun h => absurd h hgood, fun _ => hS⟩
      · exact ⟨σ R p, fun h => absurd h hgood, fun h => absurd h hex⟩
  choose τ hkeep hsel using key
  refine ⟨τ, fun R p h => hsel R p h, fun R S => ?_⟩
  have hsub : selSet G σ R S ⊆ selSet G τ R S := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_selSet.mp hp
    have hgood : G.mult R p (σ R p) ≠ 0 := by
      rw [h1]; exact h2
    exact mem_selSet.mpr ⟨(hkeep R p hgood).trans h1, h2⟩
  have hnpos : (0 : ℝ) < (G.n R : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Fintype.card_ne_zero : G.n R ≠ 0)
  simp only [selMatrix_apply]
  refine div_le_div_of_nonneg_right ?_ hnpos.le
  exact_mod_cast Finset.card_le_card hsub

/-! ### The perturbed selection matrix -/

/-- The selection matrix pushed strictly inside the positive orthant: every entry raised by
`ε`, so that at `ε > 0` a Perron vector is available. -/
noncomputable def selPert (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    (ε : ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => selMatrix G σ R S + ε

/-- The entries of the perturbed selection matrix. -/
@[simp] lemma selPert_apply (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    (ε : ℝ) (R S : V) : selPert G σ ε R S = selMatrix G σ R S + ε := rfl

/-! ### A pure selection exists -/

omit [DecidableEq V] in
/-- A pure selection exists on every skeleton with a nonempty rule type. -/
theorem exists_isSel [Nonempty V] (G : Skeleton V) :
    ∃ σ : (R : V) → G.Production R → V, IsSel G σ := by
  classical
  obtain ⟨τ, hτ, _⟩ := exists_isSel_ge G fun _ _ => Classical.arbitrary V
  exact ⟨τ, hτ⟩

/-! ### Selections carried along a bijection of the productions -/

section Transport

variable {V : Type*} [Fintype V] {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production
    R)

/-- **Selections carried along `e`.** When `e` preserves the referenced sets, a selection of `G`
read through `e⁻¹` is a selection of `G'` exactly when it is one of `G`. -/
theorem isSel_transport_iff
    (hmult : ∀ R (p : G.Production R) S, G.mult R p S ≠ 0 ↔ G'.mult R (e R p) S ≠ 0)
    (σ : (R : V) → G.Production R → V) :
    ReferenceSelection.IsSel G' (fun R p' => σ R ((e R).symm p')) ↔ ReferenceSelection.IsSel G σ
        := by
  constructor
  · intro h R p hex
    obtain ⟨S, h1⟩ := hex
    have h' := h R (e R p) ⟨S, (hmult R p S).mp h1⟩
    simp only [Equiv.symm_apply_apply] at h'
    exact (hmult R p _).mpr h'
  · intro h R p' hex
    obtain ⟨p, rfl⟩ := (e R).surjective p'
    obtain ⟨S, h1⟩ := hex
    simp only [Equiv.symm_apply_apply]
    have h' := h R p ⟨S, (hmult R p S).mpr h1⟩
    exact (hmult R p _).mp h'

end Transport

end ReferenceSelection

end PricedGrammars
