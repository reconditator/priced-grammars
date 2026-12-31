/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.CharP.IntermediateField
public import PricedGrammars.Pricing.SolvedChargeParityCone
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.SolvedChargeAlgebraic

/-!
# Embeddings of the solved-charge field when one rule lies on every cycle of a component

At a positive rational charge and positive rational unnormalised shares on a productive skeleton,
let `C` be a set of rules containing `R₀` with no cycle among `C ∖ {R₀}`, and `E` a subfield of
`ℝ` containing the solved charges, with `L` a subfield containing the solved charge at every
rule off `C`. Every ring homomorphism `σ : E → ℂ` that is the identity on `L` is real at the
solved charge of every rule of `C`.

## Main results

* `PricedGrammars.Skeleton.chargedLfp_mul_sum_eq` — the pricing equation of the solved charge.
* `PricedGrammars.Skeleton.im_embedding_chargedLfp_eq_zero` — the statement above.

## Modeling decisions

* `E` and `L` are `IntermediateField ℚ ℝ`; `σ` is a `ℚ`-algebra homomorphism `E →ₐ[ℚ] ℂ`.
* The data are rational as `∀ R p, ∃ q : ℚ, γ R p = q`.

## Scope

* The cone argument is `im_eq_zero_of_component_solution`; this module only transports the pricing
  equation through `σ`. The tower of fields over several components is not here.

## Tags

solved charge, embedding, conjugates, component
-/

@[expose] public section

open scoped ComplexConjugate

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

omit [DecidableEq V] in
/-- **The pricing equation of the solved charge**: `Γ̄(R) · ∑ₚ m_p / γ_p(Γ̄) = n_R`. Here `G` is
productive, `γ` a positive charge and `m` unnormalised shares. -/
theorem chargedLfp_mul_sum_eq (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) :
    G.chargedLfp γ m R * ∑ p : G.Production R,
      m R p * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ = G.n R := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hpos : ∀ R, ∃ p, 0 < m R p := fun R ↦ by
    obtain ⟨p⟩ : Nonempty (G.Production R) := by
      rw [← Fintype.card_pos_iff]; exact Nat.pos_of_ne_zero (G.n_ne_zero R)
    exact ⟨p, hm R p⟩
  have hs := (sum_shares_mul_inv_prodCharge_pos hγ (fun R p ↦ (hm R p).le) hpos hfix R).ne'
  rw [eq_div_sum_of_isNonnegFixedPoint hfix R, div_mul_cancel₀ _ hs]


omit [DecidableEq V] in
theorem chargedLfp_pos (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) : 0 < G.chargedLfp γ m R := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  refine (hfix.1 R).lt_of_ne fun h ↦ ?_
  have := chargedLfp_mul_sum_eq hG hγ hm R
  rw [← h, zero_mul] at this
  exact G.n_ne_zero R (by exact_mod_cast this.symm)

omit [DecidableEq V] in
/-- **Embeddings are real on a component whose cycles pass through one rule.** On a productive
skeleton at a positive rational charge and positive rational unnormalised shares, let `C` contain
`R₀` with no cycle among `C ∖ {R₀}`; let `E` and `L` be subfields of `ℝ`, `E` containing every
solved charge and `L` the solved charge at every rule off `C`. A `ℚ`-algebra homomorphism
`σ : E → ℂ` that is the identity on `L` takes every solved charge on `C` to a real number. -/
theorem im_embedding_chargedLfp_eq_zero (hG : G.Productive)
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {C : Finset V} {R₀ : V}
    (hR₀ : R₀ ∈ C) (hacyc : ∀ S, ¬ Relation.TransGen (OffRule G C R₀) S S)
    (E L : IntermediateField ℚ ℝ) (hE : ∀ S, G.chargedLfp γ m S ∈ E)
    (hL : ∀ S ∉ C, G.chargedLfp γ m S ∈ L) (σ : E →ₐ[ℚ] ℂ)
    (hσ : ∀ y : E, (y : ℝ) ∈ L → σ y = (y : ℝ)) :
    ∀ S ∈ C, (σ ⟨G.chargedLfp γ m S, hE S⟩).im = 0 := by
  classical
  choose cγ hcγ using hγq
  choose cm hcm using hmq
  set g : V → E := fun T ↦ ⟨G.chargedLfp γ m T, hE T⟩ with hg
  have hEq : ∀ S, g S * ∑ p : G.Production S, (cm S p : E) *
      ((cγ S p : E) + ∑ T, (G.mult S p T : E) * g T)⁻¹ = (G.n S : E) := by
    intro S
    apply Subtype.ext
    have := chargedLfp_mul_sum_eq hG hγ hm S
    simp only [Skeleton.prodCharge] at this
    simp only [hcγ, hcm] at this
    have hcoe : ∀ T, ((g T : E) : ℝ) = G.chargedLfp γ m T := fun _ ↦ rfl
    push_cast
    simp only [hcoe]
    exact_mod_cast this
  have hx : IsComponentSolution G γ m C (fun T ↦ σ (g T)) := by
    refine ⟨fun T hT ↦ ⟨G.chargedLfp γ m T, chargedLfp_pos hG hγ hm T, ?_⟩, fun S hS ↦ ?_⟩
    · exact hσ (g T) (hL T hT)
    · have := congrArg σ (hEq S)
      simp only [map_mul, map_sum, map_add, map_inv₀, map_natCast, map_ratCast] at this
      simpa [cprodCharge, hcγ, hcm] using this
  exact fun S hS ↦ im_eq_zero_of_component_solution hγ hm hR₀ hacyc hx S hS

end Skeleton

end PricedGrammars
