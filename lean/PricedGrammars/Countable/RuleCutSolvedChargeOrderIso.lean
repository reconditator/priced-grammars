/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence

/-!
# The order isomorphism of solved charges across the rule cut, under bounds tending to one

On a countable skeleton at a positive charge `γ` and unnormalised shares `m`, a kept set `A(R)` at
every rule cuts the productions outside it (`CountableSkeleton.keptShares`). Suppose that EVERY
solved charge `x` of the grammar carries one bound `θ` of `1/(1 − c_x)` that dies along references
(`IsUpperCutOutputBound`), and EVERY solved charge `y` of the cut grammar one bound `θ'` of
`1 + c_y` that dies along references (`IsLowerCutOutputBound`), with `θ` and `θ'` finite at every
rule and tending to one along the rules. Then pairing a solved charge with the one of the other
grammar that agrees with it at infinity is an order isomorphism between the two sets of solved
charges.

## Main definitions

* `CountableSkeleton.keptSharesSolvedChargeOrderIso` — the pairing by agreement at infinity, as an
  order isomorphism from the solved charges of the grammar onto those of the cut grammar.

## Main results

* `CountableSkeleton.agreeAtInfinity_keptSharesSolvedChargeOrderIso` — a solved charge and its
  image agree at infinity.
* `CountableSkeleton.le_keptSharesSolvedChargeOrderIso` — a solved charge is at most its image.
* `CountableSkeleton.agreeAtInfinity_keptSharesSolvedChargeOrderIso_symm` — a solved charge of the
  cut grammar and its preimage agree at infinity.

## Modeling decisions

* **Uniform bounds.** The bounds `θ`, `θ'` are the same for every solved charge of their grammar;
  the cut productions' outputs are read at each solved charge, as in
  `PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence`. The isomorphism is built from the
  existence-and-uniqueness theorems of that module and its order-reflecting pairing.
* **The sets of solved charges** are subtypes `{x // IsSolvedCharge γ m x}` with the pointwise
  order.

## Scope

* The bounds are hypotheses, read at every solved charge of each grammar; nothing here derives them
  from the charge and the shares. At a charge that need not be positive such an order isomorphism
  still exists (`PricedGrammars.Countable.RuleCutOrderIsoEveryCharge`).
* No hypothesis on a share scale, a floor or a finite set of productions is made; the positive
  charge and the unnormalised shares are assumed.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The solved charges of a grammar and of its rule cut, paired**: at a positive charge and
unnormalised shares, when every solved charge of the grammar carries the upper cut-output bound
`θ` and every solved charge of the cut grammar the lower cut-output bound `θ'`, both finite and
tending to one along the rules, the map sending a solved charge of the grammar to the solved charge
of the cut grammar that agrees with it at infinity is an order isomorphism. -/
def keptSharesSolvedChargeOrderIso (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {θ θ' : V → ℝ≥0∞} (hθt : ∀ R, θ R ≠ ⊤)
    (hθ't : ∀ R, θ' R ≠ ⊤) (hθ : Tendsto θ cofinite (𝓝 1)) (hθ' : Tendsto θ' cofinite (𝓝 1))
    (hup : ∀ x, G.IsSolvedCharge γ m x → G.IsUpperCutOutputBound γ m A x θ)
    (hlo : ∀ y, G.IsSolvedCharge γ (G.keptShares m A) y → G.IsLowerCutOutputBound γ m A y θ') :
    {x // G.IsSolvedCharge γ m x} ≃o {y // G.IsSolvedCharge γ (G.keptShares m A) y} :=
  have F := fun (x : {x // G.IsSolvedCharge γ m x}) =>
    existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound hγ hm x.2 hθt (hup x.1 x.2) hθ
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun x => ⟨(F x).choose, (F x).choose_spec.1.1⟩)
      (fun x x' => (le_iff_le_of_agreeAtInfinity_keptShares hγ hm x.2 x'.2
        (F x).choose_spec.1.1 (F x').choose_spec.1.1 (F x).choose_spec.1.2.1.symm
        (F x').choose_spec.1.2.1.symm).symm))
    (by
      rintro ⟨y, hy⟩
      obtain ⟨x, ⟨hx, hxy, -, -⟩, -⟩ :=
        existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound hγ hm hy hθ't
          (hlo y hy) hθ'
      exact ⟨⟨x, hx⟩, Subtype.ext ((F ⟨x, hx⟩).choose_spec.2 y hy hxy.symm).symm⟩)

variable {A : ∀ R, Set (G.Production R)} {θ θ' : V → ℝ≥0∞}

/-- **A solved charge and its image agree at infinity** under `keptSharesSolvedChargeOrderIso`. Here
`γ` is a positive charge and `m` unnormalised shares; `θ` is an upper cut-output bound at every
solved charge of the grammar, `θ'` is a lower one at every solved charge of the cut grammar, and
both are finite and tend to one along the rules. -/
theorem agreeAtInfinity_keptSharesSolvedChargeOrderIso (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hθt : ∀ R, θ R ≠ ⊤) (hθ't : ∀ R, θ' R ≠ ⊤)
    (hθ : Tendsto θ cofinite (𝓝 1)) (hθ' : Tendsto θ' cofinite (𝓝 1))
    (hup : ∀ x, G.IsSolvedCharge γ m x → G.IsUpperCutOutputBound γ m A x θ)
    (hlo : ∀ y, G.IsSolvedCharge γ (G.keptShares m A) y → G.IsLowerCutOutputBound γ m A y θ')
    (x : {x // G.IsSolvedCharge γ m x}) :
    AgreeAtInfinity (keptSharesSolvedChargeOrderIso hγ hm hθt hθ't hθ hθ' hup hlo x).1 x.1 :=
  (existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound hγ hm x.2 hθt
    (hup x.1 x.2) hθ).choose_spec.1.2.1

/-- **A solved charge is at most its image** under `keptSharesSolvedChargeOrderIso`: cutting
productions never lowers the solved charge. Here `γ` is a positive charge and `m` unnormalised
shares; `θ` is an upper cut-output bound at every solved charge of the grammar, `θ'` is a lower one
at every solved charge of the cut grammar, and both are finite and tend to one along the rules. -/
theorem le_keptSharesSolvedChargeOrderIso (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hθt : ∀ R, θ R ≠ ⊤) (hθ't : ∀ R, θ' R ≠ ⊤)
    (hθ : Tendsto θ cofinite (𝓝 1)) (hθ' : Tendsto θ' cofinite (𝓝 1))
    (hup : ∀ x, G.IsSolvedCharge γ m x → G.IsUpperCutOutputBound γ m A x θ)
    (hlo : ∀ y, G.IsSolvedCharge γ (G.keptShares m A) y → G.IsLowerCutOutputBound γ m A y θ')
    (x : {x // G.IsSolvedCharge γ m x}) :
    x.1 ≤ (keptSharesSolvedChargeOrderIso hγ hm hθt hθ't hθ hθ' hup hlo x).1 :=
  (existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound hγ hm x.2 hθt
    (hup x.1 x.2) hθ).choose_spec.1.2.2.1

/-- **A solved charge of the cut grammar and its preimage agree at infinity** under
`keptSharesSolvedChargeOrderIso`. Here `γ` is a positive charge and `m` unnormalised shares; `θ` is
an upper cut-output bound at every solved charge of the grammar, `θ'` is a lower one at every solved
charge of the cut grammar, and both are finite and tend to one along the rules. -/
theorem agreeAtInfinity_keptSharesSolvedChargeOrderIso_symm (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hθt : ∀ R, θ R ≠ ⊤) (hθ't : ∀ R, θ' R ≠ ⊤)
    (hθ : Tendsto θ cofinite (𝓝 1)) (hθ' : Tendsto θ' cofinite (𝓝 1))
    (hup : ∀ x, G.IsSolvedCharge γ m x → G.IsUpperCutOutputBound γ m A x θ)
    (hlo : ∀ y, G.IsSolvedCharge γ (G.keptShares m A) y → G.IsLowerCutOutputBound γ m A y θ')
    (y : {y // G.IsSolvedCharge γ (G.keptShares m A) y}) :
    AgreeAtInfinity ((keptSharesSolvedChargeOrderIso hγ hm hθt hθ't hθ hθ' hup hlo).symm y).1
      y.1 := by
  have h := agreeAtInfinity_keptSharesSolvedChargeOrderIso hγ hm hθt hθ't hθ hθ' hup hlo
    ((keptSharesSolvedChargeOrderIso hγ hm hθt hθ't hθ hθ' hup hlo).symm y)
  rw [OrderIso.apply_symm_apply] at h
  exact h.symm

end CountableSkeleton

end PricedGrammars
