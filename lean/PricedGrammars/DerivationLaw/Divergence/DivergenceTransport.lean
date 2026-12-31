/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence

/-!
# Divergences read through a bijection of derivations

The Kullback–Leibler divergence `KL_s(P ‖ Q) = Σ_τ P(τ)·(ln P(τ) − ln Q(τ))`, the two-law powered
sums `Z^{(α)}(s) = Σ_τ P(τ)^α·Q(τ)^{1−α}` and the Rényi divergences `D_α = ln Z^{(α)}(s)/(α − 1)`
read the two derivation laws only through the probabilities they give each derivation. So a
bijection between the derivations of `s` on one skeleton and those of `s′` on another that carries
the probabilities of `P`, `Q` to those of `P′`, `Q′` leaves every one of them unchanged.

## Main results

* `Skeleton.treeDivergence_eq_of_equiv` — the Kullback–Leibler divergence is transported.
* `Skeleton.twoLawPoweredSum_eq_of_equiv` — every two-law powered sum is transported.
* `Skeleton.renyiDivergence_eq_of_equiv` — every Rényi divergence is transported.
* `Skeleton.treeDivergence_eq_zero_of_prob_eq` — two row assignments that give every derivation from
  `s` the same probability are at zero divergence, in both directions.

## Modeling decisions

* **No condition on the rows.** The statements hold for arbitrary row assignments: only the equality
  of the derivation probabilities, along the bijection or on one skeleton, is used.

## Scope

Transport along a given bijection only; nothing here constructs such a bijection.

## Tags

Kullback–Leibler divergence, Rényi divergence, bijection of derivations, invariance
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}
variable {V' : Type*} [Fintype V'] {G' : Skeleton V'}

/-- **The Kullback–Leibler divergence is read through the derivation probabilities**: a bijection
of derivations matching the probabilities of `P ↔ P′` and `Q ↔ Q′` preserves it. -/
theorem treeDivergence_eq_of_equiv {s : V} {s' : V'} {P Q : G.ProdFun} {P' Q' : G'.ProdFun}
    (e : G.Derivation s ≃ G'.Derivation s')
    (heP : ∀ τ : G.Derivation s, (e τ).prob P' = τ.prob P)
    (heQ : ∀ τ : G.Derivation s, (e τ).prob Q' = τ.prob Q) :
    VisitKL.treeDivergence G' s' P' Q' = VisitKL.treeDivergence G s P Q := by
  rw [treeDivergence_eq_tsum_prob, treeDivergence_eq_tsum_prob, ← e.tsum_eq]
  exact tsum_congr fun τ => by rw [heP τ, heQ τ]

/-- **Every two-law powered sum is read through the derivation probabilities**: a bijection of
derivations matching the probabilities of `P ↔ P′` and `Q ↔ Q′` preserves it. -/
theorem twoLawPoweredSum_eq_of_equiv {s : V} {s' : V'} {P Q : G.ProdFun} {P' Q' : G'.ProdFun}
    (e : G.Derivation s ≃ G'.Derivation s')
    (heP : ∀ τ : G.Derivation s, (e τ).prob P' = τ.prob P)
    (heQ : ∀ τ : G.Derivation s, (e τ).prob Q' = τ.prob Q) (α : ℝ) :
    G'.twoLawPoweredSum P' Q' α s' = G.twoLawPoweredSum P Q α s := by
  rw [twoLawPoweredSum_eq, twoLawPoweredSum_eq, ← e.tsum_eq]
  exact tsum_congr fun τ => by rw [heP τ, heQ τ]

/-- **Every Rényi divergence is read through the derivation probabilities**: a bijection of
derivations matching the probabilities of `P ↔ P′` and `Q ↔ Q′` preserves it. -/
theorem renyiDivergence_eq_of_equiv {s : V} {s' : V'} {P Q : G.ProdFun} {P' Q' : G'.ProdFun}
    (e : G.Derivation s ≃ G'.Derivation s')
    (heP : ∀ τ : G.Derivation s, (e τ).prob P' = τ.prob P)
    (heQ : ∀ τ : G.Derivation s, (e τ).prob Q' = τ.prob Q) (α : ℝ) :
    G'.renyiDivergence P' Q' α s' = G.renyiDivergence P Q α s := by
  rw [renyiDivergence_eq, renyiDivergence_eq, twoLawPoweredSum_eq_of_equiv e heP heQ α]

/-- **Equal derivation probabilities carry zero divergence**, in both directions: if `P` and `Q`
give every derivation from `s` the same probability, the divergence of either from the other
vanishes. -/
theorem treeDivergence_eq_zero_of_prob_eq {P Q : G.ProdFun} {s : V}
    (h : ∀ τ : G.Derivation s, τ.prob Q = τ.prob P) :
    VisitKL.treeDivergence G s Q P = 0 ∧ VisitKL.treeDivergence G s P Q = 0 := by
  constructor
  · rw [treeDivergence_eq_of_equiv (Equiv.refl _) (P := P) (Q := P) (fun τ => h τ)
      (fun _ => rfl)]
    exact VisitKL.treeDivergence_self _ _ _
  · rw [treeDivergence_eq_of_equiv (Equiv.refl _) (P := P) (Q := P) (fun _ => rfl)
      (fun τ => h τ)]
    exact VisitKL.treeDivergence_self _ _ _

end Skeleton

end PricedGrammars
