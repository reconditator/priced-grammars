/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem

/-!
# The score gauge of an offspring law as a tree total

The tree total `Z_w(R) = Σ_τ Π_{u ∈ τ} w(p_u)` of a coefficient table `w`
(`TreeSystem.treeTotal`) also carries the series an offspring law `L` reads over its finishing
derivations. With `P(p|R)` the row of `L` at a production (`DerivationLaw.ProperLaw.productionLaw`)
and `P(τ)` the product of the rows over the nodes of `τ` (`DerivationLaw.derivMass`), this
module identifies the score sum `Σ_τ P(τ) Π_{u ∈ τ} ζ(p_u)`, its constant-table case
`Σ_τ P(τ) x^{|τ|}` and its unit case `Σ_τ P(τ)` (the finishing mass) with the tree total at the
table `w(p) = P(p|R) · ζ(p)`. Every statement holds on every skeleton,
at every offspring law and every table in `[0, ∞]`; no subcriticality enters.

## Main results

* `TreeSystem.weight_eq_derivFactor` — the weight `P(τ)` of a derivation is the product of the rows
  of `L` over its nodes.
* `TreeSystem.scoreMgf_eq_treeTotal` — the score sum `ScoreTransform.scoreMgf L ζ R` is the tree
  total at the table `w(p) = P(p|R) · ζ(p)`, for every table `ζ` in `[0, ∞]`.
* `TreeSystem.mgf_eq_treeTotal` — the size transform `DerivationLaw.mgf L z R` is the tree
  total at the table `w(p) = P(p|R) · z`, for every `z ∈ [0, ∞]`.
* `TreeSystem.mass_eq_treeTotal` — the finishing mass `DerivationLaw.mass L R` is the tree total
  at the rows of `L`.

## Modeling decisions

* The law is a `DerivationLaw.ProperLaw` (a probability row at every rule); the identities read its
  rows only through `DerivationLaw.ProperLaw.productionLaw`, in `[0, ∞]`, so they hold for every
  such law, subcritical or not.
* Both sides are sums over the complete derivations `G.Derivation R`,
  in `[0, ∞]`: an infinite series is `∞` on both sides, so no finiteness hypothesis is needed.

## Scope

* The statements are identities between series; they say nothing about where these series are
  finite, and no fixed-point or real-arithmetic reading is restated here (those are read off
  the tree system's own results at the table `P(p|R) · ζ(p)`).
* Only offspring laws are covered; for real rows that are merely nonnegative the analogous
  identities are `TreeSystem.tsum_ofReal_prob_eq_treeTotal` and its companions.

## Tags

tree total, score gauge, size transform, finishing mass, offspring law
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The weight of a derivation under an offspring law is the product of its rows over the
nodes. -/
theorem weight_eq_derivFactor (L : ProperLaw G) :
    ∀ {R : V} (τ : G.Derivation R), derivMass L τ = derivFactor (fun R p => L.productionLaw R p) τ
  | R, .node p ch => by
      rw [derivFactor_node]
      exact congrArg (L.productionLaw R p * ·)
        (Finset.prod_congr rfl fun c _ => weight_eq_derivFactor L (ch c.1 c.2))

/-- **The finishing mass is a tree total**: `Σ_τ P(τ)` is the tree total at the rows of `L`. -/
theorem mass_eq_treeTotal (L : ProperLaw G) (R : V) :
    mass L R = treeTotal (fun R p => L.productionLaw R p) R :=
  tsum_congr fun τ => weight_eq_derivFactor L τ

/-- **The score sum is a tree total**: `Σ_τ P(τ) Π_{u ∈ τ} ζ(p_u)` is the tree total at the
table `w(p) = P(p|R) · ζ(p)`. -/
theorem scoreMgf_eq_treeTotal (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    scoreMgf L ζ R = treeTotal (fun T p => L.productionLaw T p * ζ T p) R :=
  tsum_congr fun τ => by rw [derivFactor_mul, weight_eq_derivFactor]

/-- **The size transform is a tree total**: `Σ_τ P(τ) z^{|τ|}` is the tree total at the table
`w(p) = P(p|R) · z`. -/
theorem mgf_eq_treeTotal (L : ProperLaw G) (z : ℝ≥0∞) (R : V) :
    mgf L z R = treeTotal (fun T p => L.productionLaw T p * z) R := by
  rw [← scoreMgf_const, scoreMgf_eq_treeTotal]

end TreeSystem

end PricedGrammars
