/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MaskShares

/-!
# Mask pricings read from a start rule

A *mask pricing from `s`* — the pricing output of an admissible mask read from the start rule
`s` — is a proper subcritical law `P` on the skeleton `G` for which some mask `A` (a kept set:
nonempty at every rule) whose restriction `G_A` passes the gate from `s` (every
rule reachable from `s` in `G_A` is productive in `G_A`), a positive charge `γ` and shares `m'` on
the survivors in the full-production-count convention (positive, summing to `n_R`) make the row
of `P` at every rule reachable from `s` in `G_A` the pricing output `Skeleton.maskLaw γ A m'`:
the pricing output of `G_A` at the inherited charge and the shares `(k_R/n_R)·m'`, at the least
fixed point of its charged operator, extended by zero off `A`. Its rows at the other rules are
any that keep `P` proper and subcritical.

## Main definitions

* `Skeleton.IsMaskPricingFrom G s P` — `P` is a mask pricing from `s`.

## Main results

* `Skeleton.isMaskPricingFrom_iff` — the predicate is, by definition, the existence statement
  written out (kept set, gate, positive charge, mask shares, proper, subcritical, rows on the
  reach equal to `Skeleton.maskLaw`).
* `Skeleton.IsMaskPricingFrom.of_maskLaw` — the introduction rule from the unpacked hypotheses.

## Modeling decisions

* **Clause by clause.** "a mask `A`" is a kept set `A : G.KeptSet` (the family bundled with
  `G.IsKeptSet`, on which the masked grammar `G.maskSub A` is formed); "`G_A` passes the gate
  from `s`" is
  `∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R`; "a positive charge `γ`" is
  `G.IsPositiveCharge γ`, a charge on `G` whose restriction to the survivors is the inherited
  charge `Skeleton.maskCharge`; "shares `m'` on `A` under the full-production-count convention,
  positive" is `G.IsMaskShare A m'` (positive on every survivor, summing to `n_R` at every
  rule); "proper subcritical law" is `G.IsProperLaw P ∧ G.IsSubcriticalLaw P`;
  "every rule reachable from `s` in `G_A`" is membership in `(G.maskSub A).reachSet s`; "the
  pricing output of `G_A` at the inherited charge and the shares `(k_R/n_R)·m'`, at the least
  fixed point of its charged operator, extended by zero off `A`" is `G.maskLaw γ A m'`, defined as
  that (`Skeleton.maskSubShares` is `(k_R/n_R)·m'`, `Skeleton.maskChargedLfp` the from-zero
  solve of `G_A`).
* **Order of the clauses.** The body is the proposition taken as the hypothesis of
  `Skeleton.isProperLaw_of_maskPricingRows` and `Skeleton.isSubcriticalLaw_of_maskPricingRows`,
  so it unfolds to that hypothesis by `Iff.rfl`.
* **The other rules.** No clause constrains the rows of `P` off the reach of `s` in `G_A` beyond
  the properness and subcriticality of the whole of `P`.

## Scope

A definition and its unfoldings only. Nothing here proves that a mask pricing exists for a given
mask, that `Skeleton.maskLaw` is itself proper or subcritical, or anything about the laws it
defines. The skeleton is finite.

## Tags

mask, kept set, gate, pricing output, mask shares
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A mask pricing from `s`** (the pricing output of an admissible mask read from `s`): a
proper subcritical law `P` on `G` for which some kept set `A` whose restriction `G_A` passes the
gate from `s`, a positive charge `γ` and positive mask shares `m'` (summing to `n_R`) make the
row of `P` at every rule reachable from `s` in `G_A` the mask's pricing output
`G.maskLaw γ A m'`, extended by zero off `A`. -/
def IsMaskPricingFrom (s : V) (P : G.ProdFun) : Prop :=
  ∃ A : G.KeptSet,
    (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
    ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
    ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
      G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
      ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p

variable {G}

/-- Unfolding a mask pricing from `s`: the predicate written out. -/
theorem isMaskPricingFrom_iff {s : V} {P : G.ProdFun} :
    G.IsMaskPricingFrom s P ↔
      ∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p :=
  Iff.rfl

/-- **Introducing a mask pricing from `s`** from a kept set passing the gate, a positive charge,
mask shares, and a proper subcritical law agreeing with the mask's pricing output on the reach. -/
theorem IsMaskPricingFrom.of_maskLaw {s : V} {P : G.ProdFun} {A : G.KeptSet}
    {γ : G.ProdFun} {m' : ∀ R, (G.maskSub A).Production R → ℝ}
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsMaskShare A m') (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) :
    G.IsMaskPricingFrom s P :=
  ⟨A, hgate, γ, hγ, m', hm, hPp, hPsub, hPA⟩

end Skeleton

end PricedGrammars
