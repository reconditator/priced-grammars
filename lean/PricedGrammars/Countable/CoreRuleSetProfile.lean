/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet

/-!
# The reduced profile and a core rule's share scale

At a charge `γ`, shares `m` and a vector `x`, the pricing output `P = P_x` gives every block at
`R ∈ V₀` its block law `P^{V₀}(blk|R)`. With the production charge of a block
`γ_x(blk) = Γ(blk) + Σ_S c_blk(S)·x(S)` (the production charge of the block as a production of
the grammar inlined onto `V₀`, at its charge the accumulated charge), the *reduced profile* is
`sp_{V₀}(blk) = P^{V₀}(blk|R)·γ_x(blk)/x(R)`, shares on the inlined grammar; its row
total at `R` is the *core rule's share scale* `ms^{V₀}_R`, and `1 − ms^{V₀}_R` its *deficit*.

## Main definitions

* `CountableSkeleton.reducedProfile` — `sp_{V₀}` at `(γ, m, x)`.
* `CountableSkeleton.coreShareScale`, `CountableSkeleton.coreShareScaleDeficit` — `ms^{V₀}_R` and
  `1 − ms^{V₀}_R`.

## Main results

* `CountableSkeleton.reducedProfile_eq_inlineOnto`, `CountableSkeleton.coreShareScale_eq_shareScale`
  — read on the grammar inlined onto `V₀` (wherever it exists), the production charge of a block
  is that grammar's, and the core rule's share scale is its share scale.
* `CountableSkeleton.reducedProfile_eq_lawFamily` — at a solved charge `x` whose priced law has row
  mass one at every core rule, the reduced profile is the family of the inlined law at `x`
  restricted to `V₀`.
* `CountableSkeleton.coreShareScale_add_coreShareScaleDeficit` — `ms^{V₀}_R + (1 − ms^{V₀}_R) = 1`
  where `ms^{V₀}_R ≤ 1`.

## Modeling decisions

* **At any vector.** The objects are defined at every `x` and all shares `m`; the setting of a
  charge floor, a share profile and `x` the least fixed point is a special case, so that the same
  objects are read at any finite positive fixed point.
* **Over blocks, without the inlined grammar.** The objects are defined over `G.Block V₀ R` and
  need no block at every core rule; on `G.inlineOnto V₀ hne` the production charge of a block is
  its `prodCharge` at the charge `inlineOntoCharge`, and the share scale its `shareScale`
  (`reducedProfile_eq_inlineOnto`, `coreShareScale_eq_shareScale`).
* **Division in `[0, ∞]`.** The reduced profile divides by `x(R)`; it is the intended quotient where
  `0 < x(R) < ∞`. At `x(R) = ⊤` every value is `0`; at `x(R) = 0` a nonzero numerator gives `⊤` and
  a zero numerator `0` (`ENNReal` division).
* **Not the phantoms' share.** `coreShareScaleDeficit` is distinct from
  `CountableSkeleton.phantomShare` (the phantoms' share) read on the inlined grammar.
* **The deficit as a truncated complement.** `coreShareScaleDeficit` is `1 − ms^{V₀}_R` in `[0, ∞]`;
  it is the complement only where `ms^{V₀}_R ≤ 1`, which is a hypothesis of the lemma that says so.

## Scope

Nothing is proved here about the reduced profile beyond its identification with the family of a law:
not that it is unnormalised shares, not that `x` restricted to `V₀` is a fixed point of the reduced
pricing, and not that the share scale is at most one. The root-choice law's unfinished mass is
`CountableSkeleton.unfinishedMass` at the rows of the root-choice law, with no new name.

## Tags

countable skeleton, core rule set, reduced profile, share scale, deficit, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The reduced profile** `sp_{V₀}(blk) = P^{V₀}(blk|R)·γ_x(blk)/x(R)` at a charge `γ`, shares `m`
and a vector `x`, with `γ_x(blk) = Γ(blk) + Σ_S c_blk(S)·x(S)`: the block law of the pricing output
`P_x`, times the production charge of the block, over `x(R)`. The quotient is in `[0, ∞]`: at
`x(R) = ⊤` it is `0`, at `x(R) = 0` it is `⊤` on blocks with a nonzero numerator and `0` on the
others. -/
def reducedProfile (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (V₀ : Set V) : ∀ R : V₀, G.Block V₀ R → ℝ≥0∞ :=
  fun R blk => G.blockLaw (G.pricingOutput γ m x) V₀ R blk *
    ((G.inlineOntoCharge γ V₀ R blk : ℝ≥0∞) + ∑' S, (G.blockMult V₀ blk S : ℝ≥0∞) * x S) / x R

/-- **The core rule's share scale** `ms^{V₀}_R = Σ_blk sp_{V₀}(blk)`: the row total of the reduced
profile at `R ∈ V₀` (with the reduced profile's convention at `x(R) ∈ {0, ⊤}`). -/
def coreShareScale (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (V₀ : Set V) (R : V₀) : ℝ≥0∞ :=
  ∑' blk : G.Block V₀ R, G.reducedProfile γ m x V₀ R blk

/-- **The deficit of a core rule's share scale** `1 − ms^{V₀}_R` (truncated at `0`). It is not the
phantoms' share `CountableSkeleton.phantomShare` of the inlined grammar, which totals the
shares of the productions priced at `⊤` (phantoms): at a vector finite on `V₀` no block is priced
at `⊤`, while this deficit is one minus the row total of the reduced profile. -/
def coreShareScaleDeficit (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (V₀ : Set V) (R : V₀) : ℝ≥0∞ :=
  1 - G.coreShareScale γ m x V₀ R

variable {G}

/-- **The production charge of a block on the inlined grammar**:
`γ_x(blk) = Γ(blk) + Σ_S c_blk(S)·x(S)`. -/
theorem inlineOnto_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) (blk : G.Block V₀ R) :
    (G.inlineOnto V₀ hne).prodCharge (G.inlineOntoCharge γ V₀) (fun S => x S) blk =
      (G.inlineOntoCharge γ V₀ R blk : ℝ≥0∞) + ∑' S, (G.blockMult V₀ blk S : ℝ≥0∞) * x S := by
  rw [prodCharge_eq_tsum]
  congr 1
  refine tsum_subtype_eq_of_support_subset (s := V₀)
    (f := fun S => (G.blockMult V₀ blk S : ℝ≥0∞) * x S) fun S hS => ?_
  by_contra hV
  exact hS (by beta_reduce; rw [blockMult_apply_of_notMem V₀ hV, Nat.cast_zero, zero_mul])

/-- **The reduced profile read on the inlined grammar.** -/
theorem reducedProfile_eq_inlineOnto (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) (blk : G.Block V₀ R) :
    G.reducedProfile γ m x V₀ R blk = G.blockLaw (G.pricingOutput γ m x) V₀ R blk *
      (G.inlineOnto V₀ hne).prodCharge (G.inlineOntoCharge γ V₀) (fun S => x S) blk / x R := by
  rw [inlineOnto_prodCharge]
  rfl

/-- **The core rule's share scale is the share scale on the inlined grammar.** -/
theorem coreShareScale_eq_shareScale (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) :
    G.coreShareScale γ m x V₀ R =
      (G.inlineOnto V₀ hne).shareScale (G.reducedProfile γ m x V₀) R :=
  rfl

/-- **The reduced profile is the family of the inlined law**: at a solved charge `x` at shares `m`
whose priced law has row mass one at every core rule, the reduced profile is the family of the
inlined law of the priced law at `x` restricted to `V₀`. -/
theorem reducedProfile_eq_lawFamily {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass h.pricedLaw.rows V₀ R = 1) :
    G.reducedProfile γ m x V₀ = (G.inlineOnto V₀ hne).lawFamily (G.inlineOntoCharge γ V₀)
      (G.inlinedLaw h.pricedLaw V₀ hne hrm) (fun S => x S) := by
  funext R blk
  rw [reducedProfile_eq_inlineOnto γ m x V₀ hne]
  rfl

/-- **A core rule's share scale and its deficit add to one** where the share scale is at most
one. -/
theorem coreShareScale_add_coreShareScaleDeficit {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {V₀ : Set V} {R : V₀}
    (h : G.coreShareScale γ m x V₀ R ≤ 1) :
    G.coreShareScale γ m x V₀ R + G.coreShareScaleDeficit γ m x V₀ R = 1 :=
  add_tsub_cancel_of_le h

end CountableSkeleton

end PricedGrammars

end
