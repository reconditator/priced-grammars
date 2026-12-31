/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Classical.NonnegKernel.SingletonHarmonicImage
import PricedGrammars.Countable.InliningDeficitSplit

/-!
# At a one-rule core rule set the subcone is a point or a ray

At a positive charge and a solved charge `x` of a share profile, with priced law `P = P_x` of row
mass one at the core rule set `{o}`, the solved charge at `o` has the form
`x(o) = Γ̄^γ_{P^{{o}}}(o) + (Σ_n F^n)·(M_{o,¬o} h′)(o)`, `F = M^{{o}}(o, o)`, with `h′` in the
harmonic cone of the killed region (`CountableSkeleton.eq_expectedCharge_inlineOnto_add_potential`,
`CountableSkeleton.isHarmonic_restrict_sub_potential_taboo`). The vectors `y` of that form, `h′`
ranging over the whole harmonic cone, are one-dimensional: the excess `y − Γ̄` is homogeneous in
`h′` and the cone is closed under scaling, so the finite such `y` are exactly the point `{Γ̄(o)}` or
exactly the ray `[Γ̄(o), ∞)`, and `x(o)` is one of them.

## Main results

* `CountableSkeleton.mem_setOf_add_potential_firstEntranceKernel_singleton_and_eq_or` — positive
  charge, share profile, solved charge, a block at `o`, row mass one of the priced law at `{o}`:
  `x(o)` is a finite `y` of the form `Γ̄(o) + (Σ_n F^n)·(M_{o,¬o} h)(o)`, `h` harmonic for the
  killed region, and the set of those finite `y` is exactly `{Γ̄(o)}` or exactly `[Γ̄(o), ∞)`.

## Modeling decisions

* **The form of `y`** is the one of
  `CountableSkeleton.eq_expectedCharge_inlineOnto_add_potential` at `V₀ = {o}`:
  `Γ̄` is the expected charge on the inlined grammar of the block law of `P` at the accumulated
  charge; the excess is the potential of the one-rule first-entrance kernel at `M_P • {o}ᶜ.indicator
  h`. The harmonic cone is every `h : V → [0, ∞]` whose restriction to the rules other than `o` is
  harmonic for the mean matrix of `P` restricted there.
* **"A point or a ray."** The statement "the subcone is `{0}` or a ray" is read on the excess
  `y − Γ̄(o)`: a cone in a half-line; shifted by `Γ̄(o)`, the set of finite `y` is the point or the
  ray. Infinite values are left out (a finite solved charge never takes them).

## Scope

* One core rule only; at a larger core rule set the subcone lies in `[0, ∞]^{V₀}` and is not
  described here.
* Which case holds is not decided from the grammar or the law. Every point given by an `h` finite
  outside `{o}` is the value at `o` of a solved charge of some share profile with the same output
  (`CountableSkeleton.exists_isShareProfile_of_isHarmonic_restrict_compl`).
* Row mass one of the priced law at `{o}` is assumed (on a productive skeleton under a charge floor
  it holds at a share profile's least fixed point,
  `CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one`).

## Tags

countable skeleton, core rule set, inlining, solved charge, harmonic cone, ray
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **At a one-rule core rule set the subcone is a point or a ray.** At a positive charge, a share
profile and a solved charge `x` whose priced law has row mass one at `{o}`, `x(o)` is a finite
value `Γ̄(o) + (Σ_n F^n)·(M_{o,¬o} h)(o)` with `h` harmonic for the killed region, and the finite
values of that form, `h` ranging over the harmonic cone, are exactly `{Γ̄(o)}` or exactly
`[Γ̄(o), ∞)`. -/
theorem mem_setOf_add_potential_firstEntranceKernel_singleton_and_eq_or
    {γ : ∀ R, G.Production R → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hsp : G.IsShareProfile sp) (hx : G.IsSolvedCharge γ sp x) (o : V)
    (hne : ∀ R : ({o} : Set V), Nonempty (G.Block {o} R))
    (hrm : ∀ R : ({o} : Set V), G.rowMass (G.pricingOutput γ sp x) {o} R = 1) :
    x o ∈ {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h : V → ℝ≥0∞,
        ((G.meanMatrix (G.pricingOutput γ sp x)).restrict ({o}ᶜ : Set V)).IsHarmonic
          (fun S : ({o}ᶜ : Set V) => h S) ∧
        y = (G.inlineOnto {o} hne).expectedCharge (G.inlineOntoCharge γ {o})
            (fun S blk => G.blockLaw (G.pricingOutput γ sp x) {o} S blk)
            ⟨o, Set.mem_singleton o⟩ +
          ((G.meanMatrix (G.pricingOutput γ sp x)).firstEntranceKernel {o}).potential
            (fun S : ({o} : Set V) => (G.meanMatrix (G.pricingOutput γ sp x) •
              ({o}ᶜ : Set V).indicator h) S) ⟨o, Set.mem_singleton o⟩} ∧
    ({y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h : V → ℝ≥0∞,
        ((G.meanMatrix (G.pricingOutput γ sp x)).restrict ({o}ᶜ : Set V)).IsHarmonic
          (fun S : ({o}ᶜ : Set V) => h S) ∧
        y = (G.inlineOnto {o} hne).expectedCharge (G.inlineOntoCharge γ {o})
            (fun S blk => G.blockLaw (G.pricingOutput γ sp x) {o} S blk)
            ⟨o, Set.mem_singleton o⟩ +
          ((G.meanMatrix (G.pricingOutput γ sp x)).firstEntranceKernel {o}).potential
            (fun S : ({o} : Set V) => (G.meanMatrix (G.pricingOutput γ sp x) •
              ({o}ᶜ : Set V).indicator h) S) ⟨o, Set.mem_singleton o⟩} =
      {(G.inlineOnto {o} hne).expectedCharge (G.inlineOntoCharge γ {o})
            (fun S blk => G.blockLaw (G.pricingOutput γ sp x) {o} S blk)
            ⟨o, Set.mem_singleton o⟩} ∨
    {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h : V → ℝ≥0∞,
        ((G.meanMatrix (G.pricingOutput γ sp x)).restrict ({o}ᶜ : Set V)).IsHarmonic
          (fun S : ({o}ᶜ : Set V) => h S) ∧
        y = (G.inlineOnto {o} hne).expectedCharge (G.inlineOntoCharge γ {o})
            (fun S blk => G.blockLaw (G.pricingOutput γ sp x) {o} S blk)
            ⟨o, Set.mem_singleton o⟩ +
          ((G.meanMatrix (G.pricingOutput γ sp x)).firstEntranceKernel {o}).potential
            (fun S : ({o} : Set V) => (G.meanMatrix (G.pricingOutput γ sp x) •
              ({o}ᶜ : Set V).indicator h) S) ⟨o, Set.mem_singleton o⟩} =
      {y | (G.inlineOnto {o} hne).expectedCharge (G.inlineOntoCharge γ {o})
            (fun S blk => G.blockLaw (G.pricingOutput γ sp x) {o} S blk)
            ⟨o, Set.mem_singleton o⟩ ≤ y ∧ y ≠ ⊤}) := by
  have hform := eq_expectedCharge_inlineOnto_add_potential {o} hγ hsp hx hne hrm
    ⟨o, Set.mem_singleton o⟩
  have hharm := isHarmonic_restrict_sub_potential_taboo {o} hγ hsp.isClosedShareProfile hx
  have hxo : x o ≠ ⊤ := hx.ne_top o
  refine ⟨⟨hxo, _, hharm, hform⟩, ?_⟩
  refine NonnegKernel.setOf_add_potential_firstEntranceKernel_singleton_eq_or _ o ?_
  intro htop
  refine hxo ?_
  rw [hform]
  change _ = ⊤ at htop
  rw [htop, top_add]

end CountableSkeleton

end PricedGrammars

end
