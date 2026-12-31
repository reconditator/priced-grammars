/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Classical.NonnegKernel.HarmonicExtensionFromComplement
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.StopEscapeSplit

/-!
# Every vector of the core rule set's subcone is the solved charge of a profile

At a positive charge and a solved charge `x` of a share profile whose output `P` has row mass one on
a finite core rule set `V₀`, the restriction `x|_{V₀}` is `Γ̄^γ_{P^{V₀}}` plus the first-entrance
potential of `M_{V₀,¬V₀}h′`, with `h′` harmonic for the mean matrix of `P` restricted to the rules
outside `V₀` (`CountableSkeleton.eq_expectedCharge_inlineOnto_add_potential`). Here the converse:
for every such `h`, finite outside `V₀`, whose vector is finite on `V₀`, some share profile has a
solved charge with the same output `P` and with that vector on `V₀`. The function `h` extends to a
harmonic function `𝔥` of the whole mean matrix (`NonnegKernel.extendHarmonic`), and the profile is
the family of `P` at `Γ̄^γ_P + 𝔥`.

## Main results

* `CountableSkeleton.exists_isShareProfile_of_isHarmonic_restrict_compl` — the converse.

## Modeling decisions

* The profile is `CountableSkeleton.lawFamily` of the priced law at `Γ̄^γ_P + 𝔥`, a point of the
  widened chart's fibre over `P`.

## Scope

* The function `h` is finite outside `V₀`, as the harmonic functions of the fibre are, and `V₀` is
  finite. Under a charge floor the solved charge of a profile is its least fixed point
  (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`); no floor is assumed here.

## Tags

countable skeleton, core rule set, solved charge, harmonic function, share profile, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **Every vector of the core rule set's subcone arises from a share profile.** At a positive
charge, a share profile and a solved charge `x` whose output `P` has row mass one on the finite
core rule set `V₀`, let `h` be finite outside `V₀` and harmonic for the mean matrix of `P`
restricted to the rules outside `V₀`, with the first-entrance potential of `M_P(1_{¬V₀}h)` finite
on `V₀`. Some share profile has a solved charge `x'` with output `P` and
`x'(R) = Γ̄^γ_{P^{V₀}}(R) + potential (M^{V₀}) (M_P(1_{¬V₀}h))(R)` at every `R ∈ V₀`. -/
theorem exists_isShareProfile_of_isHarmonic_restrict_compl (V₀ : Set V) [Finite V₀]
    (hγ : G.IsPositiveCharge γ) (hsp : G.IsShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ sp x) V₀ R = 1) {h : V → ℝ≥0∞}
    (hh : ((G.meanMatrix (G.pricingOutput γ sp x)).restrict V₀ᶜ).IsHarmonic
      fun S : (V₀ᶜ : Set V) => h S)
    (hfin : ∀ S ∉ V₀, h S ≠ ⊤)
    (hy : ∀ R : V₀, ((G.meanMatrix (G.pricingOutput γ sp x)).firstEntranceKernel V₀).potential
      (fun S : V₀ => (G.meanMatrix (G.pricingOutput γ sp x) • V₀ᶜ.indicator h) S) R ≠ ⊤) :
    ∃ (sp' : ∀ R, G.Production R → ℝ≥0∞) (x' : V → ℝ≥0∞), G.IsShareProfile sp' ∧
      G.IsSolvedCharge γ sp' x' ∧ G.pricingOutput γ sp' x' = G.pricingOutput γ sp x ∧
      ∀ R : V₀, x' R = (G.inlineOnto V₀ hne).expectedCharge (G.inlineOntoCharge γ V₀)
          (fun S blk => G.blockLaw (G.pricingOutput γ sp x) V₀ S blk) R +
        ((G.meanMatrix (G.pricingOutput γ sp x)).firstEntranceKernel V₀).potential
          (fun S : V₀ => (G.meanMatrix (G.pricingOutput γ sp x) • V₀ᶜ.indicator h) S) R := by
  have hrows : hx.pricedLaw.rows = G.pricingOutput γ sp x := hx.pricedLaw_rows
  have hQ : hx.pricedLaw ∈ G.lawsOfFiniteExpectedCharge γ :=
    ⟨hx.isPositiveLaw_pricedLaw hsp.1, by
      rw [hrows]; exact hx.hasFiniteExpectedCharge_pricingOutput fun R => (hsp.2 R).le⟩
  set M := G.meanMatrix (G.pricingOutput γ sp x)
  have hexc : M • x ≤ x := fun R => by
    have h2 := chargePerNode_add_meanMatrix_smul_pricingOutput (m := sp) hγ hx.ne_top R
    rw [hsp.2 R, one_mul] at h2
    exact le_of_le_of_eq le_add_self h2
  set 𝔥 := M.extendHarmonic V₀ h
  have hharm : (G.meanMatrix hx.pricedLaw.rows).IsHarmonic 𝔥 := by
    rw [hrows]; exact NonnegKernel.isHarmonic_extendHarmonic M V₀ hh
  have h𝔥 : ∀ R, 𝔥 R ≠ ⊤ := NonnegKernel.extendHarmonic_ne_top M V₀.toFinite hexc
    (fun R => (hx.pos R).ne') hx.ne_top hfin hy
  obtain ⟨hsolved, -, hout, -⟩ := isSolvedCharge_lawFamily_expectedCharge_add hγ hQ.2 hharm h𝔥
  refine ⟨_, _, isShareProfile_lawFamily_expectedCharge_add hγ hQ hharm h𝔥, hsolved,
    hout.trans hrows, fun R => ?_⟩
  have hd := expectedCharge_inlineOnto V₀ hne γ hx.pricedLaw (by rwa [hrows]) R
  rw [Pi.add_apply, ← hd, hrows]
  exact congrArg (_ + ·) (NonnegKernel.extendHarmonic_apply_mem M V₀ h R)

end CountableSkeleton

end PricedGrammars
