/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.StopEscapeSplit

/-!
# Exactness on a core rule set that reaches every rule

At a solved charge `x` of a share profile, the harmonic part `𝔥` is harmonic for the mean matrix of
the priced law, and that law is strictly positive (every share is positive and the solved charge
through every production finite), so a zero of `𝔥` at a rule is a zero at every rule it reaches in
the skeleton. At a positive charge, on a finite core rule set `V₀` at which the priced law has row
mass one, the core rules' share scales are all one iff `𝔥` vanishes on `V₀`; so when every rule is
reached from some rule of `V₀`, the core rules' share scales are all one iff `𝔥` vanishes at every
rule. Under an irreducible mean matrix of a strictly positive law every rule reaches every rule
(`CountableSkeleton.reach_of_isIrreducible`), and at a share profile the priced law is strictly
positive (`CountableSkeleton.IsSolvedCharge.isPositiveLaw_pricedLaw`).

## Main results

* `CountableSkeleton.reflTransGen_meanMatrix_pricingOutput_iff_reach` — share profile, solved
  charge: reach through the nonzero entries of the priced law's mean matrix is reach in the
  skeleton.
* `CountableSkeleton.harmonicPart_eq_zero_of_reach_of_eq_zero` — share profile, solved charge at
  any charge: if `𝔥(R) = 0` and `R` reaches `T` in the skeleton, then `𝔥(T) = 0`.
* `CountableSkeleton.coreShareScale_eq_one_iff_harmonicPart_eq_zero_of_reach` — finite `V₀`,
  share profile, positive charge, solved charge, a block at each core rule, row mass one on `V₀`,
  every rule reached from some rule of `V₀`: `ms^{V₀} ≡ 1` iff `𝔥 ≡ 0`.

## Modeling decisions

* **Reach is the skeleton's** (`CountableSkeleton.Reach`, through every production); at a share
  profile and a solved charge it is reach through the priced law's mean matrix
  (`CountableSkeleton.reflTransGen_meanMatrix_pricingOutput_iff_reach`).
* **Row mass one on `V₀` is a hypothesis**, as in
  `CountableSkeleton.coreShareScale_eq_one_iff_harmonicPart_eq_zero`;
on a productive skeleton under a charge floor it holds at a share profile's least fixed point
  (`CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one`).

## Scope

The reach hypothesis cannot be dropped: on the skeleton of
`PricedGrammars.CountableSkeleton.ReducibleCoreShareScaleWitness` the core rule `o` reaches
only itself (`CountableSkeleton.ReducibleCoreShareScaleWitness.reach_zero_iff`), so the
hypothesis fails at `{o}`
(`CountableSkeleton.ReducibleCoreShareScaleWitness.not_forall_reach_core`); there the share
scale is one at `o` while the harmonic part is not zero
(`CountableSkeleton.ReducibleCoreShareScaleWitness.reducible_coreShareScale_witness`). Without
it, what holds is the equivalence on `V₀` alone
(`CountableSkeleton.harmonicPart_eq_zero_of_coreShareScale_eq_one`,
`CountableSkeleton.coreShareScale_eq_one_of_harmonicPart_eq_zero`), extended to the rules `V₀`
reaches by `CountableSkeleton.harmonicPart_eq_zero_of_reach_of_eq_zero`.

## Tags

countable skeleton, core rule set, share scale, harmonic part, reach, exact profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}
variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **Reach through the priced law's mean matrix is reach in the skeleton**: at a share profile
and a solved charge, a chain of nonzero entries of the mean matrix from `R` to `T` exists iff `R`
reaches `T` in the skeleton. -/
theorem reflTransGen_meanMatrix_pricingOutput_iff_reach (hm : G.IsShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (R T : V) :
    Relation.ReflTransGen (fun a b => G.meanMatrix (G.pricingOutput γ m x) a b ≠ 0) R T ↔
      G.Reach R T := by
  have hQ := hx.isPositiveLaw_pricedLaw hm.1
  have hrel : (fun a b => G.meanMatrix (G.pricingOutput γ m x) a b ≠ 0) = G.Refs := by
    funext a b
    rw [← hx.pricedLaw_rows]
    exact propext (meanMatrix_ne_zero_iff_refs hQ a b)
  rw [hrel]
  rfl

/-- **A zero of the harmonic part spreads along reach**: at a share profile and a solved charge
(at any charge), if the harmonic part vanishes at `R` it vanishes at every rule `R` reaches. -/
theorem harmonicPart_eq_zero_of_reach_of_eq_zero (hm : G.IsShareProfile m)
    (hx : G.IsSolvedCharge γ m x) {R T : V}
    (h0 : G.harmonicPart γ m x R = 0) (hRT : G.Reach R T) : G.harmonicPart γ m x T = 0 := by
  have hQ := hx.isPositiveLaw_pricedLaw hm.1
  have hh : (G.meanMatrix hx.pricedLaw.rows).IsHarmonic (G.harmonicPart γ m x) := by
    rw [hx.pricedLaw_rows]
    exact hx.isHarmonic_harmonicPart hm.isClosedShareProfile
  induction hRT with
  | refl => exact h0
  | tail _ hST ih => exact eq_zero_of_isHarmonic_of_refs hQ hh ih hST

/-- **Exact on a core rule set that reaches every rule iff exact**: on a finite `V₀` from which
every rule is reached, at a share profile, a positive charge and a solved charge whose priced law
has row mass one on `V₀`, the core rule's share scale is one at every core rule iff the harmonic
part vanishes at every rule. -/
theorem coreShareScale_eq_one_iff_harmonicPart_eq_zero_of_reach (V₀ : Set V) [Finite V₀]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1)
    (hreach : ∀ T, ∃ R ∈ V₀, G.Reach R T) :
    (∀ R : V₀, G.coreShareScale γ m x V₀ R = 1) ↔ G.harmonicPart γ m x = 0 := by
  constructor
  · intro h1
    funext T
    obtain ⟨R, hR, hRT⟩ := hreach T
    exact harmonicPart_eq_zero_of_reach_of_eq_zero hm hx
      (harmonicPart_eq_zero_of_coreShareScale_eq_one V₀ hγ hm hx hne hrm h1 ⟨R, hR⟩) hRT
  · intro h0 R
    exact coreShareScale_eq_one_of_harmonicPart_eq_zero V₀ hγ hm.isClosedShareProfile hx hrm
      (congrFun h0 R)

end CountableSkeleton

end PricedGrammars

end
