/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import PricedGrammars.Estimation.BranchingDivergenceWitness

/-!
# Witness: rational charge and shares, an irrational solved charge and output

On the one-rule finite skeleton `S → a ∣ ⟨S⟩⟨S⟩` (`BranchingDivergence.treeSkeleton`), priced with
the unit charge and equal shares — every charge and every share is the rational number one — the
solved charge is the golden ratio `φ = (1 + √5)/2` and the pricing output draws the terminal
production `a` with probability `φ/2`. Both are irrational. So the solved charge of a finite
grammar with rational charge and shares is not rational in general, and neither is a row of its
pricing output.

## Main results

* `IrrationalPricingWitness.treeSkeleton_unitCharge_equalShares` — the data are rational: the unit
  charge and the equal shares are one at every production.
* `IrrationalPricingWitness.irrational_solvedCharge_output` — at every pricing of the skeleton at
  the unit charge and equal shares (one exists: `BranchingDivergence.exists_pricedGrammar`), the
  solved charge is the golden ratio and is irrational, and the output at the terminal production
  is half the golden ratio and is irrational.

## Modeling decisions

* **The library's finite grammar.** The skeleton, the pricing and the values of the solved charge
  and the output are those of `PricedGrammars.Estimation.BranchingDivergenceWitness`
  (`BranchingDivergence.solvedCharge_eq`, `BranchingDivergence.output_false_eq`); this module adds
  the identification with `Real.goldenRatio` and its irrationality. The finite library measures
  shares against the production count, so the equal shares are one at each production.
* **Pricing coordinates.** The output is the pricing output of the charge and the shares; no
  probability is chosen.

## Scope

One skeleton, one charge and one share vector: a witness that rational data do not give rational
values. Nothing here says that the values are algebraic in general, nor that equality of a solved
charge with a given rational is decidable; neither is claimed.

## Tags

witness, golden ratio, irrational, finite grammar, solved charge, pricing output
-/

@[expose] public section

namespace PricedGrammars

namespace IrrationalPricingWitness

open BranchingDivergence

/-- The data of the witness are rational: the unit charge and the equal shares of
`S → a ∣ ⟨S⟩⟨S⟩` are one at every production. -/
theorem treeSkeleton_unitCharge_equalShares (p : treeSkeleton.Production ()) :
    treeSkeleton.unitCharge () p = 1 ∧ treeSkeleton.equalShares () p = 1 :=
  ⟨rfl, rfl⟩

/-- **Rational data, irrational values**: at every pricing of `S → a ∣ ⟨S⟩⟨S⟩` at the unit charge
and equal shares, the solved charge is the golden ratio, the output at the terminal production
`a` is half of it, and both are irrational. -/
theorem irrational_solvedCharge_output (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares) :
    P.solvedCharge () = Real.goldenRatio ∧ Irrational (P.solvedCharge ()) ∧
      P.output () false = Real.goldenRatio / 2 ∧ Irrational (P.output () false) := by
  have hφ : goldenSolvedCharge = Real.goldenRatio := rfl
  have hsc : P.solvedCharge () = Real.goldenRatio := (solvedCharge_eq P hc hs).trans hφ
  have hout : P.output () false = Real.goldenRatio / 2 := by
    rw [output_false_eq P hc hs, one_sub_stayOutput, Real.goldenRatio]
    ring
  refine ⟨hsc, hsc ▸ Real.goldenRatio_irrational, hout, ?_⟩
  rw [hout]
  exact Real.goldenRatio_irrational.div_natCast two_ne_zero

end IrrationalPricingWitness

end PricedGrammars
