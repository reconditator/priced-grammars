/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import PricedGrammars.Countable.ComputablePricingOutput
public import PricedGrammars.Countable.FiniteGrammarCodes
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Countable.FiniteGrammarCodeEmbedding
import PricedGrammars.Witness.IrrationalPricingWitness

/-!
# Witness: a computable row of the codes with an irrational value

The rows of the pricing output at the solved charge are computable on the codes of finite grammars
(`CountableSkeleton.FiniteGrammarCode.isComputable_pricingOutputRow`). Computable here means
approximable by rationals from both sides, not rational: the one-rule finite skeleton
`S → a ∣ ⟨S⟩⟨S⟩` (`BranchingDivergence.treeSkeleton`) at the unit charge and equal shares — every
charge and every share the rational one — is named by a code, and the row of that code at the
image of `S` and the position of the terminal production `a` is half the golden ratio, which is
irrational.

## Main results

* `FiniteGrammarCodeIrrationalRowWitness.exists_pricingOutputRow_eq_irrational` — some code, rule
  and position have the row `φ/2`, with `φ/2` irrational.

## Modeling decisions

* **The finite grammar through its code.** The code is the one `Skeleton.exists_finiteGrammarCode`
  provides for the skeleton at the unit charge and equal shares (rational, of share scale one);
  the value of the row is the finite chart, which `IrrationalPricingWitness` evaluates.
* **Pricing coordinates.** The row is the pricing output of the charge and the shares the code
  names; no probability is chosen.

## Scope

One grammar: a witness that the computable rows are not rational in general
(`exists_pricingOutputRow_eq_irrational`). Nothing is said about
the values being algebraic, nor about deciding their equality with a given rational.

## Tags

witness, finite grammar, code, golden ratio, irrational, computable row
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace FiniteGrammarCodeIrrationalRowWitness

open CountableSkeleton FiniteGrammarCode BranchingDivergence

/-- **A computable row with an irrational value**: some code of a finite grammar with rational
data, some rule and some position have the row of the pricing output at the solved charge equal
to half the golden ratio, which is irrational. -/
theorem exists_pricingOutputRow_eq_irrational :
    ∃ q : FiniteGrammarCode × ℕ × ℕ,
      presentation.pricingOutputRow charge shares q = ENNReal.ofReal (Real.goldenRatio / 2) ∧
        Irrational (Real.goldenRatio / 2) := by
  obtain ⟨c, e, -, -, -, -, hchart⟩ := Skeleton.exists_finiteGrammarCode
    (γ := treeSkeleton.unitCharge) (m := treeSkeleton.equalShares)
    (fun _ _ ↦ ⟨1, one_pos, by simp [Skeleton.unitCharge]⟩)
    (fun _ _ ↦ ⟨1, one_pos, by simp [Skeleton.equalShares, Skeleton.unitCharge]⟩)
    fun R ↦ (Skeleton.shareScale_of_isShareVector Skeleton.isShareVector_equalShares).le
  let P : treeSkeleton.PricedGrammar :=
    ⟨treeSkeleton.unitCharge, treeSkeleton.equalShares,
      treeSkeleton.chargedLfp treeSkeleton.unitCharge treeSkeleton.equalShares,
      fun _ _ ↦ one_pos, Skeleton.isShareVector_equalShares,
      ChargedLfp.isNonnegFixedPoint_chargedLfp (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos)
        treeSkeleton_productive⟩
  obtain ⟨-, -, hout, hirr⟩ := IrrationalPricingWitness.irrational_solvedCharge_output P rfl rfl
  refine ⟨(c, e.ruleEmb (), presentation.prodEquiv c _ (e.productionEquiv () false)), ?_,
    hout ▸ hirr⟩
  rw [presentation.pricingOutputRow_prodEquiv, ← chart_apply,
    hchart treeSkeleton_productive () false, Skeleton.chart_eq, ← hout]
  rfl

end FiniteGrammarCodeIrrationalRowWitness

end PricedGrammars
