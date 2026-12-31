/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinarizeInlining
public import PricedGrammars.Witness.CountableHeavyTerminalPassChainWitness
import PricedGrammars.Countable.BinaryFormExpectedCharge
import PricedGrammars.Countable.BinaryFormInlining
import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness

/-!
# The inverse-square law on the binary form of the terminal skeleton

The terminal skeleton `R → a_k` (`k ≥ 1`) carries the inverse-square law `Q(a_k) = 6/(π²k²)`, of
expected charge one on the rule at the unit charge. Its binary form along the natural enumeration
(`CountableSkeleton.binaryForm`: the choice chain, then FACTOR) reaches `a_{j+1}`
through `j` passes; when every pass is charged at least one (one step per fresh production), the
law carried onto the binary form has infinite expected charge from the core rule, summed over
finished derivations: `Σ_j (j + 1)·Q(a_{j+1}) = ∞`.

## Main results

* `CountableSkeleton.HeavyTerminalProductionsWitness.binaryForm_baselLaw_expectedCharge_eq_top` —
  every pass charge at least one, any factor helper charges, the unit charge on the rule: the
  carried law's expected charge on the binary form is infinite.

## Modeling decisions

* The binary form's expected charge is the finished-derivation sum from the core rule
  `inl (start R)`, read back to the rule through
  `CountableSkeleton.ProductionEnumeration.binaryFormInlineIso` and
  `CountableSkeleton.SkeletonRuleIso.tsum_derivMass_mul_accumulatedCharge_inlineOnto`.

## Scope

* Only the inverse-square law and pass charges of at least one are treated; the potential-based
  expected charge of the pass chain is
  `CountableSkeleton.HeavyTerminalProductionsWitness.passChain_expectedCharge_eq_top`.

## Tags

witness, countable skeleton, binary form, choice chain, infinite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-- **The inverse-square law has infinite expected charge on the binary form.** With the unit charge
on the productions of the rule, every pass charge at least one and any factor helper charges, the
law `6/(π²k²)` carried onto the binary form of the terminal skeleton along its natural enumeration
has infinite expected charge from the core rule, summed over finished derivations. -/
theorem binaryForm_baselLaw_expectedCharge_eq_top {c₀ : natProductionEnumeration.ChainRule → ℝ≥0}
    (hc₀ : ∀ r, 1 ≤ c₀ r) (c : (choiceChain natProductionEnumeration).FactorRule → ℝ≥0) :
    ∑' σ : (binaryForm natProductionEnumeration).Derivation (Sum.inl (natProductionEnumeration.start
        ())),
      (binaryForm natProductionEnumeration).derivMass
          (binarizeRows (chainRows natProductionEnumeration baselLaw.rows)) σ *
        σ.accumulatedCharge (binarizeCharge (choiceChain natProductionEnumeration)
          (chainCharge natProductionEnumeration terminalSkeleton.unitCharge c₀) c) = ⊤ := by
  have hG : ∀ p : terminalSkeleton.Production (), terminalSkeleton.mult () p = 0 := fun _ => rfl
  have h :=
    natProductionEnumeration.binaryFormInlineIso.tsum_derivMass_mul_accumulatedCharge_inlineOnto
    (Q := baselLaw.rows)
    (β := fun R p => natProductionEnumeration.unaryCode.pathCharge
      (fun R p => terminalSkeleton.unitCharge R p + natProductionEnumeration.combCharge c R p)
      (natProductionEnumeration.unaryHelperCharge c₀) R p)
    (fun R p => (natProductionEnumeration.binaryFormInline_readings baselLaw
        terminalSkeleton.unitCharge
      c₀ c R p).2.1)
    (fun R p => ENNReal.coe_injective
      (natProductionEnumeration.binaryFormInline_readings baselLaw terminalSkeleton.unitCharge
        c₀ c R p).2.2) ()
  refine h.trans (top_unique ?_)
  rw [tsum_derivation_of_isTerminal hG, ← tsum_succ_mul_baselLaw]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [derivMass_leaf hG, mul_comm]
  gcongr
  have hacc : (leaf hG j).accumulatedCharge (fun R p
      => natProductionEnumeration.unaryCode.pathCharge
      (fun R p => terminalSkeleton.unitCharge R p + natProductionEnumeration.combCharge c R p)
      (natProductionEnumeration.unaryHelperCharge c₀) R p) =
      natProductionEnumeration.unaryCode.pathCharge
        (fun R p => terminalSkeleton.unitCharge R p + natProductionEnumeration.combCharge c R p)
        (natProductionEnumeration.unaryHelperCharge c₀) () j := by
    rw [leaf, Derivation.accumulatedCharge_node]
    simp
  rw [hacc]
  have hlen : (natProductionEnumeration.unaryCode.code () j).length = j + 1 := length_unaryWord _
  have hhelp : ∀ w, 1 ≤ natProductionEnumeration.unaryHelperCharge c₀ () w := fun w => by
    unfold ProductionEnumeration.unaryHelperCharge
    split_ifs with h
    · exact hc₀ _
    · exact absurd (ENat.natCast_lt_top _) h
  have hsum : (j : ℝ≥0) ≤ ∑ k ∈ Finset.Ico 1 (natProductionEnumeration.unaryCode.code () j).length,
      natProductionEnumeration.unaryHelperCharge c₀ ()
        ((natProductionEnumeration.unaryCode.code () j).take k) := by
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ 1 fun k _ => hhelp _)
    rw [hlen, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  have : ((j : ℝ≥0) + 1) ≤ natProductionEnumeration.unaryCode.pathCharge
      (fun R p => terminalSkeleton.unitCharge R p + natProductionEnumeration.combCharge c R p)
      (natProductionEnumeration.unaryHelperCharge c₀) () j := by
    rw [PrefixCode.pathCharge, add_comm (j : ℝ≥0)]
    exact add_le_add (le_add_right (le_of_eq rfl)) hsum
  exact_mod_cast this

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars

end
