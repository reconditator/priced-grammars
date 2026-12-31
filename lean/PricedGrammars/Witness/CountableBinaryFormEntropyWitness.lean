/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChoiceTrie
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import PricedGrammars.Countable.WalkSkeleton

/-!
# A binary form needs finite expected charge: the halving row at the doubling charge

Finite entropy alone does not give a binary form of finite expected charge. On the single
terminal rule `R → a_k` (`k ≥ 1`; `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`) at
the law `Q(a_k) = 2^{−k}` (`FamilyOfALawWitness.halvingLaw`) and the charge `γ(a_k) = 2^k`
(`FamilyOfALawWitness.doublingCharge`), the expected size is one and the row entropy is finite
(`2 ln 2`; bounded here through the power sum of order `1/2`), but the charge per node
`Σ_k 2^{−k}·2^k` is infinite, and every choice trie keeps the production charges: its expected
charge per visit is infinite for every prefix code and every helper charge.

## Main results

* `CountableSkeleton.BinaryFormEntropyWitness.binaryForm_infinite_charge` — expected size one,
  finite row entropy, infinite mean path charge in every choice trie.

## Modeling decisions

* The expected charge per visit of a choice trie is `CountableSkeleton.PrefixCode.meanPathCharge`.

## Scope

A witness: one rule, one law, one charge. The entropy's value `2 ln 2` is not computed.

## Tags

witness, countable skeleton, infinitely many productions, binary form, choice trie, entropy,
expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BinaryFormEntropyWitness

open LeastFixedPointWitness FamilyOfALawWitness

/-- **The law `Q(a_k) = 2^{−k}` has finite row entropy** at the single terminal rule `R → a_k`
(`k ≥ 1`). -/
theorem rowEntropy_halvingLaw_ne_top : terminalSkeleton.rowEntropy halvingLaw.rows () ≠ ⊤ := by
  set r : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) with hr
  have hr1 : r < 1 := ENNReal.rpow_lt_one (by norm_num) (by norm_num)
  have hterm : ∀ k : terminalSkeleton.Production (),
      halvingLaw.rows () k ^ (1 / 2 : ℝ) = r ^ (k + 1) := by
    intro k
    rw [halvingLaw_rows, hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm]
  have hsum : ∑' k : terminalSkeleton.Production (), halvingLaw.rows () k ^ (1 / 2 : ℝ) ≠ ⊤ := by
    rw [tsum_congr hterm]
    change ∑' k : ℕ, r ^ (k + 1) ≠ ⊤
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr1).ne')
      (hr1.trans ENNReal.one_lt_top).ne
  refine ne_top_of_le_ne_top ?_ (rowEntropy_le_tsum_rpow halvingLaw.rows () (β := 1 / 2)
    (by norm_num))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum

/-- **Expected size one** at the law `Q(a_k) = 2^{−k}` on the single terminal rule `R → a_k`
(`k ≥ 1`): every production is terminal. -/
theorem expectedSize_halvingLaw : terminalSkeleton.expectedSize halvingLaw.rows () = 1 := by
  rw [expectedSize_eq_of_tsum_mul_refCount_eq (r := 0) (fun R => ?_) ()]
  · simp
  · simp [refCount]

/-- **Infinite expected charge per visit in every binary form**: on the single terminal rule
`R → a_k` (`k ≥ 1`), at the law `Q(a_k) = 2^{−k}`, the charge `γ(a_k) = 2^k` and every helper
charge, every choice trie keeps the charges `2^k` of the productions, whose charge per node is
already infinite. -/
theorem meanPathCharge_doublingCharge (C : terminalSkeleton.PrefixCode) (c : Unit → List Bool → ℝ≥0)
    :
    C.meanPathCharge doublingCharge c halvingLaw.rows () = ⊤ :=
  top_unique ((chargePerNode_halvingLaw ()).symm.le.trans
    (C.chargePerNode_le_meanPathCharge doublingCharge c halvingLaw.rows ()))

/-- **Finite expected charge is needed.** The rule `R → a_k` (`k ≥ 1`), `γ(a_k) = 2^k`, at the law
`Q(a_k) = 2^{−k}`, has expected size one and finite entropy, and infinite expected charge per visit
in the choice trie of every prefix code at every helper charge. -/
theorem binaryForm_infinite_charge :
    terminalSkeleton.expectedSize halvingLaw.rows () = 1 ∧
      terminalSkeleton.rowEntropy halvingLaw.rows () ≠ ⊤ ∧
      ∀ (C : terminalSkeleton.PrefixCode) (c : Unit → List Bool → ℝ≥0),
        C.meanPathCharge doublingCharge c halvingLaw.rows () = ⊤ :=
  ⟨expectedSize_halvingLaw, rowEntropy_halvingLaw_ne_top,
    meanPathCharge_doublingCharge⟩

end BinaryFormEntropyWitness

end CountableSkeleton

end PricedGrammars
