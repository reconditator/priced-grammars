/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChoiceTrie

/-!
# What charges on helper rules add, and what is left when they are carved out

Coding the productions of a rule by helper rules puts charges on the helpers. If every helper charge
has a common lower bound, the mean charge of the path is at least the charge per node plus that
bound times the mean number of helpers. If instead the helper charges are carved out of the charges
of the productions, and these are at most a constant infinitely often, the charges along a pass
chain tend to zero.

## Main results

* `CountableSkeleton.PrefixCode.chargePerNode_add_mul_meanHelperCount_le_meanPathCharge` — the
  charge the helpers add.
* `CountableSkeleton.tendsto_zero_of_carved_passCharge` — carved pass charges tend to zero.

## Modeling decisions

* The coding is `CountableSkeleton.PrefixCode`; the path charge of a production is its own charge
  plus the charges of the helpers on its codeword.
* In the carved chain `c i` is the charge of the `i`-th pass, `d k` that of the `k`-th choice, and
  `g k` the charge the two make up.

## Scope

* Where the charges `g k` tend to infinity the pass charges need not tend to zero: `c i = 1`, `d k =
  1`, `g k = k + 1`.

## Tags

prefix code, helper rules, charge floor, pass chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Carved pass charges tend to zero**: if the passes before the `k`-th choice and the choice
itself carry the charge `g k`, and `g k` is at most a constant for infinitely many `k`, the charges
of the passes tend to zero. -/
theorem tendsto_zero_of_carved_passCharge {c d g : ℕ → ℝ≥0}
    (h : ∀ k, ∑ i ∈ Finset.range k, c i + d k = g k) {C : ℝ≥0}
    (hC : ∃ᶠ k in Filter.atTop, g k ≤ C) : Filter.Tendsto c Filter.atTop (nhds 0) := by
  refine NNReal.tendsto_atTop_zero_of_summable 
    (NNReal.summable_of_sum_range_le (c := C) fun n => ?_)
  obtain ⟨k, hk, hg⟩ := Filter.frequently_atTop.mp hC n
  calc ∑ i ∈ Finset.range n, c i ≤ ∑ i ∈ Finset.range k, c i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    _ ≤ g k := h k ▸ le_self_add
    _ ≤ C := hg

namespace PrefixCode

variable {V : Type*} {G : CountableSkeleton V} (C : G.PrefixCode)

/-- **The charge that helper rules add**: where every helper charge is at least `γmin`, the mean
path charge of a rule is at least its charge per node plus `γmin` times its mean number of helpers.
-/
theorem chargePerNode_add_mul_meanHelperCount_le_meanPathCharge (γ : ∀ R, G.Production R → ℝ≥0)
    {c : V → List Bool → ℝ≥0} {γmin : ℝ≥0} (hc : ∀ R w, γmin ≤ c R w)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.chargePerNode γ Q R + (γmin : ℝ≥0∞) * C.meanHelperCount Q R ≤ C.meanPathCharge γ c Q R := by
  rw [chargePerNode, meanHelperCount, meanPathCharge, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have h : (γ R p : ℝ≥0) + γmin * ((C.code R p).length - 1 : ℕ) ≤ C.pathCharge γ c R p := by
    refine add_le_add le_rfl ?_
    calc γmin * ((C.code R p).length - 1 : ℕ)
        = ∑ _k ∈ Finset.Ico 1 (C.code R p).length, γmin := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k _ => hc R _
  calc Q R p * γ R p + γmin * (Q R p * ((C.code R p).length - 1 : ℕ))
      = Q R p * ((γ R p + γmin * ((C.code R p).length - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
        push_cast; ring
    _ ≤ _ := by gcongr

end PrefixCode

end CountableSkeleton

end PricedGrammars
