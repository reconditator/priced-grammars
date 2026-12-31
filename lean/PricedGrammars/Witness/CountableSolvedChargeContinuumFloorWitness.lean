/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# The pass/stop chain without a floor: the charge, the references per production, the rows, the
share scale

Four facts about the continuum witnesses of
`PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`. The pass/stop chain
`R_n → a | ⟨R_{n+1}⟩^{bs}` charged `c^{−n}` on its passing production has no charge floor at any
`c > 1`; every production has at most `bs` references and every rule has finitely many productions;
and the unit-charge chain `R_n → a | ⟨R_{n+1}⟩^{4^n}` at shares `(1/2, 4^n/2)` has a share scale
unbounded over the rules.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.not_hasChargeFloor` — at every `c > 1` and every
  number of references in the pass production, the charge `passCharge c` has no floor.
* `CountableSkeleton.SolvedChargeContinuumWitness.refsBoundedBy_passChain`,
  `CountableSkeleton.SolvedChargeContinuumWitness.hasFiniteProductions_passChain` — at most `bs`
  references per production, finitely many productions per rule.
* `CountableSkeleton.SolvedChargeContinuumWitness.exists_lt_shareScale_scaledShares` — the share
  scale of the unit-charge chain exceeds every finite bound at some rule.

## Modeling decisions

* The objects are those of `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`, in its
  namespace.

## Scope

This module is a witness: facts about hand-built chain grammars; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, chain grammar, charge floor, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-- **No charge floor**: on the pass/stop chain, at every `c > 1` the passing charge `c^{−n}` tends
to `0`, so no positive constant is at most every charge. -/
theorem not_hasChargeFloor {c : ℝ≥0} (hc : 1 < c) (bs : ℕ) :
    ¬ (passChain bs).HasChargeFloor (passCharge c) := by
  rintro ⟨f, hf, hle⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hf (inv_lt_one_of_one_lt₀ hc)
  exact absurd (hle n true) (not_le.mpr (by simpa [passCharge] using hn))

/-- **At most `bs` references per production** of the pass/stop chain with `bs` references in the
pass production. -/
theorem refsBoundedBy_passChain (bs : ℕ) : (passChain bs).RefsBoundedBy bs := by
  intro n b
  change (Finsupp.single (n + 1) (bs * b.toNat)).degree ≤ bs
  rw [Finsupp.degree_single]
  cases b <;> simp

/-- **Finitely many productions**: two productions at every rule of the pass/stop chain. -/
theorem hasFiniteProductions_passChain (bs : ℕ) : (passChain bs).HasFiniteProductions :=
  fun _ => inferInstanceAs (Finite Bool)

/-- **The share scale of the scaled chain is unbounded over the rules**: every finite bound is
exceeded at some rule. Here the grammar is the scaled chain and the shares are the scaled shares
`(1/2, 4^n/2)`. -/
theorem exists_lt_shareScale_scaledShares {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    ∃ n, B < scaledChain.shareScale scaledShares n := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hB)
  refine ⟨n, ?_⟩
  rw [shareScale_scaledShares]
  refine lt_of_lt_of_le ?_ le_add_self
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  refine hn.trans_le ?_
  exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
