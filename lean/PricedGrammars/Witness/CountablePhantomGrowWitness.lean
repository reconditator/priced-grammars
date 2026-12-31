/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Witness.CountablePhantomShareWitness

/-!
# Without productivity the grow grammars miss the solved charge

On the phantom skeleton `R → a | ⟨D⟩`, `D → ⟨D⟩` at the unit charge and the shares `(1/2, 1/2)` at
`R`, the rule `D` has no derivation, so no copy of `D` is kept by any grow grammar and the
production `⟨D⟩` is never kept at `R`. KEEP rescales the remaining share of `a` to one, so every
grow value at `R` from the first level on is `1`: the grow grammars tend to `1` at `R`, while the
least fixed point of the charged operator is `x(R) = 2`. So on a skeleton that is not productive the
limit of the grow grammars can miss the solved charge.

## Main results

* `CountableSkeleton.PhantomShareWitness.growValue_false` — every grow value at `R` from the
  first level on is `1`.
* `CountableSkeleton.PhantomShareWitness.tendsto_growValue_false` — the grow values at `R`
  tend to `1`.
* `CountableSkeleton.PhantomShareWitness.growValue_limit_ne_chargedLfp` — the
  limit `1` differs from the least fixed point `2`.

## Modeling decisions

* **The skeleton of the library**: `CountableSkeleton.PhantomShareWitness.phantomSkeleton`,
  rule `R` = `false` (production `false` = `a`, `true` = `⟨D⟩`), rule `D` = `true`.

## Scope

A witness for the productivity hypothesis of the grow-grammar limit; one skeleton, not
productive.

## Tags

witness, countable skeleton, grow grammar, phantom production, productivity
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace PhantomShareWitness

/-- The terminal production `a` of `R` is kept at every positive level. Here the skeleton is `R → a
| ⟨D⟩`, `D → ⟨D⟩`. -/
theorem isGrowKept_false_false (n : ℕ) :
    phantomSkeleton.IsGrowKept (n + 1) (R := false) false := by
  intro S hS
  exact absurd rfl hS

/-- The production `⟨D⟩` of `R` is never kept: `D` is not productive. Here the skeleton is `R → a |
⟨D⟩`, `D → ⟨D⟩`. -/
theorem not_isGrowKept_false_true (n : ℕ) :
    ¬ phantomSkeleton.IsGrowKept n (R := false) true := fun h =>
  not_isProductive_true (h true (by simp)).1

/-- **Every grow value at `R` from the first level on is `1`**, at the unit charge and the shares
`(1/2, 1/2)` at `R`. Here the skeleton is `R → a | ⟨D⟩`, `D → ⟨D⟩`. -/
theorem growValue_false (n : ℕ) :
    phantomSkeleton.growValue phantomSkeleton.unitCharge halfShares (n + 1) false = 1 := by
  have h1 : {p | phantomSkeleton.IsGrowKept (n + 1) (R := false) p}.indicator
      (halfShares false) false = 2⁻¹ := by
    rw [Set.indicator_of_mem (isGrowKept_false_false n)]
    rfl
  have h2 : {p | phantomSkeleton.IsGrowKept (n + 1) (R := false) p}.indicator
      (halfShares false) true = 0 :=
    Set.indicator_of_notMem (not_isGrowKept_false_true (n + 1)) _
  rw [growValue_succ, chargedPhiAtShares_apply, tsum_false, prodCharge_false_false]
  simp only [growKeptShares, keptShares_apply, shareScale_apply, h1, h2]
  rw [tsum_false, h1, h2, add_zero, ENNReal.div_self (by simp) (by simp)]
  simp

/-- **The grow values at `R` tend to `1`**, at the unit charge and the shares `(1/2, 1/2)` at `R`.
Here the skeleton is `R → a | ⟨D⟩`, `D → ⟨D⟩`. -/
theorem tendsto_growValue_false :
    Tendsto (fun n => phantomSkeleton.growValue phantomSkeleton.unitCharge halfShares n false)
      atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (growValue_false k).symm⟩)

/-- **The grow limit misses the least fixed point**: the grow values at `R` tend to `1`, the least
fixed point at `R` is `2`. Here, on the phantom skeleton, the charge is the unit charge and the
shares are `(1/2, 1/2)` at `R`. -/
theorem growValue_limit_ne_chargedLfp :
    Tendsto (fun n => phantomSkeleton.growValue phantomSkeleton.unitCharge halfShares n false)
      atTop (𝓝 1) ∧
    phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares false = 2 :=
  ⟨tendsto_growValue_false, by rw [chargedLfp_eq]; rfl⟩

end PhantomShareWitness

end CountableSkeleton

end PricedGrammars

end
