/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableKilledLinearWalkWitness
import PricedGrammars.Classical.Combinatorics.CentralBinomAsymptotics
import PricedGrammars.Classical.Combinatorics.ReflectionCount
import PricedGrammars.Countable.GenerationEvents

/-!
# The killed linear walk at one half: the exact depth tail

The killed linear walk of `PricedGrammars.CountableSkeleton.KilledLinearWalkWitness` (rules `ℕ`,
`i` for `R_{i+1}`) at the law `(1/2, 1/2)`: a symmetric simple random walk killed when it steps
below `R_1`. Its derivation has a node at depth `n` exactly when the walk survives `n` steps. By
the reflection principle, from `R_{i+1}` this has probability `2^{−n}·Σ binom(n, k)` over the
up-step counts `k` with `−i ≤ 2k − n ≤ i + 1`; from `R_1` it is the middle coefficient
`binom(n, ⌊n/2⌋)/2^n`, and by Stirling's formula the depth tail from `R_1` is asymptotic to
`√(2/π)·n^{−1/2}`. The law finishes at infinite expected size
(`PricedGrammars.CountableSkeleton.KilledLinearWalkWitness.isFinishing_law`,
`PricedGrammars.CountableSkeleton.KilledLinearWalkWitness.expectedSize_half`).

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.KilledLinearWalkWitness`.

* `one_sub_iterate_half_eq` — at `pw = 1/2`, from every rule `R_{i+1}`:
  `1 − T^n(0)(R_{i+1}) = 2^{−n}·Σ_{−i ≤ 2k − n ≤ i+1} binom(n, k)`.
* `one_sub_heightMass_half_eq_choose` — from `R_1`: `1 − Q(height ≤ n) = binom(n, ⌊n/2⌋)/2^n`.
* `productionArrayLaw_generation_ne_empty_half` — the same number is the probability, under the
  tree law, that the derivation from `R_1` has a node at depth `n`.
* `tendsto_one_sub_heightMass_half_mul_sqrt` — `Q(a node at depth n)·√n → √(2/π)`: the depth
  tail is `~ √(2/π)·n^{−1/2}`.

## Modeling decisions

* "A node at depth `n`" is the complement of "height at most `n`" with height counted in nodes:
  `1 − heightMass n R = 1 − T^n(0)(R)` (`PricedGrammars.CountableSkeleton.heightMass_eq_iterate`),
  equal to the probability that generation `n` of the tree is nonempty
  (`PricedGrammars.CountableSkeleton.productionArrayLaw_generation_ne_empty`).
* The exact form is proved by matching the one-step recursion of the tree system
  (`PricedGrammars.CountableSkeleton.KilledLinearWalkWitness.one_sub_iterate_succ`) with the
  reflection recursion of the binomial window sums (`Nat.sum_window_choose_succ`).

## Scope

A witness: one law (`pw = 1/2`) on one skeleton. The depth tail below one half is not treated here;
what is proved elsewhere is only that it is `o(ρ_loc^n)`
(`KilledLinearWalkWitness.tendsto_one_sub_heightMass_div_localRate_pow`). The asymptotic form is
first-order, with no error term.

## Tags

witness, countable skeleton, killed random walk, reflection principle, depth tail, central
binomial coefficient
-/

@[expose] public section

noncomputable section

open Filter Topology Finset Real MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace KilledLinearWalkWitness

/-- **The depth tail of the symmetric walk by reflection**: at `pw = 1/2`, from `R_{i+1}`, the mass
of the derivations with a node at depth `n` is `2^{−n}·Σ binom(n, k)` over the `k` with
`−i ≤ 2k − n ≤ i + 1`. -/
theorem one_sub_iterate_half_eq (n i : ℕ) :
    1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0 i).toReal =
      (∑ k ∈ (range (n + 1)).filter (fun k => n ≤ 2 * k + i ∧ 2 * k ≤ n + i + 1),
        (n.choose k : ℝ)) / 2 ^ n := by
  induction n generalizing i with
  | zero =>
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun k hk hne => by simp at hk; omega)]
    simp
  | succ n ih =>
    rw [one_sub_iterate_succ half_le_one, ih, Nat.sum_window_choose_succ]
    rcases i with _ | i
    · simp only [if_true]
      push_cast
      ring
    · rw [if_neg (Nat.succ_ne_zero i), if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, ih]
      push_cast
      ring

/-- **The depth tail from `R_1` at one half is the middle binomial coefficient**:
`1 − Q(height ≤ n) = binom(n, ⌊n/2⌋)/2^n`. -/
theorem one_sub_heightMass_half_eq_choose (n : ℕ) :
    (1 - killedWalk.heightMass (law (1 / 2) half_le_one).rows n 0).toReal =
      (n.choose (n / 2) : ℝ) / 2 ^ n := by
  have hs1 : (killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0 0 ≤ 1 :=
    (iterate_generatingMap_zero_le _ n 0).trans (extinctionVector_le_one _ 0)
  rw [heightMass_eq_iterate, ENNReal.toReal_sub_of_le hs1 ENNReal.one_ne_top, ENNReal.toReal_one,
    one_sub_iterate_half_eq, Nat.sum_window_choose_zero]

/-- **The event form**: under the tree law of the walk at one half, the derivation from `R_1` has a
node at depth `n` with probability `binom(n, ⌊n/2⌋)/2^n`. -/
theorem productionArrayLaw_generation_ne_empty_half (n : ℕ) :
    ((law (1 / 2) half_le_one).productionArrayLaw
        {ω | generation killedWalk.mult n 0 ω ≠ ∅}).toReal =
      (n.choose (n / 2) : ℝ) / 2 ^ n := by
  rw [productionArrayLaw_generation_ne_empty, one_sub_heightMass_half_eq_choose]

/-- **The depth tail at one half is `~ √(2/π)·n^{−1/2}`**: the mass of the derivations from `R_1`
with a node at depth `n`, times `√n`, tends to `√(2/π)`. -/
theorem tendsto_one_sub_heightMass_half_mul_sqrt :
    Tendsto (fun n : ℕ => (1 - killedWalk.heightMass (law (1 / 2) half_le_one).rows n 0).toReal *
      √(n : ℝ)) atTop (𝓝 √(2 / π)) := by
  simp_rw [one_sub_heightMass_half_eq_choose]
  exact Nat.tendsto_choose_half_div_two_pow_mul_sqrt

end KilledLinearWalkWitness

end CountableSkeleton

end PricedGrammars
