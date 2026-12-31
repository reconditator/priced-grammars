/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Ring.Star

/-!
# Heights, cycles and the `ℓ∞` rate along a chain

On a chain grammar the mean matrix only moves up the chain, so no power of it returns to a rule. On
a linear chain (every production references the next rule at most once) of a law, the tree system's
iterate from zero at `R_n`, which is the mass of the derivations of height at most `j`, is
`1 − Π_{i<j} mn_{n+i}`: a derivation is a path, and it is taller than `j` exactly when it passes at
least `j` times. Finally, when the chain means are at most one and tend to one, the `ℓ∞` spectral
radius of the mean matrix is one, whether or not the law finishes.

## Main results

* `CountableSkeleton.chain_meanMatrix_pow_apply_self` — `M^j(R_n, R_n) = 0` for `j ≠ 0`; any
  row function.
* `CountableSkeleton.chain_iterate_generatingMap_zero_of_linear` — for a law on a linear chain,
  `T^j(0)(R_n) = 1 − Π_{i<j} mn_{n+i}`.
* `CountableSkeleton.chain_linftySpectralRadius_eq_one` — chain means at most one and tending to
  one give `ρ_∞(M) = 1`.

## Modeling decisions

* The mass of the derivations of height at most `j` is the tree system's iterate from zero
  (`tsum_ite_height_le_derivMass`); the statements read the iterate.

## Scope

Only chains in the sense of `CountableSkeleton.chain`; the iterate formula needs at most one
reference per production and a law.

## Tags

countable skeleton, chain grammar, height, cycle, spectral radius, tree system
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] (k : ∀ n, P n → ℕ)

/-- **No cycle along a chain**: no positive power of the mean matrix returns to a rule. -/
theorem chain_meanMatrix_pow_apply_self (Q : ∀ n, P n → ℝ≥0∞) {j : ℕ} (hj : j ≠ 0) (n : ℕ) :
    ((chain P k).meanMatrix Q ^ j) n n = 0 := by
  rw [chain_meanMatrix_pow_apply, if_neg (by omega)]

/-- **The mass of short derivations on a linear chain**: for a law on a chain whose productions
reference the next rule at most once, the tree system's iterate from zero is
`T^j(0)(R_n) = 1 − Π_{i<j} mn_{n+i}`. -/
theorem chain_iterate_generatingMap_zero_of_linear (Q : (chain P k).ProperLaw)
    (hlin : ∀ n p, k n p ≤ 1) (j n : ℕ) :
    ((chain P k).generatingMap Q.rows)^[j] 0 n =
      1 - ∏ i ∈ range j, chainMean k Q.rows (n + i) := by
  have hle : ∀ n, chainMean k Q.rows n ≤ 1 := chainMean_le_one_of_linear Q hlin
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', chain_generatingMap_eq_of_linear Q hlin, ih,
      prod_range_succ']
    set a := chainMean k Q.rows n
    set b := ∏ i ∈ range j, chainMean k Q.rows (n + 1 + i)
    have hb : b ≤ 1 := prod_le_one' fun i _ => hle _
    have hprod : ∏ i ∈ range j, chainMean k Q.rows (n + (i + 1)) = b :=
      prod_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring]
    rw [hprod, add_zero]
    have hab : b * a ≤ a := mul_le_of_le_one_left' hb
    rw [ENNReal.mul_sub fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hle n), mul_one,
      mul_comm a b]
    exact tsub_add_tsub_cancel (hle n) hab

/-- **The `ℓ∞` rate is one where the chain means tend to one**: if every chain mean of a row
function is at most one and they tend to one, the `ℓ∞` spectral radius of its mean matrix is
one. -/
theorem chain_linftySpectralRadius_eq_one (Q : ∀ n, P n → ℝ≥0∞)
    (hle : ∀ n, chainMean k Q n ≤ 1) (hlim : Tendsto (chainMean k Q) atTop (𝓝 1)) :
    NonnegKernel.linftySpectralRadius ((chain P k).meanMatrix Q) = 1 := by
  have hprod : ∀ j, Tendsto (fun m => ∏ i ∈ range j, chainMean k Q (m + i)) atTop (𝓝 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [prod_range_succ]
      have h := ENNReal.Tendsto.mul ih (Or.inl one_ne_zero)
        (hlim.comp (tendsto_add_atTop_nat j)) (Or.inl one_ne_zero)
      rw [mul_one] at h
      exact h
  have hnorm : ∀ j, NonnegKernel.linftyNorm ((chain P k).meanMatrix Q ^ j) = 1 := fun j => by
    simp only [NonnegKernel.linftyNorm, chain_tsum_meanMatrix_pow_apply]
    refine le_antisymm (iSup_le fun m => prod_le_one' fun i _ => hle _) ?_
    exact le_of_tendsto (hprod j) (Eventually.of_forall fun m =>
      le_iSup (fun m => ∏ i ∈ range j, chainMean k Q (m + i)) m)
  refine NonnegKernel.linftySpectralRadius_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [hnorm, ENNReal.one_rpow]

end CountableSkeleton

end PricedGrammars

end
