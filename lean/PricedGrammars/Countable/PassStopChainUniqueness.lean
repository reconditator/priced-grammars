/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import PricedGrammars.Classical.Analysis.SeriesParallelRecurrence
import PricedGrammars.Countable.PassStopChain

/-!
# The chain bound on a pass/stop chain: pass resistances, stop conductances and one solved charge

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{k_n}` (`k_n ≥ 1`) at positive finite shares `m` and a
positive charge `γ`, measure everything in the chain's own units: the share product
`β_n = ∏_{i<n} m(p_i)/k_i` (pass share over reference count, multiplied down the chain), the
*pass resistance* `ρ_n = γ(p_n)/(m(p_n)·β_n)` and the *stop conductance*
`g_n = β_n·m(a_n)/γ(a_n)`. A solved charge `x`, divided by the share product (`X_n = x(R_n)/β_n`),
solves the series–parallel recurrence `(X_n)⁻¹ = g_n + (ρ_n + X_{n+1})⁻¹`, so two solved charges
`x`, `x′` obey, at every `N`,

`(1/x(R_0) − 1/x′(R_0))·Σ_{n<N} ρ_n ≤ 1` and `(x′(R_0) − x(R_0))·Σ_{n<N} g_n ≤ 1`:

the values at `R_0` close in at least like one over a partial sum. Hence a divergent sum of pass
resistances, or of stop conductances, leaves one solved charge.

## Main definitions

* `CountableSkeleton.passStopShareProduct` — `β_n = ∏_{i<n} m(p_i)/k_i`.
* `CountableSkeleton.passStopPassResistance` — `ρ_n = γ(p_n)/(m(p_n)·β_n)`.
* `CountableSkeleton.passStopStopConductance` — `g_n = β_n·m(a_n)/γ(a_n)`.

## Main results

* `CountableSkeleton.IsSolvedCharge.passStop_seriesParallel` — a solved charge divided by the
  share product solves the series–parallel recurrence of the pass resistances and stop
  conductances.
* `CountableSkeleton.IsSolvedCharge.passStop_chain_bound` — for any two solved charges `x`, `x′`
  and every `N`, the two inequalities above.
* `CountableSkeleton.IsSolvedCharge.eq_of_not_summable_passStopPassResistance`,
  `CountableSkeleton.IsSolvedCharge.eq_of_not_summable_passStopStopConductance` — a divergent sum
  of pass resistances, or of stop conductances, makes any two solved charges equal.

All under the pass/stop chain's standing hypotheses: `k_n(a) = 0`, `k_n(p) ≥ 1`, shares positive
and finite at both productions, a positive charge.

## Modeling decisions

* **The chain.** The skeleton is the library's pass/stop chain `chain (fun _ => Bool) k` with
  production `false` the terminal `a_n` and `true` the pass production `p_n`; shares are
  unnormalised (no share scale is assumed), the charge has no floor.
* **Real units.** The share product, resistances and conductances are real numbers; the solved
  charges stay in `[0, ∞]` and are read through `ENNReal.toReal`, which is faithful because a
  solved charge is finite and positive at every rule.
* **Divergence** is `¬ Summable` of a nonnegative real sequence, i.e. its partial sums tend to
  infinity.

## Scope

* Only the uniqueness half is proved: that two solved charges differ when both sums are finite is
  not claimed here.
* The statements are about the pass/stop chain, a witness shape; nothing here is a result on every
  admissible grammar.
* No existence of a solved charge is asserted: the bounds and the uniqueness speak about solved
  charges given as hypotheses.

## Tags

pass/stop chain, solved charge, uniqueness, pass resistance, stop conductance, rate
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section PassStop

variable (k : ℕ → Bool → ℕ) (γ : ℕ → Bool → ℝ≥0) (m : ℕ → Bool → ℝ≥0∞)

/-- **The share product of a pass/stop chain**: `β_n = ∏_{i<n} m(p_i)/k_i`, the pass shares over
the reference counts, multiplied down to level `n`. JUNK VALUES: a factor reads `0` at an infinite
share, and at `k_i = 0`. -/
def passStopShareProduct (n : ℕ) : ℝ := ∏ i ∈ range n, (m i true).toReal / k i true

/-- **The pass resistance of level `n`**: the pass production's charge over its share times the
share product, `ρ_n = γ(p_n)/(m(p_n)·β_n)`. JUNK VALUE: `0` when the pass share or the share product
reads `0`. -/
def passStopPassResistance (n : ℕ) : ℝ :=
  γ n true / ((m n true).toReal * passStopShareProduct k m n)

/-- **The stop conductance of level `n`**: the share product times the terminal production's share
over its charge, `g_n = β_n·m(a_n)/γ(a_n)`. JUNK VALUE: `0` when the charge of the terminal
production is `0`; its share reads `0` where it is infinite. -/
def passStopStopConductance (n : ℕ) : ℝ :=
  passStopShareProduct k m n * ((m n false).toReal / γ n false)

variable {k γ m}

theorem passStopShareProduct_pos (hk1 : ∀ n, k n true ≠ 0) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (n : ℕ) : 0 < passStopShareProduct k m n := by
  refine Finset.prod_pos fun i _ => div_pos ?_ ?_
  · exact ENNReal.toReal_pos (hm i true).1.ne' (hm i true).2
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hk1 i))

theorem passStopPassResistance_nonneg (n : ℕ) : 0 ≤ passStopPassResistance k γ m n := by
  unfold passStopPassResistance passStopShareProduct
  positivity

theorem passStopStopConductance_nonneg (n : ℕ) : 0 ≤ passStopStopConductance k γ m n := by
  unfold passStopStopConductance passStopShareProduct
  positivity

/-- **A solved charge in the chain's units solves the series–parallel recurrence**: with
`X_n = x(R_n)/β_n`, `(X_n)⁻¹ = g_n + (ρ_n + X_{n+1})⁻¹`, with `β` the share product, `ρ` the pass
resistances and `g` the stop conductances. Here the chain is a pass/stop chain, the shares are
positive and finite and the charge is positive. -/
theorem IsSolvedCharge.passStop_seriesParallel (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x) (n : ℕ) :
    ((x n).toReal / passStopShareProduct k m n)⁻¹ =
      passStopStopConductance k γ m n +
        (passStopPassResistance k γ m n +
          (x (n + 1)).toReal / passStopShareProduct k m (n + 1))⁻¹ := by
  have hβ := passStopShareProduct_pos hk1 hm n
  have hA : 0 < (m n false).toReal := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
  have hB : 0 < (m n true).toReal := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hK : (0 : ℝ) < k n true := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hk1 n))
  have hCf : (0 : ℝ) < γ n false := hγ n false
  have hCt : (0 : ℝ) < γ n true := hγ n true
  have ht : 0 ≤ (x (n + 1)).toReal := ENNReal.toReal_nonneg
  have hD : 0 < (γ n true : ℝ) + k n true * (x (n + 1)).toReal := by positivity
  have hrec := toReal_passStop_eq hk hγ hm hx n
  have hxn : 0 < (x n).toReal := ENNReal.toReal_pos (hx.pos n).ne' (hx.ne_top n)
  have hβs : passStopShareProduct k m (n + 1) =
      passStopShareProduct k m n * ((m n true).toReal / k n true) := by
    unfold passStopShareProduct
    rw [Finset.prod_range_succ]
  rw [hβs, hrec, passStopStep_eq (by positivity) hB hD]
  unfold passStopStopConductance passStopPassResistance
  field_simp

/-- **The chain bound**: for any two solved charges `x`, `x′` of a pass/stop chain and every `N`,
`(1/x(R_0) − 1/x′(R_0))·Σ_{n<N} ρ_n ≤ 1` and `(x′(R_0) − x(R_0))·Σ_{n<N} g_n ≤ 1`, with `ρ` the pass
resistances and `g` the stop conductances. Here the shares are positive and finite and the charge is
positive. -/
theorem IsSolvedCharge.passStop_chain_bound (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x x' : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hx' : (chain (fun _ => Bool) k).IsSolvedCharge γ m x') (N : ℕ) :
    ((x 0).toReal⁻¹ - (x' 0).toReal⁻¹) * ∑ n ∈ range N, passStopPassResistance k γ m n ≤ 1 ∧
      ((x' 0).toReal - (x 0).toReal) * ∑ n ∈ range N, passStopStopConductance k γ m n ≤ 1 := by
  have hpos : ∀ (y : ℕ → ℝ≥0∞), (chain (fun _ => Bool) k).IsSolvedCharge γ m y →
      ∀ n, 0 < (y n).toReal / passStopShareProduct k m n := fun y hy n =>
    div_pos (ENNReal.toReal_pos (hy.pos n).ne' (hy.ne_top n)) (passStopShareProduct_pos hk1 hm n)
  have h := seriesParallel_inv_sub_inv_bound passStopPassResistance_nonneg
    passStopStopConductance_nonneg (hpos x hx) (hpos x' hx')
    (hx.passStop_seriesParallel hk hk1 hγ hm) (hx'.passStop_seriesParallel hk hk1 hγ hm) N
  simpa [passStopShareProduct] using h

/-- **A divergent sum of pass resistances gives one solved charge**: on a pass/stop chain with
`Σ_n ρ_n = ∞`, any two solved charges are equal. Here the shares are positive and finite and the
charge is positive. -/
theorem IsSolvedCharge.eq_of_not_summable_passStopPassResistance (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hs : ¬ Summable (passStopPassResistance k γ m)) {x x' : ℕ → ℝ≥0∞}
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hx' : (chain (fun _ => Bool) k).IsSolvedCharge γ m x') : x = x' := by
  have hpos : ∀ (y : ℕ → ℝ≥0∞), (chain (fun _ => Bool) k).IsSolvedCharge γ m y →
      ∀ n, 0 < (y n).toReal / passStopShareProduct k m n := fun y hy n =>
    div_pos (ENNReal.toReal_pos (hy.pos n).ne' (hy.ne_top n)) (passStopShareProduct_pos hk1 hm n)
  have h := seriesParallel_apply_zero_eq_of_not_summable_resistance
    passStopPassResistance_nonneg passStopStopConductance_nonneg (hpos x hx) (hpos x' hx')
    (hx.passStop_seriesParallel hk hk1 hγ hm) (hx'.passStop_seriesParallel hk hk1 hγ hm) hs
  simp only [passStopShareProduct, Finset.range_zero, Finset.prod_empty, div_one] at h
  exact hx.eq_of_apply_zero_eq_passStop hk hk1 hγ hm hx'
    ((ENNReal.toReal_eq_toReal_iff' (hx.ne_top 0) (hx'.ne_top 0)).mp h)

/-- **A divergent sum of stop conductances gives one solved charge**: on a pass/stop chain with
`Σ_n g_n = ∞`, any two solved charges are equal. Here the shares are positive and finite and the
charge is positive. -/
theorem IsSolvedCharge.eq_of_not_summable_passStopStopConductance (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hs : ¬ Summable (passStopStopConductance k γ m)) {x x' : ℕ → ℝ≥0∞}
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hx' : (chain (fun _ => Bool) k).IsSolvedCharge γ m x') : x = x' := by
  have hpos : ∀ (y : ℕ → ℝ≥0∞), (chain (fun _ => Bool) k).IsSolvedCharge γ m y →
      ∀ n, 0 < (y n).toReal / passStopShareProduct k m n := fun y hy n =>
    div_pos (ENNReal.toReal_pos (hy.pos n).ne' (hy.ne_top n)) (passStopShareProduct_pos hk1 hm n)
  have h := seriesParallel_apply_zero_eq_of_not_summable_conductance
    passStopPassResistance_nonneg passStopStopConductance_nonneg (hpos x hx) (hpos x' hx')
    (hx.passStop_seriesParallel hk hk1 hγ hm) (hx'.passStop_seriesParallel hk hk1 hγ hm) hs
  simp only [passStopShareProduct, Finset.range_zero, Finset.prod_empty, div_one] at h
  exact hx.eq_of_apply_zero_eq_passStop hk hk1 hγ hm hx'
    ((ENNReal.toReal_eq_toReal_iff' (hx.ne_top 0) (hx'.ne_top 0)).mp h)

end PassStop

end CountableSkeleton

end PricedGrammars
