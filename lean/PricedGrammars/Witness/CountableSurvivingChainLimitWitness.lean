/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableKerstingChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainSurvivalBound

/-!
# Witness: the depth law of a critical chain needs finishing

On a chain grammar with at most `bd` references per production, no vanishing chain mean and
`1/μ_n = o(K_n)` (`μ_n` the products of the chain means, `K_n` Kersting's sum), the depth law
`Q(a node at depth n)·K_n → 2` holds for a law that finishes
(`CountableSkeleton.chain_tendsto_one_sub_heightMass_mul_kerstingSum`). Finishing cannot be dropped:
on the branching chain `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` the law `(1/4, 3/4)` at every level has every
other hypothesis, does not finish, and `Q(a node at depth n)·K_n ≤ 3/2` at every `n ≥ 1`.

## Main definitions

* `CountableSkeleton.KerstingChainWitness.threeQuarterLaw` — the law `(1/4, 3/4)` at every level of
  `CountableSkeleton.KerstingChainWitness.binaryChain`.

## Main results

* `CountableSkeleton.KerstingChainWitness.threeQuarterLaw_not_tendsto_two` — at most two references
  per production, chain means `3/2`, `1/μ_n = o(K_n)`, no finishing,
  `Q(a node at depth n)·K_n ≤ 3/2` for `n ≥ 1`, and `Q(a node at depth n)·K_n` does not tend to `2`.

## Modeling decisions

* The skeleton is productive: every rule has the terminal production `ε`, of probability `1/4`.
* `K_n` is read from `R_0`; here `K_n = 2(1 − (2/3)^n)`, which stays below `2`.

## Scope

* One witness. The limit of `Q(a node at depth n)·K_n` is not computed; only the bound is stated.

## Tags

witness, countable skeleton, chain grammar, Kersting, finishing, depth law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace KerstingChainWitness

/-- The rows `(1/4, 3/4)` as reals: `3/4` at the branching production. -/
def threeQuarterRow (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

theorem threeQuarterRow_nonneg (b : Bool) : 0 ≤ threeQuarterRow b := by
  cases b <;> norm_num [threeQuarterRow]

/-- **The law** `(1/4, 3/4)` at every level of the branching chain. -/
def threeQuarterLaw : binaryChain.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun b => ENNReal.ofReal (threeQuarterRow b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (threeQuarterRow_nonneg _)
      (threeQuarterRow_nonneg _)]
    norm_num [threeQuarterRow])

theorem threeQuarterLaw_rows (n : ℕ) (b : Bool) :
    threeQuarterLaw.rows n b = ENNReal.ofReal (threeQuarterRow b) := rfl

/-- Every chain mean of the law `(1/4, 3/4)` on the branching chain is `3/2`. -/
theorem chainMean_threeQuarterLaw (n : ℕ) :
    chainMean (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows n =
      ENNReal.ofReal (3 / 2) := by
  rw [chainMean, tsum_bool]
  simp only [threeQuarterLaw_rows, threeQuarterRow]
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The second factorial moment of the number of references is `3/2` at every level under the law
`(1/4, 3/4)` on the branching chain. -/
theorem secondFactorialMoment_threeQuarterLaw (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment
      (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) n =
        ENNReal.ofReal (3 / 2) := by
  rw [secondFactorialMoment_chainRefCountLaw, tsum_bool]
  simp only [threeQuarterLaw_rows, threeQuarterRow]
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Kersting's sum from `R_0` of the law `(1/4, 3/4)` on the branching chain is
`K_n = 2(1 − (2/3)^n)`. -/
theorem kerstingSum_threeQuarterLaw (n : ℕ) :
    VaryingGaltonWatson.kerstingSum
      (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n =
        ENNReal.ofReal (2 * (1 - (2 / 3) ^ n)) := by
  rw [VaryingGaltonWatson.kerstingSum]
  simp_rw [mean_chainRefCountLaw, secondFactorialMoment_threeQuarterLaw, chainMean_threeQuarterLaw,
    prod_const, card_range]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (3 / 2) /
      (ENNReal.ofReal (3 / 2) ^ 2 * ENNReal.ofReal (3 / 2) ^ k) =
        ENNReal.ofReal (2 / 3 * (2 / 3) ^ k) := by
    intro k
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, inv_pow]
    field_simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← mul_sum]
  congr 1
  rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
  ring

/-- `1/μ_n = o(K_n)` at the law `(1/4, 3/4)` on the branching chain, `μ_n` the product of the first
`n` chain means and `K_n` Kersting's sum from `R_0`. -/
theorem tendsto_inv_prod_chainMean_div_threeQuarterLaw :
    Tendsto (fun n => (∏ i ∈ range n,
        chainMean (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows (0 + i))⁻¹ /
      VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n / (2 * (1 - (2 / 3) ^ n))) atTop (𝓝 0) := by
    have h := hpow.div ((hpow.const_sub 1).const_mul 2) (by norm_num)
    rw [zero_div] at h
    exact h
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (2 / 3 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  simp_rw [chainMean_threeQuarterLaw, prod_const, card_range]
  rw [kerstingSum_threeQuarterLaw, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by linarith)]
  congr 2
  rw [← inv_pow]
  norm_num

/-- On the branching chain at the law `(1/4, 3/4)` a node at depth `n ≥ 1` below any `R_m` has
probability at most `3/4`. -/
theorem one_sub_heightMass_threeQuarterLaw_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    1 - binaryChain.heightMass threeQuarterLaw.rows n m ≤ ENNReal.ofReal (3 / 4) := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h : ENNReal.ofReal (1 / 4) ≤ binaryChain.heightMass threeQuarterLaw.rows (n + 1) m := by
    rw [heightMass_eq_iterate, Function.iterate_succ_apply', chain_generatingMap_apply, tsum_bool]
    refine le_trans ?_ le_self_add
    simp only [threeQuarterLaw_rows, threeQuarterRow]
    simp
  refine (tsub_le_tsub_left h 1).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- **Finishing cannot be dropped from the depth law of a critical chain.** On the branching chain
`R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(1/4, 3/4)`: at most two references per production, every chain
mean `3/2`, `1/μ_n = o(K_n)`, the law does not finish, `Q(a node at depth n)·K_n ≤ 3/2` at every
`n ≥ 1`, so `Q(a node at depth n)·K_n` does not tend to `2`. Here `μ_n` is the product of the first
`n` chain means and `K_n` is Kersting's sum from `R_0`. -/
theorem threeQuarterLaw_not_tendsto_two :
    binaryChain.RefsBoundedBy 2 ∧
      (∀ n, chainMean (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows n =
        ENNReal.ofReal (3 / 2)) ∧
      Tendsto (fun n => (∏ i ∈ range n,
          chainMean (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows (0 + i))⁻¹ /
        VaryingGaltonWatson.kerstingSum
          (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n)
        atTop (𝓝 0) ∧
      ¬ binaryChain.IsFinishing threeQuarterLaw.rows ∧
      (∀ n, 1 ≤ n → (1 - binaryChain.heightMass threeQuarterLaw.rows n 0) *
        VaryingGaltonWatson.kerstingSum
          (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n ≤
            ENNReal.ofReal (3 / 2)) ∧
      ¬ Tendsto (fun n => (1 - binaryChain.heightMass threeQuarterLaw.rows n 0) *
        VaryingGaltonWatson.kerstingSum
          (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n)
        atTop (𝓝 2) := by
  have hle : ∀ n, 1 ≤ n → (1 - binaryChain.heightMass threeQuarterLaw.rows n 0) *
      VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n ≤
          ENNReal.ofReal (3 / 2) := fun n hn => by
    have hK : VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows) 0 n ≤
          ENNReal.ofReal 2 := by
      rw [kerstingSum_threeQuarterLaw]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0 : ℝ) ≤ (2 / 3) ^ n := by positivity
      linarith
    refine (mul_le_mul' (one_sub_heightMass_threeQuarterLaw_le hn 0) hK).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨refsBoundedBy_two, chainMean_threeQuarterLaw,
    tendsto_inv_prod_chainMean_div_threeQuarterLaw, ?_, hle, fun h => ?_⟩
  · refine chain_not_isFinishing_of_tendsto_one_lt threeQuarterLaw refsBoundedBy_two
      (L := ENNReal.ofReal (3 / 2)) ?_ (ENNReal.one_lt_ofReal.2 (by norm_num))
    rw [show chainMean (fun _ (b : Bool) => 2 * b.toNat) threeQuarterLaw.rows =
      fun _ => ENNReal.ofReal (3 / 2) from funext chainMean_threeQuarterLaw]
    exact tendsto_const_nhds
  · have h2 := le_of_tendsto h ((eventually_ge_atTop 1).mono hle)
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    norm_num at h2

end KerstingChainWitness

end CountableSkeleton

end PricedGrammars
