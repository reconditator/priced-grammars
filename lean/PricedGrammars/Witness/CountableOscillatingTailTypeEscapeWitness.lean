/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableOscillatingTailLogOrderWitness
import PricedGrammars.Classical.NonnegKernel.PointMassAction
import PricedGrammars.Countable.GenerationEvents
import PricedGrammars.Witness.CountableOscillatingTailDepthWitness
import PricedGrammars.Witness.CountableOscillatingTailRatesWitness

/-!
# The oscillating tail: the expected type shares of a deep node escape, so no limit direction

On the law of `PricedGrammars.Witness.CountableOscillatingTailWitness`, from `R_0`: for every
rule `S`, the expected number of type-`S` nodes at depth `k` is `o(Tl_k)` — the row
`k ↦ (M^k)(R_0, S)` obeys the climbing rule with an initial vector vanishing beyond `S`, so the
renewal at `R_0` drives it to zero against the tail — while `Q(Z_k ≠ 0) ~ c·Tl_k`. Hence, given
survival, the expected number of type-`S` nodes at depth `k` tends to zero at every rule, and so
does the expected share `Z_k(S)/|Z_k|`: no probability vector on the rules is the limit of the
conditioned type shares. The expected share of every fixed rule at a deep node tends to zero.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.OscillatingTailWitness`.

* `tendsto_lintegral_generationVector_div` — for every rule `S`,
  `𝔼[Z_k(S)]/Q(Z_k ≠ 0) → 0`.
* `not_exists_limit_direction` — no `w` with `Σ_S w(S) = 1` has
  `𝔼[Z_k(S)/|Z_k| ; Z_k ≠ 0]/Q(Z_k ≠ 0) → w(S)` at every rule `S`.
* `tabooRatio_succ_eq` — `tabooRatio (n+1) = 2·Π_{j ≤ n}(1 − δ_j)`: the climb ratio of the
  logarithmic-order reading is the product of `OscillatingTailWitness.prod_oscMean_eq`.
* `tendsto_prod_one_sub_returnFraction_limitRatio` — `Π_{j < n}(1 − δ_j) → limitRatio / 2`: the
  product limit of the depth reading is half the limit ratio of the logarithmic-order reading.

## Modeling decisions

* `Z_k(S)` is the `k`-th generation of the derivation tree under the production array of the
  law (`MarkedGaltonWatson.generationVector`), `|Z_k|` the size of generation `k`; the conditioned
  quantities are ratios to `Q(Z_k ≠ 0)`, all finite.
* A limit direction is read as the limit, rule by rule, of the conditioned expected type shares.

## Scope

A witness: one law, from `R_0`. The escape is shown for the expected counts and shares; no
almost-sure or in-law statement about the type of the deep node is made.

## Tags

witness, countable skeleton, oscillating tail, limit direction, type-resolved limit, renewal
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

open scoped ProductionSpace

/-- The climb ratio of the logarithmic-order reading is the product of the return fractions:
`tabooRatio (n+1) = 2·Π_{j ≤ n}(1 − δ_j)`. Here `δ_0 = 0` and `δ_j = rt_j/p_j`, at the
oscillating-tail law. -/
theorem tabooRatio_succ_eq (n : ℕ) :
    tabooRatio (n + 1) =
      2 * ∏ j ∈ range (n + 1), (1 - if j = 0 then 0 else ret j / pass j) := by
  have := tail_pos (n + 1)
  rw [tabooRatio, prod_oscMean_eq]
  field_simp

/-- **The infinite product of the return fractions is half the limit ratio**:
`Π_{j < n}(1 − δ_j) → q_∞/2`, so the positive limit of
`OscillatingTailWitness.exists_tendsto_prod_one_sub_returnFraction` is `limitRatio / 2`. Here
`δ_0 = 0` and `δ_j = rt_j/p_j`, at the oscillating-tail law. -/
theorem tendsto_prod_one_sub_returnFraction_limitRatio :
    Tendsto (fun n => ∏ j ∈ range n, (1 - if j = 0 then 0 else ret j / pass j)) atTop
      (𝓝 (limitRatio / 2)) := by
  have hq : Tendsto (fun k : ℕ => tabooRatio (k + 1)) atTop (𝓝 limitRatio) :=
    tendsto_atTop_ciInf (fun _ _ h => tabooRatio_antitone h) bddBelow_tabooRatio
  have h2 : Tendsto (fun k : ℕ => tabooRatio (k + 1) / 2) atTop (𝓝 (limitRatio / 2)) :=
    hq.div_const 2
  refine (tendsto_add_atTop_iff_nat 1).1 (h2.congr fun k => ?_)
  rw [tabooRatio_succ_eq]
  ring

theorem meanMatrix_pow_smul_le_one {y : ℕ → ℝ≥0∞} (hy : ∀ S, y S ≤ 1) (k n : ℕ) :
    (oscillating.meanMatrix oscLaw.rows ^ k • y) n ≤ 1 := by
  induction k generalizing n with
  | zero => simpa using hy n
  | succ k ih =>
    rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [if_true, add_zero]
      calc ENNReal.ofReal (oscMean 0) * _ ≤ ENNReal.ofReal (oscMean 0) * 1 := by gcongr; exact ih _
        _ ≤ 1 := by simp [oscMean]
    · rw [if_neg hn]
      calc _ ≤ ENNReal.ofReal (oscMean n) * 1 + ENNReal.ofReal (ret n) * 1 := by
            gcongr <;> exact ih _
        _ = ENNReal.ofReal (pass n) := by
            rw [mul_one, mul_one, ← ENNReal.ofReal_add (mean_pos n).le (ret_pos n).le]
            simp [oscMean, hn]
        _ ≤ 1 := ENNReal.ofReal_le_one.2 (pass_le_one n)

/-- **The expected type-`S` count from `R_0` is `o(Tl_k)`.** Here the law is the oscillating-tail
law. -/
theorem tendsto_meanMatrix_pow_apply_div_tail (S : ℕ) :
    Tendsto (fun k => ((oscillating.meanMatrix oscLaw.rows ^ k) 0 S).toReal / tail k) atTop
      (𝓝 0) := by
  obtain ⟨c, -, hclimb⟩ := exists_climb_constant
  set y : ℕ → ℝ≥0∞ := fun T => if T = S then 1 else 0 with hy_def
  have hy : ∀ T, y T ≤ 1 := fun T => by simp only [hy_def]; split_ifs <;> simp
  set X : ℕ → ℕ → ℝ := fun k n => ((oscillating.meanMatrix oscLaw.rows ^ k • y) n).toReal
  have hfin : ∀ k n, (oscillating.meanMatrix oscLaw.rows ^ k • y) n ≠ ⊤ := fun k n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (meanMatrix_pow_smul_le_one hy k n)
  have h0 : Tendsto (fun n => X 0 (n + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop S] with n hn
    simp [X, hy_def, show n + 1 ≠ S by omega]
  have hs : ∀ k n, X (k + 1) (n + 1) = oscMean (n + 1) * X k (n + 1 + 1) + ret (n + 1) * X k 0 :=
    fun k n => by
      simp only [X]
      rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply, if_neg (Nat.succ_ne_zero n),
        ENNReal.toReal_add (by finiteness [hfin k (n + 1 + 1)]) (by finiteness [hfin k 0]),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mean_pos _).le,
        ENNReal.toReal_ofReal (ret_pos _).le]
  have hq : ∀ k, X (k + 1) 0 = X k 1 - 0 := fun k => by
    simp only [X, sub_zero]
    rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply]
    simp [oscMean]
  have := hclimb X (fun _ => 0) 0 h0 hs hq (by simp)
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  simp only [X, hy_def]
  rw [NonnegKernel.smul_ite_eq_apply]

/-- **Given survival, the expected number of type-`S` nodes at depth `k` tends to zero**, at every
rule `S`, from `R_0`. Every expectation is at most one (`meanMatrix_pow_smul_le_one`), so none is an
infinite value read as `0`. Here the law is the oscillating-tail law. -/
theorem tendsto_lintegral_generationVector_div (S : ℕ) :
    Tendsto (fun k : ℕ =>
      (∫⁻ ω, (generationVector oscillating.mult k 0 ω S : ℝ≥0∞) ∂oscLaw.productionArrayLaw).toReal /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hu, -⟩ := exists_tendsto_depthTail_div_tail
  have h := (tendsto_meanMatrix_pow_apply_div_tail S).div hu hc.ne'
  rw [zero_div] at h
  refine h.congr fun k => ?_
  rw [lintegral_generationVector_mult, toReal_productionArrayLaw_generation_ne_empty]
  have := tail_pos k
  simp only [Pi.div_apply]
  field_simp

/-- **No limit direction**: from `R_0`, no `w` with `Σ_S w(S) = 1` is the limit, at every rule `S`,
of the conditioned expected type shares `𝔼[Z_k(S)/|Z_k| ; Z_k ≠ 0]/Q(Z_k ≠ 0)`. Here the law is the
oscillating-tail law. -/
theorem not_exists_limit_direction :
    ¬ ∃ w : ℕ → ℝ, HasSum w 1 ∧ ∀ S : ℕ, Tendsto (fun k : ℕ =>
      (∫⁻ ω in {ω | generation oscillating.mult k 0 ω ≠ ∅},
          (generationVector oscillating.mult k 0 ω S : ℝ≥0∞) /
            (generation oscillating.mult k 0 ω).card ∂oscLaw.productionArrayLaw).toReal /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal)
      atTop (𝓝 (w S)) := by
  rintro ⟨w, hw, hlim⟩
  have hw0 : ∀ S, w S = 0 := fun S => by
    refine tendsto_nhds_unique (hlim S) (squeeze_zero (fun k => div_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (fun k => ?_) (tendsto_lintegral_generationVector_div S))
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) ENNReal.toReal_nonneg
    · rw [lintegral_generationVector_mult]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
        have := meanMatrix_pow_smul_le_one (y := fun T => if T = S then 1 else 0)
          (fun T => by split_ifs <;> simp) k 0
        rwa [NonnegKernel.smul_ite_eq_apply] at this)
    · refine (setLIntegral_mono' (measurableSet_generation_mem k 0 fun t => t ≠ ∅)
        fun ω hω => ?_).trans (setLIntegral_le_lintegral _ _)
      have hc : (1 : ℝ≥0∞) ≤ (generation oscillating.mult k 0 ω).card := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hω)
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hc)
  have : w = 0 := funext hw0
  rw [this] at hw
  exact zero_ne_one (hw.unique hasSum_zero).symm

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars
