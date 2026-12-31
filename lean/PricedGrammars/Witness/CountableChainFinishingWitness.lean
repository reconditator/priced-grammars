/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries

/-!
# Witnesses for finishing by the chain means

Three laws on chains, each showing what the extinction criterion by the means
(`CountableSkeleton.chain_extinctionVector_eq_one_iff_tsum_inv_eq_top`) can and cannot say.

*End mean one decides nothing.* On the chain `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩`
(`endChain`) the law at `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))`, `0 ≤ c ≤ 5/2` (`endLaw`), has at
most two references per production, the stop floor `1/4`, chain means `1 + c/(k+5)` converging to
one, and its rows converge to `(1/4, 1/2, 1/4)`. The mean products grow like `k^c`, and the law
finishes iff `c ≤ 1`.

*The floor is needed.* The pass/stop law `PassStopChainsWitness.survivingLaw` (at most one reference
per production) has a divergent series of inverse mean products and survives; it has no stop floor.

*Finishing from the start is not finishing.* The law `startStopLaw` on `endChain` stops at `R_0`
with probability one and has rows `(1/4, 0, 3/4)` beyond: its series from `R_0` diverges and it
finishes from `R_0`, but it does not finish (it survives from `R_1`), so the criterion read at the
start needs nonvanishing chain means.

## Main definitions

* `CountableSkeleton.ChainFinishingWitness.endChain` — the chain with productions `ε`, `⟨R_{k+1}⟩`,
  `⟨R_{k+1}⟩⟨R_{k+1}⟩` at every level.
* `CountableSkeleton.ChainFinishingWitness.rowLaw` — the law of real rows on `endChain`.
* `CountableSkeleton.ChainFinishingWitness.endLaw` — the rows `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))`.
* `CountableSkeleton.ChainFinishingWitness.startStopLaw` — the rows `(1, 0, 0)` at `R_0` and
  `(1/4, 0, 3/4)` beyond.

## Main results

* `refsBoundedBy_two`, `hasStopFloor_rowLaw`, `chainMean_endLaw`,
  `tendsto_chainMean_endLaw`, `isPositiveLaw_endLaw` — the hypotheses of the criterion at
  `endLaw`, with chain means tending to one (strictly positive for `0 ≤ c < 5/2`).
* `isFinishing_endLaw_iff` — for `0 ≤ c ≤ 5/2`: `endLaw c` finishes iff `c ≤ 1`.
* `tsum_inv_prod_chainMean_survivingLaw`, `not_hasStopFloor_survivingLaw` — the surviving pass/stop
  law has a divergent series and no stop floor (`PassStopChainsWitness.not_isFinishing_survivingLaw`
  is its survival).
* `extinctionVector_startStopLaw_zero`, `tsum_inv_prod_chainMean_startStopLaw`,
  `not_isFinishing_startStopLaw` — the start reading fails without nonvanishing means.

## Modeling decisions

* Rows are real vectors on `Fin 3` read as `ENNReal.ofReal` values (`rowLaw`); production `i`
  references the next rule `i` times.
* The growth `Π_{i<k}(1 + c/(i+5))` is bracketed, not computed: above by `(k+5)/5` for `c ≤ 1` and
  below by `((k+8)/8)^c` for `c ≤ 3`, by the logarithm bounds `1 − 1/x ≤ log x ≤ x − 1`.

## Scope

* The end-mean-one family is stated for `0 ≤ c ≤ 5/2` only; strict positivity is proved for
  `0 ≤ c < 5/2` (`CountableSkeleton.ChainFinishingWitness.isPositiveLaw_endLaw`). Its
  conditioned law (for `c > 1`) is not built.
* No probability is computed: the survival statements are `q < 1` and `q ≠ 1`, without values.

## Tags

countable skeleton, chain grammar, varying environment, critical, witness
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainFinishingWitness

/-- **The chain `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩`**: production `i : Fin 3` of `R_k`
references `R_{k+1}` exactly `i` times. -/
abbrev endChain : CountableSkeleton ℕ := chain (fun _ => Fin 3) fun _ i => i.val

/-- **The law of real rows** `r k` on `endChain`. -/
def rowLaw (r : ℕ → Fin 3 → ℝ) (hr : ∀ k i, 0 ≤ r k i) (h1 : ∀ k, ∑ i, r k i = 1) :
    endChain.ProperLaw where
  productionLaw k := PMF.ofFintype (fun i => ENNReal.ofReal (r k i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hr k i, h1 k, ENNReal.ofReal_one])

section RowLaw

variable {r : ℕ → Fin 3 → ℝ} {hr : ∀ k i, 0 ≤ r k i} {h1 : ∀ k, ∑ i, r k i = 1}

theorem rowLaw_rows (k : ℕ) (i : Fin 3) : (rowLaw r hr h1).rows k i = ENNReal.ofReal (r k i) :=
  rfl

/-- **At most two references per production** on `endChain`. -/
theorem refsBoundedBy_two : endChain.RefsBoundedBy 2 :=
  chain_refsBoundedBy_iff.mpr fun _ i => by omega

theorem chainMean_rowLaw (k : ℕ) :
    chainMean (fun _ i => i.val) (rowLaw r hr h1).rows k = ENNReal.ofReal (r k 1 + 2 * r k 2) := by
  rw [chainMean, tsum_fintype, Fin.sum_univ_three]
  simp only [rowLaw_rows, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, mul_zero,
    zero_add, Nat.cast_one, mul_one]
  rw [ENNReal.ofReal_add (hr k 1) (by linarith [hr k 2]), ENNReal.ofReal_mul (by norm_num),
    mul_comm (ENNReal.ofReal 2)]
  norm_num

theorem terminalShare_rowLaw (k : ℕ) :
    endChain.terminalShare (rowLaw r hr h1).rows k = ENNReal.ofReal (r k 0) := by
  rw [← chainRefCountLaw_zero, chainRefCountLaw, tsum_fintype, Fin.sum_univ_three]
  simp
  rfl

/-- A row law with stop probability at least `c₀ > 0` at every rule has a stop floor. -/
theorem hasStopFloor_rowLaw {c₀ : ℝ} (hc₀ : 0 < c₀) (hstop : ∀ k, c₀ ≤ r k 0) :
    endChain.HasStopFloor (rowLaw r hr h1).rows :=
  ⟨ENNReal.ofReal c₀, ENNReal.ofReal_pos.mpr hc₀, fun k => by
    rw [terminalShare_rowLaw]; exact ENNReal.ofReal_le_ofReal (hstop k)⟩

end RowLaw

/-! ### End mean one -/

/-- The rows `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))`. -/
def endRow (c : ℝ) (k : ℕ) : Fin 3 → ℝ := ![1 / 4, 1 / 2 - c / (k + 5), 1 / 4 + c / (k + 5)]

theorem endRow_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 5 / 2) (k : ℕ) (i : Fin 3) :
    0 ≤ endRow c k i := by
  have hk : (5 : ℝ) ≤ k + 5 := by linarith [k.cast_nonneg (α := ℝ)]
  have h : c / (k + 5) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  fin_cases i <;> simp [endRow] <;> nlinarith [div_nonneg hc0 (show (0 : ℝ) ≤ k + 5 by linarith)]

/-- **The end-mean-one law** at `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))`, `0 ≤ c ≤ 5/2`. -/
def endLaw (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 5 / 2) : endChain.ProperLaw :=
  rowLaw (endRow c) (endRow_nonneg hc0 hc1) fun k => by
    simp only [endRow, Fin.sum_univ_three, Matrix.cons_val]; ring

section EndMeanOne

variable {c : ℝ} {hc0 : 0 ≤ c} {hc1 : c ≤ 5 / 2}

/-- The chain mean of `endLaw c` at `R_k` is `1 + c/(k+5)`. -/
theorem chainMean_endLaw (k : ℕ) :
    chainMean (fun _ i => i.val) (endLaw c hc0 hc1).rows k = ENNReal.ofReal (1 + c / (k + 5)) := by
  rw [endLaw, chainMean_rowLaw]
  congr 1
  simp only [endRow, Matrix.cons_val]
  ring

/-- The chain means of `endLaw c` tend to one. -/
theorem tendsto_chainMean_endLaw :
    Tendsto (chainMean (fun _ i => i.val) (endLaw c hc0 hc1).rows) atTop (𝓝 1) := by
  rw [show chainMean (fun _ i => i.val) (endLaw c hc0 hc1).rows =
      fun k : ℕ => ENNReal.ofReal (1 + c / (k + 5)) from funext chainMean_endLaw,
    ← ENNReal.ofReal_one]
  refine ENNReal.tendsto_ofReal ?_
  have h : Tendsto (fun k : ℕ => c / ((k : ℝ) + 5)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)
  simpa using h.const_add 1

/-- The rows of `endLaw c` tend to `(1/4, 1/2, 1/4)`. -/
theorem tendsto_rows_endLaw (i : Fin 3) :
    Tendsto (fun k => (endLaw c hc0 hc1).rows k i) atTop
      (𝓝 (ENNReal.ofReal (![1 / 4, 1 / 2, 1 / 4] i))) := by
  change Tendsto (fun k => ENNReal.ofReal (endRow c k i)) _ _
  refine ENNReal.tendsto_ofReal ?_
  have h : Tendsto (fun k : ℕ => c / ((k : ℝ) + 5)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)
  fin_cases i
  · simp [endRow]
  · simpa [endRow] using h.const_sub (1 / 2 : ℝ)
  · simpa [endRow] using h.const_add (1 / 4 : ℝ)

theorem hasStopFloor_endLaw : endChain.HasStopFloor (endLaw c hc0 hc1).rows :=
  hasStopFloor_rowLaw (c₀ := 1 / 4) (by norm_num) fun k => by simp [endRow]

/-- For `0 ≤ c < 5/2` the end-mean-one law is strictly positive. -/
theorem isPositiveLaw_endLaw (hc1' : c < 5 / 2) :
    IsPositiveLaw (endLaw c hc0 hc1) := fun k i => by
  change 0 < ENNReal.ofReal (endRow c k i)
  have hk : (5 : ℝ) ≤ k + 5 := by linarith [k.cast_nonneg (α := ℝ)]
  have h : c / (k + 5) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h0 : 0 ≤ c / (k + 5) := div_nonneg hc0 (by linarith)
  fin_cases i <;> simp [endRow] <;> linarith

/-- The mean products of `endLaw c` are at most `(k+5)/5` when `0 ≤ c ≤ 1`. -/
theorem prod_le_of_le_one (hc0 : 0 ≤ c) (hc : c ≤ 1) (k : ℕ) :
    ∏ i ∈ range k, (1 + c / ((i : ℝ) + 5)) ≤ (k + 5) / 5 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ]
    have hk : (0 : ℝ) < k + 5 := by positivity
    calc (∏ i ∈ range k, (1 + c / ((i : ℝ) + 5))) * (1 + c / (k + 5))
        ≤ (k + 5) / 5 * (1 + 1 / (k + 5)) :=
          mul_le_mul ih (by gcongr) (by positivity) (by positivity)
      _ = ((k + 1 : ℕ) + 5) / 5 := by field_simp; push_cast; ring

/-- The mean products of `endLaw c` are at least `((k+8)/8)^c` when `0 ≤ c ≤ 3`. -/
theorem rpow_le_prod (hc0 : 0 ≤ c) (hc : c ≤ 3) (k : ℕ) :
    (((k : ℝ) + 8) / 8) ^ c ≤ ∏ i ∈ range k, (1 + c / ((i : ℝ) + 5)) := by
  have hpos : ∀ k, 0 < ∏ i ∈ range k, (1 + c / ((i : ℝ) + 5)) := fun k =>
    prod_pos fun i _ => by positivity
  have hlog : ∀ k : ℕ, c * Real.log (((k : ℝ) + 8) / 8) ≤
      Real.log (∏ i ∈ range k, (1 + c / ((i : ℝ) + 5))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, Real.log_mul (hpos k).ne' (by positivity)]
      have hk : (0 : ℝ) < k + 8 := by positivity
      have h1 : Real.log ((((k + 1 : ℕ) : ℝ) + 8) / 8) =
          Real.log (((k : ℝ) + 8) / 8) + Real.log ((k + 9) / (k + 8)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; push_cast; field_simp; ring
      have h2 : Real.log (((k : ℝ) + 9) / (k + 8)) ≤ 1 / (k + 8) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k + 9) / (k + 8) by positivity)
        have e : ((k : ℝ) + 9) / (k + 8) - 1 = 1 / (k + 8) := by field_simp; ring
        linarith
      have h3 : c / (k + 5 + c) ≤ Real.log (1 + c / (k + 5)) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + c / (k + 5) by positivity)
        have e : 1 - (1 + c / ((k : ℝ) + 5))⁻¹ = c / (k + 5 + c) := by field_simp; ring
        linarith
      have h4 : c * (1 / ((k : ℝ) + 8)) ≤ c / (k + 5 + c) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hc0 (by positivity) (by linarith)
      rw [h1, mul_add]
      nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_log (hpos k)]
  exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlog k)

/-- **End mean one decides nothing**: for `0 ≤ c ≤ 5/2` the end-mean-one law finishes iff
`c ≤ 1` (its mean products grow like `k^c`). -/
theorem isFinishing_endLaw_iff (hc0 : 0 ≤ c) (hc1 : c ≤ 5 / 2) :
    endChain.IsFinishing (endLaw c hc0 hc1).rows ↔ c ≤ 1 := by
  have hm : ∀ k : ℕ, 0 < 1 + c / ((k : ℝ) + 5) := fun k => by positivity
  rw [chain_isFinishing_iff_tsum_inv_eq_top (endLaw c hc0 hc1) refsBoundedBy_two
    hasStopFloor_endLaw fun k => by
      rw [chainMean_endLaw]; exact (ENNReal.ofReal_pos.mpr (hm k)).ne']
  set μ : ℕ → ℝ := fun j => ∏ i ∈ range j, (1 + c / ((i : ℝ) + 5)) with hμ
  have hμpos : ∀ j, 0 < μ j := fun j => prod_pos fun i _ => hm i
  have hterm : ∀ j, (∏ i ∈ range j, chainMean (fun _ i => i.val) (endLaw c hc0 hc1).rows i)⁻¹ =
      ENNReal.ofReal (1 / μ j) := fun j => by
    simp_rw [chainMean_endLaw]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (hm i).le, one_div,
      ENNReal.ofReal_inv_of_pos (hμpos j)]
  simp_rw [hterm]
  have hf0 : ∀ j, 0 ≤ 1 / μ j := fun j => (one_div_pos.mpr (hμpos j)).le
  by_cases hc : c ≤ 1
  · simp only [hc, iff_true]
    by_contra hne
    have hs : Summable fun j => 1 / μ j := by
      have := ENNReal.summable_toReal hne
      simpa only [ENNReal.toReal_ofReal (hf0 _)] using this
    have hharm : Summable fun j : ℕ => 1 / ((j + 5 : ℕ) : ℝ) := by
      refine hs.of_nonneg_of_le (fun j => by positivity) fun j => ?_
      have hle := prod_le_of_le_one hc0 hc j
      rw [one_div_le_one_div (by positivity) (hμpos j)]
      push_cast
      linarith
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 5).mp hharm)
  · simp only [hc, iff_false]
    have hc' : 1 < c := not_le.mp hc
    have hg : Summable fun j : ℕ => (8 : ℝ) ^ c * ((((j + 8 : ℕ) : ℝ)) ^ c)⁻¹ :=
      ((summable_nat_add_iff 8).mpr (Real.summable_nat_rpow_inv.mpr hc')).mul_left _
    have hs : Summable fun j => 1 / μ j := by
      refine hg.of_nonneg_of_le hf0 fun j => ?_
      have hle := rpow_le_prod hc0 (by linarith) j
      rw [Real.div_rpow (by positivity) (by norm_num)] at hle
      have hpos : 0 < (((j : ℝ) + 8)) ^ c := by positivity
      rw [one_div, ← div_eq_mul_inv]
      push_cast
      rw [inv_le_comm₀ (hμpos j) (by positivity), inv_div]
      exact hle
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs]
    exact ENNReal.ofReal_ne_top

end EndMeanOne

/-! ### The floor is needed -/

/-- The surviving pass/stop law has a divergent series of inverse mean products. -/
theorem tsum_inv_prod_chainMean_survivingLaw :
    ∑' j, (∏ i ∈ range j, chainMean (fun _ b => b.toNat)
      PassStopChainsWitness.survivingLaw.rows i)⁻¹ = ⊤ := by
  have hle : ∀ j, (1 : ℝ≥0∞) ≤ (∏ i ∈ range j, chainMean (fun _ b => b.toNat)
      PassStopChainsWitness.survivingLaw.rows i)⁻¹ := fun j =>
    ENNReal.one_le_inv.mpr (prod_le_one' fun i _ =>
      chainMean_le_one_of_linear _ (fun _ b => Bool.toNat_le b) i)
  exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
    (ENNReal.tsum_le_tsum hle))

/-- The surviving pass/stop law has no stop floor: it stops at `R_n` with probability
`4^{−(n+1)}`. -/
theorem not_hasStopFloor_survivingLaw :
    ¬ passStop.HasStopFloor PassStopChainsWitness.survivingLaw.rows := by
  rintro ⟨c, hc, hcR⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hc.ne'
  have h := hcR n
  rw [PassStopChainsWitness.terminalShare_passStop, PassStopChainsWitness.survivingLaw,
    PassStopChainsWitness.passLaw_rows] at h
  simp only [Bool.false_eq_true, if_false, sub_sub_cancel] at h
  have h4 : ENNReal.ofReal ((4 : ℝ) ^ (n + 1))⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.inv_le_inv.mpr ?_
    have : (n : ℝ≥0∞) ≤ ((4 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    simpa using this
  exact absurd (h.trans h4) (not_le.mpr hn)

/-! ### Finishing from the start is not finishing -/

/-- The rows `(1, 0, 0)` at `R_0` and `(1/4, 0, 3/4)` beyond. -/
def startRow (k : ℕ) : Fin 3 → ℝ := if k = 0 then ![1, 0, 0] else ![1 / 4, 0, 3 / 4]

/-- **The law that stops at the start**: rows `(1, 0, 0)` at `R_0` and `(1/4, 0, 3/4)` beyond. -/
def startStopLaw : endChain.ProperLaw :=
  rowLaw startRow (fun k i => by unfold startRow; split_ifs <;> fin_cases i <;> norm_num)
    fun k => by
      unfold startRow
      split_ifs <;> simp [Fin.sum_univ_three]
      norm_num

theorem chainMean_startStopLaw_zero :
    chainMean (fun _ i => i.val) startStopLaw.rows 0 = 0 := by
  rw [startStopLaw, chainMean_rowLaw]; simp [startRow]

theorem chainMean_startStopLaw_succ (k : ℕ) :
    chainMean (fun _ i => i.val) startStopLaw.rows (k + 1) = ENNReal.ofReal (3 / 2) := by
  rw [startStopLaw, chainMean_rowLaw]; congr 1; simp [startRow]; norm_num

/-- The series of inverse mean products of `startStopLaw` diverges from `R_0`. -/
theorem tsum_inv_prod_chainMean_startStopLaw :
    ∑' j, (∏ i ∈ range j, chainMean (fun _ i => i.val) startStopLaw.rows i)⁻¹ = ⊤ :=
  top_unique (le_trans (by simp [chainMean_startStopLaw_zero]) (ENNReal.le_tsum 1))

/-- `startStopLaw` finishes from `R_0`. -/
theorem extinctionVector_startStopLaw_zero :
    endChain.extinctionVector startStopLaw.rows 0 = 1 := by
  refine (chain_extinctionVector_eq_one_iff_tsum_inv_eq_top startStopLaw refsBoundedBy_two
    (hasStopFloor_rowLaw (c₀ := 1 / 4) (by norm_num) fun k => ?_) 0).mpr ?_
  · unfold startRow; split_ifs <;> norm_num
  · simpa using tsum_inv_prod_chainMean_startStopLaw

/-- **`startStopLaw` does not finish**: it survives from `R_1`. -/
theorem not_isFinishing_startStopLaw : ¬ endChain.IsFinishing startStopLaw.rows := fun h => by
  have hlt := chain_extinctionVector_lt_one_of_tsum_inv_ne_top startStopLaw refsBoundedBy_two 1
    (by
      have e : ∀ j, (∏ i ∈ range j, chainMean (fun _ i => i.val) startStopLaw.rows (1 + i))⁻¹ =
          (ENNReal.ofReal (3 / 2))⁻¹ ^ j := fun j => by
        simp_rw [add_comm 1, chainMean_startStopLaw_succ]
        rw [prod_const, card_range, ENNReal.inv_pow]
      simp_rw [e]
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr ?_)).ne'
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  rw [show endChain.extinctionVector startStopLaw.rows 1 = 1 from congrFun h 1] at hlt
  exact lt_irrefl _ hlt

end ChainFinishingWitness

end CountableSkeleton

end PricedGrammars
