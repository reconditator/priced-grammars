/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Witness.CountableLapsInfiniteSizeWitness
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GlobalRateFactorization

/-!
# Laps' forced law of infinite expected size: the caller's law, exactly

On the witness skeleton `CountableSkeleton.LapsInfiniteSizeWitness.skeleton`
(`H → h | ⟨T_0⟩`, `T_d → ⟨E_d⟩ | ⟨T_{d+1}⟩`, `E_d → e | ⟨V_{d,0}⟩`, the ladder `V_{d,i}` of `2^d`
rungs back to `H`) at the caller's law (`(1/2, 1/2)` at `H` and `T_d`, `(1 − 4^{−(d+1)},
4^{−(d+1)})` at `E_d`), a pass from `H` (the nodes below an `H`-node reached without passing
through `H` again) holds `31/12` nodes in expectation and comes back to `H` with mass `1/14`; so
the expected size from `H` is `(31/12)/(1 − 1/14) = 217/78`. The lower bound on Laps' expected
size has the partial sums `Σ_{d < N} 2^{−(d+1)}·2^d = N/2`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.LapsInfiniteSizeWitness`.

* `evalENNReal_tabooRowSumSeries_hub` — the expected number of nodes of a pass from `H` is
  `31/12`.
* `firstReturnMass_hub` — the first-return mass at `H` is `1/14`.
* `expectedSize_hub` — the expected size from `H` is `217/78`.
* `sum_range_lowerBound` — the partial sums `N/2` of the lower bound of Laps' expected size.
* `law_values` — the four together.

## Modeling decisions

* **A pass** is read through the taboo kernel at `H` (`NonnegKernel.taboo`): its expected node
  count is the taboo row-sum series at one (`NonnegKernel.tabooRowSumSeries`), its return mass the
  first-return mass (`CountableSkeleton.firstReturnMass`); the expected size is their renewal
  quotient (`CountableSkeleton.expectedSize_eq`). In a linear component a pass returns at most
  once, so the return mass is the probability of returning.
* Both pass quantities are potentials of the taboo kernel; their values are read off the one-step
  equations rule by rule, the walk down the `T_d` summed as a series under the bound of the
  potential.

## Scope

A witness: one hand-built grammar with infinitely many rules at one law.

## Tags

witness, Laps, expected size, first return, taboo kernel, renewal
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LapsInfiniteSizeWitness

open Rule

/-! ### The mean matrix rule by rule -/

theorem meanMatrix_smul_hub (w : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • w) hub = 2⁻¹ * w (walk 0) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fintype.sum_bool, sum_mult_single mult_hub_true,
    sum_mult_zero mult_hub_false, rows_hub, rows_hub, mul_zero, add_zero]

theorem meanMatrix_smul_walk (w : Rule → ℝ≥0∞) (d : ℕ) :
    (skeleton.meanMatrix law.rows • w) (walk d) = 2⁻¹ * w (walk (d + 1)) + 2⁻¹ * w (gate d) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fintype.sum_bool, sum_mult_single (mult_walk_true d),
    sum_mult_single (mult_walk_false d), rows_walk, rows_walk]

theorem meanMatrix_smul_gate (w : Rule → ℝ≥0∞) (d : ℕ) :
    (skeleton.meanMatrix law.rows • w) (gate d) = gateProb d * w (ladder d (ladderStart d)) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fintype.sum_bool, sum_mult_single (mult_gate_true d),
    sum_mult_zero (mult_gate_false d), mul_zero, add_zero, rows_gate_true]

theorem meanMatrix_smul_ladder_of_lt (w : Rule → ℝ≥0∞) {d : ℕ} {i : Fin (2 ^ d)}
    (h : i.1 + 1 < 2 ^ d) :
    (skeleton.meanMatrix law.rows • w) (ladder d i) = w (ladder d ⟨i.1 + 1, h⟩) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fintype.sum_unique, rows_ladder, one_mul,
    sum_mult_single (mult_ladder_of_lt h _)]

theorem meanMatrix_smul_ladder_of_not_lt (w : Rule → ℝ≥0∞) {d : ℕ} {i : Fin (2 ^ d)}
    (h : ¬ i.1 + 1 < 2 ^ d) :
    (skeleton.meanMatrix law.rows • w) (ladder d i) = w hub := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fintype.sum_unique, rows_ladder, one_mul,
    sum_mult_single (mult_ladder_of_not_lt h _)]

/-! ### A pass from `H` -/

theorem tsum_half_pow : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem gateProb_eq (k : ℕ) : gateProb k = 4⁻¹ * 4⁻¹ ^ k := by
  rw [gateProb, pow_succ, mul_comm, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.inv_pow]

theorem quarter_mul_inv_one_sub_quarter : (4⁻¹ : ℝ≥0∞) * (1 - 4⁻¹)⁻¹ = 3⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num)).ne')) (by simp),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by norm_num) (by simp), ENNReal.toReal_inv]
  norm_num

theorem eighth_mul_inv_one_sub_eighth : (2⁻¹ * 4⁻¹ : ℝ≥0∞) * (1 - 2⁻¹ * 4⁻¹)⁻¹ = 7⁻¹ := by
  have h8 : (2⁻¹ * 4⁻¹ : ℝ≥0∞) = 8⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [h8, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num)).ne')) (by simp),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by norm_num) (by simp), ENNReal.toReal_inv]
  norm_num

open Classical in
/-- **A pass solution**: a vector with `u = c + M·(u with the value `e` at `H`)`, bounded, takes at
`H` the value `(31/12)·c + e/14`. -/
theorem pass_value {u : Rule → ℝ≥0∞} {c e : ℝ≥0∞}
    (hu : ∀ i, u i = c + (skeleton.meanMatrix law.rows • Function.update u hub e) i)
    {B : ℝ≥0∞} (hB : ∀ n, u (walk n) ≤ B) (hBt : B ≠ ⊤) :
    u hub = c + 2⁻¹ * (2 * c + c + 2⁻¹ * 3⁻¹ * c + 7⁻¹ * e) := by
  have hup : ∀ i, i ≠ hub → Function.update u hub e i = u i := fun i hi =>
    Function.update_of_ne hi _ _
  have hlad : ∀ k d (i : Fin (2 ^ d)), i.1 + k + 1 = 2 ^ d →
      u (ladder d i) = c * ((k : ℝ≥0∞) + 1) + e := by
    intro k
    induction k with
    | zero =>
      intro d i hi
      rw [hu, meanMatrix_smul_ladder_of_not_lt _ (by omega), Function.update_self]
      simp
    | succ k ih =>
      intro d i hi
      have h : i.1 + 1 < 2 ^ d := by omega
      rw [hu, meanMatrix_smul_ladder_of_lt _ h, hup _ (by simp),
        ih d ⟨i.1 + 1, h⟩ (by simp only; omega)]
      push_cast
      ring
  have hgate : ∀ d, u (gate d) = c + gateProb d * (c * 2 ^ d + e) := by
    intro d
    have h1 := hlad (2 ^ d - 1) d (ladderStart d)
      (by have := Nat.two_pow_pos d; simp [ladderStart]; omega)
    have hcast : ((2 ^ d - 1 : ℕ) : ℝ≥0∞) + 1 = 2 ^ d := by
      have h : (2 ^ d - 1 : ℕ) + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
      exact_mod_cast h
    rw [hu, meanMatrix_smul_gate, hup _ (by simp), h1, hcast]
  have hwalk : ∀ n, u (walk n) = (c + 2⁻¹ * u (gate n)) + 2⁻¹ * u (walk (n + 1)) := by
    intro n
    rw [hu (walk n), meanMatrix_smul_walk, hup _ (by simp), hup _ (by simp)]
    ring
  have hw0 := ENNReal.eq_tsum_of_halving (u := fun n => u (walk n)) hwalk hB hBt
  have h2k : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * 2 ^ k = 1 := fun k => by
    rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hterm : ∀ k : ℕ, 2⁻¹ ^ k * (c + 2⁻¹ * u (gate k)) =
      2⁻¹ ^ k * c + 2⁻¹ ^ k * 2⁻¹ * c + 2⁻¹ * 4⁻¹ * 4⁻¹ ^ k * c +
        2⁻¹ * 4⁻¹ * (2⁻¹ * 4⁻¹) ^ k * e := by
    intro k
    rw [hgate, gateProb_eq, mul_pow]
    calc _ = 2⁻¹ ^ k * c + 2⁻¹ ^ k * 2⁻¹ * c + 2⁻¹ * 4⁻¹ * 4⁻¹ ^ k * c * (2⁻¹ ^ k * 2 ^ k) +
          2⁻¹ * 4⁻¹ * (2⁻¹ ^ k * 4⁻¹ ^ k) * e := by ring
      _ = _ := by rw [h2k, mul_one]
  rw [hu hub, meanMatrix_smul_hub, hup _ (by simp), hw0, tsum_congr hterm, ENNReal.tsum_add,
    ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_half_pow,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.tsum_geometric,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, mul_assoc (2⁻¹ : ℝ≥0∞),
    quarter_mul_inv_one_sub_quarter, mul_assoc (2⁻¹ : ℝ≥0∞) 4⁻¹ (1 - 2⁻¹ * 4⁻¹)⁻¹,
    ← mul_assoc (2⁻¹ : ℝ≥0∞) 4⁻¹, eighth_mul_inv_one_sub_eighth]

/-! ### The pass from `H`: its nodes and its return -/

open Classical in
/-- The taboo kernel at `H` acts as the mean matrix on the vector with the value `e` at `H`
replaced by the step into `H`. -/
theorem taboo_smul_eq (u : Rule → ℝ≥0∞) (e : ℝ≥0∞) (i : Rule) :
    ((skeleton.meanMatrix law.rows).taboo {hub} • u) i + skeleton.meanMatrix law.rows i hub * e =
      (skeleton.meanMatrix law.rows • Function.update u hub e) i := by
  rw [NonnegKernel.smul_eq_taboo_smul_add _ hub (Function.update u hub e), Pi.add_apply,
    Function.update_self, NonnegKernel.smul_apply, NonnegKernel.smul_apply]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : j = hub
  · subst hj
    rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton _), zero_mul, zero_mul]
  · rw [Function.update_of_ne hj]

open Classical in
/-- **A pass from `H` holds `31/12` nodes in expectation**: the taboo row-sum series at `H`,
evaluated at one. Here the law is the caller's law of the Laps witness. -/
theorem evalENNReal_tabooRowSumSeries_hub :
    ((skeleton.meanMatrix law.rows).tabooRowSumSeries hub).evalENNReal 1 = 31 / 12 := by
  set L := (skeleton.meanMatrix law.rows).taboo {hub}
  have hpot : ((skeleton.meanMatrix law.rows).tabooRowSumSeries hub).evalENNReal 1 =
      L.potential 1 hub := by
    rw [PowerSeries.evalENNReal_apply, NonnegKernel.potential_apply]
    exact tsum_congr fun n => by rw [one_pow, mul_one, NonnegKernel.coeff_tabooRowSumSeries]; rfl
  have hu : ∀ i, L.potential 1 i =
      1 + (skeleton.meanMatrix law.rows • Function.update (L.potential 1) hub 0) i := by
    intro i
    rw [← taboo_smul_eq, mul_zero, add_zero]
    exact congrFun (NonnegKernel.potential_eq L 1) i
  have hle : L.potential 1 ≤ sizeBound := by
    refine NonnegKernel.potential_le_of_le _ (le_trans ?_ one_add_meanMatrix_le_sizeBound)
    intro i
    simp only [Pi.add_apply]
    refine add_le_add le_rfl ?_
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    exact ENNReal.tsum_le_tsum fun j => mul_le_mul_left (NonnegKernel.taboo_le _ _ i j) _
  rw [hpot, pass_value hu (B := 4) (fun n => hle (walk n)) (by norm_num), mul_zero, add_zero]
  simp only [mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_div]
  norm_num

open Classical in
/-- **A pass from `H` comes back to `H` with mass `1/14`**: the first-return mass at `H`. Here the
law is the caller's law of the Laps witness. -/
theorem firstReturnMass_hub : skeleton.firstReturnMass law.rows hub = 14⁻¹ := by
  set L := (skeleton.meanMatrix law.rows).taboo {hub}
  set d : Rule → ℝ≥0∞ := fun j => skeleton.meanMatrix law.rows j hub
  have hpot : skeleton.firstReturnMass law.rows hub = L.potential d hub := by
    rw [firstReturnMass_eq, NonnegKernel.firstReturnSeries,
      NonnegKernel.evalENNReal_firstPassageSeries_eq,
      NonnegKernel.potential_apply]
    exact tsum_congr fun n => by
      rw [one_pow, one_mul, NonnegKernel.mul_apply, NonnegKernel.smul_apply]
  have hu : ∀ i, L.potential d i =
      0 + (skeleton.meanMatrix law.rows • Function.update (L.potential d) hub 1) i := by
    intro i
    rw [← taboo_smul_eq, mul_one, zero_add, add_comm]
    exact congrFun (NonnegKernel.potential_eq L d) i
  have hle : L.potential d ≤ 1 := by
    refine NonnegKernel.potential_le_of_le _ fun i => ?_
    have h := taboo_smul_eq 1 1 i
    rw [mul_one, show Function.update (1 : Rule → ℝ≥0∞) hub 1 = 1 from
      Function.update_eq_self_iff.mpr rfl] at h
    simp only [Pi.add_apply]
    rw [add_comm, h]
    cases i with
    | hub => rw [meanMatrix_smul_hub]; simp
    | walk n => rw [meanMatrix_smul_walk]; simp [ENNReal.inv_two_add_inv_two]
    | gate n => rw [meanMatrix_smul_gate]; simpa using (gateProb_lt_one n).le
    | ladder n k =>
      by_cases hk : k.1 + 1 < 2 ^ n
      · rw [meanMatrix_smul_ladder_of_lt _ hk]; rfl
      · rw [meanMatrix_smul_ladder_of_not_lt _ hk]; rfl
  rw [hpot, pass_value hu (B := 1) (fun n => hle (walk n)) ENNReal.one_ne_top]
  simp only [mul_zero, add_zero, zero_add, mul_one]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- **The expected size from `H` is `217/78`**: the renewal quotient of the pass's expected node
count `31/12` by the probability `1 − 1/14` that the pass does not come back. Here the law is the
caller's law of the Laps witness. -/
theorem expectedSize_hub : skeleton.expectedSize law.rows hub = 217 / 78 := by
  rw [expectedSize_eq, firstReturnMass_hub, evalENNReal_tabooRowSumSeries_hub]
  have h1 : (1 : ℝ≥0∞) - 14⁻¹ ≠ 0 := (tsub_pos_of_lt (by norm_num)).ne'
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h1)
      (by finiteness)) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by norm_num) (by simp), ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_div]
  norm_num

/-- **The partial sums of the lower bound on Laps' expected size**: `Σ_{d < N} 2^{−(d+1)}·2^d =
N/2` (`5, 25, 100` at `10, 50, 200` terms). -/
theorem sum_range_lowerBound (N : ℕ) :
    ∑ d ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (d + 1) * 2 ^ d = N / 2 := by
  have h : ∀ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ (d + 1) * 2 ^ d = 2⁻¹ := fun d => by
    rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow, mul_comm (2 : ℝ≥0∞),
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun d _ => h d, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    div_eq_mul_inv]

/-- **The caller's law of the Laps witness, exactly** (the values whole): a pass from `H`
holds `31/12` nodes in expectation and comes back with mass `1/14`, the expected size from `H` is
`217/78`, and the lower bound on Laps' expected size has the partial sums `N/2`. -/
theorem law_values :
    ((skeleton.meanMatrix law.rows).tabooRowSumSeries hub).evalENNReal 1 = 31 / 12 ∧
      skeleton.firstReturnMass law.rows hub = 14⁻¹ ∧
      skeleton.expectedSize law.rows hub = 217 / 78 ∧
      ∀ N : ℕ, ∑ d ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (d + 1) * 2 ^ d = N / 2 :=
  ⟨evalENNReal_tabooRowSumSeries_hub, firstReturnMass_hub, expectedSize_hub,
    sum_range_lowerBound⟩

end LapsInfiniteSizeWitness

end CountableSkeleton

end PricedGrammars

end
