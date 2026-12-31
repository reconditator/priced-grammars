/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTailRunCountsWitness
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Countable.PlugInConsistency

/-!
# Witness: counts per draw that converge while the charge per draw does not

At a positive charge whose expected value at the start is finite, and for counts of finite support
that conserve flow, are anchored at the start and converge per draw, with a charge floor or
converging visits at each visited rule, the solved charges of the counts converge to the expected
charge of the limit law exactly when the charge per draw does
(`CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge`). This module gives counts on
the chain `R_k → a | ⟨R_{k+1}⟩` that meet every hypothesis of that equivalence while, for `c ≠ 0`,
neither side of it holds: their counts per draw converge at every production to the expected uses of
the law `(1/2, 1/2)`, of finite expected charge at the start.

## Main definitions

* `CountableSkeleton.InexactChainWitness.runCounts` — on the chain `R_k → a | ⟨R_{k+1}⟩`, the counts
  of `2^n` draws from `R_0`, one of them running on for `c·2^n` further stays.

## Main results

* `CountableSkeleton.InexactChainWitness.runCounts_readings` — at the unit charge the run counts
  meet every hypothesis, and both the charge per draw and the solution at `R_0` tend to `2 + c`; the
  law's expected charge there is `2`. For `c ≠ 0` neither side of the equivalence holds: the
  convergence of the counts per draw does not give that of the charge per draw.
* `CountableSkeleton.InexactChainWitness.tendsto_charge_tailRunCounts_div` — the charge per draw of
  the tail-run counts tends to `2 + c`, so for `c ≠ 0` it does not tend to the law's expected charge
  `2`. The tail-run counts have infinite support
  (`CountableSkeleton.InexactChainWitness.infinite_support_tailRunCounts`) and a second root
  (`CountableSkeleton.InexactChainWitness.not_conservesFlow_tailRunCounts`), so the equivalence does
  not apply to them.

## Modeling decisions

* The counts are sequences of count vectors with values in `[0, ∞]`, finite at every production;
  they are not drawn. The run counts are given for `2^n` draws.
* The run counts and the tail-run counts are read at the law `(1/2, 1/2)` on the chain.

## Scope

* One chain, one law, the unit charge and two families of counts. That each hypothesis on the counts
  is needed is shown in the modules on `PricedGrammars.CountableSkeleton.FloorlessRowWitness`,
  `PricedGrammars.CountableSkeleton.InfiniteSupportWitness` and
  `PricedGrammars.CountableSkeleton.UnanchoredCountsWitness`.

## Tags

witness, count system, plug-in estimate, charge per draw, chain
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The charge per draw is not fixed by the counts per draw -/

namespace InexactChainWitness

/-- **The run counts** on the chain `R_k → a | ⟨R_{k+1}⟩`, for `2^n` draws from `R_0`: below level
`n` both productions of `R_k` are used `2^{n-1-k}` times, and one derivation goes on through the
stays of `R_n, …, R_{n+c·2^n-1}` and stops at `R_{n+c·2^n}`. -/
def runCounts (c n : ℕ) : ∀ k, passStop.Production k → ℝ≥0∞ := fun k b =>
  if k < n then 2 ^ (n - 1 - k) else
    if b then (if k < n + c * 2 ^ n then 1 else 0) else (if k = n + c * 2 ^ n then 1 else 0)

variable (c n : ℕ)

/-- The rule mass of the run counts: `2^{n-k}` below level `n`, then one up to the last rule. -/
theorem ruleMass_runCounts (k : ℕ) : passStop.ruleMass (runCounts c n) k =
    if k < n then 2 ^ (n - k) else if k ≤ n + c * 2 ^ n then 1 else 0 := by
  rw [ruleMass_apply, tsum_bool]
  simp only [runCounts, Bool.false_eq_true, if_false, if_true]
  by_cases h : k < n
  · rw [if_pos h, if_pos h, if_pos h, show n - k = n - 1 - k + 1 by omega, pow_succ, mul_two]
  · rw [if_neg h, if_neg h, if_neg h]
    by_cases h1 : k = n + c * 2 ^ n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases h2 : k < n + c * 2 ^ n
      · rw [if_neg h1, if_pos h2, if_pos (by omega), zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (by omega), add_zero]

/-- In the run counts on the chain `R_k → a | ⟨R_{k+1}⟩`, the stays at `R_k` are the rule mass of
`R_{k+1}`. -/
theorem runCounts_true_eq_ruleMass (k : ℕ) :
    runCounts c n k true = passStop.ruleMass (runCounts c n) (k + 1) := by
  rw [ruleMass_runCounts]
  simp only [runCounts, if_true]
  by_cases h : k + 1 < n
  · rw [if_pos (by omega), if_pos h, show n - 1 - k = n - (k + 1) by omega]
  · by_cases h1 : k < n
    · rw [if_pos h1, if_neg h, if_pos (by omega), show n - 1 - k = 0 by omega, pow_zero]
    · rw [if_neg h1, if_neg h]
      exact if_congr (by omega) rfl rfl

/-- **The run counts conserve flow** with root mass `2^n` at `R_0` only. -/
theorem conservesFlow_runCounts :
    passStop.ConservesFlow (runCounts c n) (Pi.single 0 (2 ^ n)) := by
  intro k
  have hin : passStop.countInflow (runCounts c n) k =
      ((passStop.meanMatrix (runCounts c n)).transpose • (1 : ℕ → ℝ≥0∞)) k := by
    rw [countInflow, NonnegKernel.smul_apply]
    exact tsum_congr fun T => by rw [NonnegKernel.transpose_apply, Pi.one_apply, mul_one]
  rw [hin]
  cases k with
  | zero =>
    rw [chain_transpose_meanMatrix_smul_zero, Pi.single_eq_same, add_zero, ruleMass_runCounts]
    by_cases h : 0 < n
    · rw [if_pos h, Nat.sub_zero]
    · rw [if_neg h, if_pos (by omega), show n = 0 by omega, pow_zero]
  | succ k =>
    rw [chain_transpose_meanMatrix_smul_succ, Pi.single_eq_of_ne (by omega), zero_add,
      Pi.one_apply, mul_one, chainMean, tsum_bool, ← runCounts_true_eq_ruleMass]
    simp

/-- **The run counts are anchored** at `R_0`. -/
theorem isAnchored_runCounts : passStop.IsAnchored (runCounts c n) (Pi.single 0 (2 ^ n)) := by
  intro k hk
  refine ⟨0, by simp, ?_⟩
  have hkL : k ≤ n + c * 2 ^ n := by
    by_contra h
    exact hk (by rw [ruleMass_runCounts, if_neg (by omega), if_neg h])
  clear hk
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine (ih (by omega)).tail ⟨true, ?_, by simp⟩
    rw [runCounts_true_eq_ruleMass, ruleMass_runCounts]
    split_ifs
    · exact pow_ne_zero _ two_ne_zero
    · exact one_ne_zero

/-- The run counts have finite support. -/
theorem finite_support_runCounts :
    {x : Σ k, passStop.Production k | runCounts c n x.1 x.2 ≠ 0}.Finite := by
  refine (((range (n + c * 2 ^ n + 1)).sigma
    fun _ => (univ : Finset Bool)).finite_toSet).subset ?_
  rintro ⟨k, b⟩ h
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_univ, and_true]
  by_contra hk
  refine h ?_
  change runCounts c n k b = 0
  rw [runCounts, if_neg (by omega), if_neg (show ¬ k < n + c * 2 ^ n by omega),
    if_neg (show ¬ k = n + c * 2 ^ n by omega), ite_self]

theorem runCounts_ne_top (k : ℕ) (b : Bool) : runCounts c n k b ≠ ⊤ := by
  rw [runCounts]
  split_ifs <;> first | exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top | simp

/-- The expected uses of `(1/2, 1/2)` from `R_0` are `2^{-(k+1)}` at both productions of `R_k`. -/
theorem treeLawExpectedUses_halfLaw (k : ℕ) (b : Bool) :
    passStop.treeLawExpectedUses halfLaw.rows 0 k b = 2⁻¹ ^ (k + 1) := by
  rw [treeLawExpectedUses_apply, treeLawVisitation_apply, NonnegKernel.green_apply,
    tsum_eq_single k fun n hn => by rw [chain_meanMatrix_pow_apply, if_neg (by omega)],
    chain_meanMatrix_pow_apply, if_pos (by omega), halfLaw_rows, pow_succ]
  simp only [chainMean_halfLaw, prod_const, card_range]

/-- **The run counts per draw converge** at every production to the expected uses of
`(1/2, 1/2)` from `R_0`. -/
theorem tendsto_runCounts_div (k : ℕ) (b : Bool) :
    Tendsto (fun n => runCounts c n k b / 2 ^ n) atTop
      (𝓝 (passStop.treeLawExpectedUses halfLaw.rows 0 k b)) := by
  rw [treeLawExpectedUses_halfLaw]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have h2 : (2 : ℝ≥0∞) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ (n - 1 - k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [runCounts, if_pos hn, ← ENNReal.inv_pow]
  conv_rhs => rw [show n = n - 1 - k + (k + 1) by omega, pow_add,
    show n - 1 - k + (k + 1) - 1 - k = n - 1 - k by omega]
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'), ← mul_assoc,
    ENNReal.mul_inv_cancel h2 h2', one_mul]

/-- **The charge of the run counts**: `Σ_p N(p) + 1 = (2 + c)·2^n` at the unit charge. -/
theorem tsum_runCounts_add_one :
    ∑' k, ∑' b, runCounts c n k b * (passStop.unitCharge k b : ℝ≥0∞) + 1 = (2 + c) * 2 ^ n := by
  have hr : ∀ k, ∑' b, runCounts c n k b * (passStop.unitCharge k b : ℝ≥0∞) =
      if k < n then 2 ^ (n - k) else if k ≤ n + c * 2 ^ n then 1 else 0 := fun k => by
    rw [← ruleMass_runCounts, ruleMass_apply]
    simp [unitCharge]
  have hgeo : ∀ m : ℕ, ∑ k ∈ range m, (2 : ℝ≥0∞) ^ (m - k) + 2 = 2 * 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ', Nat.sub_zero]
      simp only [Nat.add_sub_add_right]
      rw [add_right_comm, ih, pow_succ]
      ring
  simp_rw [hr]
  rw [tsum_eq_sum (s := range (n + (c * 2 ^ n + 1))) fun k hk => by
    rw [mem_range] at hk
    rw [if_neg (by omega), if_neg (by omega)], sum_range_add]
  have h1 : ∀ k ∈ range (c * 2 ^ n + 1), (if n + k < n then (2 : ℝ≥0∞) ^ (n - (n + k)) else
      if n + k ≤ n + c * 2 ^ n then 1 else 0) = 1 := fun k hk => by
    rw [mem_range] at hk
    rw [if_neg (by omega), if_pos (by omega)]
  rw [sum_congr rfl fun k hk => if_pos (mem_range.1 hk), sum_congr rfl h1, sum_const, card_range,
    nsmul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, add_mul,
    ← hgeo n]
  ring

/-- **The charge per draw of the run counts tends to `2 + c`.** Here the charge is the unit charge.
-/
theorem tendsto_charge_runCounts_div :
    Tendsto (fun n => (∑' k, ∑' b, runCounts c n k b * (passStop.unitCharge k b : ℝ≥0∞)) / 2 ^ n)
      atTop (𝓝 (2 + c)) := by
  have hkey : ∀ n : ℕ, (∑' k, ∑' b, runCounts c n k b *
      (passStop.unitCharge k b : ℝ≥0∞)) / 2 ^ n + 2⁻¹ ^ n = 2 + c := fun n => by
    rw [← ENNReal.inv_pow, ← one_div, ENNReal.div_add_div_same, tsum_runCounts_add_one]
    exact ENNReal.mul_div_cancel_right (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  refine ENNReal.tendsto_of_le_add_of_le_add
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
    (fun n => ?_) fun n => (hkey n).ge
  rw [← hkey n, add_assoc]
  exact le_self_add

/-- **Counts per draw that converge at every production do not fix the solved charges**: the run
counts conserve flow with root mass `2^n` at `R_0` only, are anchored there, finite and of finite
support, and per draw they tend at every production to the expected uses of `(1/2, 1/2)` from `R_0`;
at the unit charge their charge per draw and the solution of their count system at `R_0` both tend
to `2 + c`, where the law's expected charge is `2`. -/
theorem runCounts_readings :
    (∀ n, passStop.ConservesFlow (runCounts c n) (Pi.single 0 (2 ^ n)) ∧
      passStop.IsAnchored (runCounts c n) (Pi.single 0 (2 ^ n)) ∧
      {x : Σ k, passStop.Production k | runCounts c n x.1 x.2 ≠ 0}.Finite ∧
      ∀ k b, runCounts c n k b ≠ ⊤) ∧
    (∀ k b, Tendsto (fun n => runCounts c n k b / 2 ^ n) atTop
      (𝓝 (passStop.treeLawExpectedUses halfLaw.rows 0 k b))) ∧
    Tendsto (fun n => (∑' k, ∑' b, runCounts c n k b * (passStop.unitCharge k b : ℝ≥0∞)) / 2 ^ n)
      atTop (𝓝 (2 + c)) ∧
    Tendsto (fun n => passStop.countSystemSolution passStop.unitCharge (runCounts c n) 0) atTop
      (𝓝 (2 + c)) ∧
    passStop.expectedCharge passStop.unitCharge halfLaw.rows 0 = 2 := by
  refine ⟨fun n => ⟨conservesFlow_runCounts c n, isAnchored_runCounts c n,
    finite_support_runCounts c n, runCounts_ne_top c n⟩, tendsto_runCounts_div c,
    tendsto_charge_runCounts_div c, ?_, expectedCharge_halfLaw 0⟩
  refine (tendsto_charge_runCounts_div c).congr fun n => ?_
  have h := countSystemSolution_eq_tsum_div (s := 0) passStop.unitCharge
    (a := Pi.single 0 (2 ^ n)) (by simp) (by simp)
    (fun R hR => Pi.single_eq_of_ne hR _) (conservesFlow_runCounts c n)
    (isAnchored_runCounts c n) (finite_support_runCounts c n) (runCounts_ne_top c n)
  rw [Pi.single_eq_same] at h
  exact h.symm

/-- **The charge per draw of the tail-run counts tends to `2 + c`**, the expected charge `2` of
`(1/2, 1/2)` at `R_0` only at `c = 0`. Here the charge is the unit charge. -/
theorem tendsto_charge_tailRunCounts_div :
    Tendsto (fun J => (∑' k, ∑' b, tailRunCounts c J k b * (passStop.unitCharge k b : ℝ≥0∞)) /
      2 ^ J) atTop (𝓝 (2 + c)) := by
  have hkey : ∀ J : ℕ, (∑' k, ∑' b, tailRunCounts c J k b *
      (passStop.unitCharge k b : ℝ≥0∞)) / 2 ^ J = 2 + c + 2⁻¹ ^ J := fun J => by
    have hr : ∀ k, ∑' b, tailRunCounts c J k b * (passStop.unitCharge k b : ℝ≥0∞) =
        2 ^ J * 2⁻¹ ^ k + if J ≤ k ∧ k ≤ J + c * 2 ^ J then 1 else 0 := fun k => by
      rw [← ruleMass_tailRunCounts, ruleMass_apply]
      simp [unitCharge]
    have hs : ∑' k : ℕ, (if J ≤ k ∧ k ≤ J + c * 2 ^ J then (1 : ℝ≥0∞) else 0) = c * 2 ^ J + 1 := by
      rw [tsum_eq_sum (s := Finset.Icc J (J + c * 2 ^ J)) fun k hk => if_neg (by
        rwa [Finset.mem_Icc] at hk), sum_congr rfl fun k hk => if_pos (Finset.mem_Icc.1 hk),
        sum_const, Nat.card_Icc, nsmul_one, show J + c * 2 ^ J + 1 - J = c * 2 ^ J + 1 by omega]
      push_cast
      ring
    simp_rw [hr]
    rw [ENNReal.tsum_add, hs, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv, ← add_assoc, mul_comm _ (2 : ℝ≥0∞), ← add_mul,
      ENNReal.add_div, ENNReal.mul_div_cancel_right (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_div, ENNReal.inv_pow]
  simp_rw [hkey]
  simpa using (tendsto_const_nhds (x := (2 + c : ℝ≥0∞))).add
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))

/-- **The tail-run counts have a second root**: from `J = 1` on they do not conserve flow with root
mass at `R_0` only, whatever that mass. -/
theorem not_conservesFlow_tailRunCounts (m : ℝ≥0∞) :
    ¬ passStop.ConservesFlow (tailRunCounts c (n + 1)) (Pi.single 0 m) := fun h => by
  have h1 := h (n + 1)
  have hin : passStop.countInflow (tailRunCounts c (n + 1)) (n + 1) =
      ((passStop.meanMatrix (tailRunCounts c (n + 1))).transpose • (1 : ℕ → ℝ≥0∞)) (n + 1) := by
    rw [countInflow, NonnegKernel.smul_apply]
    exact tsum_congr fun T => by rw [NonnegKernel.transpose_apply, Pi.one_apply, mul_one]
  have h2 : (2 : ℝ≥0∞) ^ (n + 1) * 2⁻¹ ^ (n + 1) = 1 := by
    simpa using two_pow_mul_inv_pow_add (n + 1) 0
  rw [hin, chain_transpose_meanMatrix_smul_succ, Pi.single_eq_of_ne (by omega), zero_add,
    Pi.one_apply, mul_one, chainMean, tsum_bool, ruleMass_tailRunCounts,
    if_pos ⟨le_rfl, by omega⟩, tailRunCounts_true, if_neg (by omega), add_zero, h2] at h1
  norm_num at h1

/-- **The tail-run counts have infinite support.** -/
theorem infinite_support_tailRunCounts (J : ℕ) :
    {x : Σ k, passStop.Production k | tailRunCounts c J x.1 x.2 ≠ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ =>
    (⟨k, true⟩ : Σ k, passStop.Production k)) (fun i j h => congrArg Sigma.fst h) fun k => ?_
  exact fun h => two_pow_mul_inv_pow_ne_zero J (k + 1) (add_eq_zero.1 h).1

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
