/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Witness: counts that converge at every production while the plug-in does not

On the chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge let `t` be the expected uses of the law
`(1/2, 1/2)` from `R_0`, `t(R_k → ·) = 2^{-(k+1)}`, and for `J ≥ 0`, `c ∈ ℕ` let the tail-run counts
be `N_J = 2^J·t + E_J`, `E_J` adding one use of the stay at each of `R_J, …, R_{J+c·2^J−1}` and one
use of `a` at `R_{J+c·2^J}`. Then `N_J/2^J → t` at every production, while the plug-in charge
(the least solution of the count system) is, for `k ≤ J`,
`Γ̂(R_k) = Σ_{j<J−k} 2^{-j} + 3·2^{-(J−k)}/2 + c·2^k/2`, which tends to `2 + (c/2)·2^k`, the point
`t = c/2` of the fibre of `(1/2, 1/2)`; the plug-in shares tend to the family of `(1/2, 1/2)` at
that point. At `c = 2` this is the inexact profile `InexactChainWitness.shares`; at `c = 0` the
exact read-off. Entrywise convergence of the counts does not fix the plug-in's limit.

## Main definitions

* `CountableSkeleton.InexactChainWitness.tailRunCounts` — the counts `N_J`.

## Main results

* `CountableSkeleton.InexactChainWitness.tendsto_tailRunCounts_div` — `N_J/2^J → t`, `t` the
  expected uses of `(1/2, 1/2)` from `R_0`.
* `CountableSkeleton.InexactChainWitness.countSystemSolution_tailRunCounts_closed` — the closed
  form of the plug-in charge for `k ≤ J`.
* `CountableSkeleton.InexactChainWitness.tendsto_countSystemSolution_tailRunCounts`,
  `CountableSkeleton.InexactChainWitness.tendsto_countSystemShares_tailRunCounts` — the limits
  `2 + (c/2)·2^k` and the family of `(1/2, 1/2)` there.
* `CountableSkeleton.InexactChainWitness.lawFamily_fibrePoint_one` — at `c = 2` that limit is the
  inexact profile; `CountableSkeleton.InexactChainWitness.lawFamily_fibrePoint_ne_chartInv` — for
  `c ≠ 0` it is not the exact read-off.
* `CountableSkeleton.InexactChainWitness.tailRunCounts_plugIn_limits` — the four facts together.

## Modeling decisions

* `c` is a natural number, so that `c·2^J` uses are added; the cases `c = 1, 2, 3` are
  instances (`Γ̂(R_0) → 2.5, 3, 3.5`, and `Γ̂(R_k) → 2 + 2^k` at `c = 2`).
* The counts are a sequence of count vectors, not drawn: the statement is deterministic.

## Scope

* A witness: one skeleton, the unit charge, one sequence of counts. Non-integer `c` is not
  covered.

## Tags

witness, count system, plug-in estimate, fibre, tail condition
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **The tail-run counts** `N_J = 2^J·t + E_J` on the chain `R_n → a | ⟨R_{n+1}⟩`: `t(R_k → ·) =
2^{-(k+1)}` (the expected uses of `(1/2, 1/2)` from `R_0`), and `E_J` adds one use of the stay at
each of `R_J, …, R_{J+c·2^J−1}` and one use of `a` at `R_{J+c·2^J}`. -/
def tailRunCounts (c J : ℕ) : ∀ k, passStop.Production k → ℝ≥0∞ := fun k b =>
  2 ^ J * 2⁻¹ ^ (k + 1) +
    if b then (if J ≤ k ∧ k < J + c * 2 ^ J then 1 else 0) else
      (if k = J + c * 2 ^ J then 1 else 0)

variable (c J : ℕ)

theorem tailRunCounts_true (k : ℕ) : tailRunCounts c J k true =
    2 ^ J * 2⁻¹ ^ (k + 1) + if J ≤ k ∧ k < J + c * 2 ^ J then 1 else 0 := rfl

theorem tailRunCounts_false (k : ℕ) : tailRunCounts c J k false =
    2 ^ J * 2⁻¹ ^ (k + 1) + if k = J + c * 2 ^ J then 1 else 0 := rfl

/-- `2^J·2^{-(k+1)}·2 = 2^J·2^{-k}`. -/
theorem two_pow_mul_inv_pow_succ_mul_two (k : ℕ) :
    (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (k + 1) * 2 = 2 ^ J * 2⁻¹ ^ k := by
  rw [pow_succ, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    mul_one]

/-- **The rule mass of the tail-run counts**: `2^J·2^{-k}` plus one on `J ≤ k ≤ J + c·2^J`. -/
theorem ruleMass_tailRunCounts (k : ℕ) : passStop.ruleMass (tailRunCounts c J) k =
    2 ^ J * 2⁻¹ ^ k + if J ≤ k ∧ k ≤ J + c * 2 ^ J then 1 else 0 := by
  rw [ruleMass_apply, tsum_bool, tailRunCounts_false, tailRunCounts_true]
  have hA : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ k = 2 ^ J * 2⁻¹ ^ (k + 1) + 2 ^ J * 2⁻¹ ^ (k + 1) := by
    rw [← two_pow_mul_inv_pow_succ_mul_two, mul_two]
  have : (if J ≤ k ∧ k ≤ J + c * 2 ^ J then (1 : ℝ≥0∞) else 0) =
      (if k = J + c * 2 ^ J then 1 else 0) + if J ≤ k ∧ k < J + c * 2 ^ J then 1 else 0 := by
    by_cases h1 : k = J + c * 2 ^ J
    · subst h1; simp
    · by_cases h2 : J ≤ k ∧ k < J + c * 2 ^ J
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  rw [this, hA]
  ring

theorem two_pow_mul_inv_pow_ne_zero (k : ℕ) : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr
    ENNReal.ofNat_ne_top))

theorem two_pow_mul_inv_pow_ne_top (k : ℕ) : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ k ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))

theorem ruleMass_tailRunCounts_ne_zero (k : ℕ) : passStop.ruleMass (tailRunCounts c J) k ≠ 0 := by
  rw [ruleMass_tailRunCounts]
  exact fun h => two_pow_mul_inv_pow_ne_zero J k (add_eq_zero.mp h).1

theorem ruleMass_tailRunCounts_ne_top (k : ℕ) : passStop.ruleMass (tailRunCounts c J) k ≠ ⊤ := by
  rw [ruleMass_tailRunCounts]
  refine ENNReal.add_ne_top.mpr ⟨two_pow_mul_inv_pow_ne_top J k, ?_⟩
  split_ifs <;> simp

/-- From level `J` on (`k ≥ J`) the stays of the tail-run counts carry the rule mass of the next
rule: flow is conserved there. -/
theorem tailRunCounts_true_eq_ruleMass {k : ℕ} (hk : J ≤ k) :
    tailRunCounts c J k true = passStop.ruleMass (tailRunCounts c J) (k + 1) := by
  rw [tailRunCounts_true, ruleMass_tailRunCounts]
  congr 1
  by_cases h : k < J + c * 2 ^ J
  · rw [if_pos ⟨hk, h⟩, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- Below level `J` the count frequencies of the tail-run counts are `(1/2, 1/2)`. -/
theorem countFreq_tailRunCounts_of_lt {k : ℕ} (hk : k < J) (b : Bool) :
    passStop.countFreq (tailRunCounts c J) k b = 2⁻¹ := by
  rw [countFreq_apply, ruleMass_tailRunCounts, if_neg (by omega), add_zero]
  have hb : tailRunCounts c J k b = 2 ^ J * 2⁻¹ ^ (k + 1) := by
    cases b
    · rw [tailRunCounts_false, if_neg (by omega), add_zero]
    · rw [tailRunCounts_true, if_neg (by omega), add_zero]
  rw [hb, pow_succ, ← mul_assoc, mul_comm, ENNReal.mul_div_cancel_right
    (two_pow_mul_inv_pow_ne_zero J k) (two_pow_mul_inv_pow_ne_top J k)]

/-- `2^J·2^{-(J+j)} = 2^{-j}`. -/
theorem two_pow_mul_inv_pow_add (j : ℕ) : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (J + j) = 2⁻¹ ^ j := by
  rw [pow_add, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel
    (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- The count frequencies of the tail-run counts sum to one at every rule. -/
theorem countFreq_tailRunCounts_false_add_true (k : ℕ) :
    passStop.countFreq (tailRunCounts c J) k false +
      passStop.countFreq (tailRunCounts c J) k true = 1 := by
  rw [← tsum_bool]
  exact tsum_countFreq (ruleMass_tailRunCounts_ne_zero c J k)
    (ruleMass_tailRunCounts_ne_top c J k)

/-- **The plug-in recurrence**: the least solution of the count system of the tail-run counts at
the unit charge satisfies `Γ̂(R_k) = 1 + r_k·Γ̂(R_{k+1})`, `r_k` the count frequency of the stay. -/
theorem countSystemSolution_tailRunCounts_eq (k : ℕ) :
    passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) k =
      1 + passStop.countFreq (tailRunCounts c J) k true *
        passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) (k + 1) := by
  rw [countSystemSolution, chain_expectedCharge_eq]
  congr 1
  · rw [chargePerNode_apply, tsum_bool]
    simpa [unitCharge] using countFreq_tailRunCounts_false_add_true c J k
  · rw [chainMean, tsum_bool]
    simp

/-- From level `J` on (`k ≥ J`) the stay's count frequency in the tail-run counts is the ratio of
consecutive rule masses. -/
theorem countFreq_tailRunCounts_true_of_le {k : ℕ} (hk : J ≤ k) :
    passStop.countFreq (tailRunCounts c J) k true =
      passStop.ruleMass (tailRunCounts c J) (k + 1) / passStop.ruleMass (tailRunCounts c J) k := by
  rw [countFreq_apply, tailRunCounts_true_eq_ruleMass c J hk]

/-- From level `J` on (`k ≥ J`) the products of the stay's count frequencies in the tail-run counts
telescope. -/
theorem prod_countFreq_tailRunCounts {k : ℕ} (hk : J ≤ k) (j : ℕ) :
    ∏ i ∈ range j, chainMean (fun _ b => b.toNat) (passStop.countFreq (tailRunCounts c J)) (k + i) =
      passStop.ruleMass (tailRunCounts c J) (k + j) / passStop.ruleMass (tailRunCounts c J) k := by
  induction j with
  | zero => rw [prod_range_zero, add_zero, ENNReal.div_self (ruleMass_tailRunCounts_ne_zero c J k)
      (ruleMass_tailRunCounts_ne_top c J k)]
  | succ j ih =>
    rw [prod_range_succ, ih]
    have hm : chainMean (fun _ b => b.toNat) (passStop.countFreq (tailRunCounts c J)) (k + j) =
        passStop.countFreq (tailRunCounts c J) (k + j) true := by
      rw [chainMean, tsum_bool]; simp
    rw [hm, countFreq_tailRunCounts_true_of_le c J (by omega), ← add_assoc]
    set a := passStop.ruleMass (tailRunCounts c J) (k + j + 1)
    set b := passStop.ruleMass (tailRunCounts c J) (k + j)
    set d := passStop.ruleMass (tailRunCounts c J) k
    have hb0 : b ≠ 0 := ruleMass_tailRunCounts_ne_zero c J _
    have hbt : b ≠ ⊤ := ruleMass_tailRunCounts_ne_top c J _
    calc b / d * (a / b) = a * (b⁻¹ * b) * d⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = a / d := by rw [ENNReal.inv_mul_cancel hb0 hbt, mul_one, div_eq_mul_inv]

/-- **The plug-in charge at level `J`** of the tail-run counts at the unit charge:
`Γ̂(R_J) = (3 + c·2^J)/2`. -/
theorem countSystemSolution_tailRunCounts_level :
    passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) J =
      (3 + c * 2 ^ J) / 2 := by
  rw [countSystemSolution, chain_expectedCharge_apply]
  have hd : ∀ n, passStop.chargePerNode passStop.unitCharge
      (passStop.countFreq (tailRunCounts c J)) n = 1 := fun n => by
    rw [chargePerNode_apply, tsum_bool]
    simpa [unitCharge] using countFreq_tailRunCounts_false_add_true c J n
  simp_rw [hd, mul_one, prod_countFreq_tailRunCounts c J le_rfl, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have hJ : passStop.ruleMass (tailRunCounts c J) J = 2 := by
    rw [ruleMass_tailRunCounts, if_pos ⟨le_rfl, by omega⟩, ← ENNReal.inv_pow,
      ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    norm_num
  rw [hJ]
  congr 1
  simp_rw [ruleMass_tailRunCounts, two_pow_mul_inv_pow_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [tsum_eq_sum (s := range (c * 2 ^ J + 1)) fun j hj => by
    rw [mem_range] at hj; rw [if_neg (by omega)]]
  rw [sum_congr rfl fun j hj => if_pos ⟨by omega, by rw [mem_range] at hj; omega⟩]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- **The plug-in charge of the tail-run counts up to level `J`** at the unit charge: for `k ≤ J`,
`Γ̂(R_k) = Σ_{j<J−k} 2^{-j} + 2^{-(J−k)}·Γ̂(R_J)`. -/
theorem countSystemSolution_tailRunCounts_of_le {k : ℕ} (hk : k ≤ J) :
    passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) k =
      ∑ j ∈ range (J - k), 2⁻¹ ^ j +
        2⁻¹ ^ (J - k) * passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) J := by
  have key : ∀ m, m ≤ J →
      passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) (J - m) =
        ∑ j ∈ range m, 2⁻¹ ^ j + 2⁻¹ ^ m *
          passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) J := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [countSystemSolution_tailRunCounts_eq,
        countFreq_tailRunCounts_of_lt c J (by omega), show J - (m + 1) + 1 = J - m by omega,
        ih (by omega), sum_range_succ', pow_zero, pow_succ', mul_add, mul_sum, mul_assoc]
      simp_rw [← pow_succ']
      ring
  have := key (J - k) (Nat.sub_le J k)
  rwa [show J - (J - k) = k by omega] at this

/-- `2^{-(J−k)}·2^J = 2^k` for `k ≤ J`. -/
theorem inv_two_pow_sub_mul_two_pow {k : ℕ} (hk : k ≤ J) :
    (2⁻¹ : ℝ≥0∞) ^ (J - k) * 2 ^ J = 2 ^ k := by
  have hJ : (2 : ℝ≥0∞) ^ J = 2 ^ (J - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hJ, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- **The plug-in charge of the tail-run counts at the unit charge in closed form**: for `k ≤ J`,
`Γ̂(R_k) = Σ_{j<J−k} 2^{-j} + 2^{-(J−k)}·3/2 + c·2^k/2`. -/
theorem countSystemSolution_tailRunCounts_closed {k : ℕ} (hk : k ≤ J) :
    passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) k =
      ∑ j ∈ range (J - k), 2⁻¹ ^ j + (3 * 2⁻¹ ^ (J - k) * 2⁻¹ + c * 2 ^ k * 2⁻¹) := by
  rw [countSystemSolution_tailRunCounts_of_le c J hk, countSystemSolution_tailRunCounts_level,
    div_eq_mul_inv, ← inv_two_pow_sub_mul_two_pow J hk]
  ring

/-- **The plug-in charge tends to the fibre point** `2 + (c/2)·2^k` of the inexact chain's law, for
the tail-run counts at the unit charge, at every rule `R_k`, as `J → ∞`. -/
theorem tendsto_countSystemSolution_tailRunCounts (k : ℕ) :
    Tendsto (fun J => passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) k)
      atTop (𝓝 (fibrePoint (c / 2) k)) := by
  have hsub : Tendsto (fun J : ℕ => J - k) atTop atTop := tendsto_sub_atTop_nat k
  have hgeo : Tendsto (fun J : ℕ => ∑ j ∈ range (J - k), (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 2) := by
    have h := (ENNReal.tendsto_nat_tsum fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j).comp hsub
    rwa [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] at h
  have hpow : Tendsto (fun J : ℕ => (2⁻¹ : ℝ≥0∞) ^ (J - k)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp hsub
  have h3 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hpow
    (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ⊤))) (Or.inr (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hlim := hgeo.add (h3.add (tendsto_const_nhds (x := (c : ℝ≥0∞) * 2 ^ k * 2⁻¹)))
  rw [mul_zero, zero_mul, zero_add] at hlim
  have htarget : (2 : ℝ≥0∞) + c * 2 ^ k * 2⁻¹ = fibrePoint (c / 2) k := by
    rw [fibrePoint, div_eq_mul_inv]; ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with J hJ
  exact (countSystemSolution_tailRunCounts_closed c J hJ).symm

/-- `fibrePoint t k = 2⁻¹·(2 + fibrePoint t (k + 1))`. -/
theorem fibrePoint_eq_half (t : ℝ≥0∞) (k : ℕ) :
    fibrePoint t k = 2⁻¹ * (1 + (1 + fibrePoint t (k + 1))) := by
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [fibrePoint, fibrePoint, pow_succ]
  calc (2 : ℝ≥0∞) + t * 2 ^ k = 2⁻¹ * 2 + 2⁻¹ * 2 + t * 2 ^ k * (2⁻¹ * 2) := by
        rw [h2, mul_one, one_add_one_eq_two]
    _ = 2⁻¹ * (1 + (1 + (2 + t * (2 ^ k * 2)))) := by
        rw [← one_add_one_eq_two]; ring

/-- **The plug-in shares tend to the read-off at the fibre point**: at every rule `R_k` and
production, as `J → ∞`, the share map at the tail-run counts read at their count-system solution
tends to the family of `(1/2, 1/2)` at `2 + (c/2)·2^k`, a profile of the inexact chain's fibre
(`CountableSkeleton.InexactChainWitness.fibre`). Here the charge is the unit charge. -/
theorem tendsto_countSystemShares_tailRunCounts (m0 : ∀ n, passStop.Production n → ℝ≥0∞)
    (k : ℕ) (b : Bool) :
    Tendsto (fun J => passStop.countSystemShares passStop.unitCharge m0 (tailRunCounts c J) k b)
      atTop (𝓝 (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint (c / 2)) k b)) := by
  set fp := fibrePoint (c / 2)
  have hfp : fp (k + 1) ≠ ⊤ := fibrePoint_ne_top (ENNReal.div_ne_top (by simp) two_ne_zero) _
  have hx := tendsto_countSystemSolution_tailRunCounts c (k + 1)
  have hg : ∀ b' : Bool, Tendsto (fun J => (1 : ℝ≥0∞) + (b'.toNat : ℝ≥0∞) *
      passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) (k + 1)) atTop
      (𝓝 (1 + (b'.toNat : ℝ≥0∞) * fp (k + 1))) := fun b' =>
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hx (Or.inr (by simp)))
  have hden := (hg false).add (hg true)
  have hD : (1 + ((false.toNat : ℕ) : ℝ≥0∞) * fp (k + 1)) +
      (1 + ((true.toNat : ℕ) : ℝ≥0∞) * fp (k + 1)) = 1 + (1 + fp (k + 1)) := by simp
  rw [hD] at hden
  have hlim := ENNReal.Tendsto.div (hg b) (Or.inr (by simp)) hden
    (Or.inl (by simpa using hfp))
  have htarget : (1 + (b.toNat : ℝ≥0∞) * fp (k + 1)) / (1 + (1 + fp (k + 1))) =
      passStop.lawFamily passStop.unitCharge halfLaw fp k b := by
    rw [lawFamily_apply, halfLaw_productionLaw, chain_prodCharge,
      show fp k = 2⁻¹ * (1 + (1 + fp (k + 1))) from fibrePoint_eq_half _ k,
      ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.mpr two_ne_zero)]
    simp [unitCharge]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop k] with J hJ
  have hN : ∀ b' : Bool, tailRunCounts c J k b' = 2 ^ J * 2⁻¹ ^ (k + 1) := fun b' => by
    cases b'
    · rw [tailRunCounts_false, if_neg (by omega), add_zero]
    · rw [tailRunCounts_true, if_neg (by omega), add_zero]
  have hA0 : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (k + 1) ≠ 0 := two_pow_mul_inv_pow_ne_zero J (k + 1)
  have hAt : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (k + 1) ≠ ⊤ := two_pow_mul_inv_pow_ne_top J (k + 1)
  rw [countSystemShares, shareAtCounts, if_neg (ruleMass_tailRunCounts_ne_zero c J k), tsum_bool,
    hN, hN, hN, ← mul_add, ENNReal.mul_div_mul_left _ _ hA0 hAt, chain_prodCharge,
    chain_prodCharge, chain_prodCharge]
  simp [unitCharge]

/-- **At `c = 2` the plug-in lands on the inexact chain's profile**: the limit of the plug-in shares
(`CountableSkeleton.InexactChainWitness.tendsto_countSystemShares_tailRunCounts`) is
`InexactChainWitness.shares`, the profile `sp(a at R_n) = 1/(2(2 + 2^n))`. Here the charge is the
unit charge. -/
theorem lawFamily_fibrePoint_one :
    passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint 1) = shares := by
  have h : fibrePoint 1 = solvedCharge := funext fun n => by rw [fibrePoint, one_mul]; rfl
  rw [h, ← pricedLaw_eq]
  exact isSolvedCharge_solvedCharge.lawFamily_pricedLaw passStop.isPositiveCharge_unitCharge

/-- **The tail-run counts per `2^J` converge to the expected uses of `(1/2, 1/2)` from `R_0`** at
every production. -/
theorem tendsto_tailRunCounts_div (k : ℕ) (b : Bool) :
    Tendsto (fun J => tailRunCounts c J k b / 2 ^ J) atTop
      (𝓝 (passStop.treeLawExpectedUses halfLaw.rows 0 k b)) := by
  have hv : passStop.treeLawExpectedUses halfLaw.rows 0 k b = 2⁻¹ ^ (k + 1) := by
    rw [treeLawExpectedUses_apply, treeLawVisitation_apply, NonnegKernel.green_apply,
      tsum_eq_single k fun n hn => by rw [chain_meanMatrix_pow_apply, if_neg (by omega)],
      chain_meanMatrix_pow_apply, if_pos (by omega), halfLaw_rows, pow_succ]
    simp only [chainMean_halfLaw, prod_const, card_range]
  rw [hv]
  have hE : Tendsto (fun J : ℕ => (if b then (if J ≤ k ∧ k < J + c * 2 ^ J then (1 : ℝ≥0∞)
      else 0) else (if k = J + c * 2 ^ J then 1 else 0)) / 2 ^ J) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)))
      (fun J => bot_le) (fun J => ?_)
    rw [← ENNReal.inv_pow, div_eq_mul_inv]
    refine mul_le_of_le_one_left bot_le ?_
    split_ifs <;> simp
  have h := (tendsto_const_nhds (x := (2⁻¹ : ℝ≥0∞) ^ (k + 1))).add hE
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun J => ?_)
  have hJ0 : (2 : ℝ≥0∞) ^ J ≠ 0 := pow_ne_zero _ two_ne_zero
  have hJt : (2 : ℝ≥0∞) ^ J ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hc : (2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (k + 1) / 2 ^ J = 2⁻¹ ^ (k + 1) := by
    rw [mul_comm]; exact ENNReal.mul_div_cancel_right hJ0 hJt
  change _ = ((2 : ℝ≥0∞) ^ J * 2⁻¹ ^ (k + 1) + _) / 2 ^ J
  rw [ENNReal.add_div, hc]

/-- The exact read-off of `(1/2, 1/2)` is its family at the fibre point `t = 0`. Here the charge is
the unit charge. -/
theorem chartInv_halfLaw_eq_lawFamily :
    passStop.chartInv passStop.unitCharge halfLaw =
      passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint 0) := by
  rw [chartInv]
  congr 1
  funext n
  rw [expectedCharge_halfLaw, fibrePoint, zero_mul, add_zero]

/-- **For `c ≠ 0` the plug-in limit is not the exact read-off**: the share vector the counts' limit
`t` names (the exact read-off of `(1/2, 1/2)`) differs from the limit of the plug-in shares
(`CountableSkeleton.InexactChainWitness.tendsto_countSystemShares_tailRunCounts`). Here the charge
is the unit charge. -/
theorem lawFamily_fibrePoint_ne_chartInv {c : ℕ} (hc : c ≠ 0) :
    passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint (c / 2)) ≠
      passStop.chartInv passStop.unitCharge halfLaw := by
  rw [chartInv_halfLaw_eq_lawFamily]
  intro h
  have := lawFamily_fibrePoint_injective h
  rw [ENNReal.div_eq_zero_iff] at this
  rcases this with h0 | h0
  · exact hc (by exact_mod_cast h0)
  · exact ENNReal.ofNat_ne_top h0

/-- **The deterministic consistency at counts fails on countable skeletons**: for every `c ≥ 0`, the
tail-run counts divided by `2^J` converge at every production to the expected uses of `(1/2, 1/2)`
from `R_0`, while the plug-in charge tends to the fibre point `2 + (c/2)·2^k` and the plug-in shares
to the family of `(1/2, 1/2)` there, which is the exact read-off only at `c = 0`. Here the charge is
the unit charge. -/
theorem tailRunCounts_plugIn_limits (c : ℕ) (m0 : ∀ n, passStop.Production n → ℝ≥0∞) :
    (∀ k b, Tendsto (fun J => tailRunCounts c J k b / 2 ^ J) atTop
      (𝓝 (passStop.treeLawExpectedUses halfLaw.rows 0 k b))) ∧
    (∀ k, Tendsto (fun J => passStop.countSystemSolution passStop.unitCharge (tailRunCounts c J) k)
      atTop (𝓝 (fibrePoint (c / 2) k))) ∧
    (∀ k b, Tendsto
      (fun J => passStop.countSystemShares passStop.unitCharge m0 (tailRunCounts c J) k b) atTop
      (𝓝 (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint (c / 2)) k b))) ∧
    (c ≠ 0 → passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint (c / 2)) ≠
      passStop.chartInv passStop.unitCharge halfLaw) :=
  ⟨tendsto_tailRunCounts_div c, tendsto_countSystemSolution_tailRunCounts c,
    tendsto_countSystemShares_tailRunCounts c m0, lawFamily_fibrePoint_ne_chartInv⟩

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
