/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableChainFinishingWitness
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainHeights
import PricedGrammars.Countable.ClassDDomination

/-!
# Witnesses: a finishing floor and a bounded Perron vector are each needed in class T

Two chain grammars, each with two of the three conditions of class T and a law that survives.

* **Without a finishing floor.** The pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` with pass probability
  `p_n = 1 - 4^{-(n+1)}` (`PricedGrammars.CountableSkeleton.PassStopChainsWitness.survivingLaw`):
  every production has at most one reference, the mean matrix has the bounded Perron vector
  `v(n) = 1/Π_{k<n} p_k` (between `1` and `3/2`) with eigenvalue `1`, and the law survives; it has
  no finishing floor, since `Q_{R_n}(height ≤ j) = 1 - Π_{i<j} p_{n+i} → 0` as `n → ∞`.
* **Without a bounded Perron vector.** The chain `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩` at
  `(1/4, 1/2 - 2/(k+5), 1/4 + 2/(k+5))`
  (`PricedGrammars.CountableSkeleton.ChainFinishingWitness.endLaw` at `c = 2`): every production has
  at most two references, the terminal production has probability `1/4` at every rule (a finishing
  floor), and the law survives; its mean matrix has no bounded Perron vector at any eigenvalue,
  since an eigenvector would satisfy `v(n) Π_{k<n}(1 + 2/(k+5)) = ρ^n v(0)` with the product equal
  to `(n+5)(n+6)/30`.

## Main results

* `PricedGrammars.CountableSkeleton.PassStopChainsWitness.survivingPerronVector`,
  `PricedGrammars.CountableSkeleton.PassStopChainsWitness.survivingPerronVector_radius` — T1 with
  `ρ_pf = 1`.
* `PricedGrammars.CountableSkeleton.PassStopChainsWitness.refsBoundedBy_one` — T2.
* `PricedGrammars.CountableSkeleton.PassStopChainsWitness.not_hasFinishingFloor_survivingLaw` —
  T3 fails (the law survives:
  `PricedGrammars.CountableSkeleton.PassStopChainsWitness.not_isFinishing_survivingLaw`).
* `PricedGrammars.CountableSkeleton.ChainFinishingWitness.hasFinishingFloor_endLaw` — T3 for every
  member of the family.
* `PricedGrammars.CountableSkeleton.ChainFinishingWitness.isEmpty_boundedPerronVector_endLaw_two` —
  T1 fails at `c = 2` (T2:
  `PricedGrammars.CountableSkeleton.ChainFinishingWitness.refsBoundedBy_two`; survival:
  `PricedGrammars.CountableSkeleton.ChainFinishingWitness.isFinishing_endLaw_iff`).

## Modeling decisions

* The laws are those of the witness modules this one extends; this module adds facts only, and
  one definition, the Perron vector of the pass/stop chain.

## Scope

Witnesses. The global rate of the second chain is not computed here. No witness here keeps the
other two conditions and drops boundedly many references per production alone.

## Tags

witness, class T, bounded Perron vector, finishing floor, chain
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-- The pass probability of the surviving law. -/
theorem chainMean_survivingLaw (n : ℕ) :
    chainMean (fun _ b => b.toNat) survivingLaw.rows n =
      ENNReal.ofReal (1 - ((4 : ℝ) ^ (n + 1))⁻¹) := by
  simp only [survivingLaw, chainMean_passLaw]

theorem chainMean_survivingLaw_pos (n : ℕ) :
    0 < chainMean (fun _ b => b.toNat) survivingLaw.rows n := by
  rw [chainMean_survivingLaw, ENNReal.ofReal_pos, sub_pos]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))

theorem chainMean_survivingLaw_le_one (n : ℕ) :
    chainMean (fun _ b => b.toNat) survivingLaw.rows n ≤ 1 := by
  rw [chainMean_survivingLaw]
  exact ENNReal.ofReal_le_one.2 (sub_le_self _ (by positivity))

/-- **The productions of the pass/stop chain have at most one reference** (T2). -/
theorem refsBoundedBy_one : passStop.RefsBoundedBy 1 :=
  chain_refsBoundedBy_iff.mpr fun _ b => Bool.toNat_le b

/-- The product of the first `n` pass probabilities lies between `2/3` and `1`. -/
theorem prod_chainMean_survivingLaw_bounds (n : ℕ) :
    ENNReal.ofReal (2 / 3) ≤ ∏ i ∈ range n, chainMean (fun _ b => b.toNat) survivingLaw.rows i ∧
      ∏ i ∈ range n, chainMean (fun _ b => b.toNat) survivingLaw.rows i ≤ 1 :=
  ⟨two_thirds_le_prod n, prod_le_one' fun i _ => chainMean_survivingLaw_le_one i⟩

/-- **The bounded Perron vector of the pass/stop chain**: `v(n) = 1/Π_{k<n} p_k`, eigenvalue `1`,
between `1` and `3/2`. -/
def survivingPerronVector : (passStop.meanMatrix survivingLaw.rows).BoundedPerronVector where
  radius := 1
  vec n := (∏ i ∈ range n, chainMean (fun _ b => b.toNat) survivingLaw.rows i)⁻¹
  eq := by
    funext n
    rw [chain_meanMatrix_smul_apply, one_smul, prod_range_succ]
    have h0 := (chainMean_survivingLaw_pos n).ne'
    have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (chainMean_survivingLaw_le_one n)
    have hA0 : ∏ i ∈ range n, chainMean (fun _ b => b.toNat) survivingLaw.rows i ≠ 0 :=
      (lt_of_lt_of_le (by simp) (prod_chainMean_survivingLaw_bounds n).1).ne'
    have hAt : ∏ i ∈ range n, chainMean (fun _ b => b.toNat) survivingLaw.rows i ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (prod_chainMean_survivingLaw_bounds n).2
    rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel h0 ht, mul_one]
  lower := ⟨1, one_pos, fun n => by
    rw [ENNReal.coe_one, ENNReal.one_le_inv]
    exact (prod_chainMean_survivingLaw_bounds n).2⟩
  upper := ⟨3 / 2, fun n => by
    have h := ENNReal.inv_le_inv.2 (prod_chainMean_survivingLaw_bounds n).1
    refine h.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp⟩

/-- The eigenvalue of the Perron vector of the pass/stop chain is `1`. -/
theorem survivingPerronVector_radius : survivingPerronVector.radius = 1 := rfl

/-- **The surviving pass/stop law has no finishing floor**: at every height `j` the mass of the
derivations of `R_n` of height at most `j` tends to zero as `n → ∞`. -/
theorem not_hasFinishingFloor_survivingLaw : ¬ passStop.HasFinishingFloor survivingLaw.rows := by
  rintro ⟨j, c, hc, hfl⟩
  have hmean : Tendsto (fun n => chainMean (fun _ b => b.toNat) survivingLaw.rows n) atTop
      (𝓝 1) := by
    simp only [chainMean_survivingLaw]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.tendsto_ofReal ?_
    have h4 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
      simp only [← inv_pow]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub h4
  have hprod : Tendsto (fun n => ∏ i ∈ range j,
      chainMean (fun _ b => b.toNat) survivingLaw.rows (n + i)) atTop (𝓝 1) := by
    rw [show (1 : ℝ≥0∞) = ∏ _i ∈ range j, (1 : ℝ≥0∞) by simp]
    exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => hmean.comp (tendsto_add_atTop_nat i))
      fun _ _ => ENNReal.one_ne_top
  have hmass : Tendsto (fun n => passStop.heightMass survivingLaw.rows j n) atTop (𝓝 0) := by
    simp only [heightMass_eq_iterate,
      chain_iterate_generatingMap_zero_of_linear _ survivingLaw (fun _ b => Bool.toNat_le b)]
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hprod (Or.inl ENNReal.one_ne_top)
    simpa using h
  obtain ⟨n, hn⟩ := (hmass.eventually (gt_mem_nhds hc)).exists
  exact absurd (hfl n) (not_le.2 hn)

end PassStopChainsWitness

namespace ChainFinishingWitness

/-- **Every member of the end-mean-one family has a finishing floor**: the terminal production has
probability `1/4` at every rule. -/
theorem hasFinishingFloor_endLaw {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 5 / 2) :
    endChain.HasFinishingFloor (endLaw c hc0 hc1).rows := by
  refine hasFinishingFloor_of_terminal (c := ENNReal.ofReal (1 / 4)) (by norm_num) fun k =>
    ⟨0, by simp [IsTerminal], ?_⟩
  change ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (endRow c k 0)
  simp [endRow]

/-- The product of the first `n` chain means at `c = 2` is `(n+5)(n+6)/30`. -/
theorem prod_chainMean_endLaw_two (n : ℕ) :
    ∏ i ∈ range n, chainMean (fun _ i => i.val) (endLaw 2 (by norm_num) (by norm_num)).rows i =
      ENNReal.ofReal (((n : ℝ) + 5) * ((n : ℝ) + 6) / 30) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ, ih, chainMean_endLaw, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- **The end-mean-one chain at `c = 2` has no bounded Perron vector** at any eigenvalue. -/
theorem isEmpty_boundedPerronVector_endLaw_two :
    IsEmpty (endChain.meanMatrix (endLaw 2 (by norm_num) (by norm_num)).rows).BoundedPerronVector
    := by
  refine ⟨fun P => ?_⟩
  set Q := endLaw 2 (by norm_num) (by norm_num)
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  set A : ℕ → ℝ≥0∞ := fun n => ∏ i ∈ range n, chainMean (fun _ i => i.val) Q.rows i with hAdef
  have hstep : ∀ k, chainMean (fun _ i => i.val) Q.rows k * P.vec (k + 1) =
      P.radius * P.vec k := fun k => by
    have h := congrFun P.eq k
    rwa [chain_meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul] at h
  have hA : ∀ n, A n * P.vec n = P.radius ^ n * P.vec 0 := fun n => by
    induction n with
    | zero => simp [hAdef]
    | succ n ih =>
      rw [hAdef]
      simp only
      rw [prod_range_succ, mul_assoc, hstep, ← mul_assoc, mul_comm _ P.radius, mul_assoc]
      rw [show ∏ i ∈ range n, chainMean (fun _ i => i.val) Q.rows i = A n from rfl, ih,
        pow_succ, mul_comm (P.radius ^ n) P.radius, mul_assoc]
  -- `(A n v n)² = A (2n) v (2n) v 0`
  have hsq : ∀ n, (A n * P.vec n) ^ 2 = A (2 * n) * P.vec (2 * n) * P.vec 0 := fun n => by
    rw [hA, hA, mul_pow, ← pow_mul, mul_comm n 2, sq]
    ring
  set N : ℕ := ⌈20 * (b : ℝ) ^ 2 / (a : ℝ) ^ 2⌉₊ + 1 with hN
  have hle : A N ^ 2 * (a : ℝ≥0∞) ^ 2 ≤ A (2 * N) * b * b := by
    calc A N ^ 2 * (a : ℝ≥0∞) ^ 2 = (A N * a) ^ 2 := by ring
      _ ≤ (A N * P.vec N) ^ 2 := by gcongr; exact ha N
      _ = A (2 * N) * P.vec (2 * N) * P.vec 0 := hsq N
      _ ≤ A (2 * N) * b * b := by gcongr; exacts [hb _, hb 0]
  have hAN : ∀ n, A n = ENNReal.ofReal (((n : ℝ) + 5) * ((n : ℝ) + 6) / 30) :=
    prod_chainMean_endLaw_two
  rw [hAN, hAN] at hle
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  -- the real contradiction
  have ha' : (0 : ℝ) < a := ha0
  have hx : (0 : ℝ) < ((N : ℝ) + 5) * ((N : ℝ) + 6) / 30 := by positivity
  have h2N : (((2 * N : ℕ) : ℝ) + 5) * (((2 * N : ℕ) : ℝ) + 6) / 30 ≤
      4 * (((N : ℝ) + 5) * ((N : ℝ) + 6) / 30) := by
    push_cast
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hkey : (((N : ℝ) + 5) * ((N : ℝ) + 6) / 30) * (a : ℝ) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2N
      (by positivity)) (by positivity))
    have h2 : (((N : ℝ) + 5) * ((N : ℝ) + 6) / 30) * ((((N : ℝ) + 5) * ((N : ℝ) + 6) / 30) *
        (a : ℝ) ^ 2) ≤ (((N : ℝ) + 5) * ((N : ℝ) + 6) / 30) * (4 * (b : ℝ) ^ 2) := by
      nlinarith [h1]
    exact le_of_mul_le_mul_left h2 hx
  have hNge : 20 * (b : ℝ) ^ 2 / (a : ℝ) ^ 2 < N := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (20 * (b : ℝ) ^ 2 / (a : ℝ) ^ 2)]
  have hNle : (N : ℝ) / 5 ≤ ((N : ℝ) + 5) * ((N : ℝ) + 6) / 30 := by
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hlt : 20 * (b : ℝ) ^ 2 / (a : ℝ) ^ 2 * (a : ℝ) ^ 2 < (N : ℝ) * (a : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hNge (by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hlt
  have hle2 : (N : ℝ) / 5 * (a : ℝ) ^ 2 ≤ ((N : ℝ) + 5) * ((N : ℝ) + 6) / 30 * (a : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hNle (by positivity)
  linarith

end ChainFinishingWitness

end CountableSkeleton

end PricedGrammars

end
