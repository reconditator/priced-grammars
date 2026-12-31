/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RefusalSoundness
public import PricedGrammars.Witness.CountableSafeWallLimitWitness
import PricedGrammars.Countable.FlowsAndUses
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# The pass-or-stop chain: a flow of a law that does not finish, and two cones

The chain `R_n → a_n | ⟨R_{n+1}⟩` (`n ≥ 0`; the library's `passStop`, whose
terminal at `R_0` is read as `s → a` and whose terminal at `R_n`, `n ≥ 1`, as `b_n`) from the
start `s = R_0`.

*A flow of a law that does not finish.* The vector `N(R_n → ⟨R_{n+1}⟩) = 1`, zero on the
terminals, has the rows of the law that always passes; that law never stops, its tree-law visitation
from `R_0` is `1` at every rule, and `N` is its expected uses under the tree law. `N` conserves flow
with root mass `𝟙_{R_0}`, is anchored, and is the only nonnegative flow-conserving vector that puts
no use on any terminal; yet no law on the finished derivations from `R_0` puts no use on the
terminals, since every finished derivation ends in one.

*Two cones.* At the law `(1/2, 1/2)` the finite harmonic functions are the multiples of `2^n`
while the only finite invariant measure is `0`.

## Main definitions

* `CountableSkeleton.ChainFlowWitness.passLaw` — the law that always passes.
* `CountableSkeleton.ChainFlowWitness.chainFlow` — the flow along the chain.

## Main results

* `CountableSkeleton.ChainFlowWitness.extinctionVector_passLaw` — the law never finishes.
* `CountableSkeleton.ChainFlowWitness.treeLawVisitation_passLaw`,
  `CountableSkeleton.ChainFlowWitness.treeLawExpectedUses_passLaw` — its tree-law visitation is `1`
  and its tree-law expected uses are the flow.
* `CountableSkeleton.ChainFlowWitness.conservesFlow_chainFlow`,
  `CountableSkeleton.ChainFlowWitness.isAnchored_chainFlow` — the flow conserves flow with root
  mass `𝟙_{R_0}` and is anchored.
* `CountableSkeleton.ChainFlowWitness.eq_chainFlow_of_conservesFlow` — it is the only
  flow-conserving vector with no use on a terminal.
* `CountableSkeleton.ChainFlowWitness.one_le_tsum_tsum_useCount_terminal` — every law on the
  finished derivations from `R_0` uses the terminals at least once in expectation.
* `CountableSkeleton.ChainFlowWitness.meetsCountConditions_chainFlow`,
  `CountableSkeleton.ChainFlowWitness.eq_chainFlow_of_meetsCountConditions`,
  `CountableSkeleton.ChainFlowWitness.isRefusalCertificate_terminalConditions`,
  `CountableSkeleton.ChainFlowWitness.tsum_ruleMass_chainFlow` — the flow is the only
  flow-conserving vector meeting the conditions "no use of a terminal"; the certificate
  `ζ = (1, 1)`, `π ≡ −1` refuses them; the flow has infinite total.
* `CountableSkeleton.ChainFlowWitness.invariantMeasureCone_halfLaw`,
  `CountableSkeleton.ChainFlowWitness.isHarmonic_halfLaw_iff` — at `(1/2, 1/2)`: `𝒩_∞ = {0}`, and
  the harmonic functions are `c·2^n`.

## Modeling decisions

* The skeleton is the library's pass-or-stop chain; distinct terminal letters do not change a
  skeleton, so the terminals `a`, `b_n` of the grammar `s → a ∣ ⟨R_1⟩`, `R_n → b_n ∣ ⟨R_{n+1}⟩` are
  the chain's terminal productions.
* Count conditions with nonnegative coefficients and bound `0` on a nonnegative vector say that
  the vector vanishes on their support; they are written that way here.
* The flow `chainFlow` is defined as the limit profile `SafeWallLimitWitness.stayProfile` of the
  same chain: one function, `1` on the pass and `0` on the stop, read here as a count vector.

## Scope

A witness: one hand-built chain. The general readings are in
`PricedGrammars/Countable/Visitation.lean` and `PricedGrammars/Countable/FlowsAndUses.lean`.

## Tags

witness, countable skeleton, chain, flow conservation, invariant measure, harmonic function
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainFlowWitness

open InexactChainWitness
open SafeWallLimitWitness (stayProfile)

/-! ### The law that always passes and its flow -/

/-- **The law that always passes**: `R_n → ⟨R_{n+1}⟩` with probability one at every level. -/
def passLaw : passStop.ProperLaw where
  productionLaw _ := PMF.pure true

theorem passLaw_rows (n : ℕ) (b : Bool) : passLaw.rows n b = if b then 1 else 0 := by
  rw [ProperLaw.rows_apply]
  change (PMF.pure true : PMF Bool) b = _
  cases b <;> simp

theorem chainMean_passLaw (n : ℕ) : chainMean (fun _ b => b.toNat) passLaw.rows n = 1 := by
  rw [chainMean, tsum_bool, passLaw_rows, passLaw_rows]
  simp

/-- **The law that always passes never finishes.** -/
theorem extinctionVector_passLaw (n : ℕ) : passStop.extinctionVector passLaw.rows n = 0 := by
  rw [chain_extinctionVector_eq_of_linear passLaw (fun _ b => by cases b <;> simp)]
  simp [chainMean_passLaw]

/-- **The tree-law visitation of the law that always passes is `1` at every rule, from `R_0`.** -/
theorem treeLawVisitation_passLaw (n : ℕ) : passStop.treeLawVisitation passLaw.rows 0 n = 1 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply, tsum_eq_single n fun j hj => by
    rw [chain_meanMatrix_pow_apply, if_neg (by omega)]]
  rw [chain_meanMatrix_pow_apply, if_pos (by omega)]
  simp [chainMean_passLaw]

/-- **The flow along the chain**: one use of `R_n → ⟨R_{n+1}⟩` at every level, none of a
terminal. It is the function `SafeWallLimitWitness.stayProfile`, read as a count vector. -/
abbrev chainFlow : ∀ n, passStop.Production n → ℝ≥0∞ := SafeWallLimitWitness.stayProfile

/-- **The flow is the tree-law expected uses of the law that always passes, from `R_0`.** -/
theorem treeLawExpectedUses_passLaw : passStop.treeLawExpectedUses passLaw.rows 0 = chainFlow := by
  funext n b
  rw [treeLawExpectedUses_apply, treeLawVisitation_passLaw, one_mul, passLaw_rows]
  rfl

theorem chainFlow_eq_mul (n : ℕ) (b : Bool) :
    chainFlow n b = passStop.treeLawVisitation passLaw.rows 0 n * passLaw.rows n b := by
  rw [← treeLawExpectedUses_apply, treeLawExpectedUses_passLaw]

/-- **The flow conserves flow** with root mass `𝟙_{R_0}`. -/
theorem conservesFlow_chainFlow : passStop.ConservesFlow chainFlow (Pi.single 0 1) := by
  have h := (conservesFlow_mul_rows_iff passLaw (passStop.treeLawVisitation passLaw.rows 0) 0).2
    (treeLawVisitation_eq_single_add _ _)
  convert h using 1
  funext n b
  exact chainFlow_eq_mul n b

/-- **The flow is anchored** at `𝟙_{R_0}`: every level is reached from `R_0` through the passes. -/
theorem isAnchored_chainFlow : passStop.IsAnchored chainFlow (Pi.single 0 1) := by
  have hreach : ∀ n, Relation.ReflTransGen (passStop.UsedRefs chainFlow) 0 n := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ⟨true, by simp [chainFlow, stayProfile], ?_⟩
      rw [chain_mult_apply, if_pos rfl]
      simp
  exact fun n _ => ⟨0, by simp, hreach n⟩

/-- **The only vector conserving flow with root mass `𝟙_{R_0}` and no use on a terminal** is the
flow along the chain. -/
theorem eq_chainFlow_of_conservesFlow {N : ∀ n, passStop.Production n → ℝ≥0∞}
    (hc : passStop.ConservesFlow N (Pi.single 0 1)) (hterm : ∀ n, N n false = 0) :
    N = chainFlow := by
  have hmass : ∀ n, passStop.ruleMass N n = N n true := fun n => by
    rw [ruleMass_apply, tsum_bool, hterm, zero_add]
  have hin0 : passStop.countInflow N 0 = 0 :=
    ENNReal.tsum_eq_zero.2 fun T => by rw [chain_meanMatrix_apply, if_neg (by omega)]
  have hin : ∀ n, passStop.countInflow N (n + 1) = N n true := fun n => by
    rw [countInflow, tsum_eq_single n fun T hT => by
      rw [chain_meanMatrix_apply, if_neg (by omega)]]
    rw [chain_meanMatrix_apply, if_pos rfl, chainMean, tsum_bool, hterm]
    simp
  have hall : ∀ n, N n true = 1 := by
    intro n
    induction n with
    | zero =>
      have := hc 0
      rw [hmass, hin0, add_zero] at this
      simpa using this
    | succ n ih =>
      have := hc (n + 1)
      rw [hmass, hin, ih] at this
      simpa using this
  funext n b
  cases b
  · rw [hterm]; rfl
  · rw [hall]; rfl

/-- Every finished derivation from `R_m` uses a terminal at least once. -/
theorem one_le_tsum_useCount_terminal {m : ℕ} (τ : passStop.Derivation m) :
    1 ≤ ∑' n, τ.useCount (R := n) false := by
  induction τ with
  | @node m b ch ih =>
    cases b with
    | false =>
      refine le_trans ?_ (ENNReal.le_tsum m)
      rw [Derivation.useCount, Derivation.statisticSum, Derivation.nodeSum]
      simp
    | true =>
      have hsupp : m + 1 ∈ (passStop.mult m true).support := by
        rw [Finsupp.mem_support_iff, chain_mult_apply, if_pos rfl]
        simp
      have hpos : 0 < passStop.mult m true (m + 1) := by
        rw [chain_mult_apply, if_pos rfl]
        simp
      refine (ih (m + 1) ⟨0, hpos⟩).trans (ENNReal.tsum_le_tsum fun n => ?_)
      unfold Derivation.useCount Derivation.statisticSum
      conv_rhs => rw [Derivation.nodeSum]
      refine le_add_left ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∑ i, Derivation.nodeSum _
        (ch S i)) (fun _ _ => zero_le) hsupp)
      exact Finset.single_le_sum (f := fun i => Derivation.nodeSum _ (ch (m + 1) i))
        (fun _ _ => zero_le) (Finset.mem_univ (⟨0, hpos⟩ : Fin (passStop.mult m true (m + 1))))

/-- **No law on the finished derivations from `R_0` avoids the terminals**: for every law `μ` on
them, the expected uses of the terminals sum to at least one. -/
theorem one_le_tsum_tsum_useCount_terminal (μ : PMF (passStop.Derivation 0)) :
    1 ≤ ∑' n, ∑' τ, μ τ * τ.useCount (R := n) false := by
  rw [ENNReal.tsum_comm]
  calc (1 : ℝ≥0∞) = ∑' τ, μ τ * 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' τ, ∑' n, μ τ * τ.useCount (R := n) false := by
      refine ENNReal.tsum_le_tsum fun τ => ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (one_le_tsum_useCount_terminal τ) zero_le

/-! ### Count conditions on the terminals and the refusal certificate -/

/-- **The two count conditions**: the uses of the terminal of `R_0` (the production `s → a`), and
the uses of the terminals of `R_n`, `n ≥ 1` (the `b_n`); each bounded by `0`. -/
def terminalConditions : Fin 2 → ∀ n, passStop.Production n → ℝ :=
  ![fun n b => if n = 0 ∧ b = false then 1 else 0, fun n b => if n ≠ 0 ∧ b = false then 1 else 0]

theorem terminalConditions_nonneg (i : Fin 2) (n : ℕ) (b : Bool) :
    0 ≤ terminalConditions i n b := by
  fin_cases i <;> by_cases h : n = 0 <;> cases b <;> simp [terminalConditions, h]

/-- **The flow along the chain meets the conditions.** -/
theorem meetsCountConditions_chainFlow :
    passStop.MeetsCountConditions terminalConditions 0 chainFlow := by
  refine ⟨fun n b => by cases b <;> simp [chainFlow, stayProfile], fun i => ?_⟩
  have h0 : (fun x : Σ n, passStop.Production n =>
      terminalConditions i x.1 x.2 * (chainFlow x.1 x.2).toReal) = 0 := by
    funext x
    obtain ⟨n, b⟩ := x
    cases b <;> fin_cases i <;> simp [terminalConditions, chainFlow, stayProfile]
  rw [h0]
  exact ⟨summable_zero, tsum_zero.le⟩

/-- **The flow is the only vector conserving flow with root mass `𝟙_{R_0}` and meeting the
conditions.** -/
theorem eq_chainFlow_of_meetsCountConditions {N : ∀ n, passStop.Production n → ℝ≥0∞}
    (hc : passStop.ConservesFlow N (Pi.single 0 1))
    (hm : passStop.MeetsCountConditions terminalConditions 0 N) : N = chainFlow := by
  refine eq_chainFlow_of_conservesFlow hc fun n => ?_
  set i : Fin 2 := if n = 0 then 0 else 1 with hi
  obtain ⟨hsum, hle⟩ := hm.2 i
  have hnn : ∀ x : Σ n, passStop.Production n,
      0 ≤ terminalConditions i x.1 x.2 * (N x.1 x.2).toReal := fun x =>
    mul_nonneg (terminalConditions_nonneg _ _ _) ENNReal.toReal_nonneg
  have hterm := (hsum.le_tsum ⟨n, false⟩ fun j _ => hnn j).trans hle
  have hone : terminalConditions i n false = 1 := by
    by_cases h : n = 0 <;> simp [hi, h, terminalConditions]
  rw [hone, one_mul, Pi.zero_apply] at hterm
  have hreal : (N n false).toReal = 0 := le_antisymm hterm ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff _).1 hreal with h | h
  · exact h
  · exact absurd h (hm.1 n false)

/-- **The refusal certificate `ζ = (1, 1)`, `π ≡ −1`**: every reduced cost is `0` and the value is
`−1`, so it refuses the conditions although the flow along the chain meets them; the telescoping
argument fails because the flow has infinite total (`tsum_ruleMass_chainFlow`). -/
theorem isRefusalCertificate_terminalConditions :
    passStop.IsRefusalCertificate terminalConditions 0 0 (fun _ => 1) (fun _ => -1) := by
  have hr : ∀ n (b : passStop.Production n),
      passStop.refusalReducedCost terminalConditions (fun _ => 1) (fun _ => -1) n b = 0 := by
    intro n b
    rw [refusalReducedCost, Fin.sum_univ_two]
    cases b
    · have hbody : passStop.mult n false = 0 := by simp
      rw [hbody, Finsupp.sum_zero_index]
      by_cases h : n = 0 <;> simp [terminalConditions, h]
    · have hbody : passStop.mult n true = Finsupp.single (n + 1) 1 := by simp
      rw [hbody, Finsupp.sum_single_index (by simp)]
      simp [terminalConditions]
  refine ⟨fun _ => zero_le_one, fun n b => (hr n b).ge, Or.inl ?_⟩
  simp [Skeleton.refusalValue]

/-- **The flow along the chain has infinite total.** -/
theorem tsum_ruleMass_chainFlow : ∑' n, passStop.ruleMass chainFlow n = ⊤ := by
  have h : ∀ n, passStop.ruleMass chainFlow n = 1 := fun n => by
    rw [ruleMass_apply, tsum_bool]
    simp [chainFlow, stayProfile]
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### Two cones at the law `(1/2, 1/2)` -/

/-- **At `(1/2, 1/2)` the only finite invariant measure is `0`.** -/
theorem invariantMeasureCone_halfLaw : passStop.invariantMeasureCone halfLaw.rows = {0} := by
  ext ϰ
  constructor
  · rintro ⟨hh, -⟩
    have hz : ∀ n, ϰ n = 0 := by
      intro n
      induction n with
      | zero =>
        rw [← hh]
        exact chain_transpose_meanMatrix_smul_zero _ _
      | succ n ih =>
        rw [← hh, chain_transpose_meanMatrix_smul_succ, ih, mul_zero]
    exact funext hz
  · rintro rfl
    refine ⟨?_, fun _ => by simp⟩
    simp [NonnegKernel.IsHarmonic]

/-- **At `(1/2, 1/2)` the harmonic functions are the multiples of `2^n`.** -/
theorem isHarmonic_halfLaw_iff (h : ℕ → ℝ≥0∞) :
    (passStop.meanMatrix halfLaw.rows).IsHarmonic h ↔ ∃ t, h = fun n => t * 2 ^ n := by
  constructor
  · intro hh
    refine ⟨h 0, funext fun n => ?_⟩
    have hrec := (chain_isHarmonic_iff _ h).1 hh
    induction n with
    | zero => simp
    | succ n ih =>
      have := hrec n
      rw [chainMean_halfLaw] at this
      calc h (n + 1) = 2 * (2⁻¹ * h (n + 1)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ = h 0 * 2 ^ (n + 1) := by rw [this, ih, pow_succ]; ring
  · rintro ⟨t, rfl⟩
    exact InexactChainSpineWitness.isHarmonic_two_pow_mul t

end ChainFlowWitness

end CountableSkeleton

end PricedGrammars
