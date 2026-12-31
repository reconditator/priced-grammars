/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness

/-!
# Without a charge floor the grow values need not converge

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` charge the pass `4^{−(n+1)}`, and the stop at `R_n` the
amount `1` at even `n` and `4^{−n}/2` at odd `n`. Give the stop the share `γ(a)·4^{−(n+1)}/2` and
the pass the rest. The skeleton is productive, the shares are a profile and the charge is positive,
with finitely many productions at every rule, so the rule floor holds; there is no charge floor. The
grow value at level `n + 1` at `R_0` carries the stop's charge at `R_n` down the chain: it is at
least `1` at even `n` and at most `1/2` at odd `n`. So the grow values at `R_0`, and with them the
least fixed points of the grow grammars at `(R_0, 0)`, do not converge.

Two bounds pass down the chain. If `x(R_{n+1}) ≥ 1` then `Φ(x)(R_n) ≥ 1`, and if
`x(R_{n+1}) ≤ 4^{−(n+1)}/2` then `Φ(x)(R_n) ≤ 4^{−n}/2`.

## Main results

* `OscillatingGrowWitness.one_le_growValue`, `OscillatingGrowWitness.growValue_le` — the two bounds
  on the grow values; `OscillatingGrowWitness.growValue_zero_bounds` — the two bounds at `R_0`.
* `OscillatingGrowWitness.not_tendsto_growValue_zero`,
  `OscillatingGrowWitness.not_tendsto_chargedLfp_growGrammar_zero` — no limit at `R_0`.

## Modeling decisions

* The chain is `CountableSkeleton.SolvedChargeContinuumWitness.passChain` with one reference in the
  pass production; `true` is the pass.

## Scope

A witness at one charge and one profile. The solved charges of the chain are not computed.

## Tags

countable skeleton, witness, grow grammar, depth limit, charge floor, convergence
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingGrowWitness

open SolvedChargeContinuumWitness (passChain productive_passChain isGrowKept_false
  isGrowKept_of_two_le not_isGrowKept_one_true)

/-- The pass charge `4^{−(n+1)}`. -/
def passFee (n : ℕ) : ℝ≥0 := (1 / 4) ^ (n + 1)

/-- The stop's charge: `1` at even levels, `4^{−n}/2` at odd ones. -/
def stopFee (n : ℕ) : ℝ≥0 := if Even n then 1 else 2 * passFee n

/-- **The charge of the oscillating grow witness**: `4^{−(n+1)}` at the pass of `R_n`, and at its
stop `1` at even `n` and `4^{−n}/2` at odd `n`. -/
def swingCharge : ℕ → Bool → ℝ≥0 := fun n b => if b then passFee n else stopFee n

/-- The stop's share `γ(a)·4^{−(n+1)}/2`. -/
def stopShare (n : ℕ) : ℝ := stopFee n * passFee n / 2

/-- **The profile of the oscillating grow witness**: the stop of `R_n` has share
`γ(a)·4^{−(n+1)}/2`, with `γ(a)` its charge, and the pass the rest. -/
def swingShares : ℕ → Bool → ℝ≥0∞ := fun n b =>
  ENNReal.ofReal (if b then 1 - stopShare n else stopShare n)

theorem passFee_pos (n : ℕ) : 0 < passFee n := by unfold passFee; positivity

theorem passFee_le (n : ℕ) : (passFee n : ℝ) ≤ 1 / 4 := by
  have h : ((1 / 4 : ℝ)) ^ (n + 1) ≤ (1 / 4) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  simpa [passFee] using h

theorem passFee_succ (n : ℕ) : (passFee (n + 1) : ℝ) = passFee n / 4 := by
  simp only [passFee, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [pow_succ _ (n + 1)]
  ring

theorem stopFee_pos (n : ℕ) : 0 < stopFee n := by
  unfold stopFee
  split_ifs
  · exact one_pos
  · exact mul_pos two_pos (passFee_pos n)

theorem stopFee_le_one (n : ℕ) : (stopFee n : ℝ) ≤ 1 := by
  unfold stopFee
  split_ifs
  · simp
  · rw [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [passFee_le n]

theorem stopShare_pos (n : ℕ) : 0 < stopShare n := by
  have h1 : (0 : ℝ) < stopFee n := stopFee_pos n
  have h2 : (0 : ℝ) < passFee n := passFee_pos n
  unfold stopShare
  positivity

theorem stopShare_le (n : ℕ) : stopShare n ≤ 1 / 8 := by
  have h1 : (0 : ℝ) < stopFee n := stopFee_pos n
  have h2 : (0 : ℝ) < passFee n := passFee_pos n
  unfold stopShare
  nlinarith [stopFee_le_one n, passFee_le n]

theorem swingCharge_pos (n : ℕ) (b : Bool) : 0 < swingCharge n b := by
  cases b
  · exact stopFee_pos n
  · exact passFee_pos n

theorem swingShares_pos_ne_top (n : ℕ) (b : Bool) : 0 < swingShares n b ∧ swingShares n b ≠ ⊤ := by
  refine ⟨ENNReal.ofReal_pos.2 ?_, ENNReal.ofReal_ne_top⟩
  cases b
  · exact stopShare_pos n
  · exact show (0 : ℝ) < 1 - stopShare n by linarith [stopShare_le n]

theorem isShareProfile_swingShares : (passChain 1).IsShareProfile swingShares :=
  ⟨fun n b => swingShares_pos_ne_top n b, fun n => by
    change ∑' b : Bool, swingShares n b = 1
    rw [tsum_bool]
    simp only [swingShares, Bool.false_eq_true, if_false, if_true]
    rw [← ENNReal.ofReal_add (stopShare_pos n).le (by linarith [stopShare_le n])]
    simp⟩

/-- The rule floor holds: finitely many productions and a positive charge. Here the charge and
shares are those of the oscillating grow witness. -/
theorem hasPositiveRuleFloor_swing : (passChain 1).HasPositiveRuleFloor swingCharge swingShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
    (fun _ => inferInstanceAs (Finite Bool)) (fun n b => swingCharge_pos n b)
    fun n b => (swingShares_pos_ne_top n b).2

/-- The charge has no floor. Here the charge is that of the oscillating grow witness. -/
theorem not_hasChargeFloor_swingCharge : ¬ (passChain 1).HasChargeFloor swingCharge := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (show (1 / 4 : ℝ≥0) < 1 by
    rw [div_lt_one (by norm_num)]; norm_num)
  have h1 : c ≤ (1 / 4 : ℝ≥0) ^ (n + 1) := h n true
  refine absurd (h1.trans ?_) (not_le.2 hn)
  exact pow_le_pow_of_le_one zero_le (by rw [div_le_one (by norm_num)]; norm_num) (by omega)

/-- The charged operator at `R_n` in real numbers: the stop's term is `4^{−(n+1)}/2`. Here
`x(R_{n+1}) = t` is finite, `t ≥ 0`, and the charge and shares are those of the oscillating grow
witness. -/
theorem chargedPhiAtShares_ofReal (x : ℕ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hx : x (n + 1) = ENNReal.ofReal t) :
    (passChain 1).chargedPhiAtShares swingCharge swingShares x n =
      ENNReal.ofReal ((passFee n / 2 + (1 - stopShare n) / (passFee n + t))⁻¹) := by
  have h1 : (0 : ℝ) < stopFee n := stopFee_pos n
  have h2 : (0 : ℝ) < passFee n := passFee_pos n
  have h3 := stopShare_le n
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, hx]
  simp only [swingShares, swingCharge, Bool.false_eq_true, if_false, if_true, Bool.toNat_false,
    Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  have e1 : ENNReal.ofReal (stopShare n) / (stopFee n : ℝ≥0∞) = ENNReal.ofReal (passFee n / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos h1]
    congr 1
    unfold stopShare
    field_simp
  have e2 : ENNReal.ofReal (1 - stopShare n) / ((passFee n : ℝ≥0∞) + ENNReal.ofReal t) =
      ENNReal.ofReal ((1 - stopShare n) / (passFee n + t)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add h2.le ht,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
  have h4 : 0 < (1 - stopShare n) / (passFee n + t) := div_pos (by linarith) (by positivity)
  rw [e1, e2, ← ENNReal.ofReal_add (by positivity) h4.le, ← ENNReal.ofReal_inv_of_pos
    (by positivity)]

/-- **The bound from below passes down**: from at least `1` at `R_{n+1}` to at least `1` at `R_n`.
Here the charge and shares are those of the oscillating grow witness. -/
theorem one_le_chargedPhiAtShares {x : ℕ → ℝ≥0∞} {n : ℕ} (hx : 1 ≤ x (n + 1)) :
    1 ≤ (passChain 1).chargedPhiAtShares swingCharge swingShares x n := by
  have h2 : (0 : ℝ) < passFee n := passFee_pos n
  have h3 := passFee_le n
  have h4 := stopShare_pos n
  have h5 := stopShare_le n
  have hmono : (passChain 1).chargedPhiAtShares swingCharge swingShares (fun _ => 1) n ≤
      (passChain 1).chargedPhiAtShares swingCharge swingShares x n := by
    rw [chain_chargedPhiAtShares_apply, chain_chargedPhiAtShares_apply]
    unfold chainPricingStep
    exact ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p =>
      ENNReal.div_le_div_left (by gcongr) _)
  refine le_trans ?_ hmono
  rw [chargedPhiAtShares_ofReal _ zero_le_one n (by simp), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : 0 < (1 - stopShare n) / (passFee n + 1) := div_pos (by linarith) (by positivity)
  rw [one_le_inv₀ (by positivity)]
  have h7 : (1 - stopShare n) / (passFee n + 1) ≤ 1 - passFee n / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The bound from above passes down**: from at most `4^{−(n+1)}/2` at `R_{n+1}` to at most
`4^{−n}/2` at `R_n`. Here the charge and shares are those of the oscillating grow witness. -/
theorem chargedPhiAtShares_le {x : ℕ → ℝ≥0∞} {n : ℕ}
    (hx : x (n + 1) ≤ ENNReal.ofReal (2 * passFee (n + 1))) :
    (passChain 1).chargedPhiAtShares swingCharge swingShares x n ≤
      ENNReal.ofReal (2 * passFee n) := by
  have h2 : (0 : ℝ) < passFee n := passFee_pos n
  have h5 := stopShare_le n
  have hmono : (passChain 1).chargedPhiAtShares swingCharge swingShares x n ≤
      (passChain 1).chargedPhiAtShares swingCharge swingShares
        (fun _ => ENNReal.ofReal (2 * passFee (n + 1))) n := by
    rw [chain_chargedPhiAtShares_apply, chain_chargedPhiAtShares_apply]
    unfold chainPricingStep
    exact ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p =>
      ENNReal.div_le_div_left (by gcongr) _)
  refine hmono.trans ?_
  rw [chargedPhiAtShares_ofReal _ (by positivity) n rfl, passFee_succ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : 0 < (1 - stopShare n) / (passFee n + 2 * (passFee n / 4)) :=
    div_pos (by linarith) (by positivity)
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  have h7 : (2 * (passFee n : ℝ))⁻¹ ≤ (1 - stopShare n) / (passFee n + 2 * (passFee n / 4)) := by
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The grow values -/

/-- From the second level on the rescaled kept shares are the shares. Here the shares are those of
the oscillating grow witness. -/
theorem growKeptShares_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (passChain 1).growKeptShares swingShares k = swingShares := by
  funext n b
  have hmem : ∀ b : Bool, b ∈ {p | (passChain 1).IsGrowKept k (R := n) p} :=
    fun b => isGrowKept_of_two_le hk n b
  have hS : (passChain 1).shareScale ((passChain 1).keptShares swingShares
      fun _ => {p | (passChain 1).IsGrowKept k p}) n = 1 := by
    rw [shareScale_apply, ← isShareProfile_swingShares.2 n, shareScale_apply]
    exact tsum_congr fun b => by rw [keptShares_apply, Set.indicator_of_mem (hmem b)]
  rw [growKeptShares, hS, div_one, keptShares_apply, Set.indicator_of_mem (hmem b)]

/-- The grow value at the first level is the stop's charge: only the stop is kept. Here the charge
and shares are those of the oscillating grow witness. -/
theorem growValue_one (n : ℕ) :
    (passChain 1).growValue swingCharge swingShares 1 n = stopFee n := by
  have h1 : {p | (passChain 1).IsGrowKept 1 (R := n) p}.indicator (swingShares n) false =
      swingShares n false := Set.indicator_of_mem (isGrowKept_false 1 n) _
  have h2 : {p | (passChain 1).IsGrowKept 1 (R := n) p}.indicator (swingShares n) true = 0 :=
    Set.indicator_of_notMem (not_isGrowKept_one_true one_ne_zero n) _
  have hS : (passChain 1).shareScale ((passChain 1).keptShares swingShares
      fun _ => {p | (passChain 1).IsGrowKept 1 p}) n = swingShares n false := by
    rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool, keptShares_apply, keptShares_apply, h1, h2, add_zero]
  have hf : (passChain 1).growKeptShares swingShares 1 n false = 1 := by
    rw [growKeptShares, hS, keptShares_apply, h1]
    exact ENNReal.div_self (swingShares_pos_ne_top n false).1.ne'
      (swingShares_pos_ne_top n false).2
  have ht : (passChain 1).growKeptShares swingShares 1 n true = 0 := by
    rw [growKeptShares, hS, keptShares_apply, h2, ENNReal.zero_div]
  rw [growValue_succ, chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, zero_add, hf, ht]
  simp [swingCharge]

theorem growValue_step (j : ℕ) : (passChain 1).growValue swingCharge swingShares (j + 2) =
    (passChain 1).chargedPhiAtShares swingCharge swingShares
      ((passChain 1).growValue swingCharge swingShares (j + 1)) := by
  rw [growValue_succ, growKeptShares_of_two_le (by omega)]

/-- **At even `n + j` the grow value at level `j + 1` is at least `1`** at `R_n`. Here the charge
and shares are those of the oscillating grow witness. -/
theorem one_le_growValue (j : ℕ) : ∀ n, Even (n + j) →
    1 ≤ (passChain 1).growValue swingCharge swingShares (j + 1) n := by
  induction j with
  | zero =>
    intro n h
    rw [growValue_one, stopFee, if_pos (by simpa using h), ENNReal.coe_one]
  | succ j ih =>
    intro n h
    rw [growValue_step]
    exact one_le_chargedPhiAtShares (ih (n + 1) (by rwa [show n + 1 + j = n + (j + 1) by ring]))

/-- **At odd `n + j` the grow value at level `j + 1` is at most `4^{−n}/2`** at `R_n`. Here the
charge and shares are those of the oscillating grow witness. -/
theorem growValue_le (j : ℕ) : ∀ n, ¬ Even (n + j) →
    (passChain 1).growValue swingCharge swingShares (j + 1) n ≤
      ENNReal.ofReal (2 * passFee n) := by
  induction j with
  | zero =>
    intro n h
    rw [growValue_one, stopFee, if_neg (by simpa using h), ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_mul, NNReal.coe_ofNat]
  | succ j ih =>
    intro n h
    rw [growValue_step]
    exact chargedPhiAtShares_le (ih (n + 1) (by rwa [show n + 1 + j = n + (j + 1) by ring]))

/-- **The grow value at level `n + 1` at `R_0`** is at least `1` at even `n` and at most `1/2` at
odd `n`. Here the charge and shares are those of the oscillating grow witness. -/
theorem growValue_zero_bounds :
    (∀ n, Even n → 1 ≤ (passChain 1).growValue swingCharge swingShares (n + 1) 0) ∧
      ∀ n, Odd n → (passChain 1).growValue swingCharge swingShares (n + 1) 0 ≤ 1 / 2 := by
  refine ⟨fun n hn => one_le_growValue n 0 (by rwa [zero_add]), fun n hn =>
    (growValue_le n 0 (by rwa [zero_add, Nat.not_even_iff_odd])).trans ?_⟩
  refine (ENNReal.ofReal_le_ofReal (q := 1 / 2) (by linarith [passFee_le 0])).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- **The grow values at `R_0` do not converge.** Here the charge and shares are those of the
oscillating grow witness. -/
theorem not_tendsto_growValue_zero : ¬ ∃ ℓ : ℝ≥0∞,
    Tendsto (fun n => (passChain 1).growValue swingCharge swingShares n 0) atTop (𝓝 ℓ) := by
  rintro ⟨ℓ, h⟩
  have he : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k + 1)) tendsto_id
  have ho : Tendsto (fun k : ℕ => 2 * k + 1 + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k + 1 + 1)) tendsto_id
  have h1 : 1 ≤ ℓ := ge_of_tendsto' (h.comp he) fun k =>
    one_le_growValue (2 * k) 0 (by simp)
  have h2 : ℓ ≤ ENNReal.ofReal (2 * passFee 0) := le_of_tendsto' (h.comp ho) fun k =>
    growValue_le (2 * k + 1) 0 (by rw [zero_add]; exact Nat.not_even_two_mul_add_one k)
  refine absurd (h1.trans h2) (not_le.2 ?_)
  rw [ENNReal.ofReal_lt_one]
  linarith [passFee_le 0]

/-- **The least fixed points of the grow grammars at `(R_0, 0)` do not converge** as the cap grows.
Here the charge and shares are those of the oscillating grow witness. -/
theorem not_tendsto_chargedLfp_growGrammar_zero : ¬ ∃ ℓ : ℝ≥0∞,
    Tendsto (fun K => ((passChain 1).growGrammar ((passChain 1).depth 0 + K)).chargedLfp
      ((passChain 1).growCharge ((passChain 1).depth 0 + K) swingCharge)
      ((passChain 1).growShares ((passChain 1).depth 0 + K) swingShares)
        ⟨(0, 0), productive_passChain 0, by simp⟩) atTop (𝓝 ℓ) := by
  rintro ⟨ℓ, h⟩
  refine not_tendsto_growValue_zero ⟨ℓ, (tendsto_add_atTop_iff_nat ((passChain 1).depth 0)).1
    (h.congr fun K => ?_)⟩
  rw [chargedLfp_growGrammar]
  exact congrArg (fun k => (passChain 1).growValue swingCharge swingShares k 0) (add_comm _ _)

end OscillatingGrowWitness

end CountableSkeleton

end PricedGrammars
