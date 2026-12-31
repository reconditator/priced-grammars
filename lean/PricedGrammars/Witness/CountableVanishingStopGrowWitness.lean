/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness

/-!
# Without a charge floor the grow limit can be neither fixed point

On a productive countable skeleton with a charge floor, at a share profile, the grow grammars tend
to the least fixed point (`CountableSkeleton.tendsto_chargedLfp_growGrammar`); without a floor
their limit superior is at most the greatest fixed point
(`CountableSkeleton.limsup_chargedLfp_growGrammar_le_gfp`). This witness shows that the limit can
lie strictly between the two.

The skeleton is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`
(`SolvedChargeContinuumWitness.passChain 1`): productive, two productions at every rule. The
stop `a` is charged `1` and has the vanishing share `d_n = 2^{−n}/4`; the pass production of `R_n`
is charged `4^{−n}` and has the share `1 − d_n`. The shares form a share profile and the charge is
positive with no floor. Every rule has productive depth one, so the grow value at level `j + 1` is
`Φ^j(1)`, `Φ` the charged operator: the grow grammars run the backward recursion of the chain from
the stop's own charge `1` (at the last level only the stop is kept, and KEEP gives it the whole
share). The iterates from `1` increase; their limit at `R_0` lies in `[8/5, 13/7]`, while the
least fixed point at `R_0` is below `8/5` and the greatest fixed point at `R_0` is at least `2`.

## Main definitions

* `CountableSkeleton.VanishingStopGrowWitness.vanishingShares` — the shares `(d_n, 1 − d_n)`.
* `CountableSkeleton.VanishingStopGrowWitness.vanishingCharge` — the charge `(1, 4^{−n})`.
* `CountableSkeleton.VanishingStopGrowWitness.vStep`,
  `CountableSkeleton.VanishingStopGrowWitness.vBack` — the real pricing step at `R_n` and its
  backward composition.

## Main results

* `isShareProfile_vanishingShares`, `isPositiveCharge_vanishingCharge`,
  `not_hasChargeFloor_vanishingCharge` — the hypotheses: a share profile, a positive charge, no
  floor (the skeleton is productive by `SolvedChargeContinuumWitness.productive_passChain`, and its
  rules have two productions each).
* `growValue_succ_eq_iterate` — the grow value at level `j + 1` is `Φ^j(1)`.
* `tendsto_growValue_zero`, `tendsto_chargedLfp_growGrammar_zero` — the grow values at `R_0`,
  and the least fixed points of the grow grammars at the start copy, tend to `⨆_j Φ^j(1)(R_0)`.
* `chargedLfp_zero_lt_eight_fifths`, `eight_fifths_le_growLimit`, `growLimit_le_thirteen_sevenths`,
  `two_le_gfp_zero` — the four rational bounds.
* `growLimit_strictly_between` — the witness whole: every hypothesis, the grow values at `R_0`
  converging to `⨆_j Φ^j(1)(R_0)`, and that limit strictly between the least and the greatest fixed
  point at `R_0`.

## Modeling decisions

* **The skeleton of the library.** `SolvedChargeContinuumWitness.passChain 1` is reused with its
  productive depth and kept productions; only the charge and the shares are new.
* **Brackets by super- and subsolutions.** `4·2^{−n}` and `1 + 2·2^{−n}` are supersolutions and
  `2^{n+1}` a subsolution; three, two and zero backward steps from them, evaluated in rationals,
  give the bounds. Nothing rests on decimals.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules. It does not
compute the grow limit exactly, does not say whether the limit vector is a fixed point of the
charged operator, and says nothing about the grow grammars' rows or laws.

## Tags

witness, countable skeleton, chain grammar, grow grammar, depth limit, no charge floor,
least fixed point, greatest fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace VanishingStopGrowWitness

open SolvedChargeContinuumWitness (passChain productive_passChain isGrowKept_false
  isGrowKept_of_two_le not_isGrowKept_one_true)

/-- **The vanishing-stop shares**: the stop of `R_n` has share `d_n = 2^{−n}/4`, the pass
production `1 − d_n`. -/
def vanishingShares : ℕ → Bool → ℝ≥0∞ := fun n b =>
  ENNReal.ofReal (if b then 1 - (1 / 2 : ℝ) ^ n / 4 else (1 / 2 : ℝ) ^ n / 4)

/-- **The charge with no floor**: the stop charged `1`, the pass production of `R_n` charged
`4^{−n}`. -/
def vanishingCharge : ℕ → Bool → ℝ≥0 := fun n b => if b then (4⁻¹ : ℝ≥0) ^ n else 1

theorem d_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n / 4 := by positivity

theorem d_le (n : ℕ) : (1 / 2 : ℝ) ^ n / 4 ≤ 1 / 4 := by
  have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem vanishingShares_pos_ne_top (n : ℕ) (b : Bool) :
    0 < vanishingShares n b ∧ vanishingShares n b ≠ ⊤ := by
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  cases b
  · exact ENNReal.ofReal_pos.mpr (d_pos n)
  · exact ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ n / 4 by linarith [d_le n])

/-- The vanishing-stop shares are a share profile on the pass/stop chain. -/
theorem isShareProfile_vanishingShares : (passChain 1).IsShareProfile vanishingShares :=
  ⟨fun n b => vanishingShares_pos_ne_top n b, fun n => by
    change ∑' b : Bool, vanishingShares n b = 1
    rw [tsum_bool]
    simp only [vanishingShares, Bool.false_eq_true, if_false, if_true]
    rw [← ENNReal.ofReal_add (d_pos n).le (by linarith [d_le n])]
    simp⟩

/-- The charge `(1, 4^{−n})` on the pass/stop chain is positive. -/
theorem isPositiveCharge_vanishingCharge : (passChain 1).IsPositiveCharge vanishingCharge :=
  fun n b => by cases b <;> simp [vanishingCharge]

/-- The charge `(1, 4^{−n})` on the pass/stop chain has no floor: the pass charges `4^{−n}` tend to
zero. -/
theorem not_hasChargeFloor_vanishingCharge : ¬ (passChain 1).HasChargeFloor vanishingCharge := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (show (4⁻¹ : ℝ≥0) < 1 by
    rw [inv_lt_one₀ (by norm_num)]; norm_num)
  have h1 := h n true
  change c ≤ (4⁻¹ : ℝ≥0) ^ n at h1
  exact absurd h1 (not_le.mpr hn)

/-! ### The real pricing step -/

/-- **The real pricing step at `R_n`**: `t ↦ (d_n + (1 − d_n)/(4^{−n} + t))⁻¹`, where
`d_n = 2^{−n}/4`. -/
def vStep (n : ℕ) (t : ℝ) : ℝ :=
  passStopStep ((1 / 2 : ℝ) ^ n / 4) (1 - (1 / 2 : ℝ) ^ n / 4) ((1 / 4 : ℝ) ^ n) 1 t

/-- **`j` real pricing steps backward** from the values `f` at level `n + j`. -/
def vBack (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | j + 1, n => vStep n (vBack f j (n + 1))

theorem vStep_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < vStep n t :=
  passStopStep_pos (d_pos n) (by linarith [d_le n]) (by positivity)

theorem vBack_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : ∀ j n, 0 ≤ vBack f j n
  | 0, n => hf n
  | j + 1, n => (vStep_pos n (vBack_nonneg hf j (n + 1))).le

/-- The charged operator at `R_n` in real numbers: it is `vStep n t` where `x(n+1) = t ≥ 0`. Here
the chain is the pass/stop chain at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem chargedPhiAtShares_ofReal (x : ℕ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hx : x (n + 1) = ENNReal.ofReal t) :
    (passChain 1).chargedPhiAtShares vanishingCharge vanishingShares x n =
      ENNReal.ofReal (vStep n t) := by
  rw [chain_chargedPhiAtShares_apply, hx, chainPricingStep_passStop_ofReal (by simp)
    isPositiveCharge_vanishingCharge vanishingShares_pos_ne_top n ht]
  have h1 := d_le n
  simp only [vanishingShares, vanishingCharge, Bool.false_eq_true, if_false, if_true,
    ENNReal.toReal_ofReal (d_pos n).le,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n / 4 by linarith)]
  simp [vStep]

/-- The iterates of the charged operator from a vector of nonnegative reals are the backward steps.
Here the chain is the pass/stop chain at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem iterate_ofReal {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (j : ℕ) :
    ∀ n, (⇑((passChain 1).chargedPhiAtShares vanishingCharge vanishingShares))^[j]
      (fun n => ENNReal.ofReal (f n)) n = ENNReal.ofReal (vBack f j n) := by
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply', chargedPhiAtShares_ofReal _ (vBack_nonneg hf j (n + 1)) n
      (ih (n + 1))]
    rfl

/-- The step at `R_n` in the variable `r = 2^{−n}`. -/
theorem vStep_eq (n : ℕ) (t : ℝ) :
    vStep n t = ((1 / 2 : ℝ) ^ n / 4 + (1 - (1 / 2 : ℝ) ^ n / 4) /
      (((1 / 2 : ℝ) ^ n) ^ 2 + t))⁻¹ := by
  rw [vStep, passStopStep, one_mul, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-! ### Super- and subsolutions -/

theorem step_le_four (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    (r / 4 + (1 - r / 4) / (r ^ 2 + 2 * r))⁻¹ ≤ 4 * r := by
  have hD : 0 < r ^ 2 + 2 * r := by positivity
  have hs : 0 < r / 4 + (1 - r / 4) / (r ^ 2 + 2 * r) := by
    have : 0 < 1 - r / 4 := by linarith
    positivity
  rw [inv_le_comm₀ hs (by positivity), div_add_div _ _ (by norm_num) hD.ne',
    le_div_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

theorem step_le_one_add (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    (r / 4 + (1 - r / 4) / (r ^ 2 + (1 + r)))⁻¹ ≤ 1 + 2 * r := by
  have hD : 0 < r ^ 2 + (1 + r) := by positivity
  have hs : 0 < r / 4 + (1 - r / 4) / (r ^ 2 + (1 + r)) := by
    have : 0 < 1 - r / 4 := by linarith
    positivity
  rw [inv_le_comm₀ hs (by positivity), div_add_div _ _ (by norm_num) hD.ne',
    le_div_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

theorem two_div_le_step (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    2 / r ≤ (r / 4 + (1 - r / 4) / (r ^ 2 + 4 / r))⁻¹ := by
  have hs : 0 < r / 4 + (1 - r / 4) / (r ^ 2 + 4 / r) := by
    have : 0 < 1 - r / 4 := by linarith
    positivity
  rw [le_inv_comm₀ (by positivity) hs]
  have e : r / 4 + (1 - r / 4) / (r ^ 2 + 4 / r) = r / 4 + (1 - r / 4) * r / (r ^ 3 + 4) := by
    field_simp
  rw [e, inv_div, div_add_div _ _ (by norm_num) (by positivity),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, mul_pos (mul_pos (mul_pos h0 h0) h0) h0]

theorem one_le_step (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    1 ≤ (r / 4 + (1 - r / 4) / (r ^ 2 + 1))⁻¹ := by
  have hD : 0 < r ^ 2 + 1 := by positivity
  have hs : 0 < r / 4 + (1 - r / 4) / (r ^ 2 + 1) := by
    have : 0 < 1 - r / 4 := by linarith
    positivity
  rw [le_inv_comm₀ one_pos hs, inv_one, div_add_div _ _ (by norm_num) hD.ne',
    div_le_one (by positivity)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

theorem r_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity

theorem r_le (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The charged operator `Φ` of the pass/stop chain at the vanishing-stop shares and the charge
`(1, 4^{−n})`. -/
abbrev Φ : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞) :=
  (passChain 1).chargedPhiAtShares vanishingCharge vanishingShares

/-- `4·2^{−n}` is a supersolution. Here the chain is the pass/stop chain at the vanishing-stop
shares and the charge `(1, 4^{−n})`. -/
theorem isSupersolution_four : (passChain 1).IsSupersolution vanishingCharge vanishingShares
    fun n => ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) := fun n => by
  rw [chargedPhiAtShares_ofReal _ (by positivity) n rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [vStep_eq, show 4 * (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2) ^ n by ring]
  exact step_le_four _ (r_pos n) (r_le n)

/-- `1 + 2·2^{−n}` is a supersolution. Here the chain is the pass/stop chain at the vanishing-stop
shares and the charge `(1, 4^{−n})`. -/
theorem isSupersolution_one_add : (passChain 1).IsSupersolution vanishingCharge vanishingShares
    fun n => ENNReal.ofReal (1 + 2 * (1 / 2 : ℝ) ^ n) := fun n => by
  rw [chargedPhiAtShares_ofReal _ (by positivity) n rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [vStep_eq, show 1 + 2 * (1 / 2 : ℝ) ^ (n + 1) = 1 + (1 / 2) ^ n by ring]
  exact step_le_one_add _ (r_pos n) (r_le n)

/-- `2^{n+1}` is a subsolution. Here the chain is the pass/stop chain at the vanishing-stop shares
and the charge `(1, 4^{−n})`. -/
theorem isSubsolution_two_pow : (passChain 1).IsSubsolution vanishingCharge vanishingShares
    fun n => ENNReal.ofReal (2 / (1 / 2 : ℝ) ^ n) := fun n => by
  rw [chargedPhiAtShares_ofReal _ (by positivity) n rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [vStep_eq, show 2 / (1 / 2 : ℝ) ^ (n + 1) = 4 / (1 / 2) ^ n by
    rw [pow_succ]; field_simp; norm_num]
  exact two_div_le_step _ (r_pos n) (r_le n)

/-- `1` is a subsolution of the charged operator `Φ` of the pass/stop chain at the vanishing-stop
shares and the charge `(1, 4^{−n})`. -/
theorem one_le_Φ_one : (1 : ℕ → ℝ≥0∞) ≤ Φ 1 := fun n => by
  have h := chargedPhiAtShares_ofReal (1 : ℕ → ℝ≥0∞) zero_le_one n (by simp)
  change 1 ≤ Φ 1 n
  rw [h, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [vStep_eq]
  exact one_le_step _ (r_pos n) (r_le n)

/-! ### The grow values -/

/-- From the second level on the rescaled kept shares are the shares. Here the chain is the
pass/stop chain and the shares are the vanishing-stop shares. -/
theorem growKeptShares_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (passChain 1).growKeptShares vanishingShares k = vanishingShares := by
  funext n b
  have hmem : ∀ b : Bool, b ∈ {p | (passChain 1).IsGrowKept k (R := n) p} :=
    fun b => isGrowKept_of_two_le hk n b
  have hS : (passChain 1).shareScale ((passChain 1).keptShares vanishingShares
      fun _ => {p | (passChain 1).IsGrowKept k p}) n = 1 := by
    rw [shareScale_apply, ← isShareProfile_vanishingShares.2 n, shareScale_apply]
    exact tsum_congr fun b => by rw [keptShares_apply, Set.indicator_of_mem (hmem b)]
  rw [growKeptShares, hS, div_one, keptShares_apply, Set.indicator_of_mem (hmem b)]

/-- The grow value at the first level is `1` at every rule: only the stop is kept. Here the chain is
the pass/stop chain at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem growValue_one : (passChain 1).growValue vanishingCharge vanishingShares 1 = 1 := by
  funext n
  have h1 : {p | (passChain 1).IsGrowKept 1 (R := n) p}.indicator (vanishingShares n) false =
      vanishingShares n false := Set.indicator_of_mem (isGrowKept_false 1 n) _
  have h2 : {p | (passChain 1).IsGrowKept 1 (R := n) p}.indicator (vanishingShares n) true = 0 :=
    Set.indicator_of_notMem (not_isGrowKept_one_true one_ne_zero n) _
  have hS : (passChain 1).shareScale ((passChain 1).keptShares vanishingShares
      fun _ => {p | (passChain 1).IsGrowKept 1 p}) n = vanishingShares n false := by
    rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool, keptShares_apply, keptShares_apply, h1, h2, add_zero]
  have hf : (passChain 1).growKeptShares vanishingShares 1 n false = 1 := by
    rw [growKeptShares, hS, keptShares_apply, h1]
    exact ENNReal.div_self (vanishingShares_pos_ne_top n false).1.ne'
      (vanishingShares_pos_ne_top n false).2
  have ht : (passChain 1).growKeptShares vanishingShares 1 n true = 0 := by
    rw [growKeptShares, hS, keptShares_apply, h2, ENNReal.zero_div]
  rw [growValue_succ, chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, zero_add, hf, ht]
  simp [vanishingCharge]

/-- **The grow values are the iterates from the stop's charge**: at level `j + 1` the grow value is
`Φ^j(1)`. Here `Φ` is the charged operator of the pass/stop chain at the vanishing-stop shares and
the charge `(1, 4^{−n})`. -/
theorem growValue_succ_eq_iterate (j : ℕ) :
    (passChain 1).growValue vanishingCharge vanishingShares (j + 1) = (⇑Φ)^[j] 1 := by
  induction j with
  | zero => exact growValue_one
  | succ j ih =>
    rw [growValue_succ, growKeptShares_of_two_le (by omega), ih, Function.iterate_succ_apply']

theorem monotone_iterate_one : Monotone fun j => (⇑Φ)^[j] (1 : ℕ → ℝ≥0∞) :=
  fun _ _ h => Φ.monotone.monotone_iterate_of_le_map one_le_Φ_one h

/-- **The grow values at `R_0` tend to `⨆_j Φ^j(1)(R_0)`.** Here `Φ` is the charged operator of the
pass/stop chain at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem tendsto_growValue_zero :
    Tendsto (fun n => (passChain 1).growValue vanishingCharge vanishingShares n 0) atTop
      (𝓝 (⨆ j, (⇑Φ)^[j] 1 0)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [growValue_succ_eq_iterate]
  exact tendsto_atTop_iSup fun _ _ h => monotone_iterate_one h 0

/-- **The grow grammars at the start copy** `(R_0, 0)`, at the caps `depth R_0 + K`, have least
fixed points tending to `⨆_j Φ^j(1)(R_0)`. Here `Φ` is the charged operator of the pass/stop chain
at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem tendsto_chargedLfp_growGrammar_zero :
    Tendsto (fun K => ((passChain 1).growGrammar ((passChain 1).depth 0 + K)).chargedLfp
      ((passChain 1).growCharge ((passChain 1).depth 0 + K) vanishingCharge)
      ((passChain 1).growShares ((passChain 1).depth 0 + K) vanishingShares)
        ⟨(0, 0), productive_passChain 0, by simp⟩) atTop (𝓝 (⨆ j, (⇑Φ)^[j] 1 0)) := by
  refine (tendsto_growValue_zero.comp
    (tendsto_atTop_mono (fun K => Nat.le_add_left K ((passChain 1).depth 0)) tendsto_id)).congr
    fun K => ?_
  rw [chargedLfp_growGrammar]
  rfl

/-! ### The four bounds -/

/-- The least fixed point at `R_0` is below `8/5`. Here the chain is the pass/stop chain at the
vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem chargedLfp_zero_lt_eight_fifths :
    (passChain 1).chargedLfp vanishingCharge vanishingShares 0 < 8 / 5 := by
  have hf : ∀ n, (0 : ℝ) ≤ 4 * (1 / 2) ^ n := fun n => by positivity
  have hle := chargedLfp_le_of_isSupersolution isSupersolution_four
  have h3 : (passChain 1).chargedLfp vanishingCharge vanishingShares 0 ≤
      ENNReal.ofReal (vBack (fun n => 4 * (1 / 2 : ℝ) ^ n) 3 0) := by
    have hfix : Φ ((passChain 1).chargedLfp vanishingCharge vanishingShares) =
        (passChain 1).chargedLfp vanishingCharge vanishingShares :=
      chargedPhiAtShares_chargedLfp (G := passChain 1) vanishingCharge vanishingShares
    rw [← iterate_ofReal hf 3 0]
    calc (passChain 1).chargedLfp vanishingCharge vanishingShares 0
        = (⇑Φ)^[3] ((passChain 1).chargedLfp vanishingCharge vanishingShares) 0 := by
          rw [Function.iterate_fixed hfix]
      _ ≤ _ := Φ.monotone.iterate 3 hle 0
  refine h3.trans_lt ?_
  rw [show (8 / 5 : ℝ≥0∞) = ENNReal.ofReal (8 / 5) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  norm_num [vBack, vStep, passStopStep]

/-- The grow limit at `R_0` is at least `Φ(1)(R_0) = 8/5`. Here `Φ` is the charged operator of the
pass/stop chain at the vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem eight_fifths_le_growLimit : (8 / 5 : ℝ≥0∞) ≤ ⨆ j, (⇑Φ)^[j] 1 0 := by
  refine le_trans ?_ (le_iSup _ 1)
  have h := iterate_ofReal (f := fun _ => 1) (fun _ => zero_le_one) 1 0
  have h1 : (fun _ : ℕ => ENNReal.ofReal 1) = 1 := by funext; simp
  rw [h1] at h
  rw [h, show (8 / 5 : ℝ≥0∞) = ENNReal.ofReal (8 / 5) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num [vBack, vStep, passStopStep]

/-- The grow limit at `R_0` is at most `13/7`. Here the chain is the pass/stop chain at the
vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem growLimit_le_thirteen_sevenths : ⨆ j, (⇑Φ)^[j] 1 0 ≤ (13 / 7 : ℝ≥0∞) := by
  have hf : ∀ n, (0 : ℝ) ≤ 1 + 2 * (1 / 2) ^ n := fun n => by positivity
  set y : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 + 2 * (1 / 2 : ℝ) ^ n)
  have h1y : (1 : ℕ → ℝ≥0∞) ≤ y := fun n => by
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hf n, r_pos n])
  have hanti : Antitone fun j => (⇑Φ)^[j] y :=
    fun _ _ h => Φ.monotone.antitone_iterate_of_map_le isSupersolution_one_add h
  have hy2 : (⇑Φ)^[2] y 0 = ENNReal.ofReal (vBack (fun n => 1 + 2 * (1 / 2 : ℝ) ^ n) 2 0) :=
    iterate_ofReal hf 2 0
  refine iSup_le fun j => ?_
  calc (⇑Φ)^[j] 1 0 ≤ (⇑Φ)^[max j 2] 1 0 := monotone_iterate_one (le_max_left j 2) 0
    _ ≤ (⇑Φ)^[max j 2] y 0 := Φ.monotone.iterate _ h1y 0
    _ ≤ (⇑Φ)^[2] y 0 := hanti (le_max_right j 2) 0
    _ ≤ 13 / 7 := by
      rw [hy2, show (13 / 7 : ℝ≥0∞) = ENNReal.ofReal (13 / 7) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      norm_num [vBack, vStep, passStopStep]

/-- The greatest fixed point at `R_0` is at least `2`. Here the chain is the pass/stop chain at the
vanishing-stop shares and the charge `(1, 4^{−n})`. -/
theorem two_le_gfp_zero : (2 : ℝ≥0∞) ≤ OrderHom.gfp Φ 0 := by
  have h := OrderHom.le_gfp Φ isSubsolution_two_pow 0
  refine le_trans (le_of_eq ?_) h
  simp

theorem thirteen_sevenths_lt_two : (13 / 7 : ℝ≥0∞) < 2 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Without a charge floor the grow limit is neither fixed point's reading.** On the pass/stop
chain with the vanishing stop share `2^{−n}/4`, the stop charged `1` and the pass production of
`R_n` charged `4^{−n}`: the shares are a share profile, the charge is positive with no floor, the
skeleton is productive; the grow values at `R_0` are the backward recursion from the stop's charge,
`z_{j+1} = Φ^j(1)` with `Φ` the charged operator, and tend to `⨆_j Φ^j(1)(R_0)`, which lies strictly
above the least fixed point and strictly below the greatest fixed point at `R_0`. -/
theorem growLimit_strictly_between :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile vanishingShares ∧
    (passChain 1).IsPositiveCharge vanishingCharge ∧
    ¬ (passChain 1).HasChargeFloor vanishingCharge ∧
    (∀ j, (passChain 1).growValue vanishingCharge vanishingShares (j + 1) = (⇑Φ)^[j] 1) ∧
    Tendsto (fun n => (passChain 1).growValue vanishingCharge vanishingShares n 0) atTop
      (𝓝 (⨆ j, (⇑Φ)^[j] 1 0)) ∧
    Tendsto (fun K => ((passChain 1).growGrammar ((passChain 1).depth 0 + K)).chargedLfp
      ((passChain 1).growCharge ((passChain 1).depth 0 + K) vanishingCharge)
      ((passChain 1).growShares ((passChain 1).depth 0 + K) vanishingShares)
        ⟨(0, 0), productive_passChain 0, by simp⟩) atTop (𝓝 (⨆ j, (⇑Φ)^[j] 1 0)) ∧
    (passChain 1).chargedLfp vanishingCharge vanishingShares 0 < ⨆ j, (⇑Φ)^[j] 1 0 ∧
    ⨆ j, (⇑Φ)^[j] 1 0 < OrderHom.gfp Φ 0 :=
  ⟨productive_passChain, isShareProfile_vanishingShares, isPositiveCharge_vanishingCharge,
    not_hasChargeFloor_vanishingCharge, growValue_succ_eq_iterate, tendsto_growValue_zero,
    tendsto_chargedLfp_growGrammar_zero,
    chargedLfp_zero_lt_eight_fifths.trans_le eight_fifths_le_growLimit,
    growLimit_le_thirteen_sevenths.trans_lt (thirteen_sevenths_lt_two.trans_le two_le_gfp_zero)⟩

end VanishingStopGrowWitness

end CountableSkeleton

end PricedGrammars

end
