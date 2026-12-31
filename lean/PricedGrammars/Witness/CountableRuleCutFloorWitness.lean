/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Witness.CountableFloorPackageWitness
import PricedGrammars.Witness.CountableSolvedChargeContinuumFloorWitness

/-!
# The rule cut without a charge floor: the cut tends to the greatest fixed point

The statement this witness bounds: along an increasing family of kept sets exhausting every rule's
productions, at a share profile, the least fixed points at the kept shares decrease to the solved
charge under a charge floor (`CountableSkeleton.tendsto_chargedLfp_keptShares_of_hasChargeFloor`),
and so do the least fixed points at the kept shares divided by their share scale, the rescaled cut
(`CountableSkeleton.tendsto_chargedLfp_rescaled_of_isShareProfile_of_hasChargeFloor`). The witness
is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the equal shares `1/2`, with `γ(a) = 1` and the
passing production of `R_n` charged `c^{−n}`, and the front kept sets: the full row at `R_n` for `n
< N`, the terminal production alone from `R_N` on. Every hypothesis but the charge floor holds — the
chain is productive, the equal shares are a share profile, the kept sets increase and exhaust every
row, and the charge has a floor at every rule — while for `c > 1` there is no charge floor. The
conclusion fails for `c > 2`: the cut and the rescaled cut converge at every rule to the greatest
fixed point, which differs from the least fixed point at `R_0`. The front kept sets are the kept
productions of the rule truncation of the chain indexed by level, so the same holds for the rescaled
rule truncation. The lower end, which reads the dropped tail at the tail stop's charge, still
converges to the least fixed point.

## Main definitions

* `CountableSkeleton.SolvedChargeContinuumWitness.frontKept` — the front kept sets.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.frontKept_mono`,
  `CountableSkeleton.SolvedChargeContinuumWitness.frontKept_exhaust` — the front kept sets
  increase and exhaust every row.
* `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_keptShares_frontKept_eq`,
  `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_rescaled_frontKept_eq` — at `c > 0`,
  at `R_n` with `n ≤ N`, the cut is `N − n` real pricing steps backward from `2` and the rescaled
  cut `N − n` steps backward from `1`.
* `CountableSkeleton.SolvedChargeContinuumWitness.realBack_sub_le` — at `c > 0` the real pricing
  step with one reference halves distances on `[1, ∞)`, so `j` steps shrink them by `2^j`.
* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_chargedLfp_keptShares_frontKept`,
  `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_chargedLfp_rescaled_frontKept` — at
  every `c > 0`, the cut and the rescaled cut tend at every rule to the greatest fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_keptShares_frontKept`,
  `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_frontKept` — at
  `c > 2`, neither tends to the least fixed point at `R_0`.
* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_gfp_ne_chargedLfp_frontKept` — at
  `c > 2`: the hypotheses that hold, the missing charge floor, the two distinct fixed points and
  the two limits, in one statement.
* `CountableSkeleton.SolvedChargeContinuumWitness.truncationKept_eq_frontKept`,
  `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_truncationKept`
  — indexed by level, the front kept sets are the kept productions of the rule truncation, so at
  `c > 2` the rescaled rule truncation misses the least fixed point at `R_0` as well.
* `CountableSkeleton.SolvedChargeContinuumWitness.monotone_tendsto_ruleCutLowerEnd_frontKept` — at
  every `c > 0`, with the tail stop's charge `min(1, c^{−n})` at `R_n`, the lower ends
  increase, lie below the least fixed point and tend to it at every rule.

## Modeling decisions

* **Reading backward.** On a chain the charged operator at `R_n` reads only the value at
  `R_{n+1}`; at the front kept shares the value at `R_N` is `2` (only `a`, at share `1/2`) and at
  the rescaled ones `1` (only `a`, at share one), whatever lies below, so each least fixed point
  is a finite backward composition of the real pricing step
  `CountableSkeleton.SolvedChargeContinuumWitness.realStep`.
* **The squeeze.** The greatest fixed point lies between the backward readings from `1` and from
  `2` (it is at least `1` and at most `2` at every rule), and by the contraction the two readings
  have one limit.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules, one reference in
the pass production and the front kept sets; nothing here is a result about every admissible
grammar. It shows that the charge floor cannot be dropped from the convergence of the cut, of
the rescaled cut and of the rescaled rule truncation to the solved charge when only a floor at
every rule holds; it does not show which weaker hypothesis would suffice, and it says nothing about
the rows of the pricing output at the cut. At `1 < c ≤ 2`, without a charge floor, the two limits
are still the greatest fixed point, which there is the least one
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_eq_gfp_iff`).

## Tags

witness, countable skeleton, chain grammar, rule cut, kept shares, charge floor, greatest fixed
point, lower end
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-! ### The kept sets -/

/-- **The front kept sets** on the pass/stop chain with one reference: the full row at `R_n` for
`n < N`, the terminal production `a` alone from `R_N` on. -/
def frontKept (N : ℕ) : ∀ n, Set ((passChain 1).Production n) :=
  fun n => if n < N then Set.univ else {false}

/-- The front kept sets increase with `N`. -/
theorem frontKept_mono (N N' : ℕ) (h : N ≤ N') (n : ℕ) : frontKept N n ⊆ frontKept N' n := by
  unfold frontKept
  split_ifs with h1 h2 <;> first | exact le_rfl | exact Set.subset_univ _ | omega

/-- The front kept sets exhaust every rule's productions. -/
theorem frontKept_exhaust (n : ℕ) (p : (passChain 1).Production n) : ∃ N, p ∈ frontKept N n :=
  ⟨n + 1, by simp [frontKept]⟩

theorem keptShares_frontKept_of_lt {N n : ℕ} (h : n < N) :
    (passChain 1).keptShares halfShares (frontKept N) n = halfShares n := by
  funext b
  simp [keptShares_apply, frontKept, h]

theorem keptShares_frontKept_of_le {N n : ℕ} (h : N ≤ n) (b : Bool) :
    (passChain 1).keptShares halfShares (frontKept N) n b = if b then 0 else 2⁻¹ := by
  cases b <;> simp [keptShares_apply, frontKept, Nat.not_lt.mpr h, halfShares]

theorem shareScale_keptShares_frontKept_of_lt {N n : ℕ} (h : n < N) :
    (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) n = 1 := by
  rw [shareScale, keptShares_frontKept_of_lt h]
  exact isShareProfile_halfShares.2 n

theorem shareScale_keptShares_frontKept_of_le {N n : ℕ} (h : N ≤ n) :
    (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) n = 2⁻¹ := by
  change ∑' b : Bool, _ = _
  rw [tsum_bool, keptShares_frontKept_of_le h, keptShares_frontKept_of_le h]
  simp

/-! ### Reading a fixed point backward from level `N` -/

/-- A fixed point of the charged operator at shares that are the equal shares below level `N`, with
value `t` at `R_N`, is read `d` levels back by the real pricing step. Here `c > 0` and `t ≥ 0`. -/
theorem eq_ofReal_realBack (hc : c ≠ 0) {m : ℕ → Bool → ℝ≥0∞} {z : ℕ → ℝ≥0∞}
    (hz : (passChain 1).chargedPhiAtShares (passCharge c) m z = z) {N : ℕ}
    (hm : ∀ n < N, m n = halfShares n) {t : ℝ} (ht : 0 ≤ t) (hN : z N = ENNReal.ofReal t) :
    ∀ d n, n + d = N → z n = ENNReal.ofReal (realBack c 1 n d t) := by
  intro d
  induction d with
  | zero => intro n hn; simpa [realBack, ← hn] using hN
  | succ d ih =>
    intro n hn
    have hx := ih (n + 1) (by omega)
    have hpos : 0 ≤ realBack c 1 (n + 1) d t :=
      realBack_nonneg (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)) zero_le_one d (n + 1) ht
    rw [← hz, chargedPhiAtShares_apply, hm n (by omega), ← chargedPhiAtShares_apply,
      chargedPhiAtShares_ofReal hc z hpos n hx]
    simp [realBack, realStep]

/-- At and beyond `R_N` the charged operator at the front kept shares is `2`, whatever it reads. -/
theorem chargedPhiAtShares_keptShares_frontKept_of_le {N n : ℕ} (h : N ≤ n) (x : ℕ → ℝ≥0∞) :
    (passChain 1).chargedPhiAtShares (passCharge c)
      ((passChain 1).keptShares halfShares (frontKept N)) x n = 2 := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, keptShares_frontKept_of_le h,
    keptShares_frontKept_of_le h]
  simp [passCharge]

/-- At and beyond `R_N` the charged operator at the rescaled front kept shares is `1`. -/
theorem chargedPhiAtShares_rescaled_frontKept_of_le {N n : ℕ} (h : N ≤ n) (x : ℕ → ℝ≥0∞) :
    (passChain 1).chargedPhiAtShares (passCharge c)
      (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
        (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) x n =
      1 := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, keptShares_frontKept_of_le h,
    keptShares_frontKept_of_le h, shareScale_keptShares_frontKept_of_le h]
  simp only [passCharge]
  simp [ENNReal.div_self (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.mpr two_ne_zero)]

/-- **The cut read backward**: at `R_n`, `n ≤ N`, the least fixed point at the front kept shares is
`N − n` real pricing steps backward from `2`. Here `c > 0`. -/
theorem chargedLfp_keptShares_frontKept_eq (hc : c ≠ 0) {N n : ℕ} (hn : n ≤ N) :
    (passChain 1).chargedLfp (passCharge c) ((passChain 1).keptShares halfShares (frontKept N)) n =
      ENNReal.ofReal (realBack c 1 n (N - n) 2) := by
  set z := (passChain 1).chargedLfp (passCharge c)
    ((passChain 1).keptShares halfShares (frontKept N))
  have hz : (passChain 1).chargedPhiAtShares (passCharge c)
      ((passChain 1).keptShares halfShares (frontKept N)) z = z :=
    OrderHom.map_lfp _
  refine eq_ofReal_realBack hc hz (fun k hk => keptShares_frontKept_of_lt hk) zero_le_two ?_
    (N - n) n (by omega)
  rw [← hz, chargedPhiAtShares_keptShares_frontKept_of_le le_rfl]
  simp

/-- **The rescaled cut read backward**: at `R_n`, `n ≤ N`, the least fixed point at the rescaled
front kept shares is `N − n` real pricing steps backward from `1`. Here `c > 0`. -/
theorem chargedLfp_rescaled_frontKept_eq (hc : c ≠ 0) {N n : ℕ} (hn : n ≤ N) :
    (passChain 1).chargedLfp (passCharge c)
      (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
        (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) n =
      ENNReal.ofReal (realBack c 1 n (N - n) 1) := by
  set m : ℕ → Bool → ℝ≥0∞ := fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
    (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R
  set z := (passChain 1).chargedLfp (passCharge c) m
  have hz : (passChain 1).chargedPhiAtShares (passCharge c) m z = z := OrderHom.map_lfp _
  refine eq_ofReal_realBack hc hz (N := N) (fun k hk => ?_) zero_le_one ?_ (N - n) n (by omega)
  · funext b
    simp only [m, keptShares_frontKept_of_lt hk, shareScale_keptShares_frontKept_of_lt hk, div_one]
  · rw [← hz, chargedPhiAtShares_rescaled_frontKept_of_le le_rfl]
    simp

/-! ### The real pricing step contracts on `[1, ∞)` -/

theorem one_le_realStep {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ realStep c 1 n t := by
  unfold realStep
  have hε : 0 ≤ (c⁻¹) ^ n := by positivity
  have hu : 1 ≤ (c⁻¹) ^ n + 1 * t := by linarith
  rw [one_le_inv_iff₀]
  refine ⟨by positivity, ?_⟩
  have : (1 / 2) / ((c⁻¹) ^ n + 1 * t) ≤ 1 / 2 := div_le_self (by norm_num) hu
  linarith

/-- **The real pricing step halves distances on `[1, ∞)`**: with one reference its slope there is at
most `1/2`. Here `c > 0`. -/
theorem realStep_sub_le {c : ℝ} (hc : 0 < c) (n : ℕ) {s t : ℝ} (ht : 1 ≤ t) (hts : t ≤ s) :
    realStep c 1 n s - realStep c 1 n t ≤ (s - t) / 2 := by
  have hε : 0 ≤ (c⁻¹) ^ n := by positivity
  have key : ∀ r, 1 ≤ r → realStep c 1 n r = 2 * ((c⁻¹) ^ n + r) / ((c⁻¹) ^ n + r + 1) := by
    intro r hr
    unfold realStep
    have : 0 < (c⁻¹) ^ n + r := by linarith
    field_simp
  have hs1 : 0 < (c⁻¹) ^ n + s + 1 := by linarith
  have ht1 : 0 < (c⁻¹) ^ n + t + 1 := by linarith
  rw [key s (ht.trans hts), key t ht, div_sub_div _ _ hs1.ne' ht1.ne',
    div_le_div_iff₀ (mul_pos hs1 ht1) (by norm_num)]
  set ε := (c⁻¹) ^ n
  nlinarith [mul_nonneg (sub_nonneg.mpr hts) (add_nonneg hε (sub_nonneg.mpr ht)),
    mul_nonneg (sub_nonneg.mpr hts) hε, mul_nonneg (mul_nonneg (sub_nonneg.mpr hts) hε) hε,
    mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr ht),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr ht)) (sub_nonneg.mpr ht),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hts) hε) (sub_nonneg.mpr ht)]

theorem one_le_realBack {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∀ n {t : ℝ}, 1 ≤ t → 1 ≤ realBack c 1 n j t := by
  induction j with
  | zero => intro n t ht; exact ht
  | succ j ih => intro n t ht; exact one_le_realStep hc n (ih (n + 1) ht)

/-- `j` real pricing steps backward shrink distances on `[1, ∞)` by `2^j`. Here `c > 0`. -/
theorem realBack_sub_le {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∀ n {s t : ℝ}, 1 ≤ t → t ≤ s → realBack c 1 n j s - realBack c 1 n j t ≤ (s - t) / 2 ^ j := by
  induction j with
  | zero => intro n s t _ _; simp [realBack]
  | succ j ih =>
    intro n s t ht hts
    have h1 := one_le_realBack hc j (n + 1) ht
    have h2 := realBack_mono hc zero_le_one j (n + 1) (zero_le_one.trans ht) hts
    have h3 := ih (n + 1) ht hts
    have h4 := realStep_sub_le hc n h1 h2
    change realStep c 1 n _ - realStep c 1 n _ ≤ _
    rw [pow_succ, ← div_div]
    linarith

/-! ### The greatest fixed point between two backward readings -/

/-- The backward readings from `2` and from `1` both tend to the greatest fixed point. Here `c > 0`.
-/
theorem tendsto_realBack_toReal_gfp (hc : c ≠ 0) (n : ℕ) :
    Tendsto (fun k => realBack c 1 n k 2) atTop
        (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n).toReal) ∧
      Tendsto (fun k => realBack c 1 n k 1) atTop
        (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n).toReal) := by
  have hcpos : (0 : ℝ) < c := by positivity
  set g := (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n).toReal
  have hd : ∀ k, realBack c 1 n k 2 - realBack c 1 n k 1 ≤ (1 / 2) ^ k := fun k => by
    have := realBack_sub_le hcpos k n le_rfl one_le_two
    rw [one_div_pow]
    norm_num at this ⊢
    exact this
  have hz : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hup : Tendsto (fun k : ℕ => g + (1 / 2) ^ k) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.add hz
  have hlo : Tendsto (fun k : ℕ => g - (1 / 2) ^ k) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.sub hz
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => (toReal_gfp_mem hc n k).2) fun k => ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun k => ?_)
      fun k => (toReal_gfp_mem hc n k).1⟩
  · linarith [hd k, (toReal_gfp_mem hc n k).1]
  · linarith [hd k, (toReal_gfp_mem hc n k).2]

/-- **The cut tends to the greatest fixed point**: at every `c > 0` the least fixed points at the
front kept shares tend, at every rule, to the greatest fixed point of the charged operator. -/
theorem tendsto_chargedLfp_keptShares_frontKept (hc : c ≠ 0) (n : ℕ) :
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares (frontKept N)) n) atTop
      (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n)) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_realBack_toReal_gfp hc n).1.comp
    (tendsto_sub_atTop_nat n))
  rw [ENNReal.ofReal_toReal ((isSolvedCharge_greatest hc).ne_top n)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (chargedLfp_keptShares_frontKept_eq hc hN).symm

/-- **The rescaled cut tends to the greatest fixed point**: at every `c > 0` the least fixed
points at the rescaled front kept shares tend, at every rule, to the greatest fixed point. -/
theorem tendsto_chargedLfp_rescaled_frontKept (hc : c ≠ 0) (n : ℕ) :
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) n)
      atTop (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n)) := by
  have h := ENNReal.tendsto_ofReal ((tendsto_realBack_toReal_gfp hc n).2.comp
    (tendsto_sub_atTop_nat n))
  rw [ENNReal.ofReal_toReal ((isSolvedCharge_greatest hc).ne_top n)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (chargedLfp_rescaled_frontKept_eq hc hN).symm

/-! ### The floor is needed -/

/-- **The cut misses the solved charge at `R_0`** when `c > 2`: the least fixed points at the front
kept shares do not tend to the least fixed point at `R_0`. -/
theorem not_tendsto_chargedLfp_keptShares_frontKept (hc : 2 < c) :
    ¬ Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares (frontKept N)) 0) atTop
      (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := fun h =>
  (chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero).ne
    (tendsto_nhds_unique h (tendsto_chargedLfp_keptShares_frontKept (by positivity) 0))

/-- **The rescaled cut misses the solved charge at `R_0`** when `c > 2`. -/
theorem not_tendsto_chargedLfp_rescaled_frontKept (hc : 2 < c) :
    ¬ Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) 0)
      atTop (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := fun h =>
  (chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero).ne
    (tendsto_nhds_unique h (tendsto_chargedLfp_rescaled_frontKept (by positivity) 0))

/-- **Without a charge floor the cut and the rescaled cut can converge to the wrong solved charge**
(`c > 2`): the pass/stop chain is productive, the equal shares are a share profile, the front kept
sets increase and exhaust every row, the charge has a floor at every rule and no charge floor; the
least and the greatest fixed points differ at `R_0`, and the cut and the rescaled cut tend at every
rule to the greatest one. -/
theorem tendsto_gfp_ne_chargedLfp_frontKept (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
      (∀ N N', N ≤ N' → ∀ n, frontKept N n ⊆ frontKept N' n) ∧
      (∀ n p, ∃ N, p ∈ frontKept N n) ∧
      (passChain 1).HasPerRuleChargeFloor (passCharge c) ∧
      ¬ (passChain 1).HasChargeFloor (passCharge c) ∧
      (passChain 1).chargedLfp (passCharge c) halfShares 0 <
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 ∧
      (∀ n, Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares (frontKept N)) n) atTop
          (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n))) ∧
      ∀ n, Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) n)
        atTop (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n)) := by
  have hc0 : c ≠ 0 := by positivity
  exact ⟨productive_passChain, isShareProfile_halfShares, frontKept_mono, frontKept_exhaust,
    hasPerRuleChargeFloor_passCharge c hc0, not_hasChargeFloor (one_lt_two.trans hc) 1,
    chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero,
    tendsto_chargedLfp_keptShares_frontKept hc0, tendsto_chargedLfp_rescaled_frontKept hc0⟩

/-- **The lower end tends to the least fixed point** at the front kept sets, at every `c > 0`, with
the tail stop's charge `min(1, c^{−n})` at `R_n`: the lower ends increase, lie below the least fixed
point and tend to it at every rule. -/
theorem monotone_tendsto_ruleCutLowerEnd_frontKept (hc : c ≠ 0) :
    (Monotone fun N => (passChain 1).ruleCutLowerEnd (passCharge c) halfShares (frontKept N)
        fun n => min 1 (c⁻¹ ^ n)) ∧
      (∀ N, (passChain 1).ruleCutLowerEnd (passCharge c) halfShares (frontKept N)
        (fun n => min 1 (c⁻¹ ^ n)) ≤ (passChain 1).chargedLfp (passCharge c) halfShares) ∧
      ∀ n, Tendsto (fun N => (passChain 1).ruleCutLowerEnd (passCharge c) halfShares
        (frontKept N) (fun n => min 1 (c⁻¹ ^ n)) n) atTop
          (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares n)) :=
  monotone_tendsto_ruleCutLowerEnd
    (fun n => by rw [isShareProfile_halfShares.2 n]; exact ENNReal.one_ne_top)
    (fun n => lt_min one_pos (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr hc)) n))
    (fun n b => by cases b <;> simp [passCharge]) frontKept_mono frontKept_exhaust

/-! ### The front kept sets are the kept productions of the rule truncation -/

/-- On the pass/stop chain indexed by level, `R_k` is productive within the first `N` rules exactly
when `k ≤ N`. -/
theorem isProductiveWithin_passChain_iff {N k : ℕ} :
    (passChain 1).IsProductiveWithin id N k ↔ k ≤ N := by
  refine ⟨fun h => ?_, fun h => .step h false fun S hS => absurd ?_ hS⟩
  · cases h with
    | step hR _ _ => exact hR
  · simp

/-- **The front kept sets are the kept productions of the rule truncation** of the pass/stop chain
indexed by level. -/
theorem truncationKept_eq_frontKept (N : ℕ) : (passChain 1).truncationKept id N = frontKept N := by
  funext k
  ext b
  cases b
  · simp [truncationKept, frontKept]
    split_ifs <;> simp
  · simp only [truncationKept, frontKept, Set.mem_ofPred_eq]
    constructor
    · intro h
      have := isProductiveWithin_passChain_iff.mp (h (k + 1) (by simp))
      simp [show k < N by omega]
    · intro h S hS
      split_ifs at h with hk
      · have hS' : S = k + 1 := by by_contra hne; simp [hne] at hS
        exact isProductiveWithin_passChain_iff.mpr (by omega)
      · simp at h

/-- **The rescaled rule truncation misses the solved charge at `R_0`** when `c > 2`: indexed by
level, its kept productions are the front kept sets. -/
theorem not_tendsto_chargedLfp_rescaled_truncationKept (hc : 2 < c) :
    ¬ Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares ((passChain 1).truncationKept id N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationKept id N)) R) 0)
      atTop (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := by
  simp only [truncationKept_eq_frontKept]
  exact not_tendsto_chargedLfp_rescaled_frontKept hc

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
