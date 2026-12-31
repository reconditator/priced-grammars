/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FamilyOfALaw

/-!
# A safe limit at the wall: a family of exactly priced chains whose read-offs leave the chart

On the pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` (`passStop`) at the unit charge,
the law `Q_t` passes with probability `1/2` at `n < t` and `1 − 4^{−t}` at `n ≥ t`. Every `Q_t`
(`t ≥ 1`) is safe, and its read-off `sp_t` is an exact profile whose pricing output is `Q_t`. Its
expected charge is `Γ̄_t(n) = 4^t` at `n ≥ t` and `Γ̄_t(n) = 2 + 2^{t+n} − 2/2^{t−n}` at `n ≤ t`, so
at a fixed rule it diverges as `t → ∞`. Rule by rule the read-offs tend to the profile `(1, 0)`
(pass with share one), whose support derives nothing finite: its finishing probabilities are zero.
The laws themselves tend rule by rule to the law `(1/2, 1/2)`, which is safe (expected size `2`).

## Main definitions

* `CountableSkeleton.SafeWallLimitWitness.wallPass`,
  `CountableSkeleton.SafeWallLimitWitness.wallLaw` — the pass probabilities and the law `Q_t`.
* `CountableSkeleton.SafeWallLimitWitness.stayProfile` — the profile `(1, 0)` at every rule.

## Main results

All names below are in the witness namespace
`PricedGrammars.CountableSkeleton.SafeWallLimitWitness`.

* `isSafeLaw_wallLaw` — `Q_t` is safe for `t ≥ 1`.
* `isExactProfile_chartInv_wallLaw`, `chart_chartInv_wallLaw` — its read-off is an exact profile
  whose pricing output is `Q_t`.
* `expectedSize_wallLaw_of_le`, `expectedSize_wallLaw_of_ge` — `Γ̄_t(n) = 4^t` at `t ≤ n`,
  `Γ̄_t(n) = 2 + 2^{t+n} − 2/2^{t−n}` at `n ≤ t`.
* `tendsto_expectedSize_wallLaw` — `Γ̄_t(n) → ∞` as `t → ∞`, at every rule.
* `tendsto_chartInv_wallLaw` — `sp_t(p|R_n) → stayProfile(p|R_n)` as `t → ∞`, at every rule.
* `extinctionVector_stayProfile` — the limit profile's finishing probabilities are zero.
* `tendsto_wallLaw_rows`, `isSafeLaw_halfLaw` — `Q_t → (1/2, 1/2)` rule by rule, a safe law.

## Modeling decisions

* The unit charge is a charge floor (`CountableSkeleton.hasChargeFloor_unitCharge`), so the
  read-off of a law of finite expected charge is exact and prices the law
  (`CountableSkeleton.isExactProfile_chartInv`, `CountableSkeleton.chart_chartInv`).
* Limits are rule by rule (the product topology), in `[0, ∞]`.

## Scope

A witness: one chain and one family of laws. The read-offs do not converge to a profile with a
finishing support; nothing is claimed about any uniform topology.

## Tags

witness, countable skeleton, chain, safe law, read-off, exact profile, wall, product topology
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SafeWallLimitWitness

open InexactChainWitness PassStopChainsWitness

/-- **The pass probabilities of `Q_t`**: `1/2` at `n < t`, `1 − 4^{−t}` at `n ≥ t`. -/
def wallPass (t n : ℕ) : ℝ := if n < t then 1 / 2 else 1 - (1 / 4) ^ t

theorem wallPass_nonneg (t n : ℕ) : 0 ≤ wallPass t n := by
  unfold wallPass
  split_ifs
  · norm_num
  · have : ((1 : ℝ) / 4) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

theorem wallPass_le_one (t n : ℕ) : wallPass t n ≤ 1 := by
  unfold wallPass
  split_ifs
  · norm_num
  · have : (0 : ℝ) ≤ (1 / 4) ^ t := by positivity
    linarith

/-- **The law `Q_t`** on the pass/stop chain. -/
def wallLaw (t : ℕ) : passStop.ProperLaw :=
  passLaw (wallPass t) (wallPass_nonneg t) (wallPass_le_one t)

/-- **The limit profile** `(1, 0)`: share one on the pass `⟨R_{n+1}⟩`, zero on the stop `a`. -/
def stayProfile : ∀ n, passStop.Production n → ℝ≥0∞ := fun _ b => if b then 1 else 0

theorem isPositiveLaw_wallLaw {t : ℕ} (ht : 1 ≤ t) : IsPositiveLaw (wallLaw t) := by
  refine isPositiveLaw_passLaw _ _ _ (fun n => ?_) (fun n => ?_) <;> unfold wallPass <;>
    split_ifs
  · norm_num
  · have : ((1 : ℝ) / 4) ^ t ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · norm_num
  · have : (0 : ℝ) < (1 / 4) ^ t := by positivity
    linarith

/-! ### The expected charge -/

theorem expectedSize_wallLaw_succ (t n : ℕ) :
    passStop.expectedSize (wallLaw t).rows n =
      1 + ENNReal.ofReal (wallPass t n) * passStop.expectedSize (wallLaw t).rows (n + 1) := by
  rw [← expectedCharge_unitCharge, chain_expectedCharge_eq, chargePerNode_unitCharge,
    wallLaw, chainMean_passLaw]
  rfl

/-- **Beyond the switch the expected charge is `4^t`**: at `t ≤ n`, `Γ̄_t(n) = 4^t`. Here `Γ̄_t(n)`
is the expected charge at `R_n` of the law `wallLaw t` on the pass/stop chain, at the unit charge:
the expected size. -/
theorem expectedSize_wallLaw_of_le {t n : ℕ} (h : t ≤ n) :
    passStop.expectedSize (wallLaw t).rows n = ENNReal.ofReal (4 ^ t) := by
  have hp : ∀ i, wallPass t (n + i) = 1 - (1 / 4) ^ t := fun i => by
    rw [wallPass, if_neg (by omega)]
  rw [chain_expectedSize_apply]
  simp only [wallLaw, chainMean_passLaw, hp, Finset.prod_const, Finset.card_range]
  have h4 : ((1 : ℝ) / 4) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith),
    show (1 : ℝ) - (1 - (1 / 4) ^ t) = (1 / 4) ^ t by ring, ← ENNReal.ofReal_inv_of_pos
      (by positivity), ← inv_pow, one_div, inv_inv]

/-- **The expected charge below the switch**: `Γ̄_t(t − d) = 2 − 2/2^d + 4^t/2^d` for `d ≤ t`. Here
`Γ̄_t(n)` is the expected charge at `R_n` of the law `wallLaw t` on the pass/stop chain, at the unit
charge: the expected size. -/
theorem expectedSize_wallLaw_sub {t d : ℕ} (hd : d ≤ t) :
    passStop.expectedSize (wallLaw t).rows (t - d) =
      ENNReal.ofReal (2 - 2 / 2 ^ d + 4 ^ t / 2 ^ d) := by
  induction d with
  | zero => rw [Nat.sub_zero, expectedSize_wallLaw_of_le le_rfl]; norm_num
  | succ d ih =>
    have hlt : t - (d + 1) < t := by omega
    have h1 : (2 : ℝ) / 2 ^ d ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have h2 : (0 : ℝ) ≤ 4 ^ t / 2 ^ d := by positivity
    have h0 : (0 : ℝ) ≤ 1 / 2 * (2 - 2 / 2 ^ d + 4 ^ t / 2 ^ d) :=
      mul_nonneg (by norm_num) (by linarith)
    rw [expectedSize_wallLaw_succ, show t - (d + 1) + 1 = t - d by omega, ih (by omega),
      wallPass, if_pos hlt, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) h0]
    congr 1
    rw [pow_succ]
    field_simp
    ring

/-- **The expected charge at and below the switch**: at `n ≤ t`,
`Γ̄_t(n) = 2 + 2^{t+n} − 2/2^{t−n}`. Here `Γ̄_t(n)` is the expected charge at `R_n` of the law
`wallLaw t` on the pass/stop chain, at the unit charge: the expected size. -/
theorem expectedSize_wallLaw_of_ge {t n : ℕ} (h : n ≤ t) :
    passStop.expectedSize (wallLaw t).rows n =
      ENNReal.ofReal (2 + 2 ^ (t + n) - 2 / 2 ^ (t - n)) := by
  have hn : n = t - (t - n) := by omega
  conv_lhs => rw [hn]
  rw [expectedSize_wallLaw_sub (Nat.sub_le t n)]
  congr 1
  have h4 : (4 : ℝ) ^ t = 2 ^ (t + n) * 2 ^ (t - n) := by
    rw [← pow_add, show t + n + (t - n) = 2 * t by omega, pow_mul]; norm_num
  rw [h4, mul_div_assoc, div_self (by positivity), mul_one]
  ring

theorem expectedSize_wallLaw_ne_top (t n : ℕ) :
    passStop.expectedSize (wallLaw t).rows n ≠ ⊤ := by
  rcases le_total t n with h | h
  · rw [expectedSize_wallLaw_of_le h]; exact ENNReal.ofReal_ne_top
  · rw [expectedSize_wallLaw_of_ge h]; exact ENNReal.ofReal_ne_top

/-- **`Q_t` is safe** for `t ≥ 1`: strictly positive, of finite expected size at every rule. Here
`Q_t` is the law `wallLaw t` on the pass/stop chain. -/
theorem isSafeLaw_wallLaw {t : ℕ} (ht : 1 ≤ t) : passStop.IsSafeLaw (wallLaw t) :=
  ⟨isPositiveLaw_wallLaw ht, expectedSize_wallLaw_ne_top t⟩

theorem hasFiniteExpectedCharge_wallLaw (t : ℕ) :
    passStop.HasFiniteExpectedCharge passStop.unitCharge (wallLaw t).rows := fun n => by
  rw [expectedCharge_unitCharge]
  exact expectedSize_wallLaw_ne_top t n

/-- **The read-off of `Q_t` is an exact profile.** Here `Q_t` is the law `wallLaw t` on the
pass/stop chain and the charge is the unit charge. -/
theorem isExactProfile_chartInv_wallLaw (t : ℕ) :
    passStop.IsExactProfile passStop.unitCharge
      (passStop.chartInv passStop.unitCharge (wallLaw t)) :=
  isExactProfile_chartInv hasChargeFloor_unitCharge (hasFiniteExpectedCharge_wallLaw t)

/-- **The read-off of `Q_t` prices `Q_t`.** Here `Q_t` is the law `wallLaw t` on the pass/stop chain
and the charge is the unit charge. -/
theorem chart_chartInv_wallLaw (t : ℕ) :
    passStop.chart passStop.unitCharge (passStop.chartInv passStop.unitCharge (wallLaw t)) =
      (wallLaw t).rows :=
  chart_chartInv hasChargeFloor_unitCharge (hasFiniteExpectedCharge_wallLaw t)

/-- **The expected charge diverges at every rule** as the switch `t` moves away: `Γ̄_t(n) ≥ 2^{t+n}`
at `t ≥ n`, by `expectedSize_wallLaw_of_ge`. Here `Γ̄_t(n)` is the expected charge at `R_n` of the
law `wallLaw t` on the pass/stop chain, at the unit charge: the expected size. -/
theorem tendsto_expectedSize_wallLaw (n : ℕ) :
    Tendsto (fun t => passStop.expectedSize (wallLaw t).rows n) atTop (𝓝 ⊤) := by
  have hlow : ∀ᶠ t in atTop, ENNReal.ofReal (2 ^ t) ≤ passStop.expectedSize (wallLaw t).rows n := by
    filter_upwards [eventually_ge_atTop n] with t ht
    rw [expectedSize_wallLaw_of_ge ht]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) / 2 ^ (t - n) ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ t ≤ 2 ^ (t + n) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal (2 ^ t)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact tendsto_nhds_top_mono hlim hlow

/-! ### The read-offs tend to the stay profile -/

theorem chartInv_wallLaw_false (t n : ℕ) :
    passStop.chartInv passStop.unitCharge (wallLaw t) n false =
      ENNReal.ofReal (1 - wallPass t n) / passStop.expectedSize (wallLaw t).rows n := by
  rw [chartInv_apply, prodChargeAtExpected, chain_prodCharge, expectedCharge_unitCharge]
  simp [wallLaw, passLaw, unitCharge]
  rfl

theorem chartInv_wallLaw_add {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    passStop.chartInv passStop.unitCharge (wallLaw t) n false +
      passStop.chartInv passStop.unitCharge (wallLaw t) n true = 1 := by
  have h := (isShareProfile_chartInv isPositiveCharge_unitCharge (isPositiveLaw_wallLaw ht)
    (hasFiniteExpectedCharge_wallLaw t)).2 n
  rw [shareScale_apply, tsum_bool] at h
  exact h

/-- **The read-offs tend to the stay profile** at every rule: `sp_t(a|R_n) → 0` and
`sp_t(⟨R_{n+1}⟩|R_n) → 1` as `t → ∞`. Here `Q_t` is the law `wallLaw t` on the pass/stop chain and
the charge is the unit charge. -/
theorem tendsto_chartInv_wallLaw (n : ℕ) (b : Bool) :
    Tendsto (fun t => passStop.chartInv passStop.unitCharge (wallLaw t) n b) atTop
      (𝓝 (stayProfile n b)) := by
  have hfalse : Tendsto (fun t => passStop.chartInv passStop.unitCharge (wallLaw t) n false)
      atTop (𝓝 0) := by
    have hle : ∀ t, passStop.chartInv passStop.unitCharge (wallLaw t) n false ≤
        (passStop.expectedSize (wallLaw t).rows n)⁻¹ := fun t => by
      rw [chartInv_wallLaw_false, div_eq_mul_inv]
      exact mul_le_of_le_one_left (zero_le) (ENNReal.ofReal_le_one.2 (by
        linarith [wallPass_nonneg t n]))
    have hinv : Tendsto (fun t => (passStop.expectedSize (wallLaw t).rows n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.inv_top]
      exact tendsto_inv_iff.2 (tendsto_expectedSize_wallLaw n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le) hle
  cases b
  · simpa [stayProfile] using hfalse
  · have h1 : ∀ᶠ t in atTop, 1 - passStop.chartInv passStop.unitCharge (wallLaw t) n false =
        passStop.chartInv passStop.unitCharge (wallLaw t) n true := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_self_add.trans_eq (chartInv_wallLaw_add ht n))) (by
          rw [add_comm]; exact chartInv_wallLaw_add ht n)).symm
    have h2 := ENNReal.Tendsto.sub tendsto_const_nhds hfalse (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h2
    simpa [stayProfile] using h2.congr' h1

/-- **The stay profile derives nothing finite**: its finishing probabilities are zero. -/
theorem extinctionVector_stayProfile : passStop.extinctionVector stayProfile = 0 := by
  refine le_antisymm (OrderHom.lfp_le _ (le_of_eq ?_)) (fun _ => zero_le)
  funext n
  rw [chain_generatingMap_apply]
  simp [stayProfile]

/-! ### The laws tend to a safe law -/

/-- **The laws `Q_t` tend rule by rule to the law `(1/2, 1/2)`** as `t → ∞`. Here `Q_t` is the law
`wallLaw t` on the pass/stop chain. -/
theorem tendsto_wallLaw_rows (n : ℕ) (b : Bool) :
    Tendsto (fun t => (wallLaw t).rows n b) atTop (𝓝 (halfLaw.rows n b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop n] with t ht
  rw [halfLaw_rows, wallLaw, passLaw_rows, wallPass, if_pos ht]
  cases b <;> norm_num <;> rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **The limit law `(1/2, 1/2)` is safe** (expected size `2` at every rule,
`CountableSkeleton.InexactChainWitness.expectedSize_halfLaw`). -/
theorem isSafeLaw_halfLaw : passStop.IsSafeLaw halfLaw :=
  ⟨isPositiveLaw_halfLaw, fun n => by
    rw [← expectedCharge_unitCharge, expectedCharge_halfLaw]; exact ENNReal.ofNat_ne_top⟩

end SafeWallLimitWitness

end CountableSkeleton

end PricedGrammars
