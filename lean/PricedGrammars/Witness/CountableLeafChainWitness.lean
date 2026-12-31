/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.EscapeEquation
public import PricedGrammars.Witness.CountableExactnessTestWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealBackwardRecurrence
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Chains with costly leaves: exact by the root-choice test, with least killing zero

The chain `R_n → ⟨R_{n+1}⟩^kk | ⟨T_n⟩`, `T_n → a` (`n ≥ 0`), with charge `1` on the productions of
`R_n` and `4^n` on `T_n → a`, at the profile `(r, 1 − r)` at every `R_n`. Every leaf is priced at
`4^n`, and every solved charge satisfies the backward recurrence
`1/x(R_n) = r/(1 + kk·x(R_{n+1})) + (1 − r)/(1 + 4^n)`. For `1 ≤ kk` and `0 < r < 1`, unrolling it
bounds the least fixed point `x(R_n) = Γ̄_sp(R_n)` between `4^n/c` and `(1 + 4^n)/(1 − r)`, with
`c = (1 − r)/(1 − r/(4kk))`: the solved charge grows like `4^n`, the killing `1/x(R_n)` tends to
zero, and no `R_n` has a terminal production. Where `kk·r < 1`, the root-choice law of the profile
has that mean along the chain and finishes, so the profile is exact by the root-choice test; in the
two instances below none of the sufficient conditions on the killing applies.

Two instances: `kk = 2`, `r = 1/3` (branching; `x(R_n) ≥ (23/16)·4^n`) and `kk = 1`, `r = 1/2`
(linear; `x(R_n) ≥ (7/4)·4^n`). In the linear one the terminal-share condition fails while the
test passes.

## Main definitions

* `CountableSkeleton.LeafChainWitness.leafChain` — the chain with leaves, `kk` references up.
* `CountableSkeleton.LeafChainWitness.leafCharge` — charge `1` on `R_n`, `4^n` on `T_n → a`.
* `CountableSkeleton.LeafChainWitness.leafShares` — the profile `(r, 1 − r)` at every `R_n`.

## Main results

Generic (`1 ≤ kk`, `0 < r < 1`), at every fixed point `x`, finite and positive where stated:
* `isSolvedCharge_chargedLfp` — the least fixed point is a solved charge (a charge
  floor, a productive skeleton); `fixed_inr` — `x(T_n) = 4^n`; `fixed_inv_inl` — the recurrence.
* `four_pow_mul_inv_fixed_le`, `le_fixed_inl` — `x(R_n) ≥ ((1 − r/(4kk))/(1 − r))·4^n`;
  `fixed_inl_le` — `x(R_n) ≤ (1 + 4^n)/(1 − r)`; `fixed_inl_zero_mem` — a bracket at `R_0` from one
  at `R_1`.
* `chargePerNode_inl`, `spineKilling_inl`, `spineKilling_inl_mem` — the charge per node at `R_n` is
  one and the killing `1/x(R_n)` lies between `(1 − r)/(1 + 4^n)` and a multiple of
  `4^{−n}`.
* `leastSpineKilling_eq_zero`, `iSup_eq_top`, `tsum_inv_ne_top`, `not_tendsto_prod_leastCharge_div`,
  `terminalShare_inl`, `not_tendsto_prod_terminalShare` — no sufficient condition on the killing
  holds (the floor products where `(4/3)·(1 − r)/(1 − r/(4kk)) < 1`).
* `isFinishing_leafShares` (given `1 + kk·r·c + (1 − r) ≤ c` for a `c ≥ 0`), `isExactProfile`,
  `expectedCharge_pricingOutput` — the root-choice law finishes, the profile is exact, and
  `Γ̄_sp = Γ̄^γ_{P_sp}`.
Instances: `branching_*` (`kk = 2`, `r = 1/3`: `branching_meanMatrix_smul_inl` mean `2/3`,
`branching_isFinishing`, `branching_isExactProfile`, `branching_le_charge` `(23/16)·4^n`,
`branching_charge_le`, `branching_charge_zero_mem` `[25/9, 48/17]`, `branching_spineKilling_mem`,
`branching_no_stop_condition`) and `linear_*` (`kk = 1`, `r = 1/2`: `linear_refsBoundedBy_one`,
`linear_isFinishing`, `linear_isExactProfile`, `linear_le_charge` `(7/4)·4^n`, `linear_charge_le`,
`linear_charge_zero_mem` `[16/5, 44/13]`, `linear_not_tendsto_prod_terminalShare`,
`linear_no_stop_condition`); `oneRule_terminalShare`, `oneRule_tendsto_prod_terminalShare` — the
one-rule example `R → a | ⟨R⟩⟨R⟩` at `(1/4, 3/4)` meets the terminal-share condition.
(All names are in this module's witness namespace.)

## Modeling decisions

* **One family, two instances.** The branching and the linear chain differ only in `kk` and `r`;
  the facts are proved once for the family.
* **Shares as reals.** The profile is `ENNReal.ofReal` of real shares; numerical identities are
  checked in `ℝ`.

## Scope

This module is a witness; nothing here is a result about every admissible grammar. The value
`Γ̄_sp(R_0)` is bracketed, not computed; the limit of `Γ̄_sp(R_n)/4^n` is not proved (only the
bounds of `le_fixed_inl` and `fixed_inl_le`).

## Tags

witness, countable skeleton, chain with leaves, exact profile, root-choice law, spine,
killing
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeafChainWitness

/-- **The chain with leaves** `R_n → ⟨R_{n+1}⟩^kk | ⟨T_n⟩`, `T_n → a`: at `R_n` the production
`true` references `R_{n+1}` `kk` times and `false` references the leaf `T_n` once. -/
abbrev leafChain (kk : ℕ) : CountableSkeleton (ℕ ⊕ ℕ) :=
  chainWithLeaves (fun _ => Bool) (fun _ => Unit) (fun _ b => kk * b.toNat) (fun _ b => (!b).toNat)

/-- **The charge**: `1` on the productions of `R_n`, `4^n` on `T_n → a`. -/
def leafCharge (kk : ℕ) : ∀ R, (leafChain kk).Production R → ℝ≥0
  | .inl _, _ => 1
  | .inr n, _ => 4 ^ n

/-- **The profile** `(r, 1 − r)` at every `R_n`; the leaf's one production has share one. A negative
value of `r` or `1 − r` is read as `0`. -/
def leafShares (kk : ℕ) (r : ℝ) : ∀ R, (leafChain kk).Production R → ℝ≥0∞
  | .inl _, b => if (b : Bool) then ENNReal.ofReal r else ENNReal.ofReal (1 - r)
  | .inr _, _ => 1

variable {kk : ℕ} {r : ℝ}

theorem leafCharge_inl (n : ℕ) (b : (leafChain kk).Production (.inl n)) :
    leafCharge kk (.inl n) b = 1 := rfl

theorem leafCharge_inr (n : ℕ) (b : (leafChain kk).Production (.inr n)) :
    leafCharge kk (.inr n) b = 4 ^ n := rfl

theorem leafShares_inl (n : ℕ) (b : (leafChain kk).Production (.inl n)) :
    leafShares kk r (.inl n) b =
      if (b : Bool) then ENNReal.ofReal r else ENNReal.ofReal (1 - r) := rfl

theorem leafShares_inr (n : ℕ) (b : (leafChain kk).Production (.inr n)) :
    leafShares kk r (.inr n) b = 1 := rfl

/-- **The profile `(r, 1 − r)` of the chain with leaves is a share profile** for `0 < r < 1`. -/
theorem isShareProfile_leafShares (hr0 : 0 < r) (hr1 : r < 1) :
    (leafChain kk).IsShareProfile (leafShares kk r) := by
  refine ⟨fun R b => ?_, fun R => ?_⟩
  · rcases R with n | n
    · rw [leafShares_inl]
      cases (b : Bool)
      · exact ⟨ENNReal.ofReal_pos.mpr (by linarith), ENNReal.ofReal_ne_top⟩
      · exact ⟨ENNReal.ofReal_pos.mpr hr0, ENNReal.ofReal_ne_top⟩
    · rw [leafShares_inr]
      exact ⟨one_pos, ENNReal.one_ne_top⟩
  · rcases R with n | n
    · change ∑' b : Bool, leafShares kk r (.inl n) b = 1
      rw [tsum_bool]
      simp only [leafShares_inl, if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_add (by linarith) hr0.le]
      simp
    · change ∑' _ : Unit, leafShares kk r (.inr n) () = 1
      simp [leafShares_inr]

/-- **The chain with leaves is productive.** -/
theorem productive : (leafChain kk).Productive := by
  have hleaf : ∀ n, (leafChain kk).IsProductive (Sum.inr n) := fun n =>
    IsProductive.step (G := leafChain kk) (R := Sum.inr n) (() : Unit) fun S hS =>
      (hS (by simp)).elim
  rintro (n | n)
  · refine IsProductive.step (G := leafChain kk) (R := Sum.inl n) (false : Bool) fun S hS => ?_
    have : S = .inr n := by
      by_contra h
      apply hS
      simp [Ne.symm h]
    rw [this]
    exact hleaf n
  · exact hleaf n

/-- **The charge `leafCharge` of the chain with leaves has a floor.** -/
theorem hasChargeFloor : (leafChain kk).HasChargeFloor (leafCharge kk) := by
  refine ⟨1, one_pos, fun R b => ?_⟩
  rcases R with n | n
  · exact le_of_eq (leafCharge_inl n b).symm
  · rw [leafCharge_inr]
    exact one_le_pow₀ (by norm_num)

/-- **The least fixed point is a solved charge.** Here, on the chain with leaves and `kk` references
up, the charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`. -/
theorem isSolvedCharge_chargedLfp (hr0 : 0 < r) (hr1 : r < 1) :
    (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r)
      ((leafChain kk).chargedLfp (leafCharge kk) (leafShares kk r)) :=
  isSolvedCharge_chargedLfp_of_hasChargeFloor productive
    (isShareProfile_leafShares hr0 hr1) hasChargeFloor

/-- **Every leaf is priced at `4^n`**, at every fixed point. Here, on the chain with leaves and `kk`
references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`. -/
theorem fixed_inr {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x) (n : ℕ) :
    x (.inr n) = 4 ^ n := by
  rw [← congrFun hx (.inr n), chainWithLeaves_chargedPhiAtShares_inr]
  change (∑' _ : Unit, leafShares kk r (.inr n) () / ((leafCharge kk (.inr n) () : ℝ≥0) : ℝ≥0∞))⁻¹
    = 4 ^ n
  simp [leafShares_inr, leafCharge_inr]

/-- **The pricing recurrence** at `R_n` of a fixed point `x`:
`1/x(R_n) = r/(1 + kk·x(R_{n+1})) + (1 − r)/(1 + 4^n)`. Here, on the chain with leaves and `kk`
references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`. -/
theorem fixed_inv_inl {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x) (n : ℕ) :
    (x (.inl n))⁻¹ =
      ENNReal.ofReal r / (1 + kk * x (.inl (n + 1))) + ENNReal.ofReal (1 - r) / (1 + 4 ^ n) := by
  rw [← congrFun hx (.inl n), chainWithLeaves_chargedPhiAtShares_inl, inv_inv, fixed_inr hx n]
  change ∑' b : Bool, leafShares kk r (.inl n) b / ((leafCharge kk (.inl n) b : ℝ≥0) +
      (((kk * b.toNat : ℕ) : ℝ≥0∞) * x (.inl (n + 1)) + (((!b).toNat : ℕ) : ℝ≥0∞) * 4 ^ n)) = _
  rw [tsum_bool]
  simp [leafShares_inl, leafCharge_inl]
  ring

/-- **Every fixed point is at least one** at every `R_n`, stated as `x(R_n)⁻¹ ≤ 1`. Here, on the
chain with leaves and `kk` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`
with `0 < r < 1`. -/
theorem inv_fixed_inl_le_one (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x) (n : ℕ) :
    (x (.inl n))⁻¹ ≤ 1 := by
  rw [fixed_inv_inl hx]
  calc ENNReal.ofReal r / (1 + kk * x (.inl (n + 1))) + ENNReal.ofReal (1 - r) / (1 + 4 ^ n)
      ≤ ENNReal.ofReal r / 1 + ENNReal.ofReal (1 - r) / 1 := by
        gcongr <;> exact le_self_add
    _ = 1 := by
        rw [div_one, div_one, ← ENNReal.ofReal_add hr0.le (by linarith)]
        simp

/-- **The lower bound by unrolling**: at every fixed point `x`,
`4^n/x(R_n) ≤ (1 − r)/(1 − r/(4kk))`. Here, on the chain with leaves and `kk ≥ 1` references up, the
charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`. -/
theorem four_pow_mul_inv_fixed_le (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1)
    {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x)
    (n : ℕ) :
    4 ^ n * (x (.inl n))⁻¹ ≤ ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) := by
  have hkk' : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hk0 : (kk : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show kk ≠ 0 by omega)
  have hβ : ENNReal.ofReal (r / (4 * kk)) = ENNReal.ofReal r * ((4 : ℝ≥0∞) * kk)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    simp
  set β := ENNReal.ofReal (r / (4 * kk))
  have hrec : ∀ n, 4 ^ n * (x (.inl n))⁻¹ ≤
      ENNReal.ofReal (1 - r) + β * (4 ^ (n + 1) * (x (.inl (n + 1)))⁻¹) := by
    intro n
    rw [fixed_inv_inl hx, mul_add, add_comm]
    gcongr ?_ + ?_
    · calc 4 ^ n * (ENNReal.ofReal (1 - r) / (1 + 4 ^ n))
          = ENNReal.ofReal (1 - r) * (4 ^ n / (1 + 4 ^ n)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ ENNReal.ofReal (1 - r) * 1 := by
            gcongr
            exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
        _ = _ := mul_one _
    · calc 4 ^ n * (ENNReal.ofReal r / (1 + kk * x (.inl (n + 1))))
          ≤ 4 ^ n * (ENNReal.ofReal r / (kk * x (.inl (n + 1)))) := by
            gcongr
            exact le_add_self
        _ = β * (4 ^ (n + 1) * (x (.inl (n + 1)))⁻¹) := by
            rw [hβ, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top _)),
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), pow_succ]
            have h4 : (4 : ℝ≥0∞)⁻¹ * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
            rw [show ENNReal.ofReal r * (4⁻¹ * (kk : ℝ≥0∞)⁻¹) * (4 ^ n * 4 * (x (.inl (n + 1)))⁻¹)
                = ENNReal.ofReal r * (kk : ℝ≥0∞)⁻¹ * (x (.inl (n + 1)))⁻¹ * 4 ^ n * (4⁻¹ * 4) by
                ring, h4, mul_one]
            ring
  have hbd : ∀ n, 4 ^ n * (x (.inl n))⁻¹ ≤ 1 * 4 ^ n := fun n => by
    rw [one_mul]
    exact mul_le_of_le_one_right' (inv_fixed_inl_le_one hr0 hr1 hx n)
  have hβμ : β * 4 < 1 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]
    rw [show r / (4 * kk) * 4 = r / kk by field_simp]
    exact ENNReal.ofReal_lt_one.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h := ENNReal.le_mul_inv_one_sub_of_le_add_mul hrec hbd ENNReal.one_ne_top
    (by norm_num) hβμ n
  refine h.trans (le_of_eq ?_)
  have hb1 : r / (4 * kk) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  rfl

/-- **The upper bound**: at every fixed point `x`, `x(R_n) ≤ (1 + 4^n)/(1 − r)`. Here, on the chain
with leaves and `kk` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`. -/
theorem fixed_inl_le {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x) (n : ℕ) :
    x (.inl n) ≤ (1 + 4 ^ n) / ENNReal.ofReal (1 - r) := by
  have h : ENNReal.ofReal (1 - r) / (1 + 4 ^ n) ≤ (x (.inl n))⁻¹ := by
    rw [fixed_inv_inl hx]
    exact le_add_self
  have h2 := ENNReal.inv_le_inv.mpr h
  rwa [inv_inv, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))] at h2

/-! ### The least fixed point -/

/-- **The solved charge grows at least like `4^n`**: at every fixed point `x`, finite and positive,
`x(R_n) ≥ ((1 − r/(4kk))/(1 − r))·4^n`. Here, on the chain with leaves and `kk ≥ 1` references up,
the charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`. -/
theorem le_fixed_inl (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x)
    (hpos : ∀ R, 0 < x R) (hfin : ∀ R, x R ≠ ⊤) (n : ℕ) :
    ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)) * 4 ^ n ≤ x (.inl n) := by
  have hkk' : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hb1 : r / (4 * kk) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc0 : 0 < (1 - r) / (1 - r / (4 * kk)) := div_pos (by linarith) (by linarith)
  have h := four_pow_mul_inv_fixed_le hkk hr0 hr1 hx n
  have hx0 := (hpos (.inl n)).ne'
  have hxt := hfin (.inl n)
  have h4 : (4 : ℝ≥0∞) ^ n ≤ ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) * x (.inl n) := by
    calc (4 : ℝ≥0∞) ^ n = 4 ^ n * (x (.inl n))⁻¹ * x (.inl n) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hx0 hxt, mul_one]
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)) * 4 ^ n
      ≤ ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)) *
          (ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) * x (.inl n)) := by gcongr
    _ = x (.inl n) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h1 : (1 : ℝ) - r ≠ 0 := by linarith
        have h2 : (1 : ℝ) - r / (4 * kk) ≠ 0 := by linarith
        rw [div_mul_div_comm, mul_comm (1 - r / (4 * kk)) (1 - r),
          div_self (mul_ne_zero h1 h2)]
        simp

/-- **The charge per node at `R_n` is one** at every solved charge: both productions of `R_n` carry
charge one. Here, on the chain with leaves and `kk` references up, the charge is `leafCharge` and
the profile is `(r, 1 − r)`. -/
theorem chargePerNode_inl {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) (n : ℕ) :
    (leafChain kk).chargePerNode (leafCharge kk)
      ((leafChain kk).pricingOutput (leafCharge kk) (leafShares kk r) x) (.inl n) = 1 := by
  rw [chargePerNode_apply, ← tsum_pricingOutput (hx.pos _) (hx.ne_top _) (congrFun hx.fixed _)]
  refine tsum_congr fun b => ?_
  rw [leafCharge_inl, ENNReal.coe_one, mul_one]

/-- **The killing at `R_n` is `1/x(R_n)`** at every solved charge `x`. Here, on the chain with
leaves and `kk` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`. -/
theorem spineKilling_inl {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) (n : ℕ) :
    (leafChain kk).spineKilling (leafCharge kk) (leafShares kk r) x (.inl n) = (x (.inl n))⁻¹ := by
  rw [spineKilling_apply, chargePerNode_inl hx, one_div]

/-- **The killing at `R_n` is bracketed**: at every solved charge `x`, with `d` the charge per node,
`(1 − r)/(1 + 4^n) ≤ d(R_n)/x(R_n) ≤ ((1 − r)/(1 − r/(4kk)))·4^{−n}`. Here, on the chain with leaves
and `kk ≥ 1` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)` with
`0 < r < 1`.
-/
theorem spineKilling_inl_mem (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) (n : ℕ) :
    ENNReal.ofReal (1 - r) / (1 + 4 ^ n) ≤
        (leafChain kk).spineKilling (leafCharge kk) (leafShares kk r) x (.inl n) ∧
      (leafChain kk).spineKilling (leafCharge kk) (leafShares kk r) x (.inl n) ≤
        ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) * 4⁻¹ ^ n := by
  rw [spineKilling_inl hx]
  refine ⟨by rw [fixed_inv_inl hx.fixed]; exact le_add_self, ?_⟩
  have h := four_pow_mul_inv_fixed_le hkk hr0 hr1 hx.fixed n
  calc (x (.inl n))⁻¹ = 4⁻¹ ^ n * (4 ^ n * (x (.inl n))⁻¹) := by
        rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow,
          one_mul]
    _ ≤ 4⁻¹ ^ n * ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) := by gcongr
    _ = _ := mul_comm _ _

/-- **The least killing is zero** at every solved charge. Here, on the chain with leaves and
`kk ≥ 1` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`.
-/
theorem leastSpineKilling_eq_zero (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1)
    {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) :
    (leafChain kk).leastSpineKilling (leafCharge kk) (leafShares kk r) x = 0 := by
  refine le_antisymm ?_ zero_le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk))) * 4⁻¹ ^ n)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (4 : ℝ≥0∞)⁻¹) (by norm_num)) (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto' hlim fun n =>
    (leastSpineKilling_le _ _ _ (.inl n)).trans (spineKilling_inl_mem hkk hr0 hr1 hx n).2

/-- **The solved charge is unbounded** at every solved charge. Here, on the chain with leaves and
`kk ≥ 1` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`.
-/
theorem iSup_eq_top (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) :
    ⨆ R, x R = ⊤ := by
  have hkk' : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hb1 : r / (4 * kk) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc : ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (by linarith) (by linarith)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)) * 4 ^ n) atTop
      (𝓝 ⊤) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((1 - r / (4 * kk)) / (1 - r)))
      (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (by norm_num : (1 : ℝ≥0∞) < 4))
      (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hc] at h
  refine top_unique (le_of_tendsto' hlim fun n => ?_)
  exact (le_fixed_inl hkk hr0 hr1 hx.fixed hx.pos hx.ne_top n).trans (le_iSup x (.inl n))

/-- **The killings are summable along the chain**: `Σ_n 1/x(R_n) < ∞` at every solved charge `x`, so
no sum or growth condition for exactness holds along `R_0, R_1, …`. Here, on the chain with leaves
and `kk ≥ 1` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)` with
`0 < r < 1`.
-/
theorem tsum_inv_ne_top (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) :
    ∑' n, (x (.inl n))⁻¹ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
    (spineKilling_inl hx n).symm.le.trans (spineKilling_inl_mem hkk hr0 hr1 hx n).2)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr
    (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by norm_num))).ne')

/-- On the chain with leaves `R_n` references `R_{n+1}`. Here `1 ≤ kk`. -/
theorem refs_inl_succ (hkk : 1 ≤ kk) (n : ℕ) : (leafChain kk).Refs (.inl n) (.inl (n + 1)) :=
  ⟨(true : Bool), by simp; omega⟩

/-- **The floor condition fails along the chain**: if `(4/3)·(1 − r)/(1 − r/(4kk)) < 1`, the
products `Π_{i<N}(1 − γ_min/x(R_i))` along `R_0, R_1, …` do not tend to zero, at every solved charge
`x`, with `γ_min` the least charge. Here, on the chain with leaves and `kk ≥ 1` references up, the
charge is `leafCharge` and the profile is `(r, 1 − r)` with `0 < r < 1`. -/
theorem not_tendsto_prod_leastCharge_div (hkk : 1 ≤ kk) (hr0 : 0 < r) (hr1 : r < 1)
    (hsmall : 4 / 3 * ((1 - r) / (1 - r / (4 * kk))) < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).IsSolvedCharge (leafCharge kk) (leafShares kk r) x) :
    ¬ Tendsto (fun N => ∏ i ∈ range N,
      (1 - (leafChain kk).leastCharge (leafCharge kk) / x (.inl i))) atTop (𝓝 0) := by
  set C := ENNReal.ofReal ((1 - r) / (1 - r / (4 * kk)))
  have hkk' : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hb1 : r / (4 * kk) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hnn : 0 ≤ 4 / 3 * ((1 - r) / (1 - r / (4 * kk))) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  have hγ : (leafChain kk).leastCharge (leafCharge kk) ≤ 1 :=
    (leastCharge_le _ (.inl 0) (true : Bool)).trans (by rw [leafCharge_inl]; simp)
  have hsum : ∀ N, ∑ i ∈ range N, (leafChain kk).leastCharge (leafCharge kk) / x (.inl i) ≤
      ENNReal.ofReal (4 / 3 * ((1 - r) / (1 - r / (4 * kk)))) := fun N => by
    calc ∑ i ∈ range N, (leafChain kk).leastCharge (leafCharge kk) / x (.inl i)
        ≤ ∑' i, C * 4⁻¹ ^ i := by
          refine (sum_le_sum fun i _ => ?_).trans (ENNReal.sum_le_tsum _)
          calc (leafChain kk).leastCharge (leafCharge kk) / x (.inl i) ≤ 1 / x (.inl i) := by
                gcongr
            _ = (leafChain kk).spineKilling (leafCharge kk) (leafShares kk r) x (.inl i) := by
                rw [spineKilling_inl hx, one_div]
            _ ≤ _ := (spineKilling_inl_mem hkk hr0 hr1 hx i).2
      _ = ENNReal.ofReal (4 / 3 * ((1 - r) / (1 - r / (4 * kk)))) := by
          have h4 : (1 : ℝ≥0∞) - 4⁻¹ = ENNReal.ofReal (3 / 4) := by
            rw [show (3 / 4 : ℝ) = 1 - 4⁻¹ by norm_num, ENNReal.ofReal_sub _ (by norm_num),
              ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h4,
            ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
          congr 1
          ring
  intro h
  have hlow : ∀ N, ENNReal.ofReal (1 - 4 / 3 * ((1 - r) / (1 - r / (4 * kk)))) ≤
      ∏ i ∈ range N, (1 - (leafChain kk).leastCharge (leafCharge kk) / x (.inl i)) := fun N => by
    have hU := ENNReal.one_le_prod_add_sum (range N)
      (fun i => 1 - (leafChain kk).leastCharge (leafCharge kk) / x (.inl i))
      (fun i => (leafChain kk).leastCharge (leafCharge kk) / x (.inl i))
      (fun _ => tsub_le_self) (fun i => by rw [tsub_add_eq_max]; exact le_max_left _ _)
    rw [ENNReal.ofReal_sub _ hnn, ENNReal.ofReal_one]
    exact tsub_le_iff_right.mpr (hU.trans (by gcongr; exact hsum N))
  have := ge_of_tendsto' h hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **No production of `R_n` is terminal**, so the terminal share at `R_n` is zero. Here, on the
chain with leaves and `kk ≥ 1` references up, the profile is `(r, 1 − r)`.
-/
theorem terminalShare_inl (hkk : 1 ≤ kk) (n : ℕ) :
    (leafChain kk).terminalShare (leafShares kk r) (.inl n) = 0 := by
  rw [terminalShare, ENNReal.tsum_eq_zero]
  rintro ⟨b, hb⟩
  exfalso
  cases b
  · exact absurd (congrArg (fun f => f (Sum.inr n)) hb) (by simp)
  · exact absurd (congrArg (fun f => f (Sum.inl (n + 1))) hb) (by simp; omega)

/-- **The terminal-share condition fails along the chain**: its products are one. Here, on the chain
with leaves and `kk ≥ 1` references up, the profile is `(r, 1 − r)`. -/
theorem not_tendsto_prod_terminalShare (hkk : 1 ≤ kk) :
    ¬ Tendsto (fun N => ∏ i ∈ range N,
      (1 - (leafChain kk).terminalShare (leafShares kk r) (.inl i))) atTop (𝓝 0) := by
  simp only [terminalShare_inl hkk, tsub_zero, prod_const_one]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-! ### The root-choice law finishes; exactness -/

/-- **The root-choice law finishes** where its mean `kk·r` along the chain leaves room for a finite
expected size: if `1 + kk·r·c + (1 − r) ≤ c` for some `c ≥ 0`, the root-choice law finishes from
every rule. Here, on the chain with leaves and `kk` references up, the profile is `(r, 1 − r)` with
`0 < r < 1`. -/
theorem isFinishing_leafShares (hr0 : 0 < r) (hr1 : r < 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 1 + kk * r * c + (1 - r) ≤ c) : (leafChain kk).IsFinishing (leafShares kk r) := by
  set Q := (isShareProfile_leafShares (kk := kk) hr0 hr1).rootChoiceLaw
  have hQ : Q.rows = leafShares kk r := rfl
  set y : ℕ ⊕ ℕ → ℝ≥0∞ := fun R => Sum.elim (fun _ => ENNReal.ofReal c) (fun _ => 1) R
  have hsup : 1 + (leafChain kk).meanMatrix Q.rows • y ≤ y := by
    rintro (n | n)
    · rw [Pi.add_apply, chainWithLeaves_meanMatrix_smul_inl, hQ, tsum_bool, tsum_bool]
      simp only [leafShares_inl, if_true, Bool.false_eq_true, if_false, Bool.toNat_true,
        Bool.toNat_false, Bool.not_true, Bool.not_false, mul_one, mul_zero, Nat.cast_zero,
        add_zero, zero_add, Pi.one_apply, y, Sum.elim_inl, Sum.elim_inr]
      rw [Nat.cast_one, mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr0.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by linarith),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
          have : 0 ≤ r * kk * c := by positivity
          linarith)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · rw [Pi.add_apply, chainWithLeaves_meanMatrix_smul_inr]
      simp [y]
  have hsize : ∀ R, (leafChain kk).expectedSize Q.rows R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (by rcases R with n | n <;> simp [y])
      (NonnegKernel.potential_le_of_le _ hsup R)
  rw [← hQ]
  exact isFinishing_of_hasFiniteExpectedSize Q hsize

/-- **The profile is exact by the root-choice test**: for `0 < r < 1`, if `1 + kk·r·c + (1 − r) ≤ c`
for some `c ≥ 0`, the least fixed point has harmonic part zero. Here, on the chain with leaves and
`kk` references up, the charge is `leafCharge` and the profile is `(r, 1 − r)`. -/
theorem isExactProfile (hr0 : 0 < r) (hr1 : r < 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 1 + kk * r * c + (1 - r) ≤ c) :
    (leafChain kk).IsExactProfile (leafCharge kk) (leafShares kk r) :=
  (isSolvedCharge_chargedLfp hr0 hr1).isExactAt_of_isFinishing
    (isShareProfile_leafShares hr0 hr1).isClosedShareProfile (isFinishing_leafShares hr0 hr1 hc0 hc)

/-- **The solved charge is the output's expected charge**: `Γ̄_sp = Γ̄^γ_{P_sp}`, for `0 < r < 1`,
if `1 + kk·r·c + (1 − r) ≤ c` for some `c ≥ 0`. Here, on the chain with leaves and `kk` references
up, the charge `γ` is `leafCharge` and the profile `sp` is `(r, 1 − r)`. -/
theorem expectedCharge_pricingOutput (hr0 : 0 < r) (hr1 : r < 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : 1 + kk * r * c + (1 - r) ≤ c) :
    (leafChain kk).expectedCharge (leafCharge kk) ((leafChain kk).pricingOutput (leafCharge kk)
        (leafShares kk r) ((leafChain kk).chargedLfp (leafCharge kk) (leafShares kk r))) =
      (leafChain kk).chargedLfp (leafCharge kk) (leafShares kk r) := by
  have h := (isSolvedCharge_chargedLfp hr0 hr1).expectedCharge_add_harmonicPart
    (isShareProfile_leafShares (kk := kk) hr0 hr1).isClosedShareProfile
  have hex := isExactProfile hr0 hr1 hc0 hc
  rw [IsExactProfile, isExactAt_iff] at hex
  rwa [hex, add_zero] at h

/-- `ofReal r/(1 + kk·ofReal t) = ofReal (r/(1 + kk·t))` for `t ≥ 0`. -/
theorem ofReal_div_one_add_mul (kk : ℕ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal r / (1 + kk * ENNReal.ofReal t) = ENNReal.ofReal (r / (1 + kk * t)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- **A bracket for the solved charge at `R_0`** from a bracket at `R_1`: at a fixed point `x`, if
`L ≤ x(R_1) ≤ U`, then `1/(r/(1 + kk·L) + (1 − r)/2) ≤ x(R_0) ≤ 1/(r/(1 + kk·U) + (1 − r)/2)`. Here,
on the chain with leaves and `kk` references up, the charge is `leafCharge` and the profile is
`(r, 1 − r)` with `0 < r < 1`, and `0 ≤ L` and `0 ≤ U`. -/
theorem fixed_inl_zero_mem (hr0 : 0 < r) (hr1 : r < 1) {x : ℕ ⊕ ℕ → ℝ≥0∞}
    (hx : (leafChain kk).chargedPhiAtShares (leafCharge kk) (leafShares kk r) x = x) {L U : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hxL : ENNReal.ofReal L ≤ x (.inl 1))
    (hxU : x (.inl 1) ≤ ENNReal.ofReal U) :
    ENNReal.ofReal (1 / (r / (1 + kk * L) + (1 - r) / 2)) ≤ x (.inl 0) ∧
      x (.inl 0) ≤ ENNReal.ofReal (1 / (r / (1 + kk * U) + (1 - r) / 2)) := by
  have hinv := fixed_inv_inl hx 0
  rw [pow_zero, show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num)] at hinv
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < r / (1 + kk * t) + (1 - r) / 2 := fun t ht => by
    have : 0 ≤ r / (1 + kk * t) := by positivity
    linarith
  constructor
  · have h1 : (x (.inl 0))⁻¹ ≤ ENNReal.ofReal (r / (1 + kk * L) + (1 - r) / 2) := by
      rw [hinv, ENNReal.ofReal_add (by positivity) (by linarith), ← ofReal_div_one_add_mul kk r hL]
      gcongr
    have h2 := ENNReal.inv_le_inv.mpr h1
    rwa [inv_inv, ← ENNReal.ofReal_inv_of_pos (hpos L hL), ← one_div] at h2
  · have h1 : ENNReal.ofReal (r / (1 + kk * U) + (1 - r) / 2) ≤ (x (.inl 0))⁻¹ := by
      rw [hinv, ENNReal.ofReal_add (by positivity) (by linarith), ← ofReal_div_one_add_mul kk r hU]
      gcongr
    have h2 := ENNReal.inv_le_inv.mpr h1
    rwa [inv_inv, ← ENNReal.ofReal_inv_of_pos (hpos U hU), ← one_div] at h2

/-! ### The branching instance: `kk = 2`, `r = 1/3` -/

/-- **The branching chain** `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨T_n⟩`, `T_n → a`. -/
abbrev branchingChain : CountableSkeleton (ℕ ⊕ ℕ) := leafChain 2

/-- **The branching profile** `(1/3, 2/3)` at every `R_n`. -/
abbrev branchingShares : ∀ R, branchingChain.Production R → ℝ≥0∞ := leafShares 2 (1 / 3)

/-- **The branching solved charge**: the least fixed point. -/
abbrev branchingCharge : ℕ ⊕ ℕ → ℝ≥0∞ :=
  branchingChain.chargedLfp (leafCharge 2) branchingShares

theorem branching_isSolvedCharge :
    branchingChain.IsSolvedCharge (leafCharge 2) branchingShares branchingCharge :=
  isSolvedCharge_chargedLfp (by norm_num) (by norm_num)

/-- **The root-choice law of the branching profile has mean `2/3`** towards `R_{n+1}`, and as much
towards `T_n`, at every `R_n` of the branching chain. -/
theorem branching_meanMatrix_smul_inl (y : ℕ ⊕ ℕ → ℝ≥0∞) (n : ℕ) :
    (branchingChain.meanMatrix branchingShares • y) (.inl n) =
      ENNReal.ofReal (2 / 3) * y (.inl (n + 1)) + ENNReal.ofReal (2 / 3) * y (.inr n) := by
  rw [chainWithLeaves_meanMatrix_smul_inl, tsum_bool, tsum_bool]
  simp only [leafShares_inl, if_true, Bool.false_eq_true, if_false, Bool.toNat_true,
    Bool.toNat_false, Bool.not_true, Bool.not_false, mul_one, mul_zero, Nat.cast_zero, add_zero,
    zero_add, Nat.cast_one]
  congr 2
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · norm_num

/-- **The root-choice law of the branching profile finishes.** -/
theorem branching_isFinishing : branchingChain.IsFinishing branchingShares :=
  isFinishing_leafShares (c := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The branching profile is exact** (by the root-choice test). Here, on the branching chain, the
charge is `leafCharge`. -/
theorem branching_isExactProfile :
    branchingChain.IsExactProfile (leafCharge 2) branchingShares :=
  isExactProfile (c := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`Γ̄_sp = Γ̄^γ_{P_sp}`** on the branching chain. Here the charge `γ` is `leafCharge` and `sp`
is the branching profile. -/
theorem branching_expectedCharge_pricingOutput :
    branchingChain.expectedCharge (leafCharge 2)
        (branchingChain.pricingOutput (leafCharge 2) branchingShares branchingCharge) =
      branchingCharge :=
  expectedCharge_pricingOutput (c := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The branching solved charge grows at least like `4^n`**: `x(R_n) ≥ (23/16)·4^n`. -/
theorem branching_le_charge (n : ℕ) :
    ENNReal.ofReal (23 / 16) * 4 ^ n ≤ branchingCharge (.inl n) := by
  have h := le_fixed_inl (kk := 2) (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    branching_isSolvedCharge.fixed branching_isSolvedCharge.pos branching_isSolvedCharge.ne_top n
  norm_num at h
  exact h

/-- **The branching solved charge is at most `(3/2)(1 + 4^n)`.** -/
theorem branching_charge_le (n : ℕ) :
    branchingCharge (.inl n) ≤ ENNReal.ofReal (3 / 2) * (1 + 4 ^ n) := by
  have h := fixed_inl_le (kk := 2) (r := 1 / 3) branching_isSolvedCharge.fixed n
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num), mul_comm] at h
  norm_num at h
  exact h

/-- **The bracket `25/9 ≤ Γ̄_sp(R_0) ≤ 48/17`** on the branching chain. -/
theorem branching_charge_zero_mem :
    ENNReal.ofReal (25 / 9) ≤ branchingCharge (.inl 0) ∧
      branchingCharge (.inl 0) ≤ ENNReal.ofReal (48 / 17) := by
  have hL : ENNReal.ofReal (23 / 4) ≤ branchingCharge (.inl 1) := by
    have h := branching_le_charge 1
    rw [pow_one, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hU : branchingCharge (.inl 1) ≤ ENNReal.ofReal (15 / 2) := by
    have h := branching_charge_le 1
    rw [pow_one, show (1 : ℝ≥0∞) + 4 = ENNReal.ofReal 5 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at h
    norm_num at h
    exact h
  have h := fixed_inl_zero_mem (kk := 2) (r := 1 / 3) (by norm_num) (by norm_num)
    branching_isSolvedCharge.fixed (by norm_num) (by norm_num) hL hU
  norm_num at h
  exact h

/-- **The killing at `R_n` on the branching chain** (leaf charge `2`) **is between `(2/3)/(1 + 4^n)`
and `(16/23)·4^{−n}`.** -/
theorem branching_spineKilling_mem (n : ℕ) :
    ENNReal.ofReal (2 / 3) / (1 + 4 ^ n) ≤
        branchingChain.spineKilling (leafCharge 2) branchingShares branchingCharge (.inl n) ∧
      branchingChain.spineKilling (leafCharge 2) branchingShares branchingCharge (.inl n) ≤
        ENNReal.ofReal (16 / 23) * 4⁻¹ ^ n := by
  have h := spineKilling_inl_mem (kk := 2) (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    branching_isSolvedCharge n
  norm_num at h
  exact h

/-- **None of the sufficient conditions on the killing holds** on the branching chain:
the least killing is zero, the solved charge is unbounded, `Σ_n 1/x(R_n)` is finite, and
along `R_0, R_1, …` neither the floor products nor the terminal-share products tend to zero. -/
theorem branching_no_stop_condition :
    branchingChain.leastSpineKilling (leafCharge 2) branchingShares branchingCharge = 0 ∧
      ⨆ R, branchingCharge R = ⊤ ∧ ∑' n, (branchingCharge (.inl n))⁻¹ ≠ ⊤ ∧
      ¬ Tendsto (fun N => ∏ i ∈ range N,
        (1 - branchingChain.leastCharge (leafCharge 2) / branchingCharge (.inl i))) atTop (𝓝 0) ∧
      ¬ Tendsto (fun N => ∏ i ∈ range N,
        (1 - branchingChain.terminalShare branchingShares (.inl i))) atTop (𝓝 0) :=
  ⟨leastSpineKilling_eq_zero (by norm_num) (by norm_num) (by norm_num) branching_isSolvedCharge,
    iSup_eq_top (by norm_num) (by norm_num) (by norm_num) branching_isSolvedCharge,
    tsum_inv_ne_top (by norm_num) (by norm_num) (by norm_num) branching_isSolvedCharge,
    not_tendsto_prod_leastCharge_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      branching_isSolvedCharge,
    not_tendsto_prod_terminalShare (by norm_num)⟩

/-! ### The linear instance: `kk = 1`, `r = 1/2` -/

/-- **The linear chain** `R_n → ⟨R_{n+1}⟩ | ⟨T_n⟩`, `T_n → a`. -/
abbrev linearChain : CountableSkeleton (ℕ ⊕ ℕ) := leafChain 1

/-- **The linear profile** `(1/2, 1/2)` at every `R_n`. -/
abbrev linearShares : ∀ R, linearChain.Production R → ℝ≥0∞ := leafShares 1 (1 / 2)

/-- **The linear solved charge**: the least fixed point. -/
abbrev linearCharge : ℕ ⊕ ℕ → ℝ≥0∞ :=
  linearChain.chargedLfp (leafCharge 1) linearShares

theorem linear_isSolvedCharge :
    linearChain.IsSolvedCharge (leafCharge 1) linearShares linearCharge :=
  isSolvedCharge_chargedLfp (by norm_num) (by norm_num)

/-- **The linear chain is linear**: every production has at most one reference. -/
theorem linear_refsBoundedBy_one : linearChain.RefsBoundedBy 1 := by
  rintro (n | n) b
  · cases (b : Bool) <;> simp [refCount, Finsupp.degree_single]
  · simp [refCount]

/-- **The root-choice law of the linear profile finishes**: it leaves the line with probability
`1/2` at every step. -/
theorem linear_isFinishing : linearChain.IsFinishing linearShares :=
  isFinishing_leafShares (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The linear profile is exact** (by the root-choice test). Here, on the linear chain, the charge
is `leafCharge`. -/
theorem linear_isExactProfile : linearChain.IsExactProfile (leafCharge 1) linearShares :=
  isExactProfile (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`Γ̄_sp = Γ̄^γ_{P_sp}`** on the linear chain. Here the charge `γ` is `leafCharge` and `sp` is
the linear profile. -/
theorem linear_expectedCharge_pricingOutput :
    linearChain.expectedCharge (leafCharge 1)
        (linearChain.pricingOutput (leafCharge 1) linearShares linearCharge) = linearCharge :=
  expectedCharge_pricingOutput (c := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The linear solved charge grows at least like `4^n`**: `x(R_n) ≥ (7/4)·4^n`. -/
theorem linear_le_charge (n : ℕ) : ENNReal.ofReal (7 / 4) * 4 ^ n ≤ linearCharge (.inl n) := by
  have h := le_fixed_inl (kk := 1) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    linear_isSolvedCharge.fixed linear_isSolvedCharge.pos linear_isSolvedCharge.ne_top n
  norm_num at h
  exact h

/-- **The linear solved charge is at most `2(1 + 4^n)`.** -/
theorem linear_charge_le (n : ℕ) : linearCharge (.inl n) ≤ 2 * (1 + 4 ^ n) := by
  have h := fixed_inl_le (kk := 1) (r := 1 / 2) linear_isSolvedCharge.fixed n
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num), mul_comm] at h
  norm_num at h
  exact h

/-- **The bracket `16/5 ≤ Γ̄_sp(R_0) ≤ 44/13`** on the linear chain. -/
theorem linear_charge_zero_mem :
    ENNReal.ofReal (16 / 5) ≤ linearCharge (.inl 0) ∧
      linearCharge (.inl 0) ≤ ENNReal.ofReal (44 / 13) := by
  have hL : ENNReal.ofReal 7 ≤ linearCharge (.inl 1) := by
    have h := linear_le_charge 1
    rw [pow_one, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at h
    norm_num at h
    rw [show ENNReal.ofReal 7 = 7 by norm_num]
    exact h
  have hU : linearCharge (.inl 1) ≤ ENNReal.ofReal 10 := by
    have h := linear_charge_le 1
    rw [pow_one] at h
    exact h.trans (by norm_num)
  have h := fixed_inl_zero_mem (kk := 1) (r := 1 / 2) (by norm_num) (by norm_num)
    linear_isSolvedCharge.fixed (by norm_num) (by norm_num) hL hU
  norm_num at h
  exact h

/-- **The terminal-share condition fails on the linear chain while the test passes**: along
`R_0, R_1, …` the products `Π(1 − sp_term)` are one, yet the root-choice law finishes. -/
theorem linear_not_tendsto_prod_terminalShare :
    ¬ Tendsto (fun N => ∏ i ∈ range N,
      (1 - linearChain.terminalShare linearShares (.inl i))) atTop (𝓝 0) :=
  not_tendsto_prod_terminalShare (by norm_num)

/-- **None of the sufficient conditions on the killing holds** on the linear chain (for the
terminal-share products see `linear_not_tendsto_prod_terminalShare`). Here the charge is
`leafCharge`, the profile is the linear one, and the killing is read at the linear solved charge,
the least fixed point. -/
theorem linear_no_stop_condition :
    linearChain.leastSpineKilling (leafCharge 1) linearShares linearCharge = 0 ∧
      ⨆ R, linearCharge R = ⊤ ∧ ∑' n, (linearCharge (.inl n))⁻¹ ≠ ⊤ ∧
      ¬ Tendsto (fun N => ∏ i ∈ range N,
        (1 - linearChain.leastCharge (leafCharge 1) / linearCharge (.inl i))) atTop (𝓝 0) :=
  ⟨leastSpineKilling_eq_zero (by norm_num) (by norm_num) (by norm_num) linear_isSolvedCharge,
    iSup_eq_top (by norm_num) (by norm_num) (by norm_num) linear_isSolvedCharge,
    tsum_inv_ne_top (by norm_num) (by norm_num) (by norm_num) linear_isSolvedCharge,
    not_tendsto_prod_leastCharge_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linear_isSolvedCharge⟩

/-! ### The one-rule example meets the terminal-share condition -/

/-- **The one-rule example `R → a | ⟨R⟩⟨R⟩` at `(1/4, 3/4)` has terminal share `1/4`.** -/
theorem oneRule_terminalShare :
    ExactnessTestWitness.binarySkeleton.terminalShare ExactnessTestWitness.quarterShares () = 1 / 4
        := by
  have hterm : ∀ b : ExactnessTestWitness.binarySkeleton.Production (),
      ExactnessTestWitness.binarySkeleton.IsTerminal b ↔ b = false := by
    intro b
    cases b <;> simp [IsTerminal]
  rw [terminalShare]
  refine (tsum_subtype {b : ExactnessTestWitness.binarySkeleton.Production () |
    ExactnessTestWitness.binarySkeleton.IsTerminal b} (ExactnessTestWitness.quarterShares ())).trans
        ?_
  rw [ExactnessTestWitness.tsum_bool]
  simp [Set.indicator, hterm, ExactnessTestWitness.quarterShares]

/-- **The one-rule example `R → a | ⟨R⟩⟨R⟩` at `(1/4, 3/4)` meets the terminal-share condition**:
along its only chain of references the products `Π_{i<n}(1 − sp_term) = (3/4)^n` tend to zero, while
its root-choice law survives (`ExactnessTestWitness.not_isFinishing`): on a branching skeleton the
terminal-share condition does not give the root-choice test. -/
theorem oneRule_tendsto_prod_terminalShare :
    Tendsto (fun n => ∏ _i ∈ range n, (1 - ExactnessTestWitness.binarySkeleton.terminalShare
      ExactnessTestWitness.quarterShares ())) atTop (𝓝 0) := by
  simp only [prod_const, card_range, oneRule_terminalShare]
  refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)

end LeafChainWitness

end CountableSkeleton

end PricedGrammars

end
