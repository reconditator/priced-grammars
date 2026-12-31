/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Countable.EnumeratedOfComputablePresentation
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableLowerSemicomputableValueWitness

/-!
# Witness: under a charge floor every positive computable real is the value of a solved charge

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, a level with parameter `μ ∈ [9/64, 15/64]` at the
scale `κ > 0` carries the stop share `1 − 1/(2(1−μ)²)`, the pass share `1/(2(1−μ)²)`, the stop
charge `κ·(1 − 1/(2(1−μ)²))(1−μ)/μ` and the pass charge `κ(1/2 − μ)/(1 − μ)`; every charge is at
least `κ/4`, so the chain has a charge floor, and the shares are a share profile. In the
coordinate `t = κ/(y + κ)` the pricing step of every such level is the affine map
`t ↦ t/2 + μ` (all levels fix the point `y = −κ`). So a value `y_0 = κ(1/τ − 1)` is solved by
choosing the parameters as the binary digits of `τ`: from rational approximations `r n` of `τ`
within `2^{-(n+5)}`, with `r 0 = 3/8`, the parameter `μ n = 2^n·r(n+1) + 3/16 − 2^n·r n` and the
coordinate `t n = 2^n(τ − r n) + 3/8` stay in their windows and `t n = t(n+1)/2 + μ n`. The
values `κ(1/t n − 1)` are then a solved charge, and under the floor it is the only one, hence the
least fixed point. The data are rational and computed from codes of the approximations.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputableValueWitness`.

* `levelPassShare`, `levelStopShare`, `levelStopCharge`, `levelPassCharge` — the shares and
  charges of a level, as real functions of its parameter and the scale.
* `oneSubCode`, `levelPassShareCode`, `levelStopShareCode`, `levelStopChargeCode`,
  `levelPassChargeCode`, `levelCode` — the same data on fraction codes.
* `levelChainCharge`, `levelChainShares` — the charge and the shares of the chain built from codes.

## Main results

* `passStopStep_level` — the pricing step of a level is affine in the coordinate `κ/(y + κ)`.
* `isSolvedCharge_of_levels` — a chain of levels with parameters in `[9/64, 15/64]` and a
  coordinate sequence in `[11/32, 13/32]` obeying `t n = t(n+1)/2 + μ n` is solved by
  `n ↦ κ(1/t n − 1)`.
* `levelChainCharge_spec` — the rational data builder: from a code of a scale `κ > 0` and codes of
  approximations `r` of `τ` within `2^{-(n+5)}` with `r 0 = 3/8`, computable in a parameter, the
  charge and the shares are computable rows of the presented chain, the charge has the floor
  `κ/4`, the shares are a share profile, and the least fixed point is a solved charge with value
  `κ(1/τ − 1)` at `R_0`.
* `exists_chargedLfp_eq_of_isComputable` — every computable `x` with `0 < x < ∞` is the value at
  `R_0` of the least fixed point, a solved charge, of the presented pass/stop chain at a charge
  with a floor given by a code and a share profile, both computable rows.
* `isComputable_iff_exists_chargedLfp_eq` — for `0 < x < ∞`: `x` is computable iff it is the
  value at a rule of the least fixed point, a solved charge, of a computably presented productive
  skeleton at a charge with a floor and a share profile that are computable rows. The upper bound
  is `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp`.
* `isComputable_iff_exists_enumerated_chargedLfp_eq` — for `0 < x < ∞`: `x` is computable iff it
  is the value at a rule of the least fixed point, a solved charge, of an enumerated presentation
  at computable rows, with the floor given as a code and the share scale at most one and upper
  semicomputable. The upper bound is
  `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp`.

## Modeling decisions

* **The coordinate.** Every level fixes the point `y = −κ` of its pricing step and has multiplier
  `1/2` at its positive fixed point; this pins the level to the one parameter `μ`, and in the
  coordinate `κ/(y + κ)` the step is `t ↦ t/2 + μ`. The parameter window `[9/64, 15/64]` keeps both
  shares positive and both charges at least `κ/4`.
* **The scale.** The values reached at scale one lie in `[1, 3]`; the scale `κ` is a rational near
  `3x/5`, chosen so that `κ/(x + κ)` is within `1/32` of `3/8`, and the pricing is homogeneous of
  degree one in the charge. The single-value statements choose `κ` without a computation, as
  `ENNReal.IsComputable` is read on the constant family at `x` over `Unit`.
* **Real numbers for the algebra, codes for the computation.** The level data are defined on
  reals, where the step identity is a field computation, and on fraction codes, where they are
  computable; `ofFracCode_levelCodes` and `ofFracCode_levelCode` show that the codes name the reals.
* **The solved charge.** The values `κ(1/t n − 1)` are shown to be a solved charge directly; that
  it is the least fixed point is `CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`.

## Scope

* The attaining grammars are witness grammars: pass/stop chains with one reference in the pass
  production.
* The floor is needed for the upper bound: without it the values are the positive lower
  semicomputable reals
  (`LowerSemicomputableValueWitness.isLowerSemicomputable_iff_exists_chargedLfp_eq`).
* The builder is uniform in a parameter only given the codes of the scale and the approximations
  computable in it; no uniform choice of the scale from a name of `x` is stated.

## Tags

countable skeleton, pass/stop chain, solved charge, computable real, charge floor, computable
presentation, enumerated presentation, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputableValueWitness

open ComputablePresentationWitness LowerSemicomputableValueWitness

/-! ### One level of the chain in real numbers -/

/-- **The pass share of a level with parameter `μ`**: `1/(2(1 − μ)²)` (`0` at `μ = 1`). -/
def levelPassShare (μ : ℝ) : ℝ := (2 * (1 - μ) ^ 2)⁻¹

/-- **The stop share of a level with parameter `μ`**: `1 − 1/(2(1 − μ)²)` (`1` at `μ = 1`). -/
def levelStopShare (μ : ℝ) : ℝ := 1 - levelPassShare μ

/-- **The stop charge of a level** with parameter `μ` at the scale `κ`: `κ · s(μ)(1 − μ)/μ`, `s(μ)`
the stop share (the charge is `0` at `μ = 0`). -/
def levelStopCharge (κ μ : ℝ) : ℝ := κ * (levelStopShare μ * (1 - μ) / μ)

/-- **The pass charge of a level** with parameter `μ` at the scale `κ`: `κ · (1/2 − μ)/(1 − μ)` (`0`
at `μ = 1`). -/
def levelPassCharge (κ μ : ℝ) : ℝ := κ * ((1 - μ - 2⁻¹) / (1 - μ))

section Level

variable {κ μ : ℝ}

/-- The pass share of a level with `μ ≤ 15/64` is positive. -/
theorem levelPassShare_pos (h2 : μ ≤ 15 / 64) : 0 < levelPassShare μ := by
  unfold levelPassShare
  have : 0 < 1 - μ := by linarith
  positivity

/-- The pass share of a level with `μ ≤ 15/64` is below one. -/
theorem levelPassShare_lt_one (h2 : μ ≤ 15 / 64) : levelPassShare μ < 1 := by
  unfold levelPassShare
  have h : 1 < 2 * (1 - μ) ^ 2 := by nlinarith
  exact inv_lt_one_of_one_lt₀ h

/-- The stop share of a level with `μ ≤ 15/64` is positive. -/
theorem levelStopShare_pos (h2 : μ ≤ 15 / 64) : 0 < levelStopShare μ := by
  unfold levelStopShare
  linarith [levelPassShare_lt_one h2]

/-- The stop charge of a level with `9/64 ≤ μ ≤ 15/64` is at least `κ/4`, at a scale `κ > 0`. -/
theorem quarter_le_levelStopCharge (hκ : 0 < κ) (h1 : 9 / 64 ≤ μ) (h2 : μ ≤ 15 / 64) :
    κ / 4 ≤ levelStopCharge κ μ := by
  unfold levelStopCharge levelStopShare levelPassShare
  have hw : 0 < 1 - μ := by linarith
  have hμ : 0 < μ := by linarith
  have key : 1 / 4 ≤ (1 - (2 * (1 - μ) ^ 2)⁻¹) * (1 - μ) / μ := by
    have hq : 0 < 2 * (1 - μ) ^ 2 := by positivity
    have h' : 1 - (2 * (1 - μ) ^ 2)⁻¹ = (2 * (1 - μ) ^ 2 - 1) / (2 * (1 - μ) ^ 2) := by
      field_simp
    rw [le_div_iff₀ hμ, h', div_mul_eq_mul_div _ (2 * (1 - μ) ^ 2), le_div_iff₀ hq]
    nlinarith
  nlinarith

/-- The pass charge of a level with `μ ≤ 15/64` is at least `κ/4`, at a scale `κ > 0`. -/
theorem quarter_le_levelPassCharge (hκ : 0 < κ) (h2 : μ ≤ 15 / 64) :
    κ / 4 ≤ levelPassCharge κ μ := by
  unfold levelPassCharge
  have hw : 0 < 1 - μ := by linarith
  have key : 1 / 4 ≤ (1 - μ - 2⁻¹) / (1 - μ) := by
    rw [le_div_iff₀ hw]
    linarith
  nlinarith

/-- **The step of a level is an affine map in the coordinate `t = κ/(y + κ)`**: the pricing step of
the level with parameter `μ` at the scale `κ` sends the value `κ(1/t − 1)` to the value `κ(1/(t/2 +
μ) − 1)`, for `κ > 0`, `9/64 ≤ μ ≤ 15/64` and `0 < t ≤ 1`. -/
theorem passStopStep_level (hκ : 0 < κ) (h1 : 9 / 64 ≤ μ) (h2 : μ ≤ 15 / 64) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    passStopStep (levelStopShare μ / levelStopCharge κ μ) (levelPassShare μ)
        (levelPassCharge κ μ) 1 (κ * (t⁻¹ - 1)) = κ * ((t / 2 + μ)⁻¹ - 1) := by
  have hs := levelStopShare_pos h2
  have hw : 0 < 1 - μ := by linarith
  have hμ : 0 < μ := by linarith
  have hA : levelStopShare μ / levelStopCharge κ μ = μ / (κ * (1 - μ)) := by
    unfold levelStopCharge
    field_simp
  have hD : 0 < 1 - μ - t / 2 := by linarith
  have hu : 0 < t / 2 + μ := by linarith
  have hC : levelPassCharge κ μ + 1 * (κ * (t⁻¹ - 1)) = κ * (1 - μ - t / 2) / ((1 - μ) * t) := by
    unfold levelPassCharge
    field_simp
    ring
  have hL : μ / (κ * (1 - μ)) + levelPassShare μ / (κ * (1 - μ - t / 2) / ((1 - μ) * t)) =
      (2 * μ * (1 - μ - t / 2) + t) / (2 * κ * (1 - μ) * (1 - μ - t / 2)) := by
    have hD3 : (1 - μ) * 2 - t ≠ 0 := by linarith
    unfold levelPassShare
    field_simp
  have hR : κ * ((t / 2 + μ)⁻¹ - 1) = κ * (1 - μ - t / 2) / (t / 2 + μ) := by
    field_simp
    ring
  have hN : 0 < 2 * μ * (1 - μ - t / 2) + t := by positivity
  rw [hA, passStopStep, hC, hL, inv_div, hR, div_eq_div_iff (by positivity) hu.ne']
  ring

end Level

/-! ### The chain of levels -/

section Chain

variable {κ : ℝ} {μ t : ℕ → ℝ} {γ : ∀ n, passStop.Production n → ℝ≥0}
  {m : ∀ n, passStop.Production n → ℝ≥0∞}

/-- **A chain of levels is solved by the values read from the affine coordinate.** On the
pass/stop chain, let level `n` carry the stop and pass charges and shares of the parameter `μ n`
at the scale `κ > 0`, with `9/64 ≤ μ n ≤ 15/64`, and let `t` satisfy `t n = t (n+1)/2 + μ n`
with `11/32 ≤ t n ≤ 13/32`. Then `n ↦ κ(1/t n − 1)` is a solved charge. -/
theorem isSolvedCharge_of_levels (hκ : 0 < κ) (hμ : ∀ n, 9 / 64 ≤ μ n ∧ μ n ≤ 15 / 64)
    (ht : ∀ n, 11 / 32 ≤ t n ∧ t n ≤ 13 / 32) (hrec : ∀ n, t n = t (n + 1) / 2 + μ n)
    (hγs : ∀ n, (γ n false : ℝ) = levelStopCharge κ (μ n))
    (hγp : ∀ n, (γ n true : ℝ) = levelPassCharge κ (μ n))
    (hms : ∀ n, m n false = .ofReal (levelStopShare (μ n)))
    (hmp : ∀ n, m n true = .ofReal (levelPassShare (μ n))) :
    passStop.IsSolvedCharge γ m fun n ↦ .ofReal (κ * ((t n)⁻¹ - 1)) := by
  have hpos : ∀ n, 0 < κ * ((t n)⁻¹ - 1) := fun n ↦ by
    have : 1 < (t n)⁻¹ := one_lt_inv₀ (by linarith [ht n]) |>.mpr (by linarith [ht n])
    nlinarith
  have hγ : ∀ n b, 0 < γ n b := fun n b ↦ by
    rw [← NNReal.coe_pos]
    cases b
    · rw [hγs]; linarith [quarter_le_levelStopCharge hκ (hμ n).1 (hμ n).2]
    · rw [hγp]; linarith [quarter_le_levelPassCharge hκ (μ := μ n) (hμ n).2]
  have hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤ := fun n b ↦ by
    cases b
    · rw [hms]; exact ⟨ENNReal.ofReal_pos.mpr (levelStopShare_pos (hμ n).2), ENNReal.ofReal_ne_top⟩
    · rw [hmp]; exact ⟨ENNReal.ofReal_pos.mpr (levelPassShare_pos (hμ n).2), ENNReal.ofReal_ne_top⟩
  refine (chain_isSolvedCharge_iff γ m _).mpr ⟨fun n ↦ ENNReal.ofReal_pos.mpr (hpos n),
    fun n ↦ ENNReal.ofReal_ne_top, fun n ↦ ?_⟩
  rw [chainPricingStep_passStop_ofReal (fun _ ↦ rfl) hγ hm n (hpos (n + 1)).le, hms, hmp,
    ENNReal.toReal_ofReal (levelStopShare_pos (hμ n).2).le,
    ENNReal.toReal_ofReal (levelPassShare_pos (hμ n).2).le, hγs, hγp]
  simp only [Bool.toNat_true, Nat.cast_one]
  rw [passStopStep_level hκ (hμ n).1 (hμ n).2 (by linarith [ht (n + 1)])
    (by linarith [ht (n + 1)]), ← hrec]

end Chain

/-! ### The levels read from a sequence of approximations -/

/-- **Approximations within `2^{-(n+5)}` give admissible levels**: if `|r n − τ| ≤ (1/2)^(n+5)` for
every `n`, then the parameter `μ n = 2^n·r(n+1) + 3/16 − 2^n·r n` lies in `[9/64, 15/64]` and the
coordinate `t n = 2^n(τ − r n) + 3/8` lies in `[11/32, 13/32]`. -/
theorem level_bounds {r : ℕ → ℝ} {τ : ℝ} (h : ∀ n, |r n - τ| ≤ (1 / 2) ^ (n + 5)) (n : ℕ) :
    (9 / 64 ≤ 2 ^ n * r (n + 1) + 3 / 16 - 2 ^ n * r n ∧
      2 ^ n * r (n + 1) + 3 / 16 - 2 ^ n * r n ≤ 15 / 64) ∧
    11 / 32 ≤ 2 ^ n * (τ - r n) + 3 / 8 ∧ 2 ^ n * (τ - r n) + 3 / 8 ≤ 13 / 32 := by
  have e : ∀ k, |(2 : ℝ) ^ k * (r k - τ)| ≤ 1 / 32 := fun k ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ k * |r k - τ| ≤ 2 ^ k * (1 / 2) ^ (k + 5) :=
          mul_le_mul_of_nonneg_left (h k) (by positivity)
      _ = 1 / 32 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have e0 := abs_le.mp (e n)
  have e1 := abs_le.mp (e (n + 1))
  rw [pow_succ] at e1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [e0.1, e0.2, e1.1, e1.2]

/-! ### Codes -/

/-- **The code of `1 − c`**, truncated at zero. -/
def oneSubCode (c : FracCode) : FracCode := FracCode.sub (FracCode.ofNat 1) c

/-- **The code of the pass share** of a level, from the code of its parameter. -/
def levelPassShareCode (mc : FracCode) : FracCode :=
  FracCode.inv (FracCode.mul (FracCode.ofNat 2) (FracCode.mul (oneSubCode mc) (oneSubCode mc)))

/-- **The code of the stop share** of a level, from the code of its parameter. -/
def levelStopShareCode (mc : FracCode) : FracCode := oneSubCode (levelPassShareCode mc)

/-- **The code of the stop charge** of a level, from the codes of the scale and the parameter. -/
def levelStopChargeCode (kc mc : FracCode) : FracCode :=
  FracCode.mul kc (FracCode.div (FracCode.mul (levelStopShareCode mc) (oneSubCode mc)) mc)

/-- **The code of the pass charge** of a level, from the codes of the scale and the parameter. -/
def levelPassChargeCode (kc mc : FracCode) : FracCode :=
  FracCode.mul kc (FracCode.div (FracCode.sub (oneSubCode mc) (some (1, 1))) (oneSubCode mc))

/-- **The code of the parameter of level `n`**, `2^n·r(n+1) + 3/16 − 2^n·r n`, from the codes `rc`
of the approximations `r`. -/
def levelCode (rc : ℕ → FracCode) (n : ℕ) : FracCode :=
  FracCode.sub
    (FracCode.add (FracCode.mul (FracCode.pow (FracCode.ofNat 2) n) (rc (n + 1))) (some (3, 15)))
    (FracCode.mul (FracCode.pow (FracCode.ofNat 2) n) (rc n))

/-- **The charge of the chain built from codes**: at level `n` the stop and pass charges of the
level whose parameter has the code `levelCode rc n`, at the scale with code `kc`. -/
def levelChainCharge (kc : FracCode) (rc : ℕ → FracCode) : ∀ n, passStop.Production n → ℝ≥0 :=
  fun n b ↦ (ENNReal.ofFracCode (cond b (levelPassChargeCode kc (levelCode rc n))
    (levelStopChargeCode kc (levelCode rc n)))).toNNReal

/-- **The shares of the chain built from codes**: at level `n` the stop and pass shares of the
level whose parameter has the code `levelCode rc n`. -/
def levelChainShares (rc : ℕ → FracCode) : ∀ n, passStop.Production n → ℝ≥0∞ :=
  fun n b ↦ ENNReal.ofFracCode
    (cond b (levelPassShareCode (levelCode rc n)) (levelStopShareCode (levelCode rc n)))

section Names

open ENNReal

variable {mc kc : FracCode} {μ κ : ℝ}

/-- The code of `1 − c` names `1 − μ` where `c` names `μ ≥ 0`. -/
theorem ofFracCode_oneSubCode (hm : ofFracCode mc = .ofReal μ) (h0 : 0 ≤ μ) :
    ofFracCode (oneSubCode mc) = .ofReal (1 - μ) := by
  have := ofFracCode_sub_eq_ofReal (ofFracCode_ofNat_eq_ofReal 1) hm h0
  rwa [Nat.cast_one] at this

/-- **The level codes name the level data**: where `mc` names a parameter `μ ∈ [9/64, 15/64]` and
`kc` a scale `κ > 0`, the four codes name the stop and pass shares and charges. -/
theorem ofFracCode_levelCodes (hk : ofFracCode kc = .ofReal κ) (hκ : 0 < κ)
    (hm : ofFracCode mc = .ofReal μ) (h1 : 9 / 64 ≤ μ) (h2 : μ ≤ 15 / 64) :
    ofFracCode (levelStopShareCode mc) = .ofReal (levelStopShare μ) ∧
      ofFracCode (levelPassShareCode mc) = .ofReal (levelPassShare μ) ∧
      ofFracCode (levelStopChargeCode kc mc) = .ofReal (levelStopCharge κ μ) ∧
      ofFracCode (levelPassChargeCode kc mc) = .ofReal (levelPassCharge κ μ) := by
  have hw : 0 < 1 - μ := by linarith
  have h1m := ofFracCode_oneSubCode hm (by linarith)
  have hp : ofFracCode (levelPassShareCode mc) = .ofReal (levelPassShare μ) := by
    rw [levelPassShareCode, ofFracCode_inv, ofFracCode_mul_eq_ofReal (ofFracCode_ofNat_eq_ofReal 2)
      (ofFracCode_mul_eq_ofReal h1m h1m hw.le) (by positivity), levelPassShare, sq,
      ENNReal.ofReal_inv_of_pos (by positivity), Nat.cast_ofNat]
  have hs : ofFracCode (levelStopShareCode mc) = .ofReal (levelStopShare μ) :=
    ofFracCode_oneSubCode hp (levelPassShare_pos h2).le
  have hhalf : ofFracCode (some (1, 1)) = .ofReal 2⁻¹ := by
    rw [ofFracCode_some, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  refine ⟨hs, hp, ?_, ?_⟩
  · rw [levelStopChargeCode, ofFracCode_mul_eq_ofReal hk (ofFracCode_div_eq_ofReal
      (ofFracCode_mul_eq_ofReal hs h1m (levelStopShare_pos h2).le) hm (by linarith)) hκ.le,
      levelStopCharge]
  · rw [levelPassChargeCode, ofFracCode_mul_eq_ofReal hk (ofFracCode_div_eq_ofReal
      (ofFracCode_sub_eq_ofReal h1m hhalf (by norm_num)) h1m hw) hκ.le, levelPassCharge]

/-- The code of `2^n` names `2^n`. -/
theorem ofFracCode_pow_two (n : ℕ) :
    ofFracCode (FracCode.pow (FracCode.ofNat 2) n) = .ofReal (2 ^ n) := by
  rw [ofFracCode_pow, ofFracCode_ofNat, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- **The code of the parameter of a level names it**, where the codes `rc` name nonnegative
reals `r`. -/
theorem ofFracCode_levelCode {rc : ℕ → FracCode} {r : ℕ → ℝ}
    (hr : ∀ n, ofFracCode (rc n) = .ofReal (r n)) (hr0 : ∀ n, 0 ≤ r n) (n : ℕ) :
    ofFracCode (levelCode rc n) = .ofReal (2 ^ n * r (n + 1) + 3 / 16 - 2 ^ n * r n) := by
  have h316 : ofFracCode (some (3, 15)) = .ofReal (3 / 16) := by
    rw [ofFracCode_some, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact ofFracCode_sub_eq_ofReal (ofFracCode_add_eq_ofReal
    (ofFracCode_mul_eq_ofReal (ofFracCode_pow_two n) (hr (n + 1)) (by positivity)) h316
    (mul_nonneg (by positivity) (hr0 _)) (by norm_num))
    (ofFracCode_mul_eq_ofReal (ofFracCode_pow_two n) (hr n) (by positivity))
    (mul_nonneg (by positivity) (hr0 _))

end Names

/-! ### Computability of the codes -/

/-- The code of `1 − c` is primitive recursive in `c`. -/
theorem primrec_oneSubCode : Primrec oneSubCode :=
  FracCode.primrec₂_sub.comp (Primrec.const _) Primrec.id

/-- The code of the pass share is primitive recursive in the parameter's code. -/
theorem primrec_levelPassShareCode : Primrec levelPassShareCode :=
  FracCode.primrec_inv.comp (FracCode.primrec₂_mul.comp (Primrec.const _)
    (FracCode.primrec₂_mul.comp primrec_oneSubCode primrec_oneSubCode))

/-- The code of the stop share is primitive recursive in the parameter's code. -/
theorem primrec_levelStopShareCode : Primrec levelStopShareCode :=
  primrec_oneSubCode.comp primrec_levelPassShareCode

/-- The code of the stop charge is primitive recursive in the codes of scale and parameter. -/
theorem primrec₂_levelStopChargeCode : Primrec₂ levelStopChargeCode :=
  FracCode.primrec₂_mul.comp Primrec.fst (FracCode.primrec₂_div.comp
    (FracCode.primrec₂_mul.comp (primrec_levelStopShareCode.comp Primrec.snd)
      (primrec_oneSubCode.comp Primrec.snd)) Primrec.snd)

/-- The code of the pass charge is primitive recursive in the codes of scale and parameter. -/
theorem primrec₂_levelPassChargeCode : Primrec₂ levelPassChargeCode :=
  FracCode.primrec₂_mul.comp Primrec.fst (FracCode.primrec₂_div.comp
    (FracCode.primrec₂_sub.comp (primrec_oneSubCode.comp Primrec.snd) (Primrec.const _))
    (primrec_oneSubCode.comp Primrec.snd))

/-- The code of the parameter of level `n` is computable in a parameter and `n`, for codes of the
approximations computable in both. -/
theorem computable₂_levelCode {α : Type*} [Primcodable α] {rc : α → ℕ → FracCode}
    (hrc : Computable₂ rc) : Computable₂ fun a n ↦ levelCode (rc a) n := by
  have hpow : Computable fun x : α × ℕ ↦ FracCode.pow (FracCode.ofNat 2) x.2 :=
    FracCode.primrec₂_pow.to_comp.comp (Computable.const _) Computable.snd
  exact (FracCode.primrec₂_sub.to_comp.comp (FracCode.primrec₂_add.to_comp.comp
    (FracCode.primrec₂_mul.to_comp.comp hpow
      (hrc.comp Computable.fst (Computable.succ.comp Computable.snd))) (Computable.const _))
    (FracCode.primrec₂_mul.to_comp.comp hpow (hrc.comp Computable.fst Computable.snd))).to₂

/-! ### The builder -/

/-- **The rational data builder under a charge floor.** Over a coded parameter `a`, let `kc a`
name a scale `κ a > 0` and `rc a n` name reals `r a n` with `r a 0 = 3/8` and
`|r a n − τ a| ≤ (1/2)^(n+5)`, the codes computable. On the pass/stop chain the charge
`levelChainCharge (kc a) (rc a)` and the shares `levelChainShares (rc a)` are computable rows of the
presented chain; the charge lies above `κ a/4` at every production, the shares are a share
profile, the least fixed point is a solved charge, and its value at `R_0` is `κ a(1/τ a − 1)`. -/
theorem levelChainCharge_spec {α : Type*} [Primcodable α] {kc : α → FracCode}
    {rc : α → ℕ → FracCode} (hkc : Computable kc) (hrc : Computable₂ rc) {κ τ : α → ℝ}
    {r : α → ℕ → ℝ} (hκ : ∀ a, 0 < κ a) (hk : ∀ a, ENNReal.ofFracCode (kc a) = .ofReal (κ a))
    (hr : ∀ a n, ENNReal.ofFracCode (rc a n) = .ofReal (r a n)) (hr0 : ∀ a, r a 0 = 3 / 8)
    (hrτ : ∀ a n, |r a n - τ a| ≤ (1 / 2) ^ (n + 5)) :
    (passStopComputablePresentation α).IsComputableRow
        (fun a n b ↦ (levelChainCharge (kc a) (rc a) n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation α).IsComputableRow (fun a ↦ levelChainShares (rc a)) ∧
      ∀ a, (∀ n b, ENNReal.ofReal (κ a / 4) ≤ levelChainCharge (kc a) (rc a) n b) ∧
        passStop.HasChargeFloor (levelChainCharge (kc a) (rc a)) ∧
        passStop.IsShareProfile (levelChainShares (rc a)) ∧
        passStop.IsSolvedCharge (levelChainCharge (kc a) (rc a)) (levelChainShares (rc a))
          (passStop.chargedLfp (levelChainCharge (kc a) (rc a)) (levelChainShares (rc a))) ∧
        passStop.chargedLfp (levelChainCharge (kc a) (rc a)) (levelChainShares (rc a)) 0 =
          .ofReal (κ a * ((τ a)⁻¹ - 1)) := by
  have hL := computable₂_levelCode hrc
  have hLq : Computable fun x : α × ℕ × ℕ ↦ levelCode (rc x.1) x.2.1 :=
    hL.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hcond : Computable fun x : α × ℕ × ℕ ↦ decide (x.2.2 = 0) :=
    Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0)
  -- the reals of each parameter
  have hτ0 : ∀ a, |3 / 8 - τ a| ≤ 1 / 32 := fun a ↦ by
    have := hrτ a 0; rw [hr0] at this; norm_num at this ⊢; exact this
  have hrpos : ∀ a n, 0 ≤ r a n := fun a n ↦ by
    have h1 := abs_le.mp (hrτ a n)
    have h2 := abs_le.mp (hτ0 a)
    have h3 : ((1 : ℝ) / 2) ^ (n + 5) ≤ 1 / 32 := by
      calc ((1 : ℝ) / 2) ^ (n + 5) ≤ (1 / 2) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 32 := by norm_num
    linarith [h1.1, h2.2]
  have hlev : ∀ a n, ENNReal.ofFracCode (levelCode (rc a) n) =
      .ofReal (2 ^ n * r a (n + 1) + 3 / 16 - 2 ^ n * r a n) :=
    fun a n ↦ ofFracCode_levelCode (hr a) (hrpos a) n
  have hnames := fun a n ↦ ofFracCode_levelCodes (hk a) (hκ a) (hlev a n)
    (level_bounds (hrτ a) n).1.1 (level_bounds (hrτ a) n).1.2
  refine ⟨⟨fun a q ↦ cond (decide (q.2 = 0)) (levelStopChargeCode (kc a) (levelCode (rc a) q.1))
      (levelPassChargeCode (kc a) (levelCode (rc a) q.1)), ?_, fun a n b ↦ ?_⟩,
    ⟨fun a q ↦ cond (decide (q.2 = 0)) (levelStopShareCode (levelCode (rc a) q.1))
      (levelPassShareCode (levelCode (rc a) q.1)), ?_, fun a n b ↦ ?_⟩, fun a ↦ ?_⟩
  · exact (Computable.cond hcond
      (primrec₂_levelStopChargeCode.to_comp.comp (hkc.comp Computable.fst) hLq)
      (primrec₂_levelPassChargeCode.to_comp.comp (hkc.comp Computable.fst) hLq)).to₂
  · obtain ⟨-, -, hsc, hpc⟩ := hnames a n
    cases b
    · change ((ENNReal.ofFracCode (levelStopChargeCode (kc a) (levelCode (rc a) n))).toNNReal :
        ℝ≥0∞) = ENNReal.ofFracCode (levelStopChargeCode (kc a) (levelCode (rc a) n))
      rw [ENNReal.coe_toNNReal (by rw [hsc]; exact ENNReal.ofReal_ne_top)]
    · change ((ENNReal.ofFracCode (levelPassChargeCode (kc a) (levelCode (rc a) n))).toNNReal :
        ℝ≥0∞) = ENNReal.ofFracCode (levelPassChargeCode (kc a) (levelCode (rc a) n))
      rw [ENNReal.coe_toNNReal (by rw [hpc]; exact ENNReal.ofReal_ne_top)]
  · exact (Computable.cond hcond (primrec_levelStopShareCode.to_comp.comp hLq)
      (primrec_levelPassShareCode.to_comp.comp hLq)).to₂
  · cases b <;> rfl
  -- one parameter
  set μ : ℕ → ℝ := fun n ↦ 2 ^ n * r a (n + 1) + 3 / 16 - 2 ^ n * r a n with hμdef
  set t : ℕ → ℝ := fun n ↦ 2 ^ n * (τ a - r a n) + 3 / 8 with htdef
  have hμ : ∀ n, 9 / 64 ≤ μ n ∧ μ n ≤ 15 / 64 := fun n ↦ (level_bounds (hrτ a) n).1
  have ht : ∀ n, 11 / 32 ≤ t n ∧ t n ≤ 13 / 32 := fun n ↦ (level_bounds (hrτ a) n).2
  have hrec : ∀ n, t n = t (n + 1) / 2 + μ n := fun n ↦ by
    simp only [htdef, hμdef, pow_succ]; ring
  have hN : ∀ n, ENNReal.ofFracCode (levelStopShareCode (levelCode (rc a) n)) =
        .ofReal (levelStopShare (μ n)) ∧
      ENNReal.ofFracCode (levelPassShareCode (levelCode (rc a) n)) =
        .ofReal (levelPassShare (μ n)) ∧
      ENNReal.ofFracCode (levelStopChargeCode (kc a) (levelCode (rc a) n)) =
        .ofReal (levelStopCharge (κ a) (μ n)) ∧
      ENNReal.ofFracCode (levelPassChargeCode (kc a) (levelCode (rc a) n)) =
        .ofReal (levelPassCharge (κ a) (μ n)) := fun n ↦ hnames a n
  have hγ : ∀ n b, (levelChainCharge (kc a) (rc a) n b : ℝ) =
      cond b (levelPassCharge (κ a) (μ n)) (levelStopCharge (κ a) (μ n)) := fun n b ↦ by
    obtain ⟨-, -, hsc, hpc⟩ := hN n
    have h4 : 0 ≤ κ a / 4 := by linarith [hκ a]
    cases b
    · change (ENNReal.ofFracCode (levelStopChargeCode (kc a) (levelCode (rc a) n))).toReal = _
      rw [hsc, ENNReal.toReal_ofReal
        (h4.trans (quarter_le_levelStopCharge (hκ a) (hμ n).1 (hμ n).2))]
      rfl
    · change (ENNReal.ofFracCode (levelPassChargeCode (kc a) (levelCode (rc a) n))).toReal = _
      rw [hpc, ENNReal.toReal_ofReal (h4.trans (quarter_le_levelPassCharge (hκ a) (hμ n).2))]
      rfl
  have hfl : ∀ n b, κ a / 4 ≤ (levelChainCharge (kc a) (rc a) n b : ℝ) := fun n b ↦ by
    rw [hγ]
    cases b
    · exact quarter_le_levelStopCharge (hκ a) (hμ n).1 (hμ n).2
    · exact quarter_le_levelPassCharge (hκ a) (hμ n).2
  have hms : ∀ n, levelChainShares (rc a) n false = .ofReal (levelStopShare (μ n)) :=
    fun n ↦ (hN n).1
  have hmp : ∀ n, levelChainShares (rc a) n true = .ofReal (levelPassShare (μ n)) :=
    fun n ↦ (hN n).2.1
  have hfl' : ∀ n b, ENNReal.ofReal (κ a / 4) ≤ levelChainCharge (kc a) (rc a) n b := fun n b ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hfl n b)
  have hfloor : passStop.HasChargeFloor (levelChainCharge (kc a) (rc a)) :=
    ⟨(κ a / 4).toNNReal, Real.toNNReal_pos.mpr (by linarith [hκ a]), fun n b ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hκ a])]
      exact hfl n b⟩
  have hprof : passStop.IsShareProfile (levelChainShares (rc a)) := by
    refine ⟨fun n b ↦ ?_, fun n ↦ ?_⟩
    · cases b
      · rw [hms]; exact ⟨ENNReal.ofReal_pos.mpr (levelStopShare_pos (hμ n).2),
          ENNReal.ofReal_ne_top⟩
      · rw [hmp]; exact ⟨ENNReal.ofReal_pos.mpr (levelPassShare_pos (hμ n).2),
          ENNReal.ofReal_ne_top⟩
    · change ∑' b : Bool, levelChainShares (rc a) n b = 1
      rw [tsum_bool, hms, hmp, ← ENNReal.ofReal_add (levelStopShare_pos (hμ n).2).le
        (levelPassShare_pos (hμ n).2).le, levelStopShare, sub_add_cancel, ENNReal.ofReal_one]
  have hsol := isSolvedCharge_of_levels (hκ a) hμ ht hrec (fun n ↦ hγ n false)
    (fun n ↦ hγ n true) hms hmp
  have heq := eq_chargedLfp_of_hasChargeFloor hfloor (fun R ↦ (hprof.2 R).le) hsol
  refine ⟨hfl', hfloor, hprof, heq ▸ hsol, ?_⟩
  rw [← heq]
  simp only [htdef, pow_zero, one_mul, hr0, sub_add_cancel]

/-! ### Every positive computable real is a solved charge's value under a floor -/

/-- **Every positive computable real is the value at `R_0` of a solved charge under a charge
floor**: for a computable `x` with `0 < x < ∞` there are a charge with a floor and a share
profile on the presented pass/stop chain, both computable rows, at which the least fixed point is
a solved charge with value `x` at `R_0`. -/
theorem exists_chargedLfp_eq_of_isComputable {x : ℝ≥0∞} (hx0 : 0 < x) (hxt : x ≠ ⊤)
    (hx : ENNReal.IsComputable fun _ : Unit ↦ x) :
    ∃ (γ : Unit → ∀ n, passStop.Production n → ℝ≥0) (m : Unit → ∀ n, passStop.Production n → ℝ≥0∞)
      (cf : FracCode),
      (passStopComputablePresentation Unit).IsComputableRow (fun a n b ↦ (γ a n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation Unit).IsComputableRow m ∧
      ENNReal.ofFracCode cf ≠ 0 ∧ ENNReal.ofFracCode cf ≠ ⊤ ∧
      (∀ n b, ENNReal.ofFracCode cf ≤ γ () n b) ∧
      passStop.HasChargeFloor (γ ()) ∧ passStop.IsShareProfile (m ()) ∧
      passStop.IsSolvedCharge (γ ()) (m ()) (passStop.chargedLfp (γ ()) (m ())) ∧
      passStop.chargedLfp (γ ()) (m ()) 0 = x := by
  set X := x.toReal with hXdef
  have hX : 0 < X := ENNReal.toReal_pos hx0.ne' hxt
  -- a rational scale near `3x/5`
  obtain ⟨p, hp1, hp2⟩ := ENNReal.exists_ofFracCode_some_btwn
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (show 11 / 20 * X < 13 / 20 * X by linarith))
  have hpt : ENNReal.ofFracCode (some p) ≠ ⊤ := ENNReal.ofFracCode_some_ne_top p
  set κ := (ENNReal.ofFracCode (some p)).toReal with hκdef
  have hκ1 : 11 / 20 * X < κ := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hpt).mp hp1
  have hκ2 : κ < 13 / 20 * X := (ENNReal.toReal_lt_of_lt_ofReal hp2)
  have hκ : 0 < κ := by linarith
  have hk : ENNReal.ofFracCode (some p) = .ofReal κ := (ENNReal.ofReal_toReal hpt).symm
  have hp0 : p.1 ≠ 0 := fun h ↦ by
    rw [ENNReal.ofFracCode_some, h] at hk
    simp only [CharP.cast_eq_zero, ENNReal.zero_div] at hk
    exact (ENNReal.ofReal_pos.mpr hκ).ne' hk.symm
  have hinv : FracCode.inv (some p) ≠ none := by simp [FracCode.inv, hp0]
  -- the coordinate `τ = κ/(x + κ)` is computable
  set y : Unit → ℝ≥0∞ := fun _ ↦
    (ENNReal.ofFracCode (FracCode.ofNat 1) + ENNReal.ofFracCode (FracCode.inv (some p)) * x)⁻¹
    with hydef
  have hy : ENNReal.IsComputable y :=
    ((ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1))).add
      (hx.ofFracCode_mul (Computable.const _) fun _ ↦ hinv)).inv
  have hyt : ∀ i, y i ≠ ⊤ := fun _ ↦ by
    simp only [hydef, ENNReal.ofFracCode_ofNat, Nat.cast_one, ne_eq, ENNReal.inv_eq_top,
      add_eq_zero, one_ne_zero, false_and, not_false_eq_true]
  have hyval : (y ()).toReal = κ / (X + κ) := by
    simp only [hydef, ENNReal.ofFracCode_ofNat, Nat.cast_one, ENNReal.ofFracCode_inv, hk]
    rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hκ).ne') hxt),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hκ.le, ← hXdef,
      ENNReal.toReal_one]
    field_simp
    ring
  obtain ⟨q, hq, hqb⟩ := (ENNReal.isComputable_iff_exists_fracCode_modulus hyt).mp hy
  set τ := (y ()).toReal with hτdef
  -- the approximations
  set rc : Unit → ℕ → FracCode := fun _ n ↦ cond (decide (n = 0)) (some (3, 7))
    (some (q () (n + 5))) with hrcdef
  have hrc : Computable₂ rc :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
      (Computable.const _) (Computable.option_some.comp (hq.comp Computable.fst
        ((Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp.comp Computable.snd)))).to₂
  have hrct : ∀ n, ENNReal.ofFracCode (rc () n) ≠ ⊤ := fun n ↦ by
    cases n <;> exact ENNReal.ofFracCode_some_ne_top _
  have h38 : (ENNReal.ofFracCode (some (3, 7))).toReal = 3 / 8 := by
    rw [ENNReal.ofFracCode_some, ENNReal.toReal_div]
    norm_num
  have hτ38 : |3 / 8 - τ| ≤ 1 / 32 := by
    rw [hyval, abs_le]
    have hXk : 0 < X + κ := by linarith
    have a1 : 11 / 32 ≤ κ / (X + κ) := by rw [le_div_iff₀ hXk]; nlinarith
    have a2 : κ / (X + κ) ≤ 13 / 32 := by rw [div_le_iff₀ hXk]; nlinarith
    constructor <;> linarith
  have hrτ : ∀ n, |(ENNReal.ofFracCode (rc () n)).toReal - τ| ≤ (1 / 2) ^ (n + 5) := by
    intro n
    cases n with
    | zero =>
      change |(ENNReal.ofFracCode (some (3, 7))).toReal - τ| ≤ _
      rw [h38]; norm_num at hτ38 ⊢; exact hτ38
    | succ k =>
      change |(ENNReal.ofFracCode (some (q () (k + 1 + 5)))).toReal - τ| ≤ _
      have := ENNReal.abs_toReal_sub_le_of_le_add (ENNReal.ofFracCode_some_ne_top _) (hyt ())
        (by simp) (hqb () (k + 1 + 5)).2 (hqb () (k + 1 + 5)).1
      have h2 : ((2 : ℝ≥0∞)⁻¹ ^ (k + 1 + 5)).toReal = (1 / 2) ^ (k + 1 + 5) := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
        norm_num
      rw [h2] at this
      exact this
  obtain ⟨hrowγ, hrowm, hspec⟩ := levelChainCharge_spec (α := Unit) (kc := fun _ ↦ some p)
    (rc := rc)
    (Computable.const _) hrc (κ := fun _ ↦ κ) (τ := fun _ ↦ τ)
    (r := fun _ n ↦ (ENNReal.ofFracCode (rc () n)).toReal) (fun _ ↦ hκ) (fun _ ↦ hk)
    (fun _ n ↦ (ENNReal.ofReal_toReal (hrct n)).symm) (fun _ ↦ h38) (fun _ ↦ hrτ)
  obtain ⟨hfl, hfloor, hprof, hsol, hval⟩ := hspec ()
  refine ⟨fun a ↦ levelChainCharge (some p) (rc a), fun a ↦ levelChainShares (rc a),
    FracCode.div (some p) (FracCode.ofNat 4), hrowγ, hrowm, ?_, ?_, ?_, hfloor, hprof, hsol, ?_⟩
  · rw [ofFracCode_div_eq_ofReal hk (ofFracCode_ofNat_eq_ofReal 4) (by norm_num)]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [ofFracCode_div_eq_ofReal hk (ofFracCode_ofNat_eq_ofReal 4) (by norm_num)]
    exact ENNReal.ofReal_ne_top
  · intro n b
    rw [ofFracCode_div_eq_ofReal hk (ofFracCode_ofNat_eq_ofReal 4) (by norm_num)]
    exact_mod_cast hfl n b
  · rw [hval, hyval, ← ENNReal.ofReal_toReal hxt, ← hXdef]
    congr 1
    field_simp
    ring

/-- **Under a charge floor the values of solved charges on presented productive grammars are
exactly the positive computable reals.** For `0 < x < ∞`: `x` is computable iff there are a
computable presentation of a productive countable skeleton, a charge with a floor and a share
profile that are computable rows, and a rule at which the least fixed point, a solved charge,
takes the value `x`. The upper bound is `ComputablePresentation.isComputable_chargedLfp`, which
holds on every computably presented skeleton under a floor at share scale at most one; the
attaining grammars are pass/stop chains. -/
theorem isComputable_iff_exists_chargedLfp_eq {x : ℝ≥0∞} (hx0 : 0 < x) (hxt : x ≠ ⊤) :
    ENNReal.IsComputable (fun _ : Unit ↦ x) ↔
      ∃ (V : Type) (_ : Primcodable V) (G : Unit → CountableSkeleton.{0, 0} V)
        (P : ComputablePresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
        (m : ∀ a R, (G a).Production R → ℝ≥0∞),
        P.IsComputableRow (fun a R p ↦ (γ a R p : ℝ≥0∞)) ∧ P.IsComputableRow m ∧
        (G ()).HasChargeFloor (γ ()) ∧ (G ()).IsShareProfile (m ()) ∧ (G ()).Productive ∧
        (G ()).IsSolvedCharge (γ ()) (m ()) ((G ()).chargedLfp (γ ()) (m ())) ∧
        ∃ R, (G ()).chargedLfp (γ ()) (m ()) R = x := by
  constructor
  · intro hx
    obtain ⟨γ, m, -, hrowγ, hrowm, -, -, -, hfl, hprof, hsol, hval⟩ :=
      exists_chargedLfp_eq_of_isComputable hx0 hxt hx
    exact ⟨ℕ, inferInstance, fun _ ↦ passStop, passStopComputablePresentation Unit, γ, m, hrowγ,
      hrowm, hfl, hprof, passStop_productive, hsol, 0, hval⟩
  · rintro ⟨V, _, G, P, γ, m, hγ, hm, hfl, hprof, -, -, R, hR⟩
    have h := P.isComputable_chargedLfp hγ hm (fun a ↦ by cases a; exact hprof.1)
      (fun a ↦ by cases a; exact hfl) (fun a R ↦ by cases a; exact (hprof.2 R).le)
    have h' := h.comp (f := fun _ : Unit ↦ ((), R)) (Computable.const _)
    simpa only [hR] using h'

/-- **On an enumerated presentation, with the floor given as a code and the share scale upper
semicomputable and at most one, the values of solved charges are exactly the positive computable
reals.** For `0 < x < ∞`: `x` is computable iff there are an enumerated presentation of a countable
skeleton, a charge and unnormalised shares that are computable rows, a code `cf` of a positive
finite floor at most every charge, the share scale at most one and upper semicomputable, and a rule
at which the least fixed point, a solved charge, takes the value `x`. The upper bound is
`EnumeratedPresentation.isComputable_chargedLfp`; the attaining grammars are pass/stop chains read
through their enumerated presentation. -/
theorem isComputable_iff_exists_enumerated_chargedLfp_eq {x : ℝ≥0∞} (hx0 : 0 < x)
    (hxt : x ≠ ⊤) :
    ENNReal.IsComputable (fun _ : Unit ↦ x) ↔
      ∃ (V : Type) (_ : Primcodable V) (G : Unit → CountableSkeleton.{0, 0} V)
        (E : EnumeratedPresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
        (m : ∀ a R, (G a).Production R → ℝ≥0∞) (cf : FracCode),
        E.IsComputableRow (fun a R p ↦ (γ a R p : ℝ≥0∞)) ∧ E.IsComputableRow m ∧
        (G ()).IsUnnormalizedShares (m ()) ∧ ENNReal.ofFracCode cf ≠ 0 ∧
        ENNReal.ofFracCode cf ≠ ⊤ ∧ (∀ R p, ENNReal.ofFracCode cf ≤ γ () R p) ∧
        (∀ R, (G ()).shareScale (m ()) R ≤ 1) ∧
        ENNReal.IsUpperSemicomputable (fun q : Unit × V ↦ (G q.1).shareScale (m q.1) q.2) ∧
        (G ()).IsSolvedCharge (γ ()) (m ()) ((G ()).chargedLfp (γ ()) (m ())) ∧
        ∃ R, (G ()).chargedLfp (γ ()) (m ()) R = x := by
  constructor
  · intro hx
    obtain ⟨γ, m, cf, hrowγ, hrowm, hc0, hct, hcγ, -, hprof, hsol, hval⟩ :=
      exists_chargedLfp_eq_of_isComputable hx0 hxt hx
    have hone : (fun q : Unit × ℕ ↦ passStop.shareScale (m q.1) q.2) =
        fun _ ↦ ENNReal.ofFracCode (FracCode.ofNat 1) := by
      funext q
      rw [ENNReal.ofFracCode_ofNat, Nat.cast_one]
      exact hprof.2 q.2
    refine ⟨ℕ, inferInstance, fun _ ↦ passStop,
      (passStopComputablePresentation Unit).toEnumeratedPresentation, γ, m, cf,
      hrowγ.toEnumeratedPresentation, hrowm.toEnumeratedPresentation, hprof.1, hc0, hct, hcγ,
      fun R ↦ (hprof.2 R).le, ?_, hsol, 0, hval⟩
    rw [hone]
    exact (ENNReal.isComputable_ofFracCode (Computable.const _)).2
  · rintro ⟨V, _, G, E, γ, m, cf, hγ, hm, hun, hc0, hct, hcγ, hsc, hus, -, R, hR⟩
    have h := E.isComputable_chargedLfp hγ hm (fun a ↦ by cases a; exact hun)
      (cf := fun _ ↦ cf) (Computable.const _) (fun _ ↦ hc0) (fun _ ↦ hct)
      (fun a ↦ by cases a; exact hcγ) (fun a ↦ by cases a; exact hsc) hus
    have h' := h.comp (f := fun _ : Unit ↦ ((), R)) (Computable.const _)
    simpa only [hR] using h'

end ComputableValueWitness

end CountableSkeleton

end PricedGrammars
