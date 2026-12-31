/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableHaltingChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.PricingMap

/-!
# Witness: rational data, no charge floor, and a solved charge that is not a computable real

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, presented computably, `a` is charged `1` and the
pass of `R_n` is charged `2^{-(f n + 3)}` along an enumeration `f : ℕ → ℕ`, at the share profile
`(1/(n+2)², (n+1)(n+3)/(n+2)²)`. For a computable injective `f` the solved charge at `R_0` is
finite and lower semicomputable, and an upper approximation of it would make the complement of
the range of `f` recursively enumerable. At the enumeration `haltEnum` built from halting, the
charge and the shares are computable rows, the charge is positive with no floor, and the solved
charge at `R_0` is not upper semicomputable, hence not a computable real.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `enumCharge`, `enumShares` — on the pass/stop chain, the charge `1` on `a` and
  `2^{-(f n + 3)}` on the pass of `R_n`, and the share profile `(1/(n+2)², (n+1)(n+3)/(n+2)²)`.
* `enumStep`, `enumFactor`, `enumIter` — the real pricing step of that chain, the factor
  `(n+1)/(n+2)`, and the real iterates from zero.
* `haltEnum` — an injective primitive recursive enumeration: the stage `(e, t)` at which the
  code `e` first halts on input `0` is sent to `2e`, every other stage `k` to `2k + 1`.

## Main results

* `isShareProfile_enumShares`, `isComputableRow_enumShares`, `isComputableRow_enumCharge` — the
  shares are a share profile and a computable row of the presented pass/stop chain; the charge
  along a computable `f` is a computable row.
* `iterate_enum` — the iterates from zero of the charged operator of the chain are the real iterates
  `enumIter`.
* `iterate_enum_add_le_chargedLfp` — at an injective `f`, the solved charge at `R_0`
  exceeds the `s`-th iterate from zero by at least `2^{-(f k + 4)}`, for every `k ≥ s`.
* `chargedLfp_enum_ne_top`, `isLowerSemicomputable_chargedLfp_enum` — the
  solved charge at `R_0` is finite at an injective `f` and lower semicomputable at a computable
  `f`.
* `rePred_notMem_range_of_isUpperSemicomputable` — at a computable injective `f`, if the solved
  charge at `R_0` is upper semicomputable then the complement of the range of `f` is
  recursively enumerable.
* `primrec_haltEnum`, `injective_haltEnum`, `mem_range_haltEnum_iff` — `haltEnum` is primitive
  recursive and injective, and `2 * encode c` is in its range exactly when the code `c` halts
  on input `0`.
* `chargedLfp_haltEnum_not_isComputable` (with
  `not_isUpperSemicomputable_chargedLfp_haltEnum`,
  `not_hasChargeFloor_enumCharge_haltEnum`) — at `f = haltEnum`: the chain is productive, the
  charge and the shares are computable rows, the charge is positive and has no floor, the shares
  are a share profile, and the solved charge at `R_0` is finite, lower semicomputable and not
  computable.

## Modeling decisions

* **One number as a family.** "The solved charge at `R_0` is not a computable real" is
  `¬ ENNReal.IsComputable` of the family over `Unit` whose one value is that solved charge.
* **The chain along an enumeration.** The share of `a` at `R_n` is `1/(n+2)²`, so the factors
  `(n+1)/(n+2)` telescope: one round of the charged operator contracts a difference by no more than
  the share of the pass (`enumFactor_mul_sub_le`), and the solved charge at `R_0` moves by at
  least half of any single pass charge (`enumIter_add_le`). For an injective `f` the pass
  charges of finitely many levels sum to at most `1/4` (`sum_enum_le`), which keeps every
  iterate from zero at most `1/2` (`enumIter_le_half`).
* **The enumeration.** `haltEnum` reads a stage as a pair of a code number and a step count and
  marks the stage `(e, t)` at which the code `e` halts on input `0` within `t + 1` steps and
  not within `t`; the contradiction with an upper approximation is Mathlib's
  `ComputablePred.halting_problem_not_re`.
* **The real step.** The analysis of the chain is carried in real numbers through `enumStep`
  and `enumIter`; `iterate_enum` identifies the iterates of the charged operator with them.
* **Rows are read.** The charge and the shares are defined here and named by fraction codes on
  the presentation `ComputablePresentationWitness.passStopComputablePresentation`; no row is
  formed from another.

## Scope

This module is a witness: one hand-built chain grammar; nothing here is a result about every
admissible grammar.

* The solved charge that is not computable is at one rule of one chain, with the shares and the
  enumeration fixed above; the statement is on the upper side only (the solved charge is lower
  semicomputable). Nothing is stated about other shares, about the other rules of the chain, or
  about which skeletons without a charge floor have computable solved charges.
* The bounds on the solved charge at a general `f` assume `f` injective; nothing is bounded for an
  enumeration with repetitions.
* No level of the arithmetical hierarchy is stated for the solved charge.

## Tags

witness, countable skeleton, chain grammar, computable presentation, computable real, lower
semicomputable, halting problem, solved charge, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness


/-! ### A solved charge that is not upper semicomputable -/

/-- **The real pricing step** `v ↦ (a+1)²·v/(v + a(a+2))`: the charged operator at a rule whose
terminal production has charge `1` and share `1/(a+1)²` and whose pass has share `a(a+2)/(a+1)²`, as
a function of the production charge `v` of the pass; it is `0` where `v + a(a+2) = 0`. -/
def enumStep (a v : ℝ) : ℝ := (a + 1) ^ 2 * v / (v + a * (a + 2))

/-- The factor `(n+1)/(n+2)` of level `n`: the ratio of the factors of `n` and `n + 1` is the
share of the pass of `R_n`. -/
def enumFactor (n : ℕ) : ℝ := (n + 1) / (n + 1 + 1)

theorem enumFactor_succ (n : ℕ) : enumFactor (n + 1) = ((n : ℝ) + 1 + 1) / (n + 1 + 1 + 1) := by
  simp [enumFactor]

theorem enumFactor_pos (n : ℕ) : 0 < enumFactor n := by unfold enumFactor; positivity

theorem enumFactor_le_one (n : ℕ) : enumFactor n ≤ 1 := by
  unfold enumFactor
  exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem half_le_enumFactor (n : ℕ) : 1 / 2 ≤ enumFactor n := by
  rw [enumFactor, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem le_enumStep {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hv1 : v ≤ 1) : v ≤ enumStep a v := by
  rw [enumStep, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hv (sub_nonneg.2 hv1)]

theorem enumStep_mul_le (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    enumStep (n + 1) v * enumFactor n ≤ v * enumFactor (n + 1) := by
  rw [enumFactor_succ, enumFactor, enumStep, div_mul_div_comm, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hv hv) (sq_nonneg ((n : ℝ) + 1 + 1))]

theorem enumFactor_mul_sub_le (n : ℕ) {v v' : ℝ} (hv' : 0 ≤ v') (hvv : v' ≤ v) (hv1 : v ≤ 1) :
    enumFactor n * (v - v') ≤
      enumFactor (n + 1) * (enumStep (n + 1) v - enumStep (n + 1) v') := by
  have hv : 0 ≤ v := hv'.trans hvv
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a : ℝ := (n : ℝ) + 1
  have hD : 0 < (v + a * (a + 2)) * (v' + a * (a + 2)) := by positivity
  have h1 : (a + 1) / (a + 1 + 1) * (enumStep a v - enumStep a v') =
      a * (a + 1) ^ 3 * (v - v') / ((v + a * (a + 2)) * (v' + a * (a + 2))) := by
    unfold enumStep
    field_simp
    ring
  have h2 : a / (a + 1) * (v - v') = a * (a + 1) ^ 3 * (v - v') / ((a + 1) ^ 2 * (a + 1) ^ 2) := by
    field_simp
  rw [enumFactor_succ, enumFactor, h1, h2]
  refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.2 hvv)) hD
    (mul_le_mul ?_ ?_ (by positivity) (by positivity)) <;> nlinarith

/-- **The real iterates from zero** of the pricing recurrence of the chain whose pass at `R_n` is
charged `2^{-(f n + 3)}`: the value at `R_n` after `s` rounds. -/
def enumIter (f : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | s + 1, n => enumStep (n + 1) (2⁻¹ ^ (f n + 3) + enumIter f s (n + 1))

section Enum

variable {f : ℕ → ℕ}

theorem enumIter_nonneg (f : ℕ → ℕ) (s n : ℕ) : 0 ≤ enumIter f s n := by
  induction s generalizing n with
  | zero => exact le_rfl
  | succ s ih =>
    have := ih (n + 1)
    rw [enumIter, enumStep]
    positivity

theorem sum_enum_le (hf : Function.Injective f) (s n : ℕ) :
    ∑ i ∈ Finset.range s, (2⁻¹ : ℝ) ^ (f (n + i) + 3) ≤ 1 / 4 := by
  have h2 : ∑ i ∈ Finset.range s, (2⁻¹ : ℝ) ^ f (n + i) ≤ 2 := by
    rw [← Finset.sum_image (f := fun a ↦ (2⁻¹ : ℝ) ^ a) (g := fun i ↦ f (n + i))
      fun i _ j _ h ↦ Nat.add_left_cancel (hf h)]
    exact (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq tsum_geometric_inv_two
  calc ∑ i ∈ Finset.range s, (2⁻¹ : ℝ) ^ (f (n + i) + 3)
      = 2⁻¹ ^ 3 * ∑ i ∈ Finset.range s, (2⁻¹ : ℝ) ^ f (n + i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_comm]
    _ ≤ 2⁻¹ ^ 3 * 2 := by gcongr
    _ = 1 / 4 := by norm_num

theorem enumIter_mul_le (f : ℕ → ℕ) (s n : ℕ) :
    enumIter f s n * enumFactor n ≤ ∑ i ∈ Finset.range s, (2⁻¹ : ℝ) ^ (f (n + i) + 3) := by
  induction s generalizing n with
  | zero => simp [enumIter]
  | succ s ih =>
    have h0 := enumIter_nonneg f s (n + 1)
    rw [Finset.sum_range_succ', enumIter, add_zero, Finset.sum_congr rfl fun i _ ↦
      show (2⁻¹ : ℝ) ^ (f (n + (i + 1)) + 3) = 2⁻¹ ^ (f (n + 1 + i) + 3) by
        rw [Nat.add_right_comm n 1 i, Nat.add_assoc]]
    calc _ ≤ (2⁻¹ ^ (f n + 3) + enumIter f s (n + 1)) * enumFactor (n + 1) :=
          enumStep_mul_le n (by positivity)
      _ ≤ enumIter f s (n + 1) * enumFactor (n + 1) + 2⁻¹ ^ (f n + 3) := by
          rw [add_mul, add_comm]
          gcongr
          exact mul_le_of_le_one_right (by positivity) (enumFactor_le_one _)
      _ ≤ _ := by gcongr; exact ih (n + 1)

theorem enumIter_le_half (hf : Function.Injective f) (s n : ℕ) : enumIter f s n ≤ 1 / 2 := by
  have h1 := (enumIter_mul_le f s n).trans (sum_enum_le hf s n)
  nlinarith [mul_le_mul_of_nonneg_left (half_le_enumFactor n) (enumIter_nonneg f s n)]

theorem enum_add_le_one (hf : Function.Injective f) (s n : ℕ) :
    (2⁻¹ : ℝ) ^ (f n + 3) + enumIter f s (n + 1) ≤ 1 := by
  have h2 : (2⁻¹ : ℝ) ^ (f n + 3) ≤ 2⁻¹ ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 3 (f n))
  linarith [enumIter_le_half hf s (n + 1), show (2⁻¹ : ℝ) ^ 3 = 1 / 8 by norm_num]

/-- **Rounds at a deeper level raise the value at `R_n`**: the value of `j` rounds at `R_{n+s}`
reaches `R_n` through `s` levels, up to the factors of the two levels. Here `f` is injective. -/
theorem enumFactor_mul_enumIter_le (hf : Function.Injective f) (s j n : ℕ) :
    enumFactor n * enumIter f j (n + s) ≤
      enumFactor (n + s) * (enumIter f (s + j) n - enumIter f s n) := by
  induction s generalizing n with
  | zero => simp [enumIter]
  | succ s ih =>
    have ih' := ih (n + 1)
    have hK := enumFactor_pos (n + 1)
    have hK2 := enumFactor_pos (n + 1 + s)
    have hΔ : enumIter f s (n + 1) ≤ enumIter f (s + j) (n + 1) :=
      sub_nonneg.1 (nonneg_of_mul_nonneg_right ((mul_nonneg hK.le
        (enumIter_nonneg f j (n + 1 + s))).trans ih') hK2)
    have hc := enumFactor_mul_sub_le n (v' := 2⁻¹ ^ (f n + 3) + enumIter f s (n + 1))
      (v := 2⁻¹ ^ (f n + 3) + enumIter f (s + j) (n + 1))
      (add_nonneg (by positivity) (enumIter_nonneg f s (n + 1))) (by linarith)
      (enum_add_le_one hf (s + j) n)
    rw [Nat.add_right_comm s 1 j, enumIter, enumIter, show n + (s + 1) = n + 1 + s by omega]
    refine le_of_mul_le_mul_left ?_ hK
    nlinarith [mul_le_mul_of_nonneg_left ih' (enumFactor_pos n).le,
      mul_le_mul_of_nonneg_left hc hK2.le]

theorem le_enumIter (hf : Function.Injective f) (d m : ℕ) :
    (2⁻¹ : ℝ) ^ (f (m + d) + 3) ≤ enumIter f (d + 1) m := by
  induction d generalizing m with
  | zero =>
    have h := le_enumStep (a := (m : ℝ) + 1) (by positivity)
      (add_nonneg (by positivity) (enumIter_nonneg f 0 (m + 1))) (enum_add_le_one hf 0 m)
    change (2⁻¹ : ℝ) ^ (f m + 3) ≤ enumStep (m + 1) (2⁻¹ ^ (f m + 3) + enumIter f 0 (m + 1))
    linarith [enumIter_nonneg f 0 (m + 1)]
  | succ d ih =>
    have h := le_enumStep (a := (m : ℝ) + 1) (by positivity)
      (add_nonneg (by positivity) (enumIter_nonneg f (d + 1) (m + 1)))
      (enum_add_le_one hf (d + 1) m)
    have h3 : (0 : ℝ) < 2⁻¹ ^ (f m + 3) := by positivity
    rw [enumIter, show m + (d + 1) = m + 1 + d by omega]
    linarith [ih (m + 1)]

/-- **The rounds past `s` add half the pass charge of every level `k ≥ s`**: the value at `R_0`
after `k + 1` rounds exceeds the value after `s ≤ k` rounds by at least half the charge of the pass
of `R_k`. Here `f` is injective. -/
theorem enumIter_add_le (hf : Function.Injective f) {s k : ℕ} (hsk : s ≤ k) :
    enumIter f s 0 + 2⁻¹ ^ (f k + 3) / 2 ≤ enumIter f (k + 1) 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsk
  have h := enumFactor_mul_enumIter_le hf s (d + 1) 0
  have h5 := le_enumIter hf d s
  rw [zero_add, show enumFactor 0 = 1 / 2 by norm_num [enumFactor], ← Nat.add_assoc] at h
  have hD : 0 ≤ enumIter f (s + d + 1) 0 - enumIter f s 0 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num)
      (enumIter_nonneg f (d + 1) s)).trans h) (enumFactor_pos s)
  nlinarith [mul_le_of_le_one_left hD (enumFactor_le_one s)]

/-- **The charge along an enumeration**: on `R_n → a | ⟨R_{n+1}⟩`, `a` is charged `1` and the
pass of `R_n` is charged `2^{-(f n + 3)}`. -/
def enumCharge (f : ℕ → ℕ) : ℕ → Bool → ℝ≥0 := fun n b ↦ if b then 2⁻¹ ^ (f n + 3) else 1

/-- **The shares along the chain**: at `R_n` the share of `a` is `1/(n+2)²` and the share of
the pass is `(n+1)(n+3)/(n+2)²`. -/
def enumShares : ℕ → Bool → ℝ≥0∞ := fun n b ↦
  if b then ENNReal.ofReal (((n + 1) * (n + 3) : ℕ) / ((n + 1) * (n + 3) + 1 : ℕ))
  else ENNReal.ofReal ((1 : ℕ) / ((n + 1) * (n + 3) + 1 : ℕ))

theorem enumCharge_pos (f : ℕ → ℕ) (n : ℕ) (b : Bool) : 0 < enumCharge f n b := by
  cases b <;> simp [enumCharge]

theorem enumShares_pos_ne_top (n : ℕ) (b : Bool) : 0 < enumShares n b ∧ enumShares n b ≠ ⊤ := by
  cases b <;> exact ⟨ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_ne_top⟩

/-- The shares along the chain are a share profile. -/
theorem isShareProfile_enumShares : passStop.IsShareProfile enumShares :=
  ⟨enumShares_pos_ne_top, fun n ↦ by
    change ∑' b : Bool, enumShares n b = 1
    rw [tsum_bool, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_add (by positivity) (by positivity)).symm.trans (congrArg _ ?_)
    rw [← add_div, div_eq_one_iff_eq (by positivity)]
    push_cast
    ring⟩

theorem hasPositiveRuleFloor_enum (f : ℕ → ℕ) :
    passStop.HasPositiveRuleFloor (enumCharge f) enumShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := passStop) (fun _ ↦ (inferInstance : Finite
      Bool))
    (γ := enumCharge f) (enumCharge_pos f) (m := enumShares)
    fun n b ↦ (enumShares_pos_ne_top n b).2

/-- The pricing step of the chain in real numbers, at a vector with `x(n+1) = t ≥ 0`. -/
theorem chargedPhiAtShares_enum (f : ℕ → ℕ) (x : ℕ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hx : x (n + 1) = ENNReal.ofReal t) :
    passStop.chargedPhiAtShares (enumCharge f) enumShares x n =
      ENNReal.ofReal (enumStep (n + 1) (2⁻¹ ^ (f n + 3) + t)) := by
  rw [chain_chargedPhiAtShares_apply, hx, chainPricingStep_passStop_ofReal (fun _ ↦ rfl)
    (enumCharge_pos f) enumShares_pos_ne_top n ht]
  congr 1
  have hv : (0 : ℝ) < 2⁻¹ ^ (f n + 3) + t := by positivity
  simp only [enumShares, enumCharge, passStopStep, enumStep, Bool.false_eq_true, if_false,
    if_true, Bool.toNat_true]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  push_cast
  field_simp
  ring

/-- The iterates from zero of the charged operator of the chain are the real iterates. -/
theorem iterate_enum (f : ℕ → ℕ) (s n : ℕ) :
    (passStop.chargedPhiAtShares (enumCharge f) enumShares)^[s] 0 n =
      ENNReal.ofReal (enumIter f s n) := by
  induction s generalizing n with
  | zero => simp [enumIter]
  | succ s ih =>
    rw [Function.iterate_succ_apply', chargedPhiAtShares_enum f _ (enumIter_nonneg f s (n + 1)) n
      (ih (n + 1)), enumIter]

/-- **The solved charge at `R_0` exceeds the `s`-th iterate from zero by a quantity that the
charge of any deeper pass fixes**: for `s ≤ k`, by at least `2^{-(f k + 4)}`, at an injective
`f`. -/
theorem iterate_enum_add_le_chargedLfp (hf : Function.Injective f) {s k : ℕ}
    (hsk : s ≤ k) :
    (passStop.chargedPhiAtShares (enumCharge f) enumShares)^[s] 0 0 + 2⁻¹ ^ (f k + 4) ≤
      passStop.chargedLfp (enumCharge f) enumShares 0 := by
  have h1 : (passStop.chargedPhiAtShares (enumCharge f) enumShares)^[k + 1] 0 0 ≤
      passStop.chargedLfp (enumCharge f) enumShares 0 := by
    rw [chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor_enum f), iSup_apply]
    exact le_iSup (fun j ↦ (passStop.chargedPhiAtShares (enumCharge f) enumShares)^[j] 0 0) _
  have h2 : (2⁻¹ : ℝ≥0∞) ^ (f k + 4) = ENNReal.ofReal (2⁻¹ ^ (f k + 3) / 2) := by
    rw [div_eq_mul_inv, ← pow_succ, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine le_trans ?_ h1
  rw [iterate_enum, iterate_enum, h2, ← ENNReal.ofReal_add (enumIter_nonneg f s 0) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (enumIter_add_le hf hsk)

/-- The solved charge of the chain at `R_0` is finite, at an injective `f`. -/
theorem chargedLfp_enum_ne_top (hf : Function.Injective f) :
    passStop.chargedLfp (enumCharge f) enumShares 0 ≠ ⊤ := by
  rw [chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor_enum f), iSup_apply]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 1 / 2)) (iSup_le fun s ↦ ?_)
  rw [iterate_enum]
  exact ENNReal.ofReal_le_ofReal (enumIter_le_half hf s 0)

/-- The charge along a computable enumeration is a computable row of the presented chain. -/
theorem isComputableRow_enumCharge (hf : Computable f) :
    (passStopComputablePresentation Unit).IsComputableRow
      fun _ n b ↦ (enumCharge f n b : ℝ≥0∞) := by
  refine ⟨fun _ p ↦ bif decide (p.2 = 0) then FracCode.ofNat 1
    else FracCode.pow (some (1, 1)) (f p.1 + 3), ?_, fun _ n b ↦ ?_⟩
  · exact (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Computable.const _) (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Primrec.nat_add.to_comp.comp (hf.comp (Computable.fst.comp Computable.snd))
          (Computable.const 3)))).to₂
  · cases b
    · change ((enumCharge f n false : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.ofNat 1)
      simp [enumCharge]
    · change ((enumCharge f n true : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (f n + 3))
      rw [ENNReal.ofFracCode_pow_half]
      simp [enumCharge, ENNReal.inv_pow]

/-- The shares along the chain are a computable row of the presented chain. -/
theorem isComputableRow_enumShares :
    (passStopComputablePresentation Unit).IsComputableRow fun _ ↦ enumShares := by
  have hw : Computable fun x : Unit × ℕ × ℕ ↦ (x.2.1 + 1) * (x.2.1 + 3) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))).to_comp
  refine ⟨fun _ p ↦ some (bif decide (p.2 = 0) then 1 else (p.1 + 1) * (p.1 + 3),
    (p.1 + 1) * (p.1 + 3)), ?_, fun _ n b ↦ ?_⟩
  · exact (Computable.option_some.comp ((Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Computable.const 1) hw).pair hw)).to₂
  · cases b
    · exact ENNReal.ofReal_natCast_div_natCast 1 (Nat.succ_pos _)
    · exact ENNReal.ofReal_natCast_div_natCast _ (Nat.succ_pos _)

/-- **The solved charge of the chain at `R_0` is lower semicomputable**, at a computable `f`. -/
theorem isLowerSemicomputable_chargedLfp_enum (hf : Computable f) :
    ENNReal.IsLowerSemicomputable fun _ : Unit ↦
      passStop.chargedLfp (enumCharge f) enumShares 0 :=
  ((passStopComputablePresentation Unit).isLowerSemicomputable_chargedLfp
    (isComputableRow_enumCharge hf) isComputableRow_enumShares
    fun _ ↦ hasPositiveRuleFloor_enum f).comp (Computable.id.pair (Computable.const 0))

/-- **An upper approximation of the solved charge decides the enumerated set**: on the chain
whose pass at `R_n` is charged `2^{-(f n + 3)}`, for a computable injective `f`, if the solved
charge at `R_0` is upper semicomputable then the complement of the range of `f` is recursively
enumerable. -/
theorem rePred_notMem_range_of_isUpperSemicomputable (hf : Computable f)
    (hinj : Function.Injective f)
    (h : ENNReal.IsUpperSemicomputable fun _ : Unit ↦
      passStop.chargedLfp (enumCharge f) enumShares 0) :
    REPred fun a ↦ a ∉ Set.range f := by
  obtain ⟨u, hu, hux⟩ := h
  have hux' : passStop.chargedLfp (enumCharge f) enumShares 0 =
      ⨅ n, ENNReal.ofFracCode (u () n) := hux ()
  obtain ⟨l, hl, hlval⟩ := (passStopComputablePresentation Unit).exists_computable_iterate_zero
    (isComputableRow_enumCharge hf) isComputableRow_enumShares
  have hlval' : ∀ s, ENNReal.ofFracCode (l () (s, 0)) =
      (passStop.chargedPhiAtShares (enumCharge f) enumShares)^[s] 0 0 := fun s ↦ hlval () s 0
  have hu2 : Computable fun p : ℕ × ℕ ↦ p.2.unpair :=
    Computable.unpair.comp Computable.snd
  refine rePred_iff_exists_computable₂.2 ⟨fun a n ↦
    FracCode.blt (u () n.unpair.1) (FracCode.add (l () (n.unpair.2, 0))
      (FracCode.pow (some (1, 1)) (a + 4))) &&
    (List.range n.unpair.2).all fun k ↦ !decide (f k = a), ?_, fun a ↦ ?_⟩
  · exact Primrec.and.to_comp.comp
      (FracCode.primrec₂_blt.to_comp.comp
        (hu.comp (Computable.const ()) (Computable.fst.comp hu2))
        (FracCode.primrec₂_add.to_comp.comp
          (hl.comp (Computable.const ()) ((Computable.snd.comp hu2).pair (Computable.const 0)))
          (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
            (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 4)))))
      (Computable.list_all (Primrec.list_range.to_comp.comp (Computable.snd.comp hu2))
        (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd)
          (Computable.fst.comp Computable.fst))).to₂)
  · simp only [Bool.and_eq_true, FracCode.blt_iff, ENNReal.ofFracCode_add, hlval',
      ENNReal.ofFracCode_pow_half, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro ha
      have h1 := ENNReal.lt_add_right (chargedLfp_enum_ne_top hinj)
        (pow_ne_zero (a + 4) (by simp) : (2⁻¹ : ℝ≥0∞) ^ (a + 4) ≠ 0)
      obtain ⟨i, hi⟩ := iInf_lt_iff.1 (hux'.symm.le.trans_lt h1)
      rw [chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor_enum f), iSup_apply,
        ENNReal.iSup_add] at hi
      obtain ⟨s, hs⟩ := lt_iSup_iff.1 hi
      exact ⟨Nat.pair i s, by simpa [Nat.unpair_pair] using hs,
        fun k _ hk ↦ ha ⟨k, hk⟩⟩
    · rintro ⟨n, hn, hall⟩ ⟨k, rfl⟩
      have hk : n.unpair.2 ≤ k := not_lt.1 fun hlt ↦ hall k hlt rfl
      exact absurd (((iterate_enum_add_le_chargedLfp hinj hk).trans
        (hux'.le.trans (iInf_le _ _))).trans_lt hn) (lt_irrefl _)

end Enum

/-! ### An injective enumeration built from halting -/

/-- **An injective enumeration built from halting**: the stage `k`, read as a pair of a code
number `e` and a step count `t`, is sent to `2e` when the code `e` halts on input `0` within
`t + 1` steps and not within `t`, and to `2k + 1` otherwise. -/
def haltEnum (k : ℕ) : ℕ :=
  bif halted (Denumerable.ofNat Code k.unpair.1) 0 (k.unpair.2 + 1) &&
    !halted (Denumerable.ofNat Code k.unpair.1) 0 k.unpair.2 then 2 * k.unpair.1 else 2 * k + 1

/-- **The enumeration `haltEnum` built from halting is primitive recursive.** -/
theorem primrec_haltEnum : Primrec haltEnum := by
  have hH : Primrec₂ fun e t : ℕ ↦ halted (Denumerable.ofNat Code e) 0 t :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))
  have h1 : Primrec fun k : ℕ ↦ k.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun k : ℕ ↦ k.unpair.2 := Primrec.snd.comp Primrec.unpair
  exact Primrec.cond (Primrec.and.comp (hH.comp h1 (Primrec.succ.comp h2))
    (Primrec.not.comp (hH.comp h1 h2))) (Primrec.nat_double.comp h1) Primrec.nat_double_succ

/-- **The enumeration `haltEnum` built from halting is injective.** -/
theorem injective_haltEnum : Function.Injective haltEnum := by
  intro k k' h
  unfold haltEnum at h
  cases h1 : halted (Denumerable.ofNat Code k.unpair.1) 0 (k.unpair.2 + 1) &&
    !halted (Denumerable.ofNat Code k.unpair.1) 0 k.unpair.2 <;>
  cases h2 : halted (Denumerable.ofNat Code k'.unpair.1) 0 (k'.unpair.2 + 1) &&
    !halted (Denumerable.ofNat Code k'.unpair.1) 0 k'.unpair.2 <;>
  simp only [h1, h2, cond_true, cond_false] at h
  · omega
  · omega
  · omega
  · have he : k.unpair.1 = k'.unpair.1 := by omega
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [← he] at h2
    have ht : k.unpair.2 = k'.unpair.2 := by
      rcases Nat.lt_trichotomy k.unpair.2 k'.unpair.2 with hlt | heq | hlt
      · exact absurd (halted_mono hlt h1.1) (by simp [h2.2])
      · exact heq
      · exact absurd (halted_mono hlt h2.1) (by simp [h1.2])
    rw [← Nat.pair_unpair k, ← Nat.pair_unpair k', he, ht]

/-- The even numbers in the range of the enumeration are the doubles of the numbers of the codes
that halt on input `0`. -/
theorem mem_range_haltEnum_iff (c : Code) :
    2 * Encodable.encode c ∈ Set.range haltEnum ↔ (c.eval 0).Dom := by
  rw [← exists_halted_iff]
  constructor
  · rintro ⟨k, hk⟩
    unfold haltEnum at hk
    cases h1 : halted (Denumerable.ofNat Code k.unpair.1) 0 (k.unpair.2 + 1) &&
      !halted (Denumerable.ofNat Code k.unpair.1) 0 k.unpair.2 <;>
    simp only [h1, cond_true, cond_false] at hk
    · omega
    · have he : k.unpair.1 = Encodable.encode c := by omega
      rw [Bool.and_eq_true, he, Denumerable.ofNat_encode] at h1
      exact ⟨_, h1.1⟩
  · intro hex
    classical
    have hT := Nat.find_spec hex
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
        rw [h0] at hT
        exact absurd hT (by simp [halted, Code.evaln])
    have h2 : halted c 0 t = false := by simpa using Nat.find_min hex (m := t) (by omega)
    exact ⟨Nat.pair (Encodable.encode c) t, by
      simp [haltEnum, Nat.unpair_pair, Denumerable.ofNat_encode, ← ht, hT, h2]⟩

/-- **A solved charge that is not upper semicomputable**: on the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` with `a` charged `1`, the pass of `R_n` charged `2^{-(haltEnum n + 3)}`,
and the share profile `(1/(n+2)², (n+1)(n+3)/(n+2)²)`, the solved charge at `R_0` is not upper
semicomputable. -/
theorem not_isUpperSemicomputable_chargedLfp_haltEnum :
    ¬ ENNReal.IsUpperSemicomputable fun _ : Unit ↦
      passStop.chargedLfp (enumCharge haltEnum) enumShares 0 := fun h ↦
  ComputablePred.halting_problem_not_re 0
    ((show REPred fun c : Code ↦ 2 * Encodable.encode c ∉ Set.range haltEnum from
      Partrec.comp (rePred_notMem_range_of_isUpperSemicomputable primrec_haltEnum.to_comp
        injective_haltEnum h)
        (Primrec.nat_double.to_comp.comp Computable.encode)).of_eq
      fun c ↦ not_congr (mem_range_haltEnum_iff c))

/-- The charge along the enumeration built from halting has no floor: with a floor the solved
charge would be computable. -/
theorem not_hasChargeFloor_enumCharge_haltEnum :
    ¬ passStop.HasChargeFloor (enumCharge haltEnum) := fun hfl ↦
  not_isUpperSemicomputable_chargedLfp_haltEnum
    (((passStopComputablePresentation Unit).isComputable_chargedLfp
      (isComputableRow_enumCharge primrec_haltEnum.to_comp) isComputableRow_enumShares
      (fun _ ↦ isShareProfile_enumShares.1) (fun _ ↦ hfl)
      (fun _ R ↦ (isShareProfile_enumShares.2 R).le)).2.comp
        (Computable.id.pair (Computable.const 0)))

/-- **Rational data, no charge floor, a solved charge that is not a computable real**: the
pass/stop chain is productive; on its computable presentation the charge `enumCharge haltEnum`
and the shares `enumShares` are computable rows; the charge is positive with no floor; the
shares are a share profile; and the solved charge at `R_0` is finite, lower semicomputable and
not computable. -/
theorem chargedLfp_haltEnum_not_isComputable :
    passStop.Productive ∧
      (passStopComputablePresentation Unit).IsComputableRow
        (fun _ n b ↦ (enumCharge haltEnum n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation Unit).IsComputableRow (fun _ ↦ enumShares) ∧
      passStop.IsPositiveCharge (enumCharge haltEnum) ∧
      ¬ passStop.HasChargeFloor (enumCharge haltEnum) ∧
      passStop.IsShareProfile enumShares ∧
      passStop.chargedLfp (enumCharge haltEnum) enumShares 0 ≠ ⊤ ∧
      ENNReal.IsLowerSemicomputable (fun _ : Unit ↦
        passStop.chargedLfp (enumCharge haltEnum) enumShares 0) ∧
      ¬ ENNReal.IsComputable fun _ : Unit ↦
        passStop.chargedLfp (enumCharge haltEnum) enumShares 0 :=
  ⟨passStop_productive, isComputableRow_enumCharge primrec_haltEnum.to_comp,
    isComputableRow_enumShares, enumCharge_pos haltEnum, not_hasChargeFloor_enumCharge_haltEnum,
    isShareProfile_enumShares,
    chargedLfp_enum_ne_top injective_haltEnum,
    isLowerSemicomputable_chargedLfp_enum primrec_haltEnum.to_comp,
    fun h ↦ not_isUpperSemicomputable_chargedLfp_haltEnum h.2⟩

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
