/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChain
public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableMissingCentreWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.PricingMap

/-!
# Witness: every positive lower semicomputable real is the value of a solved charge

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the shares `(1/2, 1/2)`, the pricing step of a
level with stop charge `u` and pass charge `π` is the Möbius map
`t ↦ (2u·t + 2uπ)/(t + u + π)`. Given strictly increasing targets `T 0 < T 1 < …`, the first
positive, all below a bound `B`, the levels are chosen one after the other: level `N` takes as stop
charge the pull-back of `B` through the first `N` levels and the pass charge whose step sends `0`
to the pull-back of `T N`. The `(N+1)`-th iterate of the charged operator from zero at `R_0` is
then exactly `T N`, so the least fixed point at `R_0` is `⨆ N, T N`. The composite of the first
`N` levels is carried as four Möbius coefficients, so the charges are computed from codes of the
targets by a recursion on fraction codes: rational targets computable in a parameter give a
charge that is a computable row of the presented chain.

Applied to the increasing rational targets read from a lower semicomputable `x` with `0 < x < ∞`,
this shows that the values at a rule of a least fixed point that is a solved charge, on a presented
productive grammar, at a positive presented charge and a presented share profile, are exactly the
positive lower semicomputable reals.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.LowerSemicomputableValueWitness`.

* `mobiusEval`, `mobiusPullback`, `mobiusComposeStep` — a Möbius map with four real coefficients,
  its inverse, and the coefficients of its composite with one step of the chain.
* `targetState`, `targetStopCharge`, `targetPassCharge`, `targetCharge` — the composites, the
  stop and pass charges of each level, and the charge on the pass/stop chain built for targets
  `T` under a bound `B`.
* `targetStep`, `targetComp` — the real steps and their composites.
* `mobiusPullbackCode`, `passChargeOfCode`, `mobiusComposeStepCode`, `targetStepCode`,
  `targetStateCode`, `targetChargeCode` — the same recursion on fraction codes.
* `NamesState` — four codes name four reals.
* `runningMaxCode`, `increasingCode` — strictly increasing rational targets read from a sequence
  of codes.

## Main results

* `iterate_succ_targetCharge_zero` — for strictly increasing `T` with `0 < T 0` and every
  `T N < B`, the `(N+1)`-th iterate from zero at `R_0` is `T N`.
* `chargedLfp_targetCharge_zero` — under the same hypotheses the least fixed point is a solved
  charge and its value at `R_0` is `⨆ N, T N`.
* `targetCharge_spec` — the recursive rational data builder: over a coded parameter, with the
  targets and the bound named by computable fraction codes, the charge is positive and a
  computable row of the presented pass/stop chain, and the conclusions above hold for every
  parameter.
* `exists_chargedLfp_eq_of_isLowerSemicomputable` — every lower semicomputable `x` with
  `0 < x < ∞` is the value at `R_0` of the least fixed point, a solved charge, of the presented
  pass/stop chain at the shares `(1/2, 1/2)` and a positive charge that is a computable row.
* `isLowerSemicomputable_iff_exists_chargedLfp_eq` — for `0 < x < ∞`: `x` is lower
  semicomputable iff it is the value at a rule of the least fixed point, a solved charge, of a
  computably presented productive countable skeleton at a positive charge and a share profile
  that are computable rows. The upper bound is
  `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge`,
  which holds on every computably presented skeleton.

## Modeling decisions

* **Real numbers for the algebra, codes for the computation.** The construction is defined twice,
  on reals (where the Möbius identities are field computations) and on fraction codes (where it
  is computable); `namesState_targetStateCode` shows that the codes name the reals through
  `ENNReal.ofReal`.
* **Targets.** The targets are strictly increasing with a positive first term so that each pass
  charge is positive; the bound `B` keeps the value at `∞` of every composite above every
  target, so each target has a pull-back. A lower semicomputable `x` is read as the constant
  family at it over `Unit`, as `ENNReal.IsLowerSemicomputable` is stated for families.
* **The solved charge.** The value attained is that of the least fixed point `chargedLfp`; it
  is shown to be a solved charge (finite and positive at every rule) by
  `CountableSkeleton.isSolvedCharge_chargedLfp` on the productive chain.

## Scope

* The attaining grammars are witness grammars: pass/stop chains with one reference in the pass
  production, at the shares `(1/2, 1/2)`.
* No charge floor is assumed or claimed for the chain built here; the statements are about the
  least fixed point.
* The construction is uniform in a parameter only given the bound `B` as a code computable in
  the parameter; the single-value statements choose `B` and the positive rational below `x`
  without a computation.

## Tags

countable skeleton, pass/stop chain, solved charge, lower semicomputable, computable
presentation, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LowerSemicomputableValueWitness

open EqualShareChainWitness

/-! ### Möbius maps with four real coefficients -/

/-- **The Möbius map with coefficients `M = (a, b, e, d)`**: `t ↦ (a·t + b)/(e·t + d)`, with value
`0` where `e·t + d = 0`. -/
def mobiusEval (M : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ := (M.1 * t + M.2.1) / (M.2.2.1 * t + M.2.2.2)

/-- **The pull-back of a value through the Möbius map** `M = (a, b, e, d)`:
`y ↦ (y·d − b)/(a − y·e)`, with value `0` where `a = y·e`. It inverts the map at a positive
determinant and `y·e < a` (`mobiusEval_mobiusPullback`). -/
def mobiusPullback (M : ℝ × ℝ × ℝ × ℝ) (y : ℝ) : ℝ :=
  (y * M.2.2.2 - M.2.1) / (M.1 - y * M.2.2.1)

/-- **The coefficients of `M ∘ f`** for the step `f(t) = (2u·t + 2uπ)/(t + u + π)` of a pass/stop
level at the shares `(1/2, 1/2)`, stop charge `u` and pass charge `π`. -/
def mobiusComposeStep (M : ℝ × ℝ × ℝ × ℝ) (u π : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (2 * M.1 * u + M.2.1, 2 * M.1 * u * π + M.2.1 * (u + π), 2 * M.2.2.1 * u + M.2.2.2,
    2 * M.2.2.1 * u * π + M.2.2.2 * (u + π))

/-- **The pass charge with a given value at zero**: at stop charge `u`, the pass charge
`r·u/(2u − r)` makes the step at the shares `(1/2, 1/2)` take the value `r` at `0` when `0 < r < u`
(`passChargeOf_pos_and_eq`); it is `0` where `r = 2u`. -/
def passChargeOf (u r : ℝ) : ℝ := r * u / (2 * u - r)

/-- **The composite of the first `N` levels** of the chain built for the targets `T` under the bound
`B`, as four Möbius coefficients: level `N` has stop charge the pull-back of `B` and the pass charge
`passChargeOf` of the pull-backs of `B` and `T N`. That step sends `0` to the pull-back of `T N`
when `T` is strictly increasing, `0 < T 0` and every `T n < B` (`targetCharge_pos_and_eval`). -/
def targetState (T : ℕ → ℝ) (B : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 0, 0, 1)
  | N + 1 => mobiusComposeStep (targetState T B N) (mobiusPullback (targetState T B N) B)
      (passChargeOf (mobiusPullback (targetState T B N) B)
        (mobiusPullback (targetState T B N) (T N)))

/-- **The stop charge of level `N`** of the chain built for the targets `T` under `B`. -/
def targetStopCharge (T : ℕ → ℝ) (B : ℝ) (N : ℕ) : ℝ := mobiusPullback (targetState T B N) B

/-- **The pass charge of level `N`** of the chain built for the targets `T` under `B`. -/
def targetPassCharge (T : ℕ → ℝ) (B : ℝ) (N : ℕ) : ℝ :=
  passChargeOf (targetStopCharge T B N) (mobiusPullback (targetState T B N) (T N))

/-- The composite after level `N` is the old composite followed by the step of level `N`. -/
theorem targetState_succ (T : ℕ → ℝ) (B : ℝ) (N : ℕ) :
    targetState T B (N + 1) = mobiusComposeStep (targetState T B N) (targetStopCharge T B N)
      (targetPassCharge T B N) := rfl

/-- The step at the shares `(1/2, 1/2)`, stop charge `u`, pass charge `π`, one reference, is
`(2u·t + 2uπ)/(t + u + π)` at `u, π > 0` and `t ≥ 0`. -/
theorem passStopStep_half_eq {u π t : ℝ} (hu : 0 < u) (hπ : 0 < π) (ht : 0 ≤ t) :
    passStopStep ((2 : ℝ)⁻¹ / u) 2⁻¹ π 1 t = (2 * u * t + 2 * u * π) / (t + u + π) := by
  unfold passStopStep
  have h1 : 0 < π + 1 * t := by linarith
  field_simp
  ring

/-- **The invariant of the construction** at level `N`: coefficients `a, d > 0` and `b, e ≥ 0`, the
value at `∞` above `B`, a positive determinant and the value at `0` below the target `T N`. -/
def StateInv (T : ℕ → ℝ) (B : ℝ) (N : ℕ) (M : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < M.1 ∧ 0 ≤ M.2.1 ∧ 0 ≤ M.2.2.1 ∧ 0 < M.2.2.2 ∧ B * M.2.2.1 < M.1 ∧
    0 < M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ∧ M.2.1 < T N * M.2.2.2

/-- **The pull-back inverts the Möbius map** at a positive determinant, below the value at `∞`. -/
theorem mobiusEval_mobiusPullback {M : ℝ × ℝ × ℝ × ℝ} {y : ℝ}
    (hdet : 0 < M.1 * M.2.2.2 - M.2.1 * M.2.2.1) (hy : y * M.2.2.1 < M.1) :
    mobiusEval M (mobiusPullback M y) = y := by
  obtain ⟨a, b, e, d⟩ := M
  simp only at hdet hy ⊢
  unfold mobiusEval mobiusPullback
  have h1 : a - y * e ≠ 0 := by linarith
  have h2 : e * ((y * d - b) / (a - y * e)) + d = (a * d - b * e) / (a - y * e) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have h3 : a * ((y * d - b) / (a - y * e)) + b = y * (a * d - b * e) / (a - y * e) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [h2, h3]
  field_simp

/-- **The coefficients of `M ∘ f` evaluate to `M ∘ f`** for `M = (a, b, e, d)` with `e ≥ 0` and
`d > 0` and the step `f(t) = (2u·t + 2uπ)/(t + u + π)`, at `u, π > 0` and `t ≥ 0`. -/
theorem mobiusEval_mobiusComposeStep {M : ℝ × ℝ × ℝ × ℝ} {u π t : ℝ} (he : 0 ≤ M.2.2.1)
    (hd : 0 < M.2.2.2) (hu : 0 < u) (hπ : 0 < π) (ht : 0 ≤ t) :
    mobiusEval (mobiusComposeStep M u π) t =
      mobiusEval M ((2 * u * t + 2 * u * π) / (t + u + π)) := by
  obtain ⟨a, b, e, d⟩ := M
  simp only at he hd ⊢
  unfold mobiusEval mobiusComposeStep
  have h1 : 0 < t + u + π := by linarith
  have h2 : 0 < e * ((2 * u * t + 2 * u * π) / (t + u + π)) + d := by positivity
  rw [eq_div_iff h2.ne']
  field_simp
  ring

/-- At a stop charge `u > r > 0` the pass charge `r·u/(2u − r)` is positive and the step sends
`0` to `r`. -/
theorem passChargeOf_pos_and_eq {u r : ℝ} (hr : 0 < r) (hru : r < u) :
    0 < passChargeOf u r ∧
      (2 * u * 0 + 2 * u * passChargeOf u r) / (0 + u + passChargeOf u r) = r := by
  unfold passChargeOf
  have hu : 0 < u := hr.trans hru
  have h2 : 0 < 2 * u - r := by linarith
  refine ⟨by positivity, ?_⟩
  have h3 : 0 < 0 + u + r * u / (2 * u - r) := by positivity
  rw [div_eq_iff h3.ne']
  field_simp
  ring

/-- **One level of the construction.** Under the invariant at `N`, with `T N < T (N+1)` and
`T N < B`: the pull-backs `r` of `T N` and `u` of `B` satisfy `0 < r < u`, the composite after
the new level satisfies the invariant at `N + 1`, and the old composite sends `r` to `T N`. -/
theorem stateInv_step {T : ℕ → ℝ} {B : ℝ} {N : ℕ} {M : ℝ × ℝ × ℝ × ℝ}
    (hT : T N < T (N + 1)) (hB : T N < B) (h : StateInv T B N M) :
    0 < mobiusPullback M (T N) ∧ mobiusPullback M (T N) < mobiusPullback M B ∧
      StateInv T B (N + 1) (mobiusComposeStep M (mobiusPullback M B)
        (passChargeOf (mobiusPullback M B) (mobiusPullback M (T N)))) ∧
      mobiusEval M (mobiusPullback M (T N)) = T N := by
  obtain ⟨ha, hb, he, hd, hBe, hdet, hbT⟩ := h
  have hTe : T N * M.2.2.1 < M.1 :=
    (mul_le_mul_of_nonneg_right hB.le he).trans_lt hBe
  have hr : 0 < mobiusPullback M (T N) := by
    unfold mobiusPullback; apply div_pos <;> linarith
  have hru : mobiusPullback M (T N) < mobiusPullback M B := by
    unfold mobiusPullback
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hB) hdet]
  set r := mobiusPullback M (T N) with hrdef
  set u := mobiusPullback M B with hudef
  have hu : 0 < u := hr.trans hru
  obtain ⟨hπ, hπr⟩ := passChargeOf_pos_and_eq hr hru
  set π := passChargeOf u r
  have hev : mobiusEval M r = T N := mobiusEval_mobiusPullback hdet hTe
  have huB : B * M.2.2.2 - M.2.1 = u * (M.1 - B * M.2.2.1) := by
    rw [hudef]; unfold mobiusPullback
    rw [div_mul_cancel₀ _ (by linarith)]
  refine ⟨hr, hru, ?_, hev⟩
  have hd' : 0 < 2 * M.2.2.1 * u * π + M.2.2.2 * (u + π) := by positivity
  have hval : mobiusEval (mobiusComposeStep M u π) 0 = T N := by
    rw [mobiusEval_mobiusComposeStep he hd hu hπ le_rfl, hπr, hev]
  have hb' : 2 * M.1 * u * π + M.2.1 * (u + π) =
      T N * (2 * M.2.2.1 * u * π + M.2.2.2 * (u + π)) := by
    unfold mobiusEval mobiusComposeStep at hval
    simp only [mul_zero, zero_add] at hval
    rw [div_eq_iff hd'.ne'] at hval
    exact hval
  simp only [StateInv, mobiusComposeStep]
  refine ⟨by positivity, by positivity, by positivity, hd', ?_, ?_, ?_⟩
  · nlinarith [mul_pos hu (sub_pos.mpr hBe)]
  · have : (2 * M.1 * u + M.2.1) * (2 * M.2.2.1 * u * π + M.2.2.2 * (u + π)) -
        (2 * M.1 * u * π + M.2.1 * (u + π)) * (2 * M.2.2.1 * u + M.2.2.2) =
        2 * u ^ 2 * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) := by ring
    rw [this]; positivity
  · rw [hb']
    exact mul_lt_mul_of_pos_right hT hd'

/-- **The invariant holds at every level** for strictly increasing targets, the first positive,
all below `B`. -/
theorem stateInv_targetState {T : ℕ → ℝ} {B : ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    (hB : ∀ N, T N < B) (N : ℕ) : StateInv T B N (targetState T B N) := by
  induction N with
  | zero =>
    simp only [StateInv, targetState]
    refine ⟨one_pos, le_rfl, le_rfl, one_pos, by simp, by simp, by simpa using hT0⟩
  | succ N ih =>
    exact (stateInv_step (hT (Nat.lt_succ_self N)) (hB N) ih).2.2.1

/-- **The charges of level `N` are positive and level `N` sends `0` to a point the first `N` levels
send to `T N`.** Here the targets `T` are strictly increasing, `0 < T 0`, and every `T N` is below
the bound `B`. -/
theorem targetCharge_pos_and_eval {T : ℕ → ℝ} {B : ℝ} (hT0 : 0 < T 0) (hT : StrictMono T)
    (hB : ∀ N, T N < B) (N : ℕ) :
    0 < targetStopCharge T B N ∧ 0 < targetPassCharge T B N ∧
      mobiusEval (targetState T B N)
        ((2 * targetStopCharge T B N * 0 + 2 * targetStopCharge T B N * targetPassCharge T B N) /
          (0 + targetStopCharge T B N + targetPassCharge T B N)) = T N := by
  obtain ⟨hr, hru, -, hev⟩ :=
    stateInv_step (hT (Nat.lt_succ_self N)) (hB N) (stateInv_targetState hT0 hT hB N)
  obtain ⟨hπ, hπr⟩ := passChargeOf_pos_and_eq hr hru
  exact ⟨hr.trans hru, hπ, by rw [targetPassCharge, targetStopCharge, hπr, hev]⟩

/-! ### The chain -/

/-- **The charge of the chain built for the targets `T` under `B`**: on the pass/stop chain, the
terminal production of `R_n` is charged `targetStopCharge T B n` and the pass
`targetPassCharge T B n`, a negative value being read as `0`. -/
def targetCharge (T : ℕ → ℝ) (B : ℝ) : ∀ n, passStop.Production n → ℝ≥0 := fun n b =>
  if b then (targetPassCharge T B n).toNNReal else (targetStopCharge T B n).toNNReal

/-- **The real step of level `n`** of the chain built for `T` under `B`, at the shares
`(1/2, 1/2)`. -/
def targetStep (T : ℕ → ℝ) (B : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  passStopStep ((2 : ℝ)⁻¹ / targetStopCharge T B n) 2⁻¹ (targetPassCharge T B n) 1 t

/-- **The composite of the real steps of levels `n, …, n + N − 1`**, applied to `t`. -/
def targetComp (T : ℕ → ℝ) (B : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, t => t
  | N + 1, t => targetComp T B n N (targetStep T B (n + N) t)

section Chain

variable {T : ℕ → ℝ} {B : ℝ} (hT0 : 0 < T 0) (hT : StrictMono T) (hB : ∀ N, T N < B)

include hT0 hT hB

/-- The steps of the chain built for `T` under `B` are positive on `[0, ∞)`. Here `T` is strictly
increasing, `0 < T 0` and every `T N < B`. -/
theorem targetStep_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < targetStep T B n t := by
  obtain ⟨hu, hπ, -⟩ := targetCharge_pos_and_eval hT0 hT hB n
  exact passStopStep_pos (by positivity) (by norm_num) (by positivity)

/-- The composites of the steps are nonnegative on `[0, ∞)`. Here the targets `T` are strictly
increasing, `0 < T 0`, and every `T N` is below the bound `B`. -/
theorem targetComp_nonneg (n N : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ targetComp T B n N t := by
  induction N generalizing t with
  | zero => exact ht
  | succ N ih => exact ih (targetStep_pos hT0 hT hB _ ht).le

omit hT0 hT hB in
/-- The step of level `n` after the composite of levels `n + 1, …, n + N` is the composite of
levels `n, …, n + N`. -/
theorem targetStep_targetComp (n N : ℕ) (t : ℝ) :
    targetStep T B n (targetComp T B (n + 1) N t) = targetComp T B n (N + 1) t := by
  induction N generalizing t with
  | zero => simp [targetComp]
  | succ N ih =>
    rw [targetComp, ih, targetComp, targetComp, show n + 1 + N = n + (N + 1) by omega]
    rfl

/-- **The iterates from zero of the charged operator of the pass/stop chain**, at the charge built
for `T` under `B` and the shares `(1/2, 1/2)`, are the real composites of the steps. Here `T` is
strictly increasing, `0 < T 0` and every `T N < B`. -/
theorem iterate_targetCharge (N n : ℕ) :
    (passStop.chargedPhiAtShares (targetCharge T B) halfShares)^[N] 0 n =
      ENNReal.ofReal (targetComp T B n N 0) := by
  induction N generalizing n with
  | zero => simp [targetComp]
  | succ N ih =>
    obtain ⟨hu, hπ, -⟩ := targetCharge_pos_and_eval hT0 hT hB n
    rw [Function.iterate_succ_apply', chain_chargedPhiAtShares_apply, ih (n + 1),
      chainPricingStep_passStop_ofReal (fun _ => rfl) ?_ ?_ n
        (targetComp_nonneg hT0 hT hB _ _ le_rfl), ← targetStep_targetComp]
    · congr 2 <;> simp [targetCharge, halfShares, Real.coe_toNNReal _ hu.le,
        Real.coe_toNNReal _ hπ.le]
    · intro j b
      obtain ⟨hu, hπ, -⟩ := targetCharge_pos_and_eval hT0 hT hB j
      cases b <;> simp [targetCharge, hu, hπ]
    · intro j b
      exact ⟨by simp [halfShares], by simp [halfShares]⟩

/-- **The Möbius coefficients compute the composite**: `targetState T B N` evaluates to the
composite of the steps of levels `0, …, N − 1` on `[0, ∞)`. Here the targets `T` are strictly
increasing, `0 < T 0`, and every `T N` is below the bound `B`. -/
theorem mobiusEval_targetState (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mobiusEval (targetState T B N) t = targetComp T B 0 N t := by
  induction N generalizing t with
  | zero => simp [mobiusEval, targetState, targetComp]
  | succ N ih =>
    obtain ⟨hu, hπ, -⟩ := targetCharge_pos_and_eval hT0 hT hB N
    obtain ⟨-, -, he, hd, -⟩ := stateInv_targetState hT0 hT hB N
    rw [targetState_succ, mobiusEval_mobiusComposeStep he hd hu hπ ht, targetComp, zero_add,
      ← ih (targetStep_pos hT0 hT hB N ht).le, targetStep, passStopStep_half_eq hu hπ ht]

/-- **The iterates from zero hit the targets**: on the pass/stop chain, at the charge built for `T`
under `B` and the shares `(1/2, 1/2)`, the `(N+1)`-th iterate of the charged operator from zero at
`R_0` is `T N`. Here `T` is strictly increasing, `0 < T 0` and every `T N < B`. -/
theorem iterate_succ_targetCharge_zero (N : ℕ) :
    (passStop.chargedPhiAtShares (targetCharge T B) halfShares)^[N + 1] 0 0 =
      ENNReal.ofReal (T N) := by
  obtain ⟨hu, hπ, hev⟩ := targetCharge_pos_and_eval hT0 hT hB N
  rw [iterate_targetCharge hT0 hT hB, targetComp, zero_add,
    ← mobiusEval_targetState hT0 hT hB N (targetStep_pos hT0 hT hB N le_rfl).le, targetStep,
    passStopStep_half_eq hu hπ le_rfl, hev]

/-- The charge built for `T` under `B` on the pass/stop chain is positive. Here `T` is strictly
increasing, `0 < T 0` and every `T N < B`. -/
theorem isPositiveCharge_targetCharge : passStop.IsPositiveCharge (targetCharge T B) := by
  intro n b
  obtain ⟨hu, hπ, -⟩ := targetCharge_pos_and_eval hT0 hT hB n
  cases b <;> simp [targetCharge, hu, hπ]

/-- The pass/stop chain, at the charge built for `T` under `B` and the shares `(1/2, 1/2)`, has a
positive rule floor. Here `T` is strictly increasing, `0 < T 0` and every `T N < B`. -/
theorem hasPositiveRuleFloor_targetCharge :
    passStop.HasPositiveRuleFloor (targetCharge T B) halfShares := by
  intro n
  have h := isPositiveCharge_targetCharge hT0 hT hB n
  change ∑' b : Bool, halfShares n b / (targetCharge T B n b : ℝ≥0∞) ≠ ⊤
  rw [tsum_bool]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by simp [halfShares])
    (ENNReal.coe_ne_zero.mpr (h false).ne'), ENNReal.div_ne_top (by simp [halfShares])
    (ENNReal.coe_ne_zero.mpr (h true).ne')⟩

/-- **The least fixed point at `R_0` is the supremum of the targets**, and it is a solved charge of
the pass/stop chain, at the charge built for `T` under `B` and the shares `(1/2, 1/2)`. Here `T` is
strictly increasing, `0 < T 0` and every `T N < B`. -/
theorem chargedLfp_targetCharge_zero :
    passStop.IsSolvedCharge (targetCharge T B) halfShares
        (passStop.chargedLfp (targetCharge T B) halfShares) ∧
      passStop.chargedLfp (targetCharge T B) halfShares 0 = ⨆ N, ENNReal.ofReal (T N) := by
  have hRF := hasPositiveRuleFloor_targetCharge hT0 hT hB
  refine ⟨isSolvedCharge_chargedLfp passStop_productive
    (fun n b => ⟨by simp [halfShares], by simp [halfShares]⟩) hRF, ?_⟩
  rw [chargedLfp_eq_iSup_iterate hRF, iSup_apply]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
  · cases N with
    | zero => simp
    | succ N =>
      rw [iterate_succ_targetCharge_zero hT0 hT hB]
      exact le_iSup (fun N => ENNReal.ofReal (T N)) N
  · rw [← iterate_succ_targetCharge_zero hT0 hT hB]
    exact le_iSup (fun N => (passStop.chargedPhiAtShares (targetCharge T B) halfShares)^[N] 0 0)
      (N + 1)

end Chain

/-! ### Fraction codes of the construction -/

/-- **The code of the pull-back** `(y·d − b)/(a − y·e)`, on fraction codes, the differences
truncated at `0`; over a zero denominator the code names `∞`, or `0` at a zero numerator. -/
def mobiusPullbackCode (M : FracCode × FracCode × FracCode × FracCode) (y : FracCode) :
    FracCode :=
  FracCode.div (FracCode.sub (FracCode.mul y M.2.2.2) M.2.1)
    (FracCode.sub M.1 (FracCode.mul y M.2.2.1))

/-- **The code of the pass charge** `r·u/(2u − r)`, on fraction codes, the difference truncated at
`0`; over a zero denominator the code names `∞`, or `0` at a zero numerator. -/
def passChargeOfCode (u r : FracCode) : FracCode :=
  FracCode.div (FracCode.mul r u) (FracCode.sub (FracCode.mul (FracCode.ofNat 2) u) r)

/-- **The code of the coefficients of `M ∘ f`**, on fraction codes. -/
def mobiusComposeStepCode (M : FracCode × FracCode × FracCode × FracCode) (u π : FracCode) :
    FracCode × FracCode × FracCode × FracCode :=
  (FracCode.add (FracCode.mul (FracCode.mul (FracCode.ofNat 2) M.1) u) M.2.1,
    FracCode.add (FracCode.mul (FracCode.mul (FracCode.mul (FracCode.ofNat 2) M.1) u) π)
      (FracCode.mul M.2.1 (FracCode.add u π)),
    FracCode.add (FracCode.mul (FracCode.mul (FracCode.ofNat 2) M.2.2.1) u) M.2.2.2,
    FracCode.add (FracCode.mul (FracCode.mul (FracCode.mul (FracCode.ofNat 2) M.2.2.1) u) π)
      (FracCode.mul M.2.2.2 (FracCode.add u π)))

/-- **The step of the construction on codes**: from the codes of the composite and of the
target and the bound, the codes of the composite after the next level. -/
def targetStepCode (t b : FracCode) (M : FracCode × FracCode × FracCode × FracCode) :
    FracCode × FracCode × FracCode × FracCode :=
  mobiusComposeStepCode M (mobiusPullbackCode M b)
    (passChargeOfCode (mobiusPullbackCode M b) (mobiusPullbackCode M t))

/-- **The codes of the composite of the first `N` levels**, from the codes `Tc` of the targets
and `Bc` of the bound. -/
def targetStateCode (Tc : ℕ → FracCode) (Bc : FracCode) :
    ℕ → FracCode × FracCode × FracCode × FracCode
  | 0 => (FracCode.ofNat 1, FracCode.ofNat 0, FracCode.ofNat 0, FracCode.ofNat 1)
  | N + 1 => targetStepCode (Tc N) Bc (targetStateCode Tc Bc N)

/-- **The code of the charge** of the production at position `i` of `R_n`: the stop charge at
position `0`, the pass charge elsewhere. -/
def targetChargeCode (Tc : ℕ → FracCode) (Bc : FracCode) (q : ℕ × ℕ) : FracCode :=
  bif decide (q.2 = 0) then mobiusPullbackCode (targetStateCode Tc Bc q.1) Bc
  else passChargeOfCode (mobiusPullbackCode (targetStateCode Tc Bc q.1) Bc)
    (mobiusPullbackCode (targetStateCode Tc Bc q.1) (Tc q.1))

/-- The code of the pull-back is primitive recursive. -/
theorem primrec₂_mobiusPullbackCode : Primrec₂ mobiusPullbackCode := by
  have a : Primrec fun x : (FracCode × FracCode × FracCode × FracCode) × FracCode ↦ x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (FracCode × FracCode × FracCode × FracCode) × FracCode ↦ x.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have e : Primrec fun x : (FracCode × FracCode × FracCode × FracCode) × FracCode ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have d : Primrec fun x : (FracCode × FracCode × FracCode × FracCode) × FracCode ↦ x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact FracCode.primrec₂_div.comp
    (FracCode.primrec₂_sub.comp (FracCode.primrec₂_mul.comp Primrec.snd d) b)
    (FracCode.primrec₂_sub.comp a (FracCode.primrec₂_mul.comp Primrec.snd e))

/-- The code of the pass charge is primitive recursive. -/
theorem primrec₂_passChargeOfCode : Primrec₂ passChargeOfCode :=
  FracCode.primrec₂_div.comp (FracCode.primrec₂_mul.comp Primrec.snd Primrec.fst)
    (FracCode.primrec₂_sub.comp
      (FracCode.primrec₂_mul.comp (Primrec.const _) Primrec.fst) Primrec.snd)

/-- The step of the construction on codes is primitive recursive. -/
theorem primrec_targetStepCode :
    Primrec fun x : (FracCode × FracCode) × FracCode × FracCode × FracCode × FracCode ↦
      targetStepCode x.1.1 x.1.2 x.2 := by
  have M : Primrec fun x : (FracCode × FracCode) × FracCode × FracCode × FracCode × FracCode ↦
      x.2 := Primrec.snd
  have u := primrec₂_mobiusPullbackCode.comp M (Primrec.snd.comp Primrec.fst)
  have r := primrec₂_mobiusPullbackCode.comp M (Primrec.fst.comp Primrec.fst)
  have π := primrec₂_passChargeOfCode.comp u r
  have a := Primrec.fst.comp M
  have b := Primrec.fst.comp (Primrec.snd.comp M)
  have e := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp M))
  have d := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp M))
  have two := (Primrec.const (FracCode.ofNat 2) :
    Primrec fun _ : (FracCode × FracCode) × FracCode × FracCode × FracCode × FracCode ↦ _)
  have m := FracCode.primrec₂_mul
  have ad := FracCode.primrec₂_add
  exact (ad.comp (m.comp (m.comp two a) u) b).pair
    ((ad.comp (m.comp (m.comp (m.comp two a) u) π) (m.comp b (ad.comp u π))).pair
    ((ad.comp (m.comp (m.comp two e) u) d).pair
    (ad.comp (m.comp (m.comp (m.comp two e) u) π) (m.comp d (ad.comp u π)))))

/-- **The codes of the composites are computable** jointly in a parameter and the level, for
codes of the targets and of the bound computable in the parameter. -/
theorem computable₂_targetStateCode {α : Type*} [Primcodable α] {Tc : α → ℕ → FracCode}
    {Bc : α → FracCode} (hTc : Computable₂ Tc) (hBc : Computable Bc) :
    Computable₂ fun a N ↦ targetStateCode (Tc a) (Bc a) N := by
  have hh : Computable₂ fun (a : α) (q : ℕ × FracCode × FracCode × FracCode × FracCode) ↦
      targetStepCode (Tc a q.1) (Bc a) q.2 :=
    (primrec_targetStepCode.to_comp.comp
      ((hTc.comp Computable.fst (Computable.fst.comp Computable.snd)).pair
        (hBc.comp Computable.fst) |>.pair (Computable.snd.comp Computable.snd))).to₂
  exact (Computable.nat_rec Computable.snd (Computable.const _) (hh.comp
    (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq fun q ↦ by
      obtain ⟨a, N⟩ := q
      induction N with
      | zero => rfl
      | succ N ih => exact congrArg (targetStepCode (Tc a N) (Bc a)) ih

section Names

open ENNReal

variable {c d : FracCode} {x y : ℝ}

/-- Codes of nonnegative reals add to a code of the sum. -/
theorem ofFracCode_add_eq_ofReal (hc : ofFracCode c = .ofReal x) (hd : ofFracCode d = .ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ofFracCode (FracCode.add c d) = .ofReal (x + y) := by
  rw [ofFracCode_add, hc, hd, ENNReal.ofReal_add hx hy]

/-- Codes of reals, the first nonnegative, multiply to a code of the product. -/
theorem ofFracCode_mul_eq_ofReal (hc : ofFracCode c = .ofReal x) (hd : ofFracCode d = .ofReal y)
    (hx : 0 ≤ x) : ofFracCode (FracCode.mul c d) = .ofReal (x * y) := by
  rw [ofFracCode_mul, hc, hd, ENNReal.ofReal_mul hx]

/-- The truncated difference of codes of `x` and of `y ≥ 0` names the difference `x − y` read
through `ENNReal.ofReal`. -/
theorem ofFracCode_sub_eq_ofReal (hc : ofFracCode c = .ofReal x) (hd : ofFracCode d = .ofReal y)
    (hy : 0 ≤ y) : ofFracCode (FracCode.sub c d) = .ofReal (x - y) := by
  rw [ofFracCode_sub, hc, hd, ENNReal.ofReal_sub _ hy]

/-- Codes of reals divide to a code of the quotient by a positive real. -/
theorem ofFracCode_div_eq_ofReal (hc : ofFracCode c = .ofReal x) (hd : ofFracCode d = .ofReal y)
    (hy : 0 < y) : ofFracCode (FracCode.div c d) = .ofReal (x / y) := by
  rw [ofFracCode_div, hc, hd, ENNReal.ofReal_div_of_pos hy]

/-- The code of a natural number names it. -/
theorem ofFracCode_ofNat_eq_ofReal (n : ℕ) : ofFracCode (FracCode.ofNat n) = .ofReal n := by
  rw [ofFracCode_ofNat, ENNReal.ofReal_natCast]

/-- **Four codes name four reals**, component by component, through `ENNReal.ofReal`. -/
def NamesState (Mc : FracCode × FracCode × FracCode × FracCode) (M : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ofFracCode Mc.1 = .ofReal M.1 ∧ ofFracCode Mc.2.1 = .ofReal M.2.1 ∧
    ofFracCode Mc.2.2.1 = .ofReal M.2.2.1 ∧ ofFracCode Mc.2.2.2 = .ofReal M.2.2.2

/-- **The code of the pull-back names the pull-back** at codes naming `M = (a, b, e, d)` and `x`,
with `x, b, e ≥ 0` and a positive denominator `a − x·e`. -/
theorem ofFracCode_mobiusPullbackCode {Mc : FracCode × FracCode × FracCode × FracCode}
    {M : ℝ × ℝ × ℝ × ℝ} (h : NamesState Mc M) (hc : ofFracCode c = .ofReal x) (hx : 0 ≤ x)
    (hb : 0 ≤ M.2.1) (he : 0 ≤ M.2.2.1) (hD : 0 < M.1 - x * M.2.2.1) :
    ofFracCode (mobiusPullbackCode Mc c) = .ofReal (mobiusPullback M x) :=
  ofFracCode_div_eq_ofReal (ofFracCode_sub_eq_ofReal (ofFracCode_mul_eq_ofReal hc h.2.2.2 hx) h.2.1
    hb) (ofFracCode_sub_eq_ofReal h.1 (ofFracCode_mul_eq_ofReal hc h.2.2.1 hx)
    (mul_nonneg hx he)) hD

/-- **The code of the pass charge names the pass charge** at `0 < r < u`. -/
theorem ofFracCode_passChargeOfCode {u r : ℝ} (hc : ofFracCode c = .ofReal u)
    (hd : ofFracCode d = .ofReal r) (hr : 0 < r) (hru : r < u) :
    ofFracCode (passChargeOfCode c d) = .ofReal (passChargeOf u r) :=
  ofFracCode_div_eq_ofReal (ofFracCode_mul_eq_ofReal hd hc hr.le)
    (ofFracCode_sub_eq_ofReal (ofFracCode_mul_eq_ofReal (ofFracCode_ofNat_eq_ofReal 2) hc
      (by norm_num)) hd hr.le) (by linarith)

/-- **The code of the composite names the composite** at nonnegative coefficients and charges. -/
theorem namesState_mobiusComposeStepCode {Mc : FracCode × FracCode × FracCode × FracCode}
    {M : ℝ × ℝ × ℝ × ℝ} {u π : ℝ} (h : NamesState Mc M) (hc : ofFracCode c = .ofReal u)
    (hd : ofFracCode d = .ofReal π) (ha : 0 ≤ M.1) (hb : 0 ≤ M.2.1) (he : 0 ≤ M.2.2.1)
    (hdd : 0 ≤ M.2.2.2) (hu : 0 ≤ u) (hπ : 0 ≤ π) :
    NamesState (mobiusComposeStepCode Mc c d) (mobiusComposeStep M u π) := by
  have two := ofFracCode_ofNat_eq_ofReal 2
  have h2 : (0 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hup := ofFracCode_add_eq_ofReal hc hd hu hπ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mobiusComposeStepCode, mobiusComposeStep]
  · have := ofFracCode_add_eq_ofReal (ofFracCode_mul_eq_ofReal
      (ofFracCode_mul_eq_ofReal two h.1 h2) hc (by positivity)) h.2.1 (by positivity) hb
    simpa using this
  · have := ofFracCode_add_eq_ofReal (ofFracCode_mul_eq_ofReal (ofFracCode_mul_eq_ofReal
      (ofFracCode_mul_eq_ofReal two h.1 h2) hc (by positivity)) hd (by positivity))
      (ofFracCode_mul_eq_ofReal h.2.1 hup hb) (by positivity) (by positivity)
    simpa using this
  · have := ofFracCode_add_eq_ofReal (ofFracCode_mul_eq_ofReal
      (ofFracCode_mul_eq_ofReal two h.2.2.1 h2) hc (by positivity)) h.2.2.2 (by positivity) hdd
    simpa using this
  · have := ofFracCode_add_eq_ofReal (ofFracCode_mul_eq_ofReal (ofFracCode_mul_eq_ofReal
      (ofFracCode_mul_eq_ofReal two h.2.2.1 h2) hc (by positivity)) hd (by positivity))
      (ofFracCode_mul_eq_ofReal h.2.2.2 hup hdd) (by positivity) (by positivity)
    simpa using this

end Names

section Codes

variable {T : ℕ → ℝ} {B : ℝ} {Tc : ℕ → FracCode} {Bc : FracCode} (hT0 : 0 < T 0)
  (hT : StrictMono T) (hB : ∀ N, T N < B) (hTc : ∀ N, ENNReal.ofFracCode (Tc N) = .ofReal (T N))
  (hBc : ENNReal.ofFracCode Bc = .ofReal B)

include hT0 hT hB hTc hBc

/-- **The codes name the construction**: the codes of the composites name the composites, and the
codes of the charges name the stop and pass charges. Here `Tc` and `Bc` name the targets and the
bound, `T` is strictly increasing, `0 < T 0` and every `T N < B`. -/
theorem namesState_targetStateCode (N : ℕ) :
    NamesState (targetStateCode Tc Bc N) (targetState T B N) ∧
      ENNReal.ofFracCode (mobiusPullbackCode (targetStateCode Tc Bc N) Bc) =
        .ofReal (targetStopCharge T B N) ∧
      ENNReal.ofFracCode (passChargeOfCode (mobiusPullbackCode (targetStateCode Tc Bc N) Bc)
        (mobiusPullbackCode (targetStateCode Tc Bc N) (Tc N))) =
        .ofReal (targetPassCharge T B N) := by
  have hstep : ∀ N, NamesState (targetStateCode Tc Bc N) (targetState T B N) →
      ENNReal.ofFracCode (mobiusPullbackCode (targetStateCode Tc Bc N) Bc) =
        .ofReal (targetStopCharge T B N) ∧
      ENNReal.ofFracCode (passChargeOfCode (mobiusPullbackCode (targetStateCode Tc Bc N) Bc)
        (mobiusPullbackCode (targetStateCode Tc Bc N) (Tc N))) =
        .ofReal (targetPassCharge T B N) := by
    intro N h
    obtain ⟨ha, hb, he, hd, hBe, -, -⟩ := stateInv_targetState hT0 hT hB N
    obtain ⟨hr, hru, -, -⟩ :=
      stateInv_step (hT (Nat.lt_succ_self N)) (hB N) (stateInv_targetState hT0 hT hB N)
    have hTpos : 0 < T N := hT0.trans_le (hT.monotone (Nat.zero_le N))
    have hTe : T N * (targetState T B N).2.2.1 < (targetState T B N).1 :=
      (mul_le_mul_of_nonneg_right (hB N).le he).trans_lt hBe
    have hu := ofFracCode_mobiusPullbackCode h hBc (hTpos.trans (hB N)).le hb he (by linarith)
    have hr' := ofFracCode_mobiusPullbackCode h (hTc N) hTpos.le hb he (by linarith)
    exact ⟨hu, ofFracCode_passChargeOfCode hu hr' hr hru⟩
  suffices h : ∀ N, NamesState (targetStateCode Tc Bc N) (targetState T B N) from
    ⟨h N, hstep N (h N)⟩
  intro N
  induction N with
  | zero =>
    simp only [NamesState, targetStateCode, targetState]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  | succ N ih =>
    obtain ⟨hu, hπ⟩ := hstep N ih
    obtain ⟨hu0, hπ0, -⟩ := targetCharge_pos_and_eval hT0 hT hB N
    obtain ⟨ha, hb, he, hd, -⟩ := stateInv_targetState hT0 hT hB N
    exact namesState_mobiusComposeStepCode ih hu hπ ha.le hb he hd.le hu0.le hπ0.le

end Codes

/-! ### The presented chain -/

open ComputablePresentationWitness

/-- **The shares `(1/2, 1/2)` are a computable row** of the presented pass/stop chain. -/
theorem isComputableRow_halfShares_passStop (α : Type*) [Primcodable α] :
    (passStopComputablePresentation α).IsComputableRow fun _ ↦ halfShares := by
  obtain ⟨c, hc, h⟩ := (passStopComputablePresentation α).isComputableRow_const (some (1, 1))
  refine ⟨c, hc, fun a R p ↦ ?_⟩
  rw [← h a R p]
  norm_num [halfShares, ENNReal.ofFracCode_some]

/-- **The recursive rational data builder.** Over a coded parameter, let `T a` be strictly
increasing with `0 < T a 0` and every `T a N < B a`, the targets and the bound named by fraction
codes computable in the parameter (and the level). On the pass/stop chain at the shares
`(1/2, 1/2)`, the charge `targetCharge (T a) (B a)` is positive, a computable row of the
presented chain, and the `(N+1)`-th iterate from zero at `R_0` is exactly `T a N`; the least
fixed point is a solved charge, with value `⨆ N, T a N` at `R_0`. -/
theorem targetCharge_spec {α : Type*} [Primcodable α] {T : α → ℕ → ℝ} {B : α → ℝ}
    {Tc : α → ℕ → FracCode} {Bc : α → FracCode} (hTc : Computable₂ Tc) (hBc : Computable Bc)
    (hTn : ∀ a N, ENNReal.ofFracCode (Tc a N) = .ofReal (T a N))
    (hBn : ∀ a, ENNReal.ofFracCode (Bc a) = .ofReal (B a)) (hT0 : ∀ a, 0 < T a 0)
    (hT : ∀ a, StrictMono (T a)) (hB : ∀ a N, T a N < B a) :
    (passStopComputablePresentation α).IsComputableRow
        (fun a n b ↦ (targetCharge (T a) (B a) n b : ℝ≥0∞)) ∧
      ∀ a, passStop.IsPositiveCharge (targetCharge (T a) (B a)) ∧
        (∀ N, (passStop.chargedPhiAtShares (targetCharge (T a) (B a)) halfShares)^[N + 1] 0 0 =
          .ofReal (T a N)) ∧
        passStop.IsSolvedCharge (targetCharge (T a) (B a)) halfShares
          (passStop.chargedLfp (targetCharge (T a) (B a)) halfShares) ∧
        passStop.chargedLfp (targetCharge (T a) (B a)) halfShares 0 = ⨆ N, .ofReal (T a N) := by
  refine ⟨⟨fun a q ↦ targetChargeCode (Tc a) (Bc a) q, ?_, fun a n b ↦ ?_⟩, fun a ↦
    ⟨isPositiveCharge_targetCharge (hT0 a) (hT a) (hB a),
      iterate_succ_targetCharge_zero (hT0 a) (hT a) (hB a),
      chargedLfp_targetCharge_zero (hT0 a) (hT a) (hB a)⟩⟩
  · have hS := computable₂_targetStateCode hTc hBc
    have hM : Computable fun x : α × ℕ × ℕ ↦ targetStateCode (Tc x.1) (Bc x.1) x.2.1 :=
      hS.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hu := primrec₂_mobiusPullbackCode.to_comp.comp hM (hBc.comp Computable.fst)
    have hr := primrec₂_mobiusPullbackCode.to_comp.comp hM
      (hTc.comp Computable.fst (Computable.fst.comp Computable.snd))
    exact (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 0)) hu (primrec₂_passChargeOfCode.to_comp.comp hu hr)).to₂
  · obtain ⟨-, hu, hπ⟩ := namesState_targetStateCode (hT0 a) (hT a) (hB a) (hTn a) (hBn a) n
    cases b
    · change (targetCharge (T a) (B a) n false : ℝ≥0∞) =
        ENNReal.ofFracCode (targetChargeCode (Tc a) (Bc a) (n, 0))
      simp only [targetChargeCode, decide_true, cond_true, hu]
      rfl
    · change (targetCharge (T a) (B a) n true : ℝ≥0∞) =
        ENNReal.ofFracCode (targetChargeCode (Tc a) (Bc a) (n, 1))
      simp only [targetChargeCode, one_ne_zero, decide_false, cond_false, hπ]
      rfl

/-! ### Every positive lower semicomputable real is a solved charge's value -/

/-- **The running maximum of a sequence of codes**, started at the code `p`. -/
def runningMaxCode (p : FracCode) (c : ℕ → FracCode) : ℕ → FracCode
  | 0 => FracCode.max p (c 0)
  | n + 1 => FracCode.max (runningMaxCode p c n) (c (n + 1))

/-- **The strictly increasing targets** read from a sequence of codes: the running maximum from
`p` times `1 − 2^{-(n+1)}`. -/
def increasingCode (p : FracCode) (c : ℕ → FracCode) (n : ℕ) : FracCode :=
  FracCode.mul (runningMaxCode p c n) (FracCode.sub (FracCode.ofNat 1)
    (FracCode.pow (some (1, 1)) (n + 1)))

/-- The codes of the increasing targets are computable jointly in a parameter and the index. -/
theorem computable₂_increasingCode {α : Type*} [Primcodable α] (p : FracCode)
    {c : α → ℕ → FracCode} (hc : Computable₂ c) :
    Computable₂ fun a n ↦ increasingCode p (c a) n := by
  have hh : Computable₂ fun (a : α) (q : ℕ × FracCode) ↦ FracCode.max q.2 (c a (q.1 + 1)) :=
    (FracCode.primrec₂_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have hM : Computable₂ fun a n ↦ runningMaxCode p (c a) n :=
    (Computable.nat_rec Computable.snd
      (FracCode.primrec₂_max.to_comp.comp (Computable.const p)
        (hc.comp Computable.fst (Computable.const 0)))
      (hh.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq fun q ↦ by
        obtain ⟨a, n⟩ := q
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (fun v ↦ FracCode.max v (c a (n + 1))) ih
  exact (FracCode.primrec₂_mul.to_comp.comp hM (FracCode.primrec₂_sub.to_comp.comp
    (Computable.const _) (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
      (Computable.succ.comp Computable.snd)))).to₂

/-- The running maximum lies above the start and the current code, increases, and stays below
the larger of the start and the supremum of the codes. -/
theorem ofFracCode_runningMaxCode (p : FracCode) (c : ℕ → FracCode) (n : ℕ) :
    ENNReal.ofFracCode p ≤ ENNReal.ofFracCode (runningMaxCode p c n) ∧
      ENNReal.ofFracCode (c n) ≤ ENNReal.ofFracCode (runningMaxCode p c n) ∧
      ENNReal.ofFracCode (runningMaxCode p c n) ≤ ENNReal.ofFracCode (runningMaxCode p c (n + 1)) ∧
      ENNReal.ofFracCode (runningMaxCode p c n) ≤
        max (ENNReal.ofFracCode p) (⨆ j, ENNReal.ofFracCode (c j)) := by
  induction n with
  | zero =>
    simp only [runningMaxCode, ENNReal.ofFracCode_max]
    exact ⟨le_max_left _ _, le_max_right _ _, le_max_left _ _,
      max_le_max le_rfl (le_iSup (fun j ↦ ENNReal.ofFracCode (c j)) 0)⟩
  | succ n ih =>
    simp only [runningMaxCode, ENNReal.ofFracCode_max] at ih ⊢
    exact ⟨ih.1.trans (le_max_left _ _), le_max_right _ _, le_max_left _ _,
      max_le ih.2.2.2 ((le_iSup (fun j ↦ ENNReal.ofFracCode (c j)) (n + 1)).trans
        (le_max_right _ _))⟩

/-- **Strictly increasing rational targets from a lower semicomputable value.** For `0 < x < ∞`
the supremum of the codes `c n`, and a code `p` with `0 < p < x`, the targets
`increasingCode p c n` name reals `T n` that are strictly increasing, positive, with supremum
`x`. -/
theorem exists_real_increasingCode {x : ℝ≥0∞} (hxt : x ≠ ⊤) {c : ℕ → FracCode}
    (hc : x = ⨆ n, ENNReal.ofFracCode (c n)) {p : FracCode} (hp0 : 0 < ENNReal.ofFracCode p)
    (hpx : ENNReal.ofFracCode p < x) :
    ∃ T : ℕ → ℝ, (∀ n, ENNReal.ofFracCode (increasingCode p c n) = .ofReal (T n)) ∧
      0 < T 0 ∧ StrictMono T ∧ (∀ n, T n ≤ x.toReal) ∧ ⨆ n, ENNReal.ofReal (T n) = x := by
  have hM := ofFracCode_runningMaxCode p c
  have hMx : ∀ n, ENNReal.ofFracCode (runningMaxCode p c n) ≤ x := fun n ↦
    (hM n).2.2.2.trans (max_le hpx.le hc.ge)
  set Mr : ℕ → ℝ := fun n ↦ (ENNReal.ofFracCode (runningMaxCode p c n)).toReal with hMr
  have hMn : ∀ n, ENNReal.ofFracCode (runningMaxCode p c n) = .ofReal (Mr n) := fun n ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hxt (hMx n))).symm
  have hpt : ENNReal.ofFracCode p ≠ ⊤ := ne_top_of_lt hpx
  have hpr : 0 < (ENNReal.ofFracCode p).toReal := ENNReal.toReal_pos hp0.ne' hpt
  have hMp : ∀ n, (ENNReal.ofFracCode p).toReal ≤ Mr n := fun n ↦
    (ENNReal.toReal_le_toReal hpt (ne_top_of_le_ne_top hxt (hMx n))).mpr (hM n).1
  have hMmono : Monotone Mr := monotone_nat_of_le_succ fun n ↦
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hxt (hMx n))
      (ne_top_of_le_ne_top hxt (hMx (n + 1)))).mpr (hM n).2.2.1
  have hMxr : ∀ n, Mr n ≤ x.toReal := fun n ↦ ENNReal.toReal_mono hxt (hMx n)
  set T : ℕ → ℝ := fun n ↦ Mr n * (1 - (1 / 2) ^ (n + 1)) with hTdef
  have hh : ∀ n, (0 : ℝ) < 1 - (1 / 2) ^ (n + 1) := fun n ↦
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hh1 : ∀ n, 1 - ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 := fun n ↦
    sub_le_self _ (by positivity)
  refine ⟨T, fun n ↦ ?_, ?_, ?_, fun n ↦ ?_, ?_⟩
  · have hpow : ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (n + 1)) =
        .ofReal ((1 / 2) ^ (n + 1)) := by
      rw [ENNReal.ofFracCode_pow_half, ENNReal.ofReal_pow (by norm_num), one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact ofFracCode_mul_eq_ofReal (hMn n) (ofFracCode_sub_eq_ofReal
      (by simp) hpow (by positivity)) ENNReal.toReal_nonneg
  · exact mul_pos (hpr.trans_le (hMp 0)) (hh 0)
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    calc T n < Mr n * (1 - (1 / 2) ^ (n + 1 + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (hpr.trans_le (hMp n))
          have : ((1 : ℝ) / 2) ^ (n + 1 + 1) < (1 / 2) ^ (n + 1) :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
          linarith
      _ ≤ T (n + 1) := mul_le_mul_of_nonneg_right (hMmono (Nat.le_succ n)) (hh _).le
  · calc T n ≤ Mr n * 1 := mul_le_mul_of_nonneg_left (hh1 n) (hpr.trans_le (hMp n)).le
      _ ≤ x.toReal := by rw [mul_one]; exact hMxr n
  · refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · calc ENNReal.ofReal (T n) ≤ ENNReal.ofReal (Mr n) :=
            ENNReal.ofReal_le_ofReal (le_of_le_of_eq
              (mul_le_mul_of_nonneg_left (hh1 n) (hpr.trans_le (hMp n)).le) (mul_one _))
        _ ≤ x := (hMn n).symm.le.trans (hMx n)
    · refine le_of_forall_lt fun y hy ↦ ?_
      obtain ⟨j, hj⟩ := lt_iSup_iff.mp (hc ▸ hy)
      have hyt : y ≠ ⊤ := ne_top_of_lt hy
      have hyM : y.toReal < Mr j := by
        have := hj.trans_le (hM j).2.1
        rw [hMn j] at this
        exact (ENNReal.lt_ofReal_iff_toReal_lt hyt).mp this
      have hMj : 0 < Mr j := hpr.trans_le (hMp j)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - y.toReal / Mr j by
        rw [sub_pos, div_lt_one hMj]; exact hyM) (show (1 : ℝ) / 2 < 1 by norm_num)
      set n := max j k
      have hkn : ((1 : ℝ) / 2) ^ (n + 1) < 1 - y.toReal / Mr j :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hk
      have hyT : y.toReal < T n := by
        calc y.toReal = Mr j * (y.toReal / Mr j) := by field_simp
          _ < Mr j * (1 - (1 / 2) ^ (n + 1)) := mul_lt_mul_of_pos_left (by linarith) hMj
          _ ≤ T n := mul_le_mul_of_nonneg_right (hMmono (le_max_left j k)) (hh n).le
      exact (ENNReal.lt_ofReal_iff_toReal_lt hyt).mpr hyT |>.trans_le
        (le_iSup (fun n ↦ ENNReal.ofReal (T n)) n)

/-- **Every positive lower semicomputable real is the value at `R_0` of a solved charge** of the
presented pass/stop chain at the shares `(1/2, 1/2)` and a positive charge that is a computable
row: the least fixed point is a solved charge and its value at `R_0` is `x`. -/
theorem exists_chargedLfp_eq_of_isLowerSemicomputable {x : ℝ≥0∞} (hx0 : 0 < x) (hxt : x ≠ ⊤)
    (hx : ENNReal.IsLowerSemicomputable fun _ : Unit ↦ x) :
    ∃ γ : Unit → ∀ n, passStop.Production n → ℝ≥0,
      (passStopComputablePresentation Unit).IsComputableRow (fun a n b ↦ (γ a n b : ℝ≥0∞)) ∧
      passStop.IsPositiveCharge (γ ()) ∧
      passStop.IsSolvedCharge (γ ()) halfShares (passStop.chargedLfp (γ ()) halfShares) ∧
      passStop.chargedLfp (γ ()) halfShares 0 = x := by
  obtain ⟨c, hc, hval⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := ENNReal.exists_ofFracCode_some_btwn hx0
  obtain ⟨q, hxq, -⟩ := ENNReal.exists_ofFracCode_some_btwn
    (ENNReal.lt_add_right hxt one_ne_zero)
  obtain ⟨T, hTn, hT0, hT, hTx, hsup⟩ := exists_real_increasingCode hxt (hval ()) hp0 hpx
  have hqt : ENNReal.ofFracCode (some q) ≠ ⊤ := ENNReal.ofFracCode_some_ne_top q
  have hB : ∀ N, T N < (ENNReal.ofFracCode (some q)).toReal := fun N ↦
    (hTx N).trans_lt ((ENNReal.toReal_lt_toReal hxt hqt).mpr hxq)
  obtain ⟨hrow, hspec⟩ := targetCharge_spec (α := Unit) (T := fun _ ↦ T)
    (B := fun _ ↦ (ENNReal.ofFracCode (some q)).toReal)
    (Tc := fun _ n ↦ increasingCode (some p) (c ()) n) (Bc := fun _ ↦ some q)
    ((computable₂_increasingCode (some p) hc).of_eq fun _ ↦ rfl) (Computable.const _)
    (fun _ ↦ hTn) (fun _ ↦ (ENNReal.ofReal_toReal hqt).symm) (fun _ ↦ hT0) (fun _ ↦ hT)
    (fun _ ↦ hB)
  obtain ⟨hpos, -, hsol, hlfp⟩ := hspec ()
  exact ⟨_, hrow, hpos, hsol, hlfp.trans hsup⟩

/-- **The values of solved charges on presented productive grammars, without a floor, are exactly
the positive lower semicomputable reals.** For `0 < x < ∞`: `x` is lower semicomputable iff
there are a computable presentation of a productive countable skeleton, a positive charge and a
share profile that are computable rows, and a rule at which the least fixed point, a solved
charge, takes the value `x`. The upper bound is
`ComputablePresentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge`; the attaining
grammars are pass/stop chains. -/
theorem isLowerSemicomputable_iff_exists_chargedLfp_eq {x : ℝ≥0∞} (hx0 : 0 < x) (hxt : x ≠ ⊤) :
    ENNReal.IsLowerSemicomputable (fun _ : Unit ↦ x) ↔
      ∃ (V : Type) (_ : Primcodable V) (G : Unit → CountableSkeleton.{0, 0} V)
        (P : ComputablePresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
        (m : ∀ a R, (G a).Production R → ℝ≥0∞),
        P.IsComputableRow (fun a R p ↦ (γ a R p : ℝ≥0∞)) ∧ P.IsComputableRow m ∧
        (G ()).IsPositiveCharge (γ ()) ∧ (G ()).IsShareProfile (m ()) ∧ (G ()).Productive ∧
        (G ()).IsSolvedCharge (γ ()) (m ()) ((G ()).chargedLfp (γ ()) (m ())) ∧
        ∃ R, (G ()).chargedLfp (γ ()) (m ()) R = x := by
  constructor
  · intro hx
    obtain ⟨γ, hrow, hpos, hsol, hlfp⟩ := exists_chargedLfp_eq_of_isLowerSemicomputable hx0 hxt hx
    exact ⟨ℕ, inferInstance, fun _ ↦ passStop, passStopComputablePresentation Unit, γ,
      fun _ ↦ halfShares, hrow, isComputableRow_halfShares_passStop Unit, hpos,
      isShareProfile_halfShares, passStop_productive, hsol, 0, hlfp⟩
  · rintro ⟨V, _, G, P, γ, m, hγ, hm, hpos, hprof, -, -, R, hR⟩
    have h := P.isLowerSemicomputable_chargedLfp_of_isPositiveCharge hγ hm
      (fun a ↦ by cases a; exact hpos) (fun a R p ↦ by cases a; exact (hprof.1 R p).2)
    obtain ⟨c, hc, hv⟩ := h.comp (f := fun _ : Unit ↦ ((), R)) (Computable.const _)
    exact ⟨c, hc, fun i ↦ by rw [← hR]; exact hv i⟩

end LowerSemicomputableValueWitness

end CountableSkeleton

end PricedGrammars
