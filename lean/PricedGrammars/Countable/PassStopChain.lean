/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Star.Real

/-!
# Pass/stop chains: the pricing step in real numbers and the interval of solved charges

A *pass/stop chain* is a chain grammar with two productions at every level: a terminal production
`a` (`false`) and a production `p` (`true`) referencing the next rule `k_n ≥ 1` times. At shares
`m` and a charge `γ`, finite and positive, the pricing step at `R_n` is the real Möbius map

`t ↦ (A_n + B_n/(C_n + K_n·t))⁻¹`, `A_n = m(a)/γ(a)`, `B_n = m(p)`, `C_n = γ(p)`, `K_n = k_n`,

strictly increasing on `t ≥ 0`, with values in `(0, A_n⁻¹)` and an explicit inverse on
`(0, A_n⁻¹)`. So a solved charge is determined by its value at `R_0` (solving forward), and
between two solved charges every value at `R_0` is the value of a solved charge: the forward orbit
of a value between two orbits stays between them.

## Main definitions

* `CountableSkeleton.passStopStep` — the real pricing step `(A + B/(C + K·t))⁻¹`.
* `CountableSkeleton.passStopUnstep` — its inverse `(B·x/(1 − A·x) − C)/K`.

## Main results

* `CountableSkeleton.chainPricingStep_passStop_ofReal` — on a pass/stop chain at positive finite
  shares and a positive charge, the pricing step at `ofReal t` (`t ≥ 0`) is `ofReal` of the real
  step.
* `CountableSkeleton.toReal_passStop_eq` — a solved charge solves the real backward recurrence.
* `CountableSkeleton.exists_isSolvedCharge_passStop` — between two solved charges `x`, `y`, every
  value `v` with `x(R_0) ≤ v ≤ y(R_0)` is the value at `R_0` of a solved charge lying between them.
* `CountableSkeleton.IsSolvedCharge.eq_of_apply_zero_eq_passStop` — two solved charges with the same
  value at `R_0` are equal.

## Modeling decisions

* **Real numbers for the step.** The pricing step is read in `ℝ` through `ENNReal.ofReal` and
  `ENNReal.toReal`, so that its inverse and its monotonicity are field computations; the solved
  charges themselves stay in `[0, ∞]`.
* **Hypotheses.** Shares positive and finite at both productions, a positive charge,
  `k_n(a) = 0` and `k_n(p) ≥ 1`; no share scale, floor or bound on the charge is assumed.

## Scope

Only chains with exactly two productions per level, one terminal and one passing to the next
level, are covered. Nothing is claimed here about which solved charges exist; the interval theorem
needs two of them.

## Tags

countable skeleton, chain grammar, pass/stop chain, Möbius map, solved charge, interval
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The real step and its inverse -/

/-- **The real pricing step of a pass/stop level**: `(A + B/(C + K·t))⁻¹`. JUNK VALUES: `A⁻¹` where
`C + K * t = 0`; `0` where `A + B / (C + K * t) = 0`. -/
def passStopStep (A B C K t : ℝ) : ℝ := (A + B / (C + K * t))⁻¹

/-- **The inverse of the real pricing step**: `(B·x/(1 − A·x) − C)/K`. JUNK VALUES: `-C / K` where
`A * x = 1`; `0` where `K = 0`. -/
def passStopUnstep (A B C K x : ℝ) : ℝ := (B * x / (1 - A * x) - C) / K

section Real

variable {A B C K : ℝ}

theorem passStopStep_eq (hA : 0 < A) (hB : 0 < B) {t : ℝ} (hD : 0 < C + K * t) :
    passStopStep A B C K t = (C + K * t) / (A * (C + K * t) + B) := by
  unfold passStopStep
  field_simp

theorem passStopStep_pos (hA : 0 < A) (hB : 0 < B) {t : ℝ} (hD : 0 < C + K * t) :
    0 < passStopStep A B C K t := by
  rw [passStopStep_eq hA hB hD]
  positivity

theorem passStopStep_lt (hA : 0 < A) (hB : 0 < B) {t : ℝ} (hD : 0 < C + K * t) :
    passStopStep A B C K t < A⁻¹ := by
  rw [passStopStep_eq hA hB hD, div_lt_iff₀ (by positivity)]
  field_simp
  linarith

theorem passStopStep_le_passStopStep (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) {s t : ℝ}
    (hD : 0 < C + K * s) (hst : s ≤ t) : passStopStep A B C K s ≤ passStopStep A B C K t := by
  have hD' : 0 < C + K * t := by nlinarith
  rw [passStopStep_eq hA hB hD, passStopStep_eq hA hB hD', div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hK) hB.le
  nlinarith [h]

theorem passStopUnstep_passStopStep (hA : 0 < A) (hB : 0 < B) (hK : K ≠ 0) {t : ℝ}
    (hD : 0 < C + K * t) : passStopUnstep A B C K (passStopStep A B C K t) = t := by
  rw [passStopStep_eq hA hB hD]
  unfold passStopUnstep
  have h1 : 1 - A * ((C + K * t) / (A * (C + K * t) + B)) = B / (A * (C + K * t) + B) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

theorem passStopStep_passStopUnstep (hA : 0 < A) (hB : 0 < B) (hK : K ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxA : x < A⁻¹) : passStopStep A B C K (passStopUnstep A B C K x) = x := by
  have h1 : 0 < 1 - A * x := by
    have := (lt_inv_comm₀ hx hA).mp hxA
    rw [sub_pos]
    calc A * x < x⁻¹ * x := by gcongr
      _ = 1 := inv_mul_cancel₀ hx.ne'
  have hD : C + K * passStopUnstep A B C K x = B * x / (1 - A * x) := by
    unfold passStopUnstep
    field_simp
    ring
  unfold passStopStep
  rw [hD]
  field_simp
  ring

theorem passStopUnstep_le_passStopUnstep (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hyA : y < A⁻¹) :
    passStopUnstep A B C K x ≤ passStopUnstep A B C K y := by
  have hpos : ∀ z, 0 < z → z < A⁻¹ → 0 < 1 - A * z := fun z hz hzA => by
    have := (lt_inv_comm₀ hz hA).mp hzA
    rw [sub_pos]
    calc A * z < z⁻¹ * z := by gcongr
      _ = 1 := inv_mul_cancel₀ hz.ne'
  have h1 := hpos x hx (hxy.trans_lt hyA)
  have h2 := hpos y (hx.trans_le hxy) hyA
  have h3 : B * x / (1 - A * x) ≤ B * y / (1 - A * y) := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_le_mul_of_nonneg_left hxy hB.le]
  unfold passStopUnstep
  exact div_le_div_of_nonneg_right (by linarith) hK.le

end Real

/-! ### The pass/stop chain -/

section Chain

variable {k : ℕ → Bool → ℕ} {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- **The pricing step of a pass/stop chain in real numbers**: at positive finite shares and a
positive charge, with `k_n(a) = 0`, the pricing step at `ofReal t`, `t ≥ 0`, is `ofReal` of
`(m(a)/γ(a) + m(p)/(γ(p) + k_n(p)·t))⁻¹`. -/
theorem chainPricingStep_passStop_ofReal (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    chainPricingStep k γ m n (ENNReal.ofReal t) =
      ENNReal.ofReal (passStopStep ((m n false).toReal / γ n false) (m n true).toReal
        (γ n true) (k n true) t) := by
  have hf : (0 : ℝ) < γ n false := hγ n false
  have htr : (0 : ℝ) < γ n true := hγ n true
  have hmf : 0 < (m n false).toReal := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
  have hmt : 0 < (m n true).toReal := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hD : 0 < (γ n true : ℝ) + k n true * t := by positivity
  have hsum : 0 < (m n false).toReal / γ n false + (m n true).toReal / (γ n true + k n true * t) :=
    by positivity
  rw [chainPricingStep, tsum_bool, hk n, Nat.cast_zero, zero_mul, add_zero, passStopStep,
    ENNReal.ofReal_inv_of_pos hsum, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_div_of_pos hD,
    ENNReal.ofReal_add htr.le (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (hm n false).2, ENNReal.ofReal_toReal (hm n true).2,
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **A solved charge of a pass/stop chain solves the real backward recurrence**:
`x(n) = (m(a)/γ(a) + m(p)/(γ(p) + k_n(p)·x(n+1)))⁻¹` in real numbers. Here the shares are positive
and finite and the charge is positive. -/
theorem toReal_passStop_eq (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) {x : ℕ → ℝ≥0∞}
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x) (n : ℕ) :
    (x n).toReal = passStopStep ((m n false).toReal / γ n false) (m n true).toReal
      (γ n true) (k n true) (x (n + 1)).toReal := by
  have h := ((chain_isSolvedCharge_iff γ m x).mp hx).2.2 n
  rw [← ENNReal.ofReal_toReal (hx.ne_top (n + 1)),
    chainPricingStep_passStop_ofReal hk hγ hm n ENNReal.toReal_nonneg] at h
  rw [← h, ENNReal.toReal_ofReal (passStopStep_pos (by
    have := hγ n false; have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
    positivity) (ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2) (by
    have := hγ n true; positivity)).le]

/-- **Two solved charges of a pass/stop chain with the same value at `R_0` are equal**: the
recurrence solves forward. Here the shares are positive and finite and the charge is positive. -/
theorem IsSolvedCharge.eq_of_apply_zero_eq_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) (h0 : x 0 = y 0) : x = y := by
  have hA : ∀ n, 0 < (m n false).toReal / γ n false := fun n => by
    have := hγ n false; have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
    positivity
  have hB : ∀ n, 0 < (m n true).toReal := fun n =>
    ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hD : ∀ n (z : ℕ → ℝ≥0∞), 0 < (γ n true : ℝ) + k n true * (z (n + 1)).toReal := fun n z => by
    have := hγ n true; positivity
  have hK : ∀ n, (k n true : ℝ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hk1 n)
  have hreal : ∀ n, (x n).toReal = (y n).toReal := by
    intro n
    induction n with
    | zero => rw [h0]
    | succ n ih =>
      have hx' := toReal_passStop_eq hk hγ hm hx n
      have hy' := toReal_passStop_eq hk hγ hm hy n
      rw [← passStopUnstep_passStopStep (hA n) (hB n) (hK n) (hD n x),
        ← passStopUnstep_passStopStep (hA n) (hB n) (hK n) (hD n y), ← hx', ← hy', ih]
  funext n
  rw [← ENNReal.ofReal_toReal (hx.ne_top n), ← ENNReal.ofReal_toReal (hy.ne_top n), hreal n]

/-- **The solved charges of a pass/stop chain fill an interval at `R_0`.** Between two solved
charges `x`, `y`, every value `v` with `x(R_0) ≤ v ≤ y(R_0)` is the value at `R_0` of a solved
charge `z` with `x ≤ z ≤ y`. Here the shares are positive and finite and the charge is positive. -/
theorem exists_isSolvedCharge_passStop (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) {x y : ℕ → ℝ≥0∞}
    (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) {v : ℝ≥0∞} (hxv : x 0 ≤ v)
    (hvy : v ≤ y 0) :
    ∃ z, (chain (fun _ => Bool) k).IsSolvedCharge γ m z ∧ z 0 = v ∧ x ≤ z ∧ z ≤ y := by
  set A : ℕ → ℝ := fun n => (m n false).toReal / γ n false with hAdef
  set B : ℕ → ℝ := fun n => (m n true).toReal with hBdef
  have hA : ∀ n, 0 < A n := fun n => by
    have := hγ n false; have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
    simp only [hAdef]; positivity
  have hB : ∀ n, 0 < B n := fun n => ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hK : ∀ n, (0 : ℝ) < k n true := fun n => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hk1 n))
  have hDpos : ∀ n {t : ℝ}, 0 ≤ t → 0 < (γ n true : ℝ) + k n true * t := fun n t ht => by
    have := hγ n true; have := hK n; positivity
  have hrec : ∀ (w : ℕ → ℝ≥0∞), (chain (fun _ => Bool) k).IsSolvedCharge γ m w → ∀ n,
      (w n).toReal = passStopStep (A n) (B n) (γ n true) (k n true) (w (n + 1)).toReal :=
    fun w hw n => toReal_passStop_eq hk hγ hm hw n
  have hlt : ∀ (w : ℕ → ℝ≥0∞), (chain (fun _ => Bool) k).IsSolvedCharge γ m w → ∀ n,
      (w n).toReal < (A n)⁻¹ := fun w hw n => by
    rw [hrec w hw n]
    exact passStopStep_lt (hA n) (hB n) (hDpos n ENNReal.toReal_nonneg)
  have hvt : v ≠ ⊤ := ne_top_of_le_ne_top (hy.ne_top 0) hvy
  -- the forward orbit
  let o : ℕ → ℝ := fun n => Nat.rec v.toReal
    (fun j oj => passStopUnstep (A j) (B j) (γ j true) (k j true) oj) n
  have ho0 : o 0 = v.toReal := rfl
  have hos : ∀ n, o (n + 1) = passStopUnstep (A n) (B n) (γ n true) (k n true) (o n) :=
    fun _ => rfl
  have hbetween : ∀ n, (x n).toReal ≤ o n ∧ o n ≤ (y n).toReal := by
    intro n
    induction n with
    | zero =>
      exact ⟨(ENNReal.toReal_le_toReal (hx.ne_top 0) hvt).mpr hxv,
        (ENNReal.toReal_le_toReal hvt (hy.ne_top 0)).mpr hvy⟩
    | succ n ih =>
      have hx0 : 0 < (x n).toReal := ENNReal.toReal_pos (hx.pos n).ne' (hx.ne_top n)
      have hinvx : passStopUnstep (A n) (B n) (γ n true) (k n true) (x n).toReal =
          (x (n + 1)).toReal := by
        rw [hrec x hx n]
        exact passStopUnstep_passStopStep (hA n) (hB n) (hK n).ne'
          (hDpos n ENNReal.toReal_nonneg)
      have hinvy : passStopUnstep (A n) (B n) (γ n true) (k n true) (y n).toReal =
          (y (n + 1)).toReal := by
        rw [hrec y hy n]
        exact passStopUnstep_passStopStep (hA n) (hB n) (hK n).ne'
          (hDpos n ENNReal.toReal_nonneg)
      rw [hos]
      constructor
      · rw [← hinvx]
        exact passStopUnstep_le_passStopUnstep (hA n) (hB n) (hK n) hx0 ih.1
          (ih.2.trans_lt (hlt y hy n))
      · rw [← hinvy]
        exact passStopUnstep_le_passStopUnstep (hA n) (hB n) (hK n) (hx0.trans_le ih.1) ih.2
          (hlt y hy n)
  have hopos : ∀ n, 0 < o n := fun n =>
    (ENNReal.toReal_pos (hx.pos n).ne' (hx.ne_top n)).trans_le (hbetween n).1
  refine ⟨fun n => ENNReal.ofReal (o n), ?_, ?_, fun n => ?_, fun n => ?_⟩
  · refine (chain_isSolvedCharge_iff γ m _).mpr ⟨fun n => ENNReal.ofReal_pos.mpr (hopos n),
      fun n => ENNReal.ofReal_ne_top, fun n => ?_⟩
    rw [chainPricingStep_passStop_ofReal hk hγ hm n (hopos (n + 1)).le, hos]
    congr 1
    exact passStopStep_passStopUnstep (hA n) (hB n) (hK n).ne' (hopos n)
      ((hbetween n).2.trans_lt (hlt y hy n))
  · simp only [ho0, ENNReal.ofReal_toReal hvt]
  · rw [← ENNReal.ofReal_toReal (hx.ne_top n)]
    exact ENNReal.ofReal_le_ofReal (hbetween n).1
  · rw [← ENNReal.ofReal_toReal (hy.ne_top n)]
    exact ENNReal.ofReal_le_ofReal (hbetween n).2

/-- **Rescaling the rules of a pass/stop chain.** Let two pass/stop chains (data `k, γ, m` and
`k', γ', m'`) have real pricing steps related by `step'_n(κ_{n+1}·t) = κ_n·step_n(t)` for `t ≥ 0`,
with `κ > 0`. Then `x` is a solved charge of the first iff `n ↦ κ_n·x(n)` is one of the second. Here
both chains have positive finite shares and positive charges. -/
theorem isSolvedCharge_iff_passStop_rescale {k' : ℕ → Bool → ℕ} {γ' : ℕ → Bool → ℝ≥0}
    {m' : ℕ → Bool → ℝ≥0∞} (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (hk' : ∀ n, k' n false = 0) (hγ' : ∀ n b, 0 < γ' n b)
    (hm' : ∀ n b, 0 < m' n b ∧ m' n b ≠ ⊤) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hstep : ∀ n {t : ℝ}, 0 ≤ t →
      passStopStep ((m' n false).toReal / γ' n false) (m' n true).toReal (γ' n true) (k' n true)
          (κ (n + 1) * t) =
        κ n * passStopStep ((m n false).toReal / γ n false) (m n true).toReal (γ n true)
          (k n true) t)
    (x : ℕ → ℝ≥0∞) :
    (chain (fun _ => Bool) k).IsSolvedCharge γ m x ↔
      (chain (fun _ => Bool) k').IsSolvedCharge γ' m' fun n => ENNReal.ofReal (κ n) * x n := by
  have hstepE : ∀ n {t : ℝ}, 0 ≤ t → chainPricingStep k' γ' m' n (ENNReal.ofReal (κ (n + 1) * t)) =
      ENNReal.ofReal (κ n) * chainPricingStep k γ m n (ENNReal.ofReal t) := fun n t ht => by
    rw [chainPricingStep_passStop_ofReal hk' hγ' hm' n (mul_nonneg (hκ _).le ht), hstep n ht,
      chainPricingStep_passStop_ofReal hk hγ hm n ht, ENNReal.ofReal_mul (hκ n).le]
  have hκ0 : ∀ n, ENNReal.ofReal (κ n) ≠ 0 := fun n => (ENNReal.ofReal_pos.mpr (hκ n)).ne'
  constructor
  · intro hx
    refine (chain_isSolvedCharge_iff γ' m' _).mpr ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
    · exact ENNReal.mul_pos (hκ0 n) (hx.pos n).ne'
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx.ne_top n)
    · rw [← ENNReal.ofReal_toReal (hx.ne_top (n + 1)), ← ENNReal.ofReal_mul (hκ _).le,
        hstepE n ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hx.ne_top (n + 1)),
        ← ((chain_isSolvedCharge_iff γ m x).mp hx).2.2 n]
  · intro hy
    have hfin : ∀ n, x n ≠ ⊤ := fun n h => hy.ne_top n (by simp [h, hκ0 n])
    refine (chain_isSolvedCharge_iff γ m x).mpr ⟨fun n => ?_, hfin, fun n => ?_⟩
    · exact pos_iff_ne_zero.mpr fun h => (hy.pos n).ne' (by simp [h])
    · have h := ((chain_isSolvedCharge_iff γ' m' _).mp hy).2.2 n
      rw [← ENNReal.ofReal_toReal (hfin (n + 1)), ← ENNReal.ofReal_mul (hκ _).le,
        hstepE n ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin (n + 1))] at h
      exact (ENNReal.mul_right_inj (hκ0 n) ENNReal.ofReal_ne_top).mp h

/-- **Rescaling keeps the values at `R_0`** when `κ_0 = 1`: two pass/stop chains at positive finite
shares and positive charges, whose real pricing steps are related by
`step'_n(κ_{n+1}·t) = κ_n·step_n(t)` for `t ≥ 0` with `κ > 0`, have the same values of solved
charges at `R_0`. -/
theorem setOf_apply_zero_passStop_rescale {k' : ℕ → Bool → ℕ} {γ' : ℕ → Bool → ℝ≥0}
    {m' : ℕ → Bool → ℝ≥0∞} (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (hk' : ∀ n, k' n false = 0) (hγ' : ∀ n b, 0 < γ' n b)
    (hm' : ∀ n b, 0 < m' n b ∧ m' n b ≠ ⊤) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) (hκ0 : κ 0 = 1)
    (hstep : ∀ n {t : ℝ}, 0 ≤ t →
      passStopStep ((m' n false).toReal / γ' n false) (m' n true).toReal (γ' n true) (k' n true)
          (κ (n + 1) * t) =
        κ n * passStopStep ((m n false).toReal / γ n false) (m n true).toReal (γ n true)
          (k n true) t) :
    {v | ∃ y, (chain (fun _ => Bool) k').IsSolvedCharge γ' m' y ∧ y 0 = v} =
      {v | ∃ x, (chain (fun _ => Bool) k).IsSolvedCharge γ m x ∧ x 0 = v} := by
  have hiff := isSolvedCharge_iff_passStop_rescale hk hγ hm hk' hγ' hm' hκ hstep
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyx : y = fun n => ENNReal.ofReal (κ n) * (y n / ENNReal.ofReal (κ n)) := funext fun n =>
      (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hκ n)).ne' ENNReal.ofReal_ne_top).symm
    refine ⟨fun n => y n / ENNReal.ofReal (κ n), (hiff _).mpr (hyx ▸ hy), ?_⟩
    simp [hκ0]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hiff x).mp hx, by simp [hκ0]⟩

end Chain

end CountableSkeleton

end PricedGrammars
