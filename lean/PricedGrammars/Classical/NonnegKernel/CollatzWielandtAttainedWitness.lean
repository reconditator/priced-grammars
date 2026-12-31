/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket

/-!
# Witness: with one infinite row the Collatz–Wielandt number need not be attained

The loop fan is a kernel on `0, 1, 2, …`: from `0` to `n ≥ 1` the entry `2^{−n}`, from `n ≥ 1` to
itself `1 − 2^{−n}` and back to `0` the entry `4^{−n}`. It is irreducible, its rows have mass at
most one, only the row of `0` has infinite support, and its bounded Collatz–Wielandt number is one;
its only finite eigenvector at the eigenvalue one is zero.

## Main definitions

* `NonnegKernel.LoopFanWitness.loopFan` — the kernel.

## Main results

* `NonnegKernel.LoopFanWitness.eq_zero_of_loopFan_smul_eq` — the eigenvectors at one.
* `NonnegKernel.LoopFanWitness.loopFan_not_attained` — the witness.

## Modeling decisions

* Attained means `(K y)(j)/y(j) = 1` at every index for one vector `y`, positive and finite at every
  index, as in `NonnegKernel.IsIrreducible.boundedCollatzWielandt_ne_top_iff_exists`.

## Scope

* One kernel, which shows that finitely supported rows are needed there.

## Tags

witness, nonnegative kernel, Collatz–Wielandt number, eigenvector, infinite row
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

namespace LoopFanWitness

/-- **The loop fan** on `0, 1, 2, …`: from `0` to `n ≥ 1` the entry `2^{−n}`; from `n ≥ 1` to itself
`1 − 2^{−n}` and to `0` the entry `4^{−n}`; every other entry is zero. -/
def loopFan : NonnegKernel ℕ
  | 0, 0 => 0
  | 0, n + 1 => 2⁻¹ ^ (n + 1)
  | n + 1, 0 => 2⁻¹ ^ (n + 1) * 2⁻¹ ^ (n + 1)
  | n + 1, m + 1 => if m = n then 1 - 2⁻¹ ^ (n + 1) else 0

/-- `2^{−(n+1)} ≤ 1`. -/
theorem half_pow_le_one (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 1 :=
  pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two)

/-- `2^{−(n+1)}` is not zero. -/
theorem half_pow_ne_zero (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- The fan's action at `0`. -/
theorem loopFan_smul_zero (y : ℕ → ℝ≥0∞) :
    (loopFan • y) 0 = ∑' n, 2⁻¹ ^ (n + 1) * y (n + 1) := by
  rw [smul_apply, tsum_eq_zero_add' ENNReal.summable]
  simp [loopFan]

/-- The fan's action at `n + 1`. -/
theorem loopFan_smul_succ (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (loopFan • y) (n + 1) =
      2⁻¹ ^ (n + 1) * 2⁻¹ ^ (n + 1) * y 0 + (1 - 2⁻¹ ^ (n + 1)) * y (n + 1) := by
  rw [smul_apply, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  rw [tsum_eq_single n fun m hm => by simp [loopFan, hm]]
  simp [loopFan]

/-- The fan is irreducible. -/
theorem isIrreducible_loopFan : loopFan.IsIrreducible := by
  have h0 : ∀ n, loopFan 0 (n + 1) ≠ 0 := half_pow_ne_zero
  have h1 : ∀ n, loopFan (n + 1) 0 ≠ 0 := fun n =>
    mul_ne_zero (half_pow_ne_zero n) (half_pow_ne_zero n)
  have hto : ∀ i, Relation.TransGen (fun a b => loopFan a b ≠ 0) i 0 := fun i => by
    cases i with
    | zero => exact Relation.TransGen.tail (b := 1) (.single (h0 0)) (h1 0)
    | succ n => exact Relation.TransGen.single (h1 n)
  intro i j
  cases j with
  | zero => exact hto i
  | succ m => exact (hto i).tail (h0 m)

/-- The rows of the fan have mass at most one. -/
theorem loopFan_smul_one_le (n : ℕ) : (loopFan • fun _ => (1 : ℝ≥0∞)) n ≤ 1 := by
  cases n with
  | zero =>
    rw [loopFan_smul_zero]
    simp only [mul_one, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).le
  | succ n =>
    rw [loopFan_smul_succ, mul_one, mul_one]
    calc (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹ ^ (n + 1) + (1 - 2⁻¹ ^ (n + 1))
        ≤ 2⁻¹ ^ (n + 1) + (1 - 2⁻¹ ^ (n + 1)) :=
          add_le_add (mul_le_of_le_one_right' (half_pow_le_one n)) le_rfl
      _ = 1 := add_tsub_cancel_of_le (half_pow_le_one n)

/-- The bounded Collatz–Wielandt number of the fan is one. -/
theorem boundedCollatzWielandt_loopFan (i : ℕ) : boundedCollatzWielandt loopFan i = 1 := by
  rw [isIrreducible_loopFan.boundedCollatzWielandt_eq i 0]
  refine le_antisymm (boundedCollatzWielandt_le fun ρ u hu hu0 h => ?_) ?_
  · have hB0 : (⨆ j, u j) ≠ 0 := fun h0 => hu0 (le_zero_iff.mp (h0 ▸ le_iSup u 0))
    have h1 : ρ * (⨆ j, u j) ≤ 1 * ⨆ j, u j := by
      rw [ENNReal.mul_iSup, one_mul]
      refine iSup_le fun j => (h j).trans ?_
      calc (loopFan • u) j ≤ (loopFan • fun _ => ⨆ j, u j) j :=
            NonnegKernel.smul_mono_right _ (fun k => le_iSup u k) j
        _ = (loopFan • fun _ => (1 : ℝ≥0∞)) j * ⨆ j, u j := by
            rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun k => by rw [mul_one]
        _ ≤ ⨆ j, u j := mul_le_of_le_one_left' (loopFan_smul_one_le j)
    exact (ENNReal.mul_le_mul_iff_left hB0 hu).mp h1
  · have hle : ∀ N : ℕ, 1 - 2⁻¹ ^ (N + 1) ≤ boundedCollatzWielandt loopFan 0 := by
      intro N
      set B : ℝ≥0∞ := 2 ^ (N + 1) with hB
      have hBt : B ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      refine le_boundedCollatzWielandt
        (u := fun n => Nat.casesOn n 1 fun n => if N ≤ n then B else 0) ?_ (by simp) ?_
      · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hBt⟩)
          (iSup_le (a := 1 + B) fun n => ?_)
        cases n with
        | zero => exact le_self_add
        | succ n =>
          dsimp only
          split_ifs
          exacts [le_add_self, zero_le]
      · intro n
        rw [Pi.smul_apply, smul_eq_mul]
        cases n with
        | zero =>
          have h1 : (2⁻¹ : ℝ≥0∞) ^ (N + 1) * B = 1 := by
            rw [hB, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
          rw [loopFan_smul_zero]
          change (1 - (2⁻¹ : ℝ≥0∞) ^ (N + 1)) * 1 ≤ _
          rw [mul_one]
          refine tsub_le_self.trans (le_trans (le_of_eq ?_) (ENNReal.le_tsum N))
          change 1 = 2⁻¹ ^ (N + 1) * (if N ≤ N then B else 0)
          rw [if_pos le_rfl, h1]
        | succ n =>
          rw [loopFan_smul_succ]
          refine le_trans ?_ le_add_self
          dsimp only
          split_ifs with hn
          · refine mul_le_mul' (tsub_le_tsub_left ?_ 1) le_rfl
            exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two) (by omega)
          · simp
    have hlim : Tendsto (fun N : ℕ => 1 - (2⁻¹ : ℝ≥0∞) ^ (N + 1)) atTop (𝓝 1) := by
      have h1 := (tendsto_add_atTop_iff_nat 1).mpr
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹)
          (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))
      have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1
        (Or.inl ENNReal.one_ne_top)
      rwa [tsub_zero] at h2
    exact le_of_tendsto' hlim hle

/-- The one finite eigenvector of the fan at the eigenvalue one is zero. -/
theorem eq_zero_of_loopFan_smul_eq {y : ℕ → ℝ≥0∞} (hy : ∀ n, y n ≠ ⊤) (h : loopFan • y = y) :
    y = 0 := by
  have hs : ∀ n, y (n + 1) = 2⁻¹ ^ (n + 1) * y 0 := by
    intro n
    have h1 := congrFun h (n + 1)
    rw [loopFan_smul_succ] at h1
    set a : ℝ≥0∞ := 2⁻¹ ^ (n + 1) with ha
    have ha1 : a ≤ 1 := half_pow_le_one n
    have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
    have h2 : a * a * y 0 + (1 - a) * y (n + 1) = a * y (n + 1) + (1 - a) * y (n + 1) := by
      rw [h1, ← add_mul, add_tsub_cancel_of_le ha1, one_mul]
    have h3 := (ENNReal.add_left_inj (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      tsub_le_self) (hy (n + 1)))).mp h2
    rw [mul_assoc] at h3
    exact ((ENNReal.mul_right_inj (half_pow_ne_zero n) hat).mp h3).symm
  have h0 : y 0 = 0 := by
    have h1 := congrFun h 0
    rw [loopFan_smul_zero] at h1
    have h2 : y 0 ≤ 2⁻¹ * y 0 := by
      calc y 0 = ∑' n, 2⁻¹ ^ (n + 1) * y (n + 1) := h1.symm
        _ ≤ ∑' n : ℕ, 2⁻¹ ^ (n + 1) * (2⁻¹ * y 0) := by
            refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
            rw [hs]
            refine mul_le_mul' ?_ le_rfl
            rw [pow_succ]
            exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two))
        _ = 2⁻¹ * y 0 := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
            inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    by_contra hne
    have h3 : (1 : ℝ≥0∞) ≤ 2⁻¹ := by
      refine (ENNReal.mul_le_mul_iff_left hne (hy 0)).mp ?_
      rwa [one_mul]
    exact absurd h3 (not_le.mpr (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))
  funext n
  cases n with
  | zero => exact h0
  | succ n => rw [hs, h0, mul_zero]; rfl

/-- **With one infinite row the bounded Collatz–Wielandt number need not be attained**: the loop fan
is irreducible, its rows have mass at most one, its bounded Collatz–Wielandt number is `1` at every
index, and no vector positive and finite at every index has `(K y)(j)/y(j) = 1` at every `j`. -/
theorem loopFan_not_attained :
    loopFan.IsIrreducible ∧ (∀ n, (loopFan • fun _ : ℕ => (1 : ℝ≥0∞)) n ≤ 1) ∧
      (∀ i, boundedCollatzWielandt loopFan i = 1) ∧
      ¬ ∃ y : ℕ → ℝ≥0∞, (∀ j, 0 < y j) ∧ (∀ j, y j ≠ ⊤) ∧ ∀ j, (loopFan • y) j / y j = 1 := by
  refine ⟨isIrreducible_loopFan, loopFan_smul_one_le, boundedCollatzWielandt_loopFan, ?_⟩
  rintro ⟨y, h0, ht, hy⟩
  have h1 : loopFan • y = y := funext fun j => by
    rw [← ENNReal.div_mul_cancel (h0 j).ne' (ht j) (b := (loopFan • y) j), hy, one_mul]
  exact (h0 0).ne' (congrFun (eq_zero_of_loopFan_smul_eq ht h1) 0)

end LoopFanWitness

end NonnegKernel

end

end
