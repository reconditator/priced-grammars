/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.SizeTailReducible

/-!
# Critical classes of a polynomial system: branching, finishing, and the blocks beside them

Let `𝔉` be a probabilistic monotone polynomial system on a finite set `V`, `M` its mean matrix and
`q` its extinction vector. A critical class of `M` that never branches, no monomial of positive
coefficient of its rules referring twice into it, never finishes: `q = 0` on it. So in a system that
finishes every critical class branches inside itself. In such a system the block `M_N` of `M` on a
set `N` of rules that meets no critical class has spectral radius below one, and `x = e + M_N x`,
`e ≥ 0`, has exactly one solution.

## Main definitions

* `PricedGrammars.DepthTail.IsPerronFamily` — a Perron pair at every critical class.

## Main results

* `PricedGrammars.DepthTail.exists_isPerronFamily` — every nonnegative matrix has one.
* `MonotonePolySystem.extinctionProb_eq_zero_of_forall_le_one` — in a probabilistic system `q = 0`
  on a critical class in which no monomial of positive coefficient refers twice into the class.
* `MonotonePolySystem.exists_two_le_of_leastSolution_eq_one` — in a system that finishes
  (`leastSolution = 1`) every critical class branches inside itself.
* `MonotonePolySystem.spectralRadius_blockOn_lt_one_of_finishing`,
  `MonotonePolySystem.exists_affine_blockOn` — for a system that finishes, the block on a set of
  rules meeting no critical class has spectral radius below one, and its affine equations with a
  nonnegative constant term have exactly one solution, which is nonnegative.

## Modeling decisions

* A critical class is `PricedGrammars.DepthTail.IsCriticalClass`: a communicating class of the mean
  matrix whose block has spectral radius one.
* The references of a monomial into a class are counted with multiplicity.
* A Perron pair `(u, v)` of a class (`PricedGrammars.DepthTail.IsClassPerronPair`) is positive on
  the class, zero off it, and has `u · v = 1`. `IsPerronFamily` does not constrain its values at a
  set that is no critical class.
* A set of rules "meets no critical class" when no rule of any critical class lies in it; the block
  on it is `Matrix.blockOn`, zero off the set.

## Scope

* That a critical class that branches inside itself finishes is not claimed here.
* No grammar appears, and no size asymptotic is stated here.

## Tags

polynomial system, critical class, extinction probability, Perron pair, spectral radius
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `u`, `v` give a Perron pair `(u C, v C)` of every critical class `C` of `M`. Their values at
other sets are not constrained. -/
def IsPerronFamily (M : Matrix V V ℝ) (u v : Set V → V → ℝ) : Prop :=
  ∀ C, IsCriticalClass M C → IsClassPerronPair M C (u C) (v C)

/-- A nonnegative matrix has a family of Perron pairs of its critical classes. -/
theorem exists_isPerronFamily {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ u v : Set V → V → ℝ, IsPerronFamily M u v := by
  classical
  have h : ∀ C, ∃ p : (V → ℝ) × (V → ℝ), IsCriticalClass M C → IsClassPerronPair M C p.1 p.2 :=
    fun C => by
      by_cases hC : IsCriticalClass M C
      · obtain ⟨u, v, huv⟩ := Skeleton.exists_isClassPerronPair hM hC
        exact ⟨(u, v), fun _ => huv⟩
      · exact ⟨0, fun h => absurd h hC⟩
  choose p hp using h
  exact ⟨fun C => (p C).1, fun C => (p C).2, hp⟩

end PricedGrammars.DepthTail

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {F : MonotonePolySystem.{u, v} V}

open scoped Classical in
/-- At a critical class whose rows sum to at most one inside the class, they sum to one. -/
theorem sum_ite_meanMatrix_eq_one {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hle : ∀ R ∈ C, (∑ S, if S ∈ C then F.meanMatrix R S else 0) ≤ 1) :
    ∀ R ∈ C, (∑ S, if S ∈ C then F.meanMatrix R S else 0) = 1 := by
  obtain ⟨u, v, hpos, hoff, hu, -, -⟩ := Skeleton.exists_isClassPerronPair F.meanMatrix_nonneg hC
  have hcol : ∀ S, (∑ R, u R * if R ∈ C ∧ S ∈ C then F.meanMatrix R S else 0) = u S :=
    fun S => congrFun hu S
  have hsum : ∑ R, u R * (∑ S, if S ∈ C then F.meanMatrix R S else 0) = ∑ R, u R := by
    calc ∑ R, u R * (∑ S, if S ∈ C then F.meanMatrix R S else 0)
        = ∑ R, ∑ S, u R * if R ∈ C ∧ S ∈ C then F.meanMatrix R S else 0 := by
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hR : R ∈ C
          · simp [hR, Finset.mul_sum]
          · simp [hR, (hoff R hR).1]
      _ = ∑ R, u R := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => hcol S
  have hterm : ∀ R, u R * (∑ S, if S ∈ C then F.meanMatrix R S else 0) ≤ u R := fun R => by
    by_cases hR : R ∈ C
    · exact mul_le_of_le_one_right (hpos R hR).1.le (hle R hR)
    · simp [(hoff R hR).1]
  intro R hR
  have h := (Finset.sum_eq_sum_iff_of_le fun R _ => hterm R).1 hsum R (Finset.mem_univ R)
  exact mul_left_cancel₀ (hpos R hR).1.ne' (by rw [h, mul_one])

open scoped Classical in
/-- In a probabilistic system, at a critical class that never branches every monomial of positive
coefficient at a rule of the class refers into the class. -/
theorem exists_mem_exponent_pos_of_forall_le_one (hF : F.IsProbabilistic) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C)
    (hno : ∀ R ∈ C, ∀ k, 0 < F.coeff R k → (∑ S, if S ∈ C then F.exponent R k S else 0) ≤ 1)
    {R : V} (hR : R ∈ C) {k : F.Monomial R} (hk : 0 < F.coeff R k) :
    ∃ S ∈ C, 0 < F.exponent R k S := by
  have hterm : ∀ R ∈ C, ∀ k, F.coeff R k *
      ((∑ S, if S ∈ C then F.exponent R k S else 0 : ℕ) : ℝ) ≤ F.coeff R k := fun R hR k => by
    rcases (F.coeff_nonneg R k).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_of_le_one_right h0.le (by exact_mod_cast hno R hR k h0)
  have hone := F.isProbabilistic_iff.1 hF
  have hrow := sum_ite_meanMatrix_eq_one hC (fun R hR => by
    rw [sum_ite_meanMatrix_eq, ← hone R]
    exact Finset.sum_le_sum fun k _ => hterm R hR k) R hR
  rw [sum_ite_meanMatrix_eq, ← hone R] at hrow
  have h := (Finset.sum_eq_sum_iff_of_le fun k _ => hterm R hR k).1 hrow k (Finset.mem_univ k)
  by_contra hne
  push Not at hne
  have h0 : (∑ S, if S ∈ C then F.exponent R k S else 0) = 0 :=
    Finset.sum_eq_zero fun S _ => by
      split_ifs with hS
      · exact Nat.le_zero.1 (hne S hS)
      · rfl
  rw [h0, Nat.cast_zero, mul_zero] at h
  exact hk.ne h

open scoped Classical in
/-- **A critical class that never branches never finishes.** In a probabilistic system let `C` be a
critical class such that no monomial of positive coefficient at a rule of `C` refers twice into `C`.
Then the extinction probability is zero on `C`. -/
theorem extinctionProb_eq_zero_of_forall_le_one (hF : F.IsProbabilistic) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C)
    (hno : ∀ R ∈ C, ∀ k, 0 < F.coeff R k → (∑ S, if S ∈ C then F.exponent R k S else 0) ≤ 1) :
    ∀ R ∈ C, F.extinctionProb R = 0 := by
  intro R hR
  have hb0 : ∀ S, (0 : ℝ) ≤ if S ∈ C then 0 else 1 := fun S => by split_ifs <;> norm_num
  have hb : ∀ S, F.evalReal (fun T => if T ∈ C then 0 else 1) S ≤ if S ∈ C then 0 else 1 := by
    intro S
    by_cases hS : S ∈ C
    · rw [if_pos hS]
      refine (Finset.sum_eq_zero fun k _ => ?_).le
      rcases (F.coeff_nonneg S k).eq_or_lt with hk | hk
      · rw [← hk, zero_mul]
      · obtain ⟨T, hT, he⟩ := exists_mem_exponent_pos_of_forall_le_one hF hC hno hS hk
        rw [Finset.prod_eq_zero (Finset.mem_univ T) (by simp [hT, he.ne']), mul_zero]
    · rw [if_neg hS]
      refine (evalReal_le_evalReal (y' := 1) hb0 (fun T => ?_) S).trans (congrFun hF S).le
      split_ifs <;> simp
  have h := F.leastSolution_le_ofReal hb0 hb R
  rw [if_pos hR, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  rw [extinctionProb, h, ENNReal.toReal_zero]

section Finishing

variable (hF : F.leastSolution = 1)
include hF

open scoped Classical in
/-- **In a system that finishes every critical class branches inside itself**: some monomial of
positive coefficient at a rule of the class makes at least two references into the class. -/
theorem exists_two_le_of_leastSolution_eq_one {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨R, hR⟩ := hC.1.nonempty
  have h0 := extinctionProb_eq_zero_of_forall_le_one
    (isProbabilistic_of_leastSolution_eq_one F hF) hC
    (fun R hR k hk => Nat.le_of_lt_succ (hne R hR k hk)) R hR
  rw [extinctionProb_eq_one_of_leastSolution_eq_one hF] at h0
  exact one_ne_zero h0

/-- In a system that finishes every critical class has a monomial of positive coefficient with two
different slots in the class. -/
theorem exists_slot_ne_slot_of_leastSolution_eq_one {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) :
    ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ ∃ z₁ z₂ : F.Slot R k, z₁ ≠ z₂ ∧ z₁.1 ∈ C ∧ z₂.1 ∈ C := by
  classical
  obtain ⟨R, hR, k, hk, h2⟩ := exists_two_le_of_leastSolution_eq_one hF hC
  refine ⟨R, hR, k, hk, ?_⟩
  have hcard : (Finset.univ.filter fun z : F.Slot R k => z.1 ∈ C).card =
      ∑ S, if S ∈ C then F.exponent R k S else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  have h1 : 1 < (Finset.univ.filter fun z : F.Slot R k => z.1 ∈ C).card := by
    rw [hcard]
    exact lt_of_lt_of_le one_lt_two (h2.trans_eq (by congr!))
  obtain ⟨z₁, h₁, z₂, h₂, hne⟩ := Finset.one_lt_card.1 h1
  exact ⟨z₁, z₂, hne, (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2⟩

/-! ### Blocks that meet no critical class -/

/-- In a system that finishes the block of the mean matrix on a set of rules meeting no critical
class has spectral radius below one. -/
theorem spectralRadius_blockOn_lt_one_of_finishing {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) :
    spectralRadius ℂ ((blockOn F.meanMatrix N).map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact one_pos
  · exact spectralRadius_blockOn_notReach_lt_one F.meanMatrix_nonneg
      (F.spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one hF) hN

/-- In a system that finishes let `N` be a set of rules meeting no critical class. A nonnegative
vector that vanishes off `N` and lies below its image under the mean matrix on `N` is zero. -/
theorem eq_zero_of_le_mulVec_of_finishing {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {d : V → ℝ} (hd0 : ∀ R, 0 ≤ d R)
    (hdN : ∀ R, R ∉ N → d R = 0) (hd : ∀ R ∈ N, d R ≤ (F.meanMatrix *ᵥ d) R) : d = 0 :=
  eq_zero_of_le_mulVec_blockOn F.meanMatrix_nonneg
    (spectralRadius_blockOn_lt_one_of_finishing hF hN) hd0 hdN hd

/-- In a system that finishes let `N` be a set of rules meeting no critical class. For `e ≥ 0` the
equation `x = e + M_N x`, `M_N` the block of the mean matrix on `N`, has exactly one solution, and
it is nonnegative. -/
theorem exists_affine_blockOn {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {e : V → ℝ} (he : ∀ R, 0 ≤ e R) :
    ∃ x : V → ℝ, (∀ R, 0 ≤ x R) ∧ x = e + blockOn F.meanMatrix N *ᵥ x ∧
      ∀ y : V → ℝ, y = e + blockOn F.meanMatrix N *ᵥ y → y = x :=
  exists_affine_of_spectralRadius_lt_one (blockOn_nonneg F.meanMatrix_nonneg N)
    (spectralRadius_blockOn_lt_one_of_finishing hF hN) he

/-- In a system that finishes let `N` be a set of rules meeting no critical class. Then `1 − M_N` is
invertible, `M_N` the block of the mean matrix on `N`. -/
theorem isUnit_one_sub_blockOn {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) :
    IsUnit (1 - blockOn F.meanMatrix N) :=
  isUnit_one_sub_of_summable_pow_entry fun i j =>
    summable_pow_apply_of_spectralRadius_lt_one
      (spectralRadius_blockOn_lt_one_of_finishing hF hN) i j

end Finishing

end MonotonePolySystem
