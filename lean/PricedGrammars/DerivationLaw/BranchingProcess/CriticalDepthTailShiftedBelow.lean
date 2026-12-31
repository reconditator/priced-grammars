/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.YaglomCore

/-!
# The rules reaching no critical class: geometric decay from a shifted start

At a reducible critical law, on the rules `N₀` that reach no critical class the block of the mean
matrix has radius below one, so any nonnegative sequence with `y_{k+1} ≤ M y_k` on `N₀` decays
geometrically on `N₀`, with a bound proportional to its starting size. Two uses: the depth tail
`𝟙 − 𝔉^k(s)` from any start `s` in `[0, 1]`, and the iterates `M^k w`.

## Main results

* `DepthTail.exists_noCrit_decay` — the geometric decay on `N₀`.
* `DepthTail.one_sub_iterate_le_of_noCrit` — `𝟙 − 𝔉^k(s) ≤ K a r^k` on `N₀` from `s` in `[0, 1]`
  with `𝟙 − s ≤ a` on `N₀`, for constants `K ≥ 0` and `r < 1`.
* `DepthTail.tendsto_pow_mulVec_noCrit` — `(M^k w)_R → 0` for `R ∈ N₀` and `w ≥ 0`, `M` the mean
  matrix.

## Modeling decisions

* `N₀` is the set `{R | no critical class is reachable from R}`; the decay is stated for the
  rules of `N₀` only (the block is closed under references).

## Scope

Reducible critical laws (`ReducibleCritical`); no statement about the critical classes.

## Tags

depth tail, reducible critical, geometric decay
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open _root_.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rules from which no critical class is reachable. -/
def noCrit (M : Matrix V V ℝ) : Set V :=
  {R | ∀ C, IsCriticalClass M C → ∀ c ∈ C, ¬ Matrix.Reachable M R c}

open scoped Classical in
theorem mulVec_eq_blockOn_of_noCrit {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (y : V → ℝ)
    {R : V} (hR : R ∈ noCrit M) :
    (M *ᵥ y) R = (Matrix.blockOn M (noCrit M) *ᵥ fun S => if S ∈ noCrit M then y S else 0) R := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ noCrit M
  · rw [Matrix.blockOn_of_mem hR hS]; simp [hS]
  · have hz : M R S = 0 := by
      by_contra hne
      refine hS fun C hCc c hc hSc => hR C hCc c hc ?_
      exact (Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hM R S) (Ne.symm hne))).trans hM hSc
    rw [hz]; simp [Matrix.blockOn_of_notMem_right hS]

/-- **Geometric decay on the rules reaching no critical class**: a nonnegative sequence with
`y_{k+1} ≤ M y_k` and `y_0 ≤ a` on those rules, `M` the mean matrix, is at most a constant times
`a q^k` there, with `q < 1`. Here the system is probabilistic with critical mean matrix, no critical
class reaches another, and every critical class branches. -/
theorem exists_noCrit_decay {F : MonotonePolySystem V} (hF : ReducibleCritical F) :
    ∃ (hmin hmax q : ℝ), 0 < hmin ∧ hmin ≤ hmax ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (y : ℕ → V → ℝ) (a : ℝ), 0 ≤ a → (∀ k S, 0 ≤ y k S) →
        (∀ k R, R ∈ noCrit F.meanMatrix → y (k + 1) R ≤ (F.meanMatrix *ᵥ y k) R) →
        (∀ R, R ∈ noCrit F.meanMatrix → y 0 R ≤ a) →
        ∀ k R, R ∈ noCrit F.meanMatrix → y k R ≤ a * (hmax / hmin) * q ^ k := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, 1, 0, one_pos, le_rfl, le_rfl, one_pos, fun y a _ _ _ _ k R => (hV.false R).elim⟩
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  have hρ : spectralRadius ℂ ((Matrix.blockOn M (noCrit M)).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hC c hc hcN =>
      hcN C hC c hc (hC.1.connected c hc c hc)
  obtain ⟨h, q, hh, hq0, hq1, hDh⟩ := exists_contraction (Matrix.blockOn_nonneg hMnn _) hρ
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have hmin : ∀ i, h i0 ≤ h i := fun i => hi0 i (Finset.mem_univ i)
  have hmax : ∀ i, h i ≤ h i1 := fun i => hi1 i (Finset.mem_univ i)
  refine ⟨h i0, h i1, q, hh i0, (hmin i1), hq0, hq1, ?_⟩
  intro y a ha hy0 hstep hy00
  have hbd : ∀ R, R ∈ noCrit M → y 0 R ≤ (a / h i0) * h R := fun R hR => by
    have h1 := hy00 R hR
    rw [div_mul_eq_mul_div, le_div_iff₀ (hh i0)]
    exact mul_le_mul h1 (hmin R) (hh i0).le ha
  have key : ∀ k R, R ∈ noCrit M → y k R ≤ (a / h i0) * q ^ k * h R := by
    intro k
    induction k with
    | zero => intro R hR; simpa using hbd R hR
    | succ k ih =>
      intro R hR
      refine (hstep k R hR).trans ?_
      rw [mulVec_eq_blockOn_of_noCrit hMnn _ hR]
      have hc : 0 ≤ (a / h i0) * q ^ k := mul_nonneg (div_nonneg ha (hh i0).le) (pow_nonneg hq0 k)
      calc (Matrix.blockOn M (noCrit M) *ᵥ fun S => if S ∈ noCrit M then y k S else 0) R
          ≤ (Matrix.blockOn M (noCrit M) *ᵥ fun S => (a / h i0) * q ^ k * h S) R := by
            refine Finset.sum_le_sum fun S _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (Matrix.blockOn_nonneg hMnn _ R S)
            by_cases hS : S ∈ noCrit M
            · simpa [hS] using ih S hS
            · simp only [hS, if_false]; exact mul_nonneg hc (hh S).le
        _ = (a / h i0) * q ^ k * (Matrix.blockOn M (noCrit M) *ᵥ h) R := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by ring
        _ ≤ (a / h i0) * q ^ k * (q * h R) := mul_le_mul_of_nonneg_left (hDh R) hc
        _ = (a / h i0) * q ^ (k + 1) * h R := by ring
  intro k R hR
  refine (key k R hR).trans ?_
  have hc : 0 ≤ (a / h i0) * q ^ k := mul_nonneg (div_nonneg ha (hh i0).le) (pow_nonneg hq0 k)
  calc (a / h i0) * q ^ k * h R ≤ (a / h i0) * q ^ k * h i1 :=
        mul_le_mul_of_nonneg_left (hmax R) hc
    _ = a * (h i1 / h i0) * q ^ k := by ring

/-- **The depth tail from any start `s` in `[0, 1]`, on the rules reaching no critical class**: if
`𝟙 − s ≤ a` there, `a ≥ 0`, then `𝟙 − 𝔉^k(s) ≤ K a r^k` there, with constants `K ≥ 0` and `r < 1`.
Here the system is probabilistic with critical mean matrix, no critical class reaches another, and
every critical class branches. -/
theorem one_sub_iterate_le_of_noCrit {F : MonotonePolySystem V} (hF : ReducibleCritical F) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ (s : V → ℝ) (a : ℝ), 0 ≤ a →
      s ∈ Set.Icc (0 : V → ℝ) 1 → (∀ R, R ∈ noCrit F.meanMatrix → 1 - s R ≤ a) →
      ∀ (k : ℕ) (R : V), R ∈ noCrit F.meanMatrix → 1 - (F.evalReal)^[k] s R ≤ K * a * r ^ k := by
  obtain ⟨hmin, hmax, q, hmin0, hle, hq0, hq1, hdec⟩ := exists_noCrit_decay hF
  refine ⟨hmax / hmin, max q (1 / 2), div_nonneg (hmin0.trans_le hle).le hmin0.le,
    lt_max_of_lt_right (by norm_num), max_lt hq1 (by norm_num), fun s a ha hs hsa k R hR => ?_⟩
  have h0 := fun k S => F.iterate_evalReal_nonneg_of_nonneg hs.1 k S
  have h1 := fun k S => F.iterate_evalReal_le_one_of_le_one hF.probabilistic hs.1 hs.2 k S
  have := hdec (fun k => 1 - (F.evalReal)^[k] s) a ha
    (fun k S => by have := h1 k S; simp only [Pi.sub_apply, Pi.one_apply]; linarith)
    (fun k R _ => by
      have := F.one_sub_evalReal_le hF.probabilistic (y := (F.evalReal)^[k] s) (h0 k) (h1 k) R
      rw [Function.iterate_succ_apply']
      exact this)
    (fun R hR => by simpa using hsa R hR) k R hR
  refine this.trans ?_
  have hpos : 0 ≤ a * (hmax / hmin) := mul_nonneg ha (div_nonneg (hmin0.trans_le hle).le hmin0.le)
  calc a * (hmax / hmin) * q ^ k ≤ a * (hmax / hmin) * (max q (1 / 2)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 (le_max_left _ _) k) hpos
    _ = hmax / hmin * a * (max q (1 / 2)) ^ k := by ring

/-- `(M^k w)_R → 0` on the rules reaching no critical class, for `w ≥ 0`. Here the system is
probabilistic with critical mean matrix `M`, no critical class reaches another, and every critical
class branches. -/
theorem tendsto_pow_mulVec_noCrit {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V} (hR : R ∈ noCrit F.meanMatrix) :
    Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 0) := by
  obtain ⟨hmin, hmax, q, hmin0, hle, hq0, hq1, hdec⟩ := exists_noCrit_decay hF
  set a : ℝ := ∑ S, w S with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun S _ => hw S
  have hyk : ∀ k S, 0 ≤ ((F.meanMatrix ^ k) *ᵥ w) S := fun k S =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (Matrix.pow_apply_nonneg F.meanMatrix_nonneg k S j) (hw j)
  have := hdec (fun k => (F.meanMatrix ^ k) *ᵥ w) a ha0 hyk
    (fun k R _ => (Matrix.pow_succ_mulVec_apply_eq_sum _ _ k R).le)
    (fun R _ => by
      simp only [pow_zero, Matrix.one_mulVec]
      exact Finset.single_le_sum (f := w) (fun S _ => hw S) (Finset.mem_univ R))
  refine squeeze_zero (fun k => hyk k R) (fun k => this k R hR) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (a * (hmax / hmin))

end PricedGrammars.DepthTail
