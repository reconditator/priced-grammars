/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Pricing.SizeBiasedShares

/-!
# A lower bound on the global rate at a rule by the block radii of the cyclic components it reaches

A finite skeleton is read as a countable skeleton (`Skeleton.toCountableSkeleton`)
and a proper law as a law of it (`Skeleton.toProperLaw`). At a proper strictly positive law, at
any rule `R` and any cyclic component `C` that `R` reaches through the mean matrix (some power
`M_Q^k` positive from `R` to a rule of `C`), the global rate at `R` is at least the block radius of
`C`. The rule need not lie in `C`, and `C` need not have the largest block radius.

## Main results

* `Skeleton.ofReal_componentRadius_le_globalRate_toProperLaw` — at a
  proper strictly positive law, if `(M_Q^k)(R, S) > 0` for a rule `S` of a cyclic component `C`,
  then `ρ(M_Q|_C) ≤ ρ_glob(R)` (in `[0, ∞]`).

## Modeling decisions

* Reaching is stated through the mean matrix, `0 < (M_Q^k)(R, S)`; at a strictly positive law a
  power of the mean matrix is positive exactly along a path of references, so no separate
  reachability relation is used.
* The block radius is the finite `Matrix.componentRadius` of the mean matrix, cast to `[0, ∞]`.

## Scope

* Only the lower bound is proved here. The matching upper bound — the global rate at `R` is at
  most the largest block radius of the cyclic components `R` reaches (and `0` when it reaches
  none) — is not proved here, nor is the dial limit set at a rule outside every cyclic
  component of largest block radius.

## Tags

global rate, row growth rate, cyclic component, block radius, Perron vector, countable skeleton
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The global rate at a rule is at least the block radius of a cyclic component it reaches.**
At a proper strictly positive law, if some power of the mean matrix
is positive from `R` to a rule `S` of a cyclic component `C`, then the block radius of `C` is at
most the global rate at `R` of the law read on the countable skeleton: a right Perron vector of
the block, carried from `S` back to `R`, keeps the row sums of `M_Q^{n+k}` at `R` at least a
positive multiple of `ρ(M_Q|_C)^n`. -/
theorem ofReal_componentRadius_le_globalRate_toProperLaw {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R S : V} (hS : S ∈ C) {k : ℕ}
    (hk : 0 < (G.meanMatrix Q ^ k) R S) :
    ENNReal.ofReal ((G.meanMatrix Q).componentRadius C) ≤
      (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R := by
  set M := G.meanMatrix Q with hMdef
  set r := M.componentRadius C with hrdef
  have hM : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg hQp.1
  have hr0 : 0 < r := componentRadius_meanMatrix_pos hQ hC
  have hK : (G.toCountableSkeleton).meanMatrix (G.toProperLaw Q hQp).rows =
      NonnegKernel.ofMatrix M := by
    rw [rows_toProperLaw]; exact meanMatrix_toCountableSkeleton hQp.1
  obtain ⟨v, hv⟩ := exists_isRightPerronVectorOn hQ hC
  have hmono : ∀ (A : Matrix V V ℝ), (∀ i j, 0 ≤ A i j) → ∀ x y : V → ℝ, (∀ T, x T ≤ y T) →
      ∀ T, (A *ᵥ x) T ≤ (A *ᵥ y) T := fun A hA x y hxy T =>
    Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hxy U) (hA T U)
  set w : V → ℝ := fun T => if T ∈ C then v T else 0 with hwdef
  have hw0 : ∀ T, 0 ≤ w T := fun T => by
    simp only [hwdef]; split_ifs with h
    · exact (hv.1 T h).le
    · exact le_rfl
  have hMw : ∀ T, r * w T ≤ (M *ᵥ w) T := fun T => by
    by_cases hT : T ∈ C
    · have h1 : (M *ᵥ w) T = ∑ U ∈ C, M T U * v U := by
        simp only [Matrix.mulVec, dotProduct, hwdef, mul_ite, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, hv.2 T hT]
      simp only [hwdef, if_pos hT]
      exact le_rfl
    · have h1 : w T = 0 := by simp [hwdef, hT]
      rw [h1, mul_zero]
      exact Finset.sum_nonneg fun U _ => mul_nonneg (hM T U) (hw0 U)
  have hpow : ∀ n : ℕ, ∀ T, r ^ n * w T ≤ (M ^ n *ᵥ w) T := by
    intro n
    induction n with
    | zero => intro T; simp
    | succ n ih =>
      intro T
      have h1 := hmono M hM (fun U => r ^ n * w U) (M ^ n *ᵥ w) ih T
      have h2 : (M *ᵥ fun U => r ^ n * w U) T = r ^ n * (M *ᵥ w) T := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [pow_succ' M n, ← Matrix.mulVec_mulVec]
      calc r ^ (n + 1) * w T = r ^ n * (r * w T) := by ring
        _ ≤ r ^ n * (M *ᵥ w) T := mul_le_mul_of_nonneg_left (hMw T) (pow_nonneg hr0.le n)
        _ ≤ _ := h2 ▸ h1
  set B : ℝ := ∑ U ∈ C, v U with hBdef
  have hB : 0 < B := Finset.sum_pos (fun U hU => hv.1 U hU) ⟨S, hS⟩
  have hwB : ∀ T, w T ≤ B := fun T => by
    by_cases hT : T ∈ C
    · simp only [hwdef, if_pos hT]
      exact Finset.single_le_sum (fun U hU => (hv.1 U hU).le) hT
    · simp only [hwdef, if_neg hT]; exact hB.le
  have hrow : ∀ n : ℕ, v S / B * r ^ n ≤ (M ^ n *ᵥ fun _ => (1 : ℝ)) S := by
    intro n
    have h1 := hpow n S
    have h2 := hmono (M ^ n) (Matrix.pow_apply_nonneg hM n) w (fun _ => B) hwB S
    have h3 : (M ^ n *ᵥ fun _ => B) S = B * (M ^ n *ᵥ fun _ => (1 : ℝ)) S := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_one]
      exact Finset.sum_congr rfl fun U _ => mul_comm _ _
    have hwS : w S = v S := by simp [hwdef, hS]
    rw [hwS] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B, ← h3, mul_comm]
    exact h1.trans h2
  set c : ℝ := (M ^ k) R S * (v S / B) / r ^ k with hcdef
  have hc : 0 < c := div_pos (mul_pos hk (div_pos (hv.1 S hS) hB)) (pow_pos hr0 k)
  have hreal : ∀ m : ℕ, k ≤ m → c * r ^ m ≤ (M ^ m *ᵥ fun _ => (1 : ℝ)) R := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hsplit : (M ^ (k + n) *ᵥ fun _ => (1 : ℝ)) R =
        ∑ U, (M ^ k) R U * (M ^ n *ᵥ fun _ => (1 : ℝ)) U := by
      rw [pow_add, ← Matrix.mulVec_mulVec]; rfl
    have hnn : ∀ U, 0 ≤ (M ^ k) R U * (M ^ n *ᵥ fun _ => (1 : ℝ)) U := fun U =>
      mul_nonneg (Matrix.pow_apply_nonneg hM k R U)
        (Finset.sum_nonneg fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hM n U T) zero_le_one)
    rw [hsplit]
    calc c * r ^ (k + n) = (M ^ k) R S * (v S / B * r ^ n) := by
          rw [hcdef, pow_add]; field_simp
      _ ≤ (M ^ k) R S * (M ^ n *ᵥ fun _ => (1 : ℝ)) S :=
          mul_le_mul_of_nonneg_left (hrow n) hk.le
      _ ≤ _ := Finset.single_le_sum (fun U _ => hnn U) (Finset.mem_univ S)
  have hev : ∀ m : ℕ, k ≤ m → ENNReal.ofReal c * ENNReal.ofReal r ^ m ≤
      ((G.toCountableSkeleton).meanMatrix (G.toProperLaw Q hQp).rows ^ m •
        fun _ => (1 : ℝ≥0∞)) R := by
    intro m hm
    rw [hK, NonnegKernel.ofMatrix_pow hM m,
      show (fun _ => (1 : ℝ≥0∞)) = fun j : V => ENNReal.ofReal ((fun _ => (1 : ℝ)) j) by simp,
      NonnegKernel.ofMatrix_smul (Matrix.pow_apply_nonneg hM m) (fun _ => zero_le_one),
      ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hreal m hm)
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hlim := (ENNReal.tendsto_mul_pow_rpow_one_div (ENNReal.ofReal_pos.2 hc).ne'
    ENNReal.ofReal_ne_top (ENNReal.ofReal r)).eventually (lt_mem_nhds hb)
  refine le_limsup_of_frequently_le ((hlim.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop 1))).frequently.mono fun n ⟨hbn, hkn, _⟩ =>
      hbn.le.trans (ENNReal.rpow_le_rpow (hev n hkn) (by positivity)))

end Skeleton

end PricedGrammars
