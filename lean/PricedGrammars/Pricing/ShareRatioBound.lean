/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ThomsonEquality

/-!
# How far two share vectors can move the solved charge

Compare two positive unnormalised shares of a grammar with the same total at every rule, at most the
production count. How far apart can their solved charges be? The *spread* `Λ_R` of the two rows of
shares at a rule `R` is the largest quotient of a share of the second by the share of the first over
the smallest such quotient. On a productive skeleton, at a positive charge, the two solved charges
of a rule `s` differ by a factor of at most the product of the spreads over the rules reachable from
`s`. Neither the charge nor the reference counts enter the bound. The proof compares shares that
differ in one row at a time.

## Main definitions

* `Skeleton.shareSpread` — the spread of two rows of shares at a rule: the largest ratio `m'_p/m_p`
  over the smallest.

## Main results

On a productive skeleton, at a positive charge, between two positive unnormalised shares with equal
totals at every rule, the totals at most the production counts:

* `Skeleton.chargedLfp_le_mul_of_row_change` — a change of the row of one rule `R` with
  `Y·m_p ≤ m'_p ≤ X·m_p` there moves every solved charge by a factor of at most `X/Y`.
* `Skeleton.chargedLfp_le_prod_mul` — the bound with factors `X_R/Y_R`, from any bounds
  `Y_R·m_p ≤ m'_p ≤ X_R·m_p` at every rule.
* `Skeleton.chargedLfp_le_prod_shareSpread_mul`, `Skeleton.chargedLfp_le_prod_shareSpread_mul_symm`
  — `Γ̄_m(s) ≤ (∏ Λ_R)·Γ̄_{m'}(s)` and the same with the two exchanged, the product over the rules
  reachable from `s`.
* `Skeleton.abs_log_chargedLfp_sub_le` — `|ln Γ̄_{m'}(s) − ln Γ̄_m(s)| ≤ Σ ln Λ_R` over the same
  rules; `Skeleton.IsShareVector.abs_log_chargedLfp_sub_le` — for two share vectors.

## Modeling decisions

* The spread is a quotient of a maximum by a minimum over the productions of the rule, both positive
  for positive shares; its logarithm is the oscillation of `ln (m'/m)` over the row
  (`Skeleton.log_shareSpread`).
* The rules the solved charge of `s` reads are the rules reachable from `s`, `s` included; rows
  elsewhere may differ in any way that keeps the hypotheses.
* Shares are positive; the totals are equal and at most the production count. A share vector has the
  production count as its total.

## Scope

* An upper bound for the change of the solved charge, for finite skeletons; no lower bound is
  proved here.
* Nothing is proved here for shares whose totals differ or exceed the production count, and the
  bound can fail there (`ShareRatioBoundWitness.totals_must_agree`,
  `ShareRatioBoundWitness.totals_at_most_count`).

## Tags

solved charge, share vector, oscillation, perturbation bound, reachability
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m m' : G.ProdFun}

/-! ### One production -/

/-- At a positive charge, if `x ≤ t·y` at every rule, `t > 1`, then the charge through a production
at `x` is less than `t` times that at `y`: the charge of the production itself does not grow. -/
theorem prodCharge_lt_mul (hγ : G.IsPositiveCharge γ) {x y : V → ℝ} {t : ℝ} (ht : 1 < t)
    (h : ∀ S, x S ≤ t * y S) {R : V} (p : G.Production R) :
    G.prodCharge γ x p < t * G.prodCharge γ y p := by
  have h1 : ∑ S, (G.mult R p S : ℝ) * x S ≤ t * ∑ S, (G.mult R p S : ℝ) * y S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    calc _ ≤ (G.mult R p S : ℝ) * (t * y S) :=
          mul_le_mul_of_nonneg_left (h S) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h2 := hγ R p
  simp only [prodCharge]
  nlinarith

/-- At a positive charge, if `1/y ≤ 1/x + M` at every rule, `x` and `y` positive and `M > 0`, then
the reciprocal of the charge through a production at `y` is less than that at `x` plus `M`. -/
theorem inv_prodCharge_lt_add (hγ : G.IsPositiveCharge γ) {x y : V → ℝ} (hx : ∀ S, 0 < x S)
    (hy : ∀ S, 0 < y S) {M : ℝ} (hM : 0 < M) (h : ∀ S, (y S)⁻¹ ≤ (x S)⁻¹ + M) {R : V}
    (p : G.Production R) :
    (G.prodCharge γ y p)⁻¹ < (G.prodCharge γ x p)⁻¹ + M := by
  have hX := prodCharge_pos_of_pos_charge hγ (fun S => (hx S).le) p
  have hY := prodCharge_pos_of_pos_charge hγ (fun S => (hy S).le) p
  have hd : 0 < 1 + M * G.prodCharge γ x p := by positivity
  have h1 : ∀ S, (G.mult R p S : ℝ) * x S ≤
      (1 + M * G.prodCharge γ x p) * ((G.mult R p S : ℝ) * y S) := by
    intro S
    rcases Nat.eq_zero_or_pos (G.mult R p S) with h0 | h0
    · simp [h0]
    have hc : (1 : ℝ) ≤ G.mult R p S := by exact_mod_cast h0
    have h2 : x S ≤ G.prodCharge γ x p := by
      have h3 : (G.mult R p S : ℝ) * x S ≤ ∑ T, (G.mult R p T : ℝ) * x T :=
        Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ) * x T)
          (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T).le) (Finset.mem_univ S)
      have h4 := hγ R p
      have h5 := le_mul_of_one_le_left (hx S).le hc
      simp only [prodCharge]
      linarith
    have h3 : x S ≤ (1 + M * x S) * y S := by
      have h4 := h S
      have := hx S
      have := hy S
      rw [inv_le_iff_one_le_mul₀ (hy S)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (hx S).le
      have h6 : x S * (y S * ((x S)⁻¹ + M)) = (1 + M * x S) * y S := by field_simp
      nlinarith
    have h4 : (1 + M * x S) * y S ≤ (1 + M * G.prodCharge γ x p) * y S :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hy S).le
    calc _ ≤ (G.mult R p S : ℝ) * ((1 + M * G.prodCharge γ x p) * y S) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h2 : G.prodCharge γ x p < (1 + M * G.prodCharge γ x p) * G.prodCharge γ y p := by
    have h3 := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => h1 S
    rw [← Finset.mul_sum] at h3
    have h4 := hγ R p
    have h5 : γ R p < (1 + M * G.prodCharge γ x p) * γ R p :=
      lt_mul_of_one_lt_left h4 (by nlinarith)
    calc G.prodCharge γ x p = γ R p + ∑ S, (G.mult R p S : ℝ) * x S := rfl
      _ < (1 + M * G.prodCharge γ x p) * γ R p +
          (1 + M * G.prodCharge γ x p) * ∑ S, (G.mult R p S : ℝ) * y S :=
          add_lt_add_of_lt_of_le h5 h3
      _ = _ := by rw [← mul_add]; rfl
  rw [inv_lt_iff_one_lt_mul₀ hY]
  have h3 : (G.prodCharge γ x p)⁻¹ + M = (1 + M * G.prodCharge γ x p) / G.prodCharge γ x p := by
    field_simp
  rw [h3, div_mul_eq_mul_div, one_lt_div hX]
  exact h2

/-! ### One row -/

/-- Let `m` be positive weights on a finite type and `m'` weights with `Y·m_i ≤ m'_i ≤ X·m_i`,
`Y > 0`. Let `a ≤ a'`, strictly at some index, with `t·a ≤ a'`. If `a` has `m`-weighted sum zero and
`a'` has `m'`-weighted sum zero, then `t ≤ X/Y`. -/
private theorem le_div_of_sum_mul_eq_zero {ι : Type*} [Fintype ι] {m m' a a' : ι → ℝ}
    {t X Y : ℝ} (hm : ∀ i, 0 < m i) (hY : 0 < Y) (hlow : ∀ i, Y * m i ≤ m' i)
    (hhigh : ∀ i, m' i ≤ X * m i) (hle : ∀ i, a i ≤ a' i) (hlt : ∃ i, a i < a' i)
    (hta : ∀ i, t * a i ≤ a' i) (hbal : ∑ i, m i * a i = 0) (hbal' : ∑ i, m' i * a' i = 0) :
    t ≤ X / Y := by
  obtain ⟨j, hj⟩ := hlt
  have hm' : ∀ i, 0 < m' i := fun i => (mul_pos hY (hm i)).trans_le (hlow i)
  rcases le_total t 0 with ht | ht
  · have hYX : Y ≤ X := le_of_mul_le_mul_right ((hlow j).trans (hhigh j)) (hm j)
    exact ht.trans (div_nonneg (hY.le.trans hYX) hY.le)
  -- positive and negative parts
  have hpm : ∀ i, a i = max (a i) 0 - max (-a i) 0 := fun i => by
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  set K := ∑ i, m i * max (a i) 0 with hK
  have hK' : ∑ i, m i * max (-a i) 0 = K := by
    have h3 : ∑ i, m i * a i = K - ∑ i, m i * max (-a i) 0 := by
      rw [hK, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, ← hpm]
    linarith
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (le_max_right _ _)
  have h3 : t * (Y * K) ≤ X * K := by
    have h4 : ∀ i, t * (Y * (m i * max (a i) 0)) - X * (m i * max (-a i) 0) ≤ m' i * a' i := by
      intro i
      rcases le_total 0 (a i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), mul_zero, mul_zero, sub_zero]
        calc _ = Y * m i * (t * a i) := by ring
          _ ≤ m' i * (t * a i) := mul_le_mul_of_nonneg_right (hlow i) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hta i) (hm' i).le
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), mul_zero, mul_zero, mul_zero, zero_sub]
        calc _ = X * m i * a i := by ring
          _ ≤ m' i * a i := mul_le_mul_of_nonpos_right (hhigh i) h
          _ ≤ _ := mul_le_mul_of_nonneg_left (hle i) (hm' i).le
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
    rw [hbal', Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hK'] at h5
    linarith
  rcases hK0.eq_or_lt with h0 | h0
  · -- with no positive part, `a` vanishes and the second sum is positive
    exfalso
    have h4 : ∀ i, 0 ≤ a i := fun i => by
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hm k).le
        (le_max_right (-a k) 0)).1 (hK'.trans h0.symm) i (Finset.mem_univ i)
      have h6 := (mul_eq_zero.1 h5).resolve_left (hm i).ne'
      have := le_max_left (-a i) 0
      linarith
    have h5 : 0 < ∑ i, m' i * a' i :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hm' i).le ((h4 i).trans (hle i)))
        ⟨j, Finset.mem_univ j, mul_pos (hm' j) ((h4 j).trans_lt hj)⟩
    exact h5.ne' hbal'
  · rw [le_div_iff₀ hY]
    exact le_of_mul_le_mul_right (by linarith) h0

/-- **A change of one row.** On a productive skeleton, at a positive charge, let `m` and `m'` be
positive unnormalised shares that agree at every rule but `R`, with equal totals at `R` and every
total at most the production count. If `Y·m_p ≤ m'_p ≤ X·m_p` at every production of `R`, `Y > 0`,
then every solved charge at `m` is at most `X/Y` times that at `m'`. -/
theorem chargedLfp_le_mul_of_row_change (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hm' : G.IsUnnormalizedShares m') (hG : G.Productive) {R : V}
    (hoff : ∀ A, A ≠ R → m' A = m A) (hsum : ∑ p, m' R p = ∑ p, m R p)
    (hle : ∀ A, ∑ p, m A p ≤ (G.n A : ℝ)) {X Y : ℝ} (hY : 0 < Y)
    (hlow : ∀ p, Y * m R p ≤ m' R p) (hhigh : ∀ p, m' R p ≤ X * m R p) (A : V) :
    G.chargedLfp γ m A ≤ X / Y * G.chargedLfp γ m' A := by
  classical
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hΓ' := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm' hG
  set Γ := G.chargedLfp γ m
  set Γ' := G.chargedLfp γ m'
  have hpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hpos' : ∀ S, 0 < Γ' S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm' hΓ'
  have hpc : ∀ {T : V} (p : G.Production T), 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hpc' : ∀ {T : V} (p : G.Production T), 0 < G.prodCharge γ Γ' p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ'.1 p
  have hu : ∀ T, (G.n T : ℝ) * (Γ T)⁻¹ = ∑ p, m T p * (G.prodCharge γ Γ p)⁻¹ := fun T =>
    (sum_mul_inv_prodCharge_fixed hΓ T).symm
  have hu' : ∀ T, (G.n T : ℝ) * (Γ' T)⁻¹ = ∑ p, m' T p * (G.prodCharge γ Γ' p)⁻¹ := fun T =>
    (sum_mul_inv_prodCharge_fixed hΓ' T).symm
  have hn : ∀ T, (0 : ℝ) < G.n T := fun T => by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero T)
  obtain ⟨p₀⟩ := G.nonempty R
  have hXY : 1 ≤ X / Y := by
    rw [one_le_div hY]
    exact le_of_mul_le_mul_right ((hlow p₀).trans (hhigh p₀)) (hm R p₀)
  have : Nonempty V := ⟨R⟩
  -- the largest factor
  obtain ⟨T, hT⟩ := Finite.exists_max fun S => Γ S / Γ' S
  set t := Γ T / Γ' T with ht
  have hmul : ∀ S, Γ S ≤ t * Γ' S := fun S => (div_le_iff₀ (hpos' S)).1 (hT S)
  refine (hmul A).trans (mul_le_mul_of_nonneg_right ?_ (hpos' A).le)
  rcases le_or_gt t 1 with ht1 | ht1
  · exact ht1.trans hXY
  -- it is attained at the changed rule
  have hTR : T = R := by
    by_contra hne
    have h1 : (G.n T : ℝ) * (Γ' T)⁻¹ < t * ((G.n T : ℝ) * (Γ T)⁻¹) := by
      rw [hu' T, hu T, Finset.mul_sum, hoff T hne]
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 (G.nonempty T))
        fun p _ => ?_
      have h2 := prodCharge_lt_mul hγ ht1 hmul p
      have h3 : (G.prodCharge γ Γ' p)⁻¹ < t * (G.prodCharge γ Γ p)⁻¹ := by
        rw [← div_eq_mul_inv, inv_lt_iff_one_lt_mul₀ (hpc' p), div_mul_eq_mul_div,
          one_lt_div (hpc p)]
        exact h2
      calc _ < m T p * (t * (G.prodCharge γ Γ p)⁻¹) := mul_lt_mul_of_pos_left h3 (hm T p)
        _ = _ := by ring
    have h2 : t * ((G.n T : ℝ) * (Γ T)⁻¹) = (G.n T : ℝ) * (Γ' T)⁻¹ := by
      have := (hpos T).ne'
      rw [ht]; field_simp
    exact absurd h2 h1.ne'
  subst hTR
  -- so is the largest difference of the reciprocals
  set M := (Γ' T)⁻¹ - (Γ T)⁻¹ with hMdef
  have hMt : (Γ' T)⁻¹ = t * (Γ T)⁻¹ := by
    have := (hpos T).ne'
    rw [ht]; field_simp
  have hM : 0 < M := by
    rw [hMdef, hMt]
    have := inv_pos.2 (hpos T)
    nlinarith
  have hadd : ∀ S, (Γ' S)⁻¹ ≤ (Γ S)⁻¹ + M := by
    obtain ⟨B, hB⟩ := Finite.exists_max fun S => (Γ' S)⁻¹ - (Γ S)⁻¹
    by_cases hBT : B = T
    · intro S
      have := hB S
      rw [hBT] at this
      linarith
    exfalso
    set N := (Γ' B)⁻¹ - (Γ B)⁻¹ with hN
    have hN0 : 0 < N := hM.trans_le (hB T)
    have h1 : (G.n B : ℝ) * (Γ' B)⁻¹ < (G.n B : ℝ) * (Γ B)⁻¹ + (G.n B : ℝ) * N := by
      rw [hu' B, hu B, hoff B hBT]
      calc _ < ∑ p, m B p * ((G.prodCharge γ Γ p)⁻¹ + N) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 (G.nonempty B)) fun p _ =>
              mul_lt_mul_of_pos_left (inv_prodCharge_lt_add hγ hpos hpos' hN0
                (fun S => by linarith [hB S]) p) (hm B p)
        _ = ∑ p, m B p * (G.prodCharge γ Γ p)⁻¹ + (∑ p, m B p) * N := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ _ := by gcongr; exact hle B
    rw [hN] at h1
    nlinarith [hn B]
  -- the balance of the changed row
  set s := ∑ p, m T p with hs
  have hs0 : 0 < s := Finset.sum_pos (fun p _ => hm T p) (Finset.univ_nonempty_iff.2 (G.nonempty T))
  set U := (G.n T : ℝ) * (Γ T)⁻¹ with hU
  have hU0 : 0 < U := mul_pos (hn T) (inv_pos.2 (hpos T))
  set a : G.Production T → ℝ := fun p => U / s - (G.prodCharge γ Γ p)⁻¹ with ha
  set a' : G.Production T → ℝ := fun p => t * U / s - (G.prodCharge γ Γ' p)⁻¹ with ha'
  have hbal : ∑ p, m T p * a p = 0 := by
    simp only [ha, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hu T, ← hs]
    field_simp
    ring
  have hbal' : ∑ p, m' T p * a' p = 0 := by
    simp only [ha', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hu' T, hsum, hMt]
    rw [hU]
    field_simp
    ring
  have h1 : ∀ p, a p < a' p := by
    intro p
    have h2 := inv_prodCharge_lt_add hγ hpos hpos' hM hadd p
    have h3 : M ≤ t * U / s - U / s := by
      have h4 : t * U / s - U / s = (G.n T : ℝ) * M / s := by
        rw [hMdef, hMt, hU]; ring
      rw [h4, le_div_iff₀ hs0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle T) hM.le
    simp only [ha, ha']
    linarith
  have h2 : ∀ p, t * a p ≤ a' p := by
    intro p
    have h3 : (G.prodCharge γ Γ' p)⁻¹ ≤ t * (G.prodCharge γ Γ p)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (hpc' p), div_mul_eq_mul_div,
        one_le_div (hpc p)]
      exact (prodCharge_lt_mul hγ ht1 hmul p).le
    simp only [ha, ha']
    have h4 : t * (U / s - (G.prodCharge γ Γ p)⁻¹) =
        t * U / s - t * (G.prodCharge γ Γ p)⁻¹ := by ring
    linarith
  obtain ⟨q⟩ := G.nonempty T
  exact le_div_of_sum_mul_eq_zero (hm T) hY hlow hhigh (fun p => (h1 p).le) ⟨q, h1 q⟩ h2 hbal
    hbal'

/-! ### Every row -/

/-- **The solved charge from bounds on the ratios of the shares.** On a productive skeleton, at a
positive charge, let `m` and `m'` be positive unnormalised shares with equal totals, at most the
production counts. If `Y_R·m_p ≤ m'_p ≤ X_R·m_p` with `Y_R > 0` at the productions of every rule,
the solved charge of `s` at `m` is at most `∏ X_R/Y_R` times that at `m'`, the product over the
rules reachable from `s`. -/
theorem chargedLfp_le_prod_mul (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hm' : G.IsUnnormalizedShares m') (hG : G.Productive)
    (hsum : ∀ R, ∑ p, m' R p = ∑ p, m R p) (hle : ∀ R, ∑ p, m R p ≤ (G.n R : ℝ)) {X Y : V → ℝ}
    (hY : ∀ R, 0 < Y R) (hlow : ∀ R p, Y R * m R p ≤ m' R p)
    (hhigh : ∀ R p, m' R p ≤ X R * m R p) (s : V) [DecidablePred (G.Reach s)] :
    G.chargedLfp γ m s ≤ (∏ R with G.Reach s R, X R / Y R) * G.chargedLfp γ m' s := by
  classical
  -- the rows of a set of rules replaced
  let c : Finset V → G.ProdFun := fun F R => if R ∈ F then m' R else m R
  have hc : ∀ F, G.IsUnnormalizedShares (c F) := fun F R p => by
    simp only [c]; split_ifs
    exacts [hm' R p, hm R p]
  have hcs : ∀ F R, ∑ p, c F R p = ∑ p, m R p := fun F R => by
    simp only [c]; split_ifs
    exacts [hsum R, rfl]
  have hXY : ∀ R, 0 ≤ X R / Y R := fun R => by
    obtain ⟨p⟩ := G.nonempty R
    refine div_nonneg ?_ (hY R).le
    exact le_of_mul_le_mul_right (by
      rw [zero_mul]; exact (hm' R p).le.trans (hhigh R p)) (hm R p)
  have hF : ∀ F : Finset V, ∀ A, G.chargedLfp γ m A ≤
      (∏ R ∈ F, X R / Y R) * G.chargedLfp γ (c F) A := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro A; simp [c]
    | insert R F hR ih =>
      intro A
      have h1 := chargedLfp_le_mul_of_row_change (m := c F) (m' := c (insert R F)) hγ (hc _) (hc _)
        hG (R := R) (fun B hB => by simp [c, Finset.mem_insert, hB])
        (by rw [hcs, hcs]) (fun B => (hcs F B).trans_le (hle B)) (hY R)
        (fun p => by simpa [c, hR] using hlow R p) (fun p => by simpa [c, hR] using hhigh R p) A
      rw [Finset.prod_insert hR]
      calc _ ≤ _ := ih A
        _ ≤ (∏ R ∈ F, X R / Y R) * (X R / Y R * G.chargedLfp γ (c (insert R F)) A) :=
            mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun R _ => hXY R)
        _ = _ := by ring
  have h1 := hF (Finset.univ.filter (G.Reach s)) s
  have h2 : G.chargedLfp γ (c (Finset.univ.filter (G.Reach s))) s = G.chargedLfp γ m' s :=
    chargedLfp_congr_reach (fun _ _ _ => rfl) fun R hR p => by simp [c, hR]
  rwa [h2] at h1

/-! ### The spread -/

/-- **The spread of two rows of shares** at a rule: the largest of the ratios `m'_p/m_p` over the
smallest. A zero share `m_p` gives a zero ratio (Lean's `a / 0 = 0`), and where the smallest ratio
is zero the spread is `0`. -/
noncomputable def shareSpread (m m' : G.ProdFun) (R : V) : ℝ :=
  (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (G.nonempty R)) fun p => m' R p / m R p) /
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R)) fun p => m' R p / m R p

/-- The smallest ratio of two positive rows is positive. -/
theorem inf'_div_pos (hm : G.IsUnnormalizedShares m) (hm' : G.IsUnnormalizedShares m') (R : V) :
    0 < Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R)) fun p => m' R p / m R p :=
  (Finset.lt_inf'_iff _).2 fun p _ => div_pos (hm' R p) (hm R p)

/-- The spread of two positive rows is at least `1`. -/
theorem one_le_shareSpread (hm : G.IsUnnormalizedShares m) (hm' : G.IsUnnormalizedShares m')
    (R : V) : 1 ≤ shareSpread m m' R := by
  obtain ⟨p⟩ := G.nonempty R
  rw [shareSpread, one_le_div (inf'_div_pos hm hm' R)]
  exact (Finset.inf'_le _ (Finset.mem_univ p)).trans
    (Finset.le_sup' (f := fun p => m' R p / m R p) (Finset.mem_univ p))

/-- For positive unnormalised shares `m` and `m'`, the logarithm of the spread is the oscillation of
`ln (m'/m)` over the productions of the rule: its largest value minus its smallest. -/
theorem log_shareSpread (hm : G.IsUnnormalizedShares m) (hm' : G.IsUnnormalizedShares m') (R : V) :
    Real.log (shareSpread m m' R) =
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (G.nonempty R))
        fun p => Real.log (m' R p / m R p)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R))
        fun p => Real.log (m' R p / m R p) := by
  have hne := Finset.univ_nonempty_iff.2 (G.nonempty R)
  have hpos : ∀ p, 0 < m' R p / m R p := fun p => div_pos (hm' R p) (hm R p)
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne fun p => m' R p / m R p
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' hne fun p => m' R p / m R p
  have h1 : (Finset.univ.sup' hne fun p => Real.log (m' R p / m R p)) =
      Real.log (m' R p / m R p) := by
    refine le_antisymm (Finset.sup'_le _ _ fun r _ => Real.log_le_log (hpos r) ?_)
      (Finset.le_sup' (f := fun p => Real.log (m' R p / m R p)) (Finset.mem_univ p))
    rw [← hp]
    exact Finset.le_sup' (f := fun p => m' R p / m R p) (Finset.mem_univ r)
  have h2 : (Finset.univ.inf' hne fun p => Real.log (m' R p / m R p)) =
      Real.log (m' R q / m R q) := by
    refine le_antisymm
      (Finset.inf'_le (f := fun p => Real.log (m' R p / m R p)) (Finset.mem_univ q))
      (Finset.le_inf' _ _ fun r _ => Real.log_le_log (hpos q) ?_)
    rw [← hq]
    exact Finset.inf'_le (f := fun p => m' R p / m R p) (Finset.mem_univ r)
  rw [shareSpread, hp, hq, h1, h2, Real.log_div (hpos p).ne' (hpos q).ne']

section Spread

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  (hm' : G.IsUnnormalizedShares m') (hG : G.Productive) (hsum : ∀ R, ∑ p, m' R p = ∑ p, m R p)
  (hle : ∀ R, ∑ p, m R p ≤ (G.n R : ℝ))

include hγ hm hm' hG hsum hle in
/-- **The change of the solved charge is bounded by the spreads.** On a productive skeleton, at a
positive charge, between positive unnormalised shares `m` and `m'` with equal totals at every rule,
at most the production counts: `Γ̄_m(s) ≤ (∏ Λ_R)·Γ̄_{m'}(s)`, `Λ_R` the spread of the rows at `R`
and the product over the rules reachable from `s`. Here `Γ̄_m` is the solved charge at the shares
`m`. -/
theorem chargedLfp_le_prod_shareSpread_mul (s : V) [DecidablePred (G.Reach s)] :
    G.chargedLfp γ m s ≤
      (∏ R with G.Reach s R, shareSpread m m' R) * G.chargedLfp γ m' s :=
  chargedLfp_le_prod_mul hγ hm hm' hG hsum hle (fun R => inf'_div_pos hm hm' R)
    (fun R p => (le_div_iff₀ (hm R p)).1 (Finset.inf'_le _ (Finset.mem_univ p)))
    (fun R p => (div_le_iff₀ (hm R p)).1
      (Finset.le_sup' (f := fun p => m' R p / m R p) (Finset.mem_univ p))) s

include hγ hm hm' hG hsum hle in
/-- **The same bound with the two shares exchanged**, at the same spreads:
`Γ̄_{m'}(s) ≤ (∏ Λ_R)·Γ̄_m(s)`, `Λ_R` the spread of the rows of `m` and `m'` at `R` and the product
over the rules reachable from `s`. Here the skeleton is productive, the charge is positive, and `m`
and `m'` are positive unnormalised shares with equal totals at every rule, at most the production
counts. -/
theorem chargedLfp_le_prod_shareSpread_mul_symm (s : V) [DecidablePred (G.Reach s)] :
    G.chargedLfp γ m' s ≤
      (∏ R with G.Reach s R, shareSpread m m' R) * G.chargedLfp γ m s := by
  have hsup : ∀ R, 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.2 (G.nonempty R))
      fun p => m' R p / m R p := fun R => (inf'_div_pos hm hm' R).trans_le
    (by
      have h := one_le_shareSpread hm hm' R
      rwa [shareSpread, one_le_div (inf'_div_pos hm hm' R)] at h)
  have h := chargedLfp_le_prod_mul hγ hm' hm hG (fun R => (hsum R).symm)
    (fun R => (hsum R).trans_le (hle R)) (fun R => inv_pos.2 (hsup R))
    (X := fun R => (Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R))
      fun p => m' R p / m R p)⁻¹)
    (fun R p => by
      rw [inv_mul_le_iff₀ (hsup R)]
      exact (div_le_iff₀ (hm R p)).1
        (Finset.le_sup' (f := fun p => m' R p / m R p) (Finset.mem_univ p)))
    (fun R p => by
      rw [le_inv_mul_iff₀ (inf'_div_pos hm hm' R)]
      exact (le_div_iff₀ (hm R p)).1 (Finset.inf'_le _ (Finset.mem_univ p))) s
  refine h.trans_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun R _ => ?_
  rw [shareSpread, inv_div_inv]

include hγ hm hm' hG hsum hle in
/-- **The logarithm of the solved charge moves by at most the sum of the oscillations.** On a
productive skeleton, at a positive charge, between positive unnormalised shares `m` and `m'` with
equal totals at every rule, at most the production counts, `|ln Γ̄_{m'}(s) − ln Γ̄_m(s)| ≤ Σ ln Λ_R`
over the rules reachable from `s`; `ln Λ_R` is the oscillation of `ln (m'/m)` over the productions
of `R`, and `Γ̄_m` is the solved charge at the shares `m`. -/
theorem abs_log_chargedLfp_sub_le (s : V) [DecidablePred (G.Reach s)] :
    |Real.log (G.chargedLfp γ m' s) - Real.log (G.chargedLfp γ m s)| ≤
      ∑ R with G.Reach s R, Real.log (shareSpread m m' R) := by
  have h0 := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) s
  have h0' := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm' hG) s
  have hΛ : ∀ R, 0 < shareSpread m m' R := fun R =>
    one_pos.trans_le (one_le_shareSpread hm hm' R)
  have hP : 0 < ∏ R with G.Reach s R, shareSpread m m' R := Finset.prod_pos fun R _ => hΛ R
  have h1 := Real.log_le_log h0 (chargedLfp_le_prod_shareSpread_mul hγ hm hm' hG hsum hle s)
  have h2 := Real.log_le_log h0' (chargedLfp_le_prod_shareSpread_mul_symm hγ hm hm' hG hsum hle s)
  rw [Real.log_mul hP.ne' h0'.ne', Real.log_prod fun R _ => (hΛ R).ne'] at h1
  rw [Real.log_mul hP.ne' h0.ne', Real.log_prod fun R _ => (hΛ R).ne'] at h2
  rw [abs_le]
  constructor <;> linarith

end Spread

/-- **Between two share vectors** on a productive skeleton, at a positive charge:
`|ln Γ̄_{m'}(s) − ln Γ̄_m(s)|` is at most the sum over the rules reachable from `s` of the
oscillation `ln Λ_R` of `ln (m'/m)` over the row. -/
theorem IsShareVector.abs_log_chargedLfp_sub_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (hm' : G.IsShareVector m') (hG : G.Productive) (s : V)
    [DecidablePred (G.Reach s)] :
    |Real.log (G.chargedLfp γ m' s) - Real.log (G.chargedLfp γ m s)| ≤
      ∑ R with G.Reach s R, Real.log (shareSpread m m' R) :=
  Skeleton.abs_log_chargedLfp_sub_le hγ hm.1 hm'.1 hG
    (fun R => (hm'.2 R).trans (hm.2 R).symm) (fun R => (hm.2 R).le) s

end Skeleton

end PricedGrammars
