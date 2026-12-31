/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountConditionsTrapWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Estimation.ShareAtCountsClosed

/-!
# Witness: shares read at counts need not converge at a rule that loses its mass

On `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` take count vectors that conserve flow from `S` and use `S → ⟨A⟩`
and `A → c` a number `t` of times and `A → b⟨A⟩` a number `u` of times. As `t` and `u` tend to zero
the vectors tend to one use of `S → a`, whatever the ratio of `u` to `t`. At a strictly positive
charge the share of `A → b⟨A⟩` is zero at `u = 0` and at least a fixed positive number at `u = t`,
so along a sequence that alternates between the two it has no limit.

## Main definitions

* `CountShareLimitWitness.cycleCounts` — the count vectors.

## Main results

* `CountShareLimitWitness.not_tendsto_countSystemShares` — at every strictly positive charge, on
  either arm and at every base: count vectors of positive mass at every rule, conserving flow from
  `S`, whose limit conserves flow from `S` and has no mass at `A`, and whose share at `A → b⟨A⟩` has
  no limit.

## Modeling decisions

* The skeleton is `CountConditionsTrap.refusalSkeleton`; the shares are the count-system shares of
  the priced skeleton of the chosen arm.

## Scope

* One witness grammar. It shows that positive mass at every rule in the limit cannot be dropped
  from `Skeleton.tendsto_countSystemShares_of_isAnchored`.

## Tags

witness, count system, share vector, consistency
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace CountShareLimitWitness

open Skeleton CountConditionsTrap

/-- The count vector `N(S→⟨A⟩) = t`, `N(S→a) = 1 − t`, `N(A→b⟨A⟩) = u`, `N(A→c) = t` on
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`. -/
def cycleCounts (t u : ℝ) : refusalSkeleton.ProdFun := fun R p =>
  if R = 0 then (if (show Bool from p) = true then t else 1 - t)
    else (if (show Bool from p) = true then u else t)

/-- The count vector `cycleCounts t u` conserves flow with root mass one at `S`, for `0 ≤ t ≤ 1`
and `0 ≤ u`. -/
theorem cycleCounts_conservesFlow {t u : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    refusalSkeleton.ConservesFlow (cycleCounts t u) (Pi.single 0 1) where
  count_nonneg R p := by
    simp only [cycleCounts]
    split_ifs <;> linarith
  root_nonneg R := by
    fin_cases R <;> simp
  balance R := by
    fin_cases R <;> simp [cycleCounts, Fin.sum_univ_two, add_comm]

/-- The share of `A → b⟨A⟩` at `cycleCounts t 0` is zero, for `t > 0`. -/
theorem countSystemShares_cycleCounts_zero (γ : refusalSkeleton.ProdFun) (cut : Bool)
    (m0 : refusalSkeleton.ProdFun) {t : ℝ} (ht : 0 < t) :
    (refusalSkeleton.cutIf cut).countSystemShares γ m0 (cycleCounts t 0) 1 true = 0 := by
  have hmass : 0 < (refusalSkeleton.cutIf cut).ruleMass (cycleCounts t 0) 1 := by
    change 0 < ∑ p : Bool, cycleCounts t 0 1 p
    simp [cycleCounts, ht]
  refine ((refusalSkeleton.cutIf cut).shareAtCounts_of_pos γ m0 _ _ hmass true).trans ?_
  have h0 : cycleCounts t 0 1 true = 0 := by simp [cycleCounts]
  exact div_eq_zero_iff.2 (Or.inl (mul_eq_zero.2 (Or.inl (mul_eq_zero.2 (Or.inr h0)))))

/-- The share of `A → b⟨A⟩` at `cycleCounts t t` is at least `2γ₁/(γ₁ + γ₂)`, for `0 < t ≤ 1`, at a
strictly positive charge with `γ₁` at `A → b⟨A⟩` and `γ₂` at `A → c`. -/
theorem le_countSystemShares_cycleCounts {γ : refusalSkeleton.ProdFun}
    (hγ : refusalSkeleton.IsPositiveCharge γ) (cut : Bool) (m0 : refusalSkeleton.ProdFun) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    2 * γ 1 true / (γ 1 true + γ 1 false) ≤
      (refusalSkeleton.cutIf cut).countSystemShares γ m0 (cycleCounts t t) 1 true := by
  have hg1 : 0 < γ 1 true := hγ 1 true
  have hg2 : 0 < γ 1 false := hγ 1 false
  have hmass : 0 < (refusalSkeleton.cutIf cut).ruleMass (cycleCounts t t) 1 := by
    change 0 < ∑ p : Bool, cycleCounts t t 1 p
    simp [cycleCounts, ht]
  have hx := (refusalSkeleton.cutIf cut).countSystemSolution_nonneg
    (N := cycleCounts t t) (cycleCounts_conservesFlow ht.le ht1 ht.le).count_nonneg (γ := γ)
    fun R p => (hγ R p).le
  set x := (refusalSkeleton.cutIf cut).countSystemSolution γ (cycleCounts t t)
  have ha1 : γ 1 true ≤ (refusalSkeleton.cutIf cut).prodChargeFun γ x 1 true :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
  have ha2 : (refusalSkeleton.cutIf cut).prodChargeFun γ x 1 false = γ 1 false := by
    refine add_eq_left.2 (Finset.sum_eq_zero fun S _ => ?_)
    have h := refusalSkeleton.cutIf_mult_le cut (R := 1) false S
    have h0 : (refusalSkeleton.cutIf cut).mult 1 false S = 0 := Nat.le_zero.1 (h.trans (by simp))
    rw [h0, Nat.cast_zero, zero_mul]
  refine le_of_le_of_eq ?_
    ((refusalSkeleton.cutIf cut).shareAtCounts_of_pos γ m0 _ _ hmass true).symm
  set g := (refusalSkeleton.cutIf cut).prodChargeFun γ x 1 true
  have hval : (refusalSkeleton.cutIf cut).rowShareAt γ x 1 (cycleCounts t t 1) true =
      2 * t * g / (t * g + t * (refusalSkeleton.cutIf cut).prodChargeFun γ x 1 false) := by
    change (Fintype.card Bool : ℝ) * cycleCounts t t 1 true * g /
      (∑ p : Bool, cycleCounts t t 1 p * (refusalSkeleton.cutIf cut).prodChargeFun γ x 1 p) = _
    simp [cycleCounts, g]
  rw [hval, ha2, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left ha1 (mul_pos ht hg2).le]

/-- **At a rule of zero mass in the limit the shares need not converge.** On `S → ⟨A⟩ | a`,
`A → b⟨A⟩ | c`, at every strictly positive charge, on either arm and for every base: there are
count vectors `N_i` of positive mass at every rule, conserving flow with root mass one at `S`, that
converge at every production to a count vector conserving flow with root mass one at `S` and with
no mass at `A`, while the share of `A → b⟨A⟩` at `N_i` has no limit. -/
theorem not_tendsto_countSystemShares {γ : refusalSkeleton.ProdFun}
    (hγ : refusalSkeleton.IsPositiveCharge γ) (cut : Bool) (m0 : refusalSkeleton.ProdFun) :
    ∃ (K : ℕ → refusalSkeleton.ProdFun) (N : refusalSkeleton.ProdFun),
      (∀ i, refusalSkeleton.ConservesFlow (K i) (Pi.single 0 1)) ∧
      (∀ i R, 0 < refusalSkeleton.ruleMass (K i) R) ∧
      (∀ R (p : refusalSkeleton.Production R), Tendsto (fun i => K i R p) atTop (𝓝 (N R p))) ∧
      refusalSkeleton.ConservesFlow N (Pi.single 0 1) ∧ refusalSkeleton.ruleMass N 1 = 0 ∧
      ¬ ∃ L, Tendsto (fun i => (refusalSkeleton.cutIf cut).countSystemShares γ m0 (K i) 1 true)
        atTop (𝓝 L) := by
  set t : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) with htdef
  set u : ℕ → ℝ := fun i => if Even i then 0 else t i with hudef
  have ht : ∀ i, 0 < t i := fun i => Nat.one_div_pos_of_nat
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    rw [htdef]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ t i := fun i => by
    simp only [hudef]
    split_ifs
    · exact ⟨le_rfl, (ht i).le⟩
    · exact ⟨(ht i).le, le_rfl⟩
  have htl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hul : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun i => (hu i).1) (fun i => (hu i).2) htl
  refine ⟨fun i => cycleCounts (t i) (u i), cycleCounts 0 0,
    fun i => cycleCounts_conservesFlow (ht i).le (ht1 i) (hu i).1, fun i R => ?_, fun R p => ?_,
    cycleCounts_conservesFlow le_rfl zero_le_one le_rfl, ?_, ?_⟩
  · change 0 < ∑ p : Bool, cycleCounts (t i) (u i) R p
    have h1 := ht i
    have h2 := (hu i).1
    fin_cases R <;> simp [cycleCounts]
    linarith
  · simp only [cycleCounts]
    split_ifs
    exacts [htl, htl.const_sub 1, hul, htl]
  · change ∑ p : Bool, cycleCounts 0 0 1 p = 0
    simp [cycleCounts]
  · rintro ⟨L, hL⟩
    have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id
    have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id
    have h0 : L = 0 := by
      refine tendsto_nhds_unique (hL.comp he) (tendsto_const_nhds.congr fun n => ?_)
      have hu0 : u (2 * n) = 0 := if_pos (even_two_mul n)
      simp only [Function.comp_apply, hu0]
      exact (countSystemShares_cycleCounts_zero γ cut m0 (ht _)).symm
    have hg1 : 0 < γ 1 true := hγ 1 true
    have hg2 : 0 < γ 1 false := hγ 1 false
    have h1 : 2 * γ 1 true / (γ 1 true + γ 1 false) ≤ L := by
      refine ge_of_tendsto' (hL.comp ho) fun n => ?_
      have hu1 : u (2 * n + 1) = t (2 * n + 1) :=
        if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n))
      simp only [Function.comp_apply, hu1]
      exact le_countSystemShares_cycleCounts hγ cut m0 (ht _) (ht1 _)
    rw [h0] at h1
    exact absurd h1 (not_le.2 (by positivity))

end CountShareLimitWitness

end PricedGrammars
