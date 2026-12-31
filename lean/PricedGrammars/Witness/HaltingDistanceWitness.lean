/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.DiversityStayExitWitnesses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# A witness: the stopping rule can halt at any distance from the solved charge

On the one-rule grammar `S → ⟨S⟩ | a` (`stayExitGraph`) at the unit charge and the share vector
`(2 − 2/N², 2/N²)`, `N > 1`, the solved charge is `N` and one step of the operator is
`Φ(x) = (1 + x) N² / (N² + x)`, which adds `(N² − x²)/(N² + x)`, at most `1`. The step falls below
a tolerance `ε` while the state is still a fixed fraction of `N` short of `N`. So for every
tolerance and every distance `D` some share vector makes the stopping rule, run from `0`, halt more
than `D` below the solved charge.

## Main definitions

* `HaltingDistanceWitness.shares` — the share vector `(2 − 2/N², 2/N²)`.

## Main results

* `HaltingDistanceWitness.chargedLfp_shares` — the solved charge at `shares N` is `N`.
* `HaltingDistanceWitness.exists_stopsAt_far` — for every `ε > 0` and every `D`, at some share
  vector the stopping rule at tolerance `ε` stops at a state more than `D` below the solved charge.

## Modeling decisions

The iteration is `Skeleton.chargedIter` from `0`, the schedule updates the one rule at every step,
and the stopping rule is `Skeleton.StopsAt`, the end of the first window over which the state moves
by at most `ε`. The solved charge is `Skeleton.chargedLfp`.

## Scope

One grammar, the unit charge and one schedule. The module shows that halting alone bounds no
distance to the solved charge; it does not say how far a given run stops, and the two-sided bracket
of a subsolution and a supersolution is not read here.

## Tags

witness, stopping rule, tolerance, iteration, solved charge
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace HaltingDistanceWitness

open Skeleton DiversityDivergence

/-- The share vector `(2 − 2/N², 2/N²)` on `S → ⟨S⟩ | a`: production `0` the stay, production `1`
the exit. -/
noncomputable def shares (N : ℝ) : stayExitGraph.ProdFun :=
  fun _ p => if p = 0 then 2 - 2 / N ^ 2 else 2 / N ^ 2

/-- For `N > 1`, `shares N` is a share vector. -/
theorem isShareVector_shares {N : ℝ} (hN : 1 < N) : stayExitGraph.IsShareVector (shares N) := by
  have h1 : (1 : ℝ) < N ^ 2 := by nlinarith
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold shares
    split_ifs
    · rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    · positivity
  · change ∑ p : Fin 2, shares N R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    simp [shares, Fin.sum_univ_two]

/-- One step of the operator at `shares N` and the unit charge. -/
theorem chargedPhiAtShares_shares {N : ℝ} (hN : 1 < N) {x : Fin 1 → ℝ} (hx : 0 ≤ x 0) :
    stayExitGraph.chargedPhiAtShares stayExitGraph.unitCharge (shares N) x 0 =
      (1 + x 0) * N ^ 2 / (N ^ 2 + x 0) := by
  have hn : stayExitGraph.n 0 = 2 := Fintype.card_fin 2
  have h1 : (0 : ℝ) < N ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + x 0 := by linarith
  have h3 : N ^ 2 + x 0 ≠ 0 := by positivity
  unfold chargedPhiAtShares
  rw [hn]
  simp only [prodCharge, Fin.sum_univ_two, unitCharge, shares]
  norm_num
  rw [show (2 - 2 / N ^ 2) * (1 + x 0)⁻¹ + 2 / N ^ 2 = 2 * (N ^ 2 + x 0) / ((1 + x 0) * N ^ 2) by
    field_simp; ring, div_div_eq_mul_div, mul_div_mul_left _ _ two_ne_zero]

/-- **The solved charge at `shares N` is `N`.** Here `N > 1`. -/
theorem chargedLfp_shares {N : ℝ} (hN : 1 < N) :
    stayExitGraph.chargedLfp stayExitGraph.unitCharge (shares N) = fun _ => N := by
  have hγ : stayExitGraph.IsPositiveCharge stayExitGraph.unitCharge := fun _ _ => one_pos
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ
    (isShareVector_shares hN).1 ⟨fun _ => by linarith, fun R => ?_⟩
  rw [Subsingleton.elim R 0, chargedPhiAtShares_shares hN (by linarith)]
  have h1 : (0 : ℝ) < N ^ 2 + N := by positivity
  rw [div_eq_iff h1.ne']
  ring

/-- **Halting certifies no distance to the solved charge.** For every tolerance `ε > 0` and every
`D` there is a share vector on `S → ⟨S⟩ | a` at which, at the unit charge, the stopping rule run
from `0` stops at a state more than `D` below the solved charge. -/
theorem exists_stopsAt_far {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ m : stayExitGraph.ProdFun, stayExitGraph.IsShareVector m ∧
      ∃ t, stayExitGraph.StopsAt stayExitGraph.unitCharge m (fun _ => Finset.univ) 0 ε t ∧
        stayExitGraph.chargedIter stayExitGraph.unitCharge m (fun _ => Finset.univ) 0 t 0 + D <
          stayExitGraph.chargedLfp stayExitGraph.unitCharge m 0 := by
  classical
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ ≤ ε :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  obtain ⟨N, hN1, hND⟩ : ∃ N : ℝ, 1 < N ∧ D + 2 < N * δ := by
    refine ⟨max 2 ((|D| + 3) / δ), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
    have h := mul_le_mul_of_nonneg_right (le_max_right 2 ((|D| + 3) / δ)) hδ0.le
    rw [div_mul_cancel₀ _ hδ0.ne'] at h
    linarith [le_abs_self D]
  have hmN := isShareVector_shares hN1
  have hγ : stayExitGraph.IsPositiveCharge stayExitGraph.unitCharge := fun _ _ => one_pos
  set x : ℕ → ℝ := fun t =>
    stayExitGraph.chargedIter stayExitGraph.unitCharge (shares N) (fun _ => Finset.univ) 0 t 0
    with hxdef
  have hx0 : ∀ t, 0 ≤ x t := fun t =>
    chargedIter_nonneg (fun R p => (hmN.1 R p).le) (fun R p => (hγ R p).le) _ (fun _ => le_rfl) t 0
  have hstep : ∀ t, x (t + 1) = (1 + x t) * N ^ 2 / (N ^ 2 + x t) := fun t => by
    simp only [hxdef]
    rw [chargedIter_succ, if_pos (Finset.mem_univ _), chargedPhiAtShares_shares hN1 (hx0 t)]
  have hinc : ∀ t, x (t + 1) - x t = (N ^ 2 - x t ^ 2) / (N ^ 2 + x t) := fun t => by
    have h : 0 < N ^ 2 + x t := add_pos_of_pos_of_nonneg (by positivity) (hx0 t)
    rw [hstep, eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
    ring
  have hle1 : ∀ t, x (t + 1) ≤ x t + 1 := fun t => by
    have h : 0 < N ^ 2 + x t := add_pos_of_pos_of_nonneg (by positivity) (hx0 t)
    have : x (t + 1) - x t ≤ 1 := by
      rw [hinc, div_le_one h]
      nlinarith [hx0 t, sq_nonneg (x t)]
    linarith
  have hxN : ∀ t, x t ≤ N := fun t => by
    induction t with
    | zero => simp only [hxdef, chargedIter_zero, Pi.zero_apply]; linarith
    | succ t ih =>
      have h : 0 < N ^ 2 + x t := add_pos_of_pos_of_nonneg (by positivity) (hx0 t)
      rw [hstep, div_le_iff₀ h]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N - 1) (sub_nonneg.2 ih), hx0 t]
  have hmono : Monotone x := monotone_nat_of_le_succ fun t => by
    have h : 0 < N ^ 2 + x t := add_pos_of_pos_of_nonneg (by positivity) (hx0 t)
    have : 0 ≤ x (t + 1) - x t := by
      rw [hinc]
      exact div_nonneg (by nlinarith [hx0 t, hxN t]) h.le
    linarith
  -- the states tend to `N`, so some state passes `N (1 − δ)`
  have hlim : Tendsto x atTop (𝓝 N) := by
    have h := ChargedLfp.tendsto_iterate_zero_chargedLfp hγ hmN.1
      (ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ hmN
        (Γ := fun _ => N) ⟨fun _ => by linarith, fun R => by
          rw [Subsingleton.elim R 0, chargedPhiAtShares_shares hN1 (by linarith)]
          rw [div_eq_iff (by positivity)]
          ring⟩)
    rw [chargedLfp_shares hN1] at h
    refine (tendsto_pi_nhds.1 h 0).congr fun t => ?_
    simp only [hxdef, chargedIter_univ_eq_iterate]
  have hex : ∃ t, N * (1 - δ) < x t :=
    (hlim.eventually (lt_mem_nhds (by nlinarith : N * (1 - δ) < N))).exists
  have hT := Nat.find_spec hex
  have hbelow : x (Nat.find hex) ≤ N * (1 - δ) + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      simp only [hxdef, chargedIter_zero, Pi.zero_apply]
      nlinarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have h' := not_lt.1 (Nat.find_min hex (m := k) (by omega))
      rw [hk]
      linarith [hle1 k]
  set T := Nat.find hex
  -- the window `[T, T + 1)` is a stop window
  have hw : stayExitGraph.IsStopWindow stayExitGraph.unitCharge (shares N)
      (fun _ => Finset.univ) 0 ε T (T + 1) := by
    refine ⟨Nat.le_succ T, fun R => ⟨T, le_rfl, Nat.lt_succ_self T, Finset.mem_univ R⟩,
      fun R => ?_⟩
    rw [Subsingleton.elim R 0]
    change |x (T + 1) - x T| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ T))), hinc,
      div_le_iff₀ (add_pos_of_pos_of_nonneg (by positivity) (hx0 T))]
    have h1 : (N * (1 - δ)) ^ 2 ≤ x T ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hT.le 2
    have h2 : 2 * δ * N ^ 2 ≤ ε * N ^ 2 := mul_le_mul_of_nonneg_right hδε (sq_nonneg N)
    nlinarith [mul_nonneg hε.le (hx0 T), mul_nonneg (sq_nonneg N) (sq_nonneg δ)]
  have hwin : ∃ t, ∃ a, stayExitGraph.IsStopWindow stayExitGraph.unitCharge (shares N)
      (fun _ => Finset.univ) 0 ε a t := ⟨T + 1, T, hw⟩
  have hfirst : Nat.find hwin ≤ T + 1 := Nat.find_min' hwin ⟨T, hw⟩
  refine ⟨shares N, hmN, Nat.find hwin, ⟨Nat.find_spec hwin, fun t' ht' a ha =>
    Nat.find_min hwin ht' ⟨a, ha⟩⟩, ?_⟩
  rw [chargedLfp_shares hN1]
  change x (Nat.find hwin) + D < N
  have h1 : x (Nat.find hwin) ≤ x (T + 1) := hmono hfirst
  have h2 := hle1 T
  nlinarith

end HaltingDistanceWitness

end PricedGrammars
