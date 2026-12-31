/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# Finishing of the top rule of a two-rule critical chain, given that the bottom rule finishes

For a probabilistic system on two rules, `A = 0` and `C = 1`, with `M A A = 1` and a production of
`A` with two or more references to `A`, if the survival probability of `C` tends to `0` then so
does that of `A`.

## Main results

* `DepthTail.fixed_point_eq_one` — the one-variable map `s ↦ 𝔉_A(s, 1)` has no fixed point in
  `[0, 1)` (Bernoulli's inequality, strict for a monomial of degree two).
* `DepthTail.tendsto_survival_zero_of_bottom` — the survival of `A` tends to `0`.

## Modeling decisions

* The survival probabilities are `1 − 𝔉^n(0)` read off at `A` and `C`.

## Scope

Two rules; the second enters only through its limit.

## Tags

finishing, fixed point, Bernoulli
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable (F : MonotonePolySystem (Fin 2))

theorem exists_two_le_of_hessian (hBA : 0 < F.hessianOne (Pi.single 0 1) 0 / 2) :
    ∃ k, 0 < F.coeff 0 k ∧ 2 ≤ F.exponent 0 k 0 := by
  by_contra hcon
  push Not at hcon
  have : F.hessianOne (Pi.single 0 1) 0 ≤ 0 := by
    unfold hessianOne
    refine Finset.sum_nonpos fun k _ => ?_
    have hp := F.coeff_nonneg 0 k
    rcases hp.lt_or_eq with hp | hp
    · have hk := hcon k hp
      have : (F.exponent 0 k 0 : ℝ) ^ 2 - F.exponent 0 k 0 ≤ 0 := by
        interval_cases h : F.exponent 0 k 0 <;> simp
      have e : (∑ S, (F.exponent 0 k S : ℝ) * ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) S)) ^ 2 -
          ∑ S, (F.exponent 0 k S : ℝ) * ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) S) ^ 2 =
          (F.exponent 0 k 0 : ℝ) ^ 2 - F.exponent 0 k 0 := by
        simp [Fin.sum_univ_two]
      rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hp.le this
    · rw [← hp]; simp
  linarith

/-- **The one-variable map has no fixed point below one.** For a probabilistic system `𝔉` on two
rules, `A = 0` and `C = 1`, with mean matrix `M`, `M A A = 1` and `B_A = ½ ∂²_{AA}𝔉_A(𝟙) > 0`: every
`s ∈ [0, 1]` with `𝔉_A(s, 1) = s` equals `1`. -/
theorem fixed_point_eq_one (hF : F.IsProbabilistic) (hAA : F.meanMatrix 0 0 = 1)
    (hBA : 0 < F.hessianOne (Pi.single 0 1) 0 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hfix : F.evalReal ![s, 1] 0 = s) : s = 1 := by
  obtain ⟨k0, hk0, he0⟩ := exists_two_le_of_hessian F hBA
  have hsum1 : ∑ k, F.coeff 0 k = 1 := by
    have := (F.isProbabilistic_iff.1 hF) 0
    simpa [evalReal] using this
  have hsum2 : ∑ k, F.coeff 0 k * (F.exponent 0 k 0 : ℝ) = 1 := by
    simpa [meanMatrix] using hAA
  have hev : F.evalReal ![s, 1] 0 = ∑ k, F.coeff 0 k * s ^ F.exponent 0 k 0 := by
    simp [evalReal, Fin.prod_univ_two]
  have hterm : ∀ k, F.coeff 0 k * (s ^ F.exponent 0 k 0 - 1 + F.exponent 0 k 0 * (1 - s)) =
      F.coeff 0 k * s ^ F.exponent 0 k 0 - F.coeff 0 k +
        (1 - s) * (F.coeff 0 k * F.exponent 0 k 0) := fun k => by ring
  have hzero : ∑ k, F.coeff 0 k * (s ^ F.exponent 0 k 0 - 1 + F.exponent 0 k 0 * (1 - s)) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2, ← hev,
      hfix]
    ring
  have hnn : ∀ k ∈ Finset.univ,
      0 ≤ F.coeff 0 k * (s ^ F.exponent 0 k 0 - 1 + F.exponent 0 k 0 * (1 - s)) := fun k _ => by
    refine mul_nonneg (F.coeff_nonneg 0 k) ?_
    have := one_add_mul_le_pow (a := s - 1) (by linarith) (F.exponent 0 k 0)
    have e : 1 + (s - 1) = s := by ring
    rw [e] at this
    nlinarith
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero k0 (Finset.mem_univ _)
  by_contra hne
  have hlt : s < 1 := lt_of_le_of_ne hs1 hne
  have := one_add_mul_self_lt_rpow_one_add (s := s - 1) (by linarith) (by linarith)
    (p := (F.exponent 0 k0 0 : ℝ)) (by exact_mod_cast he0)
  have e : 1 + (s - 1) = s := by ring
  rw [e, Real.rpow_natCast] at this
  have h2 := (mul_eq_zero.1 hk).resolve_left hk0.ne'
  nlinarith

/-- **The top rule finishes when the bottom rule does.** For a probabilistic system `𝔉` on two
rules, `A = 0` and `C = 1`, with mean matrix `M`, `M A A = 1` and `B_A = ½ ∂²_{AA}𝔉_A(𝟙) > 0`: if
`(𝟙 − 𝔉^n(0))_C → 0` then `(𝟙 − 𝔉^n(0))_A → 0`. -/
theorem tendsto_survival_zero_of_bottom (hF : F.IsProbabilistic) (hAA : F.meanMatrix 0 0 = 1)
    (hBA : 0 < F.hessianOne (Pi.single 0 1) 0 / 2)
    (hc : Tendsto (fun n : ℕ => 1 - (F.evalReal)^[n] 0 1) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => 1 - (F.evalReal)^[n] 0 0) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun n => 1 - (F.evalReal)^[n] 0 0 with ha
  set c : ℕ → ℝ := fun n => 1 - (F.evalReal)^[n] 0 1 with hcdef
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => by
    have := F.iterate_evalReal_le_iterate_evalReal_succ n 0
    simp only [ha]; linarith
  have hnn : ∀ n, 0 ≤ a n := fun n => sub_nonneg.2 (F.iterate_evalReal_le_one hF n 0)
  have hlim : Tendsto a atTop (𝓝 (⨅ n, a n)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  set a' := ⨅ n, a n with ha'
  have hvec : ∀ n, (F.evalReal)^[n] 0 = 1 - ![a n, c n] := fun n => by
    funext S; fin_cases S <;> simp [ha, hcdef]
  have hlim2 : Tendsto (fun n => (F.evalReal)^[n] 0) atTop (𝓝 (1 - ![a', 0])) := by
    simp_rw [hvec]
    refine tendsto_pi_nhds.2 fun S => ?_
    fin_cases S
    · simpa using hlim.const_sub 1
    · simpa using hc.const_sub 1
  have hcont : Continuous fun y : Fin 2 → ℝ => F.evalReal y 0 := by
    unfold evalReal; fun_prop
  have h3 : Tendsto (fun n => F.evalReal ((F.evalReal)^[n] 0) 0) atTop
      (𝓝 (F.evalReal (1 - ![a', 0]) 0)) := (hcont.tendsto _).comp hlim2
  have h4 : Tendsto (fun n => F.evalReal ((F.evalReal)^[n] 0) 0) atTop (𝓝 (1 - a')) := by
    have := (hlim.comp (tendsto_add_atTop_nat 1)).const_sub 1
    refine this.congr fun n => ?_
    simp only [Function.comp, ha]
    rw [Function.iterate_succ_apply']
    ring
  have h5 := tendsto_nhds_unique h3 h4
  have ha0 : 0 ≤ a' := le_ciInf hnn
  have ha1 : a' ≤ 1 := (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩ 0).trans
    (by simp only [ha]; have := F.iterate_evalReal_nonneg 0 0; simp at this ⊢)
  have hvec2 : (1 : Fin 2 → ℝ) - ![a', 0] = ![1 - a', 1] := by
    funext S; fin_cases S <;> simp
  rw [hvec2] at h5
  have := fixed_point_eq_one F hF hAA hBA (s := 1 - a') (by linarith) (by linarith) h5
  have ha'0 : a' = 0 := by linarith
  rwa [ha'0] at hlim

end PricedGrammars.DepthTail
