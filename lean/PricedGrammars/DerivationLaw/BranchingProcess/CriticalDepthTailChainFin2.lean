/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainComparison
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainFinishing
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainTaylor
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock

/-!
# Survival probabilities along a critical chain of two rules

Let `𝔉` be a probabilistic system on two rules with mean matrix `M`, in which `C` references only
`C` and `M A A = M C C = 1` (the critical chain `A → A, C`, `C → C`), and let
`B_A = ½ ∂²_{AA}𝔉_A(𝟙)`, `B_C = ½ 𝔉_C″(1)` and `β = M A C` be positive. Then
`√n (𝟙 − 𝔉^n(0))_A → √(β / (B_A B_C))` and `n (𝟙 − 𝔉^n(0))_A → ∞`.

## Main results

* `DepthTail.tendsto_bottom_chain` — `n (𝟙 − 𝔉^n(0))_C → 1 / B_C` for the one-rule class `C`.
* `DepthTail.chain_fin2` — the chain theorem on two rules: `√n (𝟙 − 𝔉^n(0))_A → √(β / (B_A B_C))`
  and `n (𝟙 − 𝔉^n(0))_A → ∞`.

## Modeling decisions

* The bottom is read off the class-block Kolmogorov estimate on the singleton class `{C}`.
* The top is the monotone recursion `a_{n+1} = 1 − 𝔉_A(1 − [a_n, c_n])` compared through
  `DepthTail.chain_comparison`, whose hypotheses come from `DepthTail.chain_taylor` and from
  `DepthTail.tendsto_survival_zero_of_bottom`.

## Scope

Two rules only; a general system is not treated here.

## Tags

chain, critical, depth tail, comparison
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable (F : MonotonePolySystem (Fin 2))

theorem meanMatrix_one_zero (hC : ∀ k, 0 < F.coeff 1 k → F.exponent 1 k 0 = 0) :
    F.meanMatrix 1 0 = 0 := by
  simp only [meanMatrix, Matrix.of_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases (F.coeff_nonneg 1 k).lt_or_eq with h | h
  · rw [hC k h]; simp
  · rw [← h]; simp

theorem exists_two_le_of_hessian_one (hBC : 0 < F.hessianOne (Pi.single 1 1) 1 / 2) :
    ∃ k, 0 < F.coeff 1 k ∧ 2 ≤ F.exponent 1 k 1 := by
  by_contra hcon
  push Not at hcon
  have : F.hessianOne (Pi.single 1 1) 1 ≤ 0 := by
    unfold hessianOne
    refine Finset.sum_nonpos fun k _ => ?_
    have hp := F.coeff_nonneg 1 k
    rcases hp.lt_or_eq with hp | hp
    · have hk := hcon k hp
      have : (F.exponent 1 k 1 : ℝ) ^ 2 - F.exponent 1 k 1 ≤ 0 := by
        interval_cases h : F.exponent 1 k 1 <;> simp
      have e : (∑ S, (F.exponent 1 k S : ℝ) * ((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) S)) ^ 2 -
          ∑ S, (F.exponent 1 k S : ℝ) * ((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) S) ^ 2 =
          (F.exponent 1 k 1 : ℝ) ^ 2 - F.exponent 1 k 1 := by
        simp [Fin.sum_univ_two]
      rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hp.le this
    · rw [← hp]; simp
  linarith

/-- **The bottom rule of the chain.** For a probabilistic system `𝔉` on two rules, `A = 0` and
`C = 1`, with mean matrix `M`, in which `C` references only `C`, `M C C = 1` and
`B_C = ½ 𝔉_C″(1) > 0`: `n (𝟙 − 𝔉^n(0))_C → 1 / B_C`. -/
theorem tendsto_bottom_chain (hF : F.IsProbabilistic)
    (hC : ∀ k, 0 < F.coeff 1 k → F.exponent 1 k 0 = 0)
    (hCC : F.meanMatrix 1 1 = 1) (hBC : 0 < F.hessianOne (Pi.single 1 1) 1 / 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (F.evalReal)^[n] 0 1)) atTop
      (𝓝 ((F.hessianOne (Pi.single 1 1) 1 / 2)⁻¹)) := by
  classical
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Fin 2), C = {1} := ⟨_, rfl⟩
  have hmem : ∀ R : C, (R : Fin 2) = 1 := fun R => by
    exact Set.mem_singleton_iff.1 ((Set.ext_iff.1 hCdef R).1 R.2)
  have hirr : (restrictSystem F C).meanMatrix.IsIrreducible := by
    rw [restrictSystem_meanMatrix, Matrix.isIrreducible_iff_exists_pow_pos
      (A := F.meanMatrix.submatrix (fun x : C => (x : Fin 2)) fun x : C => (x : Fin 2))
      (fun a b => F.meanMatrix_nonneg (a : Fin 2) (b : Fin 2))]
    intro a b
    refine ⟨1, one_pos, ?_⟩
    simp only [pow_one, Matrix.submatrix_apply, hmem a, hmem b, hCC]
    exact one_pos
  have hnl := exists_two_le_restrict F C (by
    obtain ⟨k, hk, h2⟩ := exists_two_le_of_hessian_one F hBC
    refine ⟨1, by simp [hCdef], k, hk, ?_⟩
    simp only [Fin.sum_univ_two, hCdef]
    simpa using h2)
  have : Subsingleton C := ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
  have h1C : (1 : Fin 2) ∈ C := (Set.ext_iff.1 hCdef 1).2 rfl
  have hM' : ∀ i j : C, (restrictSystem F C).meanMatrix i j = 1 := fun i j => by
    rw [restrictSystem_meanMatrix]; simp [hmem, hCC]
  have key := tendsto_class_of_below F C hF hirr
    (u := fun _ : C => (1 : ℝ)) (v := fun _ : C => (1 : ℝ))
    (fun R => one_pos) (fun R => one_pos)
    (by
      funext j
      simp only [Matrix.vecMul, dotProduct, hM', mul_one]
      rw [Fintype.sum_subsingleton _ ⟨1, h1C⟩])
    (by
      funext j
      simp only [Matrix.mulVec, dotProduct, hM', mul_one]
      rw [Fintype.sum_subsingleton _ ⟨1, h1C⟩])
    (by
      simp only [dotProduct, mul_one]
      rw [Fintype.sum_subsingleton _ ⟨1, h1C⟩])
    hnl (K := 0) (r := 1 / 2) le_rfl (by norm_num) (by norm_num)
    (fun n R S hS hM => by
      exfalso
      have h1 : (R : Fin 2) = 1 := hmem R
      have h0 : S = 0 := by
        fin_cases S
        · rfl
        · exact absurd (by simp [hCdef]) hS
      rw [h1, h0] at hM
      exact hM (meanMatrix_one_zero F hC))
  have hu_eq : (fun R : C => (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) R) = fun _ => 1 :=
    funext fun R => by rw [hmem R]; simp
  have hdot := dot_hessianOne_restrict F C (u := Pi.single 1 1) (v := Pi.single 1 1)
    (fun i hi => Pi.single_eq_of_ne (by simpa [hCdef] using hi) _)
    (fun i hi => Pi.single_eq_of_ne (by simpa [hCdef] using hi) _)
  rw [hu_eq] at hdot
  have hdot2 : ((fun _ : C => (1 : ℝ)) ⬝ᵥ (restrictSystem F C).hessianOne (fun _ : C => (1 : ℝ))) =
      F.hessianOne (Pi.single 1 1) 1 := by
    rw [hdot]; simp [dotProduct, Fin.sum_univ_two]
  rw [hdot2] at key
  have := (tendsto_pi_nhds.1 key) ⟨1, by simp [hCdef]⟩
  simpa using this

/-- **The chain theorem on two rules.** For a probabilistic system `𝔉` on two rules, `A = 0` and
`C = 1`, with mean matrix `M`, in which `C` references only `C`, `M A A = M C C = 1`, and
`B_A = ½ ∂²_{AA}𝔉_A(𝟙)`, `B_C = ½ 𝔉_C″(1)` and `β = M A C` are positive:
`√n (𝟙 − 𝔉^n(0))_A → √(β / (B_A B_C))` and `n (𝟙 − 𝔉^n(0))_A → ∞`. -/
theorem chain_fin2 (hF : F.IsProbabilistic) (hC : ∀ k, 0 < F.coeff 1 k → F.exponent 1 k 0 = 0)
    (hAA : F.meanMatrix 0 0 = 1) (hCC : F.meanMatrix 1 1 = 1)
    (hBA : 0 < F.hessianOne (Pi.single 0 1) 0 / 2) (hBC : 0 < F.hessianOne (Pi.single 1 1) 1 / 2)
    (hβ : 0 < F.meanMatrix 0 1) :
    Tendsto (fun n : ℕ => Real.sqrt n * (1 - (F.evalReal)^[n] 0 0)) atTop
        (𝓝 (Real.sqrt (F.meanMatrix 0 1 /
          ((F.hessianOne (Pi.single 0 1) 0 / 2) * (F.hessianOne (Pi.single 1 1) 1 / 2))))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - (F.evalReal)^[n] 0 0)) atTop atTop := by
  set a : ℕ → ℝ := fun n => 1 - (F.evalReal)^[n] 0 0 with ha
  set c : ℕ → ℝ := fun n => 1 - (F.evalReal)^[n] 0 1 with hcdef
  set BA := F.hessianOne (Pi.single 0 1) 0 / 2 with hBAdef
  set BC := F.hessianOne (Pi.single 1 1) 1 / 2 with hBCdef
  obtain ⟨K, hK0, hKb⟩ := chain_taylor F hF hAA
  have hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 BC⁻¹) :=
    tendsto_bottom_chain F hF hC hCC hBC
  have hγ : 0 < BC⁻¹ := inv_pos.2 hBC
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_survival_zero_of_bottom F hF hAA hBA (tendsto_zero_of_mul_tendsto hcl)
  have hnn : ∀ n S, 0 ≤ 1 - (F.evalReal)^[n] 0 S := fun n S =>
    sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hle1 : ∀ n S, 1 - (F.evalReal)^[n] 0 S ≤ 1 := fun n S =>
    sub_le_self _ (F.iterate_evalReal_nonneg n S)
  have ha1 : ∀ n, a n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hnn n 0, hle1 n 0⟩
  have hc1 : ∀ n, c n ∈ Icc (0 : ℝ) 1 := fun n => ⟨hnn n 1, hle1 n 1⟩
  have hvec : ∀ n, (F.evalReal)^[n] 0 = 1 - ![a n, c n] := fun n => by
    funext S; fin_cases S <;> simp [ha, hcdef]
  have hrec : ∀ n, a (n + 1) = 1 - F.evalReal (1 - ![a n, c n]) 0 := fun n => by
    change 1 - (F.evalReal)^[n + 1] 0 0 = _
    rw [Function.iterate_succ_apply', hvec n]
  have hmono : ∀ n, MonotoneOn (fun t : ℝ => 1 - F.evalReal (1 - ![t, c n]) 0) (Icc (0 : ℝ) 1) :=
    fun n t ht t' ht' htt => by
      have := F.evalReal_le_evalReal (y := 1 - ![t', c n]) (y' := 1 - ![t, c n])
        (fun S => by
          fin_cases S
          · simp; linarith [ht'.2]
          · simp; linarith [(hc1 n).2]) (fun S => by
          fin_cases S
          · simp; linarith
          · simp) 0
      simp only
      linarith
  have hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |(1 - F.evalReal (1 - ![x, c n]) 0) - (x + F.meanMatrix 0 1 * c n - BA * x ^ 2)| ≤
        K * (x * c n + c n ^ 2 + x ^ 3) := fun n x hx =>
    hKb x (c n) hx.1 hx.2 (hc1 n).1 (hc1 n).2
  have hcomp := chain_comparison (a := a) (c := c)
    (G := fun n t => 1 - F.evalReal (1 - ![t, c n]) 0) hBA hβ hγ ha1 hc1 hrec hmono hT hcl hlim
  have e : F.meanMatrix 0 1 * BC⁻¹ / BA = F.meanMatrix 0 1 / (BA * BC) := by
    field_simp
  rw [e] at hcomp
  refine ⟨hcomp, ?_⟩
  have hpos : 0 < Real.sqrt (F.meanMatrix 0 1 / (BA * BC)) := Real.sqrt_pos.2 (by positivity)
  have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos hpos hcomp
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

end PricedGrammars.DepthTail
