/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedCore

/-!
# The class block at a shifted start

The depth-tail argument of `CriticalDepthTailClassBlock` started from `𝔉^k(s_n)` instead of
`𝔉^k(0)`: on a critical class `C` of a probabilistic system, with irreducible block system and a
monomial of positive coefficient and degree at least two in the class variables, if the rules
referenced from `C` outside `C` have `1 − 𝔉^k(s_n) ≤ (K/n) r^k`, and `n (𝟙 − s_n) → q` where the
iterates `M^m q` lie, on `C`, within `δ` of a multiple `ℓ v` of the Perron vector for large `m`,
then `n (𝟙 − 𝔉^n(s_n))|_C → (ℓ / (1 + ℓ B)) v`, `B` the class constant.

## Main results

* `DepthTail.tendsto_class_shifted` — the shifted class limit.
* `DepthTail.iterate_complement` — the orbit of the complement map is the complement of the orbit.

## Modeling decisions

* The start is a sequence `s_n` in the cube; the perturbation bound from below and the direction
  after `m` steps are hypotheses (`hbelow`, `hdir`).

## Scope

The class block only. The rules above the critical classes are not treated here.

## Tags

Yaglom limit, critical branching, class block, shifted start
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V]

/-- **The orbit of the complement map is the complement of the orbit**: the `N`-th iterate of
`y ↦ 𝟙 − 𝔉(𝟙 − y)` at `y` is `𝟙 − 𝔉^N(𝟙 − y)`. -/
theorem iterate_complement {ι : Type*} [Fintype ι] (F' : MonotonePolySystem ι) (N : ℕ) (y : ι → ℝ) :
    (fun y : ι → ℝ => 1 - F'.evalReal (1 - y))^[N] y = 1 - (F'.evalReal)^[N] (1 - y) := by
  induction N with
  | zero => ext R; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext R
    simp

open scoped Classical in
/-- **The depth tail of a class block from a shifted start.** Here `F` is probabilistic (`𝔉(𝟙) =
𝟙`), its mean matrix on `C` is irreducible with strictly positive left and right fixed vectors `u`
and `v`, `u ⬝ᵥ v = 1`, and some monomial of degree at least two of the system on `C` has a positive
coefficient. The points `s_n` lie in the cube with `n(𝟙 − s_n) → q`, the mean iterates of `q` on `C`
approach `ℓ·v` with `ℓ ≥ 0`, and for `n ≥ 1`, at every rule outside `C` referenced from `C`, the
`k`-th deficit at `s_n` is at most `(K/n)·r^k`, with `K ≥ 0` and `0 < r < 1`. -/
theorem tendsto_class_shifted (F : MonotonePolySystem V) (C : Set V) (hF : F.IsProbabilistic)
    (hirr : (restrictSystem F C).meanMatrix.IsIrreducible)
    {u v : C → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* (restrictSystem F C).meanMatrix = u)
    (hvm : (restrictSystem F C).meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ (R : C) (k : (restrictSystem F C).Monomial R), 0 < (restrictSystem F C).coeff R k ∧
      2 ≤ ∑ S, (restrictSystem F C).exponent R k S)
    {K r : ℝ} (hK : 0 ≤ K) (hr0 : 0 < r) (hr1 : r < 1)
    {s : ℕ → V → ℝ} (hs : ∀ n, s n ∈ Set.Icc (0 : V → ℝ) 1)
    (hbelow : ∀ (n k : ℕ) (R : C) (S : V), 1 ≤ n → S ∉ C → F.meanMatrix R S ≠ 0 →
      1 - (F.evalReal)^[k] (s n) S ≤ K / (n : ℝ) * r ^ k)
    {q : V → ℝ} (hq : Tendsto (fun n : ℕ => (n : ℝ) • (1 - s n)) atTop (𝓝 q))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hdir : ∀ δ : ℝ, 0 < δ → ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ R : C,
      (ℓ - δ) * v R ≤ (F.meanMatrix ^ m *ᵥ q) R ∧ (F.meanMatrix ^ m *ᵥ q) R ≤ (ℓ + δ) * v R) :
    Tendsto (fun n : ℕ => (n : ℝ) • (fun R : C => 1 - (F.evalReal)^[n] (s n) R)) atTop
      (𝓝 ((ℓ / (1 + ℓ * ((u ⬝ᵥ (restrictSystem F C).hessianOne v) / 2))) • v)) := by
  set F' := restrictSystem F C with hF'
  have hF'p : F'.IsProbabilistic := restrictSystem_isProbabilistic F C hF
  have hCL := complementLike_of_probabilistic F' hF'p hv hvm
  set Bq : ℝ := (u ⬝ᵥ F'.hessianOne v) / 2 with hBq
  have hBpos : 0 < u ⬝ᵥ F'.hessianOne v := F'.dotProduct_hessianOne_pos hu hv hnl
  have hB0 : 0 ≤ Bq := by rw [hBq]; positivity
  set z : ℕ → ℕ → V → ℝ := fun n k => (F.evalReal)^[k] (s n) with hz
  have hs0 : ∀ n S, 0 ≤ s n S := fun n S => (hs n).1 S
  have hs1 : ∀ n S, s n S ≤ 1 := fun n S => (hs n).2 S
  have hz0 : ∀ n k S, 0 ≤ z n k S := fun n k S =>
    iterate_evalReal_nonneg_of_nonneg (hs0 n) k S
  have hz1 : ∀ n k S, z n k S ≤ 1 := fun n k S =>
    iterate_evalReal_le_one_of_le_one hF (hs0 n) (hs1 n) k S
  set a : ℕ → ℕ → V → ℝ := fun n k => extendOne C (fun S : C => z n k S) with ha
  have ha1 : ∀ n k S, a n k S ≤ 1 := fun n k S => by
    by_cases h : S ∈ C
    · simp only [ha, extendOne, dif_pos h]; exact hz1 n k S
    · simp [ha, extendOne, h]
  have hba : ∀ n k S, z n k S ≤ a n k S := fun n k S => by
    by_cases h : S ∈ C
    · simp [ha, extendOne, dif_pos h]
    · simp only [ha, extendOne, dif_neg h]; exact hz1 n k S
  have hstep : ∀ n k, z n (k + 1) = F.evalReal (z n k) := fun n k => by
    simp only [hz]; rw [Function.iterate_succ_apply']
  have hFa : ∀ n k R, F'.evalReal (fun S : C => z n k S) R = F.evalReal (a n k) R :=
    fun n k R => restrictSystem_evalReal F C _ R
  set Mtot : ℝ := ∑ R, ∑ S, F.meanMatrix R S with hMtot
  have hG : ∀ n k (R : C), (1 - F'.evalReal (1 - fun R : C => 1 - z n k R)) R =
      1 - F.evalReal (a n k) R := fun n k R => by
    have : (1 - fun R : C => 1 - z n k R) = fun S : C => z n k S := by ext S; simp
    simp only [this, Pi.sub_apply, Pi.one_apply, hFa]
  have hY : ∀ c : ℝ, 0 ≤ c → Tendsto (fun N : ℕ => (N : ℝ) •
      (fun y : C → ℝ => 1 - F'.evalReal (1 - y))^[N] ((c / N) • v)) atTop
      (𝓝 ((c / (1 + c * Bq)) • v)) := fun c hc => by
    have := F'.tendsto_mul_one_sub_iterate_evalReal_one_sub_smul hF'p hirr hu hv hum hvm huv hnl hc
    simpa only [iterate_complement] using this
  have hfc : ContinuousWithinAt (fun c : ℝ => c / (1 + c * Bq)) (Set.Ici 0) ℓ := by
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_id.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) ?_
    have : 0 ≤ ℓ * Bq := mul_nonneg hℓ hB0
    change 1 + ℓ * Bq ≠ 0
    linarith
  have hp : ∀ m : ℕ, Tendsto (fun n : ℕ => (n : ℝ) • (fun R : C => 1 - z n m R)) atTop
      (𝓝 (fun R : C => (F.meanMatrix ^ m *ᵥ q) R)) := by
    intro m
    have h1 := tendsto_mul_one_sub_iterate_evalReal_one_sub_pow hF (y := fun n => 1 - s n)
      (w := q) (Eventually.of_forall fun n S => by simp [hs1 n S]) hq m
    rw [tendsto_pi_nhds] at h1 ⊢
    intro R
    have := h1 R
    simp only [Pi.smul_apply, smul_eq_mul, sub_sub_cancel, Pi.sub_apply, Pi.one_apply] at this ⊢
    simpa [hz] using this
  refine hCL.tendsto_mul_shifted hv (f := fun c : ℝ => c / (1 + c * Bq)) (by simp) hY hℓ hfc
    (Y := fun n k R => 1 - z n k R) (E := fun n k R => (F.meanMatrix *ᵥ (a n k - z n k)) R)
    (K := Mtot * K) (r := r) (p := fun m R => (F.meanMatrix ^ m *ᵥ q) R) ?_ ?_ ?_ ?_
    hr0 hr1 ?_ hp hdir |>.congr' ?_
  · intro n k
    exact ⟨fun R => by simp only [Pi.zero_apply]; linarith [hz1 n k R],
      fun R => by simp only [Pi.one_apply]; linarith [hz0 n k R]⟩
  · intro n k R
    rw [hG, hstep n k]
    have := F.evalReal_le_evalReal (hz0 n k) (hba n k) R
    linarith
  · intro n k R
    simp only [Pi.add_apply, hG, hstep n k]
    have := evalReal_le_add F (hz0 n k) (hba n k) (ha1 n k) R
    linarith
  · intro n k R
    exact mulVec_nonneg_of_nonneg F (fun S => by simp only [Pi.sub_apply]; linarith [hba n k S]) R
  · intro n k R hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [Matrix.mulVec, dotProduct]
    have hterm :
        ∀ S, F.meanMatrix R S * (a n k - z n k) S ≤ F.meanMatrix R S * (K / n * r ^ k) := by
      intro S
      have hK0 : 0 ≤ K / (n : ℝ) * r ^ k := by positivity
      by_cases hS : S ∈ C
      · have : (a n k - z n k) S = 0 := by simp [ha, extendOne, hS]
        rw [this, mul_zero]
        exact mul_nonneg (F.meanMatrix_nonneg R S) hK0
      · by_cases hM0 : F.meanMatrix R S = 0
        · rw [hM0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (F.meanMatrix_nonneg R S)
          have : (a n k - z n k) S = 1 - z n k S := by simp [ha, extendOne, hS]
          rw [this]
          exact hbelow n k R S hn hS hM0
    calc ∑ S, F.meanMatrix R S * (a n k - z n k) S
        ≤ ∑ S, F.meanMatrix R S * (K / n * r ^ k) := Finset.sum_le_sum fun S _ => hterm S
      _ = (∑ S, F.meanMatrix R S) * (K / n * r ^ k) := by rw [Finset.sum_mul]
      _ ≤ Mtot * (K / n * r ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.single_le_sum (f := fun R => ∑ S, F.meanMatrix R S)
          (fun R _ => Finset.sum_nonneg fun S _ => F.meanMatrix_nonneg R S)
          (Finset.mem_univ (R : V))
      _ = Mtot * K / n * r ^ k := by ring
  · exact Eventually.of_forall fun n => by simp [hz]

end PricedGrammars.DepthTail
