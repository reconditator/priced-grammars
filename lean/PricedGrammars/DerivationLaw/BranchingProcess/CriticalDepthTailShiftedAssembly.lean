/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedClass
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedDiagonal
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedDirection

/-!
# The shifted-start depth tail at a reducible critical law

The shifted-start depth tail (`tendsto_exp_assembly`): from the start `s_n = exp(−t w / n)` the
depth tail `n (𝟙 − 𝔉^n(s_n))` converges to `Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C`,
`λ_C = B_C ⟨ũ^C, w⟩`, the sum over the critical classes `C`, with `B_C` the class constant of `C`
and `ũ^C`, `ṽ^C` its left and right entrance vectors.

The class step: from the start `s_n = exp(−t w / n)` the depth tail of a critical class `C`
converges to
`(ℓ / (1 + ℓ B_C)) v^C` with `ℓ = t ⟨ũ^C, w⟩`, also along the shifted times `n = N + j`.

## Main results

* `DepthTail.tendsto_class_exp` — the class limit, at the time `N` from the start `s_{N+j}`.
* `DepthTail.tendsto_exp_assembly` — under `ReducibleCritical`, with the Perron pair and the
  entrance vectors of every critical class, `w ≥ 0`, `t ≥ 0` and convergence
  of `M^k w` on every critical class: the shifted-start depth tail converges to the sum above (the
  statement of `DepthTail.tendsto_mul_one_sub_iterate_exp_reducible`, with the class means
  unfolded).

## Modeling decisions

* The start is `s_n S = exp (−(t w S) / n)`, as in the statement of `tendsto_exp_assembly`.

## Scope

Reducible critical laws (`ReducibleCritical`); convergence of `M^k w` on each critical class is a
hypothesis, not proved here.

## Tags

depth tail, shifted start, critical class
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The start `exp (−(t w) / n)`. JUNK VALUE: `1` at `n = 0`. -/
def expStart (t : ℝ) (w : V → ℝ) (n : ℕ) : V → ℝ := fun S => Real.exp (-(t * w S) / n)

omit [Fintype V] [DecidableEq V] in
theorem expStart_mem {t : ℝ} (ht : 0 ≤ t) {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (n : ℕ) :
    expStart t w n ∈ Set.Icc (0 : V → ℝ) 1 := by
  refine ⟨fun S => (Real.exp_pos _).le, fun S => ?_⟩
  simp only [expStart, Pi.one_apply]
  rw [Real.exp_le_one_iff]
  have : 0 ≤ t * w S / n := div_nonneg (mul_nonneg ht (hw S)) (Nat.cast_nonneg n)
  rw [neg_div]; linarith

omit [Fintype V] [DecidableEq V] in
theorem one_sub_expStart_le (t : ℝ) (w : V → ℝ) (n : ℕ) (S : V) :
    1 - expStart t w n S ≤ t * w S / n := by
  have := Real.one_sub_le_exp_neg (t * w S / n)
  simp only [expStart]
  rw [neg_div]; linarith

/-- `N (1 − exp (−a / (N + j))) → a` as `N → ∞`. -/
theorem tendsto_mul_one_sub_exp (a : ℝ) (j : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-a / ((N + j : ℕ) : ℝ)))) atTop (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have hm : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + j : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < ((N + j : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have h1 := (hs.comp hm).neg
  have h2 := h1.mul (tendsto_natCast_div_add_atTop (j : ℝ))
  simp only [mul_one, neg_neg] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hm0 : (0 : ℝ) < N + j := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  simp only [Function.comp, zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
  push_cast
  have e : -a * (1 / ((N : ℝ) + j)) = -a / ((N : ℝ) + j) := by ring
  rw [e]
  field_simp
  ring

open scoped Classical in
/-- **The class limit at a shifted time.** For a critical class `C` and `R ∈ C`,
`(N + j) (𝟙 − 𝔉^N(s_{N+j}))_R → (ℓ / (1 + ℓ B_C)) v^C_R`, `ℓ = t ⟨ũ^C, w⟩`, for the start
`s_n = exp (−t w / n)`. Here the system is probabilistic with critical mean matrix `M`, no critical
class reaches another, and every critical class branches, `(u^C, v^C)` is the Perron pair of `C`
with class constant `B_C`, `ũ^C` is the left entrance vector of `C`, `w` is nonnegative, `(M^k w)_R`
converges at every `R ∈ C`, and `t ≥ 0`. -/
theorem tendsto_class_exp {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (R : V) (hR : R ∈ C) :
    Tendsto (fun N : ℕ => ((N + j : ℕ) : ℝ) *
        (1 - (F.evalReal)^[N] (expStart t w (N + j)) R)) atTop
      (𝓝 (((t * (ut ⬝ᵥ w)) / (1 + (t * (ut ⬝ᵥ w)) * classConstant F u v)) * v R)) := by
  obtain ⟨K, r, hK, hr0, hr1, hnc⟩ := one_sub_iterate_le_of_noCrit hF
  have huv2 := huv
  obtain ⟨hpos, hzero, hum, hvm, hdot⟩ := huv2
  set ℓ : ℝ := t * (ut ⬝ᵥ w) with hℓdef
  have hℓ : 0 ≤ ℓ := mul_nonneg ht (dotProduct_nonneg_of_nonneg hut.1 hw)
  set W : ℝ := ∑ S, w S with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun S _ => hw S
  have hwW : ∀ S, w S ≤ W := fun S =>
    Finset.single_le_sum (f := w) (fun S _ => hw S) (Finset.mem_univ S)
  have hbelow : ∀ (n k : ℕ) (R : C) (S : V), 1 ≤ n → S ∉ C → F.meanMatrix R S ≠ 0 →
      1 - (F.evalReal)^[k] (expStart t w (n + j)) S ≤ (K * t * W) / (n : ℝ) * r ^ k := by
    intro n k R' S hn hS hM
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hnm : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n j
    have ha : 0 ≤ t * W / n := by positivity
    have h := hnc (expStart t w (n + j)) (t * W / n) ha (expStart_mem ht hw _) (fun S' _ => by
      refine (one_sub_expStart_le t w (n + j) S').trans ?_
      exact div_le_div₀ (mul_nonneg ht hW0) (mul_le_mul_of_nonneg_left (hwW S') ht) hn' hnm) k S
      (notReach_of_reference hF hC R'.2 hS hM)
    refine h.trans (le_of_eq ?_)
    ring
  have hq : Tendsto (fun n : ℕ => (n : ℝ) • (1 - expStart t w (n + j))) atTop (𝓝 (t • w)) := by
    rw [tendsto_pi_nhds]
    intro S
    have := tendsto_mul_one_sub_exp (t * w S) j
    simpa [expStart] using this
  have hlim := tendsto_pow_mulVec_class hF hC huv hut hw hconv
  have hdir : ∀ δ : ℝ, 0 < δ → ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ R : C,
      (ℓ - δ) * (fun R : C => v R) R ≤ (F.meanMatrix ^ m *ᵥ (t • w)) R ∧
        (F.meanMatrix ^ m *ᵥ (t • w)) R ≤ (ℓ + δ) * (fun R : C => v R) R := by
    intro δ hδ
    have hev : ∀ R : C, ∀ᶠ m : ℕ in atTop,
        |(F.meanMatrix ^ m *ᵥ (t • w)) R - ℓ * v R| < δ * v R := by
      intro R'
      have h1 := (hlim R' R'.2).const_mul t
      have h2 : ∀ m : ℕ, (F.meanMatrix ^ m *ᵥ (t • w)) R' = t * ((F.meanMatrix ^ m *ᵥ w) R') := by
        intro m; rw [Matrix.mulVec_smul]; rfl
      simp only [h2]
      have h3 : t * ((ut ⬝ᵥ w) * v R') = ℓ * v R' := by rw [hℓdef]; ring
      rw [h3] at h1
      have := Metric.tendsto_nhds.1 h1 (δ * v R') (mul_pos hδ (hpos R' R'.2).2)
      filter_upwards [this] with m hm
      rwa [Real.dist_eq] at hm
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (eventually_all.2 hev)
    refine ⟨m0, fun m hm R' => ?_⟩
    have := abs_lt.1 (hm0 m hm R')
    constructor <;> nlinarith [this.1, this.2]
  have key := tendsto_class_shifted F C hF.probabilistic (isIrreducible_restrict F C hC.1)
    (u := fun R : C => u R) (v := fun R : C => v R) (fun R => (hpos R R.2).1)
    (fun R => (hpos R R.2).2) (vecMul_restrict F C hum)
    (mulVec_restrict F C (fun i hi => (hzero i hi).2) hvm)
    (by rw [dotProduct_restrict C (fun i hi => (hzero i hi).1)]; exact hdot)
    (exists_two_le_restrict F C (hF.branching C hC)) (mul_nonneg (mul_nonneg hK ht) hW0) hr0 hr1
    (s := fun n => expStart t w (n + j)) (fun n => expStart_mem ht hw _) hbelow hq hℓ
    (by intro δ hδ; convert hdir δ hδ)
  have hB : ((fun R : C => u R) ⬝ᵥ (restrictSystem F C).hessianOne (fun S : C => v S)) / 2 =
      classConstant F u v := by
    rw [dot_hessianOne_restrict F C (fun i hi => (hzero i hi).1) (fun i hi => (hzero i hi).2)]
    rfl
  rw [hB] at key
  have h1 := (tendsto_pi_nhds.1 key) ⟨R, hR⟩
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : Tendsto (fun N : ℕ => ((N + j : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    push_cast
    field_simp
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  field_simp

omit [DecidableEq V] in
theorem iterate_evalReal_mono_of_nonneg (F : MonotonePolySystem V) {s : V → ℝ}
    (hs : ∀ S, 0 ≤ s S) (k : ℕ) (S : V) : (F.evalReal)^[k] 0 S ≤ (F.evalReal)^[k] s S := by
  induction k generalizing S with
  | zero => simpa using hs S
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F.evalReal_le_evalReal (fun S' => F.iterate_evalReal_nonneg k S') ih S

/-- **The shifted-start depth tail at a reducible critical law**, the assembly: the statement of
`tendsto_mul_one_sub_iterate_exp_reducible` with the class means written out. Here the system is
probabilistic with critical mean matrix, no critical class reaches another, and every critical class
branches, `(u C, v C)` is the Perron pair of every critical class `C`, `vt C` and `ut C` are its
right and left entrance vectors, `w` is nonnegative, the powers of the
mean matrix applied to `w` converge on every critical class, and `t ≥ 0`. -/
theorem tendsto_exp_assembly {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ) •
        (1 - (F.evalReal)^[n] (fun S ↦ Real.exp (-(t * w S) / n)))) atTop
      (𝓝 (∑ C ∈ criticalClasses F, ((classConstant F (u C) (v C))⁻¹ *
        (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))))) • vt C)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact tendsto_pi_nhds.2 fun R => (hV.false R).elim
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  set T : Set V := {R | ¬ ∃ C, IsCriticalClass M C ∧ R ∈ C} with hT
  have hρ : spectralRadius ℂ ((Matrix.blockOn M T).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hC c hc hcT =>
      hcT ⟨C, hC, hc⟩
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass M C := fun C hC => by
    simpa [criticalClasses] using hC
  have hB : ∀ C ∈ criticalClasses F, 0 < classConstant F (u C) (v C) := fun C hC =>
    classConstant_pos hF (hmem C hC) (huv C (hmem C hC))
  set coef : Set V → ℝ := fun C => (classConstant F (u C) (v C))⁻¹ *
    (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
      (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)))) with hcoef
  set τ : V → ℝ := ∑ C ∈ criticalClasses F, coef C • vt C with hτ
  have hτfix : M *ᵥ τ = τ := by
    rw [hτ, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Matrix.mulVec_smul, (hvt C (hmem C hC)).2.1]
  have hτC : ∀ C, IsCriticalClass M C → ∀ R ∈ C, τ R = coef C * v C R := by
    intro C hC R hR
    have hCm : C ∈ criticalClasses F := by simpa [criticalClasses] using hC
    rw [hτ, Finset.sum_apply, Finset.sum_eq_single C]
    · simp [(hvt C hC).2.2.1 R hR]
    · intro C' hC' hne
      have h0 := (hvt C' (hmem C' hC')).2.2.2 R fun c hc hr =>
        hF.noCriticalReach C C' hC (hmem C' hC') (Ne.symm hne) R hR c hc hr
      simp [h0]
    · exact fun h => (h hCm).elim
  have hclass : ∀ C, IsCriticalClass M C → ∀ R ∈ C, ∀ j : ℕ,
      Tendsto (fun N : ℕ => ((N + j : ℕ) : ℝ) *
        (1 - (F.evalReal)^[N] (expStart t w (N + j)) R)) atTop (𝓝 (τ R)) := by
    intro C hC R hR j
    have hCm : C ∈ criticalClasses F := by simpa [criticalClasses] using hC
    have h := tendsto_class_exp hF hC (huv C hC) (hut C hC) hw (hconv C hC) ht j R hR
    rw [hτC C hC R hR]
    convert h using 2
    have hBC := hB C hCm
    have ha : 0 ≤ ut C ⬝ᵥ w := dotProduct_nonneg_of_nonneg (hut C hC).1 hw
    have h1 : 0 < 1 + t * (ut C ⬝ᵥ w) * classConstant F (u C) (v C) := by positivity
    have h2 : 0 < 1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) := by positivity
    simp only [hcoef]
    field_simp
  -- the sequence
  set x : ℕ → ℕ → V → ℝ := fun n k => 1 - (F.evalReal)^[k] (expStart t w n) with hx
  have hs0 : ∀ n S, 0 ≤ expStart t w n S := fun n S => (expStart_mem ht hw n).1 S
  have hs1 : ∀ n S, expStart t w n S ≤ 1 := fun n S => (expStart_mem ht hw n).2 S
  have hx0 : ∀ n k S, 0 ≤ x n k S := fun n k S => by
    simp only [hx, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_le_one_of_le_one hF.probabilistic (hs0 n) (hs1 n) k S]
  have hx1 : ∀ n k S, x n k S ≤ 1 := fun n k S => by
    simp only [hx, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_nonneg_of_nonneg (hs0 n) k S]
  set e : ℕ → ℕ → V → ℝ := fun n k => M *ᵥ x n k - x n (k + 1) with he
  have hxs : ∀ n k,
      x n (k + 1) = 1 - F.evalReal ((F.evalReal)^[k] (expStart t w n)) := fun n k => by
    simp only [hx]; rw [Function.iterate_succ_apply']
  have hrec : ∀ n k, x n (k + 1) = M *ᵥ x n k - e n k := fun n k => by simp [he]
  have he0 : ∀ n k S, 0 ≤ e n k S := fun n k S => by
    have h1 := F.one_sub_evalReal_le hF.probabilistic (y := (F.evalReal)^[k] (expStart t w n))
      (F.iterate_evalReal_nonneg_of_nonneg (hs0 n) k)
      (F.iterate_evalReal_le_one_of_le_one hF.probabilistic (hs0 n) (hs1 n) k) S
    have : (1 - (F.evalReal)^[k] (expStart t w n)) = x n k := rfl
    rw [this] at h1
    have h1' : 1 - F.evalReal ((F.evalReal)^[k] (expStart t w n)) S ≤ (M *ᵥ x n k) S := h1
    simp only [he, Pi.sub_apply, hxs n k, Pi.one_apply]
    linarith
  obtain ⟨c, hc0, hc⟩ :=
    MonotonePolySystem.exists_mulVec_sub_one_sub_evalReal_one_sub_le F hF.probabilistic
  have he1 : ∀ n k S, e n k S ≤ c * (∑ S', x n k S') ^ 2 := fun n k S => by
    have := hc (x n k) (hx0 n k) (hx1 n k) S
    have h2 : 1 - x n k = (F.evalReal)^[k] (expStart t w n) := sub_sub_cancel _ _
    rw [h2] at this
    simp only [he, Pi.sub_apply, hxs n k]
    exact this
  -- the bound `(k+1) x ≤ P`
  obtain ⟨-, κ, hκ, -⟩ := exists_isDepthTailVector hF huv
  have hdt := tendsto_mul_one_sub_iterate_reducible hF huv hκ
  obtain ⟨B0, hB00, hB0⟩ := exists_abs_le_of_tendsto hdt
  have hP : ∀ (n k : ℕ) (S : V), ((k : ℝ) + 1) * x n k S ≤ B0 + 1 := by
    intro n k S
    have h1 : x n k S ≤ 1 - (F.evalReal)^[k] 0 S := by
      have := iterate_evalReal_mono_of_nonneg F (hs0 n) k S
      simp only [hx, Pi.sub_apply, Pi.one_apply]; linarith
    have h2 : (k : ℝ) * (1 - (F.evalReal)^[k] 0 S) ≤ B0 := by
      have := hB0 k S
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (le_abs_self _).trans this
    have h3 : 1 - (F.evalReal)^[k] 0 S ≤ 1 := by
      linarith [F.iterate_evalReal_nonneg k S]
    have h4 : 0 ≤ x n k S := hx0 n k S
    calc ((k : ℝ) + 1) * x n k S ≤ ((k : ℝ) + 1) * (1 - (F.evalReal)^[k] 0 S) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (k : ℝ) * (1 - (F.evalReal)^[k] 0 S) + (1 - (F.evalReal)^[k] 0 S) := by ring
      _ ≤ B0 + 1 := by linarith
  refine tendsto_diag_of_block hMnn hρ hx0 he0 hrec hc0 he1 hP hτfix ?_ ?_
  · intro i S hS
    have hSC : ∃ C, IsCriticalClass M C ∧ S ∈ C := by by_contra hn; exact hS hn
    obtain ⟨C, hC, hSC⟩ := hSC
    have h := (hclass C hC S hSC (i + 1)).comp (tendsto_sub_atTop_nat (i + 1))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hnn : n - (i + 1) + (i + 1) = n := by omega
    have : n - 1 - i = n - (i + 1) := by omega
    simp only [Function.comp, hnn, hx, this, Pi.sub_apply, Pi.one_apply]
  · intro S hS
    have hSC : ∃ C, IsCriticalClass M C ∧ S ∈ C := by by_contra hn; exact hS hn
    obtain ⟨C, hC, hSC⟩ := hSC
    have h := hclass C hC S hSC 0
    simpa [hx] using h

end PricedGrammars.DepthTail
