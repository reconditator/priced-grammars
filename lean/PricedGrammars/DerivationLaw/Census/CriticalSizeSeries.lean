/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.AbelLimit
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrancePos
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.Pricing.SizeTiltLimitAmplitude

/-!
# The size series of a critical system at one, for any period and several critical classes

Let `𝔉` be a probabilistic system whose mean matrix `M` has spectral radius one, with no critical
class reaching another and every critical class branching inside itself
(`DepthTail.ReducibleCritical`). Its size series `f_R(x) = Σ_n y_{R,n} x^n`, the solution of
`f = x 𝔉(f)`, has a square root at one:
`(1 − f_R(x)) / √(1 − x) → Σ_C √(Σ_T ũ^C_T / B_C) · ṽ^C_R`, the sum over the critical classes `C`,
with `ũ^C`, `ṽ^C` the entrance vectors and `B_C` the class constant. The proof is real: the
deficit `1 − f` solves a quadratic equation up to third order, and no singularity analysis on the
circle is used, so no aperiodicity is asked.

## Main definitions

* `PricedGrammars.DepthTail.sizeAmplitude` — the vector `Σ_C √(Σ_T ũ^C_T / B_C) ṽ^C`.

## Main results

* `PricedGrammars.DepthTail.eq_zero_of_blockOn_class_fixed` — a vector fixed by a class block and
  orthogonal to its left Perron vector is zero.
* `PricedGrammars.DepthTail.eq_smul_of_blockOn_class_fixed` — a vector fixed by a class block is a
  multiple of the right Perron vector.
* `PricedGrammars.DepthTail.IsClassPerronPair.exists_smul` — two Perron pairs of a class differ by a
  positive factor and its inverse.
* `PricedGrammars.DepthTail.isCriticalClass_of_isFinalComponent` — a final component of a
  probabilistic system is a critical class of its mean matrix.
* `PricedGrammars.DepthTail.tendsto_sizeSeries_one` — `f_R(x) → 1` as `x ↑ 1` at a probabilistic
  system whose least solution is `𝟙`.
* `PricedGrammars.DepthTail.tendsto_one_sub_sizeSeries_div_sqrt` — the square root at one, at
  every rule.
* `PricedGrammars.DepthTail.sizeAmplitude_pos_iff` — the amplitude is positive exactly at the rules
  that reach a critical class.

## Modeling decisions

* The Perron pairs and entrance vectors of the critical classes are given as families indexed by
  sets of rules, constrained at the critical classes only, as in
  `PricedGrammars.DepthTail.IsDepthTailVector.eq_sum_entranceRight`.
* A rule of a critical class counts as reaching it, since a class is joined to itself by paths.

## Scope

Only the leading term at one is proved. A critical class that reaches another critical class is
excluded by the hypothesis; there the size series can have another exponent at one
(`PricedGrammars.LargestDerivationWitness.tendsto_one_sub_sizeSeries_top`).

## Tags

critical branching, reducible mean matrix, size series, square-root singularity
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-! ### The size series -/

omit [DecidableEq V] in
/-- At a probabilistic system whose least solution is `𝟙`, the size series tends to one at one. -/
theorem tendsto_sizeSeries_one (hF : F.IsProbabilistic) (hls : F.leastSolution = 1) (R : V) :
    Tendsto (fun x : ℝ => ∑' n, F.treeCoeff R n * x ^ n) (𝓝[<] 1) (𝓝 1) := by
  have hts : ∀ S, Summable fun n => F.treeCoeff S n := fun S => by
    have := MonotonePolySystem.summable_treeCoeff_mul_pow (F := F) (ρ := 1) (τ := 1) zero_le_one
      (fun _ => zero_le_one) (fun S => by rw [one_mul, hF]) S
    simpa using this
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (hts R).hasSum.tendsto_sum_nat
  have h1 := fun S => MonotonePolySystem.sizeSeries_eq_and_mem hF zero_le_one le_rfl S
  simp only [one_pow, mul_one, one_mul] at h1
  have hle := F.leastSolution_le_ofReal (b := fun S => ∑' n, F.treeCoeff S n)
    (fun S => (h1 S).2.1) (fun S => (h1 S).1.ge) R
  rw [hls, Pi.one_apply, ENNReal.one_le_ofReal] at hle
  rwa [le_antisymm (h1 R).2.2 hle] at habel

/-! ### A class block -/

/-- **The eigenvalue one of a class block is simple.** A vector fixed by the block of a class and
orthogonal to its left Perron vector `u` is zero. Here `M` is nonnegative and `u`, `v` are the
Perron pair of the class. -/
theorem eq_zero_of_blockOn_class_fixed {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : Matrix.IsClass M C) {u v : V → ℝ} (huv : IsClassPerronPair M C u v) {w : V → ℝ}
    (hw : Matrix.blockOn M C *ᵥ w = w) (huw : u ⬝ᵥ w = 0) : w = 0 := by
  classical
  obtain ⟨hpos, hzero, hum, hvm, -⟩ := huv
  have hB := Matrix.blockOn_nonneg hM C
  have hoff : ∀ i, i ∉ C → w i = 0 := fun i hi => by
    rw [← hw]; simp [Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hi]
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  have hfin : (Finset.univ.filter (· ∈ C)).Nonempty := ⟨c₀, by simpa using hc₀⟩
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image _ (fun i => w i / v i) hfin
  have hcC : c ∈ C := by simpa using hc
  set t := w c / v c with ht
  set p : V → ℝ := t • v - w with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => by
    by_cases hi : i ∈ C
    · have := (div_le_iff₀ (hpos i hi).2).1 (hcmax i (by simpa using hi))
      simpa [hp] using this
    · simp [hp, hoff i hi, (hzero i hi).2]
  have hpfix : Matrix.blockOn M C *ᵥ p = p := by
    rw [hp, Matrix.mulVec_sub, Matrix.mulVec_smul, hvm, hw]
  have hpc : p c = 0 := by
    simp [hp, ht, div_mul_cancel₀ _ (hpos c hcC).2.ne']
  -- the zero spreads along the references of the class
  have hstep : ∀ i ∈ C, p i = 0 → ∀ j ∈ C, 0 < M i j → p j = 0 := fun i hi hpi j hj hij => by
    have h0 : ∑ k, Matrix.blockOn M C i k * p k = 0 := (congrFun hpfix i).trans hpi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hB i k) (hp0 k)).1 h0 j
      (Finset.mem_univ j)
    rw [Matrix.blockOn_of_mem hi hj] at this
    exact (mul_eq_zero.1 this).resolve_left hij.ne'
  have hall : ∀ j ∈ C, p j = 0 := by
    have hreach : ∀ k : ℕ, ∀ i ∈ C, p i = 0 → ∀ j ∈ C, 0 < (M ^ k) i j → p j = 0 := by
      intro k
      induction k with
      | zero =>
          intro i _ hpi j _ hij
          by_cases h : i = j
          · exact h ▸ hpi
          · simp [h] at hij
      | succ k ih =>
          intro i hi hpi j hj hij
          rw [pow_succ', Matrix.mul_apply] at hij
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij.ne'
          have hil : 0 < M i l := lt_of_le_of_ne (hM i l) (left_ne_zero_of_mul hl).symm
          have hlj : 0 < (M ^ k) l j := lt_of_le_of_ne (Matrix.pow_apply_nonneg hM k l j)
            (right_ne_zero_of_mul hl).symm
          have hlC : l ∈ C := by
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · by_cases h : l = j
              · exact h ▸ hj
              · simp [h] at hlj
            · exact hC.maximal l ⟨j, hj, k, hk, hlj⟩ ⟨i, hi, Matrix.reachable_of_apply_pos hil⟩
          exact ih l hlC (hstep i hi hpi l hlC hil) j hj hlj
    intro j hj
    obtain ⟨k, -, hk⟩ := hC.connected c hcC j hj
    exact hreach k c hcC hpc j hj hk
  have hpz : p = 0 := funext fun i => by
    by_cases hi : i ∈ C
    · exact hall i hi
    · simp [hp, hoff i hi, (hzero i hi).2]
  have hwt : w = t • v := (sub_eq_zero.1 hpz).symm
  have huv0 : 0 < u ⬝ᵥ v := Finset.sum_pos' (fun i _ => by
      by_cases hi : i ∈ C
      · exact mul_nonneg (hpos i hi).1.le (hpos i hi).2.le
      · simp [(hzero i hi).1])
    ⟨c, Finset.mem_univ _, mul_pos (hpos c hcC).1 (hpos c hcC).2⟩
  rw [hwt, dotProduct_smul, smul_eq_mul] at huw
  rw [hwt, (mul_eq_zero.1 huw).resolve_right huv0.ne', zero_smul]

/-- A vector fixed by the block of a class is a multiple of the right Perron vector. Here `M` is
nonnegative. -/
theorem eq_smul_of_blockOn_class_fixed {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : IsClass M C) {u v : V → ℝ} (huv : IsClassPerronPair M C u v) {w : V → ℝ}
    (hw : blockOn M C *ᵥ w = w) : w = (u ⬝ᵥ w) • v := by
  have h := eq_zero_of_blockOn_class_fixed hM hC huv (w := w - (u ⬝ᵥ w) • v)
    (by rw [mulVec_sub, mulVec_smul, hw, huv.2.2.2.1])
    (by rw [dotProduct_sub, dotProduct_smul, huv.2.2.2.2, smul_eq_mul, mul_one, sub_self])
  exact sub_eq_zero.1 h

/-- Two Perron pairs of a class differ by a positive factor and its inverse. Here `M` is
nonnegative. -/
theorem IsClassPerronPair.exists_smul {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : IsClass M C) {u v u' v' : V → ℝ} (h : IsClassPerronPair M C u v)
    (h' : IsClassPerronPair M C u' v') : ∃ s : ℝ, 0 < s ∧ u' = s • u ∧ v' = s⁻¹ • v := by
  have hv : v' = (u ⬝ᵥ v') • v := by
    have h1 := eq_zero_of_blockOn_class_fixed hM hC h (w := v' - (u ⬝ᵥ v') • v)
      (by rw [mulVec_sub, mulVec_smul, h'.2.2.2.1, h.2.2.2.1])
      (by rw [dotProduct_sub, dotProduct_smul, h.2.2.2.2, smul_eq_mul, mul_one, sub_self])
    exact sub_eq_zero.1 h1
  have hT : ∀ {a b : V → ℝ}, IsClassPerronPair M C a b → IsClassPerronPair Mᵀ C b a :=
    fun {a b} hab => ⟨fun R hR => (hab.1 R hR).symm, fun R hR => (hab.2.1 R hR).symm,
      by rw [blockOn_transpose, vecMul_transpose]; exact hab.2.2.2.1,
      by rw [blockOn_transpose, mulVec_transpose]; exact hab.2.2.1,
      by rw [dotProduct_comm]; exact hab.2.2.2.2⟩
  have hu : u' = (v ⬝ᵥ u') • u := by
    have h1 := eq_zero_of_blockOn_class_fixed (M := Mᵀ) (fun i j => hM j i)
      (isClass_transpose hC) (hT h)
      (w := u' - (v ⬝ᵥ u') • u)
      (by rw [mulVec_sub, mulVec_smul, (hT h').2.2.2.1, (hT h).2.2.2.1])
      (by rw [dotProduct_sub, dotProduct_smul, (hT h).2.2.2.2, smul_eq_mul, mul_one, sub_self])
    exact sub_eq_zero.1 h1
  have hprod : (v ⬝ᵥ u') * (u ⬝ᵥ v') = 1 := by
    have h1 := h'.2.2.2.2
    rw [hu, hv, smul_dotProduct, dotProduct_smul, h.2.2.2.2] at h1
    simpa [mul_comm] using h1
  have hpos : 0 < v ⬝ᵥ u' := by
    obtain ⟨T, hT'⟩ := hC.nonempty
    exact dotProduct_pos hC.nonempty (fun R => (hT h).left_nonneg R) (fun R => h'.left_nonneg R)
      (fun R hR => (h.1 R hR).2) fun R hR => (h'.1 R hR).1
  exact ⟨v ⬝ᵥ u', hpos, hu, by rw [← eq_inv_of_mul_eq_one_right hprod]; exact hv⟩

/-- A final component of a probabilistic system is a critical class of its mean matrix: every row
of its block sums to one. -/
theorem isCriticalClass_of_isFinalComponent {F : MonotonePolySystem V} (hF : F.IsProbabilistic)
    {C : Finset V} (hC : F.IsFinalComponent C) : IsCriticalClass F.meanMatrix (C : Set V) := by
  have hM := F.meanMatrix_nonneg
  obtain ⟨⟨R₀, hR₀⟩, hone⟩ := hC
  have hmem : ∀ R, R ∈ C ↔ R ∈ F.meanMatrix.sccClass R₀ := fun R => by
    rw [← hR₀, Finset.mem_coe]
  have hrow : ∀ R ∈ C, ∑ S, F.meanMatrix.blockOn (C : Set V) R S = 1 := fun R hR => by
    have h1 : ∑ S, F.meanMatrix.blockOn (C : Set V) R S = ∑ S ∈ C, F.meanMatrix R S := by
      rw [← Finset.sum_subset (Finset.subset_univ C) fun S _ hS =>
        Matrix.blockOn_of_notMem_right (by simpa using hS)]
      exact Finset.sum_congr rfl fun S hS => Matrix.blockOn_of_mem (by simpa using hR)
        (by simpa using hS)
    have h2 : ∑ S ∈ C, F.meanMatrix R S = ∑ k, F.coeff R k * ∑ S ∈ C, (F.exponent R k S : ℝ) := by
      simp only [MonotonePolySystem.meanMatrix, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, h2, ← F.isProbabilistic_iff.1 hF R]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (F.coeff_nonneg R k).eq_or_lt with h | h
    · simp [← h]
    · rw [← Nat.cast_sum, hone R hR k h, Nat.cast_one, mul_one]
  have hR₀C : R₀ ∈ C := (hmem R₀).2 (Matrix.self_mem_sccClass _ _)
  have hloop : Matrix.Reachable F.meanMatrix R₀ R₀ := by
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hrow R₀ hR₀C).trans_ne one_ne_zero)
    have hSC : S ∈ C := by
      by_contra h
      exact hS (Matrix.blockOn_of_notMem_right (by simpa using h))
    rw [Matrix.blockOn_of_mem (by simpa using hR₀C) (by simpa using hSC)] at hS
    have h1 := Matrix.reachable_of_apply_pos ((hM R₀ S).lt_of_ne (Ne.symm hS))
    rcases ((Matrix.reachFinset_eq_iff hM).1 (Matrix.mem_sccClass.1 ((hmem S).1 hSC))).1 with h | h
    · rwa [h] at h1
    · exact h1.trans hM h
  have hclass : Matrix.IsClass F.meanMatrix (C : Set V) := by
    refine ⟨⟨R₀, by simpa using hR₀C⟩, fun R hR S hS => Matrix.reachable_of_mem_sccClass hM hloop
      ((hmem R).1 (by simpa using hR)) ((hmem S).1 (by simpa using hS)), fun T h1 h2 => ?_⟩
    obtain ⟨c, hc, hTc⟩ := h1
    obtain ⟨d, hd, hdT⟩ := h2
    have hc' := (hmem c).1 (by simpa using hc)
    have hd' := (hmem d).1 (by simpa using hd)
    have hcT := (Matrix.reachable_of_mem_sccClass hM hloop hc' hd').trans hM hdT
    exact Finset.mem_coe.2 ((hmem T).2 (Matrix.mem_sccClass.2
      (((Matrix.reachFinset_eq_iff hM).2 ⟨Or.inr hTc, Or.inr hcT⟩).trans
        (Matrix.mem_sccClass.1 hc'))))
  refine ⟨hclass, ?_⟩
  have : Nonempty V := ⟨R₀⟩
  obtain ⟨u, -, ρ, hρ, hu, -, hu0, -, hueig, -, -⟩ := Matrix.exists_class_perron_pair hM hclass
  have h1 : ∑ R, u R = ρ * ∑ R, u R := by
    have h2 : ∑ S, Matrix.vecMul u (F.meanMatrix.blockOn (C : Set V)) S = ∑ S, (ρ • u) S := by
      rw [hueig]
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h2
    rw [Finset.sum_comm] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.mul_sum]
    by_cases hR : R ∈ C
    · rw [hrow R hR, mul_one]
    · rw [hu0 R (by simpa using hR), zero_mul]
  have h3 : 0 < ∑ R, u R := Finset.sum_pos' (fun R _ => by
      by_cases hR : R ∈ (C : Set V)
      · exact (hu R hR).le
      · exact (hu0 R hR).ge) ⟨R₀, Finset.mem_univ _, hu R₀ (by simpa using hR₀C)⟩
  have hρ1 : ρ = 1 := by
    have : (ρ - 1) * ∑ R, u R = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right h3.ne']
  rw [Matrix.spectralRadius_blockOn_class hM hclass.nonempty hρ hu hu0 hueig, hρ1,
    ENNReal.ofReal_one]

/-! ### The deficit and its quadratic equation -/

/-- The deficit `δ(x) = 𝟙 − f(x)` of the size series. JUNK VALUE `1` at a parameter where the series
is not summable, as the sum then reads `0`. -/
def sizeDeficit (F : MonotonePolySystem V) (x : ℝ) : V → ℝ :=
  fun R => 1 - ∑' n, F.treeCoeff R n * x ^ n

omit [DecidableEq V] in
theorem sizeDeficit_mem (hF : F.IsProbabilistic) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (R : V) :
    1 - x ≤ sizeDeficit F x R ∧ sizeDeficit F x R ≤ 1 := by
  have h := fun S => MonotonePolySystem.sizeSeries_eq_and_mem hF hx0 hx1 S
  have he : F.evalReal (fun S => ∑' n, F.treeCoeff S n * x ^ n) R ≤ 1 :=
    F.evalReal_le_one hF (fun S => (h S).2.1) (fun S => (h S).2.2) R
  refine ⟨?_, by simp only [sizeDeficit]; linarith [(h R).2.1]⟩
  have := mul_le_mul_of_nonneg_left he hx0
  simp only [sizeDeficit]
  rw [(h R).1]
  linarith

omit [DecidableEq V] in
/-- **The quadratic equation of the deficit.** On a set `D` of rules closed under references, the
deficit `δ` cut to `D` solves `δ − M δ = (1 − x) 𝟙 − ½ 𝔉″(𝟙)[δ, δ]` up to `K (‖δ‖³ + (1 − x) ‖δ‖)`,
with one `K` for every `x ∈ [0, 1]` and every `D`. Here the system `𝔉` is probabilistic. -/
theorem exists_abs_sizeDeficit_sub_le (hF : F.IsProbabilistic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Set V,
      (∀ R ∈ D, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ D) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ R ∈ D,
        |D.indicator (sizeDeficit F x) R - (F.meanMatrix *ᵥ D.indicator (sizeDeficit F x)) R
            - (1 - x) + F.hessianOne (D.indicator (sizeDeficit F x)) R / 2|
          ≤ K * (‖D.indicator (sizeDeficit F x)‖ ^ 3
            + (1 - x) * ‖D.indicator (sizeDeficit F x)‖) := by
  set c : ℝ := ((Fintype.card V : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K₁ : V → ℝ := fun R => ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3 with hK₁
  have hK₁0 : ∀ R, 0 ≤ K₁ R := fun R =>
    Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (by positivity)
  have hK₁s : 0 ≤ ∑ R, K₁ R := Finset.sum_nonneg fun R _ => hK₁0 R
  set K₂ : ℝ := Matrix.entryAbsSum F.meanMatrix with hK₂
  have hK₂0 : 0 ≤ K₂ := Matrix.entryAbsSum_nonneg _
  refine ⟨(∑ R, K₁ R) * c ^ 3 + K₂, by positivity, fun D hD x hx R hR => ?_⟩
  set δ := D.indicator (sizeDeficit F x) with hδ
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hδ0 : ∀ S, 0 ≤ δ S := fun S =>
    Set.indicator_nonneg (fun S _ => hx1.trans (sizeDeficit_mem hF hx.1 hx.2 S).1) S
  have hδ1 : ∀ S, δ S ≤ 1 := fun S =>
    Set.indicator_le' (fun S _ => (sizeDeficit_mem hF hx.1 hx.2 S).2) (fun _ _ => zero_le_one) S
  have hδn : ∀ S, δ S ≤ ‖δ‖ := fun S => (le_abs_self _).trans (norm_le_pi_norm δ S)
  have hT := F.abs_one_sub_evalReal_one_sub_sub_le hF hδ0 hδ1 R
  have hsum : ∑ S, δ S ≤ c * ‖δ‖ := by
    refine (Finset.sum_le_sum fun S _ => hδn S).trans (le_of_eq ?_)
    simp [hc]
  have hsum3 : (∑ S, δ S) ^ 3 ≤ c ^ 3 * ‖δ‖ ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun S _ => hδ0 S) hsum 3
  set E := F.evalReal (1 - δ) R with hE
  have heq : δ R = 1 - x * E := by
    have h1 : E = F.evalReal (fun S => ∑' n, F.treeCoeff S n * x ^ n) R :=
      F.evalReal_congr_of_closed hD (fun S hS => by simp [hδ, hS, sizeDeficit]) hR
    rw [h1, ← (MonotonePolySystem.sizeSeries_eq_and_mem hF hx.1 hx.2 R).1, hδ,
      Set.indicator_of_mem hR]
    rfl
  have hE1 : 0 ≤ 1 - E := sub_nonneg.2 (F.evalReal_le_one hF (fun S => by simpa using hδ1 S)
    (fun S => by simpa using hδ0 S) R)
  have hE2 : 1 - E ≤ K₂ * ‖δ‖ := by
    have h := F.one_sub_evalReal_le hF (y := 1 - δ) (fun S => by simpa using hδ1 S)
      (fun S => by simpa using hδ0 S) R
    rw [sub_sub_cancel] at h
    exact h.trans ((le_abs_self _).trans ((norm_le_pi_norm (F.meanMatrix *ᵥ δ) R).trans
      (Matrix.norm_mulVec_le _ _)))
  have hid : δ R - (F.meanMatrix *ᵥ δ) R - (1 - x) + F.hessianOne δ R / 2
      = (1 - E - (F.meanMatrix *ᵥ δ) R + F.hessianOne δ R / 2) - (1 - x) * (1 - E) := by
    rw [heq]; ring
  have hn := norm_nonneg δ
  have hKR : K₁ R ≤ ∑ R, K₁ R :=
    Finset.single_le_sum (fun R _ => hK₁0 R) (Finset.mem_univ R)
  rw [hid]
  calc _ ≤ |1 - E - (F.meanMatrix *ᵥ δ) R + F.hessianOne δ R / 2| + |(1 - x) * (1 - E)| :=
        abs_sub _ _
    _ ≤ (∑ R, K₁ R) * (c ^ 3 * ‖δ‖ ^ 3) + (1 - x) * (K₂ * ‖δ‖) := by
        refine add_le_add (hT.trans ?_) ?_
        · exact mul_le_mul hKR hsum3 (pow_nonneg (Finset.sum_nonneg fun S _ => hδ0 S) 3) hK₁s
        · rw [abs_of_nonneg (mul_nonneg hx1 hE1)]
          exact mul_le_mul_of_nonneg_left hE2 hx1
    _ ≤ _ := by
        have h2 : 0 ≤ (∑ R, K₁ R) * c ^ 3 * ((1 - x) * ‖δ‖) := by positivity
        have h3 : 0 ≤ K₂ * ‖δ‖ ^ 3 := by positivity
        nlinarith

omit [DecidableEq V] in
/-- **The linear residue of the deficit.** For a probabilistic system there is `K ≥ 0` with
`|(δ − M δ)(S)| ≤ K ((1 − x) + ‖δ‖²)` for the deficit `δ` of the size series at every
`x ∈ [0, 1]` and every rule `S`. -/
private theorem exists_abs_sizeDeficit_sub_mulVec_le (hF : F.IsProbabilistic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ S,
      |(sizeDeficit F x - F.meanMatrix *ᵥ sizeDeficit F x) S|
        ≤ K * ((1 - x) + ‖sizeDeficit F x‖ ^ 2) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_abs_sizeDeficit_sub_le hF
  set N : V → ℝ := fun R => ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2 with hN
  have hN0 : ∀ R, 0 ≤ N R := fun R =>
    Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (by positivity)
  set c : ℝ := ((Fintype.card V : ℕ) : ℝ) with hc
  set K₄ : ℝ := (∑ R, N R) * c ^ 2 + K with hK₄
  have hK₄0 : 0 ≤ K₄ := by
    have := Finset.sum_nonneg fun R (_ : R ∈ Finset.univ) => hN0 R
    positivity
  refine ⟨max (1 + K) K₄, le_max_of_le_right hK₄0, fun x hx S => ?_⟩
  set δ := sizeDeficit F x with hδ
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hδnn : ∀ S, 0 ≤ δ S := fun S => hx1.trans (sizeDeficit_mem hF hx.1 hx.2 S).1
  have hδ1 : ‖δ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun S => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hδnn S)]
    exact (sizeDeficit_mem hF hx.1 hx.2 S).2
  have hres : |(δ - F.meanMatrix *ᵥ δ) S| ≤ (1 - x) * (1 + K) + K₄ * ‖δ‖ ^ 2 := by
    have h := hK Set.univ (fun _ _ _ _ _ _ => Set.mem_univ _) x hx S (Set.mem_univ S)
    rw [Set.indicator_univ] at h
    have hH := F.hessianOne_le hδnn S
    have hH0 := F.hessianOne_nonneg hδnn S
    have hsum : ∑ T, δ T ≤ c * ‖δ‖ := by
      refine (Finset.sum_le_sum fun T _ => (le_abs_self _).trans
        (norm_le_pi_norm δ T)).trans (le_of_eq ?_)
      simp [hc]
    have hH2 : F.hessianOne δ S ≤ (∑ R, N R) * c ^ 2 * ‖δ‖ ^ 2 := by
      refine hH.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul (Finset.single_le_sum (fun R _ => hN0 R) (Finset.mem_univ S))
        (pow_le_pow_left₀ (Finset.sum_nonneg fun T _ => hδnn T) hsum 2) (by positivity)
        (Finset.sum_nonneg fun R _ => hN0 R)
    have h3 : ‖δ‖ ^ 3 ≤ ‖δ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hδ1 (by norm_num)
    have h4 : (1 - x) * ‖δ‖ ≤ 1 - x := mul_le_of_le_one_right hx1 hδ1
    have h5 : K * (‖δ‖ ^ 3 + (1 - x) * ‖δ‖) ≤ K * (‖δ‖ ^ 2 + (1 - x)) :=
      mul_le_mul_of_nonneg_left (add_le_add h3 h4) hK0
    have h6 := abs_le.1 (h.trans h5)
    rw [Pi.sub_apply, abs_le, hK₄, add_mul]
    constructor <;> linarith [h6.1, h6.2]
  calc _ ≤ (1 - x) * (1 + K) + K₄ * ‖δ‖ ^ 2 := hres
    _ ≤ (1 - x) * max (1 + K) K₄ + max (1 + K) K₄ * ‖δ‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ = max (1 + K) K₄ * ((1 - x) + ‖δ‖ ^ 2) := by ring

/-! ### On a critical class -/

/-- **The block on the rules reached from a critical class** has no fixed vector `w ≠ 0` with
`ũ ⬝ w = 0`, where `ũ` agrees on the class with the left Perron vector: for a critical class `C` of
a reducible critical system and `D` the rules reachable from `C`, `M_DD w = w` and `ũ ⬝ w = 0`
give `w = 0`. -/
private theorem eq_zero_of_blockOn_reach_fixed (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hutC : ∀ S ∈ C, ut S = u S) {w : V → ℝ}
    (hw : Matrix.blockOn F.meanMatrix {S | ∃ c ∈ C, Matrix.Reachable F.meanMatrix c S} *ᵥ w = w)
    (huw : ut ⬝ᵥ w = 0) : w = 0 := by
  classical
  have hM := F.meanMatrix_nonneg
  set M := F.meanMatrix with hMdef
  set D : Set V := {S | ∃ c ∈ C, Matrix.Reachable M c S} with hD
  have hCD : C ⊆ D := fun c hc => ⟨c, hc, hC.1.connected c hc c hc⟩
  have hDC : ∀ S ∈ D, S ∉ C → ∀ T ∈ C, M S T = 0 := fun S ⟨c, hc, hcS⟩ hSC T hT => by
    by_contra h
    exact hSC (hC.1.maximal S
      ⟨T, hT, Matrix.reachable_of_apply_pos ((hM S T).lt_of_ne (Ne.symm h))⟩ ⟨c, hc, hcS⟩)
  have hoff : ∀ S, S ∉ D → w S = 0 := fun S hS => by
    rw [← hw]; simp [Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hS]
  -- the part below the class vanishes
  set w₁ : V → ℝ := fun S => if S ∈ C then 0 else w S with hw₁
  have hbelow : w₁ = 0 := by
    refine eq_zero_of_fixed_aux (spectralRadius_below_lt_one hF hC) (fun S hS => ?_)
      fun S hS => ?_
    · have hSD : S ∈ D := hS.2
      have : w₁ S = w S := if_neg hS.1
      rw [this, ← congrFun hw S]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ C
      · beta_reduce
        rw [Matrix.blockOn_of_mem hSD (hCD hT)]
        simp [hDC S hSD hS.1 T hT, ← hMdef]
      · by_cases hTD : T ∈ D
        · beta_reduce
          rw [Matrix.blockOn_of_mem hSD hTD]; simp [hw₁, hT, ← hMdef]
        · simp [hw₁, hT, hoff T hTD]
    · simp only [hw₁]
      split_ifs with hSC
      · rfl
      · exact hoff S fun h => hS ⟨hSC, h⟩
  have hwC : ∀ S, S ∉ C → w S = 0 := fun S hS => by
    have := congrFun hbelow S; simpa [hw₁, hS] using this
  refine eq_zero_of_blockOn_class_fixed hM hC.1 huv (funext fun S => ?_) ?_
  · by_cases hS : S ∈ C
    · nth_rewrite 2 [← hw]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ C
      · beta_reduce
        rw [Matrix.blockOn_of_mem (hCD hS) (hCD hT), Matrix.blockOn_of_mem hS hT]
      · simp [hwC T hT]
    · rw [hwC S hS]
      simp [Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hS]
  · rw [← huw]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hutC S hS]
    · simp [hwC S hS]

/-- **The quadratic form of the second derivative.** If the coefficients of `H` at a rule `S` are
`½ Σ_k c_k e_k(T) (e_k(U) − [T = U])`, with `c_k`, `e_k` the coefficients and exponents of `S`,
then the quadratic form of `H` at `S` is half the second derivative `𝔉″(𝟙)[y, y]_S`. -/
private theorem quadForm_eq_hessianOne_div_two {H : V → V → V → ℝ} {S : V}
    (hH : ∀ T U, H S T U = 1 / 2 * ∑ k, F.coeff S k * ((F.exponent S k T : ℝ) *
      ((F.exponent S k U : ℝ) - if T = U then 1 else 0))) (y : V → ℝ) :
    Matrix.quadForm H y S = F.hessianOne y S / 2 := by
  rw [quadForm_apply_of_eq_half_sum H S _ _ hH, MonotonePolySystem.hessianOne, one_div_mul_eq_div]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  exact sum_sum_mul_sub_ite (fun T => (F.exponent S k T : ℝ)) y

/-- **The square root at one on a critical class.** At a rule `R` of a critical class `C`,
`(1 − f_R(x)) / √(1 − x) → √(Σ_T ũ_T / B_C) · v_R`. Here the system is probabilistic with mean
matrix of spectral radius one, no critical class reaches another, every critical class branches
inside itself, the least solution is `𝟙`, `(u, v)` is the Perron pair of `C`, `ũ` its left entrance
vector and `B_C` its class constant. -/
theorem tendsto_sizeDeficit_div_sqrt_of_mem (hF : ReducibleCritical F)
    (hls : F.leastSolution = 1) {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {u v ut : V → ℝ} (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut)
    {R : V} (hR : R ∈ C) :
    Tendsto (fun x : ℝ => sizeDeficit F x R / √(1 - x)) (𝓝[<] 1)
      (𝓝 (√((∑ T, ut T) / classConstant F u v) * v R)) := by
  classical
  have hP := hF.probabilistic
  have hM := F.meanMatrix_nonneg
  set M := F.meanMatrix with hMdef
  set D : Set V := {S | ∃ c ∈ C, Matrix.Reachable M c S} with hD
  have hCD : C ⊆ D := fun c hc => ⟨c, hc, hC.1.connected c hc c hc⟩
  have hDcl : ∀ S ∈ D, ∀ T, M S T ≠ 0 → T ∈ D := fun S ⟨c, hc, hcS⟩ T hT =>
    ⟨c, hc, hcS.trans hM (Matrix.reachable_of_apply_pos ((hM S T).lt_of_ne hT.symm))⟩
  have hDC : ∀ S ∈ D, S ∉ C → ∀ T ∈ C, M S T = 0 := fun S ⟨c, hc, hcS⟩ hSC T hT => by
    by_contra h
    exact hSC (hC.1.maximal S
      ⟨T, hT, Matrix.reachable_of_apply_pos ((hM S T).lt_of_ne (Ne.symm h))⟩ ⟨c, hc, hcS⟩)
  have hexp : ∀ S ∈ D, ∀ k, 0 < F.coeff S k → ∀ T, 0 < F.exponent S k T → T ∈ D :=
    fun S hS k hk T hT => hDcl S hS T ((F.meanMatrix_pos_iff S T).2 ⟨k, hk, hT⟩).ne'
  obtain ⟨hut0, hutM, hutC, hutZ⟩ := hut
  obtain ⟨hpos, hzero, hum, hvm, hdot⟩ := id huv
  have hutD : ∀ S, S ∉ D → ut S = 0 := fun S hS => hutZ S fun c hc h => hS ⟨c, hc, h⟩
  -- the block on `D` and its fixed vectors
  set A := Matrix.blockOn M D with hA
  have hlA : ut ᵥ* A = ut := funext fun T => by
    by_cases hT : T ∈ D
    · nth_rewrite 2 [← hutM]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ D
      · beta_reduce
        rw [hA, Matrix.blockOn_of_mem hS hT]
      · simp [hutD S hS]
    · rw [hutD T hT]
      exact Finset.sum_eq_zero fun S _ => by simp [hA, Matrix.blockOn_of_notMem_right hT]
  have hvD : ∀ S, S ∉ C → v S = 0 := fun S hS => (hzero S hS).2
  have hAv : A *ᵥ v = v := funext fun S => by
    by_cases hS : S ∈ C
    · nth_rewrite 2 [← hvm]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ C
      · beta_reduce
        rw [hA, Matrix.blockOn_of_mem (hCD hS) (hCD hT), Matrix.blockOn_of_mem hS hT]
      · simp [hvD T hT]
    · rw [hvD S hS]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases hT : T ∈ C
      · by_cases hSD : S ∈ D
        · beta_reduce
          rw [hA, Matrix.blockOn_of_mem hSD (hCD hT), hDC S hSD hS T hT, zero_mul]
        · simp [hA, Matrix.blockOn_of_notMem_left hSD]
      · simp [hvD T hT]
  have hinj : ∀ w : V → ℝ, w - A *ᵥ w = 0 → ut ⬝ᵥ w = 0 → w = 0 := fun w hw huw =>
    eq_zero_of_blockOn_reach_fixed hF hC huv hutC (sub_eq_zero.1 hw).symm huw
  have hutv : ut ⬝ᵥ v = 1 := by
    rw [← hdot]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hutC S hS]
    · simp [hvD S hS]
  -- the quadratic form
  set H : V → V → V → ℝ := fun S T U => if S ∈ D then
    1 / 2 * ∑ k, F.coeff S k * ((F.exponent S k T : ℝ) *
      ((F.exponent S k U : ℝ) - if T = U then 1 else 0)) else 0 with hH
  have hquad : ∀ (y : V → ℝ) S, S ∈ D → Matrix.quadForm H y S = F.hessianOne y S / 2 :=
    fun y S hS => quadForm_eq_hessianOne_div_two (fun T U => by simp only [hH, if_pos hS]) y
  have hquad0 : ∀ (y : V → ℝ) S, S ∉ D → Matrix.quadForm H y S = 0 := fun y S hS => by
    simp [Matrix.quadForm, hH, hS]
  have hBv : ut ⬝ᵥ Matrix.quadForm H v = classConstant F u v := by
    rw [classConstant, dotProduct, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hquad v S (hCD hS), hutC S hS, mul_div_assoc]
    · rw [(hzero S hS).1, zero_mul, zero_div]
      by_cases hSD : S ∈ D
      · rw [hquad v S hSD, F.hessianOne_congr (w' := 0) fun k hk T hT => ?_]
        · simp [MonotonePolySystem.hessianOne]
        · refine hvD T fun hTC => ?_
          exact ((F.meanMatrix_pos_iff S T).2 ⟨k, hk, hT⟩).ne' (hDC S hSD hS T hTC)
      · rw [hquad0 v S hSD, mul_zero]
  have hB0 := classConstant_pos hF hC huv
  -- the deficit cut to `D`
  set δ : ℝ → V → ℝ := fun x => D.indicator (sizeDeficit F x) with hδ
  set d₀ : V → ℝ := D.indicator 1 with hd₀
  have hI : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hx
  have hδ0 : Tendsto δ (𝓝[<] 1) (𝓝 0) := tendsto_pi_nhds.2 fun S => by
    by_cases hS : S ∈ D
    · simpa [hδ, hS, sizeDeficit] using (tendsto_sizeSeries_one hP hls S).const_sub 1
    · simp [hδ, hS]
  have hs0 : Tendsto (fun x : ℝ => √(1 - x)) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((tendsto_id.const_sub (1 : ℝ)).sqrt).mono_left (nhdsWithin_le_nhds (a := 1))
  have hAδ : ∀ x, ∀ S ∈ D, (A *ᵥ δ x) S = (M *ᵥ δ x) S := fun _ _ hS =>
    Matrix.blockOn_mulVec_indicator_of_mem _ hS
  have hAδ0 : ∀ x, ∀ S, S ∉ D → (A *ᵥ δ x) S = 0 := fun x S hS => by
    simp [Matrix.mulVec, dotProduct, hA, Matrix.blockOn_of_notMem_left hS]
  obtain ⟨K, hK0, hK⟩ := exists_abs_sizeDeficit_sub_le hP
  set e : ℝ → V → ℝ := fun x =>
    δ x - A *ᵥ δ x - √(1 - x) ^ 2 • d₀ + Matrix.quadForm H (δ x) with he
  have hsq : ∀ x : ℝ, x < 1 → √(1 - x) ^ 2 = 1 - x := fun x hx => Real.sq_sqrt (by linarith)
  have key := Matrix.tendsto_inv_smul_of_quadratic (l := 𝓝[<] (1 : ℝ)) hlA hAv hinj
    (by rw [hutv]; exact one_pos) (by rw [hBv]; exact hB0) (δ := δ) (d := fun _ => d₀) (e := e)
    (s := fun x => √(1 - x)) (hI.mono fun x hx => Real.sqrt_pos.2 (by linarith [hx.2])) hs0 hδ0
    (hI.mono fun x hx => ?_) tendsto_const_nhds (fun ε hε => ?_)
    (Eventually.of_forall fun x => by simp only [he]; abel)
  · have hval : ut ⬝ᵥ d₀ = ∑ T, ut T := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ D
      · simp [hd₀, hS]
      · simp [hutD S hS]
    rw [hval, hBv] at key
    have h := tendsto_pi_nhds.1 key R
    simp only [Pi.smul_apply, smul_eq_mul] at h
    refine h.congr fun x => ?_
    simp only [hδ, Set.indicator_of_mem (hCD hR), div_eq_inv_mul]
  · refine Finset.sum_pos' (fun S _ => mul_nonneg (hut0 S) (Set.indicator_nonneg
      (fun S _ => ?_) S)) ⟨R, Finset.mem_univ R, mul_pos ?_ ?_⟩
    · linarith [(sizeDeficit_mem hP hx.1.le hx.2.le S).1, hx.2]
    · rw [hutC R hR]; exact (hpos R hR).1
    · simp only [hδ, Set.indicator_of_mem (hCD hR)]
      linarith [(sizeDeficit_mem hP hx.1.le hx.2.le R).1, hx.2]
  · have hsmall : ∀ᶠ x in 𝓝[<] (1 : ℝ), K * ‖δ x‖ ≤ ε := by
      have : Tendsto (fun x => K * ‖δ x‖) (𝓝[<] 1) (𝓝 0) := by
        simpa using hδ0.norm.const_mul K
      exact this.eventually (eventually_le_nhds hε)
    filter_upwards [hI, hsmall] with x hx hsm
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S => ?_
    rw [Real.norm_eq_abs]
    have hsx := hsq x hx.2
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    by_cases hS : S ∈ D
    · have h := hK D hexp x ⟨hx.1.le, hx.2.le⟩ S hS
      have hes : e x S = δ x S - (M *ᵥ δ x) S - (1 - x) + F.hessianOne (δ x) S / 2 := by
        simp only [he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hAδ x S hS, hquad _ S hS, hsx]
        simp [hd₀, hS]
      rw [hes, hsx]
      refine h.trans ?_
      have h1 : K * (‖δ x‖ ^ 3 + (1 - x) * ‖δ x‖) = K * ‖δ x‖ * ((1 - x) + ‖δ x‖ ^ 2) := by ring
      change K * (‖δ x‖ ^ 3 + (1 - x) * ‖δ x‖) ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_right hsm (by positivity)
    · have hes : e x S = 0 := by
        simp only [he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hAδ0 x S hS, hquad0 _ S hS]
        simp [hd₀, hδ, hS]
      rw [hes, abs_zero]; positivity

/-! ### At every rule -/

/-- The **size amplitude** `Σ_C √(Σ_T ũ^C_T / B_C) ṽ^C`, the sum over the critical classes, with
`ũ^C`, `ṽ^C` the entrance vectors and `B_C` the class constant. -/
def sizeAmplitude (F : MonotonePolySystem V) (u v ut vt : Set V → V → ℝ) : V → ℝ :=
  ∑ C ∈ criticalClasses F, √((∑ T, ut C T) / classConstant F (u C) (v C)) • vt C

theorem mem_criticalClasses {C : Set V} :
    C ∈ criticalClasses F ↔ IsCriticalClass F.meanMatrix C := by simp [criticalClasses]

/-- With one critical class the size amplitude is `√(Σ_T ũ_T / B_C) ṽ`. -/
theorem sizeAmplitude_eq_of_forall_eq {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hone : ∀ C', IsCriticalClass F.meanMatrix C' → C' = C) (u v ut vt : Set V → V → ℝ) :
    sizeAmplitude F u v ut vt = √((∑ T, ut C T) / classConstant F (u C) (v C)) • vt C := by
  have h : criticalClasses F = {C} := by
    ext C'
    rw [mem_criticalClasses, Finset.mem_singleton]
    exact ⟨hone C', fun h => h ▸ hC⟩
  rw [sizeAmplitude, h, Finset.sum_singleton]

variable {u v ut vt : Set V → V → ℝ}

theorem sizeAmplitude_of_mem (hF : ReducibleCritical F)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {R : V} (hR : R ∈ C) :
    sizeAmplitude F u v ut vt R
      = √((∑ T, ut C T) / classConstant F (u C) (v C)) * v C R := by
  rw [sizeAmplitude, Finset.sum_apply, Finset.sum_eq_single C]
  · rw [Pi.smul_apply, smul_eq_mul, (hvt C hC).2.2.1 R hR]
  · intro C' hC' hne
    have hC'' := mem_criticalClasses.1 hC'
    rw [Pi.smul_apply, smul_eq_mul, (hvt C' hC'').2.2.2 R fun c hc =>
      hF.noCriticalReach C C' hC hC'' hne.symm R hR c hc, mul_zero]
  · exact fun h => absurd (mem_criticalClasses.2 hC) h

/-- **The size amplitude is positive exactly where a critical class is reached.** Here the system is
probabilistic with mean matrix of spectral radius one, no critical class reaches another, every
critical class branches inside itself, and at every critical class `C` the pair `(u C, v C)` is its
Perron pair and `ut C`, `vt C` are its left and right entrance vectors. -/
theorem sizeAmplitude_pos_iff (hF : ReducibleCritical F)
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) (R : V) :
    0 < sizeAmplitude F u v ut vt R ↔
      ∃ C, IsCriticalClass F.meanMatrix C ∧ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c := by
  have hcoef : ∀ C, IsCriticalClass F.meanMatrix C →
      0 < √((∑ T, ut C T) / classConstant F (u C) (v C)) := fun C hC => by
    obtain ⟨c, hc⟩ := hC.1.nonempty
    have h1 : 0 < ∑ T, ut C T := Finset.sum_pos' (fun T _ => (hut C hC).1 T)
      ⟨c, Finset.mem_univ c, by rw [(hut C hC).2.2.1 c hc]; exact ((huv C hC).1 c hc).1⟩
    have h2 := classConstant_pos hF hC (huv C hC)
    exact Real.sqrt_pos.2 (div_pos h1 h2)
  have hiff : ∀ C, IsCriticalClass F.meanMatrix C →
      (0 < vt C R ↔ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c) := fun C hC => by
    rw [(hvt C hC).pos_iff (huv C hC)]
    exact ⟨fun h => h.elim (fun h => ⟨R, h, hC.1.connected R h R h⟩) id, Or.inr⟩
  rw [sizeAmplitude, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_pos_iff_of_nonneg fun C hC =>
    mul_nonneg (Real.sqrt_nonneg _) ((hvt C (mem_criticalClasses.1 hC)).1 R)]
  constructor
  · rintro ⟨C, hC, h⟩
    have hC' := mem_criticalClasses.1 hC
    exact ⟨C, hC', (hiff C hC').1 ((mul_pos_iff_of_pos_left (hcoef C hC')).1 h)⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, mem_criticalClasses.2 hC, mul_pos (hcoef C hC) ((hiff C hC).2 h)⟩

/-- **The square root of the size series at one, at every rule.** For a probabilistic system with
mean matrix of spectral radius one, no critical class reaching another and every critical class
branching inside itself, `(1 − f_R(x)) / √(1 − x)` tends to the size amplitude
`Σ_C √(Σ_T ũ^C_T / B_C) ṽ^C_R` as `x ↑ 1`. Here `ũ^C`, `ṽ^C` are the left and right entrance vectors
of the Perron pair of the critical class `C`, and `B_C` is its class constant. -/
theorem tendsto_one_sub_sizeSeries_div_sqrt (hF : ReducibleCritical F)
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) (R : V) :
    Tendsto (fun x : ℝ => (1 - ∑' n, F.treeCoeff R n * x ^ n) / √(1 - x)) (𝓝[<] 1)
      (𝓝 (sizeAmplitude F u v ut vt R)) := by
  classical
  have : Nonempty V := ⟨R⟩
  have hP := hF.probabilistic
  have hls : F.leastSolution = 1 := (exists_isDepthTailVector hF huv).1
  set M := F.meanMatrix with hM
  set w := sizeAmplitude F u v ut vt with hw
  set Z : Set V := {S | ¬ ∃ C, IsCriticalClass M C ∧ S ∈ C} with hZ
  set A := Matrix.blockOn M Z with hA
  have hwfix : M *ᵥ w = w := by
    rw [hw, sizeAmplitude, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Matrix.mulVec_smul, (hvt C (mem_criticalClasses.1 hC)).2.1]
  -- the block off the critical classes is subcritical
  have hinj : ∀ y : V → ℝ, y - A *ᵥ y = 0 → (0 : V → ℝ) ⬝ᵥ y = 0 → y = 0 := fun y hy _ => by
    have hy' : A *ᵥ y = y := (sub_eq_zero.1 hy).symm
    have hoff : ∀ S, S ∉ Z → y S = 0 := fun S hS => by
      rw [← hy']; simp [Matrix.mulVec, dotProduct, hA, Matrix.blockOn_of_notMem_left hS]
    refine eq_zero_of_fixed_aux (spectralRadius_blockOn_notReach_lt_one F.meanMatrix_nonneg
      hF.radius.le (N := Z) fun C hC c hc hcZ => hcZ ⟨C, hC, hc⟩) (fun S hS => ?_) hoff
    rw [← congrFun hy' S]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T ∈ Z
    · beta_reduce
      rw [hA, Matrix.blockOn_of_mem hS hT]
    · simp [hoff T hT]
  obtain ⟨K₀, hK₀, hbd⟩ := Matrix.exists_norm_le_bordered A 0 hinj
  obtain ⟨L, hL0, hL⟩ := exists_abs_sizeDeficit_sub_mulVec_le hP
  set KM := Matrix.entryAbsSum M with hKM
  have hKM0 : 0 ≤ KM := Matrix.entryAbsSum_nonneg _
  set δ := sizeDeficit F with hδ
  set s : ℝ → ℝ := fun x => √(1 - x) with hs
  set y : ℝ → V → ℝ := fun x => (s x)⁻¹ • δ x - w with hy
  set g : ℝ → V → ℝ := fun x => Z.indicator (y x) with hg
  set b : ℝ → V → ℝ := fun x => Zᶜ.indicator (y x) with hb
  have hgb : ∀ x, g x + b x = y x := fun x => Set.indicator_self_add_compl Z (y x)
  have hI : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hx
  have hδ0 : Tendsto δ (𝓝[<] 1) (𝓝 0) := tendsto_pi_nhds.2 fun S => by
    simpa [hδ, sizeDeficit] using (tendsto_sizeSeries_one hP hls S).const_sub 1
  have hs0 : Tendsto s (𝓝[<] 1) (𝓝 0) := by
    simpa [hs] using ((tendsto_id.const_sub (1 : ℝ)).sqrt).mono_left (nhdsWithin_le_nhds (a := 1))
  have hb0 : Tendsto b (𝓝[<] 1) (𝓝 0) := tendsto_pi_nhds.2 fun S => by
    by_cases hS : S ∈ Z
    · simp [hb, hS]
    · obtain ⟨C, hC, hSC⟩ := not_not.1 hS
      have h := (tendsto_sizeDeficit_div_sqrt_of_mem hF hls hC (huv C hC) (hut C hC) hSC).sub_const
        (w S)
      rw [hw, sizeAmplitude_of_mem hF hvt hC hSC, sub_self] at h
      refine h.congr fun x => ?_
      simp only [hb, Set.indicator_of_mem (show S ∈ Zᶜ from hS), hy, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hδ, hs, div_eq_inv_mul, hw, sizeAmplitude_of_mem hF hvt hC hSC]
  -- the inequality for the part off the critical classes
  have hmain : ∀ᶠ x in 𝓝[<] (1 : ℝ), ‖g x‖ ≤ 2 * (K₀ * (s x * L +
      L * ‖δ x‖ * (‖w‖ + ‖b x‖) + KM * ‖b x‖)) := by
    have hsm : ∀ᶠ x in 𝓝[<] (1 : ℝ), K₀ * L * ‖δ x‖ ≤ 1 / 2 := by
      have : Tendsto (fun x => K₀ * L * ‖δ x‖) (𝓝[<] 1) (𝓝 0) := by
        simpa using hδ0.norm.const_mul (K₀ * L)
      exact this.eventually (eventually_le_nhds (by norm_num))
    filter_upwards [hI, hsm] with x hx hsmall
    have hsx : 0 < s x := Real.sqrt_pos.2 (by linarith [hx.2])
    have hs2 : s x * s x = 1 - x := Real.mul_self_sqrt (by linarith [hx.2])
    have hres : ∀ S, |(δ x - M *ᵥ δ x) S| ≤ L * ((1 - x) + ‖δ x‖ ^ 2) :=
      hL x ⟨hx.1.le, hx.2.le⟩
    have hyM : y x - M *ᵥ y x = (s x)⁻¹ • (δ x - M *ᵥ δ x) := by
      simp only [hy]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hwfix, smul_sub]
      abel
    have hgA : ∀ S ∈ Z, (g x - A *ᵥ g x) S = (y x - M *ᵥ y x) S + (M *ᵥ b x) S := fun S hS => by
      have h1 : (A *ᵥ g x) S = (M *ᵥ g x) S :=
        Matrix.blockOn_mulVec_indicator_of_mem _ hS
      have h2 : g x S = y x S := Set.indicator_of_mem hS _
      have h3 : (M *ᵥ y x) S = (M *ᵥ g x) S + (M *ᵥ b x) S := by
        rw [← hgb x, Matrix.mulVec_add]; rfl
      rw [Pi.sub_apply, Pi.sub_apply, h1, h2, h3]; ring
    have hgA0 : ∀ S, S ∉ Z → (g x - A *ᵥ g x) S = 0 := fun S hS => by
      simp [hg, hS, Matrix.mulVec, dotProduct, hA, Matrix.blockOn_of_notMem_left hS]
    have hδy : (s x)⁻¹ * ‖δ x‖ ≤ ‖w‖ + ‖b x‖ + ‖g x‖ := by
      have h1 : (s x)⁻¹ • δ x = w + b x + g x := by
        have := hgb x
        simp only [hy] at this
        rw [add_assoc, add_comm (b x), this]; abel
      have h2 : (s x)⁻¹ * ‖δ x‖ = ‖(s x)⁻¹ • δ x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hsx).le]
      rw [h2, h1]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hbound : ‖g x - A *ᵥ g x‖ ≤ s x * L + L * ‖δ x‖ * (‖w‖ + ‖b x‖ + ‖g x‖) +
        KM * ‖b x‖ := by
      have hnn : 0 ≤ s x * L + L * ‖δ x‖ * (‖w‖ + ‖b x‖ + ‖g x‖) + KM * ‖b x‖ := by
        positivity
      refine (pi_norm_le_iff_of_nonneg hnn).2 fun S => ?_
      rw [Real.norm_eq_abs]
      by_cases hS : S ∈ Z
      · rw [hgA S hS, hyM]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hsx)]
          calc (s x)⁻¹ * |(δ x - M *ᵥ δ x) S|
              ≤ (s x)⁻¹ * (L * ((1 - x) + ‖δ x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hres S) (inv_pos.2 hsx).le
            _ = s x * L + L * ‖δ x‖ * ((s x)⁻¹ * ‖δ x‖) := by
                rw [← hs2]; field_simp
            _ ≤ _ := by gcongr
        · exact (norm_le_pi_norm (M *ᵥ b x) S).trans (Matrix.norm_mulVec_le _ _)
      · rw [hgA0 S hS, abs_zero]; exact hnn
    have h := hbd (g x)
    rw [zero_dotProduct, abs_zero, add_zero] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hbound hK₀.le)
    have h'' : K₀ * L * ‖δ x‖ * ‖g x‖ ≤ 1 / 2 * ‖g x‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    nlinarith
  have hg0 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero_norm' hmain ?_
    have h1 := (hs0.mul_const L).add (((hδ0.norm.const_mul L).mul
      (hb0.norm.const_add ‖w‖)).add (hb0.norm.const_mul KM))
    have h2 := (h1.const_mul K₀).const_mul 2
    simp only [norm_zero, mul_zero, zero_mul, add_zero] at h2
    refine h2.congr fun x => ?_
    ring
  have hy0 : Tendsto y (𝓝[<] 1) (𝓝 0) := by
    have := hg0.add hb0
    rw [add_zero] at this
    exact this.congr hgb
  have h := (tendsto_pi_nhds.1 hy0 R).add_const (w R)
  rw [Pi.zero_apply, zero_add] at h
  refine h.congr fun x => ?_
  simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, hδ, sizeDeficit, hs,
    div_eq_inv_mul]

end PricedGrammars.DepthTail

end

end
