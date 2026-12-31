/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# A matrix comparison at any number of critical classes, and its strict entries

Let `0 ≤ B ≤ M` be real matrices on a finite set, `M` of spectral radius at most one. If `B` is
strictly below `M` at one entry inside every critical class of `M`, then the only nonnegative `p`
with `p ≤ B p` is zero. For a polynomial system that finishes and a point `z₀` of the closed unit
disc, the Jacobian at the moduli `|y(z₀)|` of the tree function is strictly below the mean matrix at
some entry inside a critical class as soon as one rule of the class has `|y_R(z₀)| < 1`.

## Main results

* `PricedGrammars.DepthTail.eq_zero_of_le_mulVec_of_forall_lt` — the matrix lemma, for any number
  of critical classes, in any position to one another.
* `PricedGrammars.DepthTail.eq_mulVec_of_isCriticalClass` — on a critical class of a nonnegative
  matrix, a vector vanishing off the class and below its image under the matrix there is equal to
  that image there.
* `MonotonePolySystem.norm_treeFunction_lt_one_of_mem_class`,
  `MonotonePolySystem.exists_jacobian_lt_meanMatrix` — the strict entries, for a system that
  finishes (`leastSolution = 1`).

## Modeling decisions

* The matrix need not be irreducible, and the critical classes may reach one another; a critical
  class is `PricedGrammars.DepthTail.IsCriticalClass M C`. A matrix with no critical class is
  allowed: the hypothesis on strict entries is then empty.
* The strict entries are stated at every `z₀` of the closed unit disc.

## Scope

* A matrix of spectral radius above one is not treated.
* That some rule of a critical class has `|y_R(z₀)| < 1` is a hypothesis here.

## Tags

nonnegative matrix, spectral radius, critical class, Jacobian, tree function
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonnegative vector that is not zero has a nonempty set `T` of rules of positive value which
contains every rule of positive value reached from it, and any two different rules of which reach
each other. Here rules are reached along a nonnegative matrix `M`. -/
theorem _root_.Matrix.exists_closed_stronglyConnected_support {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j)
    {p : V → ℝ} (hp0 : ∀ R, 0 ≤ p R) (hne : p ≠ 0) :
    ∃ T : Set V, T.Nonempty ∧ (∀ S ∈ T, 0 < p S) ∧
      (∀ S ∈ T, ∀ U, 0 < p U → Matrix.Reachable M S U → U ∈ T) ∧
      ∀ S ∈ T, ∀ U ∈ T, S ≠ U → Matrix.Reachable M S U := by
  set W : V → Set V := fun R => {S | 0 < p S ∧ (S = R ∨ Matrix.Reachable M R S)}
  have hP : {R | 0 < p R}.Nonempty := by
    obtain ⟨R, hR⟩ := Function.ne_iff.1 hne
    exact ⟨R, lt_of_le_of_ne (hp0 R) (Ne.symm hR)⟩
  obtain ⟨R, hR, hmin⟩ := Set.exists_min_image _ (fun R => (W R).ncard) (Set.toFinite _) hP
  have hsub : ∀ S ∈ W R, W S ⊆ W R := by
    rintro S ⟨-, hS⟩ U ⟨hU, hUS⟩
    refine ⟨hU, ?_⟩
    rcases hUS with rfl | hUS
    · exact hS
    · rcases hS with rfl | hS
      · exact Or.inr hUS
      · exact Or.inr (hS.trans hM hUS)
  have heq : ∀ S ∈ W R, W S = W R := fun S hS =>
    Set.eq_of_subset_of_ncard_le (hsub S hS) (hmin S hS.1) (Set.toFinite _)
  refine ⟨W R, ⟨R, hR, Or.inl rfl⟩, fun S hS => hS.1, fun S hS U hU hSU => ?_,
    fun S hS U hU hne' => ?_⟩
  · exact hsub S hS ⟨hU, Or.inr hSU⟩
  · rw [← heq S hS] at hU
    exact hU.2.resolve_left (Ne.symm hne')

/-- If `T` contains every rule of positive value that a rule of `T` reaches, cutting `p` to `T` does
not change `B p` on `T`, for `0 ≤ B ≤ M`. Here `p` is a nonnegative vector and rules are reached
along `M`. -/
theorem _root_.Matrix.mulVec_indicator_of_reachable_closed {M B : Matrix V V ℝ}
    (hB0 : ∀ i j, 0 ≤ B i j)
    (hBM : ∀ i j, B i j ≤ M i j) {p : V → ℝ} (hp0 : ∀ R, 0 ≤ p R) {T : Set V}
    (hT : ∀ S ∈ T, ∀ U, 0 < p U → Matrix.Reachable M S U → U ∈ T) {S : V} (hS : S ∈ T) :
    (B *ᵥ T.indicator p) S = (B *ᵥ p) S := by
  classical
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hU : U ∈ T
  · rw [Set.indicator_of_mem hU]
  · rw [Set.indicator_of_notMem hU]
    rcases (hB0 S U).eq_or_lt with h | h
    · simp only [← h, zero_mul]
    · rcases (hp0 U).eq_or_lt with h' | h'
      · rw [← h']
      · exact absurd (hT S hS U h' (Matrix.reachable_of_apply_pos (h.trans_le (hBM S U)))) hU

/-- On a critical class `C` of a nonnegative matrix, a vector vanishing off `C` and below its image
under the matrix on `C` is equal to that image on `C`. The vector may have any signs. -/
theorem eq_mulVec_of_isCriticalClass {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : IsCriticalClass M C) {d : V → ℝ} (hdC : ∀ S, S ∉ C → d S = 0)
    (hd : ∀ S ∈ C, d S ≤ (M *ᵥ d) S) : ∀ S ∈ C, d S = (M *ᵥ d) S := by
  classical
  obtain ⟨u, v, hpos, hzero, hu, -, -⟩ := Skeleton.exists_isClassPerronPair hM hC
  have hblock : ∀ S ∈ C, (blockOn M C *ᵥ d) S = (M *ᵥ d) S := fun S hS =>
    Finset.sum_congr rfl fun U _ => by
      by_cases hU : U ∈ C
      · simp only [blockOn_of_mem hS hU]
      · rw [hdC U hU, mul_zero, mul_zero]
  have hsum : ∑ S, u S * ((blockOn M C *ᵥ d) S - d S) = 0 := by
    have h : u ⬝ᵥ (blockOn M C *ᵥ d) = u ⬝ᵥ d := by rw [dotProduct_mulVec, hu]
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  have hterm : ∀ S ∈ Finset.univ, 0 ≤ u S * ((blockOn M C *ᵥ d) S - d S) := fun S _ => by
    by_cases hS : S ∈ C
    · rw [hblock S hS]
      exact mul_nonneg (hpos S hS).1.le (sub_nonneg.2 (hd S hS))
    · rw [(hzero S hS).1, zero_mul]
  intro S hS
  have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum S (Finset.mem_univ S)
  rw [hblock S hS] at h
  have := (mul_eq_zero.1 h).resolve_left (hpos S hS).1.ne'
  linarith

/-- A nonnegative vector that equals its image under a nonnegative matrix on a class `C`, vanishes
off `C` and is positive at one rule is positive on `C`. -/
theorem _root_.Matrix.pos_of_eq_mulVec_of_isClass {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {C : Set V}
    (hC : Matrix.IsClass M C) {d : V → ℝ} (hd0 : ∀ S, 0 ≤ d S) (hdC : ∀ S, S ∉ C → d S = 0)
    (hd : ∀ S ∈ C, d S = (M *ᵥ d) S) {S₀ : V} (hS₀ : 0 < d S₀) : ∀ S ∈ C, 0 < d S := by
  have hS₀C : S₀ ∈ C := by
    by_contra h
    exact hS₀.ne' (hdC S₀ h)
  intro S hS
  by_contra hcon
  have hZ : Matrix.ForwardClosed M {U | d U = 0 ∧ Matrix.Reachable M S U} := by
    rintro U ⟨hU, hSU⟩ W hUW
    have hSW := hSU.trans hM (Matrix.reachable_of_apply_pos hUW)
    refine ⟨?_, hSW⟩
    by_contra hW
    have hWpos : 0 < d W := lt_of_le_of_ne (hd0 W) (Ne.symm hW)
    have hWC : W ∈ C := by
      by_contra h
      exact hW (hdC W h)
    have hUC : U ∈ C := hC.maximal U ⟨W, hWC, Matrix.reachable_of_apply_pos hUW⟩ ⟨S, hS, hSU⟩
    have h1 : M U W * d W ≤ (M *ᵥ d) U := Finset.single_le_sum
      (f := fun j => M U j * d j) (fun j _ => mul_nonneg (hM U j) (hd0 j)) (Finset.mem_univ W)
    rw [← hd U hUC, hU] at h1
    exact absurd h1 (not_le.2 (mul_pos hUW hWpos))
  have hSmem : S ∈ {U | d U = 0 ∧ Matrix.Reachable M S U} :=
    ⟨le_antisymm (not_lt.1 hcon) (hd0 S), hC.connected S hS S hS⟩
  obtain ⟨k, -, hk⟩ := hC.connected S hS S₀ hS₀C
  exact hS₀.ne' (hZ.mem_of_pow_pos hM k hSmem hk).1

/-- **Comparison at any number of critical classes.** Let `0 ≤ B ≤ M` entrywise, `M` of spectral
radius at most one, and let every critical class of `M` have an entry inside it at which `B` is
strictly below `M`. Then a nonnegative `p` with `p ≤ B p` is zero. -/
theorem eq_zero_of_le_mulVec_of_forall_lt {M B : Matrix V V ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hBM : ∀ i j, B i j ≤ M i j) (hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (hlt : ∀ C, IsCriticalClass M C → ∃ R ∈ C, ∃ S ∈ C, B R S < M R S) {p : V → ℝ}
    (hp0 : ∀ R, 0 ≤ p R) (hp : ∀ R, p R ≤ (B *ᵥ p) R) : p = 0 := by
  classical
  have hM : ∀ i j, 0 ≤ M i j := fun i j => (hB0 i j).trans (hBM i j)
  by_contra hne
  obtain ⟨T, ⟨R, hR⟩, hTpos, hTcl, hTconn⟩ := exists_closed_stronglyConnected_support hM hp0 hne
  have : Nonempty V := ⟨R⟩
  set d : V → ℝ := T.indicator p
  have hd0 : ∀ S, 0 ≤ d S := fun S => Set.indicator_nonneg (fun U _ => hp0 U) S
  have hdT : ∀ S, S ∉ T → d S = 0 := fun S hS => Set.indicator_of_notMem hS p
  have hdpos : ∀ S ∈ T, 0 < d S := fun S hS => by
    rw [show d S = p S from Set.indicator_of_mem hS p]; exact hTpos S hS
  have hdB : ∀ S ∈ T, d S ≤ (B *ᵥ d) S := fun S hS => by
    rw [mulVec_indicator_of_reachable_closed hB0 hBM hp0 hTcl hS,
      show d S = p S from Set.indicator_of_mem hS p]
    exact hp S
  have hBMd : ∀ S, (B *ᵥ d) S ≤ (M *ᵥ d) S := fun S =>
    Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (hBM S U) (hd0 U)
  by_cases hcase : ∀ C, IsCriticalClass M C → ∀ c ∈ C, c ∉ T
  · have h0 := Matrix.eq_zero_of_le_mulVec_blockOn hM
      (spectralRadius_blockOn_notReach_lt_one hM hρ hcase) hd0 hdT
      fun S hS => (hdB S hS).trans (hBMd S)
    exact (hdpos R hR).ne' (congrFun h0 R)
  · push Not at hcase
    obtain ⟨C, hC, S₀, hS₀C, hS₀T⟩ := hcase
    have hTC : T ⊆ C := fun S hS => by
      by_cases h : S = S₀
      · exact h ▸ hS₀C
      · exact hC.1.maximal S ⟨S₀, hS₀C, hTconn S hS S₀ hS₀T h⟩
          ⟨S₀, hS₀C, hTconn S₀ hS₀T S hS (Ne.symm h)⟩
    have hdC : ∀ S, S ∉ C → d S = 0 := fun S hS => hdT S fun h => hS (hTC h)
    have hstar := eq_mulVec_of_isCriticalClass hM hC hdC fun S _ => by
      by_cases hS : S ∈ T
      · exact (hdB S hS).trans (hBMd S)
      · rw [hdT S hS]
        exact Finset.sum_nonneg fun U _ => mul_nonneg (hM S U) (hd0 U)
    have hpos := pos_of_eq_mulVec_of_isClass hM hC.1 hd0 hdC hstar (hdpos S₀ hS₀T)
    obtain ⟨R₁, hR₁, S₁, hS₁, hlt₁⟩ := hlt C hC
    have hR₁T : R₁ ∈ T := by
      by_contra h
      exact (hpos R₁ hR₁).ne' (hdT R₁ h)
    have hstrict : (B *ᵥ d) R₁ < (M *ᵥ d) R₁ := Finset.sum_lt_sum
      (fun U _ => mul_le_mul_of_nonneg_right (hBM R₁ U) (hd0 U))
      ⟨S₁, Finset.mem_univ S₁, mul_lt_mul_of_pos_right hlt₁ (hpos S₁ hS₁)⟩
    exact absurd ((hstar R₁ hR₁).symm.le.trans (hdB R₁ hR₁T)) (not_le.2 hstrict)

end PricedGrammars.DepthTail

namespace MonotonePolySystem

/-- **One step.** In a probabilistic system let `y` have all moduli at most one. A rule that
references a rule `S` with `|y S| < 1` has `|𝔉(y)| < 1`. -/
theorem norm_evalComplex_lt_one_of_meanMatrix_pos {V : Type*} [Fintype V]
    {F : MonotonePolySystem V} (hF : F.IsProbabilistic) {y : V → ℂ} (hy : ∀ T, ‖y T‖ ≤ 1)
    {R S : V} (hRS : 0 < F.meanMatrix R S) (hS : ‖y S‖ < 1) : ‖F.evalComplex y R‖ < 1 := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ => (0 : ℝ)) (g := fun k => F.coeff R k * (F.exponent R k S : ℝ))
    (by simpa [meanMatrix] using hRS)
  have hck : 0 < F.coeff R k := lt_of_le_of_ne (F.coeff_nonneg R k) fun h => by
    rw [← h, zero_mul] at hk; exact lt_irrefl _ hk
  have heS : F.exponent R k S ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hk; exact lt_irrefl _ hk
  have hle : ∀ k' T, ‖y T ^ F.exponent R k' T‖ ≤ 1 := fun k' T => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy T)
  have hprod : ∀ k', ‖∏ T, y T ^ F.exponent R k' T‖ ≤ 1 := fun k' => by
    rw [norm_prod]
    exact Finset.prod_le_one (fun T _ => norm_nonneg _) fun T _ => hle k' T
  have hprodk : ‖∏ T, y T ^ F.exponent R k T‖ < 1 := by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ S), norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) hS heS)
      (Finset.prod_le_one (fun T _ => norm_nonneg _) fun T _ => hle k T)
  have hsum1 : ∑ k', F.coeff R k' = 1 := by
    have := congrFun hF R
    simpa [evalReal] using this
  rw [evalComplex]
  refine ((norm_sum_le _ _).trans_lt ?_).trans_eq hsum1
  refine Finset.sum_lt_sum (fun k' _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.coeff_nonneg R k')]
    exact mul_le_of_le_one_right (F.coeff_nonneg R k') (hprod k')
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.coeff_nonneg R k)]
    exact mul_lt_of_lt_one_right hck hprodk

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  (hF : F.leastSolution = 1) {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1) {C : Set V}
  (hC : IsCriticalClass F.meanMatrix C) {R₀ : V} (hR₀ : R₀ ∈ C)
  (hlt : ‖F.treeFunction z₀ R₀‖ < 1)
include hF hz hC hR₀ hlt

/-- In a system that finishes let `C` be a critical class and `‖z₀‖ ≤ 1`. If the tree function `y`
has `|y(z₀)| < 1` at one rule of `C`, then also at every rule of `C`. -/
theorem norm_treeFunction_lt_one_of_mem_class {R : V} (hR : R ∈ C) :
    ‖F.treeFunction z₀ R‖ < 1 := by
  obtain ⟨hfix, hle⟩ := treeFunction_eq_and_norm_le_one hF hz
  have hprob := isProbabilistic_of_leastSolution_eq_one F hF
  by_contra hcon
  have hcl : Matrix.ForwardClosed F.meanMatrix {T | 1 ≤ ‖F.treeFunction z₀ T‖} := by
    intro X hX T hXT
    by_contra hT
    refine absurd (show 1 ≤ ‖F.treeFunction z₀ X‖ from hX) (not_le.2 ?_)
    rw [hfix, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt
      (norm_evalComplex_lt_one_of_meanMatrix_pos hprob hle hXT (not_le.1 hT))
  obtain ⟨k, -, hk⟩ := hC.1.connected R hR R₀ hR₀
  exact absurd (hcl.mem_of_pow_pos F.meanMatrix_nonneg k (not_lt.1 hcon) hk) (not_le.2 hlt)

/-- **A strict entry in the class.** In a system that finishes let `C` be a critical class and
`‖z₀‖ ≤ 1`. If the tree function `y` has `|y(z₀)| < 1` at one rule of `C`, the Jacobian at the
moduli `|y(z₀)|` is strictly below the mean matrix at some entry inside `C`. -/
theorem exists_jacobian_lt_meanMatrix :
    ∃ R ∈ C, ∃ S ∈ C, F.jacobian (fun T => ‖F.treeFunction z₀ T‖) R S < F.meanMatrix R S := by
  classical
  obtain ⟨R, hR, k, hk, h2⟩ := exists_two_le_of_leastSolution_eq_one hF hC
  obtain ⟨S, hS, h⟩ := exists_jacobian_lt_jacobian_one (F := F)
    (a := fun T => ‖F.treeFunction z₀ T‖) (fun _ => norm_nonneg _)
    (treeFunction_eq_and_norm_le_one hF hz).2
    (fun T hT => norm_treeFunction_lt_one_of_mem_class hF hz hC hR₀ hlt hT) hk h2
  exact ⟨R, hR, S, hS, by rwa [jacobian_one] at h⟩

end MonotonePolySystem
