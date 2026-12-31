/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemSimpleCriticalTransfer
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw

/-!
# The size law on a reducible grammar with one critical class

Let `Q` be a proper law on a skeleton whose mean matrix `M` has spectral radius one and exactly
one critical class `C`, with a production of positive probability at a rule of `C` making at
least two references into `C`, and with two consecutive sizes of positive mass from some rule of
`C`. Let `u`, `v` be the Perron vectors of the class and `ũ`, `ṽ` its left and right entrance
vectors. Then every rule `R` in `C` or reaching `C` has
`Q_R(|τ| = n) ~ ṽ_R √(Σ ũ / (4π B_C)) n^{−3/2}`, `B_C = ½ u·𝔉″(𝟙)[v, v]`, and the mass of size
`n` from a rule that does not reach `C` decays geometrically.

## Main results

* `PricedGrammars.Skeleton.reducibleSizeLaw` — the two clauses above.
* `PricedGrammars.Skeleton.isSimpleCriticalPoint_entrance` — the offspring system at `(1, 𝟙)` with
  the entrance vectors and the rules that do not reach `C` is a simple critical point.
* `PricedGrammars.Skeleton.bordered_entrance` — the injectivity of the bordered map of the class.
* `MonotonePolySystem.det_one_sub_jacobianComplex_ne_zero_of_class` — the circle: for a
  probabilistic system with a class `C` carrying a positive left Perron vector, every block off `C`
  of radius below one, a branching monomial in `C` and two consecutive sizes at a rule of `C`,
  `1 − z₀ 𝔉′(y(z₀))` is invertible at every `z₀ ≠ 1` of the unit circle.
* `PricedGrammars.Skeleton.det_one_sub_jacobianComplex_ne_zero_of_aperiodic` — the circle on the
  grammar, from the lemma above and `spectralRadius_blockOn_lt_one_of_disjoint`.

## Modeling decisions

* The law is read through the offspring system `G.offspringSystem Q`, whose tree coefficients are
  the masses of the sizes (`strataSum_eq_ofReal_treeCoeff_offspringSystem`).
* The critical class, its Perron pair and its entrance vectors are those of the depth-tail files
  (`DepthTail.IsCriticalClass`, `DepthTail.IsClassPerronPair`, `DepthTail.IsEntranceLeft`,
  `DepthTail.IsEntranceRight`, `DepthTail.classConstant`); the vectors are hypotheses fixed by
  their defining properties, not formulas.
* Size-aperiodicity is asked at one rule of `C` ("some rule" of `C` suffices); rules above `C` may
  have any sizes.

## Scope

Several critical classes and a size-periodic class are not treated here. The size law with any
number of critical classes and any size periods is
`PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses`.
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **A strict Jacobian entry inside a class.** At `0 ≤ a ≤ 1` with `a < 1` on `C`, a monomial
of positive coefficient at `R` with at least two references into `C` gives an entry `(R, S)`,
`S ∈ C`, with `𝔉′(a) < 𝔉′(𝟙)`. -/
theorem exists_jacobian_lt_jacobian_one {a : V → ℝ} (ha0 : ∀ T, 0 ≤ a T) (ha1 : ∀ T, a T ≤ 1)
    {C : Set V} (haC : ∀ T ∈ C, a T < 1) {R : V} {k : F.Monomial R} (hk : 0 < F.coeff R k)
    (h2 : 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∃ S ∈ C, F.jacobian a R S < F.jacobian 1 R S := by
  classical
  set e := F.exponent R k
  obtain ⟨S, -, hS⟩ : ∃ S ∈ Finset.univ, 0 < (if S ∈ C then e S else 0) := by
    by_contra hcon
    push Not at hcon
    have : ∑ S, (if S ∈ C then e S else 0) = 0 :=
      Finset.sum_eq_zero fun S _ => Nat.le_zero.1 (hcon S (Finset.mem_univ S))
    omega
  have hSC : S ∈ C := by by_contra h; simp [h] at hS
  rw [if_pos hSC] at hS
  have hP1 : ∏ T ∈ Finset.univ.erase S, a T ^ e T ≤ 1 :=
    Finset.prod_le_one (fun T _ => pow_nonneg (ha0 T) _) fun T _ => pow_le_one₀ (ha0 T) (ha1 T)
  have hinner : a S ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, a T ^ e T < 1 := by
    by_cases he : 2 ≤ e S
    · exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (ha0 S) _)
        (pow_lt_one₀ (ha0 S) (haC S hSC) (by omega)) hP1
    · have he1 : e S = 1 := by omega
      rw [he1, Nat.sub_self, pow_zero, one_mul]
      obtain ⟨T, hT, hTS, heT⟩ : ∃ T ∈ C, T ≠ S ∧ e T ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hsum : ∑ X, (if X ∈ C then e X else 0) =
            ∑ X, (if X = S then 1 else 0) := Finset.sum_congr rfl fun X _ => by
          by_cases hX : X ∈ C
          · by_cases hXS : X = S
            · subst hXS; simp [hX, he1]
            · simp [hX, hXS, hcon X hX hXS]
          · have : X ≠ S := fun h => hX (h ▸ hSC)
            simp [hX, this]
        rw [hsum, Finset.sum_ite_eq' Finset.univ S, if_pos (Finset.mem_univ S)] at h2
        omega
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hTS, Finset.mem_univ T⟩)]
      exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (ha0 T) _)
        (pow_lt_one₀ (ha0 T) (haC T hT) heT)
        (Finset.prod_le_one (fun X _ => pow_nonneg (ha0 X) _)
          fun X _ => pow_le_one₀ (ha0 X) (ha1 X))
  refine ⟨S, hSC, ?_⟩
  rw [jacobian_apply, jacobian_apply]
  refine Finset.sum_lt_sum (fun k' _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (ha0 S) (ha1 S) _)
      (Finset.prod_le_prod (fun T _ => pow_nonneg (ha0 T) _)
        fun T _ => pow_le_pow_left₀ (ha0 T) (ha1 T) _)
      (Finset.prod_nonneg fun T _ => pow_nonneg (ha0 T) _) (pow_nonneg zero_le_one _))
      (Nat.cast_nonneg _)) (F.coeff_nonneg R k')
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right
      (Nat.cast_pos.2 hS) hinner) hk

omit [DecidableEq V] in
/-- If `‖y T‖ ≤ 1` for all `T`, `‖z‖ ≤ 1`, the coefficients of `R` sum to at most one and
`y R = z 𝔉_R(y)`, then `‖y R‖ < 1` as soon as `R` has a positive mean entry at a variable `S` with
`‖y S‖ < 1`. -/
theorem norm_lt_one_of_meanMatrix_pos {y : V → ℂ} (hy : ∀ T, ‖y T‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {R S : V} (hR : F.evalReal 1 R ≤ 1) (hyR : y R = z * F.evalComplex y R)
    (hRS : 0 < F.meanMatrix R S) (hS : ‖y S‖ < 1) : ‖y R‖ < 1 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ => (0 : ℝ)) (g := fun k => F.coeff R k * (F.exponent R k S : ℝ))
    (by simpa [meanMatrix] using hRS)
  have hck : 0 < F.coeff R k := lt_of_le_of_ne (F.coeff_nonneg R k) fun h => by
    rw [← h, zero_mul] at hk; exact lt_irrefl _ hk
  have heS : F.exponent R k S ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hk; exact lt_irrefl _ hk
  have hprod : ∀ k', ‖∏ T, y T ^ F.exponent R k' T‖ ≤ 1 := fun k' => by
    rw [norm_prod]
    exact Finset.prod_le_one (fun T _ => norm_nonneg _) fun T _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy T)
  have hprodk : ‖∏ T, y T ^ F.exponent R k T‖ < 1 := by
    classical
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ S), norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) hS heS)
      (Finset.prod_le_one (fun T _ => norm_nonneg _) fun T _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy T))
  have hsum1 : ∑ k', F.coeff R k' ≤ 1 := by
    simpa [evalReal] using hR
  have hev : ‖F.evalComplex y R‖ < 1 := by
    rw [evalComplex]
    refine ((norm_sum_le _ _).trans_lt ?_).trans_le hsum1
    refine Finset.sum_lt_sum (fun k' _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.coeff_nonneg R k')]
      exact mul_le_of_le_one_right (F.coeff_nonneg R k') (hprod k')
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.coeff_nonneg R k)]
      exact mul_lt_of_lt_one_right hck hprodk
  rw [hyR, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hev

open scoped Classical in
/-- **The circle at one critical class.** For a probabilistic system with a class `C` of the mean
matrix carrying a positive left Perron vector, every block of the mean matrix off `C` of spectral
radius below one, a branching monomial in `C` and two consecutive sizes at a rule of `C`,
`1 − z₀ 𝔉′(y(z₀))` is invertible at every `z₀ ≠ 1` of the unit circle. -/
theorem det_one_sub_jacobianComplex_ne_zero_of_class (hF : F.evalReal 1 = 1) {C : Set V}
    (hcl : Matrix.IsClass F.meanMatrix C) {u : V → ℝ} (hu : ∀ i ∈ C, 0 < u i)
    (huM : u ᵥ* Matrix.blockOn F.meanMatrix C = u)
    (hD : ∀ D : Set V, (∀ R ∈ D, R ∉ C) →
      spectralRadius ℂ ((Matrix.blockOn F.meanMatrix D).map Complex.ofReal) < 1)
    (hbr : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    (hap : ∃ R ∈ C, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1))
    {z₀ : ℂ} (hz : ‖z₀‖ = 1) (hz1 : z₀ ≠ 1) :
    (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0 := by
  classical
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  set y := F.treeFunction z₀ with hy
  have hτ1 : ∀ S, (0 : ℝ) ≤ (1 : V → ℝ) S := fun _ => zero_le_one
  have hsup1 : ∀ R, 1 * F.evalReal 1 R ≤ (1 : V → ℝ) R := fun R => by rw [hF]; simp
  obtain ⟨hyfix, hyle⟩ := treeFunction_eq_smul_evalComplex zero_le_one hτ1 hsup1 (z := z₀) hz.le
  have hyle1 : ∀ R, ‖y R‖ ≤ 1 := fun R => hyle R
  -- strictly inside at a rule of `C` with two consecutive sizes
  obtain ⟨R₀, hR₀C, n, hn, hn1⟩ := hap
  have hR₀ : ‖y R₀‖ < 1 := by
    have h := (Complex.norm_tsum_ofReal_mul_pow_lt (F.treeCoeff_nonneg R₀)
      (summable_treeCoeff_mul_pow zero_le_one hτ1 hsup1 R₀) hn hn1 (ρ := 1) hz
      (by simpa using hz1)).trans_le (tsum_treeCoeff_mul_pow_le zero_le_one hτ1 hsup1 R₀)
    simpa [hy, treeFunction] using h
  -- one step: a rule referencing a rule strictly inside is strictly inside
  have hstep : ∀ R S, 0 < M R S → ‖y S‖ < 1 → ‖y R‖ < 1 := fun R S hRS hS =>
    norm_lt_one_of_meanMatrix_pos hyle1 hz.le (by rw [hF]; simp)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hyfix R) hRS hS
  -- every rule of `C` is strictly inside
  have hyC : ∀ R ∈ C, ‖y R‖ < 1 := by
    intro R hR
    by_contra hcon
    push Not at hcon
    have hfc : Matrix.ForwardClosed M {X | 1 ≤ ‖y X‖} := fun X hX T hXT => by
      by_contra hT
      exact absurd hX (not_le.2 (hstep X T hXT (not_le.1 hT)))
    obtain ⟨k, -, hk⟩ := hcl.connected R hR R₀ hR₀C
    exact absurd (Matrix.ForwardClosed.mem_of_pow_pos hMnn hfc k hcon hk) (not_le.2 hR₀)
  -- an eigenvector of `B = z₀ 𝔉′(y)` at `1` and its modulus `p ≤ |B| p ≤ M p`
  set B := z₀ • F.jacobianComplex y with hB
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hBw : ∀ R, w R = (B *ᵥ w) R := fun R => by
    have := congrFun hw R
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hBle : ∀ R S, ‖B R S‖ ≤ F.jacobian (fun T => ‖y T‖) R S := fun R S => by
    rw [hB, Matrix.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
    exact F.norm_jacobianComplex_le y R S
  have hJM : ∀ R S, F.jacobian (fun T => ‖y T‖) R S ≤ M R S := fun R S => by
    rw [hMdef, ← jacobian_one]
    exact jacobian_le_jacobian (fun T => norm_nonneg _) hyle1 R S
  set p : V → ℝ := fun S => ‖w S‖ with hp
  have hp0 : ∀ S, 0 ≤ p S := fun S => norm_nonneg _
  have hpB : ∀ R, p R ≤ ∑ S, ‖B R S‖ * p S := fun R => by
    simp only [hp]
    rw [hBw R, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
    rw [norm_mul]
  have hBM : ∀ R S, ‖B R S‖ ≤ M R S := fun R S => (hBle R S).trans (hJM R S)
  have hpM : ∀ R, p R ≤ ∑ S, M R S * p S := fun R => (hpB R).trans
    (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hBM R S) (hp0 S))
  have hpeq : ∀ R ∈ C, p R = ∑ S, M R S * p S :=
    Matrix.eq_mulVec_of_le_mulVec_of_isClass hMnn hcl hu huM hD hp0 hpM
  -- the strict entry kills `p` at one rule of `C`
  obtain ⟨R₁, hR₁, k, hk, h2⟩ := hbr
  obtain ⟨S₁, hS₁, hlt⟩ := exists_jacobian_lt_jacobian_one (a := fun T => ‖y T‖)
    (fun T => norm_nonneg _) hyle1 hyC hk h2
  rw [jacobian_one] at hlt
  have hpS₁ : p S₁ = 0 := by
    have h1 : ∑ S, (M R₁ S - ‖B R₁ S‖) * p S = 0 := by
      have hsum : ∑ S, ‖B R₁ S‖ * p S ≤ ∑ S, M R₁ S * p S :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hBM R₁ S) (hp0 S)
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith [hpeq R₁ hR₁, hpB R₁]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun S _ =>
      mul_nonneg (sub_nonneg.2 (hBM R₁ S)) (hp0 S)).1 h1 S₁ (Finset.mem_univ S₁)
    exact (mul_eq_zero.1 hterm).resolve_left (sub_pos.2 ((hBle R₁ S₁).trans_lt hlt)).ne'
  have hp00 := Matrix.eq_zero_of_le_mulVec_of_isClass hMnn hcl hu huM hD hp0 hpM hS₁ hpS₁
  exact hw0 (funext fun S => norm_eq_zero.1 (congrFun hp00 S))

omit [DecidableEq V] in
/-- The Hessian at `𝟙` is the closed form `hessianOne`. -/
theorem hessian_one_eq (F : MonotonePolySystem V) (w : V → ℝ) :
    F.hessian 1 w = F.hessianOne w := by
  funext R
  simp [hessian, hessianOne]

omit [DecidableEq V] in
/-- `hessianOne` at a rule depends only on the entries of `w` the positive monomials mention. -/
theorem hessianOne_congr (F : MonotonePolySystem V) {w w' : V → ℝ}
    {R : V} (h : ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → w S = w' S) :
    F.hessianOne w R = F.hessianOne w' R := by
  unfold hessianOne
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have e : ∀ S, (F.exponent R k S : ℝ) * w S = (F.exponent R k S : ℝ) * w' S := fun S => by
      rcases Nat.eq_zero_or_pos (F.exponent R k S) with h1 | h1
      · simp [h1]
      · rw [h k h0 S h1]
    have e2 : ∀ S, (F.exponent R k S : ℝ) * w S ^ 2 = (F.exponent R k S : ℝ) * w' S ^ 2 :=
      fun S => by
        rcases Nat.eq_zero_or_pos (F.exponent R k S) with h1 | h1
        · simp [h1]
        · rw [h k h0 S h1]
    simp only [e, e2]

omit [DecidableEq V] in
/-- The value of a monomial system at a rule of a closed set depends only on the entries on it. -/
theorem evalReal_congr_of_closed {N : Set V}
    (hN : ∀ R ∈ N, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ N)
    {y y' : V → ℝ} (h : ∀ S ∈ N, y S = y' S) {R : V} (hR : R ∈ N) :
    F.evalReal y R = F.evalReal y' R := by
  unfold evalReal
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · congr 1
    refine Finset.prod_congr rfl fun S _ => ?_
    rcases Nat.eq_zero_or_pos (F.exponent R k S) with h1 | h1
    · simp [h1]
    · rw [h S (hN R hR k h0 S h1)]

/-- **A subcritical closed set has geometrically small size coefficients.** If `N` is closed
under the references of positive monomials, the system is probabilistic and the block of the mean
matrix on `N` has radius below one, then `[zⁿ] y_R ≤ K rⁿ` on `N` for some `r < 1`: a supersolution
`1 + t h` at `x = 1 + δ t > 1` on `N`. -/
theorem exists_geometric_treeCoeff_of_closed [Nonempty V] (hF : F.IsProbabilistic) {N : Set V}
    (hN : ∀ R ∈ N, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ N)
    (hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix N).map Complex.ofReal) < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ R ∈ N, ∀ n, F.treeCoeff R n ≤ K * r ^ n := by
  classical
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction
    (Matrix.blockOn_nonneg F.meanMatrix_nonneg N) hρ
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  set δ : ℝ := (1 - q) * h i0 / 2 with hδ
  have hδpos : 0 < δ := by
    have := hh i0
    have : 0 < 1 - q := by linarith
    positivity
  -- the derivative at `t = 0` of `g_R`
  have hderiv : ∀ R ∈ N, ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t : ℝ =>
      (1 + δ * t) * F.evalReal (1 + t • h) R - (1 + t * h R)) d 0 := by
    intro R hR
    have h1 := F.hasDerivAt_evalReal_add_smul 1 h R 0
    have h2 : HasDerivAt (fun t : ℝ => 1 + δ * t) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul δ).const_add 1
    have h3 : HasDerivAt (fun t : ℝ => 1 + t * h R) (h R) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h R)).const_add 1
    have h4 := (h2.mul h1).sub h3
    refine ⟨_, ?_, h4⟩
    have hz : (1 : V → ℝ) + (0 : ℝ) • h = 1 := by simp
    have hev : F.evalReal ((1 : V → ℝ) + (0 : ℝ) • h) R = 1 := by
      rw [hz]; exact congrFun hF R
    have hjac : (F.jacobian ((1 : V → ℝ) + (0 : ℝ) • h) *ᵥ h) R ≤ q * h R := by
      rw [hz, jacobian_one]
      refine le_trans (le_of_eq ?_) (hBh R)
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ N
      · rw [Matrix.blockOn_of_mem hR hS]
      · have : F.meanMatrix R S = 0 := by
          rw [← jacobian_one]; exact jacobian_eq_zero_of_closed hN 1 hR hS
        rw [Matrix.blockOn_of_notMem_right hS, this]
    have := hi0 R (Finset.mem_univ R)
    simp only [add_zero, one_mul, mul_zero, hev]
    nlinarith
  -- a small `t > 0` with `x F(τ) ≤ τ` on `N`
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ ∀ R ∈ N,
      (1 + δ * t) * F.evalReal (1 + t • h) R - (1 + t * h R) < 0 := by
    refine (eventually_mem_nhdsWithin).mono (fun t ht => ht) |>.and
      (Filter.eventually_all.2 fun R => ?_)
    by_cases hR : R ∈ N
    · obtain ⟨d, hd, hdv⟩ := hderiv R hR
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hdv).eventually (gt_mem_nhds hd)
      have hsl' := Filter.Eventually.filter_mono (nhdsWithin_mono (0 : ℝ)
        (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt ht : t ≠ 0))) hsl
      filter_upwards [hsl', eventually_mem_nhdsWithin] with t ht ht0
      intro _
      have ht0' : 0 < t := ht0
      have hev0 : F.evalReal (1 + (0 : ℝ) • h) R = 1 := by
        rw [show (1 : V → ℝ) + (0 : ℝ) • h = 1 by simp]; exact congrFun hF R
      simp only [smul_eq_mul, zero_add, mul_zero, add_zero, zero_mul, hev0, one_mul] at ht
      by_contra hcon
      have h0 : 0 ≤ (1 + δ * t) * F.evalReal (1 + t • h) R - (1 + t * h R) := not_lt.1 hcon
      have : 0 ≤ t⁻¹ * ((1 + δ * t) * F.evalReal (1 + t • h) R - (1 + t * h R) - (1 - 1)) := by
        rw [sub_self, sub_zero]; exact mul_nonneg (inv_nonneg.2 ht0'.le) h0
      linarith
    · exact Filter.Eventually.of_forall fun t hR' => absurd hR' hR
  obtain ⟨t, ht0, htR⟩ := hev.exists
  set x : ℝ := 1 + δ * t with hx
  set τ : V → ℝ := 1 + t • h with hτdef
  have hx1 : 1 < x := by have := mul_pos hδpos ht0; linarith
  have hx0 : 0 ≤ x := by linarith
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => by
    simp only [hτdef, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    have := mul_pos ht0 (hh S); linarith
  have hsup : ∀ R ∈ N, x * F.evalReal τ R ≤ τ R := fun R hR => by
    have := htR R hR
    have e : τ R = 1 + t * h R := by simp [hτdef]
    rw [e]; linarith
  have hit : ∀ j : ℕ, (∀ R, 0 ≤ (F.treeIterate j R).eval x) ∧
      ∀ R ∈ N, (F.treeIterate j R).eval x ≤ τ R := by
    intro j
    induction j with
    | zero => exact ⟨fun R => by simp, fun R _ => by simpa using hτ0 R⟩
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun R => ?_, fun R hR => ?_⟩
      · rw [F.eval_treeIterate_succ]; exact mul_nonneg hx0 (F.evalReal_nonneg ih1 R)
      · rw [F.eval_treeIterate_succ]
        set y' : V → ℝ := fun S => if S ∈ N then (F.treeIterate j S).eval x else τ S with hy'
        have e := F.evalReal_congr_of_closed hN (y := fun S => (F.treeIterate j S).eval x)
          (y' := y') (fun S hS => by simp [hy', hS]) hR
        rw [e]
        have hy0 : ∀ S, 0 ≤ y' S := fun S => by
          by_cases hS : S ∈ N <;> simp [hy', hS, ih1 S, hτ0 S]
        have hyle : ∀ S, y' S ≤ τ S := fun S => by
          by_cases hS : S ∈ N
          · simp only [hy', if_pos hS]; exact ih2 S hS
          · simp [hy', hS]
        exact (mul_le_mul_of_nonneg_left (F.evalReal_le_evalReal hy0 hyle R) hx0).trans
          (hsup R hR)
  refine ⟨x⁻¹, inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hx1, ∑ S, τ S, fun R hR n => ?_⟩
  have h1 : F.treeCoeff R n * x ^ n ≤ τ R :=
    calc F.treeCoeff R n * x ^ n
        ≤ ∑ m ∈ Finset.range (n + 1), F.treeCoeff R m * x ^ m :=
          Finset.single_le_sum (f := fun m => F.treeCoeff R m * x ^ m)
            (fun m _ => mul_nonneg (F.treeCoeff_nonneg R m) (pow_nonneg hx0 m))
            (Finset.mem_range.2 (Nat.lt_succ_self n))
      _ ≤ (F.treeIterate (n + 1) R).eval x := F.sum_range_treeCoeff_mul_pow_le hx0 (n + 1) R
      _ ≤ τ R := (hit (n + 1)).2 R hR
  have hxn : 0 < x ^ n := pow_pos (by linarith) n
  have h2 : F.treeCoeff R n ≤ τ R * (x⁻¹) ^ n := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hxn]; exact h1
  have h3 : τ R ≤ ∑ S, τ S :=
    Finset.single_le_sum (f := τ) (fun S _ => hτ0 S) (Finset.mem_univ R)
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (inv_nonneg.2 hx0) n))

end MonotonePolySystem

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

theorem spectralRadius_eq_zero_of_isEmpty [IsEmpty V] (A : Matrix V V ℂ) :
    spectralRadius ℂ A = 0 := by
  simp [spectralRadius, spectrum.of_subsingleton]

omit [DecidableEq V] in
theorem meanMatrix_nonneg_of_isProperLaw (hQ : G.IsProperLaw Q) : ∀ i j, 0 ≤ G.meanMatrix Q i j :=
  (G.offspringSystem Q hQ.1).meanMatrix_nonneg

theorem nonempty_of_radius_eq_one
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [spectralRadius_eq_zero_of_isEmpty] at hrad
  exact zero_ne_one hrad

/-- The rules that do not reach the set `C` under the matrix `M`. -/
def notReach (M : Matrix V V ℝ) (C : Set V) : Set V :=
  {R | ∀ c ∈ C, ¬ Matrix.Reachable M R c}

/-- The block of the rules that do not reach the only critical class has radius below one. Here `Q`
is proper and the mean matrix of `Q` has spectral radius one. -/
theorem spectralRadius_notReach_lt_one (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) :
    spectralRadius ℂ ((Matrix.blockOn ((1 : ℝ) • (G.offspringSystem Q hQ.1).jacobian 1)
      (notReach (G.meanMatrix Q) C)).map Complex.ofReal) < 1 := by
  have hA : (1 : ℝ) • (G.offspringSystem Q hQ.1).jacobian 1 = G.meanMatrix Q := by
    rw [one_smul, MonotonePolySystem.jacobian_one]; rfl
  rw [hA]
  have := nonempty_of_radius_eq_one hrad
  refine spectralRadius_blockOn_notReach_lt_one (meanMatrix_nonneg_of_isProperLaw hQ) hrad.le
    fun C' hC' c hc hcN => ?_
  exact hcN c (hone C' hC' ▸ hc) (hC'.1.connected c hc c hc)

/-- The rules that do not reach `C` reference, by productions of positive probability, only such
rules. Here `Q` is proper. -/
theorem notReach_closed (hQ : G.IsProperLaw Q) {C : Set V} :
    ∀ R ∈ notReach (G.meanMatrix Q) C, ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff R k →
      ∀ S, 0 < (G.offspringSystem Q hQ.1).exponent R k S → S ∈ notReach (G.meanMatrix Q) C := by
  intro R hR k hk S hS c hc hSc
  have hRS : 0 < G.meanMatrix Q R S :=
    ((G.offspringSystem Q hQ.1).meanMatrix_pos_iff R S).2 ⟨k, hk, hS⟩
  exact hR c hc ((Matrix.reachable_of_apply_pos hRS).trans (meanMatrix_nonneg_of_isProperLaw hQ)
    hSc)

/-- The right entrance vector is positive at every rule that reaches the class. Here `Q` is proper
and `(u, v)` is a Perron pair of the class. -/
theorem entranceRight_pos (hQ : G.IsProperLaw Q) {C : Set V}
    {u v vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) :
    ∀ R ∉ notReach (G.meanMatrix Q) C, 0 < vt R := by
  intro R hR
  simp only [notReach, Set.mem_ofPred_eq, not_forall, not_not] at hR
  obtain ⟨c, hc, k, hk, hp⟩ := hR
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hvc : 0 < vt c := by rw [hvt.2.2.1 c hc]; exact (huv.1 c hc).2
  exact pos_of_reachable (meanMatrix_nonneg_of_isProperLaw hQ) hvt.1 hvt.2.1 hvc k' R hp

/-- **Off the critical class every block is subcritical.** With exactly one critical class `C` and
`ρ(M_Q) = 1`, the block of the mean matrix on any set of rules disjoint from `C` has spectral radius
below one. Here `Q` is proper. -/
theorem spectralRadius_blockOn_lt_one_of_disjoint (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) {D : Set V}
    (hD : ∀ R ∈ D, R ∉ C) :
    spectralRadius ℂ ((Matrix.blockOn (G.meanMatrix Q) D).map Complex.ofReal) < 1 := by
  have := nonempty_of_radius_eq_one hrad
  exact spectralRadius_blockOn_notReach_lt_one (meanMatrix_nonneg_of_isProperLaw hQ) hrad.le
    fun C' hC' c hc hcD => hD c hcD (hone C' hC' ▸ hc)

/-- **`ũ·ṽ` is not zero**: `ũ` and `ṽ` are the left and right entrance vectors of a critical class
with Perron pair `(u, v)`. Here `Q` is proper. -/
theorem dotProduct_entrance_ne_zero (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) : ut ⬝ᵥ vt ≠ 0 := by
  have h : ut ⬝ᵥ vt = u ⬝ᵥ v := by
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : R ∈ C
    · rw [hut.2.2.1 R hR, hvt.2.2.1 R hR]
    · rw [(huv.2.1 R hR).1, zero_mul]
      by_contra hne
      have h1 : ut R ≠ 0 := left_ne_zero_of_mul hne
      have h2 : vt R ≠ 0 := right_ne_zero_of_mul hne
      have hu' : ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) c R := by
        by_contra hh
        push Not at hh
        exact h1 (hut.2.2.2 R hh)
      have hv' : ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c := by
        by_contra hh
        push Not at hh
        exact h2 (hvt.2.2.2 R hh)
      exact hR (hC.1.maximal R hv' hu')
  rw [h, huv.2.2.2.2]
  exact one_ne_zero

/-- The bordered map of the entrance vectors is injective: `1` is a simple eigenvalue. From `w = M w
− (ũ·w) ṽ`, applying `ũ` gives `ũ·w = 0` (as `ũ M = ũ`, `ũ·ṽ ≠ 0`), so `M w = w`; then `w − a ṽ`
with `a = w_c / ṽ_c` at a rule `c` of `C` is fixed by `M` and vanishes at `c`, hence is zero; and `0
= ũ·w = a (ũ·ṽ)` gives `a = 0`. Here `Q` is proper, its mean matrix has spectral radius one, `C` is
its only critical class, `(u, v)` is the Perron pair of `C`, and `ũ` and `ṽ` are the entrance
vectors. -/
theorem bordered_entrance (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) (w : V → ℂ)
    (hw : w - ((1 : ℝ) • (G.offspringSystem Q hQ.1).jacobian 1).map Complex.ofReal *ᵥ w +
      ((fun S => (ut S : ℂ)) ⬝ᵥ w) • (fun S => (vt S : ℂ)) = 0) : w = 0 := by
  have hA : (1 : ℝ) • (G.offspringSystem Q hQ.1).jacobian 1 = G.meanMatrix Q := by
    rw [one_smul, MonotonePolySystem.jacobian_one]; rfl
  rw [hA] at hw
  have hMnn := meanMatrix_nonneg_of_isProperLaw hQ
  set M := G.meanMatrix Q with hMdef
  set utc : V → ℂ := fun S => (ut S : ℂ) with hutc
  set vtc : V → ℂ := fun S => (vt S : ℂ) with hvtc
  have hutM : utc ᵥ* M.map Complex.ofReal = utc := funext fun S => by
    have h := congrArg Complex.ofReal (congrFun hut.2.1 S)
    simp only [Matrix.vecMul, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] at h
    exact h
  have hMvt : M.map Complex.ofReal *ᵥ vtc = vtc := funext fun S => by
    have h := congrArg Complex.ofReal (congrFun hvt.2.1 S)
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] at h
    exact h
  have hne : utc ⬝ᵥ vtc ≠ 0 := by
    have h : utc ⬝ᵥ vtc = ((ut ⬝ᵥ vt : ℝ) : ℂ) := by simp [dotProduct, hutc, hvtc]
    rw [h]
    exact_mod_cast dotProduct_entrance_ne_zero hQ hC huv hut hvt
  -- `ũ·w = 0`, so `M w = w`
  have hs : utc ⬝ᵥ w = 0 := by
    have h := congrArg (utc ⬝ᵥ ·) hw
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec, hutM,
      dotProduct_zero, smul_eq_mul, sub_self, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right hne
  have hwM : M.map Complex.ofReal *ᵥ w = w := by
    rw [hs, zero_smul, add_zero, sub_eq_zero] at hw
    exact hw.symm
  -- `w − a ṽ` is fixed by `M` and vanishes at a rule of `C`
  obtain ⟨c, hc⟩ := hC.1.nonempty
  have hvc : (vt c : ℂ) ≠ 0 := by
    rw [hvt.2.2.1 c hc]; exact_mod_cast (huv.1 c hc).2.ne'
  set a : ℂ := w c / vt c with ha
  set y : V → ℂ := w - a • vtc with hy
  have hyM : M.map Complex.ofReal *ᵥ y = y := by
    rw [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hwM, hMvt]
  have hyc : y c = 0 := by
    simp only [hy, ha, hvtc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hvc, sub_self]
  have hpM : ∀ R, ‖y R‖ ≤ ∑ S, M R S * ‖y S‖ := fun R => by
    have h := congrFun hyM R
    rw [← h]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
    change ‖(M R S : ℂ) * y S‖ = M R S * ‖y S‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hMnn R S)]
  have hp0 := Matrix.eq_zero_of_le_mulVec_of_isClass hMnn hC.1 (fun i hi => (huv.1 i hi).1)
    huv.2.2.1
    (fun D hD => spectralRadius_blockOn_lt_one_of_disjoint hQ hrad hone hD)
    (p := fun S => ‖y S‖) (fun S => norm_nonneg _) hpM hc (by simp only [hyc, norm_zero])
  have hwa : w = a • vtc := by
    have hy0 : y = 0 := funext fun S => norm_eq_zero.1 (congrFun hp0 S)
    rw [hy, sub_eq_zero] at hy0
    exact hy0
  -- `0 = ũ·w = a (ũ·ṽ)`
  have ha0 : a = 0 := by
    rw [hwa, dotProduct_smul, smul_eq_mul] at hs
    exact (mul_eq_zero.1 hs).resolve_right hne
  rw [hwa, ha0, zero_smul]

/-- The second-order term of the entrance vectors is the class constant: `ũ·𝔉″(𝟙)[ṽ, ṽ] = 2 B_C`.
Here `Q` is proper, `𝔉` is its offspring system, `C` is a critical class of its mean matrix,
`(u, v)` is a Perron pair of `C` and `ũ`, `ṽ` are the left and right entrance vectors. -/
theorem hessian_entrance (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) :
    ut ⬝ᵥ (G.offspringSystem Q hQ.1).hessian 1 vt =
      2 * classConstant (G.offspringSystem Q hQ.1) u v := by
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hMnn := meanMatrix_nonneg_of_isProperLaw hQ
  have hagree : ∀ R, (∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) c R) → ∀ k, 0 < F.coeff R k →
      ∀ S, 0 < F.exponent R k S → vt S = v S ∧ (R ∉ C → v S = 0) := by
    intro R ⟨c, hc, hcR⟩ k hk S hS
    have hRS : Matrix.Reachable (G.meanMatrix Q) R S :=
      Matrix.reachable_of_apply_pos ((F.meanMatrix_pos_iff R S).2 ⟨k, hk, hS⟩)
    have hcS := hcR.trans hMnn hRS
    by_cases hSC : S ∈ C
    · refine ⟨hvt.2.2.1 S hSC, fun hRC => (hRC (hC.1.maximal R ⟨S, hSC, hRS⟩ ⟨c, hc, hcR⟩)).elim⟩
    · have h0 : vt S = 0 := hvt.2.2.2 S fun c' hc' hSc' =>
        hSC (hC.1.maximal S ⟨c', hc', hSc'⟩ ⟨c, hc, hcS⟩)
      have h1 : v S = 0 := (huv.2.1 S hSC).2
      exact ⟨h0.trans h1.symm, fun _ => h1⟩
  have key : ∀ R, ut R * F.hessianOne vt R = u R * F.hessianOne v R := by
    intro R
    by_cases hR : R ∈ C
    · rw [hut.2.2.1 R hR]
      congr 1
      exact F.hessianOne_congr fun k hk S hS =>
        (hagree R ⟨R, hR, hC.1.connected R hR R hR⟩ k hk S hS).1
    · rw [(huv.2.1 R hR).1, zero_mul]
      by_cases hc : ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) c R
      · have : F.hessianOne vt R = F.hessianOne 0 R := F.hessianOne_congr fun k hk S hS => by
          obtain ⟨h1, h2⟩ := hagree R hc k hk S hS
          rw [h1, h2 hR]; rfl
        rw [this]
        simp [MonotonePolySystem.hessianOne]
      · push Not at hc
        rw [hut.2.2.2 R hc, zero_mul]
  have hdot : ut ⬝ᵥ F.hessianOne vt = u ⬝ᵥ F.hessianOne v :=
    Finset.sum_congr rfl fun R _ => key R
  rw [F.hessian_one_eq, hdot]
  unfold classConstant
  ring

open scoped Classical in
/-- **The circle.** With one critical class, size-aperiodic at a rule of the class and branching
inside it, `1 − z 𝔉′(y(z))` is invertible at every point `z ≠ 1` of the unit circle. Here `Q` is
proper and its mean matrix has spectral radius one. -/
theorem det_one_sub_jacobianComplex_ne_zero_of_aperiodic (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C)
    (hbr : ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (hap : ∃ R ∈ C, ∃ n, n ∈ G.sizeSupport Q R ∧ n + 1 ∈ G.sizeSupport Q R) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → (1 - z₀ • (G.offspringSystem Q hQ.1).jacobianComplex
      ((G.offspringSystem Q hQ.1).treeFunction z₀)).det ≠ 0 := by
  intro z₀ hz hz1
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨u, r, hr, hu, hu0, huM⟩ := Matrix.exists_class_left_eigenvector hMnn hC.1
  have hne : Nonempty V := let ⟨c, _⟩ := hC.1.nonempty; ⟨c⟩
  have hr1 : r = 1 := by
    have h := Matrix.spectralRadius_blockOn_class hMnn hC.1.nonempty hr hu hu0 huM
    have h2 : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix C).map Complex.ofReal) = 1 := hC.2
    rw [h2] at h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_one] at this
    exact this.symm
  rw [hr1, one_smul] at huM
  obtain ⟨R, hR, p, hp, h2⟩ := hbr
  obtain ⟨R', hR', n, hn, hn1⟩ := hap
  exact MonotonePolySystem.det_one_sub_jacobianComplex_ne_zero_of_class
    (isProbabilistic_offspringSystem hQ) hC.1 hu huM
    (fun D hD => spectralRadius_blockOn_lt_one_of_disjoint hQ hrad hone hD) ⟨R, hR, p, hp, h2⟩
    ⟨R', hR', n, (mem_sizeSupport_iff_treeCoeff_pos hQ).1 hn,
      (mem_sizeSupport_iff_treeCoeff_pos hQ).1 hn1⟩ hz hz1

/-- **Below the class.** The mass of size `n` from a rule that does not reach `C` decays
geometrically. Here `Q` is proper with a mean matrix of radius one, and no class other than `C` is
critical. -/
theorem exists_geometric_bound_notReach (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) :
    ∀ R ∈ notReach (G.meanMatrix Q) C, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ K : ℝ, ∀ n,
      (G.strataSum Q R n 1).toReal ≤ K * r ^ n := by
  have := nonempty_of_radius_eq_one hrad
  have hsub := spectralRadius_notReach_lt_one hQ hrad hone
  rw [one_smul, MonotonePolySystem.jacobian_one] at hsub
  obtain ⟨r, hr0, hr1, K, hK⟩ := MonotonePolySystem.exists_geometric_treeCoeff_of_closed
    (isProbabilistic_offspringSystem hQ) (notReach_closed hQ) hsub
  refine fun R hR => ⟨r, hr0.le, hr1, K, fun n => ?_⟩
  rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ.1,
    ENNReal.toReal_ofReal ((G.offspringSystem Q hQ.1).treeCoeff_nonneg R n)]
  exact hK R hR n

omit [DecidableEq V] in
open scoped Classical in
/-- The class constant `B_C` is positive when a production of positive probability at a rule of `C`
makes at least two references into `C`. Here `Q` is proper and `B_C` is read at a Perron pair
`(u, v)` of `C`. -/
theorem classConstant_pos (hQ : G.IsProperLaw Q) {C : Set V}
    (hbr : ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0) {u v : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v) :
    0 < classConstant (G.offspringSystem Q hQ.1) u v := by
  obtain ⟨hpos, hzero, -, -, -⟩ := huv
  obtain ⟨R, k, hk, h2⟩ := exists_two_le_restrict (G.offspringSystem Q hQ.1) C hbr
  have hu : ∀ R : C, 0 < u R := fun R => (hpos R R.2).1
  have hv : ∀ R : C, 0 < v R := fun R => (hpos R R.2).2
  have h : 0 < (fun R : C => u R) ⬝ᵥ
      (restrictSystem (G.offspringSystem Q hQ.1) C).hessianOne (fun R : C => v R) :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hu S).le
      ((restrictSystem (G.offspringSystem Q hQ.1) C).hessianOne_nonneg (fun T => (hv T).le) S))
      ⟨R, Finset.mem_univ R, mul_pos (hu R)
        ((restrictSystem (G.offspringSystem Q hQ.1) C).hessianOne_pos hv hk h2)⟩
  rw [dot_hessianOne_restrict (G.offspringSystem Q hQ.1) C (fun i hi => (hzero i hi).1)
    (fun i hi => (hzero i hi).2)] at h
  unfold classConstant
  positivity

open scoped Classical in
/-- **The entrance data form a simple critical point** of the offspring system at `(1, 𝟙)`. Here `Q`
is proper and its mean matrix has spectral radius one. `C` is the only critical class and has a
production of positive probability with at least two references into `C`, `(u, v)` is its Perron
pair, and `ũ` and `ṽ` are the entrance vectors. -/
theorem isSimpleCriticalPoint_entrance (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C)
    (hbr : ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) :
    (G.offspringSystem Q hQ.1).IsSimpleCriticalPoint 1 1 (notReach (G.meanMatrix Q) C) ut vt := by
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hA : (1 : ℝ) • F.jacobian 1 = G.meanMatrix Q := by
    rw [one_smul, F.jacobian_one]; rfl
  have hBpos : 0 < classConstant F u v := classConstant_pos hQ hbr huv
  refine ⟨one_pos, fun _ => one_pos, fun R => by rw [one_mul, hF], by rw [hA, hrad],
    notReach_closed hQ, spectralRadius_notReach_lt_one hQ hrad hone, fun S hS => hvt.2.2.2 S hS,
    fun S hS => entranceRight_pos hQ huv hvt S hS, by rw [hA]; exact hut.2.1,
    by rw [hA]; exact hvt.2.1, bordered_entrance hQ hrad hC hone huv hut hvt, ?_, ?_,
    dotProduct_entrance_ne_zero hQ hC huv hut hvt⟩
  · rw [hessian_entrance hQ hC huv hut hvt]; positivity
  · rw [hF]
    obtain ⟨c, hc⟩ := hC.1.nonempty
    refine Finset.sum_pos' (fun R _ => by simpa using hut.1 R) ⟨c, Finset.mem_univ _, ?_⟩
    simpa [hut.2.2.1 c hc] using (huv.1 c hc).1

open scoped Classical in
/-- **The size law on a reducible grammar with one critical class.** At a proper law whose mean
matrix has spectral radius one and exactly one critical class `C`, branching inside `C` and with two
consecutive sizes of positive mass from some rule of `C`, with `u`, `v` the Perron vectors of the
class, `B_C` its class constant (`classConstant`) and `ũ`, `ṽ` its entrance vectors: every rule in
or above `C` has `Q_R(|τ| = n) ~ ṽ_R √(Σ ũ / (4π B_C)) n^{−3/2}`, and from every rule that does not
reach `C` the mass of size `n` is at most `K rⁿ` for some `r < 1`. -/
theorem reducibleSizeLaw (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C)
    (hbr : ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (hap : ∃ R ∈ C, ∃ n, n ∈ G.sizeSupport Q R ∧ n + 1 ∈ G.sizeSupport Q R)
    {u v ut vt : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) :
    (∀ R, (R ∈ C ∨ ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) →
      IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
        (fun n : ℕ => vt R * √((∑ T, ut T) /
          (4 * Real.pi * classConstant (G.offspringSystem Q hQ.1) u v)) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)))) ∧
    ∀ R, (∀ c ∈ C, ¬ Matrix.Reachable (G.meanMatrix Q) R c) →
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ K : ℝ, ∀ n, (G.strataSum Q R n 1).toReal ≤ K * r ^ n := by
  refine ⟨fun R hR => ?_, fun R hR => exists_geometric_bound_notReach hQ hrad hone R hR⟩
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hP := isSimpleCriticalPoint_entrance hQ hrad hC hone hbr huv hut hvt
  have hRN : R ∉ notReach (G.meanMatrix Q) C := by
    rcases hR with hR | ⟨c, hc, hRc⟩
    · exact fun h => h R hR (hC.1.connected R hR R hR)
    · exact fun h => h c hc hRc
  have hcirc := det_one_sub_jacobianComplex_ne_zero_of_aperiodic hQ hrad hC hone hbr hap
  have h := MonotonePolySystem.isEquivalent_treeCoeff_of_bordered hP
    (fun z₀ hz₀ hne => hcirc z₀ (by simpa using hz₀) (by simpa using hne)) hRN
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hE : ut ⬝ᵥ F.evalReal 1 = ∑ T, ut T := by simp [hF, dotProduct]
  rw [hE, hessian_entrance hQ hC huv hut hvt] at h
  refine h.congr_left (.of_forall fun n => ?_) |>.congr_right (.of_forall fun n => ?_)
  · rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ.1,
      ENNReal.toReal_ofReal (F.treeCoeff_nonneg R n)]
  · simp only [inv_one, one_pow, mul_one]
    congr 3
    ring

end Skeleton

end PricedGrammars
