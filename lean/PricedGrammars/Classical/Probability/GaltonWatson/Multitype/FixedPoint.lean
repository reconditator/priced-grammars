/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The fixed points of a multitype offspring generating function

Let `μ R` be the offspring law of type `R` of a multitype Galton–Watson process with a finite
set `V` of types, `genFun μ` its offspring generating function on the cube `[0, 1]^V`, `M` its
real mean matrix and `q = extinctionVector μ` the least fixed point of `genFun μ` in the cube.
This module proves the two facts on the fixed points behind the identification of the event
`{W > 0}` with survival in the theorems of Harris and of Kesten–Stigum, for an irreducible mean
matrix of spectral radius above one: the only fixed points in the cube are `q` and `𝟙`, and
`q < 1` at every type. It also defines the Jacobian of `genFun μ` on the cube as a matrix of
integrals and proves the two tangent bounds that express the convexity of `genFun μ` along
nonnegative directions.

## Main definitions

* `MultitypeGaltonWatson.jacobian` — the matrix of term-by-term partial derivatives of
  `genFun μ` at `s`, `(R, S) ↦ ∫ x, x S · s S ^ (x S − 1) · ∏_{T ≠ S} s T ^ x T ∂μ R`.

## Main results

Every result on `μ` takes `μ R` a probability measure for every type `R`, and all but
`MultitypeGaltonWatson.extinctionVector_le_of_genFun_le` take a real mean matrix `M`
(`MultitypeGaltonWatson.HasMeanMatrix μ M`).

* `MultitypeGaltonWatson.eq_extinctionVector_of_genFun_eq` — `M` irreducible, spectral radius
  of `M` above one: a fixed point `s` of `genFun μ` in the cube with `s R < 1` at some type is
  `extinctionVector μ`, which may vanish at some types or at all of them.
* `MultitypeGaltonWatson.extinctionVector_lt_one` — `M` irreducible with spectral radius above
  one: `extinctionVector μ R < 1` at every type `R`;
  `MultitypeGaltonWatson.extinctionVector_lt_one_of_lt_mulVec` — the same from any positive
  vector `v` with `v < M *ᵥ v` coordinatewise, without irreducibility.
* `MultitypeGaltonWatson.lt_one_of_genFun_eq` — `M` irreducible: a fixed point in the cube
  below one at one type is below one at every type.
* `MultitypeGaltonWatson.extinctionVector_le_of_genFun_le` — the extinction vector lies below
  every supersolution `genFun μ t ≤ t` of the cube (no mean hypothesis).
* `MultitypeGaltonWatson.tendsto_one_sub_genFun_one_sub_smul_div` — for `v ≥ 0`,
  `(1 − genFun μ (𝟙 − ε • v) R) / ε → (M *ᵥ v) R` as `ε → 0⁺`.
* `MultitypeGaltonWatson.genFun_add_jacobian_mulVec_le`,
  `MultitypeGaltonWatson.genFun_sub_genFun_le_jacobian_mulVec` — the tangent bounds: for
  `t ≤ s ≤ y` in the cube, `genFun μ s + jacobian μ s *ᵥ (y − s) ≤ genFun μ y` and
  `genFun μ s − genFun μ t ≤ jacobian μ s *ᵥ (s − t)`.
* `MultitypeGaltonWatson.jacobian_one`, `MultitypeGaltonWatson.jacobian_mem_Icc`,
  `MultitypeGaltonWatson.jacobian_pos_iff`, `MultitypeGaltonWatson.isIrreducible_jacobian` —
  `jacobian μ 𝟙 = M`; on the cube `0 ≤ jacobian μ s ≤ M` entrywise; at a point with positive
  coordinates it has the positive pattern of `M`, hence is irreducible when `M` is.
* `MonotonePolySystem.eq_extinctionProb_of_evalReal_eq`, `MonotonePolySystem.extinctionProb_lt_one`
  — for a probabilistic monotone polynomial system with an irreducible mean matrix of spectral
  radius above one: a fixed point of `F.evalReal` in the cube below one at some type is
  `F.extinctionProb`, and `F.extinctionProb R < 1` at every type.
* The inequalities on products of powers used here (`Finset.prod_pow_add_sum_le`,
  `Finset.prod_pow_sub_prod_pow_le_sum`, `Finset.prod_pow_segment_one_le`,
  `Finset.prod_pow_segment_one_lt`) are proved in
  `PricedGrammars/Classical/Order/MonomialBounds.lean`.

## Modeling decisions

* The setting and the orientation are those of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/GenFun.lean`: `M R S` is the mean
  number of children of type `S` of a type-`R` individual, and the Jacobian acts on column vectors,
  `J *ᵥ h`.
* "Spectral radius above one" is `1 < spectralRadius ℂ (M.map Complex.ofReal)`, the form of
  `MonotonePolySystem.spectralRadius_jacobian_extinctionProb_lt_one`; `Matrix.exists_perron_pair`
  turns it into a positive right eigenvector with eigenvalue above one.
* `jacobian μ s` is defined at every real `s` as a Bochner integral; the statements about it are
  made on the cube, where its integrand is bounded by `x S` and so integrable under a real mean
  matrix. It is not proved here to be the derivative of `genFun μ`: what is used is the pair of
  tangent bounds, proved pointwise for each offspring vector and integrated.
* The fixed-point theorem is proved by convexity along the segment from `q` to `𝟙`, not through the
  Jacobian. A fixed point `s` other than the two is met by a point `y = (1 − t) q + t 𝟙`,
  `0 < t < 1`, with `s ≤ y` and equality at some type; the equality passes to the children, hence to
  every type, and leaves no offspring vector with two children, against a spectral radius above one.
  No positivity of `q` is read: a type whose line never dies out is allowed.

## Scope

* Reducible mean matrices are not covered by the fixed-point theorem nor by
  `extinctionVector_lt_one`; `extinctionVector_lt_one_of_lt_mulVec` needs a positive vector
  strictly increased by `M`.
* The Jacobian is studied on the cube only, under a finite mean; differentiability of
  `genFun μ` is not stated.
* No process is constructed; the readings of `extinctionVector μ` as extinction probabilities
  and of the theorems as survival statements are not stated here.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, chapter II.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, chapter V.3, Thm. 2.

## Tags

multitype Galton–Watson process, branching process, probability generating function,
extinction probability, fixed point, Jacobian, convexity
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Set Topology
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} {μ : V → Measure (V → ℕ)} {M : Matrix V V ℝ}

/-- Under a real mean matrix, a positive entry `M R S` is carried by an offspring vector of
positive mass with a child of type `S`. -/
theorem HasMeanMatrix.exists_ne_zero_of_pos [Finite V] (hM : HasMeanMatrix μ M) {R S : V}
    (h : 0 < M R S) : ∃ x, μ R {x} ≠ 0 ∧ x S ≠ 0 := by
  have h1 : ∫⁻ x, (x S : ℝ≥0∞) ∂μ R ≠ 0 := by
    rw [hM.lintegral_eq]; exact (ENNReal.ofReal_pos.2 h).ne'
  rw [lintegral_countable'] at h1
  obtain ⟨x, hx⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h1)
  exact ⟨x, right_ne_zero_of_mul hx, by exact_mod_cast left_ne_zero_of_mul hx⟩

variable [Fintype V] [∀ R, IsProbabilityMeasure (μ R)]

/-! ### Supersolutions and the extinction vector -/

/-- **The extinction vector lies below every supersolution** in the cube, for offspring laws that
are probability measures: `genFun μ t ≤ t` with `t ∈ [0, 1]^V` gives `extinctionVector μ ≤ t`. -/
theorem extinctionVector_le_of_genFun_le {t : V → ℝ} (ht : t ∈ Icc (0 : V → ℝ) 1)
    (h : genFun μ t ≤ t) : extinctionVector μ ≤ t := by
  have hn : ∀ n, (genFun μ)^[n] 0 ≤ t := fun n ↦ by
    induction n with
    | zero => exact ht.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (genFun_le_genFun (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one) n) ht
        ih).trans h
  exact ciSup_le hn

/-- **Irreducibility spreads a coordinate below one**: a fixed point `s` of `genFun μ` in the
cube that is below one at one type is below one at every type, when the real mean matrix is
irreducible. -/
theorem lt_one_of_genFun_eq (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) {s : V → ℝ}
    (hs : s ∈ Icc (0 : V → ℝ) 1) (hfix : genFun μ s = s) {R₀ : V} (hR₀ : s R₀ < 1) (R : V) :
    s R < 1 := by
  classical
  have hclosed : Matrix.ForwardClosed M {R | s R = 1} := by
    intro R hR S hRS
    obtain ⟨x, hx, hxS⟩ := hM.exists_ne_zero_of_pos hRS
    have hint : ∫ y, ∏ T, s T ^ y T ∂μ R = ∫ _, (1 : ℝ) ∂μ R := by
      rw [integral_const, probReal_univ, one_smul]
      exact (congrFun hfix R).trans hR
    have hae := (integral_eq_iff_of_ae_le (integrable_prod_pow hs R) (integrable_const 1)
      (ae_of_all _ fun y ↦ (prod_pow_mem_Icc hs y).2)).1 hint
    have hx1 : ∏ T, s T ^ x T = 1 := ae_iff_of_countable.1 hae x hx
    refine le_antisymm (hs.2 S) ?_
    calc 1 = ∏ T, s T ^ x T := hx1.symm
      _ ≤ s S ^ x S := by
        rw [← mul_prod_erase univ _ (mem_univ S)]
        exact mul_le_of_le_one_right (pow_nonneg (hs.1 S) _)
          (prod_le_one (fun T _ ↦ pow_nonneg (hs.1 T) _) fun T _ ↦ pow_le_one₀ (hs.1 T) (hs.2 T))
      _ ≤ s S := pow_le_of_le_one (hs.1 S) (hs.2 S) hxS
  refine lt_of_le_of_ne (hs.2 R) fun hR ↦ ?_
  obtain ⟨k, hk⟩ := hirr.exists_pow_pos R R₀
  exact hR₀.ne (Matrix.ForwardClosed.mem_of_pow_pos hirr.nonneg hclosed k hR hk)

/-! ### The Jacobian on the cube -/

section Jacobian

variable [DecidableEq V]

variable (μ) in
/-- The **Jacobian** of the offspring generating function at `s`: the `(R, S)` entry is
`∫ x, x S · s S ^ (x S − 1) · ∏_{T ≠ S} s T ^ x T ∂μ R`, the term-by-term partial derivative
of `genFun μ · R` in the variable `S`. On the cube it is finite under a real mean matrix and
bounded by it; at `s = 𝟙` it is the mean matrix. JUNK VALUE: `0` at an entry whose integrand is not
integrable. -/
def jacobian (s : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S ↦ ∫ x, (x S : ℝ) * (s S ^ (x S - 1) * ∏ T ∈ univ.erase S, s T ^ x T) ∂μ R

omit [∀ R, IsProbabilityMeasure (μ R)] in
theorem jacobian_apply (s : V → ℝ) (R S : V) :
    jacobian μ s R S =
      ∫ x, (x S : ℝ) * (s S ^ (x S - 1) * ∏ T ∈ univ.erase S, s T ^ x T) ∂μ R := rfl

theorem pow_mul_prod_erase_mem_Icc {s : V → ℝ}
    (hs : s ∈ Icc (0 : V → ℝ) 1) (x : V → ℕ) (S : V) :
    s S ^ (x S - 1) * ∏ T ∈ univ.erase S, s T ^ x T ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (pow_nonneg (hs.1 S) _) (prod_nonneg fun T _ ↦ pow_nonneg (hs.1 T) _),
    mul_le_one₀ (pow_le_one₀ (hs.1 S) (hs.2 S)) (prod_nonneg fun T _ ↦ pow_nonneg (hs.1 T) _)
      (prod_le_one (fun T _ ↦ pow_nonneg (hs.1 T) _) fun T _ ↦ pow_le_one₀ (hs.1 T) (hs.2 T))⟩

omit [∀ R, IsProbabilityMeasure (μ R)] in
theorem integrable_jacobian (hM : HasMeanMatrix μ M) {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1)
    (R S : V) :
    Integrable (fun x : V → ℕ ↦
      (x S : ℝ) * (s S ^ (x S - 1) * ∏ T ∈ univ.erase S, s T ^ x T)) (μ R) :=
  (hM.integrable_natCast R S).mono' (Measurable.of_discrete).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      have h := pow_mul_prod_erase_mem_Icc hs x S
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h.2)

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The Jacobian at `𝟙` is the mean matrix.** -/
theorem jacobian_one (hM : HasMeanMatrix μ M) : jacobian μ 1 = M := by
  ext R S
  simp [jacobian_apply, hM.integral_eq]

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- On the cube the Jacobian lies between `0` and the mean matrix. -/
theorem jacobian_mem_Icc (hM : HasMeanMatrix μ M) {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1)
    (R S : V) : jacobian μ s R S ∈ Icc 0 (M R S) := by
  refine ⟨integral_nonneg fun x ↦ mul_nonneg (Nat.cast_nonneg _)
    (pow_mul_prod_erase_mem_Icc hs x S).1, ?_⟩
  rw [jacobian_apply, ← hM.integral_eq]
  exact integral_mono (integrable_jacobian hM hs R S) (hM.integrable_natCast R S) fun x ↦
    mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_mul_prod_erase_mem_Icc hs x S).2

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- At a point of the cube with positive coordinates the Jacobian has the positive pattern of
the mean matrix. -/
theorem jacobian_pos_iff (hM : HasMeanMatrix μ M) {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1)
    (hs0 : ∀ S, 0 < s S) (R S : V) : 0 < jacobian μ s R S ↔ 0 < M R S := by
  refine ⟨fun h ↦ h.trans_le (jacobian_mem_Icc hM hs R S).2, fun h ↦ ?_⟩
  obtain ⟨x, hx, hxS⟩ := hM.exists_ne_zero_of_pos h
  rw [jacobian_apply, integral_pos_iff_support_of_nonneg (fun y ↦ mul_nonneg (Nat.cast_nonneg _)
    (pow_mul_prod_erase_mem_Icc hs y S).1) (integrable_jacobian hM hs R S)]
  refine (pos_iff_ne_zero.2 hx).trans_le (measure_mono (singleton_subset_iff.2 ?_))
  exact (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hxS)) (mul_pos (pow_pos (hs0 S) _)
    (prod_pos fun T _ ↦ pow_pos (hs0 T) _))).ne'

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **At a positive point of the cube the Jacobian of a law with an irreducible real mean matrix is
irreducible.** -/
theorem isIrreducible_jacobian (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) {s : V → ℝ}
    (hs : s ∈ Icc (0 : V → ℝ) 1) (hs0 : ∀ S, 0 < s S) : (jacobian μ s).IsIrreducible := by
  have hQ : Matrix.toQuiver (jacobian μ s) = Matrix.toQuiver M := by
    unfold Matrix.toQuiver
    congr 1
    funext i j
    rw [propext (jacobian_pos_iff hM hs hs0 i j)]
  refine ⟨fun R S ↦ (jacobian_mem_Icc hM hs R S).1, ?_⟩
  rw [hQ]
  exact hirr.connected

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The Jacobian applied to a vector `h`, as one integral. Here `s` lies in the cube and the
offspring laws have a real mean matrix. -/
theorem jacobian_mulVec_apply (hM : HasMeanMatrix μ M) {s : V → ℝ}
    (hs : s ∈ Icc (0 : V → ℝ) 1) (h : V → ℝ) (R : V) :
    (jacobian μ s *ᵥ h) R = ∫ x, ∑ S, (x S : ℝ) *
      (s S ^ (x S - 1) * ∏ T ∈ univ.erase S, s T ^ x T) * h S ∂μ R := by
  rw [integral_finsetSum _ fun S _ ↦ (integrable_jacobian hM hs R S).mul_const _]
  simp only [Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun S _ ↦ by rw [integral_mul_const, jacobian_apply]

/-- **The tangent bound at a point of the cube along a nonnegative direction**: for `s ≤ y` in the
cube, `genFun μ s + jacobian μ s *ᵥ (y − s) ≤ genFun μ y`. Here the offspring laws have a real mean
matrix. -/
theorem genFun_add_jacobian_mulVec_le (hM : HasMeanMatrix μ M) {s y : V → ℝ}
    (hs : s ∈ Icc (0 : V → ℝ) 1) (hy : y ∈ Icc (0 : V → ℝ) 1) (hsy : s ≤ y) :
    genFun μ s + jacobian μ s *ᵥ (y - s) ≤ genFun μ y := fun R ↦ by
  rw [Pi.add_apply, jacobian_mulVec_apply hM hs, genFun, genFun,
    ← integral_add (integrable_prod_pow hs R) (integrable_finsetSum _ fun S _ ↦
      (integrable_jacobian hM hs R S).mul_const _)]
  exact integral_mono ((integrable_prod_pow hs R).add (integrable_finsetSum _ fun S _ ↦
      (integrable_jacobian hM hs R S).mul_const _)) (integrable_prod_pow hy R) fun x ↦
    prod_pow_add_sum_le univ x (fun T _ _ ↦ hs.1 T) fun T _ _ ↦ hsy T

/-- **The tangent bound at the upper point**: for `t ≤ s` in the cube,
`genFun μ s − genFun μ t ≤ jacobian μ s *ᵥ (s − t)`. Here the offspring laws have a real mean
matrix. -/
theorem genFun_sub_genFun_le_jacobian_mulVec (hM : HasMeanMatrix μ M) {s t : V → ℝ}
    (ht : t ∈ Icc (0 : V → ℝ) 1) (hs : s ∈ Icc (0 : V → ℝ) 1) (hts : t ≤ s) :
    genFun μ s - genFun μ t ≤ jacobian μ s *ᵥ (s - t) := fun R ↦ by
  rw [Pi.sub_apply, jacobian_mulVec_apply hM hs, genFun, genFun,
    ← integral_sub (integrable_prod_pow hs R) (integrable_prod_pow ht R)]
  exact integral_mono ((integrable_prod_pow hs R).sub (integrable_prod_pow ht R))
    (integrable_finsetSum _ fun S _ ↦ (integrable_jacobian hM hs R S).mul_const _) fun x ↦
    prod_pow_sub_prod_pow_le_sum univ x (fun T _ ↦ ht.1 T) fun T _ ↦ hts T

end Jacobian

/-! ### The fixed points in the cube -/

/-- **The fixed points of a supercritical irreducible offspring generating function**: under a
real mean matrix `M` that is irreducible with spectral radius above one, a fixed point of
`genFun μ` in the cube that is below one at some type is the extinction vector. Since a point of
the cube that is nowhere below one is `𝟙`, the fixed points of `genFun μ` in `[0, 1]^V` are then
exactly `extinctionVector μ` and `𝟙` (`genFun_extinctionVector`, `genFun_one`). The extinction
vector may vanish at some types or at all of them. By convexity along the segment from the
extinction vector `q` to `𝟙`: at the type where `(s − q) / (1 − q)` is largest every offspring
vector has at most one child, and so has every type after it. -/
theorem eq_extinctionVector_of_genFun_eq [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) (hρ : 1 < spectralRadius ℂ (M.map Complex.ofReal))
    {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) (hfix : genFun μ s = s) (hlt : ∃ R, s R < 1) :
    s = extinctionVector μ := by
  obtain ⟨R₀, hR₀⟩ := hlt
  have : Nonempty V := ⟨R₀⟩
  set q := extinctionVector μ with hqdef
  have hq : q ∈ Icc (0 : V → ℝ) 1 := extinctionVector_mem_Icc
  have hqs : q ≤ s := isLeast_extinctionVector.2 ⟨hs, hfix⟩
  have hs1 : ∀ R, s R < 1 := lt_one_of_genFun_eq hM hirr hs hfix hR₀
  have hq1 : ∀ R, q R < 1 := fun R ↦ (hqs R).trans_lt (hs1 R)
  by_contra hne
  obtain ⟨R₁, hR₁⟩ : ∃ R, q R < s R := by
    by_contra h
    push Not at h
    exact hne (le_antisymm h hqs)
  -- the point `y` of the segment from `q` to `𝟙` that lies above `s` and meets it at a type `T`
  obtain ⟨T, hT⟩ := Finite.exists_max fun R ↦ (s R - q R) / (1 - q R)
  set t := (s T - q T) / (1 - q T) with ht
  have ht0 : 0 < t := (div_pos (sub_pos.2 hR₁) (sub_pos.2 (hq1 R₁))).trans_le (hT R₁)
  have ht1 : t < 1 := (div_lt_one (sub_pos.2 (hq1 T))).2 (by linarith [hs1 T])
  set y : V → ℝ := fun R ↦ (1 - t) * q R + t with hy
  have hsy : ∀ R, s R ≤ y R := fun R ↦ by
    have h := (div_le_iff₀ (sub_pos.2 (hq1 R))).1 (hT R)
    simp only [hy]
    linarith
  have hyT : s T = y T := by
    have h : t * (1 - q T) = s T - q T := div_mul_cancel₀ _ (sub_pos.2 (hq1 T)).ne'
    simp only [hy]
    linarith
  have hy0 : ∀ R, 0 < y R := fun R ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 ht1).le (hq.1 R)) ht0
  have hle : ∀ x : V → ℕ, ∏ S, s S ^ x S ≤ ∏ S, y S ^ x S := fun x ↦
    prod_le_prod (fun S _ ↦ pow_nonneg (hs.1 S) _) fun S _ ↦ pow_le_pow_left₀ (hs.1 S) (hsy S) _
  -- where `s` meets `y`, every offspring vector gives equality in both bounds
  have hae : ∀ R, s R = y R → ∀ x, μ R {x} ≠ 0 →
      ∏ S, s S ^ x S = (1 - t) * ∏ S, q S ^ x S + t := by
    intro R hR
    have hint : ∫ x, ∏ S, s S ^ x S ∂μ R = ∫ x, ((1 - t) * ∏ S, q S ^ x S + t) ∂μ R := by
      rw [integral_add ((integrable_prod_pow hq R).const_mul _) (integrable_const t),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change genFun μ s R = (1 - t) * genFun μ q R + t
      rw [hfix, genFun_extinctionVector]
      exact hR
    exact ae_iff_of_countable.1 ((integral_eq_iff_of_ae_le (integrable_prod_pow hs R)
      (((integrable_prod_pow hq R).const_mul _).add (integrable_const t))
      (ae_of_all _ fun x ↦ (hle x).trans
        (prod_pow_segment_one_le x hq.1 (fun S ↦ hq.2 S) ht0.le ht1.le))).1 hint)
  -- so the types where they meet are closed under the children, hence all types
  have hclosed : M.ForwardClosed {R | s R = y R} := by
    intro R hR S hRS
    obtain ⟨x, hx, hxS⟩ := hM.exists_ne_zero_of_pos hRS
    by_contra hS
    have hlt : s S < y S := lt_of_le_of_ne (hsy S) hS
    have h := hae R hR x hx
    have h2 := prod_pow_segment_one_le x hq.1 (fun S ↦ hq.2 S) ht0.le ht1.le
    refine (h.trans_ge h2).not_gt ?_
    rw [← mul_prod_erase univ _ (mem_univ S), ← mul_prod_erase univ _ (mem_univ S)]
    exact (mul_le_mul_of_nonneg_left (prod_le_prod (fun U _ ↦ pow_nonneg (hs.1 U) _)
      fun U _ ↦ pow_le_pow_left₀ (hs.1 U) (hsy U) _) (pow_nonneg (hs.1 S) _)).trans_lt
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt (hs.1 S) hxS)
          (prod_pos fun U _ ↦ pow_pos (hy0 U) _))
  have hall : ∀ R, s R = y R := fun R ↦ by
    obtain ⟨k, hk⟩ := hirr.exists_pow_pos T R
    exact Matrix.ForwardClosed.mem_of_pow_pos hirr.nonneg hclosed k hyT hk
  -- hence no offspring vector of positive mass has two children or more
  have hdeg : ∀ R x, μ R {x} ≠ 0 → ∑ S, x S ≤ 1 := by
    intro R x hx
    by_contra h2
    exact ((hle x).trans_lt (prod_pow_segment_one_lt x hq.1 hq1 ht0 ht1 (by omega))).ne
      (hae R (hall R) x hx)
  -- so every row of the mean matrix sums to at most one, against `ρ(M) > 1`
  have hrow : ∀ R, (M *ᵥ fun _ ↦ (1 : ℝ)) R ≤ 1 * 1 := fun R ↦ by
    have hsum : (M *ᵥ fun _ ↦ (1 : ℝ)) R = ∫ x, ∑ S, (x S : ℝ) ∂μ R := by
      rw [integral_finsetSum _ fun S _ ↦ hM.integrable_natCast R S]
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact sum_congr rfl fun S _ ↦ (hM.integral_eq R S).symm
    rw [hsum, one_mul]
    calc ∫ x, ∑ S, (x S : ℝ) ∂μ R ≤ ∫ _, (1 : ℝ) ∂μ R :=
          integral_mono_ae (integrable_finsetSum _ fun S _ ↦ hM.integrable_natCast R S)
            (integrable_const 1) (ae_iff_of_countable.2 fun x hx ↦ by
              have h := hdeg R x hx
              dsimp only
              exact_mod_cast h)
      _ = 1 := by simp
  have h := Matrix.spectralRadius_le_of_mulVec_le hirr.nonneg (fun _ ↦ one_pos) zero_le_one hrow
  rw [ENNReal.ofReal_one] at h
  exact absurd hρ (not_lt.2 h)

/-! ### The extinction vector is below one -/

/-- **The slope of the generating function at `𝟙` along a nonnegative direction**: under a real
mean matrix `M` and for `v ≥ 0`, `(1 − genFun μ (𝟙 − ε • v) R) / ε → (M *ᵥ v) R` as `ε → 0⁺`,
by dominated convergence. -/
theorem tendsto_one_sub_genFun_one_sub_smul_div (hM : HasMeanMatrix μ M) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) (R : V) :
    Tendsto (fun ε : ℝ ↦ (1 - genFun μ (1 - ε • v) R) / ε) (𝓝[>] 0) (𝓝 ((M *ᵥ v) R)) := by
  set f : (V → ℕ) → ℝ := fun x ↦ ∑ S, (x S : ℝ) * v S
  have hfint : Integrable f (μ R) :=
    integrable_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _
  have hfM : ∫ x, f x ∂μ R = (M *ᵥ v) R := by
    rw [integral_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _]
    simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun S _ ↦ by rw [integral_mul_const, hM.integral_eq]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ S, ε * v S ≤ 1 := by
    refine (eventually_mem_nhdsWithin).and ?_
    rw [eventually_all]
    intro S
    have h : Tendsto (fun ε : ℝ ↦ ε * v S) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε * v S) (𝓝 0) (𝓝 (0 * v S)) :=
        tendsto_id.mul tendsto_const_nhds
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact h.eventually (eventually_le_nhds one_pos)
  have hq0 : ∀ ε, 0 < ε → (∀ S, ε * v S ≤ 1) → ∀ S, 0 ≤ 1 - ε * v S := fun ε _ h S ↦
    sub_nonneg.2 (h S)
  have hq1 : ∀ ε, 0 < ε → ∀ S, 1 - ε * v S ≤ 1 := fun ε hε S ↦
    sub_le_self _ (mul_nonneg hε.le (hv S))
  set F : ℝ → (V → ℕ) → ℝ := fun ε x ↦ (1 - ∏ S, (1 - ε * v S) ^ x S) / ε
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x, F ε x ∂μ R = (1 - genFun μ (1 - ε • v) R) / ε := by
    filter_upwards [hsmall] with ε ⟨hε, h⟩
    have hmem : (1 - ε • v) ∈ Icc (0 : V → ℝ) 1 :=
      ⟨fun S ↦ by simpa using hq0 ε hε h S, fun S ↦ by simpa using hq1 ε hε S⟩
    rw [integral_div, integral_sub (integrable_const 1) (by
      simpa using integrable_prod_pow hmem R)]
    simp [genFun]
  -- pointwise: `f x − ε (f x)² / 2 ≤ F ε x ≤ f x`
  have hupper : ∀ ε, 0 < ε → (∀ S, ε * v S ≤ 1) → ∀ x, F ε x ≤ f x := fun ε hε h x ↦ by
    rw [div_le_iff₀ hε]
    have h1 := one_sub_sum_mul_le_prod_pow (hq0 ε hε h) (hq1 ε hε) x
    have h2 : ∑ S, (x S : ℝ) * (1 - (1 - ε * v S)) = f x * ε := by
      rw [sum_mul]; exact sum_congr rfl fun S _ ↦ by ring
    linarith
  have hlower : ∀ ε, 0 < ε → (∀ S, ε * v S ≤ 1) → ∀ x,
      f x - ε * f x ^ 2 / 2 ≤ F ε x := fun ε hε h x ↦ by
    rw [le_div_iff₀ hε]
    have h1 := prod_pow_one_sub_le hv x hε.le h
    nlinarith
  have hnonneg : ∀ ε, 0 < ε → (∀ S, ε * v S ≤ 1) → ∀ x, 0 ≤ F ε x := fun ε hε h x ↦
    div_nonneg (sub_nonneg.2 (prod_le_one (fun S _ ↦ pow_nonneg (hq0 ε hε h S) _)
      fun S _ ↦ pow_le_one₀ (hq0 ε hε h S) (hq1 ε hε S))) hε.le
  refine Tendsto.congr' heq ?_
  rw [← hfM]
  refine tendsto_integral_filter_of_dominated_convergence f
    (Eventually.of_forall fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable) ?_ hfint
    (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [hsmall] with ε ⟨hε, h⟩
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg ε hε h x)]
      exact hupper ε hε h x
  · have hlim : Tendsto (fun ε : ℝ ↦ f x - ε * f x ^ 2 / 2) (𝓝[>] 0) (𝓝 (f x)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ f x - ε * f x ^ 2 / 2) (𝓝 0)
          (𝓝 (f x - 0 * f x ^ 2 / 2)) :=
        tendsto_const_nhds.sub ((tendsto_id.mul tendsto_const_nhds).div_const _)
      rw [zero_mul, zero_div, sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [hsmall] with ε ⟨hε, h⟩ using hlower ε hε h x
    · filter_upwards [hsmall] with ε ⟨hε, h⟩ using hupper ε hε h x

/-- **Survival from every type**: if a positive vector `v` satisfies `v < M *ᵥ v` coordinatewise
for the real mean matrix `M`, the extinction vector is below one at every type; `𝟙 − ε • v` is
a supersolution in the cube for small `ε > 0`. -/
theorem extinctionVector_lt_one_of_lt_mulVec (hM : HasMeanMatrix μ M) {v : V → ℝ}
    (hv : ∀ R, 0 < v R) (hMv : ∀ R, v R < (M *ᵥ v) R) (R : V) : extinctionVector μ R < 1 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < ε ∧ ∀ S, ε * v S ≤ 1) ∧
      ∀ S, v S < (1 - genFun μ (1 - ε • v) S) / ε := by
    refine Eventually.and ((eventually_mem_nhdsWithin).and ?_) ?_
    · rw [eventually_all]
      intro S
      have h : Tendsto (fun ε : ℝ ↦ ε * v S) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun ε : ℝ ↦ ε * v S) (𝓝 0) (𝓝 (0 * v S)) :=
          tendsto_id.mul tendsto_const_nhds
        rw [zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact h.eventually (eventually_le_nhds one_pos)
    · rw [eventually_all]
      exact fun S ↦ (tendsto_one_sub_genFun_one_sub_smul_div hM (fun T ↦ (hv T).le)
        S).eventually (eventually_gt_nhds (hMv S))
  obtain ⟨ε, ⟨hε, h1⟩, h2⟩ := hev.exists
  have hmem : (1 - ε • v) ∈ Icc (0 : V → ℝ) 1 :=
    ⟨fun S ↦ by simpa using h1 S, fun S ↦ by simpa using mul_nonneg hε.le (hv S).le⟩
  have hsuper : genFun μ (1 - ε • v) ≤ 1 - ε • v := fun S ↦ by
    have h := h2 S
    rw [lt_div_iff₀ hε] at h
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  calc extinctionVector μ R ≤ (1 - ε • v) R := extinctionVector_le_of_genFun_le hmem hsuper R
    _ < 1 := by simpa using mul_pos hε (hv R)

/-- **Survival from every type for a supercritical irreducible law**: under a real mean matrix
that is irreducible with spectral radius above one, the extinction vector is below one at every
type. -/
theorem extinctionVector_lt_one [DecidableEq V] (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible)
    (hρ : 1 < spectralRadius ℂ (M.map Complex.ofReal)) (R : V) : extinctionVector μ R < 1 := by
  have : Nonempty V := ⟨R⟩
  obtain ⟨-, z, r, -, hz, -, -, hMz, -, hspec⟩ := Matrix.exists_perron_pair hirr
  rw [hspec, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hρ
  refine extinctionVector_lt_one_of_lt_mulVec hM hz (fun S ↦ ?_) R
  rw [hMz]
  exact lt_mul_of_one_lt_left (hz S) hρ

end MultitypeGaltonWatson

/-! ### Monotone polynomial systems -/

namespace MonotonePolySystem

open MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)

/-- **The fixed points of a supercritical irreducible probabilistic polynomial system**: when
`F` is probabilistic with an irreducible mean matrix of spectral radius above one, a fixed point
of `F.evalReal` in the cube that is below one at some type is `F.extinctionProb`. -/
theorem eq_extinctionProb_of_evalReal_eq (hF : F.IsProbabilistic)
    (hirr : F.meanMatrix.IsIrreducible)
    (hρ : 1 < spectralRadius ℂ (F.meanMatrix.map Complex.ofReal))
    {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1)
    (hfix : F.evalReal s = s) (hlt : ∃ R, s R < 1) : s = F.extinctionProb := by
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  rw [← extinctionVector_offspringMeasure]
  refine eq_extinctionVector_of_genFun_eq F.hasMeanMatrix_offspringMeasure hirr hρ hs ?_ hlt
  rwa [genFun_offspringMeasure]

/-- **Survival from every type for a supercritical irreducible probabilistic polynomial
system**: the extinction vector `F.extinctionProb` is below one at every type. -/
theorem extinctionProb_lt_one (hF : F.IsProbabilistic) (hirr : F.meanMatrix.IsIrreducible)
    (hρ : 1 < spectralRadius ℂ (F.meanMatrix.map Complex.ofReal)) (R : V) :
    F.extinctionProb R < 1 := by
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  rw [← extinctionVector_offspringMeasure]
  exact extinctionVector_lt_one F.hasMeanMatrix_offspringMeasure hirr hρ R

end MonotonePolySystem
