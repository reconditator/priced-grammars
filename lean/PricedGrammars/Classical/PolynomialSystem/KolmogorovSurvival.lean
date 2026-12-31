/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# Kolmogorov's estimate for a critical irreducible multitype process

Let `𝔉` be a probabilistic monotone polynomial system on a finite set `V` of types (the offspring
generating function of a multitype Galton–Watson process with finitely many offspring vectors)
whose mean matrix `M = 𝔉′(𝟙)` is irreducible and critical, with strictly positive left and right
fixed vectors `u ᵥ* M = u`, `M *ᵥ v = v` normalised by `u ⬝ᵥ v = 1`, and with a monomial of degree
at least two. The survival probabilities `𝟙 − 𝔉^n(0)` (from each type) then decay like `v / (n B)`,
`B = ½ Σ_R u_R 𝔉″_R(𝟙)[v, v] > 0` (Joffe and Spitzer).

## Main definitions

* `MonotonePolySystem.hessianOne` — the second derivative at `𝟙` as a quadratic form,
  `𝔉″_R(𝟙)[w, w]`, in closed form.

## Main results

* `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal` — **Kolmogorov's estimate,
  multitype**: for a probabilistic system with irreducible mean matrix `M`, strictly positive
  `u ᵥ* M = u`, `M *ᵥ v = v`, `u ⬝ᵥ v = 1`, and a monomial of degree `≥ 2` with positive
  coefficient, `n • (𝟙 − 𝔉^n(0)) → (u ⬝ᵥ 𝔉″(𝟙)[v, v] / 2)⁻¹ • v`.
* `MonotonePolySystem.abs_one_sub_evalReal_one_sub_sub_le` — **the second-order expansion at
  `𝟙`** of a probabilistic system on `[0, 1]^V`:
  `|𝟙 − 𝔉(𝟙 − y) − M y + ½ 𝔉″(𝟙)[y, y]|_R ≤ (Σ_k coeff R k (Σ_S a_S) ^ 3) (Σ_S y_S) ^ 3`.
* `MonotonePolySystem.exists_abs_one_sub_evalReal_sub_mulVec_le` — the same expansion with
  constants uniform over `[0, 1]^V`, with the bounds on its second-order term.
* `MonotonePolySystem.leastSolution_eq_one_of_isIrreducible` — a probabilistic system with
  irreducible mean matrix of spectral radius `≤ 1` and a monomial of degree `≥ 2` with positive
  coefficient has least solution `𝟙` (no final component).
* `MonotonePolySystem.one_sub_iterate_evalReal_ne_zero` — for a probabilistic system with an
  irreducible mean matrix, `𝟙 − 𝔉^n(0) ≠ 0` for every `n`.
* `MonotonePolySystem.hessianOne_pos` — `𝔉″_R(𝟙)[w, w] > 0` at a positive `w` when `𝔉_R` has a
  monomial of degree `≥ 2` with positive coefficient; hence `B > 0`.
* `Finset.abs_prod_one_sub_sub_le`, `Finset.abs_prod_pow_one_sub_sub_le` — the third-order
  Bonferroni bound `|Π (1 − aᵢ) − (1 − s + (s ^ 2 − Σ aᵢ ^ 2) / 2)| ≤ s ^ 3`, `s = Σ aᵢ`, for
  `aᵢ ∈ [0, 1]`, and its height-product form.
* `Real.tendsto_natCast_mul_of_tendsto_sub_div_sq` — a positive sequence `aₙ → 0` with
  `(aₙ − aₙ₊₁) / aₙ ^ 2 → B ≠ 0` has `n aₙ → B⁻¹`.

## Modeling decisions

* The survival probability from type `R` after `n` generations is `1 − 𝔉^n(0)_R`, the real
  iteration from zero (`MonotonePolySystem.iterate_eq_ofReal`); no random process is built.
* Criticality is carried by the fixed vectors: an irreducible `M` with a strictly positive left
  fixed vector has spectral radius `1` (`Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq`),
  and conversely an irreducible `M` of spectral radius `1` has strictly positive left and right
  Perron vectors at `1`. The vectors are hypotheses because the limit is stated through them.
* Normalisation: only `u ⬝ᵥ v = 1` is assumed. The limit `v / B` does not change under
  `u ↦ c u`, `v ↦ v / c`, so the further normalisation `Σ_R u_R = 1` of the literature is not
  needed.
* `𝔉″(𝟙)[w, w]` is written out as the closed form `Σ_k coeff R k ((Σ_S a_S w_S) ^ 2 −
  Σ_S a_S w_S ^ 2)` of the second partial derivatives of the monomials at `𝟙`, as the Jacobian
  `MonotonePolySystem.jacobian` is written out as the formula of the first ones; it is not
  identified here with an iterated `fderiv`.
* Nonlinearity is the hypothesis "some monomial of degree at least two has a positive
  coefficient". It gives both `B > 0` (`MonotonePolySystem.hessianOne_pos`) and the absence of a
  final component, hence `𝔉^n(0) → 𝟙`.
* The proof is the classical one: the exact second-order expansion with a cubic remainder; the
  Perron projection `aₙ = u ⬝ᵥ (𝟙 − 𝔉^n(0))`, whose decrements are `½ u ⬝ᵥ 𝔉″(𝟙)[yₙ, yₙ]` up to a
  cubic error since `u ᵥ* M = u`; the direction `yₙ / Σ yₙ → v / Σ v` from the residual form of
  the Perron direction lemma (`Matrix.IsIrreducible.tendsto_inv_sum_smul_of_residual`), the
  residual `yₙ − M yₙ` being quadratic; then the reciprocal telescope and Cesàro averaging.

## Scope

* Irreducible mean matrices only; the reducible (decomposable) critical case, where the
  survival probabilities may decay at other polynomial rates, is not treated.
* Finitely many offspring vectors per type (a polynomial system); offspring laws of infinite
  support with finite second moments are not covered.
* A linear system (every monomial of degree at most one) is excluded by hypothesis: there
  `B = 0`, and for `𝔉(Y) = Y` the survival probabilities stay at `1`.
* Only the first-order asymptotic of the survival probabilities is stated here, with no rate of
  convergence; the Yaglom limit law of the population given survival is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomLimit.lean`.
* The subcritical and supercritical cases are not treated here: the subcritical survival law is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/SubcriticalSurvival.lean`, and the
  supercritical martingale limit in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean`,
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigum.lean` and
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigumConverse.lean`.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), Thm. 3.1.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

multitype Galton–Watson process, critical branching, survival probability, Kolmogorov's
estimate, Perron vector
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Finset

/-- **Third-order Bonferroni bound.** For a family in `[0, 1]`, with `s = Σ aᵢ` and
`q = Σ aᵢ ^ 2`, `|Π (1 − aᵢ) − (1 − s + (s ^ 2 − q) / 2)| ≤ s ^ 3`. -/
theorem abs_prod_one_sub_sub_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    |∏ i ∈ s, (1 - a i) -
        (1 - ∑ i ∈ s, a i + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2)| ≤
      (∑ i ∈ s, a i) ^ 3 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
      have hz0 : 0 ≤ a x := ha0 x (Finset.mem_cons_self x s)
      have hz1 : a x ≤ 1 := ha1 x (Finset.mem_cons_self x s)
      have ih' := ih (fun i hi => ha0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_cons_of_mem hi))
      have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_cons_of_mem hi)
      have hQ0 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hQ : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => ha0 i (Finset.mem_cons_of_mem hi)
      rw [Finset.sum_cons, Finset.sum_cons, Finset.prod_cons]
      set P := ∏ i ∈ s, (1 - a i)
      set S := ∑ i ∈ s, a i
      set Q := ∑ i ∈ s, a i ^ 2
      set z := a x
      have heq : (1 - z) * P - (1 - (z + S) + ((z + S) ^ 2 - (z ^ 2 + Q)) / 2) =
          (1 - z) * (P - (1 - S + (S ^ 2 - Q) / 2)) - z * (S ^ 2 - Q) / 2 := by ring
      rw [heq]
      have h1 : |(1 - z) * (P - (1 - S + (S ^ 2 - Q) / 2))| ≤ S ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg (P - (1 - S + (S ^ 2 - Q) / 2))]
      have h2 : 0 ≤ z * (S ^ 2 - Q) / 2 := by have := mul_nonneg hz0 (sub_nonneg.2 hQ); linarith
      have h3 : z * (S ^ 2 - Q) / 2 ≤ z * S ^ 2 := by nlinarith
      have h4 : S ^ 3 + z * S ^ 2 ≤ (z + S) ^ 3 := by nlinarith [mul_nonneg hz0 hS, sq_nonneg z]
      calc |(1 - z) * (P - (1 - S + (S ^ 2 - Q) / 2)) - z * (S ^ 2 - Q) / 2|
          ≤ |(1 - z) * (P - (1 - S + (S ^ 2 - Q) / 2))| + |z * (S ^ 2 - Q) / 2| := abs_sub _ _
        _ ≤ (z + S) ^ 3 := by rw [abs_of_nonneg h2]; linarith

/-- **Third-order Bonferroni bound**, in the height-product form: for `y ∈ [0, 1]^ι` and
multiplicities `c`, with `s = Σ cᵢ yᵢ` and `q = Σ cᵢ yᵢ ^ 2`,
`|Π (1 − yᵢ) ^ cᵢ − (1 − s + (s ^ 2 − q) / 2)| ≤ s ^ 3`. -/
theorem abs_prod_pow_one_sub_sub_le {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) (c : ι → ℕ) :
    |∏ i, (1 - y i) ^ c i - (1 - ∑ i, (c i : ℝ) * y i +
        ((∑ i, (c i : ℝ) * y i) ^ 2 - ∑ i, (c i : ℝ) * y i ^ 2) / 2)| ≤
      (∑ i, (c i : ℝ) * y i) ^ 3 := by
  have h := abs_prod_one_sub_sub_le (Finset.univ : Finset (Σ i : ι, Fin (c i)))
    (a := fun e => y e.1) (fun e _ => hy0 e.1) (fun e _ => hy1 e.1)
  rwa [prod_sigma_eq_prod_pow c (fun i => 1 - y i), sum_sigma_eq_sum_nsmul c y,
    sum_sigma_eq_sum_nsmul c (fun i => y i ^ 2)] at h

end Finset

namespace Finset

variable {ι : Type*} [Fintype ι]

/-- For multiplicities `c`, `(Σ cᵢ wᵢ) ^ 2 − Σ cᵢ wᵢ ^ 2` is the sum of the terms
`cᵢ wᵢ (Σ cⱼ wⱼ − wᵢ)`. -/
theorem sq_sum_mul_sub_sum_mul_sq (c : ι → ℕ) (w : ι → ℝ) :
    (∑ i, (c i : ℝ) * w i) ^ 2 - ∑ i, (c i : ℝ) * w i ^ 2 =
      ∑ i, (c i : ℝ) * w i * (∑ j, (c j : ℝ) * w j - w i) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mul_mul_sum_mul_sub_nonneg (c : ι → ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ (c i : ℝ) * w i * (∑ j, (c j : ℝ) * w j - w i) := by
  rcases Nat.eq_zero_or_pos (c i) with h | h
  · simp [h]
  · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (sub_nonneg.2 ?_)
    calc w i ≤ (c i : ℝ) * w i := le_mul_of_one_le_left (hw i) (by exact_mod_cast h)
      _ ≤ ∑ j, (c j : ℝ) * w j :=
        Finset.single_le_sum (f := fun j => (c j : ℝ) * w j)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)) (Finset.mem_univ i)

/-- For nonnegative `w`, `Σ cᵢ wᵢ ^ 2 ≤ (Σ cᵢ wᵢ) ^ 2`. -/
theorem sum_mul_sq_le_sq_sum_mul (c : ι → ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, (c i : ℝ) * w i ^ 2 ≤ (∑ i, (c i : ℝ) * w i) ^ 2 := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_mul_sum_mul_sub_nonneg c hw i
  rw [← sq_sum_mul_sub_sum_mul_sq] at this
  linarith

/-- For positive `w` and multiplicities of total at least `2`,
`Σ cᵢ wᵢ ^ 2 < (Σ cᵢ wᵢ) ^ 2`. -/
theorem sum_mul_sq_lt_sq_sum_mul (c : ι → ℕ) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hc : 2 ≤ ∑ i, c i) :
    ∑ i, (c i : ℝ) * w i ^ 2 < (∑ i, (c i : ℝ) * w i) ^ 2 := by
  classical
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := c)
    (by omega)
  have hsplit : ∑ j, (c j : ℝ) * w j =
      (c i : ℝ) * w i + ∑ j ∈ Finset.univ.erase i, (c j : ℝ) * w j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (c j : ℝ) * w j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw0 j)
  have hpos : 0 < ∑ j, (c j : ℝ) * w j - w i := by
    rcases Nat.lt_or_ge (c i) 2 with h1 | h2
    · have hci : c i = 1 := by omega
      have hcs : ∑ j, c j = c i + ∑ j ∈ Finset.univ.erase i, c j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := Finset.univ.erase i) (f := c) (by omega)
      have : (c j : ℝ) * w j ≤ ∑ j ∈ Finset.univ.erase i, (c j : ℝ) * w j :=
        Finset.single_le_sum (f := fun j => (c j : ℝ) * w j)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw0 j)) hj
      have hcj : (1 : ℝ) ≤ c j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
      rw [hsplit, hci, Nat.cast_one]
      nlinarith [hw j]
    · have hci : (2 : ℝ) ≤ c i := by exact_mod_cast h2
      rw [hsplit]
      nlinarith [hw i]
  have hterm : 0 < (c i : ℝ) * w i * (∑ j, (c j : ℝ) * w j - w i) :=
    mul_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hw i)) hpos
  have hle := Finset.single_le_sum
    (f := fun j => (c j : ℝ) * w j * (∑ j, (c j : ℝ) * w j - w j))
    (fun j _ => mul_mul_sum_mul_sub_nonneg c hw0 j) (Finset.mem_univ i)
  have h := sq_sum_mul_sub_sum_mul_sq c w
  linarith

end Finset

namespace Real

/-- **The reciprocal telescope.** A positive sequence tending to `0` whose decrements satisfy
`(aₙ − aₙ₊₁) / aₙ ^ 2 → B ≠ 0` has `n aₙ → B⁻¹`. -/
theorem tendsto_natCast_mul_of_tendsto_sub_div_sq {a : ℕ → ℝ} {B : ℝ} (ha : ∀ n, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) (hB : B ≠ 0)
    (hg : Tendsto (fun n ↦ (a n - a (n + 1)) / a n ^ 2) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 B⁻¹) := by
  have hratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ha0.mul hg)
    rw [zero_mul, sub_zero] at h
    refine h.congr fun n ↦ ?_
    have := (ha n).ne'
    field_simp
    ring
  have hb : Tendsto (fun n ↦ 1 / a (n + 1) - 1 / a n) atTop (𝓝 (B * 1⁻¹)) := by
    refine (hg.mul (hratio.inv₀ one_ne_zero)).congr fun n ↦ ?_
    have h1 := (ha n).ne'
    have h2 := (ha (n + 1)).ne'
    field_simp
  rw [inv_one, mul_one] at hb
  have htel : ∀ n, ∑ i ∈ Finset.range n, (1 / a (i + 1) - 1 / a i) = 1 / a n - 1 / a 0 :=
    fun n ↦ Finset.sum_range_sub (fun i ↦ 1 / a i) n
  have hlim := (hb.cesaro.add ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
    (1 / a 0))).inv₀ (by simpa using hB)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := (ha n).ne'
  have h0 := (ha 0).ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [htel]
  field_simp
  rw [sub_add_cancel, div_self h0]

end Real

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-- The **second derivative at `𝟙` as a quadratic form**, `𝔉″_R(𝟙)[w, w]`:
`Σ_k coeff R k · ((Σ_S a_S w_S) ^ 2 − Σ_S a_S w_S ^ 2)` with `a = exponent R k`, the closed
form of `Σ_{S,T} ∂_S ∂_T 𝔉_R(𝟙) w_S w_T` (the second partial derivatives of the monomial
`Π_S Y_S ^ {a_S}` at `𝟙` are `a_S a_T` off the diagonal and `a_S (a_S − 1)` on it). -/
def hessianOne (w : V → ℝ) (R : V) : ℝ :=
  ∑ k, F.coeff R k * ((∑ S, (F.exponent R k S : ℝ) * w S) ^ 2 -
    ∑ S, (F.exponent R k S : ℝ) * w S ^ 2)

theorem hessianOne_smul (t : ℝ) (w : V → ℝ) : F.hessianOne (t • w) = t ^ 2 • F.hessianOne w := by
  funext R
  simp only [hessianOne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∑ S, (F.exponent R k S : ℝ) * (t * w S) = t * ∑ S, (F.exponent R k S : ℝ) * w S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  have h2 : ∑ S, (F.exponent R k S : ℝ) * (t * w S) ^ 2 =
      t ^ 2 * ∑ S, (F.exponent R k S : ℝ) * w S ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1, h2]
  ring

theorem continuous_hessianOne : Continuous F.hessianOne := by
  refine continuous_pi fun R => ?_
  unfold hessianOne
  fun_prop

theorem hessianOne_nonneg {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (R : V) : 0 ≤ F.hessianOne w R :=
  Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (sub_nonneg.2 (Finset.sum_mul_sq_le_sq_sum_mul _ hw))

/-- `𝔉″_R(𝟙)[w, w] ≤ (Σ_k coeff R k · (Σ_S a_S) ^ 2) · (Σ_S w_S) ^ 2` for nonnegative `w`. -/
theorem hessianOne_le {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (R : V) :
    F.hessianOne w R ≤
      (∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2) * (∑ S, w S) ^ 2 := by
  rw [hessianOne, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (F.coeff_nonneg R k)
  have h0 : 0 ≤ ∑ S, (F.exponent R k S : ℝ) * w S ^ 2 :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 : 0 ≤ ∑ S, (F.exponent R k S : ℝ) * w S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hw S)
  have h2 : ∑ S, (F.exponent R k S : ℝ) * w S ≤ (∑ S, (F.exponent R k S : ℝ)) * ∑ S, w S := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun T _ => hw T) (Finset.mem_univ S)) (Nat.cast_nonneg _)
  nlinarith

/-- **`𝔉″_R(𝟙)[w, w] > 0`** at a positive `w` as soon as `𝔉_R` has a monomial of degree at least
two with positive coefficient. -/
theorem hessianOne_pos {w : V → ℝ} (hw : ∀ S, 0 < w S) {R : V} {k : F.Monomial R}
    (hk : 0 < F.coeff R k) (h2 : 2 ≤ ∑ S, F.exponent R k S) : 0 < F.hessianOne w R := by
  have hle := Finset.single_le_sum (f := fun k => F.coeff R k *
      ((∑ S, (F.exponent R k S : ℝ) * w S) ^ 2 - ∑ S, (F.exponent R k S : ℝ) * w S ^ 2))
    (fun k _ => mul_nonneg (F.coeff_nonneg R k)
      (sub_nonneg.2 (Finset.sum_mul_sq_le_sq_sum_mul _ fun S => (hw S).le))) (Finset.mem_univ k)
  exact lt_of_lt_of_le (mul_pos hk (sub_pos.2 (Finset.sum_mul_sq_lt_sq_sum_mul _ hw h2))) hle

/-- **The second-order expansion at `𝟙`.** For a probabilistic system and `y ∈ [0, 1]^V`,
`𝟙 − 𝔉(𝟙 − y) = 𝔉′(𝟙) y − ½ 𝔉″(𝟙)[y, y] + r(y)` with
`|r(y)_R| ≤ (Σ_k coeff R k · (Σ_S a_S) ^ 3) · (Σ_S y_S) ^ 3`. -/
theorem abs_one_sub_evalReal_one_sub_sub_le (hF : F.IsProbabilistic) {y : V → ℝ}
    (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2| ≤
      (∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3) * (∑ S, y S) ^ 3 := by
  have hM : (F.meanMatrix *ᵥ y) R = ∑ k, F.coeff R k * ∑ S, (F.exponent R k S : ℝ) * y S := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => by ring
  have hE : 1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2 =
      -∑ k, F.coeff R k * (∏ S, (1 - y S) ^ F.exponent R k S -
        (1 - ∑ S, (F.exponent R k S : ℝ) * y S + ((∑ S, (F.exponent R k S : ℝ) * y S) ^ 2 -
          ∑ S, (F.exponent R k S : ℝ) * y S ^ 2) / 2)) := by
    nth_rw 1 [← (F.isProbabilistic_iff.1 hF) R]
    rw [hM, hessianOne, evalReal, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    simp only [Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hE, abs_neg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (F.coeff_nonneg R k), mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_prod_pow_one_sub_sub_le hy0 hy1 _).trans ?_)
    (F.coeff_nonneg R k)
  have h1 : 0 ≤ ∑ S, (F.exponent R k S : ℝ) * y S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)
  refine pow_le_pow_left₀ h1 ?_ 3
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun T _ => hy0 T) (Finset.mem_univ S)) (Nat.cast_nonneg _)

/-- **The expansion at `𝟙` with uniform constants.** For a probabilistic system there are
`K₂, K₃ ≥ 0` such that for every `y ∈ [0, 1]^V` with coordinate sum `σ`, at every coordinate
`|1 − 𝔉(1 − y) − M y + ½ 𝔉″(𝟙)[y, y]| ≤ K₃ σ³`, `𝔉″(𝟙)[y, y] ≤ K₂ σ²` and
`|1 − 𝔉(1 − y) − M y| ≤ K₃ σ³ + K₂ σ²`. -/
theorem exists_abs_one_sub_evalReal_sub_mulVec_le (hF : F.IsProbabilistic) :
    ∃ K₂ K₃ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → (∀ S, y S ≤ 1) → ∀ R,
      |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2| ≤
          K₃ * (∑ S, y S) ^ 3 ∧
        F.hessianOne y R ≤ K₂ * (∑ S, y S) ^ 2 ∧
        |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R| ≤
          K₃ * (∑ S, y S) ^ 3 + K₂ * (∑ S, y S) ^ 2 := by
  set K₃ := ∑ R, ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3 with hK₃
  set K₂ := ∑ R, ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2 with hK₂
  have hK₃0 : 0 ≤ K₃ := Finset.sum_nonneg fun R _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (F.coeff_nonneg R k) (pow_nonneg (Finset.sum_nonneg fun S _ ↦ Nat.cast_nonneg _) 3)
  have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun R _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (F.coeff_nonneg R k) (sq_nonneg _)
  refine ⟨K₂, K₃, hK₂0, hK₃0, fun y hy0 hy1 R => ?_⟩
  have hσ : 0 ≤ ∑ S, y S := Finset.sum_nonneg fun S _ => hy0 S
  have he : |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2| ≤
      K₃ * (∑ S, y S) ^ 3 := by
    refine (F.abs_one_sub_evalReal_one_sub_sub_le hF hy0 hy1 R).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hσ 3))
    exact Finset.single_le_sum (f := fun R ↦ ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3)
      (fun R _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (F.coeff_nonneg R k)
        (pow_nonneg (Finset.sum_nonneg fun S _ ↦ Nat.cast_nonneg _) 3)) (Finset.mem_univ R)
  have hH : F.hessianOne y R ≤ K₂ * (∑ S, y S) ^ 2 := by
    refine (F.hessianOne_le hy0 R).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact Finset.single_le_sum (f := fun R ↦ ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2)
      (fun R _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (F.coeff_nonneg R k)
        (sq_nonneg _)) (Finset.mem_univ R)
  refine ⟨he, hH, ?_⟩
  have h4 := F.hessianOne_nonneg hy0 R
  calc |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R|
      = |(1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2) -
          F.hessianOne y R / 2| := by ring_nf
    _ ≤ |1 - F.evalReal (1 - y) R - (F.meanMatrix *ᵥ y) R + F.hessianOne y R / 2| +
          |F.hessianOne y R / 2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ F.hessianOne y R / 2 by linarith)]
      have : 0 ≤ K₂ * (∑ S, y S) ^ 2 := mul_nonneg hK₂0 (sq_nonneg _)
      linarith

/-- For a probabilistic system the real iteration from zero stays at most `1`. -/
theorem iterate_evalReal_le_one (hF : F.IsProbabilistic) (n : ℕ) (R : V) :
    (F.evalReal)^[n] 0 R ≤ 1 := by
  induction n generalizing R with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact F.evalReal_le_one hF (F.iterate_evalReal_nonneg n) ih R

/-- The real iteration from zero is nondecreasing. -/
theorem iterate_evalReal_le_iterate_evalReal_succ (n : ℕ) (R : V) :
    (F.evalReal)^[n] 0 R ≤ (F.evalReal)^[n + 1] 0 R := by
  have h := F.monotone_iterate (Nat.le_succ n) R
  rw [F.iterate_eq_ofReal, F.iterate_eq_ofReal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (F.iterate_evalReal_nonneg _ R)).1 h

/-- **Survival never becomes certain extinction.** For a probabilistic system with an
irreducible mean matrix, `𝟙 − 𝔉^n(0) ≠ 0` for every `n`. -/
theorem one_sub_iterate_evalReal_ne_zero [Nonempty V] (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) (n : ℕ) : 1 - (F.evalReal)^[n] 0 ≠ 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨S, hS⟩ := Function.ne_iff.1 ih
    have hxS : (F.evalReal)^[n] 0 S < 1 := by
      have := F.iterate_evalReal_le_one hF n S
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at hS
      exact lt_of_le_of_ne this fun h => hS (by rw [h, sub_self])
    obtain ⟨R, hRS⟩ := Matrix.exists_pow_apply_pos_of_isIrreducible hM.transpose S 1
    rw [pow_one, Matrix.transpose_apply] at hRS
    obtain ⟨k, hk, hkS⟩ := (F.meanMatrix_pos_iff R S).1 hRS
    set x := (F.evalReal)^[n] 0
    have hx0 : ∀ T, 0 ≤ x T := F.iterate_evalReal_nonneg n
    have hx1 : ∀ T, x T ≤ 1 := F.iterate_evalReal_le_one hF n
    have hprod : ∀ j, ∏ T, x T ^ F.exponent R j T ≤ 1 := fun j =>
      Finset.prod_le_one (fun T _ => pow_nonneg (hx0 T) _) fun T _ => pow_le_one₀ (hx0 T) (hx1 T)
    have hprodk : ∏ T, x T ^ F.exponent R k T < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S)]
      calc x S ^ F.exponent R k S * ∏ T ∈ Finset.univ.erase S, x T ^ F.exponent R k T
          ≤ x S ^ F.exponent R k S * 1 := mul_le_mul_of_nonneg_left
            (Finset.prod_le_one (fun T _ => pow_nonneg (hx0 T) _)
              fun T _ => pow_le_one₀ (hx0 T) (hx1 T)) (pow_nonneg (hx0 S) _)
        _ ≤ x S := by rw [mul_one]; exact pow_le_of_le_one (hx0 S) (hx1 S) hkS.ne'
        _ < 1 := hxS
    have hlt : F.evalReal x R < 1 := by
      rw [← (F.isProbabilistic_iff.1 hF) R, evalReal]
      exact Finset.sum_lt_sum (fun j _ => mul_le_of_le_one_right (F.coeff_nonneg R j) (hprod j))
        ⟨k, Finset.mem_univ k, mul_lt_of_lt_one_right hk hprodk⟩
    intro h
    have := congrFun h R
    rw [Function.iterate_succ_apply'] at this
    simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at this
    linarith

/-- **No final component in an irreducible nonlinear system.** A probabilistic system with an
irreducible mean matrix of spectral radius at most one and a monomial of degree at least two
with positive coefficient has least solution `𝟙`. -/
theorem leastSolution_eq_one_of_isIrreducible [DecidableEq V] (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible)
    (hρ : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) : F.leastSolution = 1 := by
  classical
  refine F.leastSolution_eq_one_of_spectralRadius_le_one hF ?_ hρ
  rintro C ⟨⟨R₀, hC⟩, hfin⟩
  obtain ⟨R, k, hk, h2⟩ := hnl
  have hreach : ∀ i j, F.meanMatrix.Reachable i j := fun i j =>
    (Matrix.isIrreducible_iff_stronglyConnectedOn_univ hM.nonneg).1 hM i trivial j trivial
  have hall : ∀ j, j ∈ C := by
    intro j
    rw [← Finset.mem_coe, hC, Matrix.mem_sccClass]
    ext x
    simp [Matrix.mem_reachFinset, hreach]
  have h1 := hfin R (hall R) k hk
  rw [Finset.eq_univ_of_forall hall] at h1
  omega

/-- **The decrements of the projection along the direction `v`.** Let `u ≥ 0` with
`u ᵥ* M = u`, let `a_n = u ⬝ᵥ y_n > 0` with `a_n⁻¹ y_n → v`, and let
`M y_n − y_{n+1} = ½ 𝔉″(𝟙)[y_n, y_n] − e_n` with `|e_n| ≤ K₃ σ_n³` at every coordinate, where
`K₃ ≥ 0` and the coordinate sums `σ_n ≥ 0` of `y_n` tend to zero with `m σ_n ≤ a_n`, `m > 0`.
Then `(a_n − a_{n+1}) / a_n² → u ⬝ᵥ 𝔉″(𝟙)[v, v] / 2`. -/
private theorem tendsto_dotProduct_sub_div_sq {M : Matrix V V ℝ} {u v : V → ℝ}
    {y e : ℕ → V → ℝ} {K₃ m : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = u)
    (hapos : ∀ n, 0 < u ⬝ᵥ y n) (hd : Tendsto (fun n ↦ (u ⬝ᵥ y n)⁻¹ • y n) atTop (𝓝 v))
    (hfun : ∀ n, M *ᵥ y n - y (n + 1) = (1 / 2 : ℝ) • F.hessianOne (y n) - e n)
    (hK₃0 : 0 ≤ K₃) (he : ∀ n R, |e n R| ≤ K₃ * (∑ S, y n S) ^ 3) (hm : 0 < m)
    (hσ0 : ∀ n, 0 ≤ ∑ S, y n S) (haσ : ∀ n, m * ∑ S, y n S ≤ u ⬝ᵥ y n)
    (hσlim : Tendsto (fun n ↦ ∑ S, y n S) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (u ⬝ᵥ y n - u ⬝ᵥ y (n + 1)) / (u ⬝ᵥ y n) ^ 2) atTop
      (𝓝 (u ⬝ᵥ F.hessianOne v / 2)) := by
  set σ : ℕ → ℝ := fun n ↦ ∑ S, y n S with hσdef
  set a : ℕ → ℝ := fun n ↦ u ⬝ᵥ y n with hadef
  set U := ∑ S, u S with hUdef
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun S _ ↦ hu S
  have hproj : ∀ n, a n - a (n + 1) = u ⬝ᵥ (M *ᵥ y n - y (n + 1)) := by
    intro n
    simp only [hadef, dotProduct_sub, Matrix.dotProduct_mulVec, hum]
  have hHlim : Tendsto (fun n ↦ u ⬝ᵥ F.hessianOne ((a n)⁻¹ • y n) / 2) atTop
      (𝓝 (u ⬝ᵥ F.hessianOne v / 2)) :=
    (((continuous_const.dotProduct F.continuous_hessianOne).tendsto v).comp hd).div_const 2
  have herr : Tendsto (fun n ↦ (u ⬝ᵥ e n) / a n ^ 2) atTop (𝓝 0) := by
    have hb : ∀ n, ‖(u ⬝ᵥ e n) / a n ^ 2‖ ≤ U * K₃ / m ^ 2 * σ n := by
      intro n
      have hσ : 0 ≤ σ n := hσ0 n
      have ha : 0 < a n := hapos n
      have h1 : |u ⬝ᵥ e n| ≤ U * (K₃ * σ n ^ 3) := by
        rw [dotProduct, hUdef, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hu R)]
        exact mul_le_mul_of_nonneg_left (he n R) (hu R)
      have h2 : (m * σ n) ^ 2 ≤ a n ^ 2 := pow_le_pow_left₀ (mul_nonneg hm.le hσ) (haσ n) 2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a n ^ 2),
        div_le_iff₀ (by positivity)]
      calc |u ⬝ᵥ e n| ≤ U * (K₃ * σ n ^ 3) := h1
        _ = U * K₃ / m ^ 2 * σ n * (m * σ n) ^ 2 := by field_simp
        _ ≤ U * K₃ / m ^ 2 * σ n * a n ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact squeeze_zero_norm hb (by simpa using hσlim.const_mul (U * K₃ / m ^ 2))
  have h := hHlim.sub herr
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  have ha : a n ≠ 0 := (hapos n).ne'
  change _ = (a n - a (n + 1)) / a n ^ 2
  rw [F.hessianOne_smul, dotProduct_smul, hproj, hfun, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

/-- **Kolmogorov's estimate for a critical irreducible multitype process** (Joffe and Spitzer). Let
`𝔉` be probabilistic with irreducible mean matrix `M = 𝔉′(𝟙)`, critical in the sense that `M` has
strictly positive left and right fixed vectors `u ᵥ* M = u`, `M *ᵥ v = v`, normalised by
`u ⬝ᵥ v = 1`, and let some monomial of degree at least two have positive coefficient. Then the
survival probabilities `𝟙 − 𝔉^n(0)` satisfy `n (𝟙 − 𝔉^n(0)) → v / B` with
`B = ½ Σ_R u_R 𝔉″_R(𝟙)[v, v] > 0` (positivity: `MonotonePolySystem.hessianOne_pos`). -/
theorem tendsto_mul_one_sub_iterate_evalReal (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop
      (𝓝 ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ • v)) := by
  classical
  have : Nonempty V := ⟨hnl.choose⟩
  set M := F.meanMatrix with hMdef
  set y : ℕ → V → ℝ := fun n ↦ 1 - (F.evalReal)^[n] 0 with hydef
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S ↦ sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S ↦ by
    simp only [hydef, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_nonneg n S]
  have hys : ∀ n R, y (n + 1) R = 1 - F.evalReal (1 - y n) R := fun n R ↦ by
    simp [hydef, Function.iterate_succ_apply']
  have hmono : ∀ n S, y (n + 1) S ≤ y n S := fun n S ↦ by
    simp only [hydef, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_le_iterate_evalReal_succ n S]
  have hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 :=
    (Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hM hu hum).le
  have hq := F.leastSolution_eq_one_of_isIrreducible hF hM hρ hnl
  have hlim : Tendsto y atTop (𝓝 0) := tendsto_pi_nhds.2 fun S ↦ by
    have h := F.tendsto_iterate_evalReal (R := S) (by rw [hq]; simp)
    rw [hq] at h
    simpa [hydef] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hne : ∀ n, y n ≠ 0 := F.one_sub_iterate_evalReal_ne_zero hF hM
  set σ : ℕ → ℝ := fun n ↦ ∑ S, y n S with hσdef
  set a : ℕ → ℝ := fun n ↦ u ⬝ᵥ y n with hadef
  have hσpos : ∀ n, 0 < σ n := fun n ↦ by
    obtain ⟨S, hS⟩ := Function.ne_iff.1 (hne n)
    exact Finset.sum_pos' (fun S _ ↦ hy0 n S)
      ⟨S, Finset.mem_univ S, lt_of_le_of_ne (hy0 n S) (Ne.symm hS)⟩
  obtain ⟨m, hm, hmu⟩ := Finite.exists_pos_le_of_forall_pos hu
  set U := ∑ S, u S with hUdef
  have haσ : ∀ n, m * σ n ≤ a n := fun n ↦ by
    simp only [hσdef, hadef, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (hmu S) (hy0 n S)
  have hapos : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le (mul_pos hm (hσpos n)) (haσ n)
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have hc : Continuous fun w : V → ℝ ↦ ∑ S, w S := by fun_prop
    have h : Tendsto σ atTop (𝓝 (∑ S, (0 : V → ℝ) S)) := (hc.tendsto 0).comp hlim
    rwa [Finset.sum_eq_zero fun S _ ↦ Pi.zero_apply S] at h
  have halim : Tendsto a atTop (𝓝 0) := by
    have hc : Continuous fun w : V → ℝ ↦ u ⬝ᵥ w := continuous_const.dotProduct continuous_id
    have h : Tendsto a atTop (𝓝 (u ⬝ᵥ 0)) := (hc.tendsto 0).comp hlim
    rwa [dotProduct_zero] at h
  -- the expansion
  obtain ⟨K₂, K₃, hK₂0, hK₃0, hexp⟩ := F.exists_abs_one_sub_evalReal_sub_mulVec_le hF
  set e : ℕ → V → ℝ := fun n R ↦ y (n + 1) R - (M *ᵥ y n) R + F.hessianOne (y n) R / 2
    with hedef
  have he : ∀ n R, |e n R| ≤ K₃ * σ n ^ 3 := fun n R ↦ by
    have h := (hexp (y n) (hy0 n) (hy1 n) R).1
    rwa [← hys] at h
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun S _ ↦ (hu S).le
  -- one step against the mean matrix
  set D : ℕ → ℝ := fun n ↦ K₃ * σ n ^ 3 + K₂ * σ n ^ 2 with hDdef
  have hstep : ∀ n R, |y (n + 1) R - (M *ᵥ y n) R| ≤ D n := fun n R ↦ by
    have h := (hexp (y n) (hy0 n) (hy1 n) R).2.2
    rwa [← hys] at h
  have hfun : ∀ n, M *ᵥ y n - y (n + 1) = (1 / 2 : ℝ) • F.hessianOne (y n) - e n := by
    intro n
    funext R
    simp only [hedef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hproj : ∀ n, a n - a (n + 1) = u ⬝ᵥ (M *ᵥ y n - y (n + 1)) := by
    intro n
    simp only [hadef, dotProduct_sub, Matrix.dotProduct_mulVec, hum]
  have hdec : ∀ n, a n - a (n + 1) ≤ U * D n := by
    intro n
    rw [hproj, dotProduct, hUdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left ?_ (hu R).le
    have h := hstep n R
    rw [abs_sub_comm] at h
    exact (le_abs_self _).trans h
  have hdiff : ∀ n R, y n R - y (n + 1) R ≤ U * D n / m := by
    intro n R
    rw [le_div_iff₀ hm]
    have hsum : a n - a (n + 1) = ∑ S, u S * (y n S - y (n + 1) S) := by
      simp [hadef, dotProduct, mul_sub, Finset.sum_sub_distrib]
    calc (y n R - y (n + 1) R) * m ≤ u R * (y n R - y (n + 1) R) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hmu R) (sub_nonneg.2 (hmono n R))
      _ ≤ a n - a (n + 1) := by
          rw [hsum]
          exact Finset.single_le_sum (f := fun S ↦ u S * (y n S - y (n + 1) S))
            (fun S _ ↦ mul_nonneg (hu S).le (sub_nonneg.2 (hmono n S))) (Finset.mem_univ R)
      _ ≤ U * D n := hdec n
  -- the direction
  have hres : Tendsto (fun n ↦ (∑ i, y n i)⁻¹ • ((1 : ℝ) • y n - M *ᵥ y n)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro R
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    have hbound : ∀ n, ‖(σ n)⁻¹ * (y n R - (M *ᵥ y n) R)‖ ≤
        (U / m + 1) * (K₃ * σ n ^ 2 + K₂ * σ n) := by
      intro n
      have hσ := hσpos n
      have h1 : |y n R - (M *ᵥ y n) R| ≤ (U / m + 1) * D n := by
        have h2 := hdiff n R
        have h3 := hstep n R
        have h4 := hmono n R
        have h5 : U * D n / m = U / m * D n := by ring
        calc |y n R - (M *ᵥ y n) R|
            = |(y n R - y (n + 1) R) + (y (n + 1) R - (M *ᵥ y n) R)| := by ring_nf
          _ ≤ |y n R - y (n + 1) R| + |y (n + 1) R - (M *ᵥ y n) R| := abs_add_le _ _
          _ ≤ (U / m + 1) * D n := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hσ)]
      calc (σ n)⁻¹ * |y n R - (M *ᵥ y n) R| ≤ (σ n)⁻¹ * ((U / m + 1) * D n) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ.le)
        _ = (U / m + 1) * (K₃ * σ n ^ 2 + K₂ * σ n) := by
            simp only [hDdef]; field_simp
    have hlim0 : Tendsto (fun n ↦ (U / m + 1) * (K₃ * σ n ^ 2 + K₂ * σ n)) atTop (𝓝 0) := by
      have h := (((hσlim.pow 2).const_mul K₃).add (hσlim.const_mul K₂)).const_mul (U / m + 1)
      simpa using h
    exact squeeze_zero_norm hbound hlim0
  have hdir := hM.tendsto_inv_sum_smul_of_residual hv (fun i ↦ by rw [hvm, one_mul])
    (tendsto_const_nhds (x := M)) (tendsto_const_nhds (x := (1 : ℝ)))
    (Eventually.of_forall hy0) (Eventually.of_forall hne) hres
  have hvs : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hd : Tendsto (fun n ↦ (a n)⁻¹ • y n) atTop (𝓝 v) :=
    Matrix.tendsto_inv_dotProduct_smul_of_tendsto_inv_sum_smul hdir hvs.ne' huv
  -- the decrement
  have hg : Tendsto (fun n ↦ (a n - a (n + 1)) / a n ^ 2) atTop
      (𝓝 (u ⬝ᵥ F.hessianOne v / 2)) :=
    F.tendsto_dotProduct_sub_div_sq (fun R ↦ (hu R).le) hum hapos hd hfun hK₃0 he hm
      (fun n ↦ (hσpos n).le) haσ hσlim
  -- the reciprocal telescope
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := by
    obtain ⟨R, k, hk, h2⟩ := hnl
    have : 0 < u ⬝ᵥ F.hessianOne v :=
      Finset.sum_pos' (fun S _ ↦ mul_nonneg (hu S).le (F.hessianOne_nonneg (fun T ↦ (hv T).le) S))
        ⟨R, Finset.mem_univ R, mul_pos (hu R) (F.hessianOne_pos hv hk h2)⟩
    positivity
  have hna := Real.tendsto_natCast_mul_of_tendsto_sub_div_sq hapos halim hB.ne' hg
  refine (hna.smul hd).congr fun n ↦ ?_
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hapos n).ne', mul_one]

end MonotonePolySystem
