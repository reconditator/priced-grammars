/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The second-order expansion of the tree system at `𝟙`, countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` (countably many types `V`,
marks `P R` with probability laws `μ R`, children `c R x : V →₀ ℕ`) whose offspring counts are
bounded by `bd`, this module expands the tree system `T` near `𝟙`: for `y ∈ [0, 1]^V` below `σ`,

`1 − T(𝟙 − y)(R) = (M y)(R) − ½ 𝔉″_R(𝟙)[y, y] + r(y)(R)`, `|r(y)(R)| ≤ (bd σ) ^ 3`,

with `M` the mean kernel acting on real vectors and `𝔉″_R(𝟙)[y, y]` the second derivative at `𝟙`
as a quadratic form. The one-sided first- and second-order bounds come with it.

## Main definitions

* `MarkedGaltonWatson.hessianOne` — `𝔉″_R(𝟙)[w, w] = ∫ ((Σ_S c_S w_S) ^ 2 − Σ_S c_S w_S ^ 2) dμ_R`,
  twice the mean of `Σ_{i < j} w(ξ_i) w(ξ_j)` over the pairs of children.

## Main results

Throughout: countably many types, measurable children counts, probability laws `μ R`, and every
offspring vector of degree at most `bd`; `y ∈ [0, 1]^V`, `y ≤ σ`.

* `MarkedGaltonWatson.abs_one_sub_integral_prod_sub_le` — **the expansion at `𝟙`**:
  `|1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R − (M y)(R) + ½ 𝔉″_R(𝟙)[y, y]| ≤ (bd σ) ^ 3`.
* `MarkedGaltonWatson.one_sub_integral_prod_le_realAction` — `1 − T(𝟙 − y) ≤ M y`.
* `MarkedGaltonWatson.mul_realAction_le_one_sub_integral_prod` —
  `(1 − bd σ / 2) (M y) ≤ 1 − T(𝟙 − y)`.
* `MarkedGaltonWatson.realAction_le_mul_one_sub_integral_prod` — `M y ≤ bd (1 − T(𝟙 − y))`.
* `MarkedGaltonWatson.one_sub_integral_prod_eq_realAction_of_hessianOne_eq_zero` — where
  `𝔉″_R(𝟙)[w, w] = 0` at a bounded positive `w` (almost surely no type-`R` node has two children),
  `1 − T(𝟙 − y)` and `M y` agree at `R`.
* `MarkedGaltonWatson.integral_prod_pow_eq_toReal_weightedGenFun`,
  `MarkedGaltonWatson.realAction_meanKernel_eq_integral` — the tree system and the mean kernel
  read as real integrals.
* `MarkedGaltonWatson.hessianOne_nonneg`, `MarkedGaltonWatson.hessianOne_le`,
  `MarkedGaltonWatson.hessianOne_smul`, `MarkedGaltonWatson.abs_hessianOne_sub_le` — the quadratic
  form is homogeneous of degree two and, on nonnegative vectors `w`, nonnegative, bounded by
  `(bd σ) ^ 2` for `w ≤ σ` and locally Lipschitz in the sup norm.
* `Finsupp.abs_prod_pow_one_sub_sub_le`, `Finsupp.one_sub_prod_pow_one_sub_le`,
  `Finsupp.prod_pow_one_sub_le`, `Finsupp.sum_mul_le_degree_mul_one_sub_prod` — the pointwise
  Bonferroni bounds for one offspring vector.

## Modeling decisions

* The expansion is stated in real numbers: `y` is a real vector with values in `[0, 1]`, the tree
  system at `𝟙 − y` is the real integral `∫ Π_S (1 − y_S) ^ c_S dμ_R`, identified with the
  `[0, ∞]`-valued `MarkedGaltonWatson.weightedGenFun` by
  `MarkedGaltonWatson.integral_prod_pow_eq_toReal_weightedGenFun`.
* The mean kernel is `MultitypeGaltonWatson.meanKernel (offspringLaw c μ)`, acting on real vectors
  by `NonnegKernel.realAction`; with bounded degrees its rows are finite and its action on bounded
  nonnegative vectors is the integral of `Σ_S c_S y_S`.
* `𝔉″_R(𝟙)[w, w]` is written as the closed form `(Σ_S c_S w_S) ^ 2 − Σ_S c_S w_S ^ 2` of the second
  partial derivatives of `Π_S Y_S ^ c_S` at `𝟙`, integrated against `μ_R`, as the finite
  `MonotonePolySystem.hessianOne`; it is not identified with an iterated derivative.
* An offspring vector is expanded into its occurrences (`Σ i : f.support, Fin (f i)`), so the
  finite Bonferroni bounds of `PricedGrammars/Classical/Order/MonomialBounds.lean` and
  `PricedGrammars/Classical/PolynomialSystem/KolmogorovSurvival.lean` apply.

## Scope

* Bounded offspring counts are assumed for the integrated bounds; offspring laws with only a
  finite third moment are not treated.
* The remainder bound is cubic in the sup norm of `y`; no bound in a weighted norm is stated.
* Only the expansion at `𝟙` is stated; expansions at other points of the cube are not.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967).

## Tags

multitype branching process, countably many types, generating function, second-order expansion,
Bonferroni inequalities
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace Finsupp

variable {ι : Type*}

/-- A product over a count vector is the product over its occurrences. -/
theorem prod_pow_eq_prod_sigma (f : ι →₀ ℕ) (g : ι → ℝ) :
    f.prod (fun i k => g i ^ k) = ∏ e : Σ i : f.support, Fin (f i), g e.1 := by
  rw [Finset.prod_sigma_eq_prod_pow (fun i : f.support => f i) (fun i => g i), Finsupp.prod]
  exact (Finset.prod_coe_sort f.support fun i => g i ^ f i).symm

/-- A count-weighted sum over a count vector is the sum over its occurrences. -/
theorem sum_mul_eq_sum_sigma (f : ι →₀ ℕ) (g : ι → ℝ) :
    f.sum (fun i k => (k : ℝ) * g i) = ∑ e : Σ i : f.support, Fin (f i), g e.1 := by
  rw [Finset.sum_sigma_eq_sum_nsmul (fun i : f.support => f i) (fun i => g i), Finsupp.sum]
  exact (Finset.sum_coe_sort f.support fun i => (f i : ℝ) * g i).symm

/-- A count vector has as many occurrences as its degree. -/
theorem card_sigma_eq_degree (f : ι →₀ ℕ) :
    Fintype.card (Σ i : f.support, Fin (f i)) = f.degree := by
  rw [Fintype.card_sigma, Finsupp.degree_apply]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort f.support fun i => f i

/-- For `a ≤ σ` the count-weighted sum is at most `degree · σ`. -/
theorem sum_mul_le_degree_mul (f : ι →₀ ℕ) {a : ι → ℝ} {σ : ℝ} (ha : ∀ i, a i ≤ σ) :
    f.sum (fun i k => (k : ℝ) * a i) ≤ f.degree * σ := by
  rw [sum_mul_eq_sum_sigma, ← card_sigma_eq_degree]
  calc ∑ e : Σ i : f.support, Fin (f i), a e.1 ≤ ∑ _e : Σ i : f.support, Fin (f i), σ :=
        Finset.sum_le_sum fun e _ => ha e.1
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A count-weighted sum of nonnegative terms is nonnegative. -/
theorem sum_mul_nonneg (f : ι →₀ ℕ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ f.sum (fun i k => (k : ℝ) * a i) := by
  rw [sum_mul_eq_sum_sigma]
  exact Finset.sum_nonneg fun e _ => ha e.1

/-- **Weierstrass's product inequality** for a count vector: for `a ∈ [0, 1]`,
`1 − Π_i (1 − a i) ^ f i ≤ Σ_i f i · a i`. -/
theorem one_sub_prod_pow_one_sub_le (f : ι →₀ ℕ) {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) :
    1 - f.prod (fun i k => (1 - a i) ^ k) ≤ f.sum (fun i k => (k : ℝ) * a i) := by
  rw [prod_pow_eq_prod_sigma, sum_mul_eq_sum_sigma]
  have h := Finset.one_sub_sum_le_prod (Finset.univ : Finset (Σ i : f.support, Fin (f i)))
    (b := fun e => 1 - a e.1) (fun e _ => by linarith [ha1 e.1]) (fun e _ => by linarith [ha0 e.1])
  simp only [sub_sub_cancel] at h
  linarith

/-- **The second-order bound from above** for a count vector: for `a ∈ [0, 1]`,
`Π_i (1 − a i) ^ f i ≤ 1 − s + s ^ 2 / 2`, `s = Σ_i f i · a i`. -/
theorem prod_pow_one_sub_le (f : ι →₀ ℕ) {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) :
    f.prod (fun i k => (1 - a i) ^ k) ≤
      1 - f.sum (fun i k => (k : ℝ) * a i) + f.sum (fun i k => (k : ℝ) * a i) ^ 2 / 2 := by
  rw [prod_pow_eq_prod_sigma, sum_mul_eq_sum_sigma]
  exact Finset.prod_one_sub_le _ (fun e _ => ha0 e.1) fun e _ => ha1 e.1

/-- Every occurrence is at most `1 − Π`, so `Σ_i f i · a i ≤ degree · (1 − Π_i (1 − a i) ^ f i)`
for `a ∈ [0, 1]`. -/
theorem sum_mul_le_degree_mul_one_sub_prod (f : ι →₀ ℕ) {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) :
    f.sum (fun i k => (k : ℝ) * a i) ≤ f.degree * (1 - f.prod (fun i k => (1 - a i) ^ k)) := by
  classical
  rw [prod_pow_eq_prod_sigma, sum_mul_eq_sum_sigma, ← card_sigma_eq_degree]
  have hle : ∀ e : Σ i : f.support, Fin (f i),
      a e.1 ≤ 1 - ∏ e : Σ i : f.support, Fin (f i), (1 - a e.1) := by
    intro e
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    have h0 : 0 ≤ 1 - a e.1 := by linarith [ha1 e.1]
    have h1 : ∏ e' ∈ Finset.univ.erase e, (1 - a e'.1) ≤ 1 :=
      Finset.prod_le_one (fun e' _ => by linarith [ha1 e'.1]) fun e' _ => by linarith [ha0 e'.1]
    nlinarith
  calc ∑ e : Σ i : f.support, Fin (f i), a e.1 ≤
        ∑ _e : Σ i : f.support, Fin (f i), (1 - ∏ e : Σ i : f.support, Fin (f i), (1 - a e.1)) :=
        Finset.sum_le_sum fun e _ => hle e
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The third-order Bonferroni bound** for a count vector: for `a ∈ [0, 1]`, with
`s = Σ_i f i · a i` and `q = Σ_i f i · a i ^ 2`,
`|Π_i (1 − a i) ^ f i − (1 − s + (s ^ 2 − q) / 2)| ≤ s ^ 3`. -/
theorem abs_prod_pow_one_sub_sub_le (f : ι →₀ ℕ) {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) :
    |f.prod (fun i k => (1 - a i) ^ k) - (1 - f.sum (fun i k => (k : ℝ) * a i) +
        (f.sum (fun i k => (k : ℝ) * a i) ^ 2 - f.sum (fun i k => (k : ℝ) * a i ^ 2)) / 2)| ≤
      f.sum (fun i k => (k : ℝ) * a i) ^ 3 := by
  rw [prod_pow_eq_prod_sigma, sum_mul_eq_sum_sigma f (fun i => a i ^ 2),
    sum_mul_eq_sum_sigma f a]
  exact Finset.abs_prod_one_sub_sub_le _ (fun e _ => ha0 e.1) fun e _ => ha1 e.1

/-- For nonnegative `w`, `Σ_i f i · w i ^ 2 ≤ (Σ_i f i · w i) ^ 2`. -/
theorem sum_mul_sq_le_sq_sum_mul (f : ι →₀ ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    f.sum (fun i k => (k : ℝ) * w i ^ 2) ≤ f.sum (fun i k => (k : ℝ) * w i) ^ 2 := by
  rw [sum_mul_eq_sum_sigma f (fun i => w i ^ 2), sum_mul_eq_sum_sigma f w]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => hw e.1

/-- For positive `w` and degree at least two, `Σ_i f i · w i ^ 2 < (Σ_i f i · w i) ^ 2`. -/
theorem sum_mul_sq_lt_sq_sum_mul (f : ι →₀ ℕ) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hf : 2 ≤ f.degree) :
    f.sum (fun i k => (k : ℝ) * w i ^ 2) < f.sum (fun i k => (k : ℝ) * w i) ^ 2 := by
  have e1 : f.sum (fun i k => (k : ℝ) * w i) = ∑ i : f.support, (f i : ℝ) * w i :=
    (Finset.sum_coe_sort f.support fun i => (f i : ℝ) * w i).symm
  have e2 : f.sum (fun i k => (k : ℝ) * w i ^ 2) = ∑ i : f.support, (f i : ℝ) * w i ^ 2 :=
    (Finset.sum_coe_sort f.support fun i => (f i : ℝ) * w i ^ 2).symm
  rw [e1, e2]
  refine Finset.sum_mul_sq_lt_sq_sum_mul (fun i : f.support => f i) (fun i => hw i) ?_
  rw [Finsupp.degree_apply] at hf
  rwa [Finset.sum_coe_sort f.support fun i => f i]

/-- At degree at most one the product is exactly `1 − Σ_i f i · a i`. -/
theorem prod_pow_one_sub_eq_of_degree_le_one (f : ι →₀ ℕ) (hf : f.degree ≤ 1) (a : ι → ℝ) :
    f.prod (fun i k => (1 - a i) ^ k) = 1 - f.sum (fun i k => (k : ℝ) * a i) := by
  rw [prod_pow_eq_prod_sigma, sum_mul_eq_sum_sigma]
  have hcard : Fintype.card (Σ i : f.support, Fin (f i)) ≤ 1 := by
    rw [card_sigma_eq_degree]; exact hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h1
    rw [Fintype.prod_unique, Fintype.sum_unique]

/-- **The pair term is locally Lipschitz**: if `|w i − v i| ≤ δ`, `|w i| ≤ W` and `|v i| ≤ W` at
every index, then `(s_w ^ 2 − q_w)` and `(s_v ^ 2 − q_v)` differ by at most
`2 W δ (degree + 1) ^ 2`. Here `f` is a count vector, `δ` and `W` are nonnegative,
`s_w = Σ_i f i · w i` and `q_w = Σ_i f i · w i ^ 2`, and `s_v`, `q_v` are the same for `v`. -/
theorem abs_sq_sum_sub_sum_sq_sub_le (f : ι →₀ ℕ) {w v : ι → ℝ} {δ W : ℝ} (hδ0 : 0 ≤ δ)
    (hW0 : 0 ≤ W) (hδ : ∀ i, |w i - v i| ≤ δ) (hw : ∀ i, |w i| ≤ W) (hv : ∀ i, |v i| ≤ W) :
    |(f.sum (fun i k => (k : ℝ) * w i) ^ 2 - f.sum (fun i k => (k : ℝ) * w i ^ 2)) -
        (f.sum (fun i k => (k : ℝ) * v i) ^ 2 - f.sum (fun i k => (k : ℝ) * v i ^ 2))| ≤
      2 * W * δ * ((f.degree : ℝ) + 1) ^ 2 := by
  rw [sum_mul_eq_sum_sigma f (fun i => w i ^ 2), sum_mul_eq_sum_sigma f w,
    sum_mul_eq_sum_sigma f (fun i => v i ^ 2), sum_mul_eq_sum_sigma f v, ← card_sigma_eq_degree]
  set E := Σ i : f.support, Fin (f i)
  set d : ℝ := (Fintype.card E : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set A := ∑ e : E, w e.1
  set B := ∑ e : E, v e.1
  have hAB : |A - B| ≤ d * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e : E, |w e.1 - v e.1| ≤ ∑ _e : E, δ := Finset.sum_le_sum fun e _ => hδ e.1
      _ = d * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hApB : |A + B| ≤ d * (2 * W) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e : E, |w e.1 + v e.1| ≤ ∑ _e : E, 2 * W :=
          Finset.sum_le_sum fun e _ => (abs_add_le _ _).trans (by linarith [hw e.1, hv e.1])
      _ = d * (2 * W) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hQ : |∑ e : E, w e.1 ^ 2 - ∑ e : E, v e.1 ^ 2| ≤ d * (2 * W * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e : E, |w e.1 ^ 2 - v e.1 ^ 2| ≤ ∑ _e : E, 2 * W * δ := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [sq_sub_sq, abs_mul]
          have h1 : |w e.1 + v e.1| ≤ 2 * W := (abs_add_le _ _).trans (by linarith [hw e.1, hv e.1])
          calc |w e.1 + v e.1| * |w e.1 - v e.1| ≤ (2 * W) * δ :=
                mul_le_mul h1 (hδ e.1) (abs_nonneg _) (by linarith)
            _ = 2 * W * δ := rfl
      _ = d * (2 * W * δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : (A ^ 2 - ∑ e : E, w e.1 ^ 2) - (B ^ 2 - ∑ e : E, v e.1 ^ 2) =
      (A - B) * (A + B) - (∑ e : E, w e.1 ^ 2 - ∑ e : E, v e.1 ^ 2) := by ring
  rw [e]
  calc |(A - B) * (A + B) - (∑ e : E, w e.1 ^ 2 - ∑ e : E, v e.1 ^ 2)|
      ≤ |A - B| * |A + B| + |∑ e : E, w e.1 ^ 2 - ∑ e : E, v e.1 ^ 2| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (d * δ) * (d * (2 * W)) + d * (2 * W * δ) := by
        gcongr
    _ ≤ 2 * W * δ * (d + 1) ^ 2 := by
        have : 0 ≤ W * δ := mul_nonneg hW0 hδ0
        nlinarith [mul_nonneg this hd0, mul_nonneg this (mul_nonneg hd0 hd0)]

end Finsupp

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

/-- With countably many types, every real function of the offspring vector of a mark is
measurable in the mark. -/
theorem MeasurableChildren.measurable_comp [Countable V] (hc : MeasurableChildren c) (R : V)
    (G : (V →₀ ℕ) → ℝ) : Measurable fun x : P R => G (c R x) :=
  measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R id)
    (F := fun f (_ : P R) => G f) fun _ => measurable_const

/-- A bounded real function of the offspring vector is integrable against a finite law. -/
theorem MeasurableChildren.integrable_comp [Countable V] (hc : MeasurableChildren c)
    (μ : ∀ R, Measure (P R)) [∀ R, IsFiniteMeasure (μ R)] (R : V) {G : (V →₀ ℕ) → ℝ} {C : ℝ}
    (hG : ∀ x : P R, |G (c R x)| ≤ C) : Integrable (fun x => G (c R x)) (μ R) :=
  Integrable.of_bound (hc.measurable_comp R G).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG x)

variable (c) in
/-- The **second derivative of the tree system at `𝟙` as a quadratic form**,
`𝔉″_R(𝟙)[w, w] = ∫ ((Σ_S c_S w_S) ^ 2 − Σ_S c_S w_S ^ 2) dμ_R(x)`, `c_S = c R x S`: the mean of the
sum, over the ordered pairs of distinct children of a type-`R` node, of the products of their
`w`-values, twice `𝔼_R Σ_{i < j} w(ξ_i) w(ξ_j)`. JUNK VALUE: `0` when the integrand is not
integrable (the Bochner convention). -/
def hessianOne (μ : ∀ R, Measure (P R)) (w : V → ℝ) (R : V) : ℝ :=
  ∫ x, ((c R x).sum (fun S k => (k : ℝ) * w S) ^ 2 -
    (c R x).sum fun S k => (k : ℝ) * w S ^ 2) ∂μ R

/-- **The quadratic form is homogeneous of degree two**: `𝔉″_R(𝟙)[t w, t w] = t ^ 2 · 𝔉″_R(𝟙)[w, w]`
for every real `t`. -/
theorem hessianOne_smul (μ : ∀ R, Measure (P R)) (t : ℝ) (w : V → ℝ) (R : V) :
    hessianOne c μ (t • w) R = t ^ 2 * hessianOne c μ w R := by
  rw [hessianOne, hessianOne, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  have h1 : ∑ S ∈ (c R x).support, ((c R x) S : ℝ) * (t * w S) =
      t * ∑ S ∈ (c R x).support, ((c R x) S : ℝ) * w S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  have h2 : ∑ S ∈ (c R x).support, ((c R x) S : ℝ) * (t * w S) ^ 2 =
      t ^ 2 * ∑ S ∈ (c R x).support, ((c R x) S : ℝ) * w S ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1, h2]
  ring

section Expansion

variable [Countable V] (hc : MeasurableChildren c) {μ : ∀ R, Measure (P R)}
  [∀ R, IsProbabilityMeasure (μ R)] {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)

include hc in
/-- **The tree system read in real numbers**: for `z ∈ [0, 1]^V`, the real integral
`∫ Π_S z_S ^ c_S dμ_R` is the tree system at `z`, read through `ENNReal.toReal`. Here every `μ R` is
a probability law. -/
theorem integral_prod_pow_eq_toReal_weightedGenFun {z : V → ℝ} (hz0 : ∀ S, 0 ≤ z S)
    (hz1 : ∀ S, z S ≤ 1) (R : V) :
    ∫ x, (c R x).prod (fun S k => z S ^ k) ∂μ R =
      (weightedGenFun c μ 1 (fun S => ENNReal.ofReal (z S)) R).toReal := by
  have hint : Integrable (fun x => (c R x).prod (fun S k => z S ^ k)) (μ R) :=
    hc.integrable_comp μ R (G := fun f => f.prod fun S k => z S ^ k) (C := 1) fun x => by
      obtain ⟨h0, h1⟩ := finsuppProd_pow_mem_Icc hz0 hz1 (c R x)
      rw [abs_of_nonneg h0]; exact h1
  have e : ∀ x, (c R x).prod (fun S k => ENNReal.ofReal (z S) ^ k) =
      ENNReal.ofReal ((c R x).prod fun S k => z S ^ k) := by
    intro x
    rw [Finsupp.prod, Finsupp.prod, ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hz0 S) _]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (hz0 S) _).symm
  rw [weightedGenFun_apply]
  simp only [Pi.one_apply, one_mul, e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => (finsuppProd_pow_mem_Icc hz0 hz1 (c R x)).1),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (finsuppProd_pow_mem_Icc hz0 hz1 (c R x)).1)]

include hc hbd in
/-- The count-weighted sum `Σ_S c_S y_S` of a bounded nonnegative vector is integrable. Here every
`μ R` is a probability law and every offspring vector has degree at most `bd`. -/
theorem integrable_sum_mul {y : V → ℝ} {B : ℝ} (hy0 : ∀ S, 0 ≤ y S) (hyB : ∀ S, y S ≤ B)
    (R : V) : Integrable (fun x => (c R x).sum fun S k => (k : ℝ) * y S) (μ R) :=
  hc.integrable_comp μ R (G := fun f => f.sum fun S k => (k : ℝ) * y S) (C := bd * B) fun x => by
    rw [abs_of_nonneg (Finsupp.sum_mul_nonneg _ hy0)]
    refine (Finsupp.sum_mul_le_degree_mul _ hyB).trans ?_
    have hB : 0 ≤ B := (hy0 R).trans (hyB R)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hB

include hc hbd in
/-- **The mean kernel on a bounded nonnegative vector**: `(M y)(R) = ∫ Σ_S c_S y_S dμ_R`, read in
`[0, ∞]`. Here every `μ R` is a probability law and every offspring vector has degree at most `bd`.
-/
theorem meanKernel_smul_ofReal_apply {y : V → ℝ} {B : ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyB : ∀ S, y S ≤ B) (R : V) :
    (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • fun S => ENNReal.ofReal (y S)) R =
      ENNReal.ofReal (∫ x, (c R x).sum (fun S k => (k : ℝ) * y S) ∂μ R) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sum_mul hc hbd hy0 hyB R)
    (ae_of_all _ fun x => Finsupp.sum_mul_nonneg _ hy0), NonnegKernel.smul_apply]
  simp_rw [meanKernel_offspringLaw_apply μ hc]
  have hm : ∀ S, Measurable fun x : P R => (c R x S : ℝ≥0∞) := fun S =>
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp (hc R S)
  calc ∑' S, (∫⁻ x, (c R x S : ℝ≥0∞) ∂μ R) * ENNReal.ofReal (y S)
      = ∑' S, ∫⁻ x, (c R x S : ℝ≥0∞) * ENNReal.ofReal (y S) ∂μ R :=
        tsum_congr fun S => (lintegral_mul_const _ (hm S)).symm
    _ = ∫⁻ x, ∑' S, (c R x S : ℝ≥0∞) * ENNReal.ofReal (y S) ∂μ R :=
        (lintegral_tsum fun S => ((hm S).mul_const _).aemeasurable).symm
    _ = _ := by
        refine lintegral_congr fun x => ?_
        rw [tsum_eq_sum (s := (c R x).support) fun S hS => by
          rw [Finsupp.notMem_support_iff.1 hS, Nat.cast_zero, zero_mul], Finsupp.sum,
          ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

include hc hbd in
/-- **The mean kernel acting on real vectors**: for a bounded nonnegative `y`,
`(M y)(R) = ∫ Σ_S c_S y_S dμ_R`. Here every `μ R` is a probability law and every offspring vector
has degree at most `bd`. -/
theorem realAction_meanKernel_eq_integral {y : V → ℝ} {B : ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyB : ∀ S, y S ≤ B) (R : V) :
    NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R =
      ∫ x, (c R x).sum (fun S k => (k : ℝ) * y S) ∂μ R := by
  have hfin : ∀ R, (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) •
      fun S => ENNReal.ofReal (y S)) R ≠ ⊤ := fun R => by
    rw [meanKernel_smul_ofReal_apply hc hbd hy0 hyB R]; exact ENNReal.ofReal_ne_top
  have h := congrFun (NonnegKernel.realAction_toReal hfin) R
  simp only [ENNReal.toReal_ofReal (hy0 _)] at h
  rw [h, meanKernel_smul_ofReal_apply hc hbd hy0 hyB R,
    ENNReal.toReal_ofReal (integral_nonneg fun x => Finsupp.sum_mul_nonneg _ hy0)]

include hc hbd in
/-- **The tree system below its tangent**: for `y ∈ [0, 1]^V`,
`1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R ≤ (M y)(R)`. Here every `μ R` is a probability law and every
offspring vector has degree at most `bd`. -/
theorem one_sub_integral_prod_le_realAction {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (R : V) :
    1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R ≤
      NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R := by
  have hz0 : ∀ S, 0 ≤ 1 - y S := fun S => by linarith [hy1 S]
  have hz1 : ∀ S, 1 - y S ≤ 1 := fun S => by linarith [hy0 S]
  have hint : Integrable (fun x => (c R x).prod (fun S k => (1 - y S) ^ k)) (μ R) :=
    hc.integrable_comp μ R (G := fun f => f.prod fun S k => (1 - y S) ^ k) (C := 1) fun x => by
      obtain ⟨h0, h1⟩ := finsuppProd_pow_mem_Icc hz0 hz1 (c R x)
      rw [abs_of_nonneg h0]; exact h1
  rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R, sub_le_iff_le_add,
    ← integral_add (integrable_sum_mul hc hbd hy0 hy1 R) hint]
  calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂μ R := by simp
    _ ≤ _ := integral_mono (integrable_const 1)
        ((integrable_sum_mul hc hbd hy0 hy1 R).add hint) fun x => by
          have := Finsupp.one_sub_prod_pow_one_sub_le (c R x) hy0 hy1
          simp only [Pi.add_apply]; linarith

include hc in
/-- The product `Π_S (1 − y_S) ^ c_S` is integrable for `y ∈ [0, 1]^V`. Here every `μ R` is a
probability law. -/
theorem integrable_prod_one_sub {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    Integrable (fun x => (c R x).prod (fun S k => (1 - y S) ^ k)) (μ R) := by
  have hz0 : ∀ S, 0 ≤ 1 - y S := fun S => by linarith [hy1 S]
  have hz1 : ∀ S, 1 - y S ≤ 1 := fun S => by linarith [hy0 S]
  exact hc.integrable_comp μ R (G := fun f => f.prod fun S k => (1 - y S) ^ k) (C := 1)
    fun x => by
      obtain ⟨h0, h1⟩ := finsuppProd_pow_mem_Icc hz0 hz1 (c R x)
      rw [abs_of_nonneg h0]; exact h1

include hc hbd in
/-- The pair term `(Σ_S c_S w_S) ^ 2 − Σ_S c_S w_S ^ 2` of a bounded nonnegative vector is
integrable. Here every `μ R` is a probability law and every offspring vector has degree at most
`bd`. -/
theorem integrable_pairTerm {w : V → ℝ} {W : ℝ} (hw0 : ∀ S, 0 ≤ w S) (hwW : ∀ S, w S ≤ W)
    (R : V) :
    Integrable (fun x => (c R x).sum (fun S k => (k : ℝ) * w S) ^ 2 -
      (c R x).sum fun S k => (k : ℝ) * w S ^ 2) (μ R) :=
  hc.integrable_comp μ R (G := fun f => f.sum (fun S k => (k : ℝ) * w S) ^ 2 -
      f.sum fun S k => (k : ℝ) * w S ^ 2) (C := (bd * W) ^ 2) fun x => by
    have h1 := Finsupp.sum_mul_sq_le_sq_sum_mul (c R x) hw0
    have h2 : 0 ≤ (c R x).sum fun S k => (k : ℝ) * w S ^ 2 :=
      Finsupp.sum_mul_nonneg _ fun S => sq_nonneg _
    have h3 := Finsupp.sum_mul_le_degree_mul (c R x) hwW
    have h4 := Finsupp.sum_mul_nonneg (c R x) hw0
    have hW : 0 ≤ W := (hw0 R).trans (hwW R)
    have h5 : ((c R x).degree : ℝ) * W ≤ bd * W :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hW
    rw [abs_of_nonneg (by linarith)]
    nlinarith

omit [Countable V] [∀ R, IsProbabilityMeasure (μ R)] in
/-- `𝔉″_R(𝟙)[w, w] ≥ 0` for a nonnegative `w`. Here every `μ R` is a probability law. -/
theorem hessianOne_nonneg {w : V → ℝ} (hw0 : ∀ S, 0 ≤ w S) (R : V) :
    0 ≤ hessianOne c μ w R :=
  integral_nonneg fun x => sub_nonneg.2 (Finsupp.sum_mul_sq_le_sq_sum_mul (c R x) hw0)

include hc hbd in
/-- `𝔉″_R(𝟙)[w, w] ≤ (bd σ) ^ 2` for `0 ≤ w ≤ σ`. Here every `μ R` is a probability law and every
offspring vector has degree at most `bd`. -/
theorem hessianOne_le {w : V → ℝ} {σ : ℝ} (hw0 : ∀ S, 0 ≤ w S) (hwσ : ∀ S, w S ≤ σ) (R : V) :
    hessianOne c μ w R ≤ (bd * σ) ^ 2 := by
  have hσ : 0 ≤ σ := (hw0 R).trans (hwσ R)
  calc hessianOne c μ w R ≤ ∫ _x, (bd * σ) ^ 2 ∂μ R :=
        integral_mono (integrable_pairTerm hc hbd hw0 hwσ R) (integrable_const _) fun x => by
          have h2 : 0 ≤ (c R x).sum fun S k => (k : ℝ) * w S ^ 2 :=
            Finsupp.sum_mul_nonneg _ fun S => sq_nonneg _
          have h3 := Finsupp.sum_mul_le_degree_mul (c R x) hwσ
          have h4 := Finsupp.sum_mul_nonneg (c R x) hw0
          have h5 : ((c R x).degree : ℝ) * σ ≤ bd * σ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hσ
          simp only
          nlinarith
    _ = (bd * σ) ^ 2 := by simp

include hc hbd in
/-- **The quadratic form is locally Lipschitz**: for `0 ≤ w, v ≤ W` with `|w − v| ≤ δ`,
`|𝔉″_R(𝟙)[w, w] − 𝔉″_R(𝟙)[v, v]| ≤ 2 W δ (bd + 1) ^ 2`. Here every `μ R` is a probability law and
every offspring vector has degree at most `bd`. -/
theorem abs_hessianOne_sub_le {w v : V → ℝ} {W δ : ℝ} (hw0 : ∀ S, 0 ≤ w S)
    (hwW : ∀ S, w S ≤ W) (hv0 : ∀ S, 0 ≤ v S) (hvW : ∀ S, v S ≤ W)
    (hδ : ∀ S, |w S - v S| ≤ δ) (R : V) :
    |hessianOne c μ w R - hessianOne c μ v R| ≤ 2 * W * δ * ((bd : ℝ) + 1) ^ 2 := by
  have hW : 0 ≤ W := (hw0 R).trans (hwW R)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ R)
  rw [hessianOne, hessianOne, ← integral_sub (integrable_pairTerm hc hbd hw0 hwW R)
    (integrable_pairTerm hc hbd hv0 hvW R)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := μ R) (C := 2 * W * δ * ((bd : ℝ) + 1) ^ 2)
    (ae_of_all _ fun x => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  refine (Finsupp.abs_sq_sum_sub_sum_sq_sub_le (c R x) hδ0 hW hδ
    (fun S => by rw [abs_of_nonneg (hw0 S)]; exact hwW S)
    (fun S => by rw [abs_of_nonneg (hv0 S)]; exact hvW S)).trans ?_
  have : ((c R x).degree : ℝ) ≤ bd := by exact_mod_cast hbd R x
  gcongr

include hc in
/-- `∫ (1 − Π) = 1 − ∫ Π` for the product at `𝟙 − y`, `y ∈ [0, 1]^V`. Here every `μ R` is a
probability law. -/
theorem integral_one_sub_prod {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (R : V) :
    ∫ x, (1 - (c R x).prod (fun S k => (1 - y S) ^ k)) ∂μ R =
      1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R := by
  rw [integral_sub (integrable_const 1) (integrable_prod_one_sub hc hy0 hy1 R)]
  simp

include hc hbd in
/-- **The tree system above its tangent, to second order**: for `y ∈ [0, 1]^V` with `y ≤ σ`,
`(1 − bd σ / 2) (M y)(R) ≤ 1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R`. Here every `μ R` is a probability law
and every offspring vector has degree at most `bd`. -/
theorem mul_realAction_le_one_sub_integral_prod {y : V → ℝ} {σ : ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (hyσ : ∀ S, y S ≤ σ) (R : V) :
    (1 - bd * σ / 2) *
        NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R ≤
      1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R := by
  have hσ : 0 ≤ σ := (hy0 R).trans (hyσ R)
  rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R, ← integral_const_mul,
    ← integral_one_sub_prod hc hy0 hy1 R]
  refine integral_mono ((integrable_sum_mul hc hbd hy0 hy1 R).const_mul _)
    ((integrable_const 1).sub (integrable_prod_one_sub hc hy0 hy1 R)) fun x => ?_
  have h1 := Finsupp.prod_pow_one_sub_le (c R x) hy0 hy1
  have h3 := Finsupp.sum_mul_le_degree_mul (c R x) hyσ
  have h4 := Finsupp.sum_mul_nonneg (c R x) hy0
  have h5 : ((c R x).degree : ℝ) * σ ≤ bd * σ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hσ
  simp only
  nlinarith

include hc hbd in
/-- **The tree system against the degree bound**: for `y ∈ [0, 1]^V`,
`(M y)(R) ≤ bd (1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R)`. Here every `μ R` is a probability law and every
offspring vector has degree at most `bd`. -/
theorem realAction_le_mul_one_sub_integral_prod {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (R : V) :
    NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R ≤
      bd * (1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R) := by
  rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R, ← integral_one_sub_prod hc hy0 hy1 R,
    ← integral_const_mul]
  refine integral_mono (integrable_sum_mul hc hbd hy0 hy1 R)
    (((integrable_const 1).sub (integrable_prod_one_sub hc hy0 hy1 R)).const_mul _) fun x => ?_
  have h1 := Finsupp.sum_mul_le_degree_mul_one_sub_prod (c R x) hy0 hy1
  have h2 : 0 ≤ 1 - (c R x).prod (fun S k => (1 - y S) ^ k) := by
    have := (finsuppProd_pow_mem_Icc (fun S => by linarith [hy1 S] : ∀ S, 0 ≤ 1 - y S)
      (fun S => by linarith [hy0 S]) (c R x)).2
    linarith
  have h5 : ((c R x).degree : ℝ) ≤ bd := by exact_mod_cast hbd R x
  exact h1.trans (mul_le_mul_of_nonneg_right h5 h2)

include hc hbd in
/-- **The second-order expansion of the tree system at `𝟙`**: for `y ∈ [0, 1]^V` with `y ≤ σ`,
`|1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R − (M y)(R) + ½ 𝔉″_R(𝟙)[y, y]| ≤ (bd σ) ^ 3`. Here every `μ R` is a
probability law and every offspring vector has degree at most `bd`. -/
theorem abs_one_sub_integral_prod_sub_le {y : V → ℝ} {σ : ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (hyσ : ∀ S, y S ≤ σ) (R : V) :
    |1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R -
        NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R +
          hessianOne c μ y R / 2| ≤ (bd * σ) ^ 3 := by
  have hσ : 0 ≤ σ := (hy0 R).trans (hyσ R)
  have hP := integrable_prod_one_sub (μ := μ) hc hy0 hy1 R
  have hs := integrable_sum_mul (μ := μ) hc hbd hy0 hy1 R
  have hh := integrable_pairTerm (μ := μ) hc hbd hy0 hy1 R
  have e : 1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R -
      NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R +
        hessianOne c μ y R / 2 =
      -∫ x, ((c R x).prod (fun S k => (1 - y S) ^ k) -
        (1 - (c R x).sum (fun S k => (k : ℝ) * y S) +
          ((c R x).sum (fun S k => (k : ℝ) * y S) ^ 2 -
            (c R x).sum fun S k => (k : ℝ) * y S ^ 2) / 2)) ∂μ R := by
    have h3 : Integrable (fun x => 1 - (c R x).sum (fun S k => (k : ℝ) * y S)) (μ R) :=
      (integrable_const 1).sub hs
    have h4 : Integrable (fun x => ((c R x).sum (fun S k => (k : ℝ) * y S) ^ 2 -
        (c R x).sum fun S k => (k : ℝ) * y S ^ 2) / 2) (μ R) := hh.div_const 2
    have h2 : Integrable (fun x => 1 - (c R x).sum (fun S k => (k : ℝ) * y S) +
        ((c R x).sum (fun S k => (k : ℝ) * y S) ^ 2 -
          (c R x).sum fun S k => (k : ℝ) * y S ^ 2) / 2) (μ R) := h3.add h4
    rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R, hessianOne,
      integral_sub hP h2, integral_add h3 h4, integral_sub (integrable_const 1) hs, integral_div]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [e, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := μ R) (C := (bd * σ) ^ 3)
    (ae_of_all _ fun x => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  refine (Finsupp.abs_prod_pow_one_sub_sub_le (c R x) hy0 hy1).trans ?_
  have h3 := Finsupp.sum_mul_le_degree_mul (c R x) hyσ
  have h4 := Finsupp.sum_mul_nonneg (c R x) hy0
  have h5 : ((c R x).degree : ℝ) * σ ≤ bd * σ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hσ
  exact pow_le_pow_left₀ h4 (h3.trans h5) 3

include hc hbd in
/-- **No pairs, no curvature**: if `𝔉″_R(𝟙)[v, v] = 0` at a bounded positive `v` (almost surely a
type-`R` node has at most one child), then `1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R = (M y)(R)` for every
`y ∈ [0, 1]^V`. Here every `μ R` is a probability law and every offspring vector has degree at most
`bd`. -/
theorem one_sub_integral_prod_eq_realAction_of_hessianOne_eq_zero {v : V → ℝ} {W : ℝ}
    (hv0 : ∀ S, 0 < v S) (hvW : ∀ S, v S ≤ W) {R : V} (hR : hessianOne c μ v R = 0)
    {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) :
    1 - ∫ x, (c R x).prod (fun S k => (1 - y S) ^ k) ∂μ R =
      NonnegKernel.realAction (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) y R := by
  have hv0' : ∀ S, 0 ≤ v S := fun S => (hv0 S).le
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.2 (Finsupp.sum_mul_sq_le_sq_sum_mul (c R x) hv0'))
    (integrable_pairTerm (μ := μ) hc hbd hv0' hvW R)).1 hR
  have hdeg : ∀ᵐ x ∂μ R, (c R x).degree ≤ 1 := hae.mono fun x hx => by
    by_contra h
    have := Finsupp.sum_mul_sq_lt_sq_sum_mul (c R x) hv0 (by omega)
    simp only [Pi.zero_apply] at hx
    linarith
  rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R, ← integral_one_sub_prod hc hy0 hy1 R]
  refine integral_congr_ae (hdeg.mono fun x hx => ?_)
  simp only [Finsupp.prod_pow_one_sub_eq_of_degree_le_one _ hx, sub_sub_cancel]

end Expansion

end MarkedGaltonWatson
