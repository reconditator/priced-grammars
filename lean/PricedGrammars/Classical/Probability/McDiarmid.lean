/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.Star.Real


/-!
# McDiarmid's bounded-differences inequality

A real function on a product of independent coordinates that changes by at most `c i` when the
`i`-th coordinate alone is changed concentrates around its mean at rate
`2 · exp (-2 t² / ∑ i, c i ²)`. This is **McDiarmid's inequality** (also called the
bounded-differences inequality), stated here for a product `MeasureTheory.Measure.pi μ` of
probability measures on a *dependent* family `α : Fin n → Type u` of measurable spaces, with a
separate difference bound for each coordinate.

## Main definitions

* `ProbabilityTheory.BoundedDifferences.hybrid` — the hybrid sample `hybrid ω ω' k`, which follows
  `ω'` in the first `k` coordinates and `ω` in the rest. Interpolating between `ω` and `ω'` one
  coordinate at a time is what turns a bounded-differences hypothesis into a telescoping sum.

## Main results

All results below except `ProbabilityTheory.integral_pi_succ` and
`ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_abs_sub_le` take the difference hypothesis
`∀ ω i s, |f ω - f (Function.update ω i s)| ≤ c i`; the probabilistic ones take a measurable `f` and
probability measures `μ i`.

* `ProbabilityTheory.abs_sub_le_sum_of_boundedDifferences` — bounded differences control the
  whole oscillation of `f`: any two samples give values within `∑ i, c i` of each other (no
  measure involved).
* `ProbabilityTheory.integral_pi_succ` — for an integrable `g`, the integral
  against a product of `n + 1` probability laws as an iterated integral with the first coordinate
  outside.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_abs_sub_le` — Hoeffding's lemma by
  oscillation: on a probability space, an almost everywhere measurable function whose values
  differ by at most `c` has a sub-Gaussian centred version with parameter `c²/4`.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_boundedDifferences` — the centred function
  is sub-Gaussian with parameter `(∑ i, c i ²)/4`; by induction on the number of coordinates,
  peeling the first coordinate and applying Hoeffding's lemma to the outer average.
* `ProbabilityTheory.measure_sub_integral_ge_le_of_boundedDifferences` — the one-sided inequality
  `μ {f - E f ≥ t} ≤ exp (-2 t² / ∑ i, c i ²)`, for `t ≥ 0` and `∑ i, c i ² > 0`.
* `ProbabilityTheory.measure_abs_sub_integral_ge_le_of_boundedDifferences` — the two-sided
  inequality, with the factor `2`, for every `t ≥ 0` (when `∑ i, c i ² = 0` the bound reads `2`).
* `ProbabilityTheory.measure_abs_sub_integral_ge_le_of_unitDifferences` — the case `c i = 1`,
  with rate `2 · exp (-2 t² / n)`.

The file also carries three independent auxiliary statements: the Taylor-type bound
`Real.exp_le_one_add_add_sq_mul_exp_abs`; `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum₀`,
integrability of `exp (t · ∑ i ∈ s, X i)` for independent, almost-everywhere measurable variables
when each `exp (t · X i)`, `i ∈ s`, is integrable; and
`ProbabilityTheory.mgf_sub_integral_le_exp_sq`, a quadratic bound `exp (K t²)` on the moment
generating function of `X - E X`, under a probability measure, for an almost surely nonnegative `X`
with `E[e^{θX}] < ∞` and `θ > 0`, at `|t| ≤ θ/2`.

## Modeling decisions

* Each coordinate space `α i` carries a measurable structure and a probability measure `μ i`, and
  the sample is drawn from `Measure.pi μ` — that is, the coordinates are independent. Nothing else
  is assumed of the coordinate spaces: no topology, no countability, no standard-Borel hypothesis.
  The family `α : Fin n → Type u` may be dependent.
* The difference hypothesis is quantified over *all* replacements of a single coordinate,
  `|f ω - f (Function.update ω i s)| ≤ c i`, which is the standard hypothesis; it is not weakened
  to an almost-everywhere statement, because the induction takes sections at arbitrary points.
* No nonnegativity of `c` is assumed: it is forced by the difference hypothesis at `s = ω i`
  whenever the sample space is nonempty (`ProbabilityTheory.boundedDifferences_nonneg`), which
  it is under probability measures.
* The sub-Gaussian parameter is written `(∑ i, c i ^ 2).toNNReal / 4`, matching Mathlib's
  `ℝ≥0`-valued `ProbabilityTheory.HasSubgaussianMGF`; its coercion to `ℝ` is `(∑ i, c i ^ 2)/4`
  because a sum of squares is nonnegative.
* Tail bounds are stated in `ℝ≥0∞` as `Measure.pi μ {…} ≤ ENNReal.ofReal (…)`, with the mean
  written as the Bochner integral `∫ x, f x ∂(Measure.pi μ)`.

## Scope

* Only finitely many coordinates (`Fin n`) and product measures are covered; dependent sampling,
  martingale-difference versions and infinite products are not stated.
* The difference hypothesis must hold everywhere; a version with almost-everywhere or
  high-probability differences is not stated (a scope decision).
* The deviation bounds ask `f` to be measurable. The results are upper bounds on deviation
  probabilities (one-sided and two-sided); no lower bound on these probabilities is stated, and the
  constant `2` in the exponent is not claimed optimal.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989,
  London Math. Soc. Lecture Note Series 141, Cambridge University Press, 1989, 148–188.
* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Chapter 6.

## Tags

bounded differences, McDiarmid, concentration, subgaussian, Hoeffding
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

universe u

namespace ProbabilityTheory

namespace BoundedDifferences

variable {n : ℕ} {α : Fin n → Type u}

/-! ### Hybrids: walking from one sample to another one coordinate at a time -/

/-- The hybrid sample taking its first `k` coordinates from `ω'` and the remaining ones
from `ω`. -/
def hybrid (ω ω' : ∀ i, α i) (k : ℕ) : ∀ i, α i := fun i => if (i : ℕ) < k then ω' i else ω i

/-- No coordinate has been switched yet. -/
theorem hybrid_zero (ω ω' : ∀ i, α i) : hybrid ω ω' 0 = ω := by
  funext i
  simp [hybrid]

/-- All coordinates have been switched. -/
theorem hybrid_len (ω ω' : ∀ i, α i) : hybrid ω ω' n = ω' := by
  funext i
  simp [hybrid, i.isLt]

/-- One more step of the walk switches exactly one coordinate, the `k`-th, for `k < n`. -/
theorem hybrid_succ (ω ω' : ∀ i, α i) {k : ℕ} (hk : k < n) :
    hybrid ω ω' (k + 1) = Function.update (hybrid ω ω' k) ⟨k, hk⟩ (ω' ⟨k, hk⟩) := by
  funext i
  by_cases hi : i = (⟨k, hk⟩ : Fin n)
  · subst hi
    simp [hybrid]
  · rw [Function.update_of_ne hi]
    have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    simp only [hybrid]
    by_cases h1 : (i : ℕ) < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · have h2 : ¬ (i : ℕ) < k + 1 := by omega
      simp [h1, h2]

/-! ### Boundedness and integrability -/

/-- A bounded measurable function is integrable against a finite measure. -/
theorem integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- The exponential of a bounded measurable function is integrable against a finite measure. -/
theorem integrable_exp_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * g ω)) P := by
  refine integrable_of_bound (C := Real.exp (|t| * C)) (by fun_prop) fun ω => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc t * g ω ≤ |t * g ω| := le_abs_self _
    _ = |t| * |g ω| := abs_mul t (g ω)
    _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg t)

/-- A function bounded by `C` has an average bounded by `C`, under a probability measure. -/
theorem abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    |∫ ω, g ω ∂P| ≤ C := by
  have h : ‖∫ ω, g ω ∂P‖ ≤ C * P.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  simpa [Real.norm_eq_abs] using h

/-! ### Peeling the first coordinate -/

variable {β : Fin (n + 1) → Type u}

/-- Updating a coordinate of the tail is updating the corresponding coordinate of the whole. -/
theorem cons_update_succ (x : β 0) (y : ∀ j : Fin n, β j.succ) (j : Fin n) (s : β j.succ) :
    (Fin.cons x (Function.update y j s) : ∀ i, β i)
      = Function.update (Fin.cons x y) j.succ s := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
  · rw [Fin.cons_succ]
    by_cases h : i' = j
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h,
        Function.update_of_ne (fun hc => h (Fin.succ_injective n hc)), Fin.cons_succ]

/-- Changing the head is updating the zeroth coordinate of the whole. -/
theorem cons_update_zero (x x' : β 0) (y : ∀ j : Fin n, β j.succ) :
    (Fin.cons x' y : ∀ i, β i) = Function.update (Fin.cons x y) 0 x' := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [Fin.cons_zero, Function.update_self]
  · rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero i'), Fin.cons_succ]

variable [∀ i, MeasurableSpace (β i)]

/-- Assembling a sample from its head and tail is measurable. -/
theorem measurable_cons_uncurry :
    Measurable fun p : β 0 × (∀ j : Fin n, β j.succ) => (Fin.cons p.1 p.2 : ∀ i, β i) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · simpa using measurable_fst
  · simpa [Function.comp_def] using (measurable_pi_apply i').comp measurable_snd

/-- Assembling a sample from a fixed head and a varying tail is measurable. -/
theorem measurable_cons_right (x : β 0) :
    Measurable fun y : (∀ j : Fin n, β j.succ) => (Fin.cons x y : ∀ i, β i) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simpa using measurable_pi_apply i'

/-- The head-tail splitting of a sample, read through mathlib's measurable equivalence. -/
theorem piFinSuccAbove_symm_eq_cons
    (p : β 0 × (∀ j : Fin n, β j.succ)) :
    (MeasurableEquiv.piFinSuccAbove β 0).symm p = Fin.cons p.1 p.2 := by
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

end BoundedDifferences

open BoundedDifferences

variable {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]

omit [∀ i, MeasurableSpace (α i)] in
/-- **Bounded differences control the whole oscillation.** Two samples differ in at most `n`
coordinates, and switching the `i`-th moves the value by at most `c i`, so any two values of `f`
differ by at most `∑ i, c i`. -/
theorem abs_sub_le_sum_of_boundedDifferences {f : (∀ i, α i) → ℝ} {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i)
    (ω ω' : ∀ i, α i) : |f ω - f ω'| ≤ ∑ i, c i := by
  classical
  set d : ℕ → ℝ := fun k => if h : k < n then c ⟨k, h⟩ else 0 with hd
  have hsum : f ω - f ω'
      = ∑ k ∈ Finset.range n, (f (hybrid ω ω' k) - f (hybrid ω ω' (k + 1))) := by
    rw [Finset.sum_range_sub' (fun k => f (hybrid ω ω' k)) n, hybrid_zero, hybrid_len]
  have hdsum : ∑ k ∈ Finset.range n, d k = ∑ i, c i := by
    rw [← Fin.sum_univ_eq_sum_range d n]
    exact Finset.sum_congr rfl fun i _ => by simp [hd, i.isLt]
  rw [hsum, ← hdsum]
  calc |∑ k ∈ Finset.range n, (f (hybrid ω ω' k) - f (hybrid ω ω' (k + 1)))|
      ≤ ∑ k ∈ Finset.range n, |f (hybrid ω ω' k) - f (hybrid ω ω' (k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, d k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [hybrid_succ ω ω' hkn]
        simpa [hd, hkn] using hbd (hybrid ω ω' k) ⟨k, hkn⟩ (ω' ⟨k, hkn⟩)

omit [∀ i, MeasurableSpace (α i)] in
/-- A function with bounded differences on a nonempty sample space is bounded. -/
theorem exists_bound_of_boundedDifferences [Nonempty (∀ i, α i)] {f : (∀ i, α i) → ℝ}
    {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i) :
    ∃ C : ℝ, ∀ ω, |f ω| ≤ C := by
  obtain ⟨ω₀⟩ := ‹Nonempty (∀ i, α i)›
  refine ⟨|f ω₀| + ∑ i, c i, fun ω => ?_⟩
  have h₁ := abs_sub_le_sum_of_boundedDifferences hbd ω ω₀
  have h₂ : |f ω| - |f ω₀| ≤ |f ω - f ω₀| := abs_sub_abs_le_abs_sub _ _
  linarith

omit [∀ i, MeasurableSpace (α i)] in
/-- The difference bounds of a function with bounded differences are nonnegative, as soon as
there is a sample at all. -/
theorem boundedDifferences_nonneg [Nonempty (∀ i, α i)] {f : (∀ i, α i) → ℝ} {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i)
    (i : Fin n) : 0 ≤ c i := by
  obtain ⟨ω₀⟩ := ‹Nonempty (∀ i, α i)›
  have h := hbd ω₀ i (ω₀ i)
  rwa [Function.update_eq_self, sub_self, abs_zero] at h

/-- **Peeling the first coordinate.** The integral against a product of `n + 1` laws is the integral
over the first coordinate of the integral over the remaining `n`, for an integrable function. -/
theorem integral_pi_succ {β : Fin (n + 1) → Type u} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] {g : (∀ i, β i) → ℝ}
    (hg : Integrable g (Measure.pi μ)) :
    ∫ ω, g ω ∂(Measure.pi μ)
      = ∫ x, (∫ y, g (Fin.cons x y) ∂(Measure.pi fun j : Fin n => μ j.succ)) ∂(μ 0) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove β 0).symm
      ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))).symm
  have hint : Integrable (fun p : β 0 × (∀ j : Fin n, β j.succ) => g (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    exact congrArg g (piFinSuccAbove_symm_eq_cons p)
  calc ∫ ω, g ω ∂(Measure.pi μ)
      = ∫ p, g ((MeasurableEquiv.piFinSuccAbove β 0).symm p)
          ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := (hmp.integral_comp' g).symm
    _ = ∫ p : β 0 × (∀ j : Fin n, β j.succ), g (Fin.cons p.1 p.2)
          ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        exact congrArg g (piFinSuccAbove_symm_eq_cons p)
    _ = ∫ x, (∫ y, g (Fin.cons x y) ∂(Measure.pi fun j : Fin n => μ j.succ)) ∂(μ 0) :=
        integral_prod _ hint

/-! ### The sub-Gaussian estimate -/

/-- **Hoeffding's lemma by oscillation**: an almost everywhere measurable real function on a
probability space whose values at any two points differ by at most `c` has a sub-Gaussian centred
version, with parameter `c ^ 2 / 4`. -/
theorem hasSubgaussianMGF_sub_integral_of_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ} {c : ℝ} (hG : AEMeasurable G μ)
    (h : ∀ x x', |G x - G x'| ≤ c) :
    HasSubgaussianMGF (fun x => G x - ∫ x, G x ∂μ) (c.toNNReal ^ 2 / 4) μ := by
  obtain ⟨x₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (h x₀ x₀)
  -- the values lie in an interval of width `c`
  have hGrange : (Set.range G).Nonempty := ⟨G x₀, ⟨x₀, rfl⟩⟩
  have hGbdd : BddBelow (Set.range G) := by
    refine ⟨G x₀ - c, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h' := abs_le.mp (h x₀ x)
    linarith [h'.2]
  have hlb : ∀ x, sInf (Set.range G) ≤ G x := fun x => csInf_le hGbdd ⟨x, rfl⟩
  have hub : ∀ x, G x ≤ sInf (Set.range G) + c := by
    intro x
    have hle : G x - c ≤ sInf (Set.range G) := by
      refine le_csInf hGrange ?_
      rintro _ ⟨x', rfl⟩
      have h' := abs_le.mp (h x x')
      linarith [h'.2]
    linarith
  have hHoef := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := G)
    (a := sInf (Set.range G)) (b := sInf (Set.range G) + c) hG
    (Filter.Eventually.of_forall fun x => ⟨hlb x, hub x⟩)
  have hnn : ‖c‖₊ = c.toNNReal := by
    rw [Real.nnnorm_of_nonneg hc0, Real.toNNReal_of_nonneg hc0]
  have hc : ((‖sInf (Set.range G) + c - sInf (Set.range G)‖₊ / 2) ^ 2 : ℝ≥0)
      = c.toNNReal ^ 2 / 4 := by
    rw [add_sub_cancel_left, hnn, div_pow]
    norm_num
  rwa [hc] at hHoef

/-- The induction that carries the bounded-differences moment estimate
`ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_boundedDifferences`: a measurable `f` on a
product of probability laws that moves by at most `c i` when the `i`-th coordinate alone is changed
has, after centring, a sub-Gaussian moment generating function with parameter `(∑ i, c i ²)/4`. All
data of the statement is quantified inside, so that the inductive step may instantiate the
coordinate family, the laws, the function and the difference bounds afresh. Local to this file: the
public statement is the ordinary form. -/
private theorem hasSubgaussianMGF_sub_integral_of_boundedDifferences_aux (n : ℕ) :
    ∀ {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)),
      (∀ i, IsProbabilityMeasure (μ i)) → ∀ (f : (∀ i, α i) → ℝ), Measurable f →
      ∀ c : Fin n → ℝ,
      (∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i) →
      HasSubgaussianMGF (fun ω => f ω - ∫ x, f x ∂(Measure.pi μ))
        ((∑ i, c i ^ 2).toNNReal / 4) (Measure.pi μ) := by
  induction n with
  | zero =>
    intro α inst μ hμ f _ c _
    have : ∀ i, IsProbabilityMeasure (μ i) := hμ
    have hpt : ∀ ω : ∀ i : Fin 0, α i, ω = fun i => i.elim0 := fun ω => funext fun i => i.elim0
    have hE : ∫ x, f x ∂(Measure.pi μ) = f (fun i => i.elim0) := by
      rw [show (∫ x, f x ∂(Measure.pi μ))
          = ∫ _x : ∀ i : Fin 0, α i, f (fun i => i.elim0) ∂(Measure.pi μ) from
        integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [hpt x])]
      simp
    have hzero : (fun ω : ∀ i : Fin 0, α i => f ω - ∫ x, f x ∂(Measure.pi μ)) = fun _ => 0 := by
      funext ω
      rw [hE, hpt ω, sub_self]
    rw [hzero]
    simp
  | succ n ih =>
    intro α inst μ hμ f hfm c hbd
    have : ∀ i, IsProbabilityMeasure (μ i) := hμ
    have hne : Nonempty (∀ i, α i) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
    have hcnn : ∀ i, 0 ≤ c i := boundedDifferences_nonneg hbd
    obtain ⟨C, hC⟩ := exists_bound_of_boundedDifferences hbd
    set ν : Measure (∀ j : Fin n, α j.succ) := Measure.pi fun j : Fin n => μ j.succ with hνdef
    have : IsProbabilityMeasure ν := by rw [hνdef]; infer_instance
    set E : ℝ := ∫ x, f x ∂(Measure.pi μ) with hEdef
    set G : α 0 → ℝ := fun x => ∫ y, f (Fin.cons x y) ∂ν with hGdef
    have hfint : Integrable f (Measure.pi μ) := integrable_of_bound hfm hC
    -- the sections have the tail difference bounds
    have hsec : ∀ x : α 0, ∀ (y : ∀ j : Fin n, α j.succ) (j : Fin n) (s : α j.succ),
        |f (Fin.cons x y) - f (Fin.cons x (Function.update y j s))| ≤ c j.succ := by
      intro x y j s
      rw [cons_update_succ]
      exact hbd _ _ _
    -- the conditional mean is measurable and bounded, with oscillation at most `c 0`
    have hGmeas : Measurable G := by
      have h : StronglyMeasurable fun p : α 0 × (∀ j : Fin n, α j.succ) => f (Fin.cons p.1 p.2) :=
        (hfm.comp measurable_cons_uncurry).stronglyMeasurable
      exact h.integral_prod_right'.measurable
    have hGC : ∀ x, |G x| ≤ C := fun x => abs_integral_le_of_abs_le fun y => hC _
    have hGbd : ∀ x x' : α 0, |G x - G x'| ≤ c 0 := by
      intro x x'
      have h1 : Integrable (fun y => f (Fin.cons x y)) ν :=
        integrable_of_bound (hfm.comp (measurable_cons_right x)) fun y => hC _
      have h2 : Integrable (fun y => f (Fin.cons x' y)) ν :=
        integrable_of_bound (hfm.comp (measurable_cons_right x')) fun y => hC _
      have hdiff : G x - G x' = ∫ y, (f (Fin.cons x y) - f (Fin.cons x' y)) ∂ν := by
        rw [hGdef, integral_sub h1 h2]
      rw [hdiff]
      refine abs_integral_le_of_abs_le fun y => ?_
      rw [cons_update_zero x x' y]
      exact hbd _ _ _
    have hGmean : ∫ x, G x ∂(μ 0) = E := by
      rw [hEdef, integral_pi_succ μ hfint]
    -- Hoeffding's lemma for the conditional mean
    have hHoef : HasSubgaussianMGF (fun x => G x - ∫ x, G x ∂(μ 0))
        ((c 0).toNNReal ^ 2 / 4) (μ 0) :=
      hasSubgaussianMGF_sub_integral_of_abs_sub_le hGmeas.aemeasurable hGbd
    have hbndE : ∀ ω : ∀ i, α i, |f ω - E| ≤ C + |E| := fun ω =>
      (abs_sub _ _).trans (by linarith [hC ω])
    -- the two coercions the estimate needs
    have hsum0 : (0 : ℝ) ≤ ∑ j : Fin n, c j.succ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcoeTail : (((∑ j : Fin n, c j.succ ^ 2).toNNReal / 4 : ℝ≥0) : ℝ)
        = (∑ j : Fin n, c j.succ ^ 2) / 4 := by
      push_cast [Real.coe_toNNReal _ hsum0]
      ring
    have hcoeAll : (((∑ i : Fin (n + 1), c i ^ 2).toNNReal / 4 : ℝ≥0) : ℝ)
        = (c 0 ^ 2 + ∑ j : Fin n, c j.succ ^ 2) / 4 := by
      have hsplit : (∑ i : Fin (n + 1), c i ^ 2) = c 0 ^ 2 + ∑ j : Fin n, c j.succ ^ 2 :=
        Fin.sum_univ_succ _
      have hnn : (0 : ℝ) ≤ c 0 ^ 2 + ∑ j : Fin n, c j.succ ^ 2 := by
        linarith [sq_nonneg (c 0), hsum0]
      rw [hsplit]
      push_cast [Real.coe_toNNReal _ hnn]
      ring
    have hcoeHead : (((c 0).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = c 0 ^ 2 / 4 := by
      push_cast [Real.coe_toNNReal _ (hcnn 0)]
      ring
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact integrable_exp_of_bound (g := fun ω => f ω - E) (C := C + |E|) (by fun_prop) hbndE t
    · have hintg : Integrable (fun ω => Real.exp (t * (f ω - E))) (Measure.pi μ) :=
        integrable_exp_of_bound (g := fun ω => f ω - E) (C := C + |E|) (by fun_prop) hbndE t
      have hIH : ∀ x : α 0, (∫ y, Real.exp (t * (f (Fin.cons x y) - G x)) ∂ν)
          ≤ Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) := by
        intro x
        have hsub := ih (fun j : Fin n => μ j.succ) (fun _ => inferInstance)
          (fun y => f (Fin.cons x y)) (hfm.comp (measurable_cons_right x))
          (fun j => c j.succ) (hsec x)
        have hm := hsub.mgf_le t
        rw [← hνdef] at hm
        have hGx : (∫ z, f (Fin.cons x z) ∂ν) = G x := rfl
        rw [hGx] at hm
        have hlhs : mgf (fun y => f (Fin.cons x y) - G x) ν t
            = ∫ y, Real.exp (t * (f (Fin.cons x y) - G x)) ∂ν := rfl
        rw [hlhs, hcoeTail] at hm
        exact hm
      have hprodint : Integrable
          (fun p : α 0 × (∀ j : Fin n, α j.succ) => Real.exp (t * (f (Fin.cons p.1 p.2) - E)))
          ((μ 0).prod ν) :=
        integrable_exp_of_bound (g := fun p : α 0 × (∀ j : Fin n, α j.succ) =>
          f (Fin.cons p.1 p.2) - E) (C := C + |E|)
          ((hfm.comp measurable_cons_uncurry).sub measurable_const) (fun p => hbndE _) t
      have hI1 : Integrable (fun x => ∫ y, Real.exp (t * (f (Fin.cons x y) - E)) ∂ν) (μ 0) :=
        hprodint.integral_prod_left
      have hI2 : Integrable (fun x => Real.exp (t * (G x - E))
          * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2)) (μ 0) :=
        (integrable_exp_of_bound (g := fun x => G x - E) (C := C + |E|) (by fun_prop)
          (fun x => (abs_sub _ _).trans (by linarith [hGC x])) t).mul_const _
      have hmgfG : (∫ x, Real.exp (t * (G x - E)) ∂(μ 0))
          ≤ Real.exp (c 0 ^ 2 / 4 * t ^ 2 / 2) := by
        have hm := hHoef.mgf_le t
        rw [hGmean] at hm
        have hlhs : mgf (fun x => G x - E) (μ 0) t
            = ∫ x, Real.exp (t * (G x - E)) ∂(μ 0) := rfl
        rw [hlhs, hcoeHead] at hm
        exact hm
      rw [hcoeAll]
      change (∫ ω, Real.exp (t * (f ω - E)) ∂(Measure.pi μ))
          ≤ Real.exp ((c 0 ^ 2 + ∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2)
      rw [integral_pi_succ μ hintg]
      calc ∫ x, (∫ y, Real.exp (t * (f (Fin.cons x y) - E)) ∂ν) ∂(μ 0)
          ≤ ∫ x, Real.exp (t * (G x - E))
              * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) ∂(μ 0) := by
            refine integral_mono hI1 hI2 fun x => ?_
            calc ∫ y, Real.exp (t * (f (Fin.cons x y) - E)) ∂ν
                = ∫ y, Real.exp (t * (G x - E))
                    * Real.exp (t * (f (Fin.cons x y) - G x)) ∂ν := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                  change Real.exp (t * (f (Fin.cons x y) - E))
                    = Real.exp (t * (G x - E)) * Real.exp (t * (f (Fin.cons x y) - G x))
                  rw [← Real.exp_add]
                  congr 1
                  ring
              _ = Real.exp (t * (G x - E)) * ∫ y, Real.exp (t * (f (Fin.cons x y) - G x)) ∂ν :=
                  integral_const_mul _ _
              _ ≤ Real.exp (t * (G x - E))
                    * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_left (hIH x) (Real.exp_pos _).le
        _ = (∫ x, Real.exp (t * (G x - E)) ∂(μ 0))
              * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) := integral_mul_const _ _
        _ ≤ Real.exp (c 0 ^ 2 / 4 * t ^ 2 / 2)
              * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hmgfG (Real.exp_pos _).le
        _ = Real.exp ((c 0 ^ 2 + ∑ j : Fin n, c j.succ ^ 2) / 4 * t ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring

/-- **The bounded-differences moment estimate.** A measurable function on a product of probability
laws whose value moves by at most `c i` when the `i`-th coordinate alone is changed has, after
centring, a sub-Gaussian moment generating function with parameter `(∑ i, c i ²)/4`. -/
theorem hasSubgaussianMGF_sub_integral_of_boundedDifferences (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hfm : Measurable f) {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i) :
    HasSubgaussianMGF (fun ω => f ω - ∫ x, f x ∂(Measure.pi μ))
      ((∑ i, c i ^ 2).toNNReal / 4) (Measure.pi μ) :=
  hasSubgaussianMGF_sub_integral_of_boundedDifferences_aux n μ (fun _ => inferInstance) f hfm c hbd

/-! ### The bounded-differences inequality -/

/-- **McDiarmid's inequality, one-sided.** A measurable function on a product of independent
coordinates whose value moves by at most `c i` when the `i`-th coordinate alone is changed exceeds
its mean by `t ≥ 0` with probability at most `exp (-2 t² / ∑ i, c i ²)`, provided
`0 < ∑ i, c i ²`. -/
theorem measure_sub_integral_ge_le_of_boundedDifferences (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hfm : Measurable f) {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i)
    (hc : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {ω | t ≤ f ω - ∫ x, f x ∂(Measure.pi μ)}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hX := hasSubgaussianMGF_sub_integral_of_boundedDifferences μ hfm hbd
  have hcoe : ((((∑ i, c i ^ 2).toNNReal / 4 : ℝ≥0)) : ℝ) = (∑ i, c i ^ 2) / 4 := by
    push_cast [Real.coe_toNNReal _ hc.le]
    ring
  have hexp : -t ^ 2 / (2 * ((((∑ i, c i ^ 2).toNNReal / 4 : ℝ≥0)) : ℝ))
      = -2 * t ^ 2 / (∑ i, c i ^ 2) := by
    rw [hcoe]
    field_simp
    ring
  have h1 := hX.measure_ge_le (ε := t) ht
  rw [hexp] at h1
  have hcast : Measure.pi μ {ω | t ≤ f ω - ∫ x, f x ∂(Measure.pi μ)}
      = ENNReal.ofReal ((Measure.pi μ).real {ω | t ≤ f ω - ∫ x, f x ∂(Measure.pi μ)}) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal h1

/-- **McDiarmid's inequality.** A measurable function on a product of independent coordinates whose
value moves by at most `c i` when the `i`-th coordinate alone is changed satisfies
`P (|f - E f| ≥ t) ≤ 2 · exp (-2 t² / ∑ i, c i ²)`.

No hypothesis on the coordinate spaces beyond their measurable structure is used: no countability,
no topology, no standard-Borel assumption. The degenerate case `∑ i, c i ² = 0` is included: the
bound then reads `2`, which is vacuous but true. -/
theorem measure_abs_sub_integral_ge_le_of_boundedDifferences (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hfm : Measurable f) {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {ω | t ≤ |f ω - ∫ x, f x ∂(Measure.pi μ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hsum0 : (0 : ℝ) ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hsum0 with hzero | hpos
  · refine le_trans prob_le_one ?_
    have hone : (1 : ℝ) ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
      rw [← hzero]
      norm_num
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hone
  · have hX := hasSubgaussianMGF_sub_integral_of_boundedDifferences μ hfm hbd
    have hXneg := hX.neg
    have hcoe : ((((∑ i, c i ^ 2).toNNReal / 4 : ℝ≥0)) : ℝ) = (∑ i, c i ^ 2) / 4 := by
      push_cast [Real.coe_toNNReal _ hsum0]
      ring
    have hexp : -t ^ 2 / (2 * ((((∑ i, c i ^ 2).toNNReal / 4 : ℝ≥0)) : ℝ))
        = -2 * t ^ 2 / (∑ i, c i ^ 2) := by
      rw [hcoe]
      field_simp
      ring
    have h1 := hX.measure_ge_le (ε := t) ht
    have h2 := hXneg.measure_ge_le (ε := t) ht
    rw [hexp] at h1 h2
    have hsub : {ω | t ≤ |f ω - ∫ x, f x ∂(Measure.pi μ)|}
        ⊆ {ω | t ≤ f ω - ∫ x, f x ∂(Measure.pi μ)}
          ∪ {ω | t ≤ (-fun ω => f ω - ∫ x, f x ∂(Measure.pi μ)) ω} := by
      intro ω hω
      have hω' : t ≤ |f ω - ∫ x, f x ∂(Measure.pi μ)| := hω
      rcases le_abs.mp hω' with h | h
      · exact Set.mem_union_left _ h
      · exact Set.mem_union_right _ h
    refine le_trans (measure_mono hsub) ?_
    refine le_trans (measure_union_le _ _) ?_
    have hcast : ∀ s : Set (∀ i, α i), Measure.pi μ s
        = ENNReal.ofReal ((Measure.pi μ).real s) := by
      intro s
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcast, hcast, show (2 : ℝ) * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)
        = Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) + Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) by ring,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)

/-- **The unit-difference case of McDiarmid's inequality**, recovered by taking every difference
bound equal to `1`: the tail rate is `2 · exp (-2 t² / n)`. Here every `μ i` is a probability law
and `0 ≤ t`. -/
theorem measure_abs_sub_integral_ge_le_of_unitDifferences (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hfm : Measurable f)
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {ω | t ≤ |f ω - ∫ x, f x ∂(Measure.pi μ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / n)) := by
  have h := measure_abs_sub_integral_ge_le_of_boundedDifferences μ hfm (c := fun _ => 1) hbd ht
  simpa using h

end ProbabilityTheory

namespace Real

open Filter Topology in
/-- The exponential lies below its first-order Taylor polynomial plus `x² e^{|x|}`. -/
theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) : Real.exp x ≤ (1 : ℝ) + x + x ^ (2 : ℕ) *
    Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hs : ∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ) = ((1 + x : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [hs, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at h
  have := (le_abs_self _).trans h
  rw [sq_abs] at this
  linarith

end Real

namespace ProbabilityTheory.iIndepFun

open Filter Topology in
/-- The exponential moment of a finite sum of independent variables is integrable when each
summand's is; almost-everywhere measurable variables suffice. -/
theorem integrable_exp_mul_sum₀ {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {ι : Type*} {X : ι → Ω → ℝ} {t : ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_meas : ∀ (i : ι), AEMeasurable (X i) μ) {s : Finset ι}
    (h_int : ∀ i ∈ s, MeasureTheory.Integrable (fun ω ↦ Real.exp (t * X i ω)) μ) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i) ω)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const _
  | insert i s hi_notin_s h_rec =>
    have h' : ∀ j ∈ s, Integrable (fun ω : Ω => Real.exp (t * X j ω)) μ := fun j hj =>
      h_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi_notin_s]
    refine IndepFun.integrable_exp_mul_add ?_ (h_int i (Finset.mem_insert_self _ _)) (h_rec h')
    exact (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi_notin_s).symm

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory

open Filter Topology in
/-- **A local quadratic bound on the moment generating function.** For a nonnegative variable
`X` with `E[e^{θX}] < ∞` (`θ > 0`) under a probability measure, the centred variable
`X - E[X]` has an integrable exponential moment at every `|t| ≤ θ/2`, and its moment generating
function there is at most `exp(K t²)` with `K = (8/θ²)·e^{θ E[X]}·E[e^{θX}]`. -/
theorem mgf_sub_integral_le_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h0 : ∀ᵐ (ω : Ω) ∂μ, (0 : ℝ) ≤ X ω) {θ : ℝ} (hθ : (0 : ℝ) < θ)
    (hint : MeasureTheory.Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) {t : ℝ}
    (ht : |t| ≤ θ / (2 : ℝ)) : MeasureTheory.Integrable (fun ω ↦ Real.exp (t * (X ω - ∫ (x : Ω), X x
    ∂μ))) μ ∧ ProbabilityTheory.mgf (fun ω ↦ X ω - ∫ (x : Ω), X x ∂μ) μ t ≤ Real.exp ((8 : ℝ) / θ ^
    (2 : ℕ) * Real.exp (θ * ∫ (x : Ω), X x ∂μ) * ProbabilityTheory.mgf X μ θ * t ^ (2 : ℕ)) := by
  have hXi : Integrable X μ := by
    refine (hint.div_const θ).mono' hX.aestronglyMeasurable ?_
    filter_upwards [h0] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω, le_div_iff₀ hθ]
    linarith [Real.add_one_le_exp (θ * X ω)]
  set m := ∫ x, X x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  set E := fun ω => Real.exp (θ * m) * Real.exp (θ * X ω) with hE
  have hEi : Integrable E μ := hint.const_mul _
  -- `θ |X - m| ≤ θ (X + m)`
  have habs : ∀ᵐ ω ∂μ, Real.exp (θ * |X ω - m|) ≤ E ω := by
    filter_upwards [h0] with ω hω
    change Real.exp _ ≤ Real.exp (θ * m) * Real.exp (θ * X ω)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : |X ω - m| ≤ X ω + m := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hmeasY : AEStronglyMeasurable (fun ω => Real.exp (t * (X ω - m))) μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((hX.sub_const m).const_mul t)).aestronglyMeasurable
  have htθ : |t| ≤ θ := ht.trans (by linarith)
  refine ⟨hEi.mono' hmeasY ?_, ?_⟩
  · filter_upwards [habs] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine le_trans (Real.exp_le_exp.mpr ?_) hω
    calc t * (X ω - m) ≤ |t * (X ω - m)| := le_abs_self _
      _ = |t| * |X ω - m| := abs_mul _ _
      _ ≤ θ * |X ω - m| := mul_le_mul_of_nonneg_right htθ (abs_nonneg _)
  · set K := 8 / θ ^ 2 * Real.exp (θ * m) * mgf X μ θ with hK
    -- the pointwise bound
    have hpt : ∀ᵐ ω ∂μ, Real.exp (t * (X ω - m)) ≤
        1 + t * (X ω - m) + t ^ 2 * (8 / θ ^ 2) * E ω := by
      filter_upwards [habs] with ω hω
      set y := X ω - m
      refine (Real.exp_le_one_add_add_sq_mul_exp_abs (t * y)).trans ?_
      have hu : 0 ≤ θ * |y| / 2 := by positivity
      have hq := Real.quadratic_le_exp_of_nonneg hu
      have hy2 : y ^ 2 ≤ 8 / θ ^ 2 * Real.exp (θ * |y| / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 0 ≤ 1 + θ * |y| / 2 := by positivity
        have hsq : y ^ 2 * θ ^ 2 = 4 * (θ * |y| / 2) ^ 2 := by
          rw [div_pow, mul_pow, sq_abs]; ring
        rw [hsq]
        nlinarith
      have hexp : Real.exp |t * y| ≤ Real.exp (θ * |y| / 2) := by
        rw [abs_mul]
        exact Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right ht (abs_nonneg y)
          linarith)
      have hsplit : Real.exp (θ * |y|) = Real.exp (θ * |y| / 2) * Real.exp (θ * |y| / 2) := by
        rw [← Real.exp_add]; ring_nf
      calc 1 + t * y + (t * y) ^ 2 * Real.exp |t * y|
          ≤ 1 + t * y + t ^ 2 * (y ^ 2 * Real.exp (θ * |y| / 2)) := by
            rw [mul_pow, mul_assoc]
            gcongr
        _ ≤ 1 + t * y + t ^ 2 * (8 / θ ^ 2 * Real.exp (θ * |y| / 2) *
              Real.exp (θ * |y| / 2)) := by
            gcongr
        _ = 1 + t * y + t ^ 2 * (8 / θ ^ 2) * Real.exp (θ * |y|) := by
            rw [hsplit]; ring
        _ ≤ 1 + t * y + t ^ 2 * (8 / θ ^ 2) * E ω := by gcongr
    have hYi : Integrable (fun ω => X ω - m) μ := hXi.sub (integrable_const m)
    have hRi : Integrable (fun ω => 1 + t * (X ω - m) + t ^ 2 * (8 / θ ^ 2) * E ω) μ :=
      ((integrable_const 1).add (hYi.const_mul t)).add (hEi.const_mul _)
    have hYint : Integrable (fun ω => Real.exp (t * (X ω - m))) μ := hEi.mono' hmeasY (by
      filter_upwards [habs] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine le_trans (Real.exp_le_exp.mpr ?_) hω
      calc t * (X ω - m) ≤ |t * (X ω - m)| := le_abs_self _
        _ = |t| * |X ω - m| := abs_mul _ _
        _ ≤ θ * |X ω - m| := mul_le_mul_of_nonneg_right htθ (abs_nonneg _))
    have hmean : ∫ ω, (X ω - m) ∂μ = 0 := by
      rw [integral_sub hXi (integrable_const m), integral_const, hm]
      simp
    have hEint : ∫ ω, E ω ∂μ = Real.exp (θ * m) * mgf X μ θ := by
      rw [hE, integral_const_mul]
      rfl
    calc mgf (fun ω => X ω - m) μ t
        = ∫ ω, Real.exp (t * (X ω - m)) ∂μ := rfl
      _ ≤ ∫ ω, (1 + t * (X ω - m) + t ^ 2 * (8 / θ ^ 2) * E ω) ∂μ :=
          integral_mono_ae hYint hRi hpt
      _ = 1 + K * t ^ 2 := by
          have e1 : ∫ ω, (1 + t * (X ω - m) + t ^ 2 * (8 / θ ^ 2) * E ω) ∂μ =
              ∫ ω, (1 + t * (X ω - m)) ∂μ + ∫ ω, t ^ 2 * (8 / θ ^ 2) * E ω ∂μ :=
            integral_add ((integrable_const 1).add (hYi.const_mul t)) (hEi.const_mul _)
          have e2 : ∫ ω, (1 + t * (X ω - m)) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, t * (X ω - m) ∂μ :=
            integral_add (integrable_const 1) (hYi.const_mul t)
          rw [e1, e2, integral_const_mul, integral_const_mul, hmean, hEint, integral_const]
          simp only [probReal_univ, smul_eq_mul, mul_one, mul_zero, add_zero, hK]
          ring
      _ ≤ Real.exp (K * t ^ 2) := by
          have := Real.add_one_le_exp (K * t ^ 2)
          linarith

end ProbabilityTheory
