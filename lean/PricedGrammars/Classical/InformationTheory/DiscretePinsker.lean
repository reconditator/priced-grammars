/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.InformationTheory.RelativeEntropy
import Mathlib.Probability.Moments.SubGaussian

/-!
# Pinsker's inequality for laws on a countable set

The relative entropy of two laws controls how differently they can charge an event: if
`KL(Q ‖ R) ≤ D` then `|Q(A) − R(A)| ≤ √(D/2)` for every event `A` (Pinsker's inequality; the total
variation distance is at most `√(D/2)`). The proof reduces to one coin. Coarse-graining the
outcomes to "in `A`" and "not in `A`" can only lower the relative entropy (the data-processing
inequality, proved in `DataProcessing`), and for two coins of biases `x`, `y` the relative entropy
is at least `2(x − y)²`. The coin bound comes from the Gibbs variational inequality at the
functional `c + t·[heads]`, the constant `c = −ln(1 − y + y e^t)` making the exponential moment one,
together with Hoeffding's lemma for one coin, `ln(1 − y + y e^t) ≤ y t + t²/8` (Mathlib's Hoeffding
lemma on the two-point law), at `t = 4(x − y)`.

## Main results

* `InformationTheory.log_one_sub_add_mul_exp_le` — Hoeffding's lemma for one coin.
* `InformationTheory.ofReal_two_mul_sq_le_klTerm_add` — Pinsker's inequality for one coin, in the
  integrand `InformationTheory.klTerm` (with its conventions at `0`).
* `InformationTheory.klTerm_add_klTerm_compl_le_discreteRelEntropy` — data processing at an
  event.
* `InformationTheory.abs_sub_le_sqrt_of_discreteRelEntropy_le` — Pinsker's inequality.

## Modeling decisions

* **The relative entropy is the total one** (`InformationTheory.discreteRelEntropy`, in
  `[0, ∞]`). The bound reads `KL ≤ ofReal D → |Q(A) − R(A)| ≤ √(D/2)`: an infinite relative
  entropy asserts nothing, and a negative `D` forces `Q(A) = R(A)`.
* **Countable outcomes with measurable points**, so every set is an event.

## Scope

The inequality with the constant `1/2` for laws on a countable set. No reverse inequality, no
general measurable space, and nothing about Mathlib's `klDiv`.

## References

* M. S. Pinsker, *Information and Information Stability of Random Variables and Processes*,
  Holden-Day, 1964 (the inequality with a non-sharp constant).
* I. Csiszár, *Information-type measures of difference of probability distributions and indirect
  observations*, Studia Sci. Math. Hungar. 2 (1967), 299–318 (the constant `1/2`).
* S. Kullback, *A lower bound for discrimination information in terms of variation*, IEEE Trans.
  Inform. Theory 13 (1967), 126–127.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30 (the lemma for one coin).

## Tags

Pinsker inequality, total variation, relative entropy, Kullback–Leibler divergence, Hoeffding
lemma, data processing
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace InformationTheory

/-- **Hoeffding's lemma for one coin**: `ln(1 − y + y·e^t) ≤ y·t + t²/8` for `y ∈ [0, 1]`, the
cumulant bound of a `{0, 1}` variable of mean `y` (Mathlib's Hoeffding lemma on the two-point
law). -/
theorem log_one_sub_add_mul_exp_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    Real.log (1 - y + y * Real.exp t) ≤ y * t + t ^ 2 / 8 := by
  set μ : Measure Bool := y.toNNReal • Measure.dirac true +
    (1 - y).toNNReal • Measure.dirac false with hμdef
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ]
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add, ← Real.toNNReal_add hy0 (by linarith)]
    simp⟩
  set X : Bool → ℝ := fun b => if b then 1 else 0 with hXdef
  have hX : ∀ᵐ b ∂μ, X b ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun b => by cases b <;> simp [X]
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    Measurable.of_discrete.aemeasurable hX
  have hmgf := hsg.mgf_le t
  have hint : ∀ g : Bool → ℝ, ∫ b, g b ∂μ = y * g true + (1 - y) * g false := by
    intro g
    rw [hμdef, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
      NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hy0,
      Real.coe_toNNReal _ (by linarith), smul_eq_mul, smul_eq_mul]
  have hEX : μ[X] = y := by rw [hint]; simp [X]
  rw [mgf, hint, hEX] at hmgf
  simp only [X, if_true, Bool.false_eq_true, if_false, zero_sub] at hmgf
  have hM : 0 < 1 - y + y * Real.exp t := by
    rcases hy1.lt_or_eq with h | h
    · nlinarith [Real.exp_pos t]
    · rw [h]; simp [Real.exp_pos]
  have heq : y * Real.exp (t * (1 - y)) + (1 - y) * Real.exp (t * -y) =
      Real.exp (-(t * y)) * (1 - y + y * Real.exp t) := by
    rw [show t * (1 - y) = t + -(t * y) by ring, show t * -y = -(t * y) by ring, Real.exp_add]
    ring
  rw [heq] at hmgf
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) hM) hmgf
  rw [Real.log_mul (Real.exp_pos _).ne' hM.ne', Real.log_exp, Real.log_exp] at h
  norm_num at h
  linarith

/-- **Pinsker's inequality for one coin**: for `x, y ∈ [0, 1]` the relative entropy of the coin
of bias `x` from the coin of bias `y` is at least `2(x − y)²`. From the Gibbs inequality at the
functional `c + t·[heads]`, `c = −ln(1 − y + y e^t)`, one coin's Hoeffding lemma, and
`t = 4(x − y)`. -/
theorem ofReal_two_mul_sq_le_klTerm_add {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ENNReal.ofReal (2 * (x - y) ^ 2) ≤ klTerm x y + klTerm (1 - x) (1 - y) := by
  rcases hy0.eq_or_lt with hy | hy
  · subst hy
    rcases hx0.eq_or_lt with hx | hx
    · subst hx
      simp [klTerm_self_eq_zero]
    · rw [klTerm_of_pos_of_nonpos hx le_rfl, top_add]
      exact le_top
  rcases hy1.eq_or_lt with hy' | hy'
  · subst hy'
    rcases hx1.eq_or_lt with hx | hx
    · subst hx
      simp [klTerm_self_eq_zero]
    · rw [klTerm_of_pos_of_nonpos (a := 1 - x) (b := 1 - 1) (by linarith) (by linarith),
        add_top]
      exact le_top
  have hy1' : 0 < 1 - y := by linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  rw [klTerm_eq_ofReal hx0 hy, klTerm_eq_ofReal hx1' hy1',
    ← ENNReal.ofReal_add (klReal_nonneg hx0 hy) (klReal_nonneg hx1' hy1')]
  refine ENNReal.ofReal_le_ofReal ?_
  set t : ℝ := 4 * (x - y) with ht
  set M : ℝ := 1 - y + y * Real.exp t with hMdef
  have hM : 0 < M := by nlinarith [Real.exp_pos t]
  set c : ℝ := -Real.log M with hc
  have hexpc : Real.exp c = M⁻¹ := by rw [hc, Real.exp_neg, Real.exp_log hM]
  have h1 := klReal_gibbs hx0 hy (c + t)
  have h2 := klReal_gibbs hx1' hy1' c
  have hsum : y * Real.exp (c + t) + (1 - y) * Real.exp c = 1 := by
    rw [Real.exp_add, hexpc]
    field_simp
    rw [hMdef]
    ring
  have hH := log_one_sub_add_mul_exp_le hy0 hy1 t
  have hkey : (x - y) * t - t ^ 2 / 8 = 2 * (x - y) ^ 2 := by rw [ht]; ring
  nlinarith [hsum, hH, hkey, h1, h2]

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The data-processing inequality at an event**: the relative entropy of two finite laws is at
least the relative entropy of the two coins they induce on an event `A` and its complement. -/
theorem klTerm_add_klTerm_compl_le_discreteRelEntropy (Q R : Measure T) [IsFiniteMeasure Q]
    [IsFiniteMeasure R] (A : Set T) :
    klTerm (Q A).toReal (R A).toReal + klTerm (Q Aᶜ).toReal (R Aᶜ).toReal ≤
      discreteRelEntropy Q R := by
  classical
  have hfib : ∀ (μ : Measure T) (b : Bool),
      InformationTheory.coverSum (fun τ => μ {τ}) (fun τ => decide (τ ∈ A)) b =
        μ ((fun τ => decide (τ ∈ A)) ⁻¹' {b}) := fun μ b => by
    have h := tsum_measure_preimage_singleton (μ := μ) (f := (id : T → T))
      (s := (fun τ => decide (τ ∈ A)) ⁻¹' {b}) (Set.to_countable _)
      fun _ _ => measurableSet_singleton _
    exact h
  have htot : ∀ (μ : Measure T) [IsFiniteMeasure μ], ∑' τ, μ {τ} ≠ ⊤ := fun μ _ => by
    have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top μ _
  have h := InformationTheory.discDiv_coverSum_le (fun τ => decide (τ ∈ A)) (fun τ => Q {τ})
    (fun τ => R {τ}) (htot Q) (htot R)
  rw [InformationTheory.discDiv, tsum_bool, hfib Q, hfib Q, hfib R, hfib R] at h
  have hT : (fun τ => decide (τ ∈ A)) ⁻¹' {true} = A := by ext τ; simp
  have hF : (fun τ => decide (τ ∈ A)) ⁻¹' {false} = Aᶜ := by ext τ; simp
  rw [hT, hF, add_comm] at h
  exact h

/-- **Pinsker's inequality for laws on a countable set**: if the relative entropy of `Q` from `R`
is at most `D`, every event has `|Q(A) − R(A)| ≤ √(D/2)` (so the total variation distance is at
most `√(D/2)`). -/
theorem abs_sub_le_sqrt_of_discreteRelEntropy_le (Q R : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {D : ℝ} (hD : discreteRelEntropy Q R ≤ ENNReal.ofReal D)
    (A : Set T) : |(Q A).toReal - (R A).toReal| ≤ Real.sqrt (D / 2) := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hc : ∀ (μ : Measure T) [IsProbabilityMeasure μ], (μ Aᶜ).toReal = 1 - (μ A).toReal :=
    fun μ _ => by
      rw [prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
  have h1 : ∀ (μ : Measure T) [IsProbabilityMeasure μ], (μ A).toReal ≤ 1 := fun μ _ => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A))
    rwa [ENNReal.toReal_one] at this
  have hdp := klTerm_add_klTerm_compl_le_discreteRelEntropy Q R A
  rw [hc Q, hc R] at hdp
  have h := (InformationTheory.ofReal_two_mul_sq_le_klTerm_add ENNReal.toReal_nonneg (h1 Q)
    ENNReal.toReal_nonneg (h1 R)).trans (hdp.trans hD)
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h) with h' | h'
  · exact Real.abs_le_sqrt (by linarith)
  · have h0 : ((Q A).toReal - (R A).toReal) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    rw [pow_eq_zero_iff two_ne_zero] at h0
    rw [h0, abs_zero]
    exact Real.sqrt_nonneg _

end InformationTheory
