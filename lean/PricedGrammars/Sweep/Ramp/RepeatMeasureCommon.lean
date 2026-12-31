/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# Sums over outcomes and classes, relative entropy along mixtures, and the gain of a stage

Elementary facts read by the penalised projection onto a class-invariant family over a repeat
measure (`RampRepeatPenalty` and the modules after it), by the exact measure and by the sweep's
stage-size bounds. On a countable set of outcomes with measurable singletons: the point masses of
a probability law add up to one in `ℝ`; the class masses do too, and some class has positive mass.
The relative entropy is convex along mixtures of two finite measures, and strictly convex between
two distinct ones of finite relative entropy; the integrand of the relative entropy satisfies the
Gibbs inequality, with equality at an exponential density. For a run of independent draws, the
expected distinct count of a history extended by a stage of probability laws is at most the
draws, it is the sum of the per-outcome discovery probabilities in `ℝ`, and the stage adds
`Σ_τ h(τ)(1 − (1 − Q{τ})^m)` to it, `h` the history's chance of missing `τ`; the expected
repeats per draw of a stage read in `ℝ`, and the distinct outcomes of one stage are cut at a size.
A member of a truncated family can be concentrated on one size class. On a finite type the uniform
weights give the most distinct outcomes and the least collision probability. Three elementary
inequalities in `ℝ≥0∞` along mixtures, and the range of one discovery term `1 − h(1 − x)^n`,
complete the list.

## Main results

* `RepeatPenalty.hasSum_toReal_measure_singleton`, `RepeatPenalty.hasSum_toReal_mul`,
  `RepeatPenalty.hasSum_indicator_toReal`, `RepeatPenalty.hasSum_classMass`,
  `RepeatPenalty.exists_classMass_pos` — point masses and class masses in `ℝ`.
* `RepeatPenalty.discreteRelEntropy_mix_le`, `RepeatPenalty.discreteRelEntropy_mix_lt` — the
  relative entropy is convex along mixtures of two finite measures, and strictly convex between two
  distinct ones of finite relative entropy.
* `RepeatPenalty.mul_add_le_klTerm_toReal`, `RepeatPenalty.klTerm_of_eq_mul_exp` — the Gibbs
  inequality of one integrand and its equality case; `RepeatPenalty.klFun_mem_of_le_exp` — the
  Kullback–Leibler function on `(0, e^Λ]`.
* `RepeatPenalty.expectedDistinct_extend_le`, `RepeatPenalty.hasSum_expectedDistinct_extend_toReal`,
  `RepeatPenalty.hasSum_missProb_mul_one_sub_pow` — the expected distinct count of an extended run,
  at most the draws, in `ℝ`, and the gain of a stage, for probability laws in the history and the
  stage.
* `RepeatPenalty.continuous_tsum_of_bounded_on_Iic` — a sum of continuous functions of a strength,
  dominated on every bounded range of strengths, is continuous.
* `RepeatPenalty.exists_isMember_concentrated` — a member of a truncated family concentrated on
  one size class, with small point masses and a density at most `1 / p_n` (probability base).
* `RepeatPenalty.summable_one_sub_missProb`, `RepeatPenalty.toReal_repeatsPerDraw_extend` — the
  probabilities `1 − missProb τ` that an outcome is drawn have a finite sum over a history of
  probability laws, and the expected repeats per draw of a stage from a probability law after such a
  history are `(N − 𝔼 U)/m` in `ℝ`.
* `RepeatPenalty.expectedDistinct_single_le_measure_add` — the expected distinct outcomes of one
  stage of `m` draws are at most `m·Q(B)`, plus the outcomes outside `B` below a size `K ≥ 1`, plus
  `m·𝔼_Q[sz]/K`.
* `Occupancy.tsum_one_sub_one_sub_toReal_pow_le`,
  `Occupancy.sum_inv_card_sq_le_tsum_toReal_measure_singleton_sq` — on a finite type, the
  uniform weights give the most expected distinct outcomes and the least collision probability.
* `RepeatPenalty.sub_mix_eq`, `RepeatPenalty.pow_mix_le`, `RepeatPenalty.mix_le_one_sub_mul_pow`,
  `RepeatPenalty.one_sub_mul_pow_mem` — subtracting a mixture, convexity of a power and concavity of
  a discovery probability along mixtures in `ℝ≥0∞`, and `1 − h(1 − x)^n ∈ [0, 1 − h + n·x]` for
  `h, x ∈ [0, 1]`.

## Modeling decisions

* **Real arithmetic on finite quantities.** Masses and relative entropies live in `ℝ≥0∞`; a sum
  is moved to `ℝ` through `toReal` and `HasSum` only where it is finite (probability laws, terms
  bounded by one).
* **Mixtures of measures.** A mixture is `a • Q₁ + (1 − a) • Q₂` with `a : ℝ≥0`, `a ≤ 1`.
* **Hypotheses.** Countable outcomes with measurable singletons wherever a measure is read
  through its point masses; probability laws wherever a count must stay below the number of
  draws.
* **Laws named, not built.** Nothing here forms a generator's law or edits a probability.
* **Class sums live with the family.** Class masses as sums of point masses, regrouping a sum by
  classes (`ClassInvariantLaw.tsum_mul_comp_cls`) and the member spread over many sizes
  (`ClassInvariantLaw.exists_isMember_truncatedSize_measure_singleton_le`) are stated in
  `PricedGrammars.Classical.InformationTheory.ClassInvariantLaws`.

## Scope

Ingredients only: nothing here names a penalised projection, a repeat measure or a minimiser.
The concentrated member needs a
size below the level carrying base mass, whose outcomes each carry a small share of it. The
uniform-weight facts are on a finite type only.
Convexity of the relative entropy is along mixtures of two measures; the distinct-count facts
assume probability laws in the history and the stage.

## Tags

relative entropy, convexity, mixture, Gibbs inequality, class mass, expected distinct count
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RepeatPenalty

open Occupancy

section DistinctCount

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

variable [MeasurableSingletonClass T] [Countable T]

/-! ### The expected distinct count of an extended family -/

/-- The expected distinct count of a family extended by a probability law is at most its draws,
when the family's laws are probability laws. -/
lemma expectedDistinct_extend_le {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (F.extend Q m).expectedDistinct ≤ ((m + F.drawCount : ℕ) : ℝ≥0∞) := by
  rw [← DrawFamily.drawCount_extend F Q m]
  exact DrawFamily.expectedDistinct_le_drawCount _ (isProbabilityMeasure_extend_law hF m)


end DistinctCount

section ClassSums

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-! ### Point masses and discovery probabilities in `ℝ` -/

/-- The point masses of a probability law add up to one, in `ℝ`. -/
lemma hasSum_toReal_measure_singleton (μ : Measure T) [IsProbabilityMeasure μ] :
    HasSum (fun τ => (μ {τ}).toReal) 1 := by
  have h : ∑' τ, μ {τ} = 1 := by
    rw [← measure_univ (μ := μ),
      ← Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ]
    simp
  have hs := ENNReal.summable_toReal (f := fun τ => μ {τ}) (by rw [h]; exact ENNReal.one_ne_top)
  convert hs.hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), h, ENNReal.toReal_one]

/-- The pairing of a probability law with a function bounded by one, in `ℝ`. -/
lemma hasSum_toReal_mul (μ : Measure T) [IsProbabilityMeasure μ] {g : T → ℝ≥0∞}
    (hg : ∀ τ, g τ ≤ 1) :
    HasSum (fun τ => (μ {τ}).toReal * (g τ).toReal) (∑' τ, μ {τ} * g τ).toReal := by
  have h1 : ∑' τ, μ {τ} = 1 := by
    rw [← measure_univ (μ := μ),
      ← Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ]
    simp
  have hfin : ∑' τ, μ {τ} * g τ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' τ, μ {τ}) (by rw [h1]; exact ENNReal.one_ne_top) ?_
    exact ENNReal.tsum_le_tsum fun τ => mul_le_of_le_one_right' (hg τ)
  simp_rw [← ENNReal.toReal_mul]
  rw [ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top (measure_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hg τ))]
  exact (ENNReal.summable_toReal hfin).hasSum

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The per-outcome discovery probability in `ℝ`**: `1 − h·(1 − Q{τ})^n`, `h` the history's
probability of missing the outcome `τ` and `Q` a probability law drawn `n` times. -/
lemma toReal_one_sub_missProb_mul_pow (F : DrawFamily T κ) {R : Measure T}
    [IsProbabilityMeasure R] (n : ℕ) (τ : T) :
    (1 - F.missProb τ * (1 - R {τ}) ^ n).toReal =
      1 - (F.missProb τ).toReal * (1 - (R {τ}).toReal) ^ n := by
  have hmiss : F.missProb τ ≤ 1 := Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self
  have h1 : F.missProb τ * (1 - R {τ}) ^ n ≤ 1 :=
    mul_le_one' hmiss (pow_le_one₀ zero_le tsub_le_self)
  rw [ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- **The expected distinct count in `ℝ`** of a history extended by a stage is the sum of the
per-outcome discovery probabilities. Here the law of the stage and the laws of the history are
probability laws. -/
lemma hasSum_expectedDistinct_extend_toReal {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (R : Measure T)
    [IsProbabilityMeasure R] (m : ℕ) :
    HasSum (fun τ => 1 - (F.missProb τ).toReal * (1 - (R {τ}).toReal) ^ m)
      ((F.extend R m).expectedDistinct.toReal) := by
  have hfin : (F.extend R m).expectedDistinct ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (expectedDistinct_extend_le hF R m)
  rw [DrawFamily.expectedDistinct_extend] at hfin ⊢
  rw [ENNReal.tsum_toReal_eq (fun τ => ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  simp_rw [← toReal_one_sub_missProb_mul_pow F (R := R) m]
  exact (ENNReal.summable_toReal hfin).hasSum

/-! ### The Gibbs inequality of one integrand -/

/-- **The integrand of the relative entropy at an exponential density**: when `q = w·e^u` with
`w ≥ 0`, `klTerm q w = q·u − q + w`, a nonnegative real. -/
lemma klTerm_of_eq_mul_exp {q w u : ℝ} (hw : 0 ≤ w) (hq : q = w * Real.exp u) :
    InformationTheory.klTerm q w = ENNReal.ofReal (q * u - q + w) ∧ 0 ≤ q * u - q + w := by
  rcases hw.eq_or_lt with rfl | hw'
  · rw [zero_mul] at hq
    subst hq
    simp [InformationTheory.klTerm_of_nonpos]
  · have hq0 : 0 < q := hq ▸ mul_pos hw' (Real.exp_pos u)
    have hlog : Real.log (q / w) = u := by rw [hq, mul_div_cancel_left₀ _ hw'.ne', Real.log_exp]
    rw [InformationTheory.klTerm_eq_ofReal hq0.le hw', hlog]
    exact ⟨rfl, hlog ▸ InformationTheory.klReal_nonneg hq0.le hw'⟩

/-- **The Gibbs inequality for one integrand**, in `ℝ`: `a·u + b ≤ klTerm a b + b·e^u` for
`a, b ≥ 0` of finite integrand. -/
lemma mul_add_le_klTerm_toReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfin : InformationTheory.klTerm a b ≠ ⊤) (u : ℝ) :
    a * u + b ≤ (InformationTheory.klTerm a b).toReal + b * Real.exp u := by
  rcases hb.eq_or_lt with rfl | hb'
  · have ha0 : a = 0 := by
      by_contra h
      exact hfin (InformationTheory.klTerm_of_pos_of_nonpos (lt_of_le_of_ne ha (Ne.symm h)) le_rfl)
    subst ha0
    simp
  · rw [InformationTheory.klTerm_eq_ofReal ha hb',
      ENNReal.toReal_ofReal (InformationTheory.klReal_nonneg ha hb')]
    exact InformationTheory.klReal_gibbs ha hb' u

end ClassSums

/-! ### The gain of a stage -/

open Filter Topology PricedGrammars.StageClock in
/-- **The gain of a stage in real form.** Over a history whose stage laws are probability laws, a
stage of `m` draws from a probability law `Q` adds `∑_τ h(τ) (1 − (1 − Q{τ})^m)` to the expected
distinct count, `h` the history's chance of missing `τ`. -/
theorem hasSum_missProb_mul_one_sub_pow {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {κ : Type*} {F : PricedGrammars.Occupancy.DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k))
    (Q : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure Q] (m : ℕ) :
    HasSum (fun τ ↦ (F.missProb τ).toReal *
        ((1 : ℝ) - ((1 : ℝ) - ((Q : Set T → ENNReal) {τ}).toReal) ^ m))
      ((F.extend Q m).expectedDistinct.toReal - F.expectedDistinct.toReal) := by
  have h1 := hasSum_expectedDistinct_extend_toReal hF Q m
  have h0 := hasSum_expectedDistinct_extend_toReal hF Q 0
  have he : (F.extend Q 0).expectedDistinct = F.expectedDistinct := by
    rw [DrawFamily.expectedDistinct_eq, DrawFamily.expectedDistinct_eq]
    simp [DrawFamily.missProb_extend]
  rw [he] at h0
  have hfun : (fun τ => (F.missProb τ).toReal * (1 - (1 - (Q {τ}).toReal) ^ m)) =
      fun τ => (1 - (F.missProb τ).toReal * (1 - (Q {τ}).toReal) ^ m) -
        (1 - (F.missProb τ).toReal * (1 - (Q {τ}).toReal) ^ 0) := by
    funext τ
    ring
  rw [hfun]
  exact h1.sub h0

section Mixtures

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

variable [MeasurableSingletonClass T] [Countable T]

/-! ### The relative entropy -/

/-- **The integrand of the relative entropy through the Kullback–Leibler function**:
`klTerm x p = p·klFun(x/p)` for `x ≥ 0`, `p > 0`. -/
lemma klTerm_eq_ofReal_mul_klFun {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    InformationTheory.klTerm x p = ENNReal.ofReal (p * InformationTheory.klFun (x / p)) := by
  have h := InformationTheory.klTerm_mul_self (div_nonneg hx hp.le) hp.le
  rw [div_mul_cancel₀ x hp.ne'] at h
  rw [h, InformationTheory.klFun]
  congr 2
  ring

/-- **The integrand of the relative entropy is convex in its first argument** on `[0, ∞)`. -/
lemma klTerm_mix_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℝ) {a : ℝ≥0} (ha : a ≤ 1) :
    InformationTheory.klTerm (a * x + ((1 - a : ℝ≥0) : ℝ) * y) p ≤
      a * InformationTheory.klTerm x p +
        ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.klTerm y p := by
  have hb : (0 : ℝ) ≤ ((1 - a : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hab : (a : ℝ) + ((1 - a : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sub ha, NNReal.coe_one]; ring
  rcases le_or_gt p 0 with hp | hp
  · by_cases hz : (a : ℝ) * x + ((1 - a : ℝ≥0) : ℝ) * y ≤ 0
    · rw [InformationTheory.klTerm_of_nonpos hz, ENNReal.ofReal_of_nonpos hp]
      exact zero_le
    · have hz' := not_le.1 hz
      rcases lt_or_ge 0 ((a : ℝ) * x) with h | h
      · have ha0 : (a : ℝ≥0∞) ≠ 0 := by
          have : (0 : ℝ) < a := pos_of_mul_pos_left h hx
          exact ENNReal.coe_ne_zero.2 (by exact_mod_cast this.ne')
        rw [InformationTheory.klTerm_of_pos_of_nonpos (pos_of_mul_pos_right h (NNReal.coe_nonneg a))
          hp, ENNReal.mul_top ha0]
        exact le_top.trans le_self_add
      · have h' : 0 < ((1 - a : ℝ≥0) : ℝ) * y := by linarith
        have hb0 : ((1 - a : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
          have : (0 : ℝ) < ((1 - a : ℝ≥0) : ℝ) := pos_of_mul_pos_left h' hy
          exact ENNReal.coe_ne_zero.2 (by exact_mod_cast this.ne')
        rw [InformationTheory.klTerm_of_pos_of_nonpos (pos_of_mul_pos_right h' hb) hp,
          ENNReal.mul_top hb0]
        exact le_top.trans le_add_self
  · rw [klTerm_eq_ofReal_mul_klFun
      (add_nonneg (mul_nonneg (NNReal.coe_nonneg a) hx) (mul_nonneg hb hy)) hp,
      klTerm_eq_ofReal_mul_klFun hx hp, klTerm_eq_ofReal_mul_klFun hy hp,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := 1 - a),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (mul_nonneg hp.le
        (InformationTheory.klFun_nonneg (div_nonneg hx hp.le))))
        (mul_nonneg hb (mul_nonneg hp.le (InformationTheory.klFun_nonneg (div_nonneg hy hp.le))))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := InformationTheory.convexOn_klFun.2 (Set.mem_Ici.2 (div_nonneg hx hp.le))
      (Set.mem_Ici.2 (div_nonneg hy hp.le)) (NNReal.coe_nonneg a) hb hab
    simp only [smul_eq_mul] at h
    have heq : ((a : ℝ) * x + ((1 - a : ℝ≥0) : ℝ) * y) / p =
        (a : ℝ) * (x / p) + ((1 - a : ℝ≥0) : ℝ) * (y / p) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- **The integrand of the relative entropy is strictly convex in its first argument** on `[0, ∞)`,
at a positive second argument. -/
lemma klTerm_mix_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) {p : ℝ} (hp : 0 < p)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    InformationTheory.klTerm (a * x + ((1 - a : ℝ≥0) : ℝ) * y) p <
      a * InformationTheory.klTerm x p +
        ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.klTerm y p := by
  have hb : (0 : ℝ) < ((1 - a : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub ha1.le, NNReal.coe_one, sub_pos]; exact_mod_cast ha1
  have hab : (a : ℝ) + ((1 - a : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sub ha1.le, NNReal.coe_one]; ring
  have hx' := InformationTheory.klFun_nonneg (div_nonneg hx hp.le)
  have hy' := InformationTheory.klFun_nonneg (div_nonneg hy hp.le)
  rw [klTerm_eq_ofReal_mul_klFun
    (add_nonneg (mul_nonneg (NNReal.coe_nonneg a) hx) (mul_nonneg hb.le hy)) hp,
    klTerm_eq_ofReal_mul_klFun hx hp, klTerm_eq_ofReal_mul_klFun hy hp,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := 1 - a),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (mul_nonneg hp.le hx'))
      (mul_nonneg hb.le (mul_nonneg hp.le hy'))]
  have h := InformationTheory.strictConvexOn_klFun.2 (Set.mem_Ici.2 (div_nonneg hx hp.le))
    (Set.mem_Ici.2 (div_nonneg hy hp.le))
    (fun h => hxy (by rwa [div_left_inj' hp.ne'] at h)) (by exact_mod_cast ha0) hb hab
  simp only [smul_eq_mul] at h
  have heq : ((a : ℝ) * x + ((1 - a : ℝ≥0) : ℝ) * y) / p =
      (a : ℝ) * (x / p) + ((1 - a : ℝ≥0) : ℝ) * (y / p) := by ring
  rw [heq]
  have hlt := mul_lt_mul_of_pos_left h hp
  have hnn : 0 ≤ p * InformationTheory.klFun ((a : ℝ) * (x / p) + ((1 - a : ℝ≥0) : ℝ) * (y / p)) :=
    mul_nonneg hp.le (InformationTheory.klFun_nonneg (add_nonneg (mul_nonneg (NNReal.coe_nonneg a)
      (div_nonneg hx hp.le)) (mul_nonneg hb.le (div_nonneg hy hp.le))))
  rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
  nlinarith

omit [MeasurableSingletonClass T] [Countable T] in
/-- The mass of a set under a mixture of two finite measures, in `ℝ`, is the mixture of its masses.
-/
lemma toReal_mix_apply (Q₁ Q₂ : Measure T) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] {a : ℝ≥0}
    (s : Set T) :
    ((a • Q₁ + (1 - a) • Q₂) s).toReal =
      a * (Q₁ s).toReal + ((1 - a : ℝ≥0) : ℝ) * (Q₂ s).toReal := by
  rw [Measure.add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The relative entropy is convex along mixtures** of two finite measures. -/
theorem discreteRelEntropy_mix_le (Q₁ Q₂ P : Measure T) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {a : ℝ≥0} (ha : a ≤ 1) :
    InformationTheory.discreteRelEntropy (a • Q₁ + (1 - a) • Q₂) P ≤
      a * InformationTheory.discreteRelEntropy Q₁ P + ((1 - a : ℝ≥0) : ℝ≥0∞)
          * InformationTheory.discreteRelEntropy Q₂ P := by
  simp only [InformationTheory.discreteRelEntropy, InformationTheory.discDiv]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [toReal_mix_apply]
  exact klTerm_mix_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg _ ha

omit [MeasurableSingletonClass T] in
/-- **The relative entropy is strictly convex** between two distinct finite measures of finite
relative entropy, at a weight `a ∈ (0, 1)`. -/
theorem discreteRelEntropy_mix_lt {Q₁ Q₂ : Measure T} (P : Measure T) [IsFiniteMeasure Q₁]
    [IsFiniteMeasure Q₂] (hne : Q₁ ≠ Q₂) (h₁ : InformationTheory.discreteRelEntropy Q₁ P ≠ ⊤)
    (h₂ : InformationTheory.discreteRelEntropy Q₂ P ≠ ⊤) {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    InformationTheory.discreteRelEntropy (a • Q₁ + (1 - a) • Q₂) P <
      a * InformationTheory.discreteRelEntropy Q₁ P + ((1 - a : ℝ≥0) : ℝ≥0∞)
          * InformationTheory.discreteRelEntropy Q₂ P := by
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, Q₁ {τ} ≠ Q₂ {τ} := by
    by_contra h
    exact hne (Measure.ext_of_singleton fun τ => not_not.1 fun h' => h ⟨τ, h'⟩)
  have hxy : (Q₁ {τ₀}).toReal ≠ (Q₂ {τ₀}).toReal := fun h =>
    hτ₀ ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
  have hp : 0 < (P {τ₀}).toReal := by
    refine lt_of_not_ge fun hp => ?_
    rcases (ENNReal.toReal_nonneg (a := Q₁ {τ₀})).eq_or_lt with h0 | h0
    · have hpos : 0 < (Q₂ {τ₀}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (h0 ▸ hxy)
      refine h₂ (top_le_iff.1 ?_)
      rw [← InformationTheory.klTerm_of_pos_of_nonpos hpos hp]
      exact InformationTheory.klTerm_le_discDiv _ _ τ₀
    · refine h₁ (top_le_iff.1 ?_)
      rw [← InformationTheory.klTerm_of_pos_of_nonpos h0 hp]
      exact InformationTheory.klTerm_le_discDiv _ _ τ₀
  have hle := discreteRelEntropy_mix_le Q₁ Q₂ P ha1.le
  simp only [InformationTheory.discreteRelEntropy, InformationTheory.discDiv] at hle ⊢
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add] at hle ⊢
  refine ENNReal.tsum_lt_tsum (i := τ₀) (ne_top_of_le_ne_top ?_ hle) (fun τ => ?_) ?_
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top h₂⟩
  · rw [toReal_mix_apply]
    exact klTerm_mix_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg _ ha1.le
  · rw [toReal_mix_apply]
    exact klTerm_mix_lt ENNReal.toReal_nonneg ENNReal.toReal_nonneg hxy hp ha0 ha1

end Mixtures

section ClassMasses

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

variable [MeasurableSingletonClass T] [Countable T]

/-! ### Class masses -/

/-- The point masses of a class add up to the class mass, in `ℝ`, under a finite measure. -/
lemma hasSum_indicator_toReal (P : Measure T) [IsFiniteMeasure P] (cls : T → ι) (c : ι) :
    HasSum (fun τ => (cls ⁻¹' {c}).indicator (fun τ => (P {τ}).toReal) τ)
      (P (cls ⁻¹' {c})).toReal := by
  have h := Measure.tsum_indicator_apply_singleton P (cls ⁻¹' {c}) MeasurableSet.of_discrete
  have hfin : ∑' τ, (cls ⁻¹' {c}).indicator (fun x => P {x}) τ ≠ ⊤ := by
    rw [h]; exact measure_ne_top _ _
  have e : ∀ τ, ((cls ⁻¹' {c}).indicator (fun x => P {x}) τ).toReal =
      (cls ⁻¹' {c}).indicator (fun x => (P {x}).toReal) τ := fun τ => by
    by_cases hτ : τ ∈ cls ⁻¹' {c} <;> simp [hτ]
  have hs := (ENNReal.summable_toReal hfin).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun τ => by
    by_cases hτ : τ ∈ cls ⁻¹' {c} <;> simp [hτ, measure_ne_top]), h] at hs
  exact hs.congr_fun fun τ => (e τ).symm

section ProbabilityBase

variable (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι)

/-- The class masses of a probability law add up to one, in `ℝ`. -/
lemma hasSum_classMass : HasSum (fun c => (P (cls ⁻¹' {c})).toReal) 1 := by
  have h1 : ∑' τ, P {τ} = 1 := by
    rw [← measure_univ (μ := P),
      ← Measure.tsum_indicator_apply_singleton P Set.univ MeasurableSet.univ]
    simp
  have h : ∑' c, P (cls ⁻¹' {c}) = 1 := by
    have := ClassInvariantLaw.tsum_mul_comp_cls P cls (fun _ => 1)
    simp only [mul_one] at this
    rw [← this, h1]
  have hs := (ENNReal.summable_toReal (f := fun c => P (cls ⁻¹' {c}))
    (by rw [h]; exact ENNReal.one_ne_top)).hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), h, ENNReal.toReal_one] at hs

/-- Some class has positive base mass, for a probability base. -/
lemma exists_classMass_pos : ∃ c, 0 < (P (cls ⁻¹' {c})).toReal := by
  by_contra hne
  have hz : (fun c => (P (cls ⁻¹' {c})).toReal) = fun _ => 0 := funext fun c =>
    le_antisymm (not_lt.1 fun h => hne ⟨c, h⟩) ENNReal.toReal_nonneg
  have h := hasSum_classMass P cls
  rw [hz] at h
  exact one_ne_zero (h.unique hasSum_zero)

end ProbabilityBase

end ClassMasses

/-! ### Sums along a strength -/

/-- **A sum of continuous functions of a strength, dominated on every bounded range of strengths, is
continuous**, the bounds on each range being summable. -/
theorem continuous_tsum_of_bounded_on_Iic {α : Type*} {f : α → ℝ≥0 → ℝ}
    (hf : ∀ i, Continuous (f i)) (u : ℝ≥0 → α → ℝ) (hu : ∀ Λ, Summable (u Λ))
    (hfu : ∀ Λ i x, x ≤ Λ → ‖f i x‖ ≤ u Λ i) : Continuous fun x => ∑' i, f i x := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  exact (continuousOn_tsum (fun i => (hf i).continuousOn) (hu (x₀ + 1))
    fun i x hx => hfu _ i x hx).continuousAt (Iic_mem_nhds (lt_add_one x₀))

/-- The Kullback–Leibler function `t ln t − t + 1` lies in `[0, e^Λ·Λ + 1]` on `(0, e^Λ]`, for `Λ ≥
0`. -/
lemma klFun_mem_of_le_exp {t Λ : ℝ} (ht : 0 < t) (hΛ : 0 ≤ Λ) (htΛ : t ≤ Real.exp Λ) :
    0 ≤ t * Real.log t - t + 1 ∧ t * Real.log t - t + 1 ≤ Real.exp Λ * Λ + 1 := by
  have hlog : Real.log t ≤ Λ := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log ht htΛ
  constructor
  · have := InformationTheory.klFun_nonneg ht.le
    rw [InformationTheory.klFun] at this
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hlog ht.le, mul_le_mul_of_nonneg_right htΛ hΛ]

open ClassInvariantLaw Occupancy

section MixtureBounds

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

/-! ### Elementary bounds along mixtures and on one discovery term -/

omit [MeasurableSpace T] in
/-- **Subtracting a mixture** of two values below a finite bound `N`:
`N − (a·u + (1 − a)·v) = a·(N − u) + (1 − a)·(N − v)`. -/
lemma sub_mix_eq {N u v : ℝ≥0∞} (hN : N ≠ ⊤) (hu : u ≤ N) (hv : v ≤ N) {a : ℝ≥0} (ha : a ≤ 1) :
    N - (a * u + ((1 - a : ℝ≥0) : ℝ≥0∞) * v) =
      a * (N - u) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (N - v) := by
  have hfin : (a : ℝ≥0∞) * u + ((1 - a : ℝ≥0) : ℝ≥0∞) * v ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hN hu),
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hN hv)⟩
  refine (ENNReal.eq_sub_of_add_eq hfin ?_).symm
  calc a * (N - u) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (N - v) + (a * u + ((1 - a : ℝ≥0) : ℝ≥0∞) * v)
      = a * (N - u + u) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (N - v + v) := by ring
    _ = N := by
      rw [tsub_add_cancel_of_le hu, tsub_add_cancel_of_le hv, ← add_mul, ← ENNReal.coe_add,
        add_tsub_cancel_of_le ha, ENNReal.coe_one, one_mul]

omit [MeasurableSpace T] in
/-- **Convexity of a power in `ℝ≥0∞`** at finite values:
`(a·u + (1 − a)·v)^m ≤ a·u^m + (1 − a)·v^m`. -/
lemma pow_mix_le {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) {a : ℝ≥0} (ha : a ≤ 1) (m : ℕ) :
    (a * u + ((1 - a : ℝ≥0) : ℝ≥0∞) * v) ^ m ≤
      a * u ^ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * v ^ m := by
  have hl : (a * u + ((1 - a : ℝ≥0) : ℝ≥0∞) * v) ^ m ≠ ⊤ := by finiteness
  have hr : (a : ℝ≥0∞) * u ^ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * v ^ m ≠ ⊤ := by finiteness
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_pow,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  have h := (convexOn_pow m).2 (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := u)))
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := v))) (NNReal.coe_nonneg a)
    (NNReal.coe_nonneg (1 - a)) (by rw [NNReal.coe_sub ha, NNReal.coe_one]; ring)
  simpa only [smul_eq_mul] using h

omit [MeasurableSpace T] in
/-- **The per-outcome discovery probability is concave in the candidate's mass**: `1 − h·(1 − x)^m`
along a mixture of two masses in `[0, 1]`, for `h ∈ [0, 1]`. -/
lemma mix_le_one_sub_mul_pow {h x y : ℝ≥0∞} (hh : h ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) {a : ℝ≥0}
    (ha : a ≤ 1) (m : ℕ) :
    a * (1 - h * (1 - x) ^ m) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (1 - h * (1 - y) ^ m) ≤
      1 - h * (1 - (a * x + ((1 - a : ℝ≥0) : ℝ≥0∞) * y)) ^ m := by
  rw [sub_mix_eq ENNReal.one_ne_top hx hy ha]
  have hx' : h * (1 - x) ^ m ≤ 1 := mul_le_one' hh (pow_le_one₀ zero_le tsub_le_self)
  have hy' : h * (1 - y) ^ m ≤ 1 := mul_le_one' hh (pow_le_one₀ zero_le tsub_le_self)
  rw [← sub_mix_eq ENNReal.one_ne_top hx' hy' ha]
  refine tsub_le_tsub_left ?_ 1
  calc h * (a * (1 - x) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (1 - y)) ^ m
      ≤ h * (a * (1 - x) ^ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * (1 - y) ^ m) := by
        gcongr
        exact pow_mix_le (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ha m
    _ = a * (h * (1 - x) ^ m) + ((1 - a : ℝ≥0) : ℝ≥0∞) * (h * (1 - y) ^ m) := by ring

/-- The per-outcome discovery term `1 − h·(1 − x)^n` lies in `[0, (1 − h) + n·x]` for
`h, x ∈ [0, 1]`. -/
lemma one_sub_mul_pow_mem {h x : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) : 0 ≤ 1 - h * (1 - x) ^ n ∧ 1 - h * (1 - x) ^ n ≤ (1 - h) + n * x := by
  have hy0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
  have hy1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb := one_add_mul_le_pow (a := -x) (by linarith) n
  rw [← sub_eq_add_neg] at hb
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hh1) (sub_nonneg.2 hy1)]

end MixtureBounds

section RunCounts

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

variable [MeasurableSingletonClass T] [Countable T]

variable {F : DrawFamily T κ}

/-! ### The miss terms and the repeats per draw of an extended run -/

/-- For a history of probability laws the probabilities `1 − missProb τ` that an outcome is drawn
have a finite sum. -/
lemma summable_one_sub_missProb (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Summable fun τ => 1 - (F.missProb τ).toReal := by
  have hfin : ∑' τ, (1 - F.missProb τ) ≠ ⊤ := by
    rw [← DrawFamily.expectedDistinct_eq]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (DrawFamily.expectedDistinct_le_drawCount F hF)
  refine (ENNReal.summable_toReal hfin).congr fun τ => ?_
  have hmiss : F.missProb τ ≤ 1 := Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self
  rw [ENNReal.toReal_sub_of_le hmiss ENNReal.one_ne_top, ENNReal.toReal_one]

end RunCounts

section RepeatsPerDraw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-- **The expected repeats per draw in `ℝ`**: `(N − E U)/m` for a stage of `m` draws after a history
`F`, `N = m + F.drawCount` the draws of the run and `E U` its expected distinct count. Here the law
of the stage and the laws of the history are probability laws. -/
lemma toReal_repeatsPerDraw_extend {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (R : Measure T)
    [IsProbabilityMeasure R] (m : ℕ) :
    ((F.extend R m).repeatsPerDraw none).toReal =
      (((m + F.drawCount : ℕ) : ℝ) - (F.extend R m).expectedDistinct.toReal) / m := by
  rw [DrawFamily.repeatsPerDraw_eq, DrawFamily.expectedRepeats_eq, DrawFamily.count_extend_none,
    DrawFamily.drawCount_extend, ENNReal.toReal_div,
    ENNReal.toReal_sub_of_le (expectedDistinct_extend_le hF R m) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end RepeatsPerDraw

section OneStage

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

open Filter in
/-- **The distinct outcomes of one stage, cut at a size outside a set.** The expected number of
distinct outcomes among `m` independent draws from `Q` is at most `m·Q(B)`, plus the number of
outcomes outside `B` of size below `K`, plus `m·E_Q[sz]/K`, for `K ≥ 1`. -/
theorem expectedDistinct_single_le_measure_add {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (Q : MeasureTheory.Measure T) (sz : T → ℕ) (m : ℕ)
    {K : ℕ} (hK : (1 : ℕ) ≤ K) (B : Set T) : (PricedGrammars.Occupancy.DrawFamily.single Q
    m).expectedDistinct ≤ (↑m : ENNReal) * (Q : Set T → ENNReal) B + ∑' (τ : T), {τ | τ ∉ B ∧ sz τ <
    K}.indicator (fun _ ↦ (1 : ENNReal)) τ + ((↑m : ENNReal) * ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂Q) /
    (↑K : ENNReal) := by
  refine (Occupancy.DrawFamily.expectedDistinct_le_tsum_min _).trans ?_
  have hsum : ∀ τ, ∑ k ∈ (Occupancy.DrawFamily.single Q m).stages,
      ((Occupancy.DrawFamily.single Q m).count k : ℝ≥0∞) *
        (Occupancy.DrawFamily.single Q m).law k {τ} = m * Q {τ} := fun τ => by
    simp [Occupancy.DrawFamily.single]
  simp_rw [hsum]
  rw [← Measure.tsum_indicator_apply_singleton Q B (Set.to_countable B).measurableSet,
    lintegral_countable', ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hB : τ ∈ B
  · rw [Set.indicator_of_mem hB]
    exact (min_le_right _ _).trans (le_self_add.trans le_self_add)
  by_cases hτ : sz τ < K
  · rw [Set.indicator_of_mem (show τ ∈ {τ | τ ∉ B ∧ sz τ < K} from ⟨hB, hτ⟩)]
    exact (min_le_left _ _).trans (le_add_self.trans le_self_add)
  · rw [Set.indicator_of_notMem (show τ ∉ {τ | τ ∉ B ∧ sz τ < K} from fun h => hτ h.2),
      Set.indicator_of_notMem hB, mul_zero, zero_add, zero_add]
    push Not at hτ
    refine (min_le_right _ _).trans ?_
    have hKs : (K : ℝ≥0∞) ≤ sz τ := by exact_mod_cast hτ
    calc (m : ℝ≥0∞) * Q {τ} = (K : ℝ≥0∞)⁻¹ * K * (m * Q {τ}) := by
          rw [ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : K ≠ 0))
            (ENNReal.natCast_ne_top K), one_mul]
      _ ≤ (K : ℝ≥0∞)⁻¹ * sz τ * (m * Q {τ}) := by gcongr
      _ = (K : ℝ≥0∞)⁻¹ * (m * ((sz τ : ℝ≥0∞) * Q {τ})) := by ring

end OneStage

end RepeatPenalty

open ClassInvariantLaw PricedGrammars.Occupancy
  PricedGrammars.StageClock in
/-- **A member of a truncated family concentrated on one size class.** Let `n` be a size below the
level `J`, of base mass `p_n > 0`, whose outcomes each carry at most `p_n / X` (`1 ≤ X < ∞`). Then
some member of the family truncated at `J` has point masses at most `1 / X` and a density against
the base of at most `1 / p_n` (the law with factor `1` on the class `n` and `p_n / X` on every other
class). Here the base is a probability law. -/
theorem RepeatPenalty.exists_isMember_concentrated {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] (sz : T → ℕ) {n : ℕ} {J : ℕ∞} (hnJ : (↑n : ℕ∞) < J)
    {X : ENNReal} (hX1 : (1 : ENNReal) ≤ X) (hXt : X ≠ ⊤)
    (hpn : (P : Set T → ENNReal) (sz ⁻¹' {n}) ≠ (0 : ENNReal))
    (hconc : ∀ (τ : T), sz τ = n → X * (P : Set T → ENNReal) {τ} ≤ (P : Set T → ENNReal) (sz ⁻¹'
      {n})) :
    ∃ Q, ClassInvariantLaw.IsMember P
      (ClassInvariantLaw.truncatedSize sz J) Q ∧ (∀ (τ : T), (Q : Set T
          →
      ENNReal) {τ} ≤ X⁻¹) ∧ ∀ (τ : T), (Q : Set T → ENNReal) {τ} ≤ ((P : Set T → ENNReal) (sz ⁻¹'
      {n}))⁻¹ * (P : Set T → ENNReal) {τ} := by
  classical
  set p := P (sz ⁻¹' {n}) with hp
  have hp1 : p ≤ 1 := prob_le_one
  have hpt : p ≠ ⊤ := measure_ne_top P _
  have hX0 : X ≠ 0 := (lt_of_lt_of_le one_pos hX1).ne'
  have hpX : p / X ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hp1.trans hX1)
  have hpXt : p / X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpX
  set e : ℝ≥0 := (p / X).toNNReal with he
  have he0 : 0 < e := by
    rw [he, ENNReal.toNNReal_pos_iff]
    exact ⟨ENNReal.div_pos hpn hXt, lt_top_iff_ne_top.2 hpXt⟩
  have hecoe : (e : ℝ≥0∞) = p / X := ENNReal.coe_toNNReal hpXt
  set f : ℕ∞ → ℝ≥0 := fun c => if c = (n : ℕ∞) then 1 else e with hf
  have hcls : ∀ τ, truncatedSize sz J τ = (n : ℕ∞) ↔ sz τ = n := by
    intro τ
    rw [truncatedSize_eq]
    constructor
    · intro h
      rcases le_total (sz τ : ℕ∞) J with h' | h'
      · rw [min_eq_left h'] at h
        exact_mod_cast h
      · rw [min_eq_right h'] at h
        exact absurd h (ne_of_gt hnJ)
    · intro h
      rw [h]
      exact min_eq_left hnJ.le
  have hf1 : ∀ c, (f c : ℝ≥0∞) ≤ 1 := by
    intro c
    simp only [hf]
    split_ifs
    · simp
    · rw [hecoe]
      exact hpX
  have hfpos : ∀ c, 0 < f c := by
    intro c
    simp only [hf]
    split_ifs
    · exact one_pos
    · exact he0
  set Z := ClassInvariantLaw.classNormalizer P (truncatedSize sz J) f with hZ
  have hZle : Z ≤ 1 := by
    calc Z = ∑' τ, (f (truncatedSize sz J τ) : ℝ≥0∞) * P {τ} :=
          ClassInvariantLaw.classNormalizer_eq _ _ _
      _ ≤ ∑' τ, P {τ} := ENNReal.tsum_le_tsum fun τ => mul_le_of_le_one_left' (hf1 _)
      _ = 1 := ProbabilityTheory.Occupancy.tsum_measure_singleton P
  have hZt : Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZle
  have hpZ : p ≤ Z := by
    calc p = ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ :=
          (Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete).symm
      _ ≤ ∑' τ, (f (truncatedSize sz J τ) : ℝ≥0∞) * P {τ} := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : τ ∈ sz ⁻¹' {n}
          · rw [Set.indicator_of_mem hτ]
            have : truncatedSize sz J τ = (n : ℕ∞) := (hcls τ).2 hτ
            simp [hf, this]
          · rw [Set.indicator_of_notMem hτ]
            exact zero_le
      _ = Z := (ClassInvariantLaw.classNormalizer_eq _ _ _).symm
  have hZ0 : Z ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hpn) hpZ).ne'
  have hZinv : Z⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hpZ
  refine ⟨ClassInvariantLaw.factorLaw P (truncatedSize sz J) f, ⟨f, hfpos, hZt, rfl⟩, fun τ => ?_,
      fun τ => ?_⟩
  · rw [ClassInvariantLaw.factorLaw_singleton]
    by_cases hτ : sz τ = n
    · have hc : truncatedSize sz J τ = (n : ℕ∞) := (hcls τ).2 hτ
      simp only [hf, hc, if_true, ENNReal.coe_one, one_mul]
      calc Z⁻¹ * P {τ} ≤ p⁻¹ * P {τ} := by gcongr
        _ ≤ X⁻¹ := by
          rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hpn hpt, mul_comm,
            ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hX0) (Or.inl hXt), mul_comm]
          exact hconc τ hτ
    · have hc : truncatedSize sz J τ ≠ (n : ℕ∞) := fun h => hτ ((hcls τ).1 h)
      simp only [hf, hc, if_false, hecoe]
      calc Z⁻¹ * (p / X * P {τ}) ≤ p⁻¹ * (p / X * 1) := by gcongr; exact prob_le_one
        _ = X⁻¹ := by
          rw [mul_one, ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm p⁻¹ X⁻¹, mul_assoc,
            ENNReal.inv_mul_cancel hpn hpt, mul_one]
  · rw [ClassInvariantLaw.factorLaw_singleton, ← mul_assoc]
    gcongr
    calc Z⁻¹ * (f (truncatedSize sz J τ) : ℝ≥0∞) ≤ p⁻¹ * 1 := by gcongr; exact hf1 _
      _ = p⁻¹ := mul_one _

open scoped BigOperators in
/-- **The uniform weights give the most distinct outcomes.** On a finite type, the expected number
of distinct outcomes among `n` independent draws from a probability measure,
`Σ_τ [1 − (1 − Q(τ))^n]`, is at most its value at the uniform weights `1 / Nat.card T`. -/
theorem Occupancy.tsum_one_sub_one_sub_toReal_pow_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Finite T] (Q : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure Q] (n : ℕ) :
    ∑' (τ : T), ((1 : ℝ) - ((1 : ℝ) - ((Q : Set T → ENNReal) {τ}).toReal) ^ n) ≤
      ∑' (_τ : T), ((1 : ℝ) - ((1 : ℝ) - (1 : ℝ) / (↑(Nat.card T) : ℝ)) ^ n) := by
  have := Fintype.ofFinite T
  have h1 : ∑ τ, (Q {τ}).toReal = 1 :=
    (RepeatPenalty.hasSum_toReal_measure_singleton Q).unique (hasSum_fintype _) |>.symm
  have hne : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hN : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => (1 - x) ^ n) :=
    ((convexOn_pow n).comp_affineMap (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ)).subset
      (fun x hx => by simp; linarith [hx.2]) (convex_Icc 0 1)
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => 1 - (1 - x) ^ n) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have e : a * (1 - (1 - x) ^ n) + b * (1 - (1 - y) ^ n) =
        1 - (a * (1 - x) ^ n + b * (1 - y) ^ n) := by linear_combination hab
    linarith
  have hj := hconc.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (Fintype.card T : ℝ))
    (p := fun τ => (Q {τ}).toReal) (fun _ _ => by positivity)
    (by simp [Finset.card_univ])
    (fun τ _ => ⟨ENNReal.toReal_nonneg, by
      have h := (RepeatPenalty.hasSum_toReal_measure_singleton Q)
      exact le_hasSum h τ (fun _ _ => ENNReal.toReal_nonneg)⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, h1, mul_one] at hj
  rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ hN] at hj
  rw [tsum_fintype, tsum_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul]
  linarith

namespace Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T]

/-- **The uniform weights have the least collision probability.** On a finite type, the sum of the
squared point masses of a probability measure is at least `Σ_τ (1 / Nat.card T)²`. -/
theorem sum_inv_card_sq_le_tsum_toReal_measure_singleton_sq (Q : Measure T)
    [IsProbabilityMeasure Q] :
    ∑' _τ : T, (1 / (Nat.card T : ℝ)) ^ 2 ≤ ∑' τ : T, (Q {τ}).toReal ^ 2 := by
  have := Fintype.ofFinite T
  have h1 : ∑ τ, (Q {τ}).toReal = 1 :=
    (RepeatPenalty.hasSum_toReal_measure_singleton Q).unique (hasSum_fintype _) |>.symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun τ => (Q {τ}).toReal)
  rw [h1, Finset.card_univ] at hcs
  have hne : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hN : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [tsum_fintype, tsum_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul]
  rw [div_pow, one_pow, ← div_eq_mul_one_div, sq, div_mul_eq_div_div, div_self hN.ne',
    div_le_iff₀ hN]
  linarith

end Occupancy

end PricedGrammars
