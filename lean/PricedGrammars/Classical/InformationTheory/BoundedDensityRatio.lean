/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.InformationTheory.RelativeEntropy
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# Bounded density ratios: relative entropy, `ℓ¹` distance and size

Two laws `Q`, `Q'` on a countable set whose point masses stay within a bounded ratio are close:
if `Q'{τ} ≤ e^t·Q{τ}` everywhere then `KL(Q' ‖ Q) ≤ t`, and if `e^{−t} ≤ Q'{τ}/Q{τ} ≤ e^t`
everywhere then the `ℓ¹` distance is at most `e^t − 1`. A law with density at most `e^λ`
against a base with a finite exponential moment of the size has a bounded expected size, and the
base's mass from a size `J` on decays exponentially in `J`.

## Main results

* `InformationTheory.discreteRelEntropy_le_of_le_mul_exp`,
  `InformationTheory.tsum_ofReal_abs_sub_le` —
  the relative entropy and the `ℓ¹` distance under a bounded ratio, for probability laws;
  `InformationTheory.nonneg_of_le_mul_exp` — the exponent of such a ratio is nonnegative.
* `InformationTheory.nonneg_of_lintegral_exp_size_le` — a real bound on an exponential moment of
  a probability law is nonnegative.
* `InformationTheory.lintegral_size_le_of_le_mul_exp` — for `λ, M ≥ 0`, a density at most `e^λ`
  against a base with exponential moment at most `M` of order `t > 0` gives expected size at
  most `2λ/t + 2M/t`;
  `InformationTheory.one_sub_sum_le_of_lintegral_exp` — the base's mass from size `J` on is at most
  `M e^{−tJ}` (Markov).

## Modeling decisions

* **Values in `[0, ∞]`, no subtraction of infinities.** The divergence and the pointwise
  integrand are read in `ℝ≥0∞`; the `ℓ¹` distance is `Σ_τ ofReal |Q'{τ} − Q{τ}|`.
* **Laws named, not built.** Every law here is an argument; nothing forms a law from another or
  edits a probability.

## Scope

Inequalities between two given laws under a bounded ratio, and the two size bounds above, for a
size function on a countable set. No minimiser, projection or Pythagorean inequality is stated
here, and no law is constructed.

## Tags

relative entropy, bounded density ratio, `ℓ¹` distance, exponential moment, Markov inequality
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace InformationTheory

open ProbabilityTheory.Occupancy (tsum_measure_singleton)

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-! ### Pointwise facts -/

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The three-point identity of one integrand**: at `q = w·e^{a − b}` with `a, b, w, q' ≥ 0`,
`klTerm(q', w) + q + q'·b = klTerm(q', q) + w + q'·a`, all terms in `[0, ∞]`. -/
lemma klTerm_add_eq_of_eq_mul_exp {q' w a b : ℝ} (hq' : 0 ≤ q') (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    klTerm q' w + ENNReal.ofReal (w * Real.exp (a - b)) + ENNReal.ofReal (q' * b) =
      klTerm q' (w * Real.exp (a - b)) + ENNReal.ofReal w + ENNReal.ofReal (q' * a) := by
  rcases hq'.eq_or_lt with h0 | hpos
  · subst h0
    rw [klTerm_of_nonpos le_rfl, klTerm_of_nonpos le_rfl, zero_mul, zero_mul, add_comm
      (ENNReal.ofReal w)]
  rcases hw.eq_or_lt with hw0 | hwpos
  · subst hw0
    rw [zero_mul, klTerm_of_pos_of_nonpos hpos le_rfl]
    simp
  have hq : 0 < w * Real.exp (a - b) := mul_pos hwpos (Real.exp_pos _)
  rw [klTerm_of_pos hpos hwpos, klTerm_of_pos hpos hq,
    ← ENNReal.ofReal_add (InformationTheory.klReal_nonneg hpos.le hwpos) hq.le,
    ← ENNReal.ofReal_add (add_nonneg (InformationTheory.klReal_nonneg hpos.le hwpos) hq.le)
      (mul_nonneg hpos.le hb),
    ← ENNReal.ofReal_add (InformationTheory.klReal_nonneg hpos.le hq) hwpos.le,
    ← ENNReal.ofReal_add (add_nonneg (InformationTheory.klReal_nonneg hpos.le hq) hwpos.le)
      (mul_nonneg hpos.le ha)]
  congr 1
  rw [Real.log_div hpos.ne' hwpos.ne', Real.log_div hpos.ne' hq.ne',
    Real.log_mul hwpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

omit [MeasurableSingletonClass T] [Countable T] in
/-- **A mass within `Q'{τ} + |Q'{τ} − Q{τ}|`**, paired with a weight at most one. Here `Q` and `Q'`
are finite measures and `τ` is a point. -/
lemma measure_singleton_mul_le_add {Q Q' : Measure T} [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    {g : ℝ≥0∞} (hg : g ≤ 1) (τ : T) :
    Q {τ} * g ≤ Q' {τ} * g + ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| := by
  have h : Q {τ} ≤ Q' {τ} + ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ}),
      ← ENNReal.ofReal_toReal (measure_ne_top Q' {τ}),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), ENNReal.toReal_ofReal
        ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le ((Q' {τ}).toReal - (Q {τ}).toReal)])
  calc Q {τ} * g ≤ (Q' {τ} + ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal|) * g := by gcongr
    _ = Q' {τ} * g + ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| * g := add_mul _ _ _
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' hg

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The integrand under a bounded ratio**: for `q, q' ≥ 0`, `q' ≤ e^t·q` gives
`klTerm(q', q) + q' ≤ q'·t + q` (the integrand is `q'·ln(q'/q) − q' + q` and `ln(q'/q) ≤ t`). -/
lemma klTerm_add_le_of_le_mul_exp {q q' t : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hle : q' ≤ Real.exp t * q) :
    klTerm q' q + ENNReal.ofReal q' ≤ ENNReal.ofReal (q' * t) + ENNReal.ofReal q := by
  rcases hq'.eq_or_lt with h0 | hpos
  · subst h0
    rw [klTerm_of_nonpos le_rfl, ENNReal.ofReal_zero, add_zero, zero_mul, ENNReal.ofReal_zero,
      zero_add]
  have hqpos : 0 < q := by
    by_contra hn
    have : q = 0 := le_antisymm (not_lt.1 hn) hq
    rw [this, mul_zero] at hle
    linarith
  rw [klTerm_of_pos hpos hqpos, ← ENNReal.ofReal_add (InformationTheory.klReal_nonneg hpos.le hqpos)
    hpos.le]
  have hlog : Real.log (q' / q) ≤ t := by
    rw [Real.log_le_iff_le_exp (div_pos hpos hqpos), div_le_iff₀ hqpos]
    exact hle
  refine (ENNReal.ofReal_le_ofReal (show q' * Real.log (q' / q) - q' + q + q' ≤ q' * t + q by
    nlinarith)).trans ?_
  exact ENNReal.ofReal_add_le

omit [MeasurableSingletonClass T] [Countable T] in
/-- **A ratio in `[e^{−t}, e^t]` moves a mass by at most `(e^t − 1)` times it.** -/
lemma abs_sub_le_of_mem_exp {q q' t : ℝ} (hq : 0 ≤ q)
    (hlo : Real.exp (-t) * q ≤ q') (hhi : q' ≤ Real.exp t * q) :
    |q' - q| ≤ (Real.exp t - 1) * q := by
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Distances between two laws -/

/-- **A bounded ratio bounds the relative entropy**: for probability laws `Q` and `Q'` with
`Q'{τ} ≤ e^t·Q{τ}` everywhere, `KL(Q' ‖ Q) ≤ t`. -/
theorem discreteRelEntropy_le_of_le_mul_exp (Q Q' : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] {t : ℝ} (h : ∀ τ, Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ}) :
    discreteRelEntropy Q' Q ≤ ENNReal.ofReal t := by
  have hpt : ∀ τ, klTerm (Q' {τ}).toReal (Q {τ}).toReal + Q' {τ} ≤
      Q' {τ} * ENNReal.ofReal t + Q {τ} := fun τ => by
    have hle : (Q' {τ}).toReal ≤ Real.exp t * (Q {τ}).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _))
        (h τ)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le] at this
    have := klTerm_add_le_of_le_mul_exp ENNReal.toReal_nonneg ENNReal.toReal_nonneg hle
    rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at this
  have hsum := ENNReal.tsum_le_tsum hpt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      ProbabilityTheory.Occupancy.tsum_measure_singleton Q',
    ProbabilityTheory.Occupancy.tsum_measure_singleton Q, one_mul] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hsum

/-- **A bounded ratio between probability laws has a nonnegative exponent**: for probability laws
`Q` and `Q'` with `Q'{τ} ≤ e^t·Q{τ}` everywhere, `0 ≤ t`. -/
theorem nonneg_of_le_mul_exp (Q Q' : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] {t : ℝ} (h : ∀ τ, Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ}) :
    0 ≤ t := by
  have h1 := ENNReal.tsum_le_tsum h
  rwa [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton Q',
    ProbabilityTheory.Occupancy.tsum_measure_singleton Q, mul_one, ENNReal.one_le_ofReal,
    Real.one_le_exp_iff] at h1

/-- **A ratio in `[e^{−t}, e^t]` bounds the `ℓ¹` distance**: `Σ_τ |Q'{τ} − Q{τ}| ≤ e^t − 1`, for
probability laws `Q` and `Q'`. -/
theorem tsum_ofReal_abs_sub_le (Q Q' : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] {t : ℝ}
    (h : ∀ τ, ENNReal.ofReal (Real.exp (-t)) * Q {τ} ≤ Q' {τ} ∧
      Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ}) :
    ∑' τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| ≤ ENNReal.ofReal (Real.exp t - 1) := by
  have ht : 0 ≤ t := nonneg_of_le_mul_exp Q Q' fun τ => (h τ).2
  have hpt : ∀ τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| ≤
      ENNReal.ofReal (Real.exp t - 1) * Q {τ} := fun τ => by
    have hfin : ∀ x : ℝ, ENNReal.ofReal x * Q {τ} ≠ ⊤ := fun x =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)
    have hlo := ENNReal.toReal_mono (measure_ne_top Q' _) (h τ).1
    have hhi := ENNReal.toReal_mono (hfin _) (h τ).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hlo hhi
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ}), ← ENNReal.ofReal_mul
      (by linarith [Real.add_one_le_exp t]), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_of_mem_exp ENNReal.toReal_nonneg hlo hhi)
  calc ∑' τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal|
      ≤ ∑' τ, ENNReal.ofReal (Real.exp t - 1) * Q {τ} := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (Real.exp t - 1) := by
        rw [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton Q, mul_one]

/-! ### Size bounds -/

omit [MeasurableSingletonClass T] [Countable T] in
/-- **An exponential moment of a probability law is nonnegative**: a real `M` whose `ENNReal.ofReal`
bounds the moment `∫ e^{t·sz} dP` of order `t > 0` of a size is itself nonnegative. -/
theorem nonneg_of_lintegral_exp_size_le (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂P ≤ ENNReal.ofReal M) : 0 ≤ M := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hM
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by rw [lintegral_one, measure_univ]
      _ ≤ _ := lintegral_mono fun τ =>
          ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  exact zero_le_one.trans (ENNReal.one_le_ofReal.1 h1)

section Minimizer

variable {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {m : ℕ}
  {lam : ℝ≥0}

open Filter Topology in
/-- **The expected size under a bounded density.** For `λ ≥ 0` and `M ≥ 0`: if a probability law
`μ` has density at most `e^λ` against a base whose exponential moment of order `t > 0` of the
size is at most `M`, then the expected size under `μ` is at most `2λ/t + 2M/t`. -/
theorem lintegral_size_le_of_le_mul_exp {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (P μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ]
    (sz : T → ℕ) {lam t M : ℝ} (ht : (0 : ℝ) < t) (hlam : (0 : ℝ) ≤ lam) (hM0 : (0 : ℝ) ≤ M)
    (hd : ∀ (τ : T), (μ : Set T → ENNReal) {τ} ≤ ENNReal.ofReal (Real.exp lam) * (P : Set T →
      ENNReal) {τ})
    (hM : ∫⁻ (τ : T), ENNReal.ofReal (Real.exp (t * (↑(sz τ) : ℝ))) ∂P ≤ ENNReal.ofReal M) :
    ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂μ ≤ ENNReal.ofReal ((2 : ℝ) * lam / t + (2 : ℝ) * M / t) := by
  have hpt : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * lam / t + 2 / t * Real.exp (-lam) * Real.exp (t * x) := by
    intro x hx
    have hA : 0 ≤ 2 / t * Real.exp (-lam) * Real.exp (t * x) := by positivity
    by_cases hc : t * x ≤ 2 * lam
    · have : x ≤ 2 * lam / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    · push Not at hc
      have h1 : t * x / 2 ≤ Real.exp (t * x / 2) := by
        linarith [Real.add_one_le_exp (t * x / 2)]
      have h2 : Real.exp (t * x / 2) ≤ Real.exp (-lam) * Real.exp (t * x) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h3 : x ≤ 2 / t * Real.exp (-lam) * Real.exp (t * x) := by
        rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ ht]
        linarith
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam) ht.le]
  have hdens : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂μ ≤
      ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal M := by
    rw [lintegral_countable'] at hM ⊢
    calc ∑' τ, ENNReal.ofReal (Real.exp (t * sz τ)) * μ {τ}
        ≤ ∑' τ, ENNReal.ofReal (Real.exp lam) *
            (ENNReal.ofReal (Real.exp (t * sz τ)) * P {τ}) :=
          ENNReal.tsum_le_tsum fun τ => by
            rw [mul_left_comm]
            gcongr
            exact hd τ
      _ = ENNReal.ofReal (Real.exp lam) *
            ∑' τ, ENNReal.ofReal (Real.exp (t * sz τ)) * P {τ} := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal M := by gcongr
  calc ∫⁻ τ, (sz τ : ℝ≥0∞) ∂μ
      ≤ ∫⁻ τ, (ENNReal.ofReal (2 * lam / t) + ENNReal.ofReal (2 / t * Real.exp (-lam)) *
          ENNReal.ofReal (Real.exp (t * sz τ))) ∂μ := by
        refine lintegral_mono fun τ => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hpt _ (Nat.cast_nonneg _))
    _ = ENNReal.ofReal (2 * lam / t) + ENNReal.ofReal (2 / t * Real.exp (-lam)) *
          ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ Measurable.of_discrete]
    _ ≤ ENNReal.ofReal (2 * lam / t) + ENNReal.ofReal (2 / t * Real.exp (-lam)) *
          (ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal M) := by gcongr
    _ = ENNReal.ofReal (2 * lam / t + 2 * M / t) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [show 2 / t * Real.exp (-lam) * (Real.exp lam * M) =
          2 / t * (Real.exp (-lam) * Real.exp lam) * M by ring, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero]
        ring

open Filter Topology in
/-- **The exponential tail of the sizes** (Markov's inequality): if the exponential moment of order
`t ≥ 0` of the size under a probability law is at most `M`, the mass of the sizes from `J` on,
`1 − Σ_{k<J} p_k` with `p_k` the mass of the size `k`, is at most `M e^{−tJ}`. -/
theorem one_sub_sum_le_of_lintegral_exp {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (P : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure P] (sz : T → ℕ)
    {t M : ℝ} (ht : (0 : ℝ) ≤ t)
    (hM : ∫⁻ (τ : T), ENNReal.ofReal (Real.exp (t * (↑(sz τ) : ℝ))) ∂P ≤ ENNReal.ofReal M) (J : ℕ) :
    (1 : ENNReal) - ∑ k ∈ Finset.range J, (P : Set T → ENNReal) (sz ⁻¹' {k}) ≤ ENNReal.ofReal (M *
    Real.exp (-(t * (↑J : ℝ)))) := by
  have hsplit : (1 : ℝ≥0∞) ≤ P {τ | J ≤ sz τ} + ∑ k ∈ Finset.range J, P (sz ⁻¹' {k}) := by
    have hU : (Set.univ : Set T) = {τ | J ≤ sz τ} ∪ ⋃ k ∈ Finset.range J, sz ⁻¹' {k} := by
      ext τ
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
      by_cases h : J ≤ sz τ
      · exact Or.inl h
      · exact Or.inr ⟨sz τ, by omega, rfl⟩
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P {τ | J ≤ sz τ} + P (⋃ k ∈ Finset.range J, sz ⁻¹' {k}) := by
          rw [hU]
          exact measure_union_le _ _
      _ = P {τ | J ≤ sz τ} + ∑ k ∈ Finset.range J, P (sz ⁻¹' {k}) := by
          rw [measure_biUnion_finset]
          · intro a _ b _ hab
            exact (Set.disjoint_singleton.2 hab).preimage sz
          · exact fun _ _ => MeasurableSet.of_discrete
  have hMk : ENNReal.ofReal (Real.exp (t * J)) * P {τ | J ≤ sz τ} ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hM
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ Measurable.of_discrete.aemeasurable
      (ENNReal.ofReal (Real.exp (t * J))))
    gcongr
    intro hτ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hτ) ht
  have hP : P {τ | J ≤ sz τ} ≤ ENNReal.ofReal (M * Real.exp (-(t * J))) := by
    have he0 : ENNReal.ofReal (Real.exp (t * J)) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; exact Real.exp_pos _
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl ENNReal.ofReal_ne_top)] at hMk
    refine hMk.trans (le_of_eq ?_)
    rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  rw [tsub_le_iff_right]
  exact hsplit.trans (by gcongr)

end Minimizer

end InformationTheory
