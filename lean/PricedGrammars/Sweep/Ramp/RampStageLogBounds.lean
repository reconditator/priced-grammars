/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import PricedGrammars.Classical.InformationTheory.GibbsInequality
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength

/-!
# The normaliser of a stage law of a ramp, and the ingredients for its frontier

The sweep over a repeat measure `ℛ` (`Ramp.stageLaws`) chooses at stage `j`, ending at the count
`N = N (j + 1)`, when some level qualifies, the ramp of the size family truncated at the frontier,
at the least strength whose run reads at most the budget `δ`. A stage law of this kind is in
*stationarity form* `Q(τ) = P(τ)·e^{−λ ς}/Z` against the base, so its density against the base is at
most `1/Z`. This module proves the bounds on that normaliser `Z` and on the stage part through which
logarithmic bounds on a stage are read: the Gibbs comparison `λ·ℛ_st(Q) ≤ ln(1/Z)`, the union
ceiling `ln(1/Z) ≤ λ·(N − 1)`, the freshness of a class whose outcomes are spread, and the bound
`1/Z ≤ κ^cap_J(λ)` for the truncated ramp.

It also supplies two ingredients for bounding the frontier (`Ramp.truncationLevel`, the least level
`J` at which the budget is attainable and the truncation gap is within the tolerance `η`): a law
whose point masses are small has a small stage part, at every repeat measure; and the real
arithmetic that places a candidate level `J` with the closed form of the truncation gap within the
tolerance once the tail at or beyond `J` is small, together with the logarithm of that candidate.

## Main results

The normaliser of a stage law (any repeat measure, a probability base, a history of probability laws
and, in the first three, a probability law as candidate):

* `Ramp.mul_stagePart_le_log_inv` — for a probability law in stationarity form
  `Q(τ) = P(τ)·e^{−λ ς}/Z`, `Z ∈ (0, 1]`: `λ·ℛ_st(Q) ≤ ln(1/Z)`.
* `Ramp.mul_staleness_le_of_spread` — a class each of whose outcomes carries at most
  `1/X` of the class's base mass has staleness at most `(N − 1)/X` (`N − 1` the other draws).
* `Ramp.log_inv_le_of_stationary` — for a law in stationarity form,
  `ln(1/Z) ≤ λ·(N − 1)`, whatever the gradient bound.
* `Ramp.exists_normalizer_truncatedProjection` — at a finite level `J` and a stage of at least one
  draw, the truncated ramp's point and class masses through one normaliser `Z ∈ (0, 1]` with
  `1/Z ≤ κ^cap_J(λ)`.

Supporting lemmas: `Ramp.ofReal_stagePart_le_tsum`, `Ramp.tsum_indicator_grad_le`,
`Ramp.preimage_truncatedSize_singleton_of_lt`,
`Ramp.staleness_truncatedSize_of_lt`, `Ramp.sq_le_collisionTail`,
`Ramp.mul_add_le_of_eq_mul_exp`.

Ingredients for the frontier:

* `Ramp.mul_stagePart_le_of_le_inv` — at every repeat measure and over a history of probability
  laws, a probability law with point masses at most `1/X` (`X > 0`) has stage part at most
  `(N − 1)/X`, where `N − 1` is the number of the other draws of the run.

Supporting lemmas: `Ramp.closedForm_le_of_le`, `Ramp.mul_tail_le_of_log_le`,
`Ramp.log_candidate_le` (the arithmetic of the candidate level, each with its explicit
positivity and size hypotheses).

## Modeling decisions

* **Law-generic.** Outcomes form a countable type with measurable points; the history is a family
  of probability laws, and the base is a probability law where a statement needs one. On
  derivations the base is the derivation law of proper, strictly positive, subcritical rows and
  the size is the node count.
* **Every repeat measure.** The repeat measure `R` is arbitrary: no hypothesis is made on it. The
  bounds `mul_stagePart_le_log_inv`, `mul_staleness_le_of_spread` and `log_inv_le_of_stationary`
  do not read its gradient bound (`RepeatMeasure.bound`), which grows with the count
  at the collision measure; `exists_normalizer_truncatedProjection` reads it through
  `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`. `mul_stagePart_le_of_le_inv` reads the measure only through
  the fact that each gradient is at most the expected number of the other draws equal to the
  outcome.
* **The arithmetic is scalar.** The frontier's supporting lemmas are inequalities between real
  numbers, stated with the constants `W = Λ³·N·e^{2K}` and `K_q = 16·W·N·e^K·(M + 1)/e₀` written
  out.
* **Laws named, not built.** The laws here are inputs in stationarity form, inputs meeting a point
  bound, or the truncated ramp, named by its formula; nothing here edits a probability or forms
  a law.

## Scope

* The bounds `A ln N + B` on the least strength, the relative entropy and the expected size of a
  stage law are not assembled here; nor is the frontier bounded: the ingredients above are not
  assembled into a bound on `Ramp.truncationLevel`, at any repeat measure. The spread
  hypothesis, point floor and exponential moment under which such bounds would be read are not
  taken here.
* Upper bounds only; no lower bound on any of these quantities is proved here, and the constants
  of the frontier arithmetic are explicit and crude.

## Tags

repeat measure, least strength, normaliser, Gibbs comparison, spread class, staleness, frontier,
truncation gap, stage part, candidate level
-/

@[expose] public section
section StageNormaliser

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-! ### The normaliser of a law in stationarity form -/

/-- **One term of the Gibbs comparison**: when `q = p·e^{L − a}` with `p ≥ 0`,
`q·a + q ≤ q·L + p` (since `1 + y ≤ e^y` at `y = a − L`). -/
lemma mul_add_le_of_eq_mul_exp {p q a L : ℝ} (hp : 0 ≤ p) (hq : q = p * Real.exp (L - a)) :
    q * a + q ≤ q * L + p := by
  have h1 := Real.add_one_le_exp (a - L)
  have he : Real.exp (L - a) * Real.exp (a - L) = 1 := by
    rw [← Real.exp_add]
    simp
  have h0 : 0 ≤ p * Real.exp (L - a) := mul_nonneg hp (Real.exp_pos _).le
  have h2 : p * Real.exp (L - a) * (a - L + 1) ≤ p * Real.exp (L - a) * Real.exp (a - L) :=
    mul_le_mul_of_nonneg_left h1 h0
  have h3 : p * Real.exp (L - a) * Real.exp (a - L) = p := by rw [mul_assoc, he, mul_one]
  have h4 : p * Real.exp (L - a) * a + p * Real.exp (L - a) - p * Real.exp (L - a) * L =
      p * Real.exp (L - a) * (a - L + 1) := by ring
  rw [hq]
  linarith

section Generic

variable {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T}
  {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0}

/-- **The stage part is at most the pairing of the law with its gradient**:
`ℛ_st(Q) = Σ_τ ∫_0^{Q(τ)} φ_τ ≤ Σ_τ Q(τ)·φ_τ(Q(τ))`, each gradient `φ_τ` being nondecreasing. Here
the candidate `Q` and the laws of the history are probability laws. -/
lemma ofReal_stagePart_le_tsum (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] :
    ENNReal.ofReal (R.stagePart F m Q) ≤
      ∑' τ, Q {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) := by
  have hlp := isLawProfile_lawProfile hF
  have hterm : ∀ τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, R.gradient (massProfile F.lawProfile τ) m u ≤
      (Q {τ}).toReal * R.grad F m τ (Q {τ}).toReal := fun τ => by
    have hq0 : 0 ≤ (Q {τ}).toReal := ENNReal.toReal_nonneg
    have hq1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
    have hle : ∫ u in (0 : ℝ)..(Q {τ}).toReal, R.gradient (massProfile F.lawProfile τ) m u ≤
        ∫ _ in (0 : ℝ)..(Q {τ}).toReal, R.grad F m τ (Q {τ}).toReal :=
      intervalIntegral.integral_mono_on hq0 (R.intervalIntegrable_gradient _ m hq0 hq1)
        intervalIntegrable_const fun u hu =>
          R.monotoneOn_gradient _ m (hlp.isMassProfile τ) ⟨hu.1, hu.2.trans hq1⟩
            ⟨hq0, hq1⟩ hu.2
    simpa [mul_comm] using hle
  have hnn : ∀ τ, 0 ≤ ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      R.gradient (massProfile F.lawProfile τ) m u := fun τ =>
    R.integral_gradient_nonneg (hlp.isMassProfile τ) m ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ)
  rw [RepeatMeasure.stagePart, stagePartOf,
    ENNReal.ofReal_tsum_of_nonneg hnn (R.summable_stagePartOf hlp m Q)]
  refine ENNReal.tsum_le_tsum fun τ => (ENNReal.ofReal_le_ofReal (hterm τ)).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top Q _)]

/-- **The strength times the stage part is at most the log of the inverse normaliser.** For a
probability law `Q` in the stationarity form `Q(τ) = P(τ)·e^{−λ ς_{cls τ}}/Z` with `Z ∈ (0, 1]` (`ς`
the class staleness at `Q`): `λ·ℛ_st(Q) ≤ ln(1/Z)`, by the Gibbs comparison
`ln(1/Z) ≥ λ Σ_τ Q(τ)·ς_{cls τ}`. Here the base `P` and the laws of the history are probability
laws. -/
theorem mul_stagePart_le_log_inv (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] {Z : ℝ} (hZ0 : 0 < Z) (hZ1 : Z ≤ 1)
    (hpt : ∀ τ, (Q {τ}).toReal = (P {τ}).toReal *
      Real.exp (-(lam * (staleness P cls R F Q m (cls τ)).toReal)) / Z) :
    lam * R.stagePart F m Q ≤ Real.log Z⁻¹ := by
  set ς : T → ℝ := fun τ => (staleness P cls R F Q m (cls τ)).toReal with hς
  set L : ℝ := Real.log Z⁻¹ with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hZ0).2 hZ1)
  have hς0 : ∀ τ, 0 ≤ ς τ := fun τ => ENNReal.toReal_nonneg
  have hςtop : ∀ τ, staleness P cls R F Q m (cls τ) ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (staleness_le_bound P cls R hF Q m (cls τ))
  have hexp : ∀ τ, (Q {τ}).toReal = (P {τ}).toReal * Real.exp (L - lam * ς τ) := fun τ => by
    change _ = _ * Real.exp (L - lam * (staleness P cls R F Q m (cls τ)).toReal)
    rw [hpt τ, hL, Real.exp_sub, Real.exp_log (inv_pos.2 hZ0), Real.exp_neg]
    field_simp
  -- the pointwise Gibbs comparison, summed
  have hpt2 : ∀ τ, ENNReal.ofReal ((Q {τ}).toReal * (lam * ς τ)) + Q {τ} ≤
      ENNReal.ofReal L * Q {τ} + P {τ} := fun τ => by
    have h := mul_add_le_of_eq_mul_exp ENNReal.toReal_nonneg (hexp τ)
    have ha : 0 ≤ (Q {τ}).toReal * (lam * ς τ) :=
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg lam.coe_nonneg (hς0 τ))
    calc ENNReal.ofReal ((Q {τ}).toReal * (lam * ς τ)) + Q {τ}
        = ENNReal.ofReal ((Q {τ}).toReal * (lam * ς τ) + (Q {τ}).toReal) := by
          rw [ENNReal.ofReal_add ha ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top Q _)]
      _ ≤ ENNReal.ofReal ((Q {τ}).toReal * L + (P {τ}).toReal) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal L * Q {τ} + P {τ} := by
          rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hL0) ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top Q _),
            ENNReal.ofReal_toReal (measure_ne_top P _), mul_comm]
  have hsumQ : ∑' τ, Q {τ} = 1 := by
    have := Measure.tsum_indicator_apply_singleton Q Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this, measure_univ]
  have hsumP : ∑' τ, P {τ} = 1 := by
    have := Measure.tsum_indicator_apply_singleton P Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this, measure_univ]
  have hgibbs : ∑' τ, ENNReal.ofReal ((Q {τ}).toReal * (lam * ς τ)) ≤ ENNReal.ofReal L := by
    have h := ENNReal.tsum_le_tsum hpt2
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, hsumQ, hsumP, mul_one] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h
  -- the pairing with the gradient is the pairing with the class staleness
  set d : ι → ℝ≥0∞ := fun c => ENNReal.ofReal
    (Real.exp (-(lam * (staleness P cls R F Q m c).toReal)) / Z) with hd
  have hdQ : ∀ τ, Q {τ} = d (cls τ) * P {τ} := fun τ =>
    measure_singleton_eq_ofReal_mul (by rw [hpt τ, mul_div_assoc])
  have hpair := tsum_mul_ofReal_grad_eq_tsum_mul_staleness P cls R F Q m hdQ
  have hstage : ENNReal.ofReal (R.stagePart F m Q) ≤
      ∑' τ, Q {τ} * staleness P cls R F Q m (cls τ) :=
    (ofReal_stagePart_le_tsum hF Q).trans_eq hpair
  have hlhs : ENNReal.ofReal (lam * R.stagePart F m Q) ≤
      ∑' τ, ENNReal.ofReal ((Q {τ}).toReal * (lam * ς τ)) := by
    rw [ENNReal.ofReal_mul lam.coe_nonneg]
    refine (by gcongr : ENNReal.ofReal lam * ENNReal.ofReal (R.stagePart F m Q) ≤
      ENNReal.ofReal lam * ∑' τ, Q {τ} * staleness P cls R F Q m (cls τ)).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul lam.coe_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top Q _), ENNReal.ofReal_toReal (hςtop τ)]
    ring
  exact (ENNReal.ofReal_le_ofReal_iff hL0).1 (hlhs.trans hgibbs)

/-- **The union ceiling summed over a set**: `Σ_{τ ∈ s} φ_τ(Q(τ)) ≤ N − 1`, `N − 1` the number of
the other draws of the run (`F.drawCount + (m − 1)`): each gradient is at most the expected number
of the other draws equal to `τ`, and those numbers sum to at most `N − 1` over any set. Here `φ_τ`
is the gradient at `τ`, and the candidate `Q` and the laws of the history are probability laws. -/
lemma tsum_indicator_grad_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (s : Set T) :
    ∑' τ, s.indicator (fun τ => ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
      ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
  set B : T → ℝ≥0∞ := fun τ =>
    ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} + ((m - 1 : ℕ) : ℝ≥0∞) * Q {τ} with hB
  have hpt : ∀ τ, ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤ B τ := fun τ => by
    refine (ENNReal.ofReal_le_ofReal (R.grad_le hF m τ ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ))).trans_eq ?_
    have hk : ∀ k ∈ F.stages, 0 ≤ (F.count k : ℝ) * (F.law k {τ}).toReal := fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add (Finset.sum_nonneg hk)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg hk]
    simp only [hB]
    congr 1
    · refine Finset.sum_congr rfl fun k hk' => ?_
      have := hF k hk'
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hind : ∀ τ, s.indicator B τ =
      ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * s.indicator (fun τ => F.law k {τ}) τ +
        ((m - 1 : ℕ) : ℝ≥0∞) * s.indicator (fun τ => Q {τ}) τ := fun τ => by
    by_cases hτ : τ ∈ s
    · simp only [Set.indicator_of_mem hτ, hB]
    · simp only [Set.indicator_of_notMem hτ, mul_zero, Finset.sum_const_zero, add_zero]
  have hB' : ∑' τ, s.indicator B τ =
      ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k s + ((m - 1 : ℕ) : ℝ≥0∞) * Q s := by
    rw [tsum_congr hind, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
      ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton Q s MeasurableSet.of_discrete]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.tsum_mul_left,
      Measure.tsum_indicator_apply_singleton (F.law k) s MeasurableSet.of_discrete]
  have hle : ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k s + ((m - 1 : ℕ) : ℝ≥0∞) * Q s ≤
      ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
    have h1 : ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k s ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) :=
      Finset.sum_le_sum fun k hk => by
        have := hF k hk
        exact mul_le_of_le_one_right' prob_le_one
    have h2 : ((m - 1 : ℕ) : ℝ≥0∞) * Q s ≤ ((m - 1 : ℕ) : ℝ≥0∞) :=
      mul_le_of_le_one_right' prob_le_one
    calc _ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) + ((m - 1 : ℕ) : ℝ≥0∞) := add_le_add h1 h2
      _ = _ := by rw [DrawFamily.drawCount]; push_cast; rfl
  calc ∑' τ, s.indicator (fun τ => ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ
      ≤ ∑' τ, s.indicator B τ :=
        ENNReal.tsum_le_tsum fun τ => Set.indicator_le_indicator (hpt τ)
    _ = _ := hB'
    _ ≤ _ := hle

/-- **A spread class is fresh**: if every outcome of the class `c` has base mass at most `1/X` of
the class's (`X·P(τ) ≤ P(c)`), its staleness is at most `(N − 1)/X`, `N − 1 = F.drawCount + (m − 1)`
the number of the other draws of the run: `X·ς_c ≤ N − 1`. Here the base `P`, the candidate and the
laws of the history are probability laws. -/
theorem mul_staleness_le_of_spread (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (c : ι) {X : ℝ≥0∞}
    (hX : ∀ τ, cls τ = c → X * P {τ} ≤ P (cls ⁻¹' {c})) :
    X * staleness P cls R F Q m c ≤ ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
  set s := cls ⁻¹' {c} with hs
  set g : T → ℝ≥0∞ := fun τ => ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) with hg
  rw [staleness, ← hs]
  rcases eq_or_ne (P s) 0 with h0 | h0
  · have hz : ∑' τ, s.indicator (fun τ => P {τ} * g τ) τ = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      by_cases hτ : τ ∈ s
      · rw [Set.indicator_of_mem hτ, nonpos_iff_eq_zero.1
          ((measure_mono (Set.singleton_subset_iff.2 hτ)).trans h0.le), zero_mul]
      · exact Set.indicator_of_notMem hτ _
    rw [hz, mul_zero, mul_zero]
    exact zero_le
  have hpt : ∀ τ, X * ((P s)⁻¹ * s.indicator (fun τ => P {τ} * g τ) τ) ≤ s.indicator g τ := by
    intro τ
    by_cases hτ : τ ∈ s
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      have h1 : (P s)⁻¹ * (X * P {τ}) ≤ 1 :=
        (by gcongr; exact hX τ hτ : (P s)⁻¹ * (X * P {τ}) ≤ (P s)⁻¹ * P s).trans_eq
          (ENNReal.inv_mul_cancel h0 (measure_ne_top _ _))
      calc X * ((P s)⁻¹ * (P {τ} * g τ)) = (P s)⁻¹ * (X * P {τ}) * g τ := by ring
        _ ≤ 1 * g τ := by gcongr
        _ = g τ := one_mul _
    · simp [Set.indicator_of_notMem hτ]
  calc X * ((P s)⁻¹ * ∑' τ, s.indicator (fun τ => P {τ} * g τ) τ)
      = ∑' τ, X * ((P s)⁻¹ * s.indicator (fun τ => P {τ} * g τ) τ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ∑' τ, s.indicator g τ := ENNReal.tsum_le_tsum hpt
    _ ≤ _ := tsum_indicator_grad_le hF Q s

/-- **The normaliser of a law in stationarity form is at least `e^{−λ(N − 1)}`**: every class
staleness is at most `N − 1 = F.drawCount + (m − 1)` (the union ceiling), so `ln(1/Z) ≤ λ·(N − 1)`,
whatever the measure's gradient bound. Here `λ` is the strength, `Z > 0`, and the base, the law in
stationarity form and the laws of the history are probability laws. -/
theorem log_inv_le_of_stationary (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] {Z : ℝ} (hZ0 : 0 < Z)
    (hpt : ∀ τ, (Q {τ}).toReal = (P {τ}).toReal *
      Real.exp (-(lam * (staleness P cls R F Q m (cls τ)).toReal)) / Z) :
    Real.log Z⁻¹ ≤ lam * ((F.drawCount + (m - 1) : ℕ) : ℝ) := by
  set N1 : ℝ := ((F.drawCount + (m - 1) : ℕ) : ℝ) with hN1
  have hς : ∀ τ, (staleness P cls R F Q m (cls τ)).toReal ≤ N1 := fun τ => by
    have h := mul_staleness_le_of_spread (P := P) (cls := cls) (R := R) (m := m) hF Q (cls τ)
      (X := 1) (fun τ' hτ' => by
        rw [one_mul]
        exact measure_mono (Set.singleton_subset_iff.2 hτ'))
    rw [one_mul] at h
    rw [hN1, ← ENNReal.toReal_natCast]
    exact ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  have hc : ∀ τ, ENNReal.ofReal (Real.exp (-(lam * N1)) / Z) * P {τ} ≤ 1 * Q {τ} := fun τ => by
    rw [one_mul, ← ENNReal.ofReal_toReal (measure_ne_top Q {τ}), hpt τ,
      ← ENNReal.ofReal_toReal (measure_ne_top P {τ}), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-(lam * N1)) ≤
        Real.exp (-(lam * (staleness P cls R F Q m (cls τ)).toReal)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hς τ) lam.coe_nonneg))
    calc Real.exp (-(lam * N1)) / Z * (P {τ}).toReal
        = (P {τ}).toReal * Real.exp (-(lam * N1)) / Z := by ring
      _ ≤ _ := by gcongr
  have h := mul_measure_le_mul_measure_of_singleton hc Set.univ
  rw [measure_univ, measure_univ, mul_one, one_mul, ENNReal.ofReal_le_one] at h
  have hZ : Real.exp (-(lam * N1)) ≤ Z := (div_le_one hZ0).1 h
  rw [Real.log_inv, neg_le]
  calc -(lam * N1) = Real.log (Real.exp (-(lam * N1))) := (Real.log_exp _).symm
    _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos _) hZ

end Generic

/-! ### The truncated ramp's normaliser against the capped ratio bound -/

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- **Below the level the truncated size class is the size class**: for `n < J`, the class `n`
of `truncatedSize sz J` is the size class `n`. -/
lemma preimage_truncatedSize_singleton_of_lt (sz : T → ℕ) {J n : ℕ} (hn : n < J) :
    truncatedSize sz J ⁻¹' {(n : ℕ∞)} = sz ⁻¹' {n} := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, truncatedSize_eq]
  constructor
  · intro h
    rcases le_total (sz τ) J with hle | hle
    · rw [min_eq_left (by exact_mod_cast hle)] at h
      exact_mod_cast h
    · rw [min_eq_right (by exact_mod_cast hle)] at h
      exact absurd (by exact_mod_cast h : J = n) (by omega)
  · intro h
    rw [h, min_eq_left (by exact_mod_cast hn.le)]

omit [MeasurableSingletonClass T] [Countable T] in
/-- **Below the level the staleness over the truncated classes is the staleness over the
sizes.** -/
lemma staleness_truncatedSize_of_lt (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) {J n : ℕ} (hn : n < J) :
    staleness P (truncatedSize sz J) R F Q m (n : ℕ∞) = staleness P sz R F Q m n := by
  simp only [staleness, preimage_truncatedSize_singleton_of_lt sz hn]

/-- **The truncated ramp's inverse normaliser is at most `κ^cap_J(λ)`.** The ramp `Q_{λ,J}` over the
family truncated at a finite level `J` has point masses `P(τ)·e^{−λ ς}/Z` and class masses
`P(c)·e^{−λ ς_c}/Z` (`ς` the staleness of the truncated class) with `Z ∈ (0, 1]`, and
`1/Z ≤ κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`: the first since every staleness is at most `Λ`, the
gradient bound of the stage; the second since `x = 1/Z` with `s_n = ς_n` is feasible in the
definition of `κ_J(λ)` (the Gibbs inequality against the size law of `Q_{λ,J}` below `J`, and the
curvature bound on each size class below `J`). History of probability laws, a stage of at least one
draw, a probability base on countable outcomes.
-/
theorem exists_normalizer_truncatedProjection (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧
      (∀ τ, ((truncatedProjection P sz J R F m lam : Measure T) {τ}).toReal =
        ((P : Measure T) {τ}).toReal * Real.exp (-(lam * (staleness (P : Measure T)
          (truncatedSize sz J) R F (truncatedProjection P sz J R F m lam) m
            (truncatedSize sz J τ)).toReal)) / Z) ∧
      (∀ c, ((truncatedProjection P sz J R F m lam : Measure T)
          (truncatedSize sz J ⁻¹' {c})).toReal =
        ((P : Measure T) (truncatedSize sz J ⁻¹' {c})).toReal * Real.exp (-(lam *
          (staleness (P : Measure T) (truncatedSize sz J) R F
            (truncatedProjection P sz J R F m lam) m c).toReal)) / Z) ∧
      ENNReal.ofReal Z⁻¹ ≤ rampRatioCap P sz R F m lam J := by
  set Q := truncatedProjection P sz J R F m lam with hQdef
  obtain ⟨Z, hZl, hZu, hpt, hcls⟩ :=
    (isMinimizer_truncatedProjection P R sz J hF hm lam).exists_factor hF hm
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  refine ⟨Z, hZ0, hZu, hpt, hcls, le_min (ENNReal.ofReal_le_ofReal ?_) ?_⟩
  · calc Z⁻¹ ≤ (Real.exp (-(lam * R.bound F m)))⁻¹ := inv_anti₀ (Real.exp_pos _) hZl
      _ = Real.exp (lam * R.bound F m) := by rw [Real.exp_neg, inv_inv]
  set ς : ℕ → ℝ := fun n => (staleness (P : Measure T) sz R F Q m n).toReal with hς
  have hς0 : ∀ n, 0 ≤ ς n := fun n => ENNReal.toReal_nonneg
  have hpt' : ∀ n < J, ∀ τ, sz τ = n → ((Q : Measure T) {τ}).toReal =
      ((P : Measure T) {τ}).toReal * (Real.exp (-(lam * ς n)) / Z) := fun n hn τ hτ => by
    have hc : truncatedSize sz J τ = (n : ℕ∞) := by
      have : τ ∈ truncatedSize sz J ⁻¹' {(n : ℕ∞)} := by
        rw [preimage_truncatedSize_singleton_of_lt sz hn]
        exact hτ
      exact this
    rw [hpt τ, mul_div_assoc, hc, staleness_truncatedSize_of_lt _ sz R F _ m hn]
  have hcls' : ∀ n < J, ((Q : Measure T) (sz ⁻¹' {n})).toReal =
      ((P : Measure T) (sz ⁻¹' {n})).toReal * Real.exp (-(lam * ς n)) / Z := fun n hn => by
    have := hcls (n : ℕ∞)
    rwa [preimage_truncatedSize_singleton_of_lt sz hn,
      staleness_truncatedSize_of_lt _ sz R F _ m hn] at this
  by_cases h0 : (Q : Measure T) {τ | sz τ < J} = 0
  · rw [rampRatioBound_of_eq_zero h0]
    exact le_top
  classical
  rw [rampRatioBound, if_neg h0]
  set q : ℕ → ℝ := fun n => belowLevelLaw P sz R F m lam J n with hq
  set p : ℕ → ℝ := fun n => ((P : Measure T) (sz ⁻¹' {n})).toReal with hp
  set b : ℕ → ℝ := fun n => Z⁻¹ * (p n * Real.exp (-(lam * ς n))) with hb
  have hb_eq : ∀ n < J, b n = ((Q : Measure T) (sz ⁻¹' {n})).toReal := fun n hn => by
    rw [hcls' n hn]
    simp only [hb, hp]
    field_simp
  have hq1 : ∑ n ∈ Finset.range J, q n = 1 := sum_belowLevelLaw P sz R F m lam J h0
  have hq0 : ∀ n, 0 ≤ q n := fun n => belowLevelLaw_nonneg P sz R F m lam J n
  have hqp : ∀ n, q n ≠ 0 → 0 < p n := by
    intro n hn
    have hQn : (Q : Measure T) (sz ⁻¹' {n}) ≠ 0 := by
      intro h
      apply hn
      simp only [hq, belowLevelLaw, ← hQdef, h, ENNReal.toReal_zero, zero_div]
    have hdom := mul_measure_le_mul_measure_of_singleton (c := 1)
      (fun τ => (one_mul ((Q : Measure T) {τ})).symm ▸
        ((isMinimizer_truncatedProjection P R sz J hF hm lam).density_bounds hF hm τ).2)
      (sz ⁻¹' {n})
    have hPn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0 := by
      intro h
      rw [h, mul_zero, one_mul] at hdom
      exact hQn (le_antisymm hdom zero_le)
    exact ENNReal.toReal_pos hPn (measure_ne_top _ _)
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb]
    exact mul_nonneg (inv_nonneg.2 hZ0.le) (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  have hgibbs : 0 ≤ ∑ n ∈ Finset.range J, q n * Real.log (q n / b n) := by
    have := Real.sum_mul_log_div_nonneg (ι := Fin J) (a := fun i => q i)
      (b := fun i => b i) (fun i => hq0 i) (fun i => hb0 i)
      (fun i hi => by
        have := hqp i hi
        simp only [hb]
        positivity)
      (by
        rw [Fin.sum_univ_eq_sum_range (fun i => b i) J, Fin.sum_univ_eq_sum_range (fun i => q i) J,
          hq1, Finset.sum_congr rfl fun n hn => hb_eq n (Finset.mem_range.1 hn),
          ← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, sum_measure_sizeClass]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    rwa [Fin.sum_univ_eq_sum_range (fun i => q i * Real.log (q i / b i)) J] at this
  have hterm : ∀ n, q n * Real.log (q n / b n) =
      q n * Real.log (q n / p n) + lam * (q n * ς n) - q n * Real.log Z⁻¹ := by
    intro n
    rcases eq_or_ne (q n) 0 with h | h
    · simp [h]
    have hpn := hqp n h
    have hqn : 0 < q n := lt_of_le_of_ne (hq0 n) (Ne.symm h)
    rw [hb, Real.log_div hqn.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hpn.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hqn.ne' hpn.ne']
    ring
  have hlog : Real.log Z⁻¹ ≤ belowLevelEntropy P sz R F m lam J +
      lam * ∑ n ∈ Finset.range J, belowLevelLaw P sz R F m lam J n * ς n := by
    have hs : ∑ n ∈ Finset.range J, q n * Real.log (q n / b n) =
        belowLevelEntropy P sz R F m lam J + lam * ∑ n ∈ Finset.range J, q n * ς n -
          Real.log Z⁻¹ := by
      rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hq1, one_mul]
      rfl
    rw [hs] at hgibbs
    linarith
  refine le_iSup₂_of_le (f := fun (x : ℝ) _ => ENNReal.ofReal x) Z⁻¹
    ⟨(one_le_inv₀ hZ0).2 hZu, ς, fun n hn => ⟨hς0 n, ?_⟩, hlog⟩ le_rfl
  refine (toReal_staleness_le_of_singleton_eq (P : Measure T) sz R hF (Q : Measure T) m n
    (div_nonneg (Real.exp_pos _).le hZ0.le) fun τ hτ => hpt' n hn τ hτ).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

/-! ### The order-two tail at one outcome -/

/-- **`P(τ₀)² ≤ Σ_{n ≥ J} S_n(2)`** for an outcome `τ₀` of size at least `J`, `S_n(2)` the sum of
the squared base masses at size `n` (a probability base on countable outcomes). -/
lemma sq_le_collisionTail (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) {J : ℕ} {τ₀ : T}
    (hJ : J ≤ sz τ₀) : P {τ₀} ^ 2 ≤ collisionTail P sz J := by
  rw [collisionTail_eq_tsum]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum τ₀)
  rw [Set.indicator_of_mem (show τ₀ ∈ {τ | J ≤ sz τ} from hJ)]

end Ramp

end PricedGrammars

end StageNormaliser

section FrontierIngredients

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-! ### Small point masses, small stage part -/

/-- **A law with small point masses has a small stage part**: if `Q(τ) ≤ 1/X` everywhere
(`X > 0`), then `X·ℛ_st(Q) ≤ N − 1`, `N − 1 = F.drawCount + (m − 1)` the number of the other draws
of the run: each gradient is at most the expected number of the other draws equal to `τ`, and
those numbers sum to `N − 1`. -/
theorem mul_stagePart_le_of_le_inv (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] {X : ℝ} (hX : 0 < X) (hQ : ∀ τ, Q {τ} ≤ ENNReal.ofReal X⁻¹) :
    X * R.stagePart F m Q ≤ ((F.drawCount + (m - 1) : ℕ) : ℝ) := by
  have h1 := ofReal_stagePart_le_tsum (R := R) (m := m) hF Q
  have h2 : ∑' τ, Q {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤
      ENNReal.ofReal X⁻¹ * ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
    have hg := tsum_indicator_grad_le (R := R) (m := m) hF Q Set.univ
    simp only [Set.indicator_univ] at hg
    calc ∑' τ, Q {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)
        ≤ ∑' τ, ENNReal.ofReal X⁻¹ * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) :=
          ENNReal.tsum_le_tsum fun τ => by gcongr; exact hQ τ
      _ = ENNReal.ofReal X⁻¹ * ∑' τ, ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hX.le)] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [inv_mul_eq_div, le_div_iff₀ hX] at h4
  linarith

/-! ### Arithmetic of the candidate level -/

/-- **The closed form of the truncation gap is within the tolerance at a small tail**: with
`W = Λ³·N·e^{2K}` (`Λ ≥ 1`, `N ≥ 1`, `K ≥ 0`, `m ≤ N`) and `0 ≤ ε ≤ e₀/(16W)`, `0 < e₀ ≤ min(1, η)`:
`2Λε + Λ·(m/2)e^{2K}·(e^{2Λε} − 1)² ≤ η`. -/
lemma closedForm_le_of_le {Λ N K m ε e₀ η : ℝ} (hΛ1 : 1 ≤ Λ) (hN1 : 1 ≤ N) (hK0 : 0 ≤ K)
    (hmN : m ≤ N) (hε0 : 0 ≤ ε) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (he₀η : e₀ ≤ η)
    (hεb : ε ≤ e₀ / (16 * (Λ ^ 3 * N * Real.exp (2 * K)))) :
    2 * Λ * ε + Λ * (m / 2 * Real.exp (2 * K)) * (Real.exp (2 * Λ * ε) - 1) ^ 2 ≤ η := by
  set v : ℝ := Λ ^ 3 * N * Real.exp (2 * K) with hv
  have hv1 : 1 ≤ v := by
    have h1 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ1
    have h2 : 1 ≤ Real.exp (2 * K) := Real.one_le_exp (by positivity)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Λ ^ 3 * N * Real.exp (2 * K) := by gcongr
  have hv0 : 0 < v := by linarith
  have hΛW : Λ ≤ v := by
    have h1 : Λ ≤ Λ ^ 3 := by
      calc Λ = Λ ^ 1 := (pow_one _).symm
        _ ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have h2 : 1 ≤ N * Real.exp (2 * K) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ N * Real.exp (2 * K) := by gcongr; exact Real.one_le_exp (by positivity)
    have h3 : Λ ^ 3 * 1 ≤ Λ ^ 3 * (N * Real.exp (2 * K)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hv, mul_assoc]
    linarith
  have hεW : v * ε ≤ e₀ / 16 := by
    have := mul_le_mul_of_nonneg_left hεb hv0.le
    rwa [show v * (e₀ / (16 * v)) = e₀ / 16 by field_simp] at this
  have hε16 : ε ≤ 1 / 16 := by
    have : ε ≤ v * ε := le_mul_of_one_le_left hε0 hv1
    linarith
  set y : ℝ := 2 * Λ * ε with hy
  have hy0 : 0 ≤ y := by positivity
  have hy8 : y ≤ e₀ / 8 := by
    have h1 : Λ * ε ≤ v * ε := mul_le_mul_of_nonneg_right hΛW hε0
    rw [hy]
    linarith
  have hey : Real.exp y - 1 ≤ 3 * y := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h5 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    have h3 : Real.exp y ≤ 3 := by
      have h7 : Real.exp y * (7 / 8) ≤ Real.exp y * (1 - y) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
      linarith
    have h4 : Real.exp y - 1 ≤ Real.exp y * y := by
      have : Real.exp y * (1 - y) = Real.exp y - Real.exp y * y := by ring
      linarith
    have h6 : Real.exp y * y ≤ 3 * y := mul_le_mul_of_nonneg_right h3 hy0
    linarith
  have hey0 : 0 ≤ Real.exp y - 1 := by linarith [Real.one_le_exp hy0]
  have hsq : (Real.exp y - 1) ^ 2 ≤ 9 * y ^ 2 := by
    have := pow_le_pow_left₀ hey0 hey 2
    linarith [show (3 * y) ^ 2 = 9 * y ^ 2 by ring]
  have ht2 : Λ * (m / 2 * Real.exp (2 * K)) * (Real.exp y - 1) ^ 2 ≤ 18 * v * ε ^ 2 :=
    calc Λ * (m / 2 * Real.exp (2 * K)) * (Real.exp y - 1) ^ 2
        ≤ Λ * (N / 2 * Real.exp (2 * K)) * (9 * y ^ 2) := by gcongr
      _ = 18 * v * ε ^ 2 := by rw [hy, hv]; ring
  have ht3 : 18 * v * ε ^ 2 ≤ 18 / 16 * e₀ * ε := by
    have : 18 * v * ε ^ 2 = 18 * (v * ε) * ε := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hεW hε0
    linarith
  have ht4 : 18 / 16 * e₀ * ε ≤ 18 / 256 * e₀ := by
    have := mul_le_mul_of_nonneg_left hε16 (by positivity : (0 : ℝ) ≤ 18 / 16 * e₀)
    linarith
  linarith

/-- **The tail at a level past the logarithm of `K_q`**: with `K_q = 16·v·N·e^K·(M + 1)/e₀`
(`v, N, e₀ > 0`, `M ≥ 0`) and `ln K_q ≤ t·J`, `N·e^K·(M·e^{−tJ}) ≤ e₀/(16v)`. -/
lemma mul_tail_le_of_log_le {v N K M t J e₀ : ℝ} (hv0 : 0 < v) (hN0 : 0 < N) (hM0 : 0 ≤ M)
    (he₀ : 0 < e₀)
    (hJ : Real.log (16 * v * N * Real.exp K * (M + 1) / e₀) ≤ t * J) :
    N * Real.exp K * (M * Real.exp (-(t * J))) ≤ e₀ / (16 * v) := by
  set Kq : ℝ := 16 * v * N * Real.exp K * (M + 1) / e₀ with hKq
  have hKq0 : 0 < Kq := by positivity
  have hexp : Kq * Real.exp (-(t * J)) ≤ 1 := by
    have : Real.exp (-(t * J)) ≤ Real.exp (-Real.log Kq) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log Kq), Real.exp_log hKq0] at this
    calc Kq * Real.exp (-(t * J)) ≤ Kq * Kq⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hKq0.ne'
  rw [le_div_iff₀ (by positivity)]
  have h3 : Kq * e₀ = 16 * v * N * Real.exp K * (M + 1) := by
    rw [hKq]
    field_simp
  have hE : 0 ≤ 16 * v * N * Real.exp K * Real.exp (-(t * J)) := by positivity
  have h4 : N * Real.exp K * (M * Real.exp (-(t * J))) * (16 * v) ≤
      16 * v * N * Real.exp K * (M + 1) * Real.exp (-(t * J)) := by
    have : N * Real.exp K * (M * Real.exp (-(t * J))) * (16 * v) =
        16 * v * N * Real.exp K * Real.exp (-(t * J)) * M := by ring
    rw [this]
    have h5 : 16 * v * N * Real.exp K * (M + 1) * Real.exp (-(t * J)) =
        16 * v * N * Real.exp K * Real.exp (-(t * J)) * M +
          16 * v * N * Real.exp K * Real.exp (-(t * J)) := by ring
    rw [h5]
    linarith
  have h5 : 16 * v * N * Real.exp K * (M + 1) * Real.exp (-(t * J)) =
      e₀ * (Kq * Real.exp (-(t * J))) := by rw [← h3]; ring
  rw [h5] at h4
  have := mul_le_mul_of_nonneg_left hexp he₀.le
  linarith

/-- **The logarithm of `K_q`**: with `W = Λ³·N·e^{2K}` (`Λ, N, e₀ > 0`, `M ≥ 0`),
`ln(16·W·N·e^K·(M + 1)/e₀) ≤ ln 16 + 3Λ + 2 ln N + 3K + M + |ln e₀|`. -/
lemma log_candidate_le {Λ N K M e₀ : ℝ} (hΛ0 : 0 < Λ) (hN0 : 0 < N) (hM0 : 0 ≤ M)
    (he₀ : 0 < e₀) :
    Real.log (16 * (Λ ^ 3 * N * Real.exp (2 * K)) * N * Real.exp K * (M + 1) / e₀) ≤
      Real.log 16 + 3 * Λ + 2 * Real.log N + 3 * K + M + |Real.log e₀| := by
  have heq : Real.log (16 * (Λ ^ 3 * N * Real.exp (2 * K)) * N * Real.exp K * (M + 1) / e₀) =
      Real.log 16 + 3 * Real.log Λ + 2 * Real.log N + 3 * K + Real.log (M + 1) -
        Real.log e₀ := by
    rw [Real.log_div (by positivity) he₀.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hN0.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) hN0.ne', Real.log_pow, Real.log_exp, Real.log_exp]
    push_cast
    ring
  have h1 : Real.log Λ ≤ Λ := (Real.log_le_sub_one_of_pos hΛ0).trans (by linarith)
  have h2 : Real.log (M + 1) ≤ M := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < M + 1)
    linarith
  have h3 := neg_le_abs (Real.log e₀)
  rw [heq]
  linarith

end Ramp

end PricedGrammars

end FrontierIngredients
