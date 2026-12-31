/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProductMeasure
import PricedGrammars.Classical.Probability.GaussianTilt

/-!
# Le Cam's third lemma

Let `P_i` and `Q_i` be probability measures on spaces `Ω_i` (which may change with `i`), with
`Q_i` the measure with density `W_i ≥ 0` against `P_i` (the likelihood ratio `dQ_i/dP_i`).
**Le Cam's third lemma** computes the limit law of a statistic `X_i` under `Q_i` from the joint
limit law of `(X_i, W_i)` under `P_i`: if `(X_i, W_i)` converges in law under `P_i` to a law `ν`
on `E × ℝ` whose second coordinate has mean one, then `X_i` converges in law under `Q_i` to the
law `L(B) = ∫ 1_B(x)·w dν(x, w)`. In the **Gaussian case** the log-likelihood ratio is
asymptotically a linear functional `⟪y, b⟫ − bᵀSb/2` of a centred Gaussian vector `y ~ 𝒩(0, S)`,
and the limit under `Q_i` of a statistic converging to `f(y)` is the law of `f(y)` for
`y ~ 𝒩(Sb, S)`.

Two tools come first: Slutsky's lemma on spaces that change with the index, and the exact-ratio
limit (the integral step of the third lemma, with the mean-one condition replacing uniform
integrability).

## Main results

* `MeasureTheory.tendsto_integral_of_tendsto_measure_norm_sub` — Slutsky's lemma on varying
  spaces: a sequence of random vectors at vanishing distance in probability from a sequence that
  converges in law converges in law to the same limit.
* `MeasureTheory.tendsto_integral_mul_of_tendsto_integral_prod` — the exact-ratio limit: if
  `(Y_i, W_i)` converges in law to `ν`, every `W_i` is nonnegative and has mean one for all large
  `i`, and the second coordinate under `ν` has mean one, then `𝔼[g(Y_i)·W_i] → ∫ g(y)·w dν`.
* `ProbabilityTheory.tendsto_integral_withDensity_of_tendsto_integral_prod` — **Le Cam's third
  lemma**, general form.
* `ProbabilityTheory.tendsto_integral_withDensity_exp_of_tendsto_integral_gaussian` — **Le Cam's
  third lemma**, Gaussian form.

## Modeling decisions

* **Convergence in law by test functions.** Every convergence in law is written as the convergence
  of the integrals of every bounded continuous function, against a limit law. This is what
  convergence in distribution means, and it can be stated for measures that are probability
  measures only for large `i` (the `Q_i` here).
* **Varying spaces.** The spaces `Ω i` are a family indexed by `i`, as for the `n`-sample spaces
  of a sequence of experiments.
* **The likelihood ratio is a density.** `Q_i` is assumed to be `P_i.withDensity W_i` for all
  large `i`; the ratio is a real function, read in `ℝ≥0∞` through `ENNReal.ofReal`.
* **The mean-one condition is on the limit.** The hypothesis `∫ w dν = 1` is the condition of the
  third lemma; the nonnegativity of the limit ratio is derived, not assumed.

## Scope

* The `Q_i` are taken absolutely continuous with respect to the `P_i` (for large `i`); the part of
  the classical lemma that handles a singular part of `Q_i` is not covered.
* Limits of lower mean (`∫ w dν < 1`, no contiguity) are not treated.
* The Gaussian form is stated for a centred Gaussian vector `y`, a statistic whose limit is a
  continuous function of `y`, and a log-likelihood ratio whose limit is exactly
  `⟪y, b⟫ − bᵀSb/2`; a jointly Gaussian limit of another shape is not treated directly.

## References

* L. Le Cam, *Locally asymptotically normal families of distributions*, Univ. California Publ.
  Statist. **3** (1960), 37–98.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Thm 6.6 and
  Example 6.7.

## Tags

Le Cam's third lemma, contiguity, likelihood ratio, Slutsky, convergence in law
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory BoundedContinuousFunction

namespace MeasureTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **Slutsky's lemma on varying spaces.** If `X_i` converges in law under `P_i` to `ν` and the
distance `‖Y_i − X_i‖` tends to zero in probability, then `Y_i` converges in law to `ν`. Here every
`P_i` and `ν` are probability measures. -/
theorem tendsto_integral_of_tendsto_measure_norm_sub {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} [l.IsCountablyGenerated] {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hY : ∀ i, AEMeasurable (Y i) (P i)) {ν : Measure E} [IsProbabilityMeasure ν]
    (hXν : ∀ f : E →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (X i ω) ∂P i) l (𝓝 (∫ x, f x ∂ν)))
    (hXY : ∀ ε, 0 < ε → Tendsto (fun i => P i {ω | ε ≤ ‖Y i ω - X i ω‖}) l (𝓝 0))
    (f : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, f (Y i ω) ∂P i) l (𝓝 (∫ x, f x ∂ν)) := by
  -- all the spaces at once, under the product measure
  set Q : Measure (∀ i, Ω i) := Measure.infinitePi P with hQ
  have hev : ∀ i, MeasurePreserving (Function.eval i) Q (P i) :=
    measurePreserving_eval_infinitePi P
  have hX' : ∀ i, AEMeasurable (fun ω : ∀ j, Ω j => X i (ω i)) Q := fun i =>
    (hX i).comp_quasiMeasurePreserving (hev i).quasiMeasurePreserving
  have hY' : ∀ i, AEMeasurable (fun ω : ∀ j, Ω j => Y i (ω i)) Q := fun i =>
    (hY i).comp_quasiMeasurePreserving (hev i).quasiMeasurePreserving
  have htr : ∀ i (F : E → ℝ), Continuous F → ∀ Z : Ω i → E, AEMeasurable Z (P i) →
      ∫ ω, F (Z ω) ∂P i = ∫ ω, F (Z (ω i)) ∂Q := by
    intro i F hF Z hZ
    have hZ' : AEMeasurable Z (Q.map (Function.eval i)) := by rwa [(hev i).map_eq]
    rw [← (hev i).map_eq, integral_map (hev i).measurable.aemeasurable
      (hF.comp_aestronglyMeasurable hZ'.aestronglyMeasurable)]
  have hint : ∀ (μ : Measure E) (Z : (∀ j, Ω j) → E), AEMeasurable Z Q → ∀ g : E →ᵇ ℝ,
      ∫ x, g x ∂(Q.map Z) = ∫ ω, g (Z ω) ∂Q := fun _ Z hZ g =>
    integral_map hZ g.continuous.aestronglyMeasurable
  have hdX : TendstoInDistribution (fun i ω => X i (ω i)) l id (fun _ => Q) ν := by
    refine ⟨hX', aemeasurable_id, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
      fun g => ?_⟩
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    refine (hXν g).congr fun i => ?_
    rw [hint ν _ (hX' i) g, htr i g g.continuous (X i) (hX i)]
  have hdiff : TendstoInMeasure Q
      ((fun i ω => Y i (ω i)) - fun i ω => X i (ω i)) l 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (hXY ε hε).congr fun i => ?_
    have hs : NullMeasurableSet {ω | ε ≤ ‖Y i ω - X i ω‖} (P i) :=
      nullMeasurableSet_le aemeasurable_const ((hY i).sub (hX i)).norm
    rw [← (hev i).measure_preimage hs]
    congr 1
    ext ω
    simp
  have hdY := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hdX hdiff hY'
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hdY.tendsto f
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at this
  refine this.congr fun i => ?_
  rw [hint ν _ (hY' i) f, htr i f f.continuous (Y i) (hY i)]

/-- **The exact-ratio limit.** If the pairs `(Y_i, W_i)` converge in law to `ν` (integrals of
bounded continuous functions converge), every `W_i` is nonnegative with mean one (eventually), and
the second coordinate under `ν` has mean one, then `𝔼[g(Y_i)·W_i]` converges to `∫ g(y)·w dν(y, w)`
for every bounded continuous g. Here every `P_i` and `ν` are finite measures. -/
theorem tendsto_integral_mul_of_tendsto_integral_prod {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {Y : ∀ i, Ω i → E} {W : ∀ i, Ω i → ℝ} {ν : Measure (E × ℝ)}
    [IsFiniteMeasure ν]
    (hY : ∀ i, AEMeasurable (Y i) (P i)) (hWm : ∀ i, AEMeasurable (W i) (P i))
    (hW : ∀ i ω, 0 ≤ W i ω) (hWint : ∀ᶠ i in l, ∫ ω, W i ω ∂P i = 1)
    (hνint : ∫ z, z.2 ∂ν = 1)
    (h : ∀ f : E × ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (Y i ω, W i ω) ∂P i) l (𝓝 (∫ z, f z ∂ν)))
    (g : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (Y i ω) * W i ω ∂P i) l (𝓝 (∫ z, g z.1 * z.2 ∂ν)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- the second coordinate under the limit is nonnegative
  have hνW : ∀ᵐ z ∂ν, 0 ≤ z.2 := by
    set fn : E × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => min (max (-z.2) 0) 1) (by fun_prop) 1 (fun z => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · exact (neg_one_lt_zero.le.trans (le_min (le_max_right _ _) zero_le_one))
        · exact min_le_right _ _) with hfn
    have h0 : ∀ i ω, fn (Y i ω, W i ω) = 0 := fun i ω => by
      simp [hfn, hW i ω]
    have hlim := h fn
    simp only [h0, integral_zero] at hlim
    have hint0 : ∫ z, fn z ∂ν = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have hnn : 0 ≤ (fn : E × ℝ → ℝ) := fun z => le_min (le_max_right _ _) zero_le_one
    have hae := (integral_eq_zero_iff_of_nonneg hnn (fn.integrable ν)).1 hint0
    filter_upwards [hae] with z hz
    simp only [hfn, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.zero_apply] at hz
    by_contra hneg
    push Not at hneg
    have : min (max (-z.2) 0) 1 > 0 :=
      lt_min (lt_max_of_lt_left (by linarith)) zero_lt_one
    linarith
  -- the truncations `T_K w = max (min w K) 0`
  set T : ℝ → ℝ → ℝ := fun K w => max (min w K) 0 with hT
  have hTc : ∀ K, Continuous (T K) := fun K => (continuous_id.min continuous_const).max
    continuous_const
  have hTnn : ∀ K w, 0 ≤ T K w := fun K w => le_max_right _ _
  have hTle : ∀ K w, 0 ≤ K → T K w ≤ K := fun K w hK => max_le (min_le_right _ _) hK
  have hTw : ∀ K w, 0 ≤ w → T K w ≤ w := fun K w hw => max_le (min_le_left _ _) hw
  have hTb : ∀ K w, 0 ≤ K → ‖T K w‖ ≤ K := fun K w hK => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hTnn K w)]; exact hTle K w hK
  set C := ‖g‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hgb : ∀ x, |g x| ≤ C := fun x => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x
  have hνi : Integrable (fun z : E × ℝ => z.2) ν :=
    Integrable.of_integral_ne_zero (by rw [hνint]; exact one_ne_zero)
  -- the limit truncations converge to the mean one
  have hlimK : Tendsto (fun K : ℕ => ∫ z, T K z.2 ∂ν) atTop (𝓝 1) := by
    rw [← hνint]
    refine tendsto_integral_of_dominated_convergence (fun z => |z.2|)
      (fun K => ((hTc K).comp continuous_snd).aestronglyMeasurable) hνi.abs
      (fun K => ?_) ?_
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hTnn _ _)]
      exact max_le (min_le_left _ _ |>.trans (le_abs_self _)) (abs_nonneg _)
    · filter_upwards [hνW] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⌈z.2⌉₊)] with K hK
      have : z.2 ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hK)
      simp only [hT, min_eq_left this, max_eq_left hz]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * C + 2) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.1 hlimK) δ hδ0).exists
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [Real.dist_eq] at hK
  -- the two bounded continuous test functions at level `K`
  set fT : E × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => T K z.2)
    ((hTc K).comp continuous_snd) K (fun z => hTb K z.2 hK0)
  set fgT : E × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => g z.1 * T K z.2) ((g.continuous.comp continuous_fst).mul
      ((hTc K).comp continuous_snd)) (C * K) (fun z => by
        rw [norm_mul]; exact mul_le_mul (g.norm_coe_le_norm _) (hTb K z.2 hK0)
          (norm_nonneg _) hC0)
  have h1 := (Metric.tendsto_nhds.1 (h fT)) δ hδ0
  have h2 := (Metric.tendsto_nhds.1 (h fgT)) δ hδ0
  filter_upwards [h1, h2, hWint] with i hi1 hi2 hi3
  simp only [fT, fgT, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq] at hi1 hi2
  have hWi : Integrable (W i) (P i) :=
    Integrable.of_integral_ne_zero (by rw [hi3]; exact one_ne_zero)
  have hTi : Integrable (fun ω => T K (W i ω)) (P i) :=
    (integrable_const (K : ℝ)).mono
      ((hTc K).measurable.comp_aemeasurable (hWm i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hTb K _ hK0).trans (Real.le_norm_self _))
  have hgY : AEStronglyMeasurable (fun ω => g (Y i ω)) (P i) :=
    (g.continuous.measurable.comp_aemeasurable (hY i)).aestronglyMeasurable
  have hgW : Integrable (fun ω => g (Y i ω) * W i ω) (P i) :=
    hWi.bdd_mul hgY (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
  have hgT : Integrable (fun ω => g (Y i ω) * T K (W i ω)) (P i) :=
    hTi.bdd_mul hgY (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
  -- the sample side
  have hs : |∫ ω, g (Y i ω) * W i ω ∂P i - ∫ ω, g (Y i ω) * T K (W i ω) ∂P i|
      ≤ C * (1 - ∫ ω, T K (W i ω) ∂P i) := by
    rw [← integral_sub hgW hgT, ← hi3, ← integral_sub hWi hTi, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) ((hWi.sub hTi).const_mul C)
      (Eventually.of_forall fun ω => ?_))
    dsimp only
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hgb _) (le_of_eq (abs_of_nonneg (sub_nonneg.2 (hTw K _ (hW i ω)))))
      (abs_nonneg _) hC0
  -- the limit side
  have hνT : Integrable (fun z : E × ℝ => T K z.2) ν :=
    (integrable_const (K : ℝ)).mono ((hTc K).comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => (hTb K _ hK0).trans (Real.le_norm_self _))
  have hνgW : Integrable (fun z : E × ℝ => g z.1 * z.2) ν :=
    hνi.bdd_mul (g.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => g.norm_coe_le_norm _)
  have hνgT : Integrable (fun z : E × ℝ => g z.1 * T K z.2) ν :=
    hνT.bdd_mul (g.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => g.norm_coe_le_norm _)
  have hl : |∫ z, g z.1 * z.2 ∂ν - ∫ z, g z.1 * T K z.2 ∂ν| ≤ C * (1 - ∫ z, T K z.2 ∂ν) := by
    rw [← integral_sub hνgW hνgT, ← hνint, ← integral_sub hνi hνT, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae
      (by fun_prop) ((hνi.sub hνT).const_mul C) ?_)
    filter_upwards [hνW] with z hz
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hgb _) (le_of_eq (abs_of_nonneg (sub_nonneg.2 (hTw K _ hz))))
      (abs_nonneg _) hC0
  rw [Real.dist_eq]
  have hKabs : 1 - ∫ z, T K z.2 ∂ν < δ := by
    have := (abs_lt.1 hK).1; linarith
  have e1 : 1 - ∫ ω, T K (W i ω) ∂P i < 2 * δ := by
    have := (abs_lt.1 hi1).1; linarith
  calc |∫ ω, g (Y i ω) * W i ω ∂P i - ∫ z, g z.1 * z.2 ∂ν|
      ≤ |∫ ω, g (Y i ω) * W i ω ∂P i - ∫ ω, g (Y i ω) * T K (W i ω) ∂P i|
        + |∫ ω, g (Y i ω) * T K (W i ω) ∂P i - ∫ z, g z.1 * T K z.2 ∂ν|
        + |∫ z, g z.1 * z.2 ∂ν - ∫ z, g z.1 * T K z.2 ∂ν| := by
        have e2 := abs_sub_le (∫ ω, g (Y i ω) * W i ω ∂P i)
          (∫ ω, g (Y i ω) * T K (W i ω) ∂P i) (∫ z, g z.1 * z.2 ∂ν)
        have e3 := abs_sub_le (∫ ω, g (Y i ω) * T K (W i ω) ∂P i)
          (∫ z, g z.1 * T K z.2 ∂ν) (∫ z, g z.1 * z.2 ∂ν)
        rw [abs_sub_comm (∫ z, g z.1 * T K z.2 ∂ν)] at e3
        linarith
    _ ≤ C * (2 * δ) + δ + C * δ := by
        refine add_le_add (add_le_add (hs.trans ?_) hi2.le) (hl.trans ?_)
        · exact mul_le_mul_of_nonneg_left e1.le hC0
        · exact mul_le_mul_of_nonneg_left hKabs.le hC0
    _ < ε := by
        have : C * (2 * δ) + δ + C * δ = (3 * C + 1) * δ := by ring
        rw [this, hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **Le Cam's third lemma.** Let `Q_i` have density `W_i ≥ 0` against `P_i` and be a probability
measure, for all large `i`. If `(X_i, W_i)` under `P_i` converges in law to `ν` and the second
coordinate under `ν` has mean one, then `X_i` under `Q_i` converges in law to the law
`B ↦ ∫ 1_B(x)·w dν(x, w)`: the integral of every bounded continuous `g` converges to `∫ g(x)·w dν`.
Here every `P_i` and `ν` are finite measures. -/
theorem tendsto_integral_withDensity_of_tendsto_integral_prod {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X : ∀ i, Ω i → E} {W : ∀ i, Ω i → ℝ} {ν : Measure (E × ℝ)}
    [IsFiniteMeasure ν]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hWm : ∀ i, AEMeasurable (W i) (P i))
    (hW : ∀ i ω, 0 ≤ W i ω)
    (hQ : ∀ᶠ i in l, Q i = (P i).withDensity fun ω => ENNReal.ofReal (W i ω))
    (hQprob : ∀ᶠ i in l, IsProbabilityMeasure (Q i)) (hνint : ∫ z, z.2 ∂ν = 1)
    (h : ∀ f : E × ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (X i ω, W i ω) ∂P i) l (𝓝 (∫ z, f z ∂ν)))
    (g : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂Q i) l (𝓝 (∫ z, g z.1 * z.2 ∂ν)) := by
  have hWint : ∀ᶠ i in l, ∫ ω, W i ω ∂P i = 1 := by
    filter_upwards [hQ, hQprob] with i hi hprob
    have h1 : ∫⁻ ω, ENNReal.ofReal (W i ω) ∂P i = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hi, measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hW i))
      (hWm i).aestronglyMeasurable, h1, ENNReal.toReal_one]
  refine (tendsto_integral_mul_of_tendsto_integral_prod hX hWm hW hWint hνint h g).congr' ?_
  filter_upwards [hQ] with i hi
  rw [hi, integral_withDensity_eq_integral_toReal_smul₀ (hWm i).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (hW i ω), smul_eq_mul, mul_comm]

/-- **Le Cam's third lemma, Gaussian form.** Let `Q_i` have density `exp Λ_i` against `P_i` and be a
probability measure, for all large `i`. If, under `P_i`, the pair `(X_i, Λ_i)` converges in law to
`(f(y), ⟪y, b⟫ − bᵀSb/2)` for `y ~ 𝒩(0, S)` and a continuous `f`, then `X_i` under `Q_i` converges
in law to the law of `f(y)` for `y ~ 𝒩(Sb, S)`. Here every `P_i` is a finite measure and `S` is
positive semidefinite. -/
theorem tendsto_integral_withDensity_exp_of_tendsto_integral_gaussian
    {P Q : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (b : EuclideanSpace ℝ κ) {f : EuclideanSpace ℝ κ → E}
    (hf : Continuous f) {X : ∀ i, Ω i → E} {Λ : ∀ i, Ω i → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hΛ : ∀ i, AEMeasurable (Λ i) (P i))
    (hQ : ∀ᶠ i in l, Q i = (P i).withDensity fun ω => ENNReal.ofReal (Real.exp (Λ i ω)))
    (hQprob : ∀ᶠ i in l, IsProbabilityMeasure (Q i))
    (h : ∀ F : E × ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, F (X i ω, Λ i ω) ∂P i) l
      (𝓝 (∫ y, F (f y, inner ℝ y b - WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b) / 2)
        ∂multivariateGaussian 0 S)))
    (g : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂Q i) l
      (𝓝 (∫ y, g (f y) ∂multivariateGaussian (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) S)) := by
  set c := WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b) with hc
  set N := multivariateGaussian (0 : EuclideanSpace ℝ κ) S with hN
  set ρ : EuclideanSpace ℝ κ → ℝ := fun y => Real.exp (inner ℝ y b - c / 2) with hρ
  set j : EuclideanSpace ℝ κ → E × ℝ := fun y => (f y, ρ y) with hj
  have hjc : Continuous j := by simp only [hj, hρ]; fun_prop
  set ν := N.map j with hν
  have hνint : ∫ z, z.2 ∂ν = 1 := by
    rw [hν, integral_map hjc.aemeasurable continuous_snd.aestronglyMeasurable]
    have : ∀ y, (j y).2 = Real.exp (inner ℝ y b) * Real.exp (-(c / 2)) := fun y => by
      simp [hj, hρ, sub_eq_add_neg, Real.exp_add]
    simp_rw [this, integral_mul_const, hN, integral_exp_inner_multivariateGaussian hS,
      inner_zero_left, zero_add, ← Real.exp_add, hc, add_neg_cancel, Real.exp_zero]
  have hexp : Continuous fun p : E × ℝ => (p.1, Real.exp p.2) := by fun_prop
  have h' : ∀ F : E × ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, F (X i ω, Real.exp (Λ i ω)) ∂P i) l
      (𝓝 (∫ z, F z ∂ν)) := by
    intro F
    have := h (F.compContinuous ⟨_, hexp⟩)
    simp only [compContinuous_apply, ContinuousMap.coe_mk] at this
    rw [hν, integral_map hjc.aemeasurable F.continuous.aestronglyMeasurable]
    exact this
  have hlim := tendsto_integral_withDensity_of_tendsto_integral_prod hX
    (fun i => Real.measurable_exp.comp_aemeasurable (hΛ i)) (fun i ω => (Real.exp_pos _).le)
    hQ hQprob hνint h' g
  convert hlim using 2
  rw [integral_map hjc.aemeasurable (by fun_prop),
    ← withDensity_exp_inner_multivariateGaussian hS b, ← hN,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hj, hρ, hc, mul_comm]

end ProbabilityTheory
