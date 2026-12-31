/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses

/-!
# The limit law of a conditioned generation at every proper law

Under a proper law `Q`, given that a derivation from `R` finishes and has a node at depth `n`, the
generation of depth `n` has size of order `n` when `R` has positive critical height. This module
shows that in the limit the generation holds only rules of critical height at most one, and gives
its limit law in the tail vector at critical height one: along all `n` and at every period the
transform of the limit is `1 - (t / (1 + t)) ^ (2 ^ (-k))` at critical height `k + 1`. It also
carries conditional laws given a node at depth `n` from the law of the finite derivations to `Q`.

## Main results

* `exists_tendsto_law_dotProduct_of_criticalHeight` — the limit of `⟨gen_n, κ₀⟩ / n`, at every
  period: the exponential law of mean one at critical height one; at critical height two or more a
  law of no finite mean, exponential for no mean.
* `not_integrable_and_ne_expOfMean` — the last clause, for every law on `[0, ∞)` with that
  transform.
* `tendsto_cond_two_le_criticalHeight` — a rule of critical height two or more occurs in
  generation `n` with probability tending to zero.
* `map_cond_lt_height_finishingLaw` — a conditional law given a node at depth `n`, read on the
  finite derivations.
* `exists_isPeriod_finishingLaw` — a property of the periods under `Q` of the critical classes of
  height one below a rule passes to their periods under the law of the finite derivations.

## Modeling decisions

* The laws are conditional laws of `finiteDerivationMeasure`, the measure that gives each finite
  derivation its probability under `Q`: given `n < height`, the derivation finishes and has a node
  at depth `n`.
* The critical classes are those of `M_Q` whose rules finish with probability one, and
  `sizesThrough` of a rule and a class is nonempty when a finite derivation of positive probability
  from the rule passes through the class. Their periods are read on `M_Q`.
* The tail vectors are those of `finishingSystem`, the offspring system of the law of the finite
  derivations.

## Scope

* Finite skeletons, every proper law, every rule of positive critical height. The spectral radius of
  `M_Q` is not bounded.
* The limit law is that of one linear functional, `⟨gen_n, κ₀⟩ / n`; weak convergence, with the
  transform of the limit, no rate.

## Tags

conditioned derivation, Yaglom limit, finishing probability, critical height, period
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PricedGrammars.DepthTail
open scoped Topology Matrix

namespace PricedGrammars.DepthTail

/-- For an exponent `0 < a ≤ 1/2` and `e ≥ 0`, the function `(t / (1 + t)) ^ a` is above `t e`
at some `t > 0`. -/
theorem exists_mul_lt_div_rpow {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) :
    ∃ t : ℝ, 0 < t ∧ t * e < (t / (1 + t)) ^ a := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (2 * (e + 1) ^ 2) := ⟨_, rfl⟩
  have he1 : 0 < e + 1 := by linarith
  have ht : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one (by positivity)]
    nlinarith
  have h1 : (1 / (2 * (e + 1))) ^ 2 = t / 2 := by rw [htdef]; field_simp
  have h2 : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht.le (by linarith) (by linarith)
  have h3 : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨t, ht, lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_ge
    (div_pos ht (by linarith)) h3 ha)⟩
  rw [← Real.sqrt_eq_rpow]
  refine lt_of_lt_of_le ?_ (Real.le_sqrt_of_sq_le (h1.trans_le h2))
  rw [htdef, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The limit law at critical height two or more has no finite mean and is no exponential
law.** A probability law on `[0, ∞)` with transform `1 - (t / (1 + t)) ^ (2 ^ (-k))`, `k ≥ 1`,
does not integrate `x`, and is the exponential law of mean `l` for no `l ≥ 0` (for `l = 0` the
point mass at zero). -/
theorem not_integrable_and_ne_expOfMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ t : ℝ, 0 ≤ t →
      ∫ x, Real.exp (-t * x) ∂μ = 1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) :
    ¬ Integrable (fun x : ℝ => x) μ ∧ ∀ l : ℝ, 0 ≤ l → μ ≠ expOfMean l := by
  have ha0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have ha : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
  refine ⟨fun hint => ?_, fun l hl he => ?_⟩
  · obtain ⟨t, ht, hlt⟩ := exists_mul_lt_div_rpow ha0 ha (integral_nonneg_of_ae hμ)
    have hexp : Integrable (fun x : ℝ => Real.exp (-t * x)) μ :=
      integrable_exp_neg_mul_of_ae_nonneg aemeasurable_id hμ ht.le
    have h1 : ∫ x, (1 - t * x) ∂μ ≤ ∫ x, Real.exp (-t * x) ∂μ :=
      integral_mono ((integrable_const 1).sub (hint.const_mul t)) hexp fun x => by
        have := Real.add_one_le_exp (-t * x)
        change 1 - t * x ≤ Real.exp (-t * x)
        linarith
    rw [integral_sub (integrable_const 1) (hint.const_mul t), integral_const_mul, h t ht.le] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    linarith
  · obtain ⟨t, ht, hlt⟩ := exists_mul_lt_div_rpow ha0 ha hl
    have h1 := h t ht.le
    rw [he, integral_exp_neg_mul_expOfMean hl ht.le] at h1
    have h2 : 0 < 1 + t * l := by positivity
    have h3 : 1 - t * l ≤ 1 / (1 + t * l) := by
      rw [le_div_iff₀ h2]
      nlinarith [mul_nonneg ht.le hl]
    linarith

/-- A probability law on `[0, ∞)` with transform `1 - t / (1 + t)` is the exponential law of
mean one. -/
theorem eq_expMeasure_one_of_integral_exp {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (h : ∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μ : Measure ℝ) = 1 - t / (1 + t)) :
    (μ : Measure ℝ) = expMeasure 1 := by
  have hp := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ⟨expMeasure 1, hp⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
      (fun _ => hμ) (ae_nonneg_expMeasure 1) fun t ht => ?_
    refine Tendsto.congr (fun _ => ?_) tendsto_const_nhds
    rw [h t ht.le]
    refine (integral_exp_neg_mul_expMeasure one_pos ht.le).trans ?_
    field_simp
    ring
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ))
    (tendsto_nhds_unique tendsto_const_nhds hlim)

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **A conditional law given a node at depth `n`, read on the finite derivations.** At a rule that
finishes with positive probability, let `f'` read the derivations with a stop and `f` the
derivations, the same way on the finite derivations. The law of `f'` given a node at depth `n`,
under the law of the finite derivations, is the law of `f` given that the derivation finishes and
has a node at depth `n`, under `Q`. Here `Q` is a proper law. -/
theorem map_cond_lt_height_finishingLaw {α : Type*} [MeasurableSpace α] (hQ : G.IsProperLaw Q)
    {R : V} (hR : 0 < G.extinctionVector Q R) (n : ℕ) {f' : G.withStop.Derivation R → α}
    {f : G.Derivation R → α} (hf : ∀ τ : G.Derivation R, f' τ.withStop = f τ) :
    ((CriticalSize.derivPMFOfConsistent (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ))
      (mass_finishingLaw hQ) R).toMeasure[|{τ | n < DerivationLaw.height τ}]).map f' =
      ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map f := by
  rw [map_cond_finishingLaw hQ hR _ hf]
  exact congrArg (fun s => ((G.finiteDerivationMeasure Q hQ R)[|s]).map f)
    (Set.ext fun τ => by simp [Derivation.height_withStop])

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

open scoped Classical in
/-- If every critical class of height one below `R` whose rules finish with probability one has
under `Q` a period with the property `P`, then every critical class of height one that `R` reaches
under the law of the finite derivations has a period with the property `P`. Here `Q` is a proper
law. -/
theorem exists_isPeriod_finishingLaw (hQ : G.IsProperLaw Q) {R : V} {P : ℕ → Prop}
    (hH : ∀ C : Set V, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      (G.sizesThrough Q R C).Nonempty → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ P h)
    (C : Set V) (hC : IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C)
    (h1 : ∀ c ∈ C, ruleHeight (G.withStop.meanMatrix (G.finishingLaw Q)) c = 1)
    (hRC : ∃ c ∈ C, (G.withStop.meanMatrix (G.finishingLaw Q)).Reachable R c) :
    ∃ (c₀ : C) (h : ℕ), ((G.withStop.meanMatrix (G.finishingLaw Q)).submatrix
      (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ P h := by
  rw [meanMatrix_finishingLaw] at hC hRC
  simp only [meanMatrix_finishingLaw] at h1
  have hCC := (isCriticalClass_extinctionDualRows_iff hQ).1 hC
  obtain ⟨c, hc⟩ := hC.1.nonempty
  obtain ⟨c₀, h, hp, hP⟩ := hH C hCC (by
    rw [← classHeight_extinctionDualRows hQ hCC, ← ruleHeight_eq_classHeight
      (meanMatrix_extinctionDualRows_nonneg hQ) hC hc, h1 c hc])
    ((reachesClass_extinctionDualRows_iff hQ hCC R).1 (Or.inr hRC))
  refine ⟨c₀, h, ?_, hP⟩
  have : (G.withStop.meanMatrix (G.finishingLaw Q)).submatrix (Subtype.val : C → V)
      (Subtype.val : C → V) = (G.meanMatrix Q).submatrix (Subtype.val : C → V)
        (Subtype.val : C → V) := by
    ext a b
    rw [meanMatrix_finishingLaw]
    exact meanMatrix_extinctionDualRows_of_eq_one hQ (hCC.2 a a.2) b
  rw [this]
  exact hp

/-- **A conditioned generation holds no rule of critical height two or more, at every proper
law.** At a rule `R` of critical height `k + 1`, given that the derivation finishes and has a
node at depth `n`, the probability that generation `n` holds a rule of critical height at least
two tends to zero. -/
theorem tendsto_cond_two_le_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {R : V}
    (hR : G.criticalHeight Q R = k + 1) :
    Tendsto (fun n : ℕ =>
      ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).real
        {τ | ∃ S, 2 ≤ G.criticalHeight Q S ∧ DerivationLaw.derivCensus τ n S ≠ 0}) atTop (𝓝 0) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  have h := tendsto_cond_lt_height_two_le_ruleHeight _ (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) (R := R) (k := k)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR])
  simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ] at h
  refine h.congr fun n => ?_
  have h1 := congrArg (fun μ : Measure (V → ℕ) =>
      μ.real {j : V → ℕ | ∃ S, 2 ≤ G.criticalHeight Q S ∧ j S ≠ 0})
    (map_cond_lt_height_finishingLaw hQ hq n (f' := fun τ => DerivationLaw.derivCensus τ n)
      (f := fun τ => DerivationLaw.derivCensus τ n) fun τ => Derivation.derivCensus_withStop τ n)
  beta_reduce at h1
  rw [map_measureReal_apply Measurable.of_discrete (Set.to_countable _).measurableSet,
    map_measureReal_apply Measurable.of_discrete (Set.to_countable _).measurableSet] at h1
  exact h1

/-- **The limit law of `⟨gen_n, κ₀⟩ / n` at every proper law and every period.** `κ₀` is the
tail vector at critical height one of the law of the finite derivations and `R` a rule of
critical height `k + 1`. The law of `⟨gen_n, κ₀⟩ / n`, given that the derivation finishes and
has a node at depth `n`, converges weakly, along all `n`, to a probability law on `[0, ∞)` with
transform `1 - (t / (1 + t)) ^ (2 ^ (-k))` at every `t ≥ 0`. At critical height one (`k = 0`) it
is the exponential law of mean one; at critical height two or more it has no finite mean and is
no exponential law of any mean. -/
theorem exists_tendsto_law_dotProduct_of_criticalHeight (hQ : G.IsProperLaw Q) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.finishingSystem Q hQ) 0 κ₀) {k : ℕ} {R : V}
    (hR : G.criticalHeight Q R = k + 1) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ₀ / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ, Tendsto ν atTop (𝓝 μ₀) ∧
        (∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ) =
          1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) ∧
        (k = 0 → (μ₀ : Measure ℝ) = expMeasure 1) ∧
        (1 ≤ k → ¬ Integrable (fun x : ℝ => x) (μ₀ : Measure ℝ) ∧
          ∀ l : ℝ, 0 ≤ l → (μ₀ : Measure ℝ) ≠ expOfMean l) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  obtain ⟨ν, hν, μ₀, hlim, h0, ht⟩ := exists_tendsto_law_dotProduct_tailVector
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) hκ₀ (R := R) (k := k)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR])
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), μ₀,
    hlim, h0, ht, ?_, fun hk => not_integrable_and_ne_expOfMean h0 hk ht⟩
  · simp only [Derivation.derivCensus_withStop]
  · rintro rfl
    exact eq_expMeasure_one_of_integral_exp h0 fun t h => by simpa using ht t h

end

end PricedGrammars.Skeleton
