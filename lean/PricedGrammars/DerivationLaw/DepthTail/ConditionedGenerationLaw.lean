/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.Classical.PolynomialSystem.ReachedSystem
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.Probability.LaplaceTightnessPi
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ReachedCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitResidues

/-!
# The limit law of a conditioned generation at every critical height

Let `Q` be a proper law whose derivations all finish and `R` a rule of critical height `k + 1`.
Given a node at depth `n`, the generation vector of depth `n` divided by `n` is a random point of
the orthant. This module proves that its law converges weakly to a probability law: along the
residue classes of `n` modulo a common multiple `H` of the periods of the critical classes of
height one that `R` reaches, and along all `n` when these classes are aperiodic. The transform of
the limit law is `1 - K_k(R) / κ_R`, `κ` the tail vector at critical height `k + 1` and `K` the
transform limit of the weighting. Paired with the tail vector `κ₀` at critical height one, the law
converges along all `n` whatever the periods, with transform `1 - (t / (1 + t)) ^ (2 ^ (-k))`.

## Main results

* `exists_tendsto_law_derivCensus_div_residue` — the joint law along a residue class.
* `exists_tendsto_law_derivCensus_div` — the joint law along all `n`, the critical classes of height
  one reached from `R` aperiodic.
* `exists_tendsto_law_dotProduct_tailVector` — the law of `⟨gen_n, κ₀⟩ / n` along all `n`, with no
  hypothesis on the periods.
* `toMeasure_lt_height_ne_zero` — a rule of positive critical height has derivations with a node at
  every depth.
* `exists_tendsto_law_derivCensus_div_of_tendsto_laplace` — convergent transforms along a residue
  class give a limit law, no mass being lost.

## Modeling decisions

* The law of the generation vector over `n` is a `ProbabilityMeasure` on `V → ℝ≥0` for every `n`,
  the image of the derivation law given `{τ | n < height τ}`; convergence is weak convergence. Along
  a residue class it is convergence along the filter `atTop ⊓ 𝓟 {n | (n : ZMod H) = r}`.
* The transform is stated with a transform limit (`IsTransformLimit`) of the system of the rules
  reached from `R` (`reachedSystem`), which exists under the hypotheses, and with every transform
  limit of the whole system.
* The hypothesis on the periods is read on the blocks of the mean matrix (`Matrix.IsPeriod`), on the
  critical classes of height one that `R` reaches only.

## Scope

* Finite skeletons, proper laws whose derivations all finish, rules of positive critical height.
  The limit law is given by its transform; no density is described here. A rule of critical height
  zero is not covered.

## Tags

critical branching, conditioned derivations, weak convergence, Laplace transform, critical height,
period
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PricedGrammars.DepthTail MonotonePolySystem
open scoped Topology Matrix NNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The transform of a paired conditioned generation is a transform on the orthant**: under a
measure `μ` on the derivations from `R`, the Laplace transform of `⟨gen_n, w⟩ / n` at `t` is
that of `gen_n / n` at the weighting `t w`. -/
theorem integral_exp_neg_mul_map_derivCensus_div {R : V} (μ : Measure (G.Derivation R)) (w : V → ℝ)
    (t : ℝ) (n : ℕ) :
    ∫ x, Real.exp (-t * x)
        ∂(μ.map fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n) =
      ∫ x, Real.exp (-((fun S => t * w S) ⬝ᵥ fun S => (x S : ℝ)))
        ∂(μ.map fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n) := by
  rw [integral_map Measurable.of_discrete.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-t * x)).aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable
      (by simp only [dotProduct]; fun_prop : Continuous fun x : V → ℝ≥0 =>
        Real.exp (-((fun S => t * w S) ⬝ᵥ fun S => (x S : ℝ)))).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [dotProduct, NNReal.coe_div, NNReal.coe_natCast, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- **A rule of positive critical height has derivations with a node at every depth**: their
probability is not zero. Here `Q` is a proper law whose derivations all finish. -/
theorem toMeasure_lt_height_ne_zero {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {R : V}
    (hR : 1 ≤ ruleHeight (G.meanMatrix Q) R) (n : ℕ) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
      {τ | n < DerivationLaw.height τ} ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  obtain ⟨κ, -, hpos, hlim⟩ := exists_isTailVector_of_finish Q hQ hcons k
  obtain ⟨m, hm, hnm⟩ := ((hlim R hk.le).eventually (lt_mem_nhds ((hpos R).2 hk))).and
    (eventually_ge_atTop n) |>.exists
  intro h0
  have h1 : (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
      {τ | m < DerivationLaw.height τ} = 0 :=
    measure_mono_null (fun τ hτ => lt_of_le_of_lt hnm hτ) h0
  rw [toMeasure_derivPMFOfConsistent_apply] at h1
  rw [h1, ENNReal.toReal_zero, mul_zero] at hm
  exact lt_irrefl _ hm

/-- **Convergent transforms along a residue class give a limit law.** `Q` is a proper law whose
derivations all finish and `R` a rule of positive critical height. If, given a node at depth
`n`, the Laplace transforms of `⟨gen_n, w⟩ / n` converge along `n ≡ r` modulo `H` for every
weighting `w ≥ 0`, then the joint law of `gen_n / n` converges weakly along these `n` to a
probability law on the orthant, and the limits are its transforms: no mass is lost at the scale
`n`. -/
theorem exists_tendsto_law_derivCensus_div_of_tendsto_laplace {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {R : V}
    (hR : 1 ≤ ruleHeight (G.meanMatrix Q) R) (H : ℕ) [NeZero H] (r : ZMod H)
    (h : ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∃ ℓ : ℝ,
      Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n))
        (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 ℓ)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∀ ℓ : ℝ,
          Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
            ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
              {τ | n < DerivationLaw.height τ}]).map
              (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n))
            (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 ℓ) →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) = ℓ := by
  -- the progression `H q + r` runs inside the residue class
  have hφ : ∀ (N : ℕ) [NeZero N] (s : ℕ), Tendsto (fun q : ℕ => N * q + s) atTop
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod N) = (s : ZMod N)}) := fun N hN s => by
    refine tendsto_inf.2 ⟨tendsto_atTop_mono (fun q => (Nat.le_mul_of_pos_left q
      (Nat.pos_of_ne_zero hN.out)).trans (Nat.le_add_right _ _)) tendsto_id,
      tendsto_principal.2 (Eventually.of_forall fun q => ?_)⟩
    change ((N * q + s : ℕ) : ZMod N) = (s : ZMod N)
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hr : ((r.val : ℕ) : ZMod H) = r := ZMod.natCast_zmod_val r
  have hφr := hφ H r.val
  rw [hr] at hφr
  have hp : ∀ n, IsProbabilityMeasure
      (((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) := fun n => by
    have := cond_isProbabilityMeasure (toMeasure_lt_height_ne_zero hQ hcons hR n)
    exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  -- a further subsequence lies in a residue class where the transforms tend to one
  obtain ⟨m, hm⟩ := exists_pos_tendsto_laplace_residue Q hQ hcons
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  obtain ⟨κ, hκ, -, -⟩ := exists_isTailVector_of_finish Q hQ hcons k
  have hsub : Tendsto (fun q : ℕ => (m + 1) * q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q m.succ_pos) tendsto_id
  have hsub' : Tendsto (fun q : ℕ => H * ((m + 1) * q) + r.val) atTop
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod (m + 1)) = (r.val : ZMod (m + 1))}) := by
    refine ((hφ (m + 1) r.val).comp (tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q
      (Nat.pos_of_ne_zero (NeZero.ne H))) tendsto_id)).congr fun q => ?_
    simp only [Function.comp_apply, Nat.mul_left_comm]
  obtain ⟨hK, hη⟩ := hm k R hk κ hκ (fun _ => 1) (fun _ => zero_le_one) (r.val : ZMod (m + 1))
  -- the limits at `t = 1` are the transform of a limit law
  have h' : ∀ w : V → ℝ, ∃ ℓ : ℝ, 0 ≤ w → Tendsto (fun q : ℕ => ∫ x, Real.exp (-1 * x) ∂
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | H * q + r.val < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ (H * q + r.val) S : ℝ)) ⬝ᵥ w /
          (H * q + r.val : ℕ))) atTop (𝓝 ℓ) := fun w => by
    by_cases hw : 0 ≤ w
    · obtain ⟨ℓ, hℓ⟩ := h w hw 1 zero_le_one
      exact ⟨ℓ, fun _ => hℓ.comp hφr⟩
    · exact ⟨0, fun h0 => absurd h0 hw⟩
  choose ℓ hℓ using h'
  -- the limits along the diagonal weightings tend to one
  have hdiag : Tendsto (fun t : ℝ => ℓ fun _ => t) (𝓝[>] 0) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := hη (ε / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    obtain ⟨K, hKp, hKt⟩ := hK t ht.1.le
    have e : ℓ (fun _ => t) = 1 - K k (R, 0) / κ R := by
      refine tendsto_nhds_unique ((hℓ (fun _ => t) fun _ => ht.1.le).comp hsub)
        ((hKt.comp hsub').congr fun q => ?_)
      simp only [Function.comp_apply]
      rw [integral_exp_neg_mul_map_derivCensus_div, integral_exp_neg_mul_map_derivCensus_div]
      simp only [one_mul, mul_one]
    have h1 := hd t ht.1.le ht.2 K hKp
    rw [Real.dist_eq, e, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨μ₀, h2, h3⟩ :=
    ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct
      (fun q : ℕ => (⟨_, hp (H * q + r.val)⟩ : ProbabilityMeasure (V → ℝ≥0))) ℓ
      (fun w hw => (hℓ w hw).congr fun q => by
        rw [integral_exp_neg_mul_map_derivCensus_div]
        simp only [one_mul]
        rfl) hdiag
  refine ⟨fun n => ⟨_, hp n⟩, fun n => rfl, μ₀, tendsto_inf_principal_residue_of_tendsto r h2,
    fun w hw t ht ℓ' hℓ' => ?_⟩
  have hint : ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
      ℓ fun S => t * w S := by
    rw [← h3 (fun S => t * w S) fun S => mul_nonneg ht (hw S)]
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hint]
  refine tendsto_nhds_unique (hℓ (fun S => t * w S) fun S => mul_nonneg ht (hw S))
    ((hℓ'.comp hφr).congr fun q => ?_)
  simp only [Function.comp_apply]
  rw [integral_exp_neg_mul_map_derivCensus_div, integral_exp_neg_mul_map_derivCensus_div]
  simp only [one_mul]

open scoped Classical in
/-- The transform of `⟨gen_n, w⟩ / n` along a filter, from the limit of the scaled iterates of the
offspring system: `1 - A / κ_R` when `(n + 1) ^ (2 ^ (-k)) (1 - 𝔉_Q^n(exp(-t w / n))_R) → A`. Here
`Q` is a proper law whose derivations all finish, `w ≥ 0`, `t ≥ 0`, `R` is a rule of critical height
`k + 1`, `κ` is the tail vector at that height and the filter is finer than `atTop`. -/
theorem tendsto_integral_exp_neg_derivCensus {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {l : Filter ℕ} (hl : l ≤ atTop) {A : ℝ}
    (hA : Tendsto (fun n : ℕ => (1 - (G.offspringSystem Q hQ.1).evalReal^[n] (expStart t w n) R) /
      Real.decayScale ((1 / 2 : ℝ) ^ k) n) l (𝓝 A)) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) l
      (𝓝 (1 - A / κ R)) := by
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure
      (isProbabilistic_offspringSystem hQ)
  exact (IsTailVector.tendsto_integral_cond_exp_of_tendsto hw ht hκ hR hl hA).congr fun n =>
    integral_cond_exp_generationVector_eq_derivCensus Q hQ hcons w R t n

open scoped Classical in
/-- **The limit law of a conditioned generation along residue classes, at every critical
height.** `Q` is a proper law whose derivations all finish; `R` is a rule of critical height `k
+ 1` and `κ` the tail vector at that height; `H ≥ 1` is a common multiple of the periods of the
critical classes of height one that `R` reaches; `r` is a residue modulo `H`. Along `n ≡ r`
modulo `H`, the joint law of `gen_n / n` given a node at depth `n` converges weakly to a
probability law on the orthant. Its transform at `t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k (R, 0) /
κ_R`, `K` a transform limit of the unrolled system of the rules reached from `R`, for the vector
that reads `w` at `r`; every transform limit of the whole unrolled system gives the same number. -/
theorem exists_tendsto_law_derivCensus_div_residue {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    (r : ZMod H) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t →
          (∃ K, IsTransformLimit (depthUnrolledMod (reachedSystem (G.offspringSystem Q hQ.1) R) H) t
              (readAtResidue (reachedSystem (G.offspringSystem Q hQ.1) R) H w r) K ∧
            ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
              1 - K k (R, 0) / κ R) ∧
          ∀ K, IsTransformLimit (depthUnrolledMod (G.offspringSystem Q hQ.1) H) t
              (readAtResidue (G.offspringSystem Q hQ.1) H w r) K →
            ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
              1 - K k (R, 0) / κ R := by
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  have hR1 : 1 ≤ ruleHeight (G.meanMatrix Q) R := hR ▸ Nat.succ_le_succ (Nat.zero_le k)
  have key := fun (w : V → ℝ) (hw : ∀ S, 0 ≤ w S) (t : ℝ) (ht : 0 ≤ t) =>
    (exists_isTransformLimit_reachedSystem_depthUnrolledMod hF hrad hBR H hH hR1 (j := k) hR.le hw r
      ht).imp
      fun K hK => And.intro hK.1
        (tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR inf_le_left hK.2)
  obtain ⟨ν, hν, μ₀, hlim, hμ₀⟩ := exists_tendsto_law_derivCensus_div_of_tendsto_laplace hQ hcons
    hR1 H r fun w hw t ht => (key w hw t ht).elim fun K hK => ⟨_, hK.2⟩
  refine ⟨ν, hν, μ₀, hlim, fun w hw t ht => ⟨?_, fun K hK => ?_⟩⟩
  · obtain ⟨K, hK, hKt⟩ := key w hw t ht
    exact ⟨K, hK, hμ₀ w hw t ht _ hKt⟩
  · exact hμ₀ w hw t ht _ (tendsto_laplace_cond_lt_height_residue H Q hQ hcons hw ht hK hκ hR)

open scoped Classical in
/-- **The limit law of a conditioned generation at every critical height, aperiodic classes.**
`Q` is a proper law whose derivations all finish; `R` is a rule of critical height `k + 1`, `κ`
the tail vector at that height, and the critical classes of height one that `R` reaches are
aperiodic. The joint law of `gen_n / n` given a node at depth `n` converges weakly, along all
`n`, to a probability law on the orthant. Its transform at `t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k
R / κ_R`, `K` a transform limit of `exp(-t w / n)` on the system of the rules reached from `R`;
every transform limit of the whole system gives the same number. -/
theorem exists_tendsto_law_derivCensus_div {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1)
    (hper : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ c₀ : C,
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0), Tendsto ν atTop (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t →
          (∃ K, IsTransformLimit (reachedSystem (G.offspringSystem Q hQ.1) R) t w K ∧
            ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
              1 - K k R / κ R) ∧
          ∀ K, IsTransformLimit (G.offspringSystem Q hQ.1) t w K →
            ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
              1 - K k R / κ R := by
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  have hR1 : 1 ≤ ruleHeight (G.meanMatrix Q) R := hR ▸ Nat.succ_le_succ (Nat.zero_le k)
  have hone : (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod 1) = 0} : Filter ℕ) = atTop := by
    have h : {n : ℕ | (n : ZMod 1) = 0} = Set.univ :=
      Set.eq_univ_of_forall fun n => Subsingleton.elim (α := Fin 1) _ _
    rw [h, principal_univ, inf_top_eq]
  have key := fun (w : V → ℝ) (hw : ∀ S, 0 ≤ w S) (t : ℝ) (ht : 0 ≤ t) =>
    (exists_isTransformLimit_reachedSystem hF hrad hBR hper hR1 (j := k) hR.le hw ht).imp
      fun K hK => And.intro hK.1
        (tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR le_rfl hK.2)
  obtain ⟨ν, hν, μ₀, hlim, hμ₀⟩ := exists_tendsto_law_derivCensus_div_of_tendsto_laplace hQ hcons
    hR1 1 0 fun w hw t ht => (key w hw t ht).elim fun K hK => ⟨_, by rw [hone]; exact hK.2⟩
  rw [hone] at hlim hμ₀
  refine ⟨ν, hν, μ₀, hlim, fun w hw t ht => ⟨?_, fun K hK => ?_⟩⟩
  · obtain ⟨K, hK, hKt⟩ := key w hw t ht
    exact ⟨K, hK, hμ₀ w hw t ht _ hKt⟩
  · exact hμ₀ w hw t ht _ (tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR le_rfl
      (hK.tendsto k R hR.le))

/-- **The limit law paired with the tail vector at critical height one, at every critical height
and period.** `Q` is a proper law whose derivations all finish, `κ₀` its tail vector at critical
height one, `R` a rule of critical height `k + 1`. The law of `⟨gen_n, κ₀⟩ / n` given a node at
depth `n` converges weakly, along all `n`, to a probability law on `[0, ∞)` with transform `1 -
(t / (1 + t)) ^ (2 ^ (-k))` at every `t ≥ 0`. -/
theorem exists_tendsto_law_dotProduct_tailVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.offspringSystem Q hQ.1) 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ₀ / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ, Tendsto ν atTop (𝓝 μ₀) ∧
        (∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x) ∧
        ∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ) =
          1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k) := by
  have hα : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hp : ∀ n : ℕ, IsProbabilityMeasure
      (((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ₀ / n)) := fun n => by
    have := cond_isProbabilityMeasure (toMeasure_lt_height_ne_zero hQ hcons
      (hR ▸ Nat.succ_le_succ (Nat.zero_le k) : 1 ≤ ruleHeight (G.meanMatrix Q) R) n)
    exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → ProbabilityMeasure ℝ, ν = fun n => ⟨_, hp n⟩ := ⟨_, rfl⟩
  have hν0 : ∀ n, ∀ᵐ x ∂(ν n : Measure ℝ), 0 ≤ x := fun n => by
    rw [hν]
    exact (ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun τ => div_nonneg (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (hκ₀.nonneg S)) (Nat.cast_nonneg _))
  have hc : Continuous fun (x : ℝ) (_ : Unit) => x.toNNReal := by fun_prop
  have hc' : Continuous fun x : Unit → ℝ≥0 => ((x () : ℝ≥0) : ℝ) := by fun_prop
  obtain ⟨μ₀, h2, h3⟩ :=
    ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct
      (fun n => (ν n).map hc.measurable.aemeasurable)
      (fun w => 1 - (w () / (1 + w ())) ^ ((1 / 2 : ℝ) ^ k))
      (fun w hw => by
        refine (tendsto_laplace_cond_lt_height_tailVector Q hQ hcons hκ₀ hR (hw ())).congr
          fun n => ?_
        change _ = ∫ x, _ ∂((ν n : Measure ℝ).map _)
        rw [integral_map hc.measurable.aemeasurable (by simp only [dotProduct]; fun_prop :
          Continuous fun x : Unit → ℝ≥0 =>
            Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ)))).aestronglyMeasurable]
        have e : (ν n : Measure ℝ) = _ := congrArg (fun f : ℕ → ProbabilityMeasure ℝ =>
          (f n : Measure ℝ)) hν
        refine (Eq.trans ?_ (integral_congr_ae (μ := (ν n : Measure ℝ))
          (f := fun x => Real.exp (-(w ()) * x)) ?_))
        · rw [e]
          rfl
        · filter_upwards [hν0 n] with x hx
          simp [dotProduct, Real.coe_toNNReal _ hx])
      (by
        have h : Tendsto (fun t : ℝ => 1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) (𝓝 0)
            (𝓝 (1 - ((0 : ℝ) / (1 + 0)) ^ ((1 / 2 : ℝ) ^ k))) := by
          refine tendsto_const_nhds.sub (Tendsto.rpow_const ?_ (Or.inr hα.le))
          exact tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
        rw [zero_div, Real.zero_rpow hα.ne', sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds)
  refine ⟨ν, fun n => by rw [hν]; rfl, μ₀.map hc'.measurable.aemeasurable, ?_, ?_, fun t ht => ?_⟩
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ₀ h2 hc').congr fun n => ?_
    refine Subtype.ext ?_
    change ((ν n : Measure ℝ).map _).map _ = (ν n : Measure ℝ)
    rw [Measure.map_map hc'.measurable hc.measurable]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [hν0 n] with x hx
    exact Real.coe_toNNReal _ hx
  · change ∀ᵐ x ∂((μ₀ : Measure (Unit → ℝ≥0)).map _), 0 ≤ x
    exact (ae_map_iff hc'.measurable.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun x => (x ()).2)
  · change ∫ x, Real.exp (-t * x) ∂((μ₀ : Measure (Unit → ℝ≥0)).map _) = _
    rw [integral_map hc'.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-t * x)).aestronglyMeasurable]
    have := h3 (fun _ => t) fun _ => ht
    simpa [dotProduct] using this

end PricedGrammars.Skeleton
