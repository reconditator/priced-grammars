/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDeepGeneration
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeTotalVariation

/-!
# The depth tail at a reducible critical law: root production and convergence in law

At a reducible critical law (no critical class reaches another (NC), every critical class branches
(BR)), this module states three results: the closing at `w = κ`, the root production and convergence
in law.

## Main results

* `DepthTail.classMixMean_depthTailVector` — `classMixMean F u v ut κ C = 1` at every
  critical class `C`.
* `DepthTail.sum_classMixWeight` — `Σ_C π_C(R) = 1` at a rule `R` with `κ R > 0`.
* `DepthTail.tendsto_integral_cond_exp_neg_mul_depthTailVector` — the limit transform at
  `w = κ` is `1 / (1 + t)`, for `t ≥ 0`.
* `PricedGrammars.Skeleton.tendsto_root_cond_lt_height_reducible` — the root production, on the
  derivations of a skeleton at a proper law `Q` whose offspring system meets (NC), (BR),
  `ρ(M_Q) = 1`: at a rule `R` with `κ R > 0`,
  `Q(root production = p | node at depth n) → Q(p|R) · Σ_S c_p(S) κ_S / κ_R`.
* `DepthTail.tendsto_cond_dotProduct_div_classMixLaw` — convergence in law: the laws `ν n` of
  `⟨Z_n, w⟩ / n` given `Z_n ≠ 0` converge weakly to `classMixLaw`, the mixture
  `Σ_C π_C(R) · Exp(mean λ_C(w))` (a point mass at `0` where `λ_C(w) = 0`), at `κ R > 0` and for
  `w ≥ 0` with `(M^k w)|_C` convergent at every critical class `C`.

* `PricedGrammars.Skeleton.mass_rowsLaw_eq_one_and_depthTailVector_unique`,
  `PricedGrammars.Skeleton.tendsto_mul_depthMass_rowsLaw_depthTailVector`,
  `PricedGrammars.Skeleton.tendsto_cond_derivCensus_rowsLaw_depthTailVector`,
  `PricedGrammars.Skeleton.classMixMean_depthTailVector_rowsLaw_eq_one` — the depth-tail vector,
  the depth tail, the deep generation (in total variation, the series summable at every `n`) and
  the `w = κ` closing at the rows law of a proper law (`ρ(M_Q) = 1`, (NC), (BR)), stated on the
  derivations of the grammar.

## Modeling decisions

* The data are those of `DepthTail.tendsto_integral_cond_exp_neg_mul_dotProduct_div_reducible`.
* The law `ν n` is a hypothesis in the form of
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral` 
  (each `ν n` a probability measure equal to the pushforward of the conditioned law); that the
  conditioned law is a probability measure at every `n` is not proved here.
* The grammar form of the root production is read through the rows law of `Q`; the finishing of
  every derivation (total mass one) is derived from the depth-tail limit.
* The weak limit is read through the Laplace continuity theorem
  `ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg`.

## Scope

Not treated here: the identity at finite `n` between the root production and the root reference
vector; the existence of `ν n` for `κ R > 0` at every `n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology MultitypeGaltonWatson
open scoped ENNReal Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The mean at `w = κ`.** At a critical class the mean `λ_C(κ) = B_C ⟨ũ^C, κ⟩` is `1`. Here the
system is reducible critical, `(u_C, v_C)` is the Perron pair of every critical class `C`, `B_C` is
the class constant of `C`, `ũ^C` is its left entrance vector and `κ` is the depth-tail vector. -/
theorem classMixMean_depthTailVector (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {ut : Set V → V → ℝ}
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    classMixMean F u v ut κ C = 1 := by
  have hB : 0 < classConstant F (u C) (v C) := classConstant_pos hF hC (huv C hC)
  have hpt : ∀ R, ut C R * κ R = u C R * v C R / classConstant F (u C) (v C) := by
    intro R
    by_cases hR : R ∈ C
    · rw [(hut C hC).2.2.1 R hR, hκ.on_class C hC R hR]; ring
    · rw [(huv C hC).2.1 R hR |>.1, zero_mul, zero_div]
      by_cases hr : ∃ c ∈ C, Matrix.Reachable F.meanMatrix c R
      · obtain ⟨c, hc, hcR⟩ := hr
        have : κ R = 0 := by
          refine hκ.zero_off R fun C' hC' c' hc' hRc' => ?_
          by_cases hCC : C' = C
          · subst hCC
            exact hR (hC'.1.maximal R ⟨c', hc', hRc'⟩ ⟨c, hc, hcR⟩)
          · exact hF.noCriticalReach C C' hC hC' (Ne.symm hCC) c hc c' hc'
              (Matrix.Reachable.trans F.meanMatrix_nonneg hcR hRc')
        rw [this, mul_zero]
      · rw [(hut C hC).2.2.2 R fun c hc hcR => hr ⟨c, hc, hcR⟩, zero_mul]
  unfold classMixMean
  have hsum : ut C ⬝ᵥ κ = 1 / classConstant F (u C) (v C) := by
    simp only [dotProduct, hpt, ← Finset.sum_div]
    rw [← dotProduct, (huv C hC).2.2.2.2]
  rw [hsum]
  field_simp

/-- **The mixing weights sum to one.** For `R` with `κ R > 0`, `Σ_C π_C(R) = 1`. Here the system is
reducible critical, `(u_C, v_C)` is the Perron pair of every critical class `C`, `ṽ^C` is the right
entrance vector of `C` and `κ` is the depth-tail vector. -/
theorem sum_classMixWeight (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {vt : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    {R : V} (hR : 0 < κ R) :
    ∑ C ∈ criticalClasses F, classMixWeight F u v vt κ C R = 1 := by
  classical
  have hκsum := hκ.eq_sum_entranceRight hF hvt
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hB : ∀ C ∈ criticalClasses F, 0 < classConstant F (u C) (v C) := fun C hC =>
    classConstant_pos hF (hmem C hC) (huv C (hmem C hC))
  have this : κ R = ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ * vt C R := by
    conv_lhs => rw [hκsum]
    simp
  have h2 : ∑ C ∈ criticalClasses F, classMixWeight F u v vt κ C R * κ R = κ R := by
    conv_rhs => rw [this]
    refine Finset.sum_congr rfl fun C hC => ?_
    have := (hB C hC).ne'
    unfold classMixWeight
    field_simp
  rw [← Finset.sum_mul] at h2
  exact (mul_eq_right₀ hR.ne').1 h2

/-- **The limit transform at `w = κ` is `1 / (1 + t)`.** For `t ≥ 0` and `R` with `κ R > 0`, the
conditional Laplace transform at `t` of `⟨Z_n, κ⟩ / n` from one type-`R` individual given `Z_n ≠ 0`
tends to `1 / (1 + t)`, that of the exponential law of mean one. Here the system is reducible
critical, `(u_C, v_C)` is the Perron pair of every critical class `C`, `ṽ^C` and `ũ^C` are the
entrance vectors of `C` and `κ` is the depth-tail vector. -/
theorem tendsto_integral_cond_exp_neg_mul_depthTailVector (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    (R : V) (hR : 0 < κ R) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ κ / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}]) atTop
      (𝓝 (1 / (1 + t))) := by
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF.probabilistic
  have hpow : ∀ k : ℕ, (F.meanMatrix ^ k) *ᵥ κ = κ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hκ.fixed, ih]
  have h := tendsto_integral_cond_exp_neg_mul_dotProduct_div_reducible hF huv hκ vt ut hvt hut
    hκ.nonneg (fun C _ => ⟨κ, fun R _ => by simp only [hpow]; exact tendsto_const_nhds⟩) R hR ht
  have hsum : ∑ C ∈ criticalClasses F,
      classMixWeight F u v vt κ C R / (1 + t * classMixMean F u v ut κ C) = 1 / (1 + t) := by
    have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
      simpa [criticalClasses] using hC
    rw [Finset.sum_congr rfl fun C hC => by
      rw [classMixMean_depthTailVector hF huv hκ hut (hmem C hC), mul_one],
      ← Finset.sum_div, sum_classMixWeight hF huv hκ hvt hR]
  rwa [hsum] at h

/-- The exponential law of mean `l ≥ 0` (the point mass at `0` when `l = 0`). -/
def expOfMean (l : ℝ) : Measure ℝ := if l = 0 then Measure.dirac 0 else expMeasure l⁻¹

/-- **The mixture of exponential laws**: `Σ_C π_C(R) · Exp(mean λ_C(w))` over the critical classes
`C`, with the weights `π_C(R)` of `classMixWeight` and the means `λ_C(w)` of `classMixMean`. -/
def classMixLaw (F : MonotonePolySystem V) (u v vt ut : Set V → V → ℝ) (κ w : V → ℝ) (R : V) :
    Measure ℝ :=
  ∑ C ∈ criticalClasses F, ENNReal.ofReal (classMixWeight F u v vt κ C R) •
    expOfMean (classMixMean F u v ut w C)

theorem isProbabilityMeasure_expOfMean {l : ℝ} (hl : 0 ≤ l) :
    IsProbabilityMeasure (expOfMean l) := by
  unfold expOfMean
  split_ifs with h
  · infer_instance
  · exact isProbabilityMeasure_expMeasure (inv_pos.2 (lt_of_le_of_ne hl (Ne.symm h)))

theorem ae_nonneg_expOfMean (l : ℝ) : ∀ᵐ x ∂(expOfMean l), 0 ≤ x := by
  unfold expOfMean
  split_ifs with h
  · exact (ae_dirac_iff measurableSet_Ici).2 le_rfl
  · exact ae_nonneg_expMeasure _

theorem integral_exp_neg_mul_expOfMean {l : ℝ} (hl : 0 ≤ l) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x) ∂(expOfMean l) = 1 / (1 + t * l) := by
  unfold expOfMean
  split_ifs with h
  · simp [h]
  · have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h)
    rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hl') ht]
    field_simp

section Law

variable (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
  (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
  {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {vt ut : Set V → V → ℝ}
  (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
  (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
  {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)

include hF huv hut hw in
theorem classMixMean_nonneg {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    0 ≤ classMixMean F u v ut w C :=
  mul_nonneg (classConstant_pos hF hC (huv C hC)).le
    (dotProduct_nonneg_of_nonneg (hut C hC).1 hw)

include hF huv hκ hvt hut hw in
theorem isProbabilityMeasure_classMixLaw {R : V} (hR : 0 < κ R) :
    IsProbabilityMeasure (classMixLaw F u v vt ut κ w R) := by
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hnn : ∀ C ∈ criticalClasses F, 0 ≤ classMixWeight F u v vt κ C R := fun C hC =>
    div_nonneg ((hvt C (hmem C hC)).1 R)
      (mul_pos (classConstant_pos hF (hmem C hC) (huv C (hmem C hC))) hR).le
  constructor
  unfold classMixLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  have := fun C (hC : C ∈ criticalClasses F) =>
    isProbabilityMeasure_expOfMean (classMixMean_nonneg hF huv hut hw (hmem C hC))
  rw [Finset.sum_congr rfl fun C hC => by
      have := this C hC
      rw [measure_univ, mul_one],
    ← ENNReal.ofReal_sum_of_nonneg hnn,
    sum_classMixWeight hF huv hκ hvt hR, ENNReal.ofReal_one]

end Law

section ClassMixture

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **Convergence in law.** For `w ≥ 0` such that `(M^k w)|_C` converges at every critical class
`C`, `M` the mean matrix, and `R` with `κ R > 0`: if `ν n` is the law of `⟨Z_n, w⟩ / n` from one
type-`R` individual given `Z_n ≠ 0` (a probability measure for every `n`), then `ν n` converges
weakly to the mixture `Σ_C π_C(R) · Exp(mean λ_C(w))` (`classMixLaw`). Here the system is reducible
critical, `(u_C, v_C)` is the Perron pair of every critical class `C`, `ṽ^C` and `ũ^C` are the
entrance vectors of `C` and `κ` is the depth-tail vector. -/
theorem tendsto_cond_dotProduct_div_classMixLaw (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    (R : V) (hR : 0 < κ R) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      ((offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map
        (fun ω ↦ (fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n)) :
    ∃ μ₀ : ProbabilityMeasure ℝ, (μ₀ : Measure ℝ) = classMixLaw F u v vt ut κ w R ∧
      Tendsto ν atTop (𝓝 μ₀) := by
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF.probabilistic
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hprob := isProbabilityMeasure_classMixLaw hF huv hκ hvt hut hw hR
  refine ⟨⟨classMixLaw F u v vt ut κ w R, hprob⟩, rfl, ?_⟩
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (fun S ↦ (x S : ℝ)) ⬝ᵥ w / n)).comp
      (measurable_generationVector _ n)
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
    (fun n ↦ ?_) ?_ fun t ht ↦ ?_
  · rw [hν n, ae_map_iff (hmeas n).aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun ω ↦ div_nonneg
      (dotProduct_nonneg_of_nonneg (fun S ↦ Nat.cast_nonneg _) hw) (Nat.cast_nonneg n)
  · change ∀ᵐ x ∂(classMixLaw F u v vt ut κ w R), 0 ≤ x
    unfold classMixLaw
    rw [ae_finsetSum_measure_iff]
    exact fun C _ => MeasureTheory.Measure.ae_smul_measure (ae_nonneg_expOfMean _) _
  · have hint : ∀ C ∈ criticalClasses F, Integrable (fun x : ℝ => Real.exp (-t * x))
        (ENNReal.ofReal (classMixWeight F u v vt κ C R) • expOfMean (classMixMean F u v ut w C)) :=
      fun C hC => by
        have := isProbabilityMeasure_expOfMean
          (classMixMean_nonneg hF huv hut hw (hmem C hC))
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact integrable_exp_neg_mul_of_ae_nonneg aemeasurable_id (ae_nonneg_expOfMean _) ht.le
    have hlim : ∫ x, Real.exp (-t * x) ∂(classMixLaw F u v vt ut κ w R) = ∑ C ∈ criticalClasses F,
        classMixWeight F u v vt κ C R / (1 + t * classMixMean F u v ut w C) := by
      unfold classMixLaw
      rw [integral_finsetSum_measure hint]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hnn : 0 ≤ classMixWeight F u v vt κ C R :=
        div_nonneg ((hvt C (hmem C hC)).1 R)
          (mul_pos (classConstant_pos hF (hmem C hC) (huv C (hmem C hC))) hR).le
      rw [integral_smul_measure, ENNReal.toReal_ofReal hnn,
        integral_exp_neg_mul_expOfMean (classMixMean_nonneg hF huv hut hw (hmem C hC)) ht.le,
        smul_eq_mul, mul_one_div]
    change Tendsto _ atTop (𝓝 (∫ x, Real.exp (-t * x) ∂(classMixLaw F u v vt ut κ w R)))
    rw [hlim]
    refine (tendsto_integral_cond_exp_neg_mul_dotProduct_div_reducible hF huv hκ vt ut hvt hut hw
      hconv R hR ht.le).congr fun n ↦ ?_
    rw [hν n, integral_map (hmeas n).aemeasurable (by fun_prop)]
end ClassMixture

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

open scoped Classical in
/-- **The root production, on the derivations of the grammar.** Let `Q` be a proper law on a
skeleton whose offspring system `𝔉_Q` has `ρ(M_Q) = 1`, no critical class reaching another (NC) and
every critical class branching (BR) (`DepthTail.ReducibleCritical`), with Perron pairs `(u, v)` and
depth-tail vector `κ`. For a rule `R` with `κ R > 0` and a production `p` of `R`, the probability
that the root production of a derivation from `R` is `p`, given a node at depth `n`, tends to
`Q(p|R) · Σ_S c_p(S) κ_S / κ_R`, `c_p(S)` the number of references of `p` to `S`. The derivation law
is the rows law of `Q`. -/
theorem tendsto_root_cond_lt_height_reducible {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hF : DepthTail.ReducibleCritical (G.offspringSystem Q hQ.1)) {u v : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.offspringSystem Q hQ.1).meanMatrix C →
      DepthTail.IsClassPerronPair (G.offspringSystem Q hQ.1).meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ)
    {R : V} (hR : 0 < κ R) (p : G.Production R) :
    Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * (∑ S, (G.mult R p S : ℝ) * κ S) / κ R)) := by
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF0 : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hK := DepthTail.tendsto_mul_one_sub_iterate_reducible hF huv hκ
  have h0 : ∀ m S, 0 ≤ F.evalReal^[m] 0 S := fun m S => F.iterate_evalReal_nonneg m S
  have h1 : ∀ m S, F.evalReal^[m] 0 S ≤ 1 := fun m S => F.iterate_evalReal_le_one hF0 m S
  have hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1 := by
    intro T
    have hT := tendsto_pi_nhds.1 hK T
    have hlim : Tendsto (fun n : ℕ => F.evalReal^[n] 0 T) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop
      have := hinv.mul hT
      rw [zero_mul] at this
      have h2 : Tendsto (fun n : ℕ => 1 - F.evalReal^[n] 0 T) atTop (𝓝 0) := by
        refine this.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with n hn
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
        field_simp
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    refine le_antisymm (DerivationLaw.mass_le_one _ T) ?_
    have hle : ∀ n, ENNReal.ofReal (F.evalReal^[n] 0 T) ≤ DerivationLaw.mass (G.rowsLaw Q hQ) T :=
      fun n => by
        rw [← truncMass_rowsLaw_eq_ofReal hQ, DerivationLaw.truncMass_eq_massAt,
          ← DerivationLaw.tsum_lt_height_add_massAt _ n]
        exact le_add_self
    have h1' := (ENNReal.continuous_ofReal.tendsto 1).comp hlim
    rw [ENNReal.ofReal_one] at h1'
    exact le_of_tendsto h1' (Eventually.of_forall hle)
  have hnum := tendsto_natCast_mul_one_sub_prod_pow (y := fun m => 1 - F.evalReal^[m] 0) hK
    (fun S => G.mult R p S)
  simp only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel] at hnum
  have hKR : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (1 - F.evalReal^[m + 1] 0 R)) atTop
      (𝓝 (κ R)) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_pi_nhds.1 hK R)
    simpa using h
  have hden : Tendsto (fun m : ℕ => (m : ℝ) * (1 - F.evalReal^[m + 1] 0 R)) atTop
      (𝓝 (κ R)) := by
    have h := hKR.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have h := ((tendsto_const_nhds (x := Q R p)).mul hnum).div hden hR.ne'
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [tsum_root_lt_height_rowsLaw hQ hcons p m,
    toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hcons, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hQ.1 R p)]
  have hprod : ∏ S, ENNReal.ofReal (F.evalReal^[m] 0 S) ^ G.mult R p S =
      ENNReal.ofReal (∏ S, F.evalReal^[m] 0 S ^ G.mult R p S) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (h0 m S) _]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (h0 m S) _).symm
  have hle : ∏ S, F.evalReal^[m] 0 S ^ G.mult R p S ≤ 1 :=
    Finset.prod_le_one (fun S _ => pow_nonneg (h0 m S) _) fun S _ => pow_le_one₀ (h0 m S) (h1 m S)
  rw [hprod, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hle) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Finset.prod_nonneg fun S _ => pow_nonneg (h0 m S) _)]
  simp only [Pi.div_apply]
  rw [mul_left_comm, mul_div_mul_left _ _ hm']

open scoped Classical in
/-- The mass of the rows law from every rule is one, and a depth-tail vector exists, is positive
exactly where a critical class is reached, and is unique.

The law `Q` is proper with `ρ(M_Q) = 1`; no critical class reaches another (`hNC`); every
critical class has a production of positive probability with two references into the class (`hBR`);
`u C`, `v C` are the Perron vectors of a critical class (`huv`). The masses are those of the rows
law of `Q` on the derivations of a rule. -/
theorem mass_rowsLaw_eq_one_and_depthTailVector_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (hBR : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (u v : Set V → V → ℝ)
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    (∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) ∧
      (∃ κ : V → ℝ, DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ ∧
        ∀ R, 0 < κ R ↔ ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
          ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) ∧
    ∀ κ κ' : V → ℝ, DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ →
      DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ' → κ = κ' := by
  exact
    (fun hF : DepthTail.ReducibleCritical (G.offspringSystem Q hQ.1) =>
      ⟨(Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).2 (DepthTail.exists_isDepthTailVector hF huv).1,
        (DepthTail.exists_isDepthTailVector hF huv).2,
        fun κ κ' hκ hκ' =>
          (Classical.skolem (p := fun C (y : V → ℝ) => DepthTail.IsCriticalClass
              (G.meanMatrix Q) C →
                DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) y)).1
            (fun C =>
              if h : DepthTail.IsCriticalClass (G.meanMatrix Q) C then
                (DepthTail.exists_isEntranceRight hF h (huv C h)).imp fun _ hy _ => hy
              else ⟨(0 : V → ℝ), fun h' => (h h').elim⟩) |>.elim fun vt hvt =>
            (DepthTail.IsDepthTailVector.eq_sum_entranceRight hF hκ hvt).trans
              (DepthTail.IsDepthTailVector.eq_sum_entranceRight hF hκ' hvt).symm⟩)
      ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩

open scoped Classical in
/-- At every rule `R`, `n · Q_R(a node at depth n)` tends to the depth-tail vector `κ_R` (the mass
of the derivations of height above `n`, scaled by `n`).

The law `Q` is proper with `ρ(M_Q) = 1`; no critical class reaches another (`hNC`); every
critical class has a production of positive probability with two references into the class (`hBR`);
`u C`, `v C` are the Perron vectors of a critical class (`huv`). The masses are those of the rows
law of `Q` on the derivations of a rule. -/
theorem tendsto_mul_depthMass_rowsLaw_depthTailVector {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (hBR : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (u v : Set V → V → ℝ)
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : V → ℝ) (hκ : DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ) (R : V) :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
        else 0).toReal) atTop (𝓝 (κ R)) := by
  exact
    (tendsto_pi_nhds.1 (DepthTail.tendsto_mul_one_sub_iterate_reducible
      ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩ huv hκ) R).congr fun n =>
      congrArg (fun x => (n : ℝ) * x) (Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ
        ((Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).2
          (DepthTail.exists_isDepthTailVector
            ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩ huv).1) n R).symm

open scoped Classical in
/-- At a rule `R` with `κ_R > 0`, the conditional census law at generation `k` given a node at
depth `n` converges pointwise, and in total variation, to `⟨j, κ⟩ Q_R(gen_k = j) / κ_R`; the
total-variation series is summable at every `n`.

The law `Q` is proper with `ρ(M_Q) = 1`; no critical class reaches another (`hNC`); every critical
class has a production of positive probability with two references into the class (`hBR`); `u C`, `v
C` are the Perron vectors of a critical class (`huv`). `κ` is the depth-tail vector of the offspring
system of `Q` at the vectors `u`, `v`. The masses are those of the rows law of `Q` on the
derivations of a rule. -/
theorem tendsto_cond_derivCensus_rowsLaw_depthTailVector {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (hBR : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (u v : Set V → V → ℝ)
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : V → ℝ) (hκ : DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ)
    (R : V) (hR : 0 < κ R) (k : ℕ) :
    let condMass : (V → ℕ) → ℕ → ℝ := fun j n =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
            else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / κ R
    (∀ j : V → ℕ, Tendsto (condMass j) atTop (𝓝 (lim j))) ∧
    (∀ n : ℕ, Summable fun j : V → ℕ => |condMass j n - lim j|) ∧
    Tendsto (fun n => ∑' j : V → ℕ, |condMass j n - lim j|) atTop (𝓝 0) := by
  exact
    (fun (hF : DepthTail.ReducibleCritical (G.offspringSystem Q hQ.1))
        (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) =>
      have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
        (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF.probabilistic
      ⟨fun j =>
        ((DepthTail.tendsto_cond_generationVector_eq_reducible hF huv hκ R hR k j).congr'
          ((eventually_ge_atTop k).mono fun n hn =>
            (Skeleton.toReal_div_toReal_tsum_lt_height_eq_cond hQ hcons hn R j).symm)).mono_right
          (le_of_eq (congrArg 𝓝 (congrArg (fun x => ((fun S => (j S : ℝ)) ⬝ᵥ κ) * x / κ R)
            (congrArg ENNReal.toReal
              (Skeleton.tsum_ite_derivCensus_eq_measure hQ hcons R k j)).symm))),
        summable_abs_cond_derivCensus_sub hQ hcons hκ.nonneg hκ.fixed R k,
        (DepthTail.tendsto_tsum_abs_cond_generationVector_eq_reducible hF huv hκ R hR k).congr'
          ((eventually_ge_atTop k).mono fun n hn => tsum_congr fun j =>
            congrArg₂ (fun a b => |a - b|)
              (Skeleton.toReal_div_toReal_tsum_lt_height_eq_cond hQ hcons hn R j).symm
              (congrArg (fun x => ((fun S => (j S : ℝ)) ⬝ᵥ κ) * x / κ R)
                (congrArg ENNReal.toReal
                  (Skeleton.tsum_ite_derivCensus_eq_measure hQ hcons R k j)).symm))⟩)
      ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩
      ((Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).2
        (DepthTail.exists_isDepthTailVector
          ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩ huv).1)

open scoped Classical in
/-- At `w = κ`: the powers `M_Q^k κ` converge at every rule, the class mean `λ_C(κ)` is
one, and the conditional Laplace transform of `⟨gen_n, κ⟩ / n` given a node at depth `n` tends to
`1 / (1 + t)`.

The law `Q` is proper with `ρ(M_Q) = 1`; no critical class reaches another (`hNC`); every critical
class has a production of positive probability with two references into the class (`hBR`); `u C`,
`v C` are the Perron vectors of a critical class (`huv`). The masses are those of the rows law of
`Q` on the derivations of a rule. Here `κ` is the depth-tail vector, `ũ^C` is the left entrance
vector of every critical class `C`, and for the transform `ṽ^C` is the right entrance vector of `C`,
`κ_R > 0` and `t ≥ 0`. -/
theorem classMixMean_depthTailVector_rowsLaw_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (hBR : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (u v : Set V → V → ℝ)
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : V → ℝ) (hκ : DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ)
    (ut : Set V → V → ℝ) (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    : (∃ L : V → ℝ, ∀ R : V,
        Tendsto (fun k : ℕ => ((G.meanMatrix Q ^ k) *ᵥ κ) R) atTop (𝓝 (L R))) ∧
      (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.classMixMean (G.offspringSystem Q hQ.1) u v ut κ C = 1) ∧
      ∀ vt : Set V → V → ℝ, (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
          DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) →
        ∀ hcons : (∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1),
        ∀ R, 0 < κ R → ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
            ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
            {τ | n < DerivationLaw.height τ}]).map
            (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ / n)) atTop
            (𝓝 (1 / (1 + t))) := by
  exact
    (fun hF : DepthTail.ReducibleCritical (G.offspringSystem Q hQ.1) =>
      ⟨⟨κ, fun R => tendsto_const_nhds.congr fun k => congrFun
          ((congrArg (· κ) (Matrix.toLin'_pow (G.meanMatrix Q) k)).trans
            ((Module.End.pow_apply (Matrix.toLin' (G.meanMatrix Q)) k κ).trans
              (Function.IsFixedPt.iterate (f := Matrix.toLin' (G.meanMatrix Q)) hκ.fixed k))).symm
          R⟩,
        fun C hC => DepthTail.classMixMean_depthTailVector hF huv hκ hut hC,
        fun vt hvt hcons R hR t ht =>
          (DepthTail.tendsto_integral_cond_exp_neg_mul_depthTailVector hF huv hκ vt ut hvt hut R hR
            ht).congr fun n =>
            (MeasureTheory.integral_map (f := fun x : ℝ => Real.exp (-t * x))
              (φ := fun ω => (fun S => (MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω
                S : ℝ)) ⬝ᵥ κ / n)
              (μ := (MultitypeGaltonWatson.offspringArrayLaw
                (G.offspringSystem Q hQ.1).offspringMeasure)[|
                  {ω | MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}])
              (((Measurable.of_discrete
                (f := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ / n)).comp
                (MultitypeGaltonWatson.measurable_generationVector _ n)).aemeasurable)
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
              ).symm.trans
              (congrArg (fun m => ∫ x, Real.exp (-t * x) ∂m)
                ((Measure.map_map (g := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ / n)
                    (f := fun τ : G.Derivation R => DerivationLaw.derivCensus τ n)
                    Measurable.of_discrete Measurable.of_discrete).symm.trans
                  ((congrArg (fun μ => μ.map (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ / n))
                    (Skeleton.map_derivCensus_cond_lt_height hQ hcons R n)).trans
                    (Measure.map_map Measurable.of_discrete
                      (MultitypeGaltonWatson.measurable_generationVector _ n))))).symm⟩)
      ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩

end PricedGrammars.Skeleton
