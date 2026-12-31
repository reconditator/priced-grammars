/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
public import PricedGrammars.DerivationLaw.DepthTail.TransformRecursion
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.Probability.ExponentialScaling
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.LaplaceContinuityPi
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationMixture
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitOneClass

/-!
# The joint limit law of a conditioned generation: one random multiple of one vector per class

Let `Q` be a proper law whose derivations all finish and `R` a rule of critical height one: it
reaches a critical class, and no critical class that it reaches reaches another. Given a node at
depth `n`, the generation vector of depth `n` over `n` converges in law along each residue class of
`n`. This module names the limit: one critical class is chosen, with the weights of the mixture, and
the limit is an exponential variable of mean one times a vector that belongs to the class, at the
rule `S` equal to `B_C H ũ^C(S, r)`. The classes are those of the system unrolled by depth modulo
`H`. A weighting `w ≥ 0` of the rules maps this law to a mixture of exponential laws.

## Main definitions

* `classMixVectorLaw` — the mixture over the critical classes of the unrolled system.

## Main results

* `exists_tendsto_law_classMixVectorLaw` — the weak limit along `n ≡ r` modulo `H` at a rule of
  critical height one, `H` a common multiple of the periods of the critical classes that the rule
  reaches.
* `exists_tendsto_law_classMixVectorLaw_of_noCriticalReach` — the same on a grammar in which no
  critical class reaches another, at a rule that reaches a critical class, with the classes of the
  whole unrolled system.
* `map_dotProduct_classMixVectorLaw` — the image of the mixture under `x ↦ ⟨x, w⟩` is the mixture of
  exponential laws `DepthTail.classMixLaw`.
* `exists_tendsto_law_dotProduct_classMixLaw` — hence the law of `⟨gen_n, w⟩ / n` converges weakly
  to that mixture along `n ≡ r` modulo `H`.
* `SolvesTransformRecursion.zero_eq_sum` — the first vector `K 0` of the recursion in closed form,
  where no critical class reaches another, and `SolvesTransformRecursion.one_sub_zero_div_eq_sum`,
  the transform it gives.
* `reducibleCritical_depthUnrolledMod_heightOneSystem` — the unrolled system of the rules of
  critical height at most one meets the hypotheses of the depth tail.

## Modeling decisions

* At a rule of critical height one the data are those of `depthUnrolledMod` of `heightOneSystem`, in
  which the rules of critical height above one stop; such a rule reaches none of them. Where no
  critical class reaches another nothing stops (`heightOneSystem_eq_self`).
* The Perron pairs, the depth-tail vector and the entrance vectors enter as data with their defining
  properties; `exists_perron_depthTail_entrance_vectors` gives them, by
  `reducibleCritical_depthUnrolledMod_heightOneSystem`.
* The periods are asked of the critical classes of height one that `R` reaches.

## Scope

* Finite skeletons, proper laws whose derivations all finish, rules of critical height one. At a
  larger critical height the limit law is not described as a mixture here.

## Tags

critical branching, conditioned derivations, mixture, exponential law, period, depth residue
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PricedGrammars.DepthTail MonotonePolySystem
open scoped Topology Matrix NNReal

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- Where every rule has critical height at most one, the system of the rules of critical height
at most one is the system. -/
theorem heightOneSystem_eq_self (h : ∀ R, ruleHeight F.meanMatrix R ≤ 1) : heightOneSystem F = F :=
    by
  have e : (fun (R : V) (k : F.Monomial R) (S : V) =>
      (heightOneSystem F).exponent R k S) = F.exponent := by
    funext R k S
    exact if_pos (h R)
  exact congrArg (fun x => { F with exponent := x }) e

open scoped Classical in
/-- **The first vector of the recursion, solved.** Where no critical class reaches another,
`K 0 = Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C`, `ṽ^C` the right entrance vector of the critical class
`C` and `λ_C = B_C ⟨ũ^C, w⟩`. Here the system is probabilistic with mean matrix of spectral radius
one, every critical class has a production with two references into it, `K` solves the transform
recursion at `t` and `w`, `B_C` is the constant of `C` and `ũ^C` its left entrance vector. -/
theorem SolvesTransformRecursion.zero_eq_sum (hF : ReducibleCritical F) {u v vt ut : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {t : ℝ}
    {w : V → ℝ} {K : ℕ → V → ℝ} (hK : SolvesTransformRecursion F u v ut t w K) :
    K 0 = ∑ C ∈ criticalClasses F, ((classConstant F (u C) (v C))⁻¹ *
      (t * classMixMean F u v ut w C / (1 + t * classMixMean F u v ut w C))) • vt C := by
  have hbot : heightOneSystem F = F := heightOneSystem_eq_self
    (ruleHeight_le_one_of_forall_not_reachable F.meanMatrix_nonneg hF.noCriticalReach)
  have h := sum_smul_entranceRight (F := F) (v := v) (vt := vt) (by rwa [hbot]) (by rwa [hbot])
    fun C => (classConstant F (u C) (v C))⁻¹ *
      (t * classMixMean F u v ut w C / (1 + t * classMixMean F u v ut w C))
  rw [hbot] at h
  refine eq_of_eq_on_classes hF.radius.le (hK.zero 0) h.1 (hK.harmonic 0)
    (fun R hR _ => h.2.2 R hR) fun C hC h1 R hR => ?_
  rw [hK.base C hC h1 R hR, h.2.1 C hC h1 R hR, classMixMean]
  ring

open scoped Classical in
/-- **The transform where no critical class reaches another**: one minus `K 0` over the depth-tail
vector is the transform of the mixture of exponential laws,
`1 - K 0 R / κ_R = Σ_C π_C(R) / (1 + t λ_C)`. Here the system is probabilistic with mean matrix of
spectral radius one, every critical class has a production with two references into it, `κ` is the
depth-tail vector, `κ_R > 0`, `w ≥ 0`, `t ≥ 0`, `K` solves the transform recursion at `t` and `w`,
`π_C(R)` is the weight of `C` and `λ_C = B_C ⟨ũ^C, w⟩`, with `B_C` the constant and `ũ^C` the left
entrance vector of `C`, both formed with a Perron pair `(u C, v C)` of `C`. -/
theorem SolvesTransformRecursion.one_sub_zero_div_eq_sum (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {vt ut : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C)) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) {R : V} (hR : 0 < κ R) {t : ℝ} (ht : 0 ≤ t) {K : ℕ → V → ℝ}
    (hK : SolvesTransformRecursion F u v ut t w K) :
    1 - K 0 R / κ R =
      ∑ C ∈ criticalClasses F, classMixWeight F u v vt κ C R /
        (1 + t * classMixMean F u v ut w C) := by
  rw [hK.zero_eq_sum hF hvt, Finset.sum_apply, Finset.sum_div, sub_eq_iff_eq_add,
    ← Finset.sum_add_distrib]
  refine ((Finset.sum_congr rfl fun C hC => ?_).trans (sum_classMixWeight hF huv hκ hvt hR)).symm
  have hC' : IsCriticalClass F.meanMatrix C := by simpa [criticalClasses] using hC
  have hl := classMixMean_nonneg hF huv hut hw hC'
  have hB := classConstant_pos hF hC' (huv C hC')
  have hd : 1 + t * classMixMean F u v ut w C ≠ 0 := by positivity
  rw [Pi.smul_apply, smul_eq_mul, classMixWeight]
  field_simp

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]

variable (F H) in
/-- **The mixture of multiples of one vector per class**: with the weight `π_C(R, 0)` of the
critical class `C` of the unrolled system, the law of `X · (S ↦ B_C H ũ^C(S, r))`, `X` an
exponential variable of mean one, `r` a residue modulo `H`. Here `B_C` is the constant of `C` and
`ũ^C` its left entrance vector, read from `u`, `v` and `ut`. -/
noncomputable def classMixVectorLaw (u v vt ut : Set (V × ZMod H) → V × ZMod H → ℝ)
    (κ : V × ZMod H → ℝ) (r : ZMod H) (R : V) : Measure (V → ℝ≥0) :=
  ∑ C ∈ criticalClasses (depthUnrolledMod F H),
    ENNReal.ofReal (classMixWeight (depthUnrolledMod F H) u v vt κ C (R, 0)) •
      (expMeasure 1).map fun x S =>
        (x * (classConstant (depthUnrolledMod F H) (u C) (v C) * (H * ut C (S, r)))).toNNReal

/-- The image of the exponential law of mean one under `x ↦ x l`, `l ≥ 0`, is the exponential
law of mean `l`. -/
theorem map_mul_expMeasure_one {l : ℝ} (hl : 0 ≤ l) :
    (expMeasure 1).map (fun x => x * l) = expOfMean l := by
  have := isProbabilityMeasure_expMeasure one_pos
  rcases hl.eq_or_lt with rfl | hl'
  · simp [expOfMean, Measure.map_const]
  · rw [expOfMean, if_neg hl'.ne', ← one_div, ←
      map_const_mul_expMeasure hl' one_pos]
    simp only [mul_comm]

/-- **The image of the mixture under a weighting of the rules**: for `w ≥ 0` the image of
`classMixVectorLaw` under `x ↦ ⟨x, w⟩` is the mixture of exponential laws of the unrolled system for
the vector that reads `w` at the residue `r`. Here the unrolled system is probabilistic with mean
matrix of spectral radius one, no critical class of it reaches another, each has a production with
two references into it, and `u`, `v` are the Perron vectors and `ut` the left entrance vectors of
its critical classes. -/
theorem map_dotProduct_classMixVectorLaw (hF : ReducibleCritical (depthUnrolledMod F H))
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u C) (v C))
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod F H) C (u C) (ut C)) (κ : V × ZMod H → ℝ) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) (r : ZMod H) (R : V) :
    (classMixVectorLaw F H u v vt ut κ r R).map (fun x => (fun S => (x S : ℝ)) ⬝ᵥ w) =
      classMixLaw (depthUnrolledMod F H) u v vt ut κ (readAtResidue F H w r) (R, 0) := by
  have hmem : ∀ C ∈ criticalClasses (depthUnrolledMod F H),
    IsCriticalClass (depthUnrolledMod F H).meanMatrix C :=
    fun C hC => by simpa [criticalClasses] using hC
  have hc := continuous_dotProduct_coe w
  rw [classMixVectorLaw, Measure.map_finset_sum hc.measurable.aemeasurable, classMixLaw]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hu : ∀ S, 0 ≤ classConstant (depthUnrolledMod F H) (u C) (v C) * (H * ut C (S, r)) :=
    fun S =>
    mul_nonneg (classConstant_pos hF (hmem C hC) (huv C (hmem C hC))).le
      (mul_nonneg (Nat.cast_nonneg _) ((hut C (hmem C hC)).1 _))
  have hl := classMixMean_nonneg hF huv hut (readAtResidue_nonneg F H hw r) (hmem C hC)
  have hcu : Continuous fun (x : ℝ) (S : V) =>
      (x * (classConstant (depthUnrolledMod F H) (u C) (v C) * (H * ut C (S, r)))).toNNReal := by
        fun_prop
  rw [Measure.map_smul, Measure.map_map hc.measurable hcu.measurable, ← map_mul_expMeasure_one hl]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [ae_nonneg_expMeasure 1] with x hx
  rw [classMixMean, dotProduct_readAtResidue (hut C (hmem C hC)).2.1, Function.comp_apply,
    dotProduct,
    dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hx (hu S))]
  ring

/-- The mixture is a probability law at a rule where the depth-tail vector is positive. Here the
unrolled system is probabilistic with mean matrix of spectral radius one, no critical class of it
reaches another, each has a production with two references into it, and `u`, `v`, `vt`, `ut` are the
Perron and entrance vectors of its critical classes. -/
theorem isProbabilityMeasure_classMixVectorLaw (hF : ReducibleCritical (depthUnrolledMod F H))
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u C) (v C))
    {κ : V × ZMod H → ℝ} (hκ : IsDepthTailVector (depthUnrolledMod F H) u v κ)
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod F H) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod F H) C (u C) (ut C)) (r : ZMod H) {R : V}
        (hR : 0 < κ (R, 0)) :
    IsProbabilityMeasure (classMixVectorLaw F H u v vt ut κ r R) := by
  have h := map_dotProduct_classMixVectorLaw hF huv hut (vt := vt) κ (fun _ => le_rfl : ∀ _ : V,
    (0 : ℝ) ≤ (0 : V → ℝ) _) r R
  have hp := isProbabilityMeasure_classMixLaw hF huv hκ hvt hut
    (readAtResidue_nonneg F H (fun _ => le_rfl : ∀ _ : V, (0 : ℝ) ≤ (0 : V → ℝ) _) r) hR
  rw [← h] at hp
  have h1 := hp.measure_univ
  rw [Measure.map_apply (continuous_dotProduct_coe _).measurable MeasurableSet.univ,
    Set.preimage_univ] at h1
  exact ⟨h1⟩

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The unrolled system of the rules of critical height at most one meets the hypotheses of
the depth tail**, at a proper law whose derivations all finish, as soon as a rule has positive
critical height: spectral radius one, no critical class reaching another, and a production with
two references into each critical class. -/
theorem reducibleCritical_depthUnrolledMod_heightOneSystem {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (H : ℕ) [NeZero H] {R : V}
    (hR : 1 ≤ ruleHeight (G.meanMatrix Q) R) :
    ReducibleCritical (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) := by
  classical
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨C, hC, -⟩ := (one_le_ruleHeight_iff (G.offspringSystem Q hQ.1).meanMatrix_nonneg).1 hR
  obtain ⟨C₀, hC₀, h₀⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one _ hC
  exact reducibleCritical_depthUnrolledMod _ H
    (reducibleCritical_heightOneSystem _ (isProbabilistic_offspringSystem hQ) hrad hBR hC₀ h₀)

open scoped Classical in
/-- **The joint limit law of a conditioned generation at a rule of critical height one.** `Q` is a
proper law whose derivations all finish; `R` is a rule of critical height one; `H ≥ 1` is a common
multiple of the periods of the critical classes of height one that `R` reaches. Along `n ≡ r` modulo
`H`, the law of `gen_n / n` given a node at depth `n` converges weakly to the mixture
`classMixVectorLaw`: a critical class `C` of the unrolled system is chosen with probability
`π_C(R, 0)`, and the limit is an exponential variable of mean one times the vector
`S ↦ B_C H ũ^C(S, r)`. Here `π_C` is the weight of `C` in the mixture, `B_C` its constant and `ũ^C`
its left entrance vector, and the mixture reads any Perron, entrance and depth-tail vectors of the
unrolled system of the rules of critical height at most one. -/
theorem exists_tendsto_law_classMixVectorLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix
        C
        (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u v
      κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (v C)
        (vt C))
    (hut : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (u C)
        (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        (μ₀ : Measure (V → ℝ≥0)) =
          classMixVectorLaw (heightOneSystem (G.offspringSystem Q hQ.1)) H u v vt ut κ' r R ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hE := reducibleCritical_depthUnrolledMod_heightOneSystem hQ hcons H hR.ge
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨κ, hκ, hκpos, -⟩ := exists_isTailVector_of_finish Q hQ hcons 0
  have hκR : 0 < κ R := (hκpos R).2 hR
  -- the general theorem, with data that extend the given ones
  obtain ⟨F, hFdef⟩ : ∃ F, F = G.offspringSystem Q hQ.1 := ⟨_, rfl⟩
  obtain ⟨u₀, v₀, ut₀, huv₀, hut₀⟩ := exists_perron_entranceLeft_vectors
    (isProbabilistic_depthUnrolledMod H hF) (spectralRadius_depthUnrolledMod_le H hrad)
      (branching_depthUnrolledMod H hBR)
  rw [← hFdef] at hE hF hrad hBR huv hκ' hvt hut hκ huv₀ hut₀ ⊢
  have hRF : ruleHeight F.meanMatrix R = 1 := by
    rw [hFdef]
    exact hR
  have hL : ∀ S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ T, F.meanMatrix S T ≠ 0 →
      T ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun S hS T hST =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 S (Nat.lt_succ_of_le hS) T hST)
  obtain ⟨L, hLdef⟩ : ∃ L : Set (V × ZMod H), L = {p | ruleHeight F.meanMatrix p.1 ≤ 1} := ⟨_, rfl⟩
  have hLc : ∀ p ∈ L, ∀ q, (depthUnrolledMod F H).meanMatrix p q ≠ 0 → q ∈ L := by
    rw [hLdef]
    rintro ⟨S, i⟩ hS ⟨T, j⟩ hST
    rw [meanMatrix_depthUnrolledMod_apply] at hST
    exact hL S hS T (ite_ne_right_iff.1 hST).2
  have hcut : depthUnrolledMod (heightOneSystem F) H = stopOutside (depthUnrolledMod F H) L := by
    rw [hLdef]
    exact depthUnrolledMod_stopOutside _ H
  have hcl : ∀ C, IsCriticalClass (depthUnrolledMod (heightOneSystem F) H).meanMatrix C ↔
      IsCriticalClass (depthUnrolledMod F H).meanMatrix C ∧ C ⊆ L := fun C => by
    rw [hcut]
    exact isCriticalClass_stopOutside_iff _ hLc
  have hRL : (R, (0 : ZMod H)) ∈ L := by
    rw [hLdef]
    exact hRF.le
  obtain ⟨u', hu'⟩ : ∃ u' : Set (V × ZMod H) → V × ZMod H → ℝ,
    u' = fun C => if C ⊆ L then u C else u₀ C := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Set (V × ZMod H) → V × ZMod H → ℝ,
    v' = fun C => if C ⊆ L then v C else v₀ C := ⟨_, rfl⟩
  obtain ⟨ut', hut'⟩ : ∃ ut' : Set (V × ZMod H) → V × ZMod H → ℝ,
    ut' = fun C => if C ⊆ L then ut C else ut₀ C := ⟨_, rfl⟩
  have hin : ∀ C, C ⊆ L → u' C = u C ∧ v' C = v C ∧ ut' C = ut C := fun C hC => by
    simp only [hu', hv', hut', if_pos hC, and_self]
  have hout : ∀ C, ¬ C ⊆ L → u' C = u₀ C ∧ v' C = v₀ C ∧ ut' C = ut₀ C := fun C hC => by
    simp only [hu', hv', hut', if_neg hC, and_self]
  have huvG : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u' C) (v' C) := fun C hC => by
    by_cases hsub : C ⊆ L
    · have h := huv C ((hcl C).2 ⟨hC, hsub⟩)
      rw [hcut] at h
      rw [(hin C hsub).1, (hin C hsub).2.1]
      exact (isClassPerronPair_stopOutside_iff hsub).1 h
    · rw [(hout C hsub).1, (hout C hsub).2.1]
      exact huv₀ C hC
  have hutG : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      (∀ c ∈ C, ruleHeight (depthUnrolledMod F H).meanMatrix c = 1) →
      IsEntranceLeft (depthUnrolledMod F H) C (u' C) (ut' C) := fun C hC h1 => by
    by_cases hsub : C ⊆ L
    · have h := hut C ((hcl C).2 ⟨hC, hsub⟩)
      rw [hcut] at h
      rw [(hin C hsub).1, (hin C hsub).2.2]
      exact (isEntranceLeft_stopOutside_iff hLc hsub).1 h
    · rw [(hout C hsub).1, (hout C hsub).2.2]
      exact hut₀ C hC h1
  -- the depth-tail vector at the root
  have hκκ : κ' (R, 0) = κ R := by
    have h1 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hE huv hκ') (R, 0)
    refine tendsto_nhds_unique h1 ((hκ.tendsto_rpow_mul hRF.le).congr fun n => ?_)
    rw [pow_zero, Real.rpow_one, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
      ← iterate_evalReal_stopOutside F hL 0 n R hRF.le]
    congr 2
    exact (iterate_evalReal_depthUnrolledMod (heightOneSystem F) H 0 n R 0).symm
  subst hFdef
  obtain ⟨ν, hν, hlim⟩ := exists_tendsto_law_transformRecursion_residue hQ hcons hκ hR H hH
    huvG hutG
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨μ₀, hμ₀, htr⟩ := hlim r
  have hp := isProbabilityMeasure_classMixVectorLaw hE huv hκ' hvt hut r (hκκ ▸ hκR)
  refine ⟨μ₀, ?_, hμ₀⟩
  -- the two laws have the same transform
  have hconst : Tendsto (fun _ : ℕ => μ₀) atTop (𝓝 ⟨_, hp⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct fun w hw => ?_
    refine Tendsto.congr (fun _ => ?_) tendsto_const_nhds
    obtain ⟨K, hK, -⟩ :=
      existsUnique_solvesTransformRecursion_depthUnrolledMod hQ hcons H u' v' ut' 1
      (readAtResidue (G.offspringSystem Q hQ.1) H w r)
    have h1 := htr w hw 1 zero_le_one K hK
    simp only [one_mul] at h1
    rw [h1]
    -- the transform of the mixture is read on its image under the weighting
    have h2 : ∫ x : V → ℝ≥0, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ)))
          ∂(classMixVectorLaw (heightOneSystem (G.offspringSystem Q hQ.1)) H u v vt ut κ' r R) =
        ∫ y, Real.exp
          (-1 * y) ∂(classMixLaw (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H)
          u v vt ut κ' (readAtResidue (heightOneSystem (G.offspringSystem Q hQ.1)) H w r) (R, 0)) :=
            by
      rw [← map_dotProduct_classMixVectorLaw hE huv hut κ' hw r R,
        integral_map (continuous_dotProduct_coe w).measurable.aemeasurable
          (by fun_prop : Continuous fun y : ℝ => Real.exp (-1 * y)).aestronglyMeasurable]
      simp only [neg_mul, one_mul, dotProduct_comm]
    refine h2.trans ?_
    rw [integral_exp_neg_mul_classMixLaw hE huv hvt hut
      (readAtResidue_nonneg _ H hw r) (hκκ ▸ hκR) zero_le_one]
    -- the solution at the root
    have hw' : ∀ p ∈ L, readAtResidue (heightOneSystem (G.offspringSystem Q hQ.1)) H w r p =
        readAtResidue (G.offspringSystem Q hQ.1) H w r p := fun p hp =>
      Finset.sum_congr rfl fun S _ =>
        congrArg (· * w S) (meanMatrix_stopOutside_pow_apply _ hL _ p.1 (by rwa [hLdef] at hp) S)
    have hK' := hK.stopOutside hLc huvG hutG hw'
    rw [← hcut] at hK'
    have h3 := (hK'.congr_perron (u' := u) (v' := v) (ut' := ut) fun C hC =>
      have h := hin C ((hcl C).1 hC).2
      ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩).one_sub_zero_div_eq_sum hE huv hκ' hvt hut
        (readAtResidue_nonneg (heightOneSystem (G.offspringSystem Q hQ.1)) H hw r) (hκκ ▸ hκR)
        zero_le_one
    rw [← h3, hκκ, if_pos hRL]
  exact congrArg (fun μ : ProbabilityMeasure (V → ℝ≥0) => (μ : Measure (V → ℝ≥0)))
    (tendsto_nhds_unique tendsto_const_nhds hconst)

open scoped Classical in
/-- **The joint limit law of a conditioned generation where no critical class reaches another.** `Q`
is a proper law whose derivations all finish, and no critical class of its mean matrix reaches
another; `R` is a rule that reaches a critical class; `H ≥ 1` is a common multiple of the periods of
the critical classes that `R` reaches. Along `n ≡ r` modulo `H`, the law of `gen_n / n` given a node
at depth `n` converges weakly to the mixture `classMixVectorLaw` over the critical classes of the
unrolled system of the grammar. The mixture reads any Perron, entrance and depth-tail vectors of
that system. -/
theorem exists_tendsto_law_classMixVectorLaw_of_noCriticalReach {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c') {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧ ∃ c ∈ C, (G.meanMatrix Q).Reachable R c)
    (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        (μ₀ : Measure (V → ℝ≥0)) =
          classMixVectorLaw (G.offspringSystem Q hQ.1) H u v vt ut κ' r R ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hM := (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  have h1 : ∀ S, ruleHeight (G.offspringSystem Q hQ.1).meanMatrix S ≤ 1 :=
    ruleHeight_le_one_of_forall_not_reachable hM hNC
  have hbot := heightOneSystem_eq_self h1
  rw [← hbot] at huv hκ' hvt hut
  have h := exists_tendsto_law_classMixVectorLaw hQ hcons
    (le_antisymm (h1 R) ((one_le_ruleHeight_iff hM).2 hR)) H (fun C hC _ => hH C hC) huv hκ' hvt hut
  rwa [hbot] at h

open scoped Classical in
/-- **The limit law of a paired conditioned generation at a rule of critical height one.** Let `Q`
be a proper law whose derivations all finish, `R` a rule of critical height one, `H ≥ 1` a common
multiple of the periods of the critical classes of height one that `R` reaches, and `w ≥ 0` a
weighting. Then, for any Perron, entrance and depth-tail vectors of the classes of the mixture, the
law of `⟨gen_n, w⟩ / n` given a node at depth `n` converges weakly along `n ≡ r` modulo `H` to the
mixture of exponential laws of the unrolled system: it is the image of the joint limit law under
`x ↦ ⟨x, w⟩`. -/
theorem exists_tendsto_law_dotProduct_classMixLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix
        C
        (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u v
      κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (v C)
        (vt C))
    (hut : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (u C)
        (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) =
          classMixLaw (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u v vt ut
          κ' (readAtResidue (heightOneSystem (G.offspringSystem Q hQ.1)) H w r) (R, 0) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_classMixVectorLaw hQ hcons hR H hH huv hκ' hvt hut
  have hc := continuous_dotProduct_coe w
  refine ⟨fun n => (ν n).map hc.measurable.aemeasurable, fun n => ?_, fun r => ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, hν n, Measure.map_map hc.measurable .of_discrete]
    congr 1
    funext τ
    simp only [Function.comp_apply, dotProduct, NNReal.coe_div, NNReal.coe_natCast, Finset.sum_div,
      div_mul_eq_mul_div]
  · obtain ⟨μ₀, hμ₀, hlim⟩ := h r
    refine ⟨μ₀.map hc.measurable.aemeasurable, ?_,
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hc⟩
    rw [ProbabilityMeasure.toMeasure_map, hμ₀]
    exact map_dotProduct_classMixVectorLaw
      (reducibleCritical_depthUnrolledMod_heightOneSystem hQ hcons H hR.ge)
      huv hut κ' hw r R

end PricedGrammars.Skeleton
