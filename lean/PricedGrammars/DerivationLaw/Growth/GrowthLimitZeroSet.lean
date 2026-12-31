/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.DepthUnrolledProcess
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.DerivationLaw.Growth.LimitZeroSetOneRate

/-!
# Where the limit of the generations vanishes

The events on which the limits of the generations are zero, for a probabilistic polynomial system
and `ρ > 1`: a limit is nonzero exactly when every generation holds a rule of positive value, and
it is zero with probability below one when the start holds one. The statements are given for a
vector fixed up to `ρ` on a closed set of rules, for vectors that turn with the generation, and for
the limit vector at the order `n ^ j ρ ^ n`.

## Main results

* `limit_ne_zero_ae_eq_and_prob_lt_one`, `limit_ne_zero_ae_eq`: the zero set of a limit against an
  eigenvector on a closed set.
* `limit_ne_zero_ae_eq_of_periodic`: the same for vectors that turn with the generation.
* `exists_lt_limit_ne_zero_ae_eq_of_periodic`: for vectors that turn with the generation, some
  limit of the `H` turned pairings is nonzero exactly when every generation holds a type where the
  sum of the vectors over a period is positive.
* `integral_exp_neg_mul_limit_eq_prod`: the Laplace transform of a limit on a closed set as a
  product over the types of the start.
* `measureReal_forall_generationVector_eq_zero`: the probability that a generation holds no type of
  a set.
* `tendsto_sum_shiftedPowerLimit`: each coordinate of the limit vector as a limit of paired
  generations.
* `growthLimit_ne_zero_ae_eq`: from a start with no rule of critical height `j + 2` or more, the
  limit vector is nonzero exactly when every generation holds a rule of critical height at least
  `j + 1`.

## Modeling decisions

* A set of rules is closed when no rule in it has mean offspring outside it.

## Scope

* The probability of the zero set is bounded below one, not computed.

## Tags

multitype branching process, zero set, critical height, martingale limit
-/

@[expose] public section

open Matrix Filter MonotonePolySystem PricedGrammars MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace MultitypeGaltonWatson

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- For a vector `v` on the types and a real `ρ` the paired generation `⟨Z n, v⟩ / ρ ^ n` is a
measurable function of the offspring array. -/
private theorem measurable_dotProduct_generationVector_div (z₀ : V → ℕ) (v : V → ℝ) (ρ : ℝ)
    (n : ℕ) : Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n := by
  change Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
    (∑ S, (generationVector z₀ n ω S : ℝ) * v S) / ρ ^ n
  exact (Finset.measurable_sum _ fun S _ =>
    (measurable_generationVector_real z₀ n S).mul_const _).div_const _

omit [DecidableEq V] in
/-- For a vector `v ≥ 0` on the types and `ρ ≥ 0` the paired generation `⟨Z n, v⟩ / ρ ^ n`
is nonnegative. -/
private theorem dotProduct_generationVector_div_nonneg {v : V → ℝ} (hv : 0 ≤ v) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (z₀ : V → ℕ) (n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    0 ≤ (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n :=
  div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S))
    (pow_nonneg hρ n)

omit [DecidableEq V] in
/-- For a set `L` of types, the set of offspring arrays in which generation `n` holds no type of
`L` is measurable. -/
private theorem measurableSet_forall_mem_generationVector_eq_zero (z₀ : V → ℕ) (L : Set V)
    (n : ℕ) : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ |
      ∀ S, S ∈ L → generationVector z₀ n ω S = 0} :=
  measurable_generationVector z₀ n
    (MeasurableSet.of_discrete (s := {x : V → ℕ | ∀ S, S ∈ L → x S = 0}))

open scoped Classical in
/-- **The Laplace transform of a limit on a closed set.** `F` is a probabilistic polynomial system
with mean matrix `M`, `U` is closed, the start lies in `U`, `L` is a set of types with no mean
offspring in it from the types of `U` outside it, `v ≥ 0` vanishes off `L`, `M v = ρ v` on the rows
of `L`, `ρ > 0`, and `W` is an almost sure limit of `⟨Z n, v⟩ / ρ ^ n`. Then for `t ≥ 0` the
transform `E[exp (-t W)]` is the product over the types `R` of the start, with multiplicity, of the
transform of the martingale limit of the system restricted to `L` started at `R` when `R ∈ L`, and
of `1` when `R ∉ L`. -/
theorem integral_exp_neg_mul_limit_eq_prod [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    {v : V → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hv : 0 ≤ v) {U L : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0)
    (h0 : ∀ R ∈ U, R ∉ L → ∀ S ∈ L, F.meanMatrix R S = 0) (hvL : ∀ S, S ∉ L → v S = 0)
    (hvm : ∀ R ∈ L, (F.meanMatrix *ᵥ v) R = ρ * v R) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0)
    {W : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W ω)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * W ω) ∂offspringArrayLaw F.offspringMeasure =
      ∏ R, (DepthTail.extendOne L (fun R' : L => ∫ ω, Real.exp (-t *
        (filtration (V := L)).limitProcess
          (fun n ω => (fun S => (generationVector (Pi.single R' 1) n ω S : ℝ)) ⬝ᵥ
            (fun S : L => v S) / ρ ^ n)
          (offspringArrayLaw (DepthTail.restrictSystem F L).offspringMeasure) ω)
        ∂offspringArrayLaw (DepthTail.restrictSystem F L).offspringMeasure) R) ^ z₀ R := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  set H := DepthTail.restrictSystem F L with hH
  have hHF : H.IsProbabilistic := DepthTail.restrictSystem_isProbabilistic F L hF
  have hHm : ∀ R, IsProbabilityMeasure (H.offspringMeasure R) :=
    H.isProbabilityMeasure_offspringMeasure hHF
  obtain ⟨v', hv'⟩ : ∃ v' : L → ℝ, v' = fun S : L => v S := ⟨_, rfl⟩
  rw [← hv']
  have hv'nn : ∀ R, 0 ≤ v' R := fun R => by rw [hv']; exact hv R
  have hvm' : H.meanMatrix *ᵥ v' = ρ • v' := by
    rw [hv']
    exact DepthTail.restrictSystem_meanMatrix_mulVec_eq_smul hvL hvm
  have hXm := measurable_dotProduct_generationVector_div z₀ v ρ
  have hX0 := dotProduct_generationVector_div_nonneg hv hρ0.le z₀
  have ha : Tendsto (fun n => ∫ ω, Real.exp (-t *
      ((fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n))
        ∂offspringArrayLaw F.offspringMeasure) atTop
      (𝓝 (∫ ω, Real.exp (-t * W ω) ∂offspringArrayLaw F.offspringMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable
        ((hXm n).aestronglyMeasurable.const_mul (-t))
    · refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [hX0 n ω])
    · filter_upwards [hW] with ω h
      exact (Real.continuous_exp.tendsto _).comp (h.const_mul (-t))
  have e : ∀ n : ℕ, (fun S => Real.exp (-t * v S / ρ ^ n)) =
      DepthTail.extendOne L fun S : L => Real.exp (-t * v' S / ρ ^ n) := fun n => by
    funext S
    by_cases hS : S ∈ L
    · rw [show S = ((⟨S, hS⟩ : L) : V) from rfl, DepthTail.extendOne_mem, hv']
    · rw [DepthTail.extendOne_notMem L _ hS, hvL S hS]
      simp
  have hb : ∀ n, ∫ ω, Real.exp (-t *
      ((fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n))
        ∂offspringArrayLaw F.offspringMeasure =
      ∏ R, (DepthTail.extendOne L (H.evalReal^[n] fun S : L =>
        Real.exp (-t * v' S / ρ ^ n)) R) ^ z₀ R := fun n => by
    rw [integral_exp_neg_mul_dotProduct_div hv hρ0 ht z₀ n, funext F.genFun_offspringMeasure]
    refine Finset.prod_congr rfl fun R _ => ?_
    by_cases hR : R ∈ U
    · rw [e n, iterate_extendOne_of_closed hF hcl h0 _ n R hR]
    · rw [hz R hR, pow_zero, pow_zero]
  have hc := tendsto_iterate_genFun_exp_neg_mul_div H.hasMeanMatrix_offspringMeasure hvm'
    hv'nn hρ0 ht
  rw [funext H.genFun_offspringMeasure] at hc
  refine tendsto_nhds_unique ha ?_
  simp only [hb]
  refine tendsto_finsetProd _ fun R _ => Tendsto.pow ?_ _
  by_cases hR : R ∈ L
  · simpa only [DepthTail.extendOne, dif_pos hR] using tendsto_pi_nhds.1 hc ⟨R, hR⟩
  · simp only [DepthTail.extendOne, dif_neg hR]
    exact tendsto_const_nhds

omit [DecidableEq V] in
open scoped Classical in
/-- **The probability that a generation holds no type of a set.** `F` is a probabilistic polynomial
system with mean matrix `M`, `U` is closed, the types of `U` outside `L` have no mean offspring in
`L`, and the start lies in `U`. The probability that generation `n` holds no type of `L` is the
product over the types `R` of the start, with multiplicity, of the `n`-th iterate at `0` of the
system restricted to `L`, at `R`, when `R ∈ L`, and of `1` when `R ∉ L`. -/
theorem measureReal_forall_generationVector_eq_zero
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {U L : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0)
    (h0 : ∀ R ∈ U, R ∉ L → ∀ S ∈ L, F.meanMatrix R S = 0) (z₀ : V → ℕ)
    (hz : ∀ R, R ∉ U → z₀ R = 0) (n : ℕ) :
    (offspringArrayLaw F.offspringMeasure).real {ω | ∀ S ∈ L, generationVector z₀ n ω S = 0} =
      ∏ R, (DepthTail.extendOne L ((DepthTail.restrictSystem F L).evalReal^[n] 0) R) ^ z₀ R := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  obtain ⟨D, hD⟩ : ∃ D : Set (ℕ → V × ℕ → V → ℕ),
      D = {ω | ∀ S ∈ L, generationVector z₀ n ω S = 0} := ⟨_, rfl⟩
  have hDm : MeasurableSet D := by
    rw [hD]
    exact measurableSet_forall_mem_generationVector_eq_zero z₀ L n
  rw [← hD]
  have hs : DepthTail.extendOne L 0 ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun R => by unfold DepthTail.extendOne; split <;> simp,
      fun R => by unfold DepthTail.extendOne; split <;> simp⟩
  have h1 : (offspringArrayLaw F.offspringMeasure).real D =
      ∏ R, (F.evalReal^[n] (DepthTail.extendOne L 0)) R ^ z₀ R := by
    rw [← funext F.genFun_offspringMeasure, ← integral_prod_pow_generationVector _ z₀ hs n,
      ← integral_indicator_one hDm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ D
    · rw [Set.indicator_of_mem h]
      rw [hD] at h
      refine (Finset.prod_eq_one fun S _ => ?_).symm
      by_cases hS : S ∈ L
      · rw [h S hS, pow_zero]
      · rw [DepthTail.extendOne_notMem _ _ hS, one_pow]
    · rw [Set.indicator_of_notMem h]
      rw [hD] at h
      simp only [Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨S, hS, hne⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ S) ?_).symm
      rw [show DepthTail.extendOne L 0 S = 0 by
        rw [DepthTail.extendOne, dif_pos hS]; rfl, zero_pow hne]
  rw [h1]
  refine Finset.prod_congr rfl fun R _ => ?_
  by_cases hR : R ∈ U
  · rw [iterate_extendOne_of_closed hF hcl h0 _ n R hR]
  · rw [hz R hR, pow_zero, pow_zero]

omit [DecidableEq V] in
open scoped Classical in
/-- **The zero set of a limit on a closed set.** `U` is closed, `v ≥ 0` vanishes off `U`,
`M v = ρ v` on the rows of `U`, `ρ > 1`, the start lies in `U`, and `W` is an almost sure limit of
`⟨Z n, v⟩ / ρ ^ n`. Then almost surely `W ≠ 0` exactly when every generation holds a rule where `v`
is positive; and `W = 0` has probability below one when the start holds such a rule. Here `M` is the
mean matrix of a probabilistic polynomial system. -/
theorem limit_ne_zero_ae_eq_and_prob_lt_one [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    {v : V → ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hv : 0 ≤ v) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0) (hvU : ∀ R, R ∉ U → v R = 0)
    (hvm : ∀ R ∈ U, (F.meanMatrix *ᵥ v) R = ρ * v R) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0)
    {W : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W ω))) :
    {ω | W ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0} ∧
    ((∃ R, 0 < v R ∧ z₀ R ≠ 0) →
      (offspringArrayLaw F.offspringMeasure).real {ω | W ω = 0} < 1) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hM := F.hasMeanMatrix_offspringMeasure
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set P := offspringArrayLaw F.offspringMeasure with hP
  obtain ⟨Lv, hLv⟩ : ∃ Lv : Set V, Lv = {R | 0 < v R} := ⟨_, rfl⟩
  have hLmem : ∀ R, R ∈ Lv ↔ 0 < v R := fun R => by rw [hLv]; rfl
  set H := DepthTail.restrictSystem F Lv with hH
  have hHF : H.IsProbabilistic := DepthTail.restrictSystem_isProbabilistic F Lv hF
  have hHm : ∀ R, IsProbabilityMeasure (H.offspringMeasure R) :=
    H.isProbabilityMeasure_offspringMeasure hHF
  have hLU : ∀ R, R ∈ Lv → R ∈ U := fun R hR => by
    by_contra h
    exact (ne_of_gt ((hLmem R).1 hR)) (hvU R h)
  have hv0off : ∀ S, S ∉ Lv → v S = 0 := fun S hS =>
    le_antisymm (not_lt.1 fun h => hS ((hLmem S).2 h)) (hv S)
  obtain ⟨v', hv'⟩ : ∃ v' : Lv → ℝ, v' = fun R : Lv => v R := ⟨_, rfl⟩
  have hv'p : ∀ R, 0 < v' R := fun R => by rw [hv']; exact (hLmem R).1 R.2
  have hvm' : H.meanMatrix *ᵥ v' = ρ • v' := by
    rw [hv']
    exact DepthTail.restrictSystem_meanMatrix_mulVec_eq_smul hv0off fun R hR => hvm R (hLU R hR)
  obtain ⟨hlt, hq⟩ := limitZeroProb_lt_one_and_eq_extinctionVector (F := H) hρ hv'p hvm'
  have h0 : ∀ R ∈ U, R ∉ Lv → ∀ S ∈ Lv, F.meanMatrix R S = 0 := fun R hR hRL S hS => by
    have h := hvm R hR
    rw [hv0off R hRL, mul_zero] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
      mul_nonneg (F.meanMatrix_nonneg R T) (hv T)).1 h S (Finset.mem_univ S)
    exact (mul_eq_zero.1 this).resolve_right (ne_of_gt ((hLmem S).1 hS))
  -- measurability and sign of the limit
  have hXm := measurable_dotProduct_generationVector_div z₀ v ρ
  have hX0 := dotProduct_generationVector_div_nonneg hv hρ0.le z₀
  have hWm : AEStronglyMeasurable W P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hXm n).aestronglyMeasurable) hW
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω := by
    filter_upwards [hW] with ω h
    exact ge_of_tendsto' h fun n => hX0 n ω
  -- the Laplace transform of the limit
  have hLap : ∀ t : ℝ, 0 ≤ t → ∫ ω, Real.exp (-t * W ω) ∂P =
      ∏ R, (DepthTail.extendOne Lv (fun R' : Lv => ∫ ω, Real.exp (-t *
        (filtration (V := Lv)).limitProcess
          (fun n ω => (fun S => (generationVector (Pi.single R' 1) n ω S : ℝ)) ⬝ᵥ v' / ρ ^ n)
          (offspringArrayLaw H.offspringMeasure) ω) ∂offspringArrayLaw H.offspringMeasure) R) ^
        z₀ R := fun t ht => by
    rw [hv']
    exact integral_exp_neg_mul_limit_eq_prod hρ0 hv hcl h0 hv0off
      (fun R hR => hvm R (hLU R hR)) z₀ hz hW ht
  have hzero : P.real {ω | W ω = 0} =
      ∏ R, (DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R) ^ z₀ R := by
    refine tendsto_nhds_unique (tendsto_integral_exp_neg_mul_atTop hWm hW0) ?_
    have h2 : Tendsto (fun t : ℝ => ∏ R, (DepthTail.extendOne Lv (fun R' : Lv =>
        ∫ ω, Real.exp (-t * (filtration (V := Lv)).limitProcess
          (fun n ω => (fun S => (generationVector (Pi.single R' 1) n ω S : ℝ)) ⬝ᵥ v' / ρ ^ n)
          (offspringArrayLaw H.offspringMeasure) ω) ∂offspringArrayLaw H.offspringMeasure) R) ^
        z₀ R) atTop (𝓝 (∏ R, (DepthTail.extendOne Lv (limitZeroProb H v' ρ) R) ^ z₀ R)) := by
      refine tendsto_finsetProd _ fun R _ => Tendsto.pow ?_ _
      by_cases hR : R ∈ Lv
      · simp only [DepthTail.extendOne, dif_pos hR]
        exact tendsto_integral_exp_neg_mul_limitProcess_atTop H.hasMeanMatrix_offspringMeasure
          hvm' (fun R => (hv'p R).le) hρ0 (Pi.single ⟨R, hR⟩ 1)
      · simp only [DepthTail.extendOne, dif_neg hR]
        exact tendsto_const_nhds
    rw [← hq]
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hLap t ht).symm
  -- the generations without a rule of positive weight
  have hpers := ae_generationVector_eq_zero_of_le_of_closed hM hcl h0 z₀ hz
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Set (ℕ → V × ℕ → V → ℕ), ∀ n,
      D n = {ω | ∀ S, S ∈ Lv → generationVector z₀ n ω S = 0} := ⟨_, fun _ => rfl⟩
  have hDm : ∀ n, MeasurableSet (D n) := fun n => by
    rw [hD]
    exact measurableSet_forall_mem_generationVector_eq_zero z₀ Lv n
  have hsub : (⋃ n, D n) ≤ᵐ[P] {ω | W ω = 0} := by
    filter_upwards [hW, hpers] with ω hω hp hex
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hex
    rw [hD] at hn
    have hall := hp n hn
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    have : (fun S => (generationVector z₀ k ω S : ℝ)) ⬝ᵥ v = 0 :=
      Finset.sum_eq_zero fun S _ => by
        by_cases hS : S ∈ Lv
        · simp [hall k hk S hS]
        · simp [hv0off S hS]
    rw [this, zero_div]
  have hPD : ∀ n, P.real (D n) =
      ∏ R, (DepthTail.extendOne Lv (H.evalReal^[n] 0) R) ^ z₀ R := fun n => by
    rw [hD]
    exact measureReal_forall_generationVector_eq_zero hcl h0 z₀ hz n
  have hT : Tendsto (fun n => P.real (D n)) atTop (𝓝 (P.real {ω | W ω = 0})) := by
    rw [hzero]
    simp only [hPD]
    refine tendsto_finsetProd _ fun R _ => Tendsto.pow ?_ _
    by_cases hR : R ∈ Lv
    · simp only [DepthTail.extendOne, dif_pos hR, extinctionVector_apply]
      rw [← funext H.genFun_offspringMeasure]
      refine tendsto_atTop_ciSup (f := fun n => (genFun H.offspringMeasure)^[n] 0 ⟨R, hR⟩)
        (fun a b hab => monotone_iterate_genFun_zero hab _) ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (iterate_genFun_mem_Icc ⟨le_rfl, zero_le_one⟩ n).2 _
    · simp only [DepthTail.extendOne, dif_neg hR]
      exact tendsto_const_nhds
  have hle : P {ω | W ω = 0} ≤ P (⋃ n, D n) := by
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := ⋃ n, D n)]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto' hT fun n =>
      measureReal_mono (Set.subset_iUnion D n))
  have heq := ae_eq_of_ae_subset_of_measure_ge hsub hle
    (MeasurableSet.iUnion hDm).nullMeasurableSet (measure_ne_top _ _)
  refine ⟨?_, fun hex => ?_⟩
  · filter_upwards [heq] with ω h1
    have h1' : (∃ n, ∀ S, S ∈ Lv → generationVector z₀ n ω S = 0) ↔ W ω = 0 := by
      have h2 : (ω ∈ ⋃ n, D n) ↔ W ω = 0 := Iff.of_eq h1
      rw [Set.mem_iUnion] at h2
      simpa only [hD, Set.mem_ofPred_eq] using h2
    refine propext ⟨fun hne n => ?_, fun hall h0' => ?_⟩
    · by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hne (h1'.1 ⟨n, fun S hS => hcon S ((hLmem S).1 hS)⟩)
    · obtain ⟨n, hn⟩ := h1'.2 h0'
      obtain ⟨S, hS, hne⟩ := hall n
      exact hne (hn S ((hLmem S).2 hS))
  · obtain ⟨R₀, hR₀, hz₀⟩ := hex
    have hR₀L : R₀ ∈ Lv := (hLmem R₀).2 hR₀
    have hqI := extinctionVector_mem_Icc (μ := H.offspringMeasure)
    have hfac : ∀ R, 0 ≤ DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R ∧
        DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R ≤ 1 := fun R => by
      by_cases hR : R ∈ Lv
      · simp only [DepthTail.extendOne, dif_pos hR]
        exact ⟨hqI.1 _, hqI.2 _⟩
      · simp only [DepthTail.extendOne, dif_neg hR]
        exact ⟨zero_le_one, le_rfl⟩
    have hlt₀ : DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R₀ < 1 := by
      simp only [DepthTail.extendOne, dif_pos hR₀L]
      rw [← hq]
      exact hlt _
    rw [hzero, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ R₀)]
    calc DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R₀ ^ z₀ R₀ *
          ∏ R ∈ Finset.univ.erase R₀,
            DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R ^ z₀ R
        ≤ DepthTail.extendOne Lv (extinctionVector H.offspringMeasure) R₀ ^ z₀ R₀ * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun R _ => pow_nonneg (hfac R).1 _)
            fun R _ => pow_le_one₀ (hfac R).1 (hfac R).2) (pow_nonneg (hfac R₀).1 _)
      _ < 1 := by
          rw [mul_one]
          exact pow_lt_one₀ (hfac R₀).1 hlt₀ hz₀

omit [DecidableEq V] in
open scoped Classical in
/-- `U` is closed under the mean matrix `M` of a probabilistic polynomial system, `v ≥ 0` vanishes
off `U`, `M v = ρ v` on the rows of `U`, `ρ > 1`, the start lies in `U`, and `W` is an almost sure
limit of `⟨Z_n, v⟩ / ρ ^ n`. Then almost surely `W ≠ 0` exactly when every generation holds a rule
where `v` is positive. -/
theorem limit_ne_zero_ae_eq [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {v : V → ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hv : 0 ≤ v) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0) (hvU : ∀ R, R ∉ U → v R = 0)
    (hvm : ∀ R ∈ U, (F.meanMatrix *ᵥ v) R = ρ * v R) (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0)
    {W : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W ω))) :
    {ω | W ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0} :=
  (limit_ne_zero_ae_eq_and_prob_lt_one hρ hv hcl hvU hvm z₀ hz hW).1

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limit vector as paired generations.** Almost surely, for every rule `S`, the coordinate
`S` of the limit vector is the limit along all `n` of the generation paired with the shifted limits
of the powers, over `ρ ^ n`. Here the offspring laws are probability laws with mean matrix `M` and
finite second moments, `ρ > 1`, `H ≥ 1` is a period of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`),
and the start has no rule of critical height `j + 2` or more at the rate `ρ`. -/
theorem tendsto_sum_shiftedPowerLimit {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
    {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) (r : ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      Tendsto (fun n => ∑ R, (generationVector z₀ n ω R : ℝ) *
        shiftedPowerLimit M ρ H j r n R S / ρ ^ n)
        atTop (𝓝 (growthLimit M ρ H j r z₀ ω S)) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hA := inv_smul_apply_nonneg hMnn hρ0
  filter_upwards [(tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH hOL j z₀ hz r).1] with ω h S
  refine tendsto_sum_mul_generationVector_growthLimit hMnn hρ0 h.2.1 h.2.2
    (Γ := fun i R => shiftedPowerLimit M ρ H j r i R S)
    (fun i R hR => sum_mul_shiftedPowerLimit hMnn hρ0 hH hOL j r i (Nat.le_of_lt_succ hR) S)
    (B := ∑ R, powerLimitTotal (ρ⁻¹ • M) H j R) fun i R hR => ?_
  have h0 : 0 ≤ shiftedPowerLimit M ρ H j r i R S := powerLimit_nonneg hA hOL j _ R S
  rw [abs_of_nonneg h0]
  calc shiftedPowerLimit M ρ H j r i R S ≤ ∑ S', powerLimit (ρ⁻¹ • M) H j (r + (H - 1) * i) R S' :=
        Finset.single_le_sum (f := fun S' => powerLimit (ρ⁻¹ • M) H j (r + (H - 1) * i) R S')
          (fun S' _ => powerLimit_nonneg hA hOL j _ R S') (Finset.mem_univ S)
    _ ≤ powerLimitTotal (ρ⁻¹ • M) H j R := sum_powerLimit_le_total hA hOL hH j _ R
    _ ≤ _ := Finset.single_le_sum (f := fun R => powerLimitTotal (ρ⁻¹ • M) H j R)
          (fun R _ => powerLimitTotal_nonneg hA hOL j R) (Finset.mem_univ R)

/-- **The zero set of the limit vector.** For a probabilistic polynomial system and a start with no
rule of critical height `j + 2` or more, almost surely the limit vector is nonzero exactly when
every generation holds a rule of critical height at least `j + 1`. Here `ρ > 1`, `M` is the mean
matrix, `H ≥ 1` is a period of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights are
those at the rate `ρ`. -/
theorem growthLimit_ne_zero_ae_eq {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • F.meanMatrix) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix) R → z₀ R = 0) (r : ℕ) :
    {ω | ∃ S, growthLimit F.meanMatrix ρ H j r z₀ ω S ≠ 0}
      =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | ∀ n, ∃ S, j + 1 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix) S ∧
        generationVector z₀ n ω S ≠ 0} := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hM := F.hasMeanMatrix_offspringMeasure
  have h2 := F.lintegral_sq_offspringMeasure_ne_top
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨A, hAd⟩ : ∃ A : Matrix V V ℝ, A = ρ⁻¹ • F.meanMatrix := ⟨_, rfl⟩
  rw [← hAd] at hOL hz hA ⊢
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ R, R ∈ U ↔ ruleHeight A R ≤ j + 1 :=
    ⟨{R | ruleHeight A R ≤ j + 1}, fun _ => Iff.rfl⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ruleHeight_lt (k := j + 2) hMnn hρ0
      (by rw [← hAd]; exact Nat.lt_succ_of_le ((hU R).1 hR))
      (by rw [← hAd]; have := mt (hU S).2 hS; omega)
  have hzU : ∀ R, R ∉ U → z₀ R = 0 := fun R hR => hz R (by have := mt (hU R).2 hR; omega)
  have hk0 : (0 : V → ℝ) ≤ powerLimitTotal A H j := fun R => powerLimitTotal_nonneg hA hOL j R
  have hkU : ∀ R, R ∉ U → powerLimitTotal A H j R = 0 := fun R hR =>
    powerLimitTotal_eq_zero_of_lt_ruleHeight (by have := mt (hU R).2 hR; omega)
  have hvm : ∀ R ∈ U, (F.meanMatrix *ᵥ powerLimitTotal A H j) R = ρ * powerLimitTotal A H j R :=
    fun R hR => by
    have := sum_mul_powerLimitTotal_mean hMnn hρ0 hH (by rw [← hAd]; exact hOL) j
      (R := R) (by rw [← hAd]; exact (hU R).1 hR)
    rw [← hAd] at this
    exact this
  have hcore := (tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH (by rw [← hAd]; exact hOL) j z₀
    (by rw [← hAd]; exact hz) r).1
  have hwt := tendsto_sum_shiftedPowerLimit hM h2 hMnn hρ hH (by rw [← hAd]; exact hOL) j z₀
    (by rw [← hAd]; exact hz) r
  rw [← hAd] at hcore
  -- the limit against the averaged row sums
  obtain ⟨Wb, hWbd⟩ : ∃ Wb : (ℕ → V × ℕ → V → ℕ) → ℝ, ∀ ω, Wb ω =
      ∑ R, (z₀ R : ℝ) * powerLimitTotal A H j R +
        ∑' k, ∑ R, incrementVector F.meanMatrix z₀ k ω R / ρ ^ (k + 1) * powerLimitTotal A H j R :=
    ⟨_, fun _ => rfl⟩
  have hWb : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ powerLimitTotal A H j / ρ ^ n) atTop
      (𝓝 (Wb ω)) := by
    filter_upwards [hcore] with ω h
    have h3 :=
      tendsto_sum_mul_generationVector_growthLimit hMnn hρ0 (k := j + 2) (z₀ := z₀) (ω := ω)
      (by rw [← hAd]; exact h.2.1) h.2.2 (Γ := fun _ R => powerLimitTotal A H j R)
      (fun i R hR => sum_mul_powerLimitTotal_mean hMnn hρ0 hH (by rw [← hAd]; exact hOL) j
        (by rw [← hAd]; rw [← hAd] at hR; exact Nat.le_of_lt_succ hR)
          |> fun h => by
            rw [← hAd] at h
            exact h)
      (B := ∑ R, powerLimitTotal A H j R) (fun i R _ => by
        rw [abs_of_nonneg (powerLimitTotal_nonneg hA hOL j R)]
        exact Finset.single_le_sum (f := fun R => powerLimitTotal A H j R)
          (fun R _ => powerLimitTotal_nonneg hA hOL j R) (Finset.mem_univ R))
    rw [hWbd]
    refine h3.congr fun n => ?_
    simp only [dotProduct, Finset.sum_div]
  have hzs := limit_ne_zero_ae_eq hρ hk0 hcl hkU hvm z₀ hzU hWb
  obtain ⟨δ, hδ, hδle⟩ := exists_mul_powerLimitTotal_le hA hOL hH j
  have hcmp : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
      (∀ S, 0 ≤ growthLimit F.meanMatrix ρ H j r z₀ ω S) ∧
      δ * Wb ω ≤ ∑ S, growthLimit F.meanMatrix ρ H j r z₀ ω S ∧
      ∑ S, growthLimit F.meanMatrix ρ H j r z₀ ω S ≤ Wb ω := by
    filter_upwards [hwt, hWb] with ω hY hW
    have hterm : ∀ n S, 0 ≤ ∑ R, (generationVector z₀ n ω R : ℝ) *
        shiftedPowerLimit F.meanMatrix ρ H j r n R S / ρ ^ n := fun n S =>
      Finset.sum_nonneg fun R _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by rw [shiftedPowerLimit, ← hAd]; exact powerLimit_nonneg hA hOL j _ R S))
          (pow_pos hρ0 n).le
    have hsumY := tendsto_finsetSum Finset.univ fun S _ => hY S
    refine ⟨fun S => ge_of_tendsto' (hY S) fun n => hterm n S,
      le_of_tendsto_of_tendsto' (hW.const_mul δ) hsumY fun n => ?_,
      le_of_tendsto_of_tendsto' hsumY hW fun n => ?_⟩
    · simp only [dotProduct, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun R _ => ?_
      have h1 := hδle (r + (H - 1) * n) R
      have hZ : (0 : ℝ) ≤ generationVector z₀ n ω R := Nat.cast_nonneg _
      calc δ * ((generationVector z₀ n ω R : ℝ) * powerLimitTotal A H j R / ρ ^ n)
          = (generationVector z₀ n ω R : ℝ) * (δ * powerLimitTotal A H j R) / ρ ^ n := by ring
        _ ≤ (generationVector z₀ n ω R : ℝ) *
            (∑ S, powerLimit A H j (r + (H - 1) * n) R S) / ρ ^ n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hZ) (pow_pos hρ0 n).le
        _ = ∑ S, (generationVector z₀ n ω R : ℝ) *
          shiftedPowerLimit F.meanMatrix ρ H j r n R S / ρ ^ n := by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun S _ => by rw [shiftedPowerLimit, ← hAd]
    · simp only [dotProduct, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun R _ => ?_
      have h1 := sum_powerLimit_le_total hA hOL hH j (r + (H - 1) * n) R
      have hZ : (0 : ℝ) ≤ generationVector z₀ n ω R := Nat.cast_nonneg _
      calc ∑ S, (generationVector z₀ n ω R : ℝ) *
        shiftedPowerLimit F.meanMatrix ρ H j r n R S / ρ ^ n
          = (generationVector z₀ n ω R : ℝ) *
            (∑ S, powerLimit A H j (r + (H - 1) * n) R S) / ρ ^ n := by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun S _ => by rw [shiftedPowerLimit, ← hAd]
        _ ≤ (generationVector z₀ n ω R : ℝ) * powerLimitTotal A H j R / ρ ^ n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hZ) (pow_pos hρ0 n).le
  filter_upwards [hzs, hcmp, hcore] with ω h1 hc hco
  obtain ⟨hY0, hlo, hup⟩ := hc
  have h1' : Wb ω ≠ 0 ↔ ∀ n, ∃ S, 0 < powerLimitTotal A H j S ∧ generationVector z₀ n ω S ≠ 0 :=
    Iff.of_eq h1
  refine propext ⟨fun hex n => ?_, fun hall => ?_⟩
  · obtain ⟨S, hS⟩ := hex
    have hpos : 0 < ∑ S, growthLimit F.meanMatrix ρ H j r z₀ ω S :=
      lt_of_lt_of_le (lt_of_le_of_ne (hY0 S) (Ne.symm hS))
        (Finset.single_le_sum (f := fun S => growthLimit F.meanMatrix ρ H j r z₀ ω S)
          (fun S _ => hY0 S) (Finset.mem_univ S))
    obtain ⟨S', hk, hne⟩ := h1'.1 (ne_of_gt (lt_of_lt_of_le hpos hup)) n
    have hS'U : ruleHeight A S' ≤ j + 1 := by
      by_contra h
      exact (ne_of_gt hk) (powerLimitTotal_eq_zero_of_lt_ruleHeight (by omega))
    exact ⟨S', (powerLimitTotal_pos_iff hA hOL hH j hS'U).1 hk, hne⟩
  · have hWne : Wb ω ≠ 0 := h1'.2 fun n => by
      obtain ⟨S, hS, hne⟩ := hall n
      have hSU : ruleHeight A S ≤ j + 1 := by
        by_contra h
        exact hne (hco.2.1 n S (by omega))
      exact ⟨S, (powerLimitTotal_pos_iff hA hOL hH j hSU).2 hS, hne⟩
    have hWpos : 0 < Wb ω :=
      lt_of_le_of_ne ((Finset.sum_nonneg fun S _ => hY0 S).trans hup) (Ne.symm hWne)
    have hsum : 0 < ∑ S, growthLimit F.meanMatrix ρ H j r z₀ ω S :=
      lt_of_lt_of_le (mul_pos hδ hWpos) hlo
    by_contra hcon
    have hcon' : ∀ S, growthLimit F.meanMatrix ρ H j r z₀ ω S = 0 :=
      fun S => by_contra fun h => hcon ⟨S, h⟩
    rw [Finset.sum_eq_zero fun S _ => hcon' S] at hsum
    exact lt_irrefl _ hsum

omit [DecidableEq V] in
/-- **The turned vectors on the copy of the system by residues.** `F` is a polynomial system with
mean matrix `M`, `ρ` a real, `H ≥ 1`, `U` a set of types, `g t` vectors with `g H = g 0` on `U`,
and `p = (T, r)` a type of the copy by residues. Suppose `M T S = 0` for every `S` outside `U`, and
`∑ S, M T S g (r + 1) S = ρ g r T`. Then the mean matrix of the copy multiplies the vector
`(S, t) ↦ g t S` on `U`, `0` elsewhere, by `ρ` at `p`. -/
theorem meanMatrix_depthUnrolledFin_mulVec_of_periodic {F : MonotonePolySystem V} {ρ : ℝ} {H : ℕ}
    (hH : 0 < H) {g : ℕ → V → ℝ} {U : Set V}
    (hper : ∀ T ∈ U, g H T = g 0 T) (p : V × Fin H)
    (hcl : ∀ S, S ∉ U → F.meanMatrix p.1 S = 0)
    (hstep : ∑ S, F.meanMatrix p.1 S * g (p.2.val + 1) S = ρ * g p.2.val p.1) :
    ((depthUnrolledFin F hH).meanMatrix *ᵥ
        {q : V × Fin H | q.1 ∈ U}.indicator fun q => g q.2.val q.1) p = ρ * g p.2.val p.1 := by
  obtain ⟨T, t⟩ := p
  change ∑ q : V × Fin H, (depthUnrolledFin F hH).meanMatrix (T, t) q *
    {q : V × Fin H | q.1 ∈ U}.indicator (fun q => g q.2.val q.1) q = ρ * g t.val T
  rw [Fintype.sum_prod_type, show ρ * g t.val T = _ from hstep.symm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single (residueFin hH (t.val + 1))]
  · rw [meanMatrix_depthUnrolledFin, if_pos rfl]
    by_cases hS : S ∈ U
    · rw [Set.indicator_of_mem (show (S, residueFin hH (t.val + 1)) ∈
        {q : V × Fin H | q.1 ∈ U} from hS)]
      change _ * g ((t.val + 1) % H) S = _
      rcases Nat.lt_or_ge (t.val + 1) H with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [show t.val + 1 = H by have := t.isLt; omega, Nat.mod_self, hper S hS]
    · rw [show F.meanMatrix T S = 0 from hcl S hS, zero_mul, zero_mul]
  · intro t' _ ht'
    rw [meanMatrix_depthUnrolledFin, if_neg ht', zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq V] in
/-- **The zero set for vectors that turn with the generation.** `F` is a probabilistic polynomial
system, `ρ > 1`, `U` a set of types closed under the mean matrix, and `g n` vectors, nonnegative on
`U`, with `M g (n + 1) = ρ g n` and `g (n + H) = g n` on `U`. If the generations paired with `g n`,
over `ρ ^ n`, converge almost surely to `W`, then almost surely `W ≠ 0` exactly when every
generation `n` holds a type of `U` where `g n` is positive; and `W` vanishes with probability below
one when the start holds a type where `g 0` is positive. Here `M` is the mean matrix of `F`, the
start lies in `U`, and `H ≥ 1`. -/
theorem limit_ne_zero_ae_eq_of_periodic {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    {g : ℕ → V → ℝ} {U : Set V} (hg : ∀ t, ∀ T ∈ U, 0 ≤ g t T)
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0)
    (hstep : ∀ t, ∀ T ∈ U, ∑ S, F.meanMatrix T S * g (t + 1) S = ρ * g t T)
    (hper : ∀ t, ∀ T ∈ U, g (t + H) T = g t T)
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {W : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => ∑ S, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n) atTop (𝓝 (W ω))) :
    {ω | W ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
        {ω | ∀ n, ∃ S, S ∈ U ∧ 0 < g n S ∧ generationVector z₀ n ω S ≠ 0} ∧
      ((∃ R, R ∈ U ∧ 0 < g 0 R ∧ z₀ R ≠ 0) →
        (offspringArrayLaw F.offspringMeasure).real {ω | W ω = 0} < 1) := by
  have hmap := map_forgetResidue F hH
  have hΨ := measurable_forgetResidue (V := V) hH
  -- the weights modulo the period
  have hmodH : ∀ T ∈ U, ∀ a, g (a % H) T = g a T := fun T hT a => by
    have hp : Function.Periodic (fun t => g t T) H := fun t => hper t T hT
    exact hp.map_mod_nat a
  -- a measurable version of the limit
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ, ∀ n ω,
      X n ω = ∑ S, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n := ⟨_, fun _ _ => rfl⟩
  have hXm : ∀ n, Measurable (X n) := fun n => by
    have e : X n = fun ω => ∑ S, (generationVector z₀ n ω S : ℝ) * g n S / ρ ^ n :=
      funext fun ω => hXdef n ω
    rw [e]
    exact Finset.measurable_sum _ fun S _ =>
      ((measurable_generationVector_real z₀ n S).mul_const _).div_const _
  have hWa : AEStronglyMeasurable W (offspringArrayLaw F.offspringMeasure) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hXm n).aestronglyMeasurable)
      (hW.mono fun ω h => h.congr fun n => (hXdef n ω).symm)
  obtain ⟨Wm, hWmm, hWae⟩ : ∃ Wm : (ℕ → V × ℕ → V → ℕ) → ℝ, Measurable Wm ∧
      W =ᵐ[offspringArrayLaw F.offspringMeasure] Wm :=
    ⟨hWa.mk W, hWa.stronglyMeasurable_mk.measurable, hWa.ae_eq_mk⟩
  have hWeq : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
      Tendsto (fun n => X n ω) atTop (𝓝 (Wm ω)) ∧ W ω = Wm ω := by
    filter_upwards [hW, hWae] with ω h e
    exact ⟨e ▸ h.congr fun n => (hXdef n ω).symm, e⟩
  -- the copy of the system by residues: its closed set, its eigenvector, its start
  obtain ⟨U', hU'⟩ : ∃ U' : Set (V × Fin H), ∀ q, q ∈ U' ↔ q.1 ∈ U :=
    ⟨{q | q.1 ∈ U}, fun _ => Iff.rfl⟩
  obtain ⟨v', hv'def⟩ : ∃ v' : V × Fin H → ℝ,
      ∀ q, v' q = U'.indicator (fun q => g q.2.val q.1) q := ⟨_, fun _ => rfl⟩
  have hv'in : ∀ q, q ∈ U' → v' q = g q.2.val q.1 := fun q hq => by
    rw [hv'def, Set.indicator_of_mem hq]
  have hv'out : ∀ q, q ∉ U' → v' q = 0 := fun q hq => by
    rw [hv'def, Set.indicator_of_notMem hq]
  have hv'nn : (0 : V × Fin H → ℝ) ≤ v' := fun q => by
    change (0 : ℝ) ≤ v' q
    by_cases hq : q ∈ U'
    · rw [hv'in q hq]
      exact hg _ _ ((hU' q).1 hq)
    · rw [hv'out q hq]
  have hcl' : ∀ p ∈ U', ∀ q, q ∉ U' → (depthUnrolledFin F hH).meanMatrix p q = 0 :=
    fun p hp q hq => by
      rw [meanMatrix_depthUnrolledFin]
      split_ifs
      · exact hcl p.1 ((hU' p).1 hp) q.1 fun h => hq ((hU' q).2 h)
      · rfl
  have hvm' : ∀ p ∈ U', ((depthUnrolledFin F hH).meanMatrix *ᵥ v') p = ρ * v' p := fun p hp => by
    have e : v' = {q : V × Fin H | q.1 ∈ U}.indicator fun q => g q.2.val q.1 := by
      rw [show {q : V × Fin H | q.1 ∈ U} = U' from Set.ext fun q => (hU' q).symm]
      exact funext hv'def
    rw [hv'in _ hp, e]
    exact meanMatrix_depthUnrolledFin_mulVec_of_periodic hH
      (fun T hT => by simpa only [Nat.zero_add] using hper 0 T hT) p
      (hcl p.1 ((hU' p).1 hp)) (hstep p.2.val p.1 ((hU' p).1 hp))
  have hz' : ∀ q, q ∉ U' → startAtZero hH z₀ q = 0 := fun q hq => by
    change (if q.2 = residueFin hH 0 then z₀ q.1 else 0) = 0
    split_ifs
    · exact hz q.1 fun h => hq ((hU' q).2 h)
    · rfl
  -- almost sure facts on the copy by residues
  have hpull : ∀ {p : (ℕ → V × ℕ → V → ℕ) → Prop},
      (∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, p ω) →
      ∀ᵐ ω' ∂offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure, p (forgetResidue hH ω') :=
    fun {p} h => ae_of_ae_map hΨ.aemeasurable (by rw [hmap]; exact h)
  have hdead := ae_generationVector_eq_zero_of_closed F.hasMeanMatrix_offspringMeasure hcl z₀ hz
  have hgen : ∀ᵐ ω' ∂offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure,
      ∀ n (q : V × Fin H), generationVector (startAtZero hH z₀) n ω' q =
        if q.2 = residueFin hH n then generationVector z₀ n (forgetResidue hH ω') q.1 else 0 := by
    filter_upwards [ae_forall_generationVector_depthUnrolledFin F hH] with ω' h
    exact generationVector_startAtZero hH z₀ h
  have hW' : ∀ᵐ ω' ∂offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure, Tendsto
      (fun n => (fun q => (generationVector (startAtZero hH z₀) n ω' q : ℝ)) ⬝ᵥ v' / ρ ^ n) atTop
      (𝓝 (Wm (forgetResidue hH ω'))) := by
    filter_upwards [hgen, hpull hWeq, hpull hdead] with ω' hG hT hD
    refine hT.1.congr fun n => ?_
    rw [hXdef]
    change ∑ S, (generationVector z₀ n (forgetResidue hH ω') S : ℝ) * g n S / ρ ^ n =
      (∑ q : V × Fin H, (generationVector (startAtZero hH z₀) n ω' q : ℝ) * v' q) / ρ ^ n
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_eq_single (residueFin hH n)]
    · rw [hG n (S, residueFin hH n), if_pos rfl]
      change (generationVector z₀ n (forgetResidue hH ω') S : ℝ) * g n S / ρ ^ n =
        (generationVector z₀ n (forgetResidue hH ω') S : ℝ) * v' (S, residueFin hH n) / ρ ^ n
      by_cases hS : S ∈ U
      · rw [hv'in _ ((hU' (S, residueFin hH n)).2 hS)]
        change _ = (generationVector z₀ n (forgetResidue hH ω') S : ℝ) * g (n % H) S / ρ ^ n
        rw [hmodH S hS]
      · rw [hD n S hS, Nat.cast_zero, zero_mul, zero_mul]
    · intro t _ ht
      rw [hG n (S, t), if_neg ht, Nat.cast_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨hZ1, hZ2⟩ :=
    limit_ne_zero_ae_eq_and_prob_lt_one (F := depthUnrolledFin F hH) hρ hv'nn hcl' hv'out hvm'
    (startAtZero hH z₀) hz' hW'
  -- the sets are measurable
  have hAm : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ | Wm ω ≠ 0} :=
    hWmm (measurableSet_singleton (0 : ℝ)).compl
  have hA0m : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ | Wm ω = 0} :=
    hWmm (measurableSet_singleton (0 : ℝ))
  have hBm : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ |
      ∀ n, ∃ S, S ∈ U ∧ 0 < g n S ∧ generationVector z₀ n ω S ≠ 0} := by
    simpa only [and_assoc] using
      measurableSet_forall_exists_generationVector_ne_zero z₀ fun n S => S ∈ U ∧ 0 < g n S
  -- the survival sets of the copy and of the system
  have hsurv : ∀ᵐ ω' ∂offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure,
      ((∀ n, ∃ q, 0 < v' q ∧ generationVector (startAtZero hH z₀) n ω' q ≠ 0) ↔
        ∀ n, ∃ S, S ∈ U ∧ 0 < g n S ∧ generationVector z₀ n (forgetResidue hH ω') S ≠ 0) := by
    filter_upwards [hgen] with ω' hG
    refine forall_congr' fun n => ⟨fun ⟨q, hq, hne⟩ => ?_, fun ⟨S, hS, hpos, hne⟩ => ?_⟩
    · have hph : q.2 = residueFin hH n := by
        by_contra hcon
        exact hne (by rw [hG n q, if_neg hcon])
      rw [hG n q, if_pos hph] at hne
      have hqU : q ∈ U' := by_contra fun h => (ne_of_gt hq) (hv'out q h)
      have hS : q.1 ∈ U := (hU' q).1 hqU
      rw [hv'in q hqU, hph] at hq
      refine ⟨q.1, hS, ?_, hne⟩
      rw [← hmodH q.1 hS n]
      exact hq
    · refine ⟨(S, residueFin hH n), ?_, ?_⟩
      · rw [hv'in _ ((hU' (S, residueFin hH n)).2 hS)]
        change 0 < g (n % H) S
        rw [hmodH S hS]
        exact hpos
      · rw [hG n (S, residueFin hH n), if_pos rfl]
        exact hne
  have hpre : (forgetResidue hH) ⁻¹' {ω | Wm ω ≠ 0}
      =ᵐ[offspringArrayLaw (depthUnrolledFin F hH).offspringMeasure]
      (forgetResidue hH) ⁻¹' {ω | ∀ n, ∃ S, S ∈ U ∧ 0 < g n S ∧ generationVector z₀ n ω S ≠ 0} := by
    filter_upwards [hZ1, hsurv] with ω' h1 h2
    exact h1.trans (propext h2)
  have hAB : {ω : ℕ → V × ℕ → V → ℕ | Wm ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | ∀ n, ∃ S, S ∈ U ∧ 0 < g n S ∧ generationVector z₀ n ω S ≠ 0} := by
    rw [← hmap]
    rw [ae_eq_set] at hpre ⊢
    rw [Measure.map_apply hΨ (hAm.diff hBm), Measure.map_apply hΨ (hBm.diff hAm)]
    exact hpre
  have hWW : {ω : ℕ → V × ℕ → V → ℕ | W ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | Wm ω ≠ 0} := by
    filter_upwards [hWeq] with ω h
    change (W ω ≠ 0) = (Wm ω ≠ 0)
    rw [h.2]
  refine ⟨hWW.trans hAB, fun ⟨R, hRU, hgR, hzR⟩ => ?_⟩
  have h0 : {ω : ℕ → V × ℕ → V → ℕ | W ω = 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | Wm ω = 0} := by
    filter_upwards [hWeq] with ω h
    change (W ω = 0) = (Wm ω = 0)
    rw [h.2]
  rw [measureReal_congr h0, ← hmap, map_measureReal_apply hΨ hA0m]
  refine hZ2 ⟨(R, residueFin hH 0), ?_, ?_⟩
  · rw [hv'in _ ((hU' (R, residueFin hH 0)).2 hRU)]
    change 0 < g (0 % H) R
    rw [Nat.zero_mod]
    exact hgR
  · change (if residueFin hH 0 = residueFin hH 0 then z₀ R else 0) ≠ 0
    rw [if_pos rfl]
    exact hzR

/-- A sum over one period of a sequence of period `H` does not depend on where the period
starts. -/
private theorem sum_range_add_of_periodic {M : Type*} [AddCancelCommMonoid M] {f : ℕ → M} {H : ℕ}
    (hf : Function.Periodic f H) (c : ℕ) :
    ∑ t ∈ Finset.range H, f (t + c) = ∑ t ∈ Finset.range H, f t := by
  induction c with
  | zero => simp only [Nat.add_zero]
  | succ c ih =>
    have h := (Finset.sum_range_succ' (fun t => f (t + c)) H).symm.trans
      (Finset.sum_range_succ (fun t => f (t + c)) H)
    rw [Nat.add_comm H, hf, Nat.zero_add] at h
    rw [← ih, ← add_right_cancel h]
    exact Finset.sum_congr rfl fun t _ => by rw [Nat.add_right_comm, Nat.add_assoc]

omit [DecidableEq V] in
/-- **The zero sets of the limits along the turned vectors.** `F` is a probabilistic polynomial
system, `ρ > 1`, `U` a set of types closed under the mean matrix, the start lies in `U`, and `g t`
are vectors, nonnegative on `U`, with `M g t = ρ g (t + 1)` and `g (t + H) = g t` on `U`. For
`r < H` let the generations `n` paired with `g (r + (H - 1) n)`, over `ρ ^ n`, converge almost
surely to `W r`. Then almost surely some `W r`, `r < H`, is nonzero exactly when every generation
holds a type of `U` where `∑ t < H, g t` is positive; and the `W r`, `r < H`, are all zero with
probability below one when the start holds such a type. -/
theorem exists_lt_limit_ne_zero_ae_eq_of_periodic {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ}
    {g : ℕ → V → ℝ} {U : Set V} (hg : ∀ t, ∀ T ∈ U, 0 ≤ g t T)
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0)
    (hstep : ∀ t, ∀ T ∈ U, ∑ S, F.meanMatrix T S * g t S = ρ * g (t + 1) T)
    (hper : ∀ t, ∀ T ∈ U, g (t + H) T = g t T)
    (z₀ : V → ℕ) (hz : ∀ R, R ∉ U → z₀ R = 0) {W : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hW : ∀ r < H, ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => ∑ S, (generationVector z₀ n ω S : ℝ) * g (r + (H - 1) * n) S / ρ ^ n) atTop
      (𝓝 (W r ω))) :
    {ω | ∃ r < H, W r ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
        {ω | ∀ n, ∃ S, S ∈ U ∧ 0 < ∑ t ∈ Finset.range H, g t S ∧
          generationVector z₀ n ω S ≠ 0} ∧
      ((∃ R, R ∈ U ∧ 0 < ∑ t ∈ Finset.range H, g t R ∧ z₀ R ≠ 0) →
        (offspringArrayLaw F.offspringMeasure).real {ω | ∀ r < H, W r ω = 0} < 1) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hsum : ∀ T ∈ U, ∀ c,
      ∑ t ∈ Finset.range H, g (t + c) T = ∑ t ∈ Finset.range H, g t T := fun T hT c =>
    sum_range_add_of_periodic (f := fun t => g t T) (fun t => hper t T hT) c
  obtain ⟨v, hv⟩ : ∃ v : V → ℝ, v = U.indicator fun S => ∑ t ∈ Finset.range H, g t S := ⟨_, rfl⟩
  have hvin : ∀ T ∈ U, v T = ∑ t ∈ Finset.range H, g t T := fun T hT => by
    rw [hv, Set.indicator_of_mem hT]
  have hvout : ∀ T, T ∉ U → v T = 0 := fun T hT => by rw [hv, Set.indicator_of_notMem hT]
  have hvnn : (0 : V → ℝ) ≤ v := fun T => by
    change (0 : ℝ) ≤ v T
    by_cases hT : T ∈ U
    · rw [hvin T hT]
      exact Finset.sum_nonneg fun t _ => hg t T hT
    · rw [hvout T hT]
  have hvm : ∀ T ∈ U, (F.meanMatrix *ᵥ v) T = ρ * v T := fun T hT => by
    change ∑ S, F.meanMatrix T S * v S = ρ * v T
    have e : ∀ S, F.meanMatrix T S * v S =
        ∑ t ∈ Finset.range H, F.meanMatrix T S * g t S := fun S => by
      by_cases hS : S ∈ U
      · rw [hvin S hS, Finset.mul_sum]
      · simp only [hcl T hT S hS, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun S _ => e S, Finset.sum_comm, hvin T hT, ← hsum T hT 1,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hstep t T hT
  have hdead := ae_generationVector_eq_zero_of_closed F.hasMeanMatrix_offspringMeasure hcl z₀ hz
  have hWall : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ r < H, Tendsto
      (fun n => ∑ S, (generationVector z₀ n ω S : ℝ) * g (r + (H - 1) * n) S / ρ ^ n) atTop
      (𝓝 (W r ω)) := by
    simp only [ae_all_iff]
    exact hW
  have hWnn : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ r ∈ Finset.range H, 0 ≤ W r ω := by
    filter_upwards [hWall, hdead] with ω h hd r hr
    refine ge_of_tendsto' (h r (Finset.mem_range.1 hr)) fun n =>
      Finset.sum_nonneg fun S _ => div_nonneg ?_ (pow_pos hρ0 n).le
    by_cases hS : S ∈ U
    · exact mul_nonneg (Nat.cast_nonneg _) (hg _ S hS)
    · rw [hd n S hS, Nat.cast_zero, zero_mul]
  have hlim : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop
      (𝓝 (∑ r ∈ Finset.range H, W r ω)) := by
    filter_upwards [hWall, hdead] with ω h hd
    refine (tendsto_finsetSum (Finset.range H) fun r hr =>
      h r (Finset.mem_range.1 hr)).congr fun n => ?_
    rw [Finset.sum_comm]
    simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ U
    · rw [hvin S hS, ← hsum S hS ((H - 1) * n), Finset.mul_sum, Finset.sum_div]
    · simp [hd n S hS]
  obtain ⟨hae, hlt⟩ := limit_ne_zero_ae_eq_and_prob_lt_one (F := F) hρ hvnn hcl hvout hvm z₀ hz hlim
  have h0 : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
      (∑ r ∈ Finset.range H, W r ω = 0 ↔ ∀ r < H, W r ω = 0) := by
    filter_upwards [hWnn] with ω h
    rw [Finset.sum_eq_zero_iff_of_nonneg h]
    simp only [Finset.mem_range]
  have hpos : ∀ S, 0 < v S ↔ S ∈ U ∧ 0 < ∑ t ∈ Finset.range H, g t S := fun S => by
    by_cases hS : S ∈ U
    · rw [hvin S hS, and_iff_right hS]
    · simp [hvout S hS, hS]
  refine ⟨?_, fun ⟨R, hRU, hgR, hzR⟩ => ?_⟩
  · filter_upwards [hae, h0] with ω h1 h2
    have h1' : (∑ r ∈ Finset.range H, W r ω ≠ 0) =
        ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0 := h1
    refine propext (Iff.trans ?_ ((Iff.of_eq h1').trans (forall_congr' fun n =>
      exists_congr fun S => by rw [hpos, and_assoc])))
    rw [Ne, h2]
    simp only [not_forall, exists_prop]
    exact Iff.rfl
  · have h1 : {ω | ∀ r < H, W r ω = 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
        {ω | ∑ r ∈ Finset.range H, W r ω = 0} := by
      filter_upwards [h0] with ω h
      exact propext h.symm
    rw [measureReal_congr h1]
    exact hlt ⟨R, (hpos R).2 ⟨hRU, hgR⟩, hzR⟩

end

end MultitypeGaltonWatson
