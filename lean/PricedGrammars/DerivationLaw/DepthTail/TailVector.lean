/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DecayScale
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses

/-!
# The tail vector at a critical height

For a probabilistic system of spectral radius at most one with a branching production in every
critical class, this module defines the tail vector at critical height `k + 1`, proves that it
exists and is fixed by the mean matrix at the rules of critical height at most `k + 1`, and
deduces the limit of the law of generation `m` given that generation `n` is not empty, pointwise
and in total variation.

## Main results

* `PricedGrammars.DepthTail.IsTailVector` — the tail vector at critical height `k + 1`.
* `PricedGrammars.DepthTail.exists_isTailVector` — it exists for every `k`.
* `PricedGrammars.DepthTail.IsTailVector.mulVec_apply` — it is fixed by the mean matrix at the
  rules of critical height at most `k + 1`.
* `PricedGrammars.DepthTail.IsTailVector.tendsto_cond_generationVector`,
  `PricedGrammars.DepthTail.IsTailVector.tendsto_tsum_abs_cond_generationVector` — generation `m`
  given that generation `n` is not empty.

## Modeling decisions

* The index `k` is one less than the critical height at which the vector is positive.
* The tail is normalised by the decay scale `(n + 1) ^ (-(1/2)^k)`.

## Scope

* Finite probabilistic systems. The vector is characterised by limits of the depth tail; its
  values are not computed here.
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory ProbabilityTheory MultitypeGaltonWatson
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **The tail vector at critical height `k + 1`** of a polynomial system `𝔉`: a nonnegative `κ`
such that at every rule `S` of critical height at most `k + 1` the depth tail `1 - 𝔉^n(0)_S` over
`(n + 1) ^ (-(1/2)^k)` tends to `κ S`, and that is positive exactly at critical height `k + 1`. -/
structure IsTailVector (F : MonotonePolySystem V) (k : ℕ) (κ : V → ℝ) : Prop where
  /-- The vector is nonnegative. -/
  nonneg : ∀ S, 0 ≤ κ S
  /-- The limit at every rule of critical height at most `k + 1`. -/
  tendsto : ∀ S, ruleHeight F.meanMatrix S ≤ k + 1 →
    Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / Real.decayScale ((1 / 2 : ℝ) ^ k) n) atTop
      (𝓝 (κ S))
  /-- The vector is positive exactly at the rules of critical height `k + 1`. -/
  pos_iff : ∀ S, 0 < κ S ↔ k + 1 ≤ ruleHeight F.meanMatrix S ∧ ruleHeight F.meanMatrix S ≤ k + 1

open scoped Classical in
/-- A tail vector exists for every `k`, for a probabilistic system, when the spectral radius is at
most one and every critical class has a branching production. -/
theorem exists_isTailVector (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) (k : ℕ) : ∃ κ, IsTailVector F k κ := by
  have h : ∀ R, ruleHeight F.meanMatrix R ≤ k + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
      Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n) atTop
        (𝓝 κ) ∧
      (0 < κ ↔ k + 1 ≤ ruleHeight F.meanMatrix R) := hasTailLimitsAt hF hrad hBR k
  choose! g hg0 hg hgiff using h
  refine ⟨fun S => if k + 2 ≤ ruleHeight F.meanMatrix S then 0 else g S, fun S => ?_, fun S hS =>
      ?_,
    fun S => ?_⟩
  · show 0 ≤ if k + 2 ≤ ruleHeight F.meanMatrix S then 0 else g S
    split_ifs with hS
    · exact le_rfl
    · exact hg0 S (by omega)
  · show Tendsto _ atTop (𝓝 (if k + 2 ≤ ruleHeight F.meanMatrix S then 0 else g S))
    rw [if_neg (by omega)]
    exact hg S hS
  · show (0 < if k + 2 ≤ ruleHeight F.meanMatrix S then 0 else g S) ↔ _
    by_cases hS : k + 2 ≤ ruleHeight F.meanMatrix S
    · rw [if_pos hS]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => by omega⟩
    · rw [if_neg hS]
      exact ⟨fun h => ⟨(hgiff S (by omega)).1 h, by omega⟩,
        fun h => (hgiff S (by omega)).2 h.1⟩

/-- The tail vector is positive exactly at critical height `k + 1`. -/
theorem IsTailVector.pos_iff_ruleHeight_eq {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) (S : V) :
    0 < κ S ↔ ruleHeight F.meanMatrix S = k + 1 :=
  (hκ.pos_iff S).trans (by omega)

/-- **The tail vector is fixed by the mean matrix at the rules of critical height at most `k + 1`**:
`(M κ)_R = κ_R`. Here the system is probabilistic. -/
theorem IsTailVector.mulVec_apply (hF : F.IsProbabilistic) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector F k κ) {R : V} (hR : ruleHeight F.meanMatrix R ≤ k + 1) :
    (F.meanMatrix *ᵥ κ) R = κ R := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = Real.decayScale ((1 / 2 : ℝ) ^ k) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n => by rw [hs]; exact Real.decayScale_pos _ n
  have hsl : Tendsto s atTop (𝓝 0) := by
    rw [hs]; exact Real.tendsto_decayScale_zero (pow_pos one_half_pos k)
  have h1 : Tendsto (fun n => (1 - F.evalReal^[n + 1] 0 R) / s n) atTop (𝓝 (κ R)) := by
    have ha := (hκ.tendsto R hR).comp (tendsto_add_atTop_nat 1)
    have hb := ha.mul (Real.tendsto_decayScale_succ_div ((1 / 2 : ℝ) ^ k))
    rw [mul_one] at hb
    refine hb.congr fun n => ?_
    simp only [Function.comp_apply, hs]
    have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) (n + 1)).ne'
    have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
    field_simp
  have hexp : ∀ n, 1 - F.evalReal^[n + 1] 0 R = ∑ i, F.coeff R i *
      (1 - ∏ S, (1 - (1 - F.evalReal^[n] 0 S)) ^ F.exponent R i S) := by
    intro n
    rw [Function.iterate_succ_apply']
    have he : F.evalReal (F.evalReal^[n] 0) R =
        ∑ i, F.coeff R i * ∏ S, F.evalReal^[n] 0 S ^ F.exponent R i S := rfl
    have hc := IsProbabilistic.sum_coeff_eq_one hF R
    rw [he]
    calc 1 - ∑ i, F.coeff R i * ∏ S, F.evalReal^[n] 0 S ^ F.exponent R i S
        = ∑ i, F.coeff R i - ∑ i, F.coeff R i * ∏ S, F.evalReal^[n] 0 S ^ F.exponent R i S := by
          rw [hc]
      _ = ∑ i, F.coeff R i * (1 - ∏ S, (1 - (1 - F.evalReal^[n] 0 S)) ^ F.exponent R i S) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [sub_sub_cancel]
          ring
  have h2 : Tendsto (fun n => (1 - F.evalReal^[n + 1] 0 R) / s n) atTop
      (𝓝 (∑ i, F.coeff R i * ∑ S, (F.exponent R i S : ℝ) * κ S)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (F.Monomial R)) fun i _ =>
      (show Tendsto (fun n => F.coeff R i *
          ((1 - ∏ S, (1 - (1 - F.evalReal^[n] 0 S)) ^ F.exponent R i S) / s n)) atTop
          (𝓝 (F.coeff R i * ∑ S, (F.exponent R i S : ℝ) * κ S)) from by
        rcases (F.coeff_nonneg R i).eq_or_lt with h0 | hi
        · rw [← h0]; simp
        · have hlim : ∀ S ∈ Finset.univ, F.exponent R i S ≠ 0 →
              Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 (κ S)) := fun S _ hS => by
            have := hκ.tendsto S
              (Nat.le_of_lt_succ (ruleHeight_lt_of_apply_ne_zero F.meanMatrix_nonneg (k := k + 2)
                  (by omega)
                (meanMatrix_pos_of_exponent_ne_zero hi hS).ne'))
            rwa [← hs] at this
          simp only [sub_sub_cancel]
          exact (Finset.tendsto_one_sub_prod_pow_div Finset.univ
            (y := fun S n => F.evalReal^[n] 0 S) (F.exponent R i)
            (fun S hS hne => tendsto_one_of_tendsto_one_sub_div hs0 hsl (hlim S hS hne))
            hlim).const_mul _)
    refine h.congr fun n => ?_
    rw [hexp, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [tendsto_nhds_unique h1 h2]
  simp only [Matrix.mulVec, dotProduct]
  have hm : ∀ S, F.meanMatrix R S = ∑ i, F.coeff R i * (F.exponent R i S : ℝ) := fun S => rfl
  simp only [hm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => by ring

/-- The powers of the mean matrix fix the tail vector at the rules of critical height at most
`k + 1`. Here the system is probabilistic. -/
theorem IsTailVector.pow_mulVec_apply (hF : F.IsProbabilistic) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector F k κ) (m : ℕ) :
    ∀ {R : V}, ruleHeight F.meanMatrix R ≤ k + 1 → ((F.meanMatrix ^ m) *ᵥ κ) R = κ R := by
  induction m with
  | zero => intro R _; simp
  | succ m ih =>
    intro R hR
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← hκ.mulVec_apply hF hR]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : F.meanMatrix R S = 0
    · rw [hS, zero_mul, zero_mul]
    · have := ih
        (Nat.le_of_lt_succ (ruleHeight_lt_of_apply_ne_zero F.meanMatrix_nonneg (k := k + 2) (by
            omega) hS))
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this]

/-- **Generation `m` given that generation `n` is not empty, pointwise.** From one individual at a
rule `R` with `κ_R > 0` (critical height `k + 1`): `ℙ(Z m = j | Z n ≠ 0) → ⟨j, κ⟩ ℙ(Z m = j) / κ R`.
Here `κ` is the tail vector at critical height `k + 1` and every offspring measure is a probability
law. -/
theorem IsTailVector.tendsto_cond_generationVector
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector F k κ) (R : V) (hR : 0 < κ R) (m : ℕ) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) m ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) m ω = j} / κ R)) := by
  have hMnn : ∀ a b, 0 ≤ F.meanMatrix a b := F.meanMatrix_nonneg
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hRd := ((hκ.pos_iff R).1 hR).2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (offspringArrayLaw F.offspringMeasure).real
      {ω | generationVector (Pi.single R 1) m ω = j} := ⟨_, rfl⟩
  rw [← hp]
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = Real.decayScale ((1 / 2 : ℝ) ^ k) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n => by rw [hs]; exact Real.decayScale_pos _ n
  have hsl : Tendsto s atTop (𝓝 0) := by
    rw [hs]; exact Real.tendsto_decayScale_zero (pow_pos one_half_pos k)
  have hid : ∀ i, ((offspringArrayLaw F.offspringMeasure)[|{ω |
      generationVector (Pi.single R 1) (i + m) ω ≠ 0}]).real
      {ω | generationVector (Pi.single R 1) m ω = j} =
      p * (1 - ∏ S, (1 - (1 - F.evalReal^[i] 0 S)) ^ j S) / (1 - F.evalReal^[i + m] 0 R) := by
    intro i
    rw [measureReal_cond_generationVector_eq _ R (Nat.le_add_left m i) j, Nat.add_sub_cancel, hg,
      ← hp]
    simp only [sub_sub_cancel]
  rw [← tendsto_add_atTop_iff_nat m]
  by_cases hp0 : p = 0
  · rw [hp0, mul_zero, zero_div]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [hid, hp0, zero_mul, zero_div]
  · have hsupp : ∀ S, j S ≠ 0 → ruleHeight F.meanMatrix S ≤ k + 1 := by
      intro S hjS
      have hpos : (F.meanMatrix ^ m) R S ≠ 0 := by
        intro h0
        apply hp0
        have hi := integral_generationVector_single F.hasMeanMatrix_offspringMeasure R m S
        rw [h0, integral_eq_zero_iff_of_nonneg (fun ω => Nat.cast_nonneg _)
          (integrable_generationVector F.hasMeanMatrix_offspringMeasure _ m S)] at hi
        have hae : ∀ᵐ ω ∂(offspringArrayLaw F.offspringMeasure),
            generationVector (Pi.single R 1) m ω ≠ j := by
          filter_upwards [hi] with ω hω hj
          apply hjS
          have h1 : (generationVector (Pi.single R 1) m ω S : ℝ) = 0 := hω
          rw [hj] at h1
          exact_mod_cast h1
        have hnull : (offspringArrayLaw F.offspringMeasure)
            {ω | generationVector (Pi.single R 1) m ω = j} = 0 := by
          have := ae_iff.1 hae
          simpa using this
        rw [hp, measureReal_def, hnull, ENNReal.toReal_zero]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        rw [pow_zero, Matrix.one_apply] at hpos
        have hRS : R = S := by
          by_contra h
          exact hpos (if_neg h)
        exact hRS ▸ hRd
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        exact (ruleHeight_le_of_reachable hMnn (reachable_of_pow_succ_pos (lt_of_le_of_ne
          (Matrix.pow_apply_nonneg hMnn _ _ _) (Ne.symm hpos)))).trans hRd
    have hlimS : ∀ S ∈ Finset.univ, j S ≠ 0 →
        Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 (κ S)) := fun S _ hS => by
      have := hκ.tendsto S (hsupp S hS)
      rwa [← hs] at this
    have hnum : Tendsto (fun n => (1 - ∏ S, (1 - (1 - F.evalReal^[n] 0 S)) ^ j S) / s n) atTop
        (𝓝 (∑ S, (j S : ℝ) * κ S)) := by
      simp only [sub_sub_cancel]
      exact Finset.tendsto_one_sub_prod_pow_div Finset.univ j
        (fun S hS hne => tendsto_one_of_tendsto_one_sub_div hs0 hsl (hlimS S hS hne)) hlimS
    have hden : Tendsto (fun i => (1 - F.evalReal^[i + m] 0 R) / s i) atTop (𝓝 (κ R)) := by
      have ha := (hκ.tendsto R hRd).comp (tendsto_add_atTop_nat m)
      have hb := ha.mul (Real.tendsto_decayScale_add_div ((1 / 2 : ℝ) ^ k) m)
      rw [mul_one] at hb
      refine hb.congr fun n => ?_
      simp only [Function.comp_apply, hs]
      have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) (n + m)).ne'
      have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
      field_simp
    have h := ((tendsto_const_nhds (x := p)).mul hnum).div hden hR.ne'
    have hlim : p * (∑ S, (j S : ℝ) * κ S) / κ R = ((fun S => (j S : ℝ)) ⬝ᵥ κ) * p / κ R := by
      rw [dotProduct, mul_comm]
    rw [← hlim]
    refine h.congr fun i => ?_
    simp only [Pi.div_apply]
    rw [hid, ← mul_div_assoc, div_div_div_cancel_right₀ (hs0 i).ne']

/-- **Generation `m` given that generation `n` is not empty, in total variation.** At a rule `R`
with `κ_R > 0`, the law of `Z m` given `Z n ≠ 0` converges in `ℓ¹` to `j ↦ ⟨j, κ⟩ ℙ(Z m = j) / κ R`.
Here the system is probabilistic and `κ` is the tail vector at critical height `k + 1`. -/
theorem IsTailVector.tendsto_tsum_abs_cond_generationVector
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (hF : F.IsProbabilistic) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector F k κ) (R : V) (hR : 0 < κ R) (m : ℕ) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) m ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) m ω = j} / κ R|) atTop (𝓝 0) := by
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hRd := ((hκ.pos_iff R).1 hR).2
  set P := offspringArrayLaw F.offspringMeasure
  set b : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
    P.real {ω | generationVector (Pi.single R 1) m ω = j} / κ R
  set a : ℕ → (V → ℕ) → ℝ := fun n j =>
    (P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
      {ω | generationVector (Pi.single R 1) m ω = j}
  have hb : HasSum b 1 := by
    have h := (hasSum_dotProduct_mul_measureReal_generationVector (F := F) R κ m).div_const (κ R)
    rwa [hκ.pow_mulVec_apply hF m hRd, div_self hR.ne'] at h
  have hb0 : ∀ j, 0 ≤ b j := fun j => div_nonneg (mul_nonneg
    (Finset.sum_nonneg fun S _ => mul_nonneg (j S).cast_nonneg (hκ.nonneg S)) measureReal_nonneg)
    hR.le
  have hpos : ∀ᶠ n in atTop,
      P {ω | generationVector (Pi.single R 1) n ω ≠ 0} ≠ 0 := by
    filter_upwards [(hκ.tendsto R hRd).eventually (lt_mem_nhds hR)] with n hn
    have hy : 0 < 1 - F.evalReal^[n] 0 R := by
      by_contra hcon
      have : (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (Real.decayScale_pos _ n).le
      linarith
    intro h0
    have := measureReal_generationVector_ne_zero_single F.offspringMeasure R n
    rw [measureReal_def, h0, ENNReal.toReal_zero, hg] at this
    linarith
  have ha : ∀ᶠ n in atTop, HasSum (a n) 1 := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := P) hn
    have hs : ∀ j : V → ℕ, MeasurableSet {ω | generationVector (Pi.single R 1) m ω = j} :=
      fun j => measurable_generationVector _ m (measurableSet_singleton j)
    have hd : Pairwise (Function.onFun Disjoint
        fun j : V → ℕ => {ω | generationVector (Pi.single R 1) m ω = j}) :=
      fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
    have hU : (⋃ j : V → ℕ, {ω | generationVector (Pi.single R 1) m ω = j}) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector (Pi.single R 1) m ω, rfl⟩
    have h := hasSum_integral_iUnion (μ := P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}])
      hs hd (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [hU, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact h
  have hmax : Tendsto (fun n => ∑' j, max (b j - a n j) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n j => max (b j - a n j) 0)
      (g := fun _ => 0) hb.summable (fun j => by
        have h := ((tendsto_const_nhds (x := b j)).sub
          (tendsto_cond_generationVector hκ R hR m j)).max
            (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [b, a, P] using h)
      (Eventually.of_forall fun n j => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ measureReal_nonneg) (hb0 j))
    simpa using h
  have habs : ∀ x y : ℝ, |x - y| = x - y + 2 * max (y - x) 0 := fun x y => by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have h2 := hmax.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ha] with n hn
  have hsm : Summable fun j => max (b j - a n j) 0 :=
    hb.summable.of_nonneg_of_le (fun _ => le_max_right _ _) fun j =>
      max_le (sub_le_self _ measureReal_nonneg) (hb0 j)
  have h := (hn.sub hb).add (hsm.hasSum.mul_left 2)
  rw [sub_self, zero_add] at h
  refine (h.tsum_eq.symm.trans (tsum_congr fun j => (habs _ _).symm)).symm.trans ?_ |>.symm
  rfl

end PricedGrammars.DepthTail
