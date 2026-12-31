/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.YaglomCore
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuityPi

/-!
# Yaglom's limit at a periodic mean matrix, along the residue classes

A critical multitype process with an irreducible mean matrix of period `h` lives, after `n`
generations from one individual of type `R₀`, on the cyclic class `c R₀ + n`. Given survival,
`Z n / n` is therefore read along the generations of one residue. This module proves the exponential
limit along each residue class, for every weighting and for the vector itself.

## Main results

* `tendsto_integral_cond_exp_cyclicClass` — the Laplace transform of `⟨Z n, w⟩ / n` given survival,
  along the residue classes.
* `tendsto_cond_inv_natCast_smul_generationVector_residue` — the limit law of `Z n / n` given
  survival, in vector form.

## Modeling decisions

* The cyclic classes are a `Matrix.IsCyclicClassMap` `c` with values in `ZMod h`.
* `u`, `v` are positive left and right fixed vectors of the mean matrix with `u ⬝ v = 1`.

## Scope

* Finite type sets, irreducible mean matrix with positive fixed vectors, and a monomial of positive
  coefficient and degree at least two; the process starts from one individual.

## Tags

Yaglom theorem, multitype branching, periodic, cyclic classes
-/

@[expose] public section

open Matrix Filter MonotonePolySystem ProbabilityTheory MeasureTheory
open scoped Topology

namespace MultitypeGaltonWatson

section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

/-- Almost surely generation `n` from one individual of type `R₀` has no individual outside the
cyclic class `c R₀ + n`. Here the system `F` is probabilistic, its mean matrix is irreducible and
`c` is a cyclic class map of it modulo `h`. -/
theorem ae_generationVector_eq_zero_of_cyclicClass (hM : F.meanMatrix.IsIrreducible) {i₀ : V}
    {h : ℕ}
    {c : V → ZMod h} (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) (R₀ : V) (n : ℕ) {S : V}
    (hS : c S ≠ c R₀ + n) :
    ∀ᵐ ω ∂(offspringArrayLaw F.offspringMeasure), generationVector (Pi.single R₀ 1) n ω S = 0 := by
  have h0 : (F.meanMatrix ^ n) R₀ S = 0 := by
    by_contra hne
    exact hS (hc.pow_apply_pos hM (lt_of_le_of_ne
      (Matrix.pow_apply_nonneg hM.nonneg _ _ _) (Ne.symm hne)))
  have hi := integral_generationVector_single F.hasMeanMatrix_offspringMeasure R₀ n S
  rw [h0, integral_eq_zero_iff_of_nonneg (fun ω => Nat.cast_nonneg _)
    (integrable_generationVector F.hasMeanMatrix_offspringMeasure _ n S)] at hi
  filter_upwards [hi] with ω hω
  have hω' : (generationVector (Pi.single R₀ 1) n ω S : ℝ) = 0 := hω
  exact_mod_cast hω'

/-- **Yaglom's law in every direction at a periodic mean matrix, along the residue classes**
(Laplace form). For a weighting `w ≥ 0` and `t ≥ 0`, along the `n` with `c R₀ + n = j`,
`𝔼[exp (-t ⟨Z n, w⟩ / n) | Z n ≠ 0] → 1 / (1 + t θ B)`, `θ = h ∑_{c S = j} u_S w_S`,
`B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. Here the system `F` is probabilistic, its mean matrix is irreducible of
period `h` with cyclic classes `c`, `u` and `v` are positive left and right fixed vectors of it with
`u ⬝ v = 1`, some monomial of positive coefficient has degree at least two, and the process starts
from one individual of type `R₀`. -/
theorem tendsto_integral_cond_exp_cyclicClass (hM : F.meanMatrix.IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} (hu : ∀ R, 0 < u R)
    (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v)
    (huv : u ⬝ᵥ v = 1) (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (j : ZMod h) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      (atTop ⊓ 𝓟 {n : ℕ | c R₀ + n = j})
      (𝓝 (1 / (1 + t * (h * ∑ S, if c S = j then u S * w S else 0) *
        (u ⬝ᵥ F.hessianOne v / 2)))) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hum' : u ᵥ* F.meanMatrix = (1 : ℝ) • u := by rw [hum, one_smul]
  have hvm' : F.meanMatrix *ᵥ v = (1 : ℝ) • v := by rw [hvm, one_smul]
  set θ : ℝ := h * ∑ S, if c S = j then u S * w S else 0 with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun S _ => by
    split_ifs <;> [exact mul_nonneg (hu S).le (hw S); rfl])
  set w' : V → ℝ := fun S => if c S = j then w S else θ * v S with hw'
  have hw'0 : ∀ S, 0 ≤ w' S := fun S => by
    simp only [hw']; split_ifs <;> [exact hw S; exact mul_nonneg hθ0 (hv S).le]
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  have hcls : ∀ i, (h : ℝ) * ∑ S, (if c S = i then u S * (t * w' S) else 0) = t * θ := fun i => by
    by_cases hij : i = j
    · subst hij
      rw [hθ, mul_left_comm, Finset.mul_sum (a := t)]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : c S = i <;> simp [hw', hS]; ring
    · have e := IsIrreducible.period_mul_sum_cyclicClass_eq_one hM hc one_pos hum' hvm' huv i
      calc _ = t * θ * (h * ∑ S, (if c S = i then u S * v S else 0)) := by
            rw [mul_left_comm (t * θ), Finset.mul_sum (a := t * θ)]
            congr 1
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : c S = i <;> simp [hw', hS, hij]; ring
        _ = t * θ := by rw [e, mul_one]
  have hpow : ∀ S, Tendsto (fun m : ℕ => (F.meanMatrix ^ (h * m) *ᵥ (t • w')) S) atTop
      (𝓝 (t * θ * v S)) := fun S => by
    have e :=
      IsIrreducible.tendsto_pow_period_mul_apply hM hper hc hu hv one_pos hum' hvm' huv hcls S
    simp only [one_pow, inv_one, one_mul] at e
    exact e
  set z : ℕ → V → ℝ := fun n S => 1 - Real.exp (-(t * w' S) / n) with hz
  have hz0 : ∀ n S, 0 ≤ z n S := fun n S => sub_nonneg.2 (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hw'0 S))) (Nat.cast_nonneg n)))
  have hGS : ∀ N S, Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (F.evalReal)^[N] (1 - z n) S)) atTop
      (𝓝 ((F.meanMatrix ^ N *ᵥ (t • w')) S)) := fun N S ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] using
      tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_evalReal_one_sub_pow hF
        (Eventually.of_forall hz0) (tendsto_natCast_smul_one_sub_exp_neg_div t w') N) S
  have hY := tendsto_mul_one_sub_iterate_evalReal_one_sub_of_bounds hF hM hu hv hum hvm huv hnl
    (mul_nonneg ht hθ0) (z := z) (Eventually.of_forall fun n S =>
      ⟨hz0 n S, sub_le_self _ (Real.exp_pos _).le⟩)
    (fun c' _ hc' ↦ by
      obtain ⟨N, hN⟩ := (eventually_all.2 fun S ↦ (hpow S).eventually
        (eventually_gt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))).exists
      refine ⟨h * N, ?_⟩
      filter_upwards [eventually_all.2 fun S ↦ (hGS (h * N) S).eventually
        (eventually_gt_nhds (hN S)), eventually_gt_atTop 0] with n hn hn0 S
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hn0)]
      linarith [hn S])
    (fun c' hc' ↦ by
      obtain ⟨N, hN⟩ := (eventually_all.2 fun S ↦ (hpow S).eventually
        (eventually_lt_nhds (mul_lt_mul_of_pos_right hc' (hv S)))).exists
      refine ⟨h * N, ?_⟩
      filter_upwards [eventually_all.2 fun S ↦ (hGS (h * N) S).eventually
        (eventually_lt_nhds (hN S)), eventually_gt_atTop 0] with n hn hn0 S
      rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hn0)]
      linarith [hn S])
  have e : ∀ n : ℕ, (1 - z n) = fun S ↦ Real.exp (-(t * w' S) / n) := fun n ↦
    funext fun S ↦ sub_sub_cancel 1 _
  simp only [e] at hY
  have hL := tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_tendsto hM hu hv hum hvm huv hnl
    R₀ hw'0 ht hY
  have hval : 1 - t * θ / (1 + t * θ * (u ⬝ᵥ F.hessianOne v / 2)) * (u ⬝ᵥ F.hessianOne v / 2) =
      1 / (1 + t * θ * (u ⬝ᵥ F.hessianOne v / 2)) := by
    have : 1 + t * θ * (u ⬝ᵥ F.hessianOne v / 2) ≠ 0 := by positivity
    rw [sub_eq_iff_eq_add, div_mul_eq_mul_div, ← add_div, div_self this]
  rw [hval] at hL
  refine (hL.mono_left inf_le_left).congr' ?_
  rw [EventuallyEq, eventually_inf_principal]
  refine Eventually.of_forall fun n hn => integral_congr_ae ?_
  refine (cond_absolutelyContinuous).ae_le ?_
  filter_upwards [ae_all_iff.2 fun S : V => (ae_all_iff.2 fun hS : c S ≠ c R₀ + n =>
    ae_generationVector_eq_zero_of_cyclicClass hM hc R₀ n hS)] with ω hω
  congr 3
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : c S = j
  · simp [hw', hS]
  · simp [hω S (by rw [hn]; exact hS)]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

/-- **Yaglom's limit law in vector form at a periodic mean matrix.** For a probabilistic system with
an irreducible mean matrix of period `h` with cyclic classes `c`, positive left and right fixed
vectors `u`, `v` with `u ⬝ v = 1` and a monomial of positive coefficient and degree at least two,
from one type-`R₀` individual, along the `n` with `c R₀ + n = j`: probability measures `ν n` on
`V → ℝ` equal to the laws of `Z n / n` given `Z n ≠ 0` converge weakly to the law of `W • u_j`,
where `u_j S = h * u S` on the cyclic class `j` and `0` off it, and `W` is exponential of mean
`B = u ⬝ᵥ F.hessianOne v / 2`. -/
theorem tendsto_cond_inv_natCast_smul_generationVector_residue (hM : F.meanMatrix.IsIrreducible)
    {i₀ : V} {h : ℕ} (hper : F.meanMatrix.IsPeriod i₀ h) {c : V → ZMod h}
    (hc : F.meanMatrix.IsCyclicClassMap i₀ h c) {u v : V → ℝ} (hu : ∀ R, 0 < u R)
    (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v)
    (huv : u ⬝ᵥ v = 1) (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V)
    (j : ZMod h) (ν : ℕ → ProbabilityMeasure (V → ℝ))
    (hν : ∀ n, (ν n : Measure (V → ℝ)) =
      ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ))) :
    Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | c R₀ + n = j})
      (𝓝 (ProbabilityMeasure.map
        (⟨expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹, isProbabilityMeasure_expMeasure
          (inv_pos.2 (half_pos (F.dotProduct_hessianOne_pos hu hv hnl)))⟩ : ProbabilityMeasure ℝ)
        ((measurable_id.smul_const
          (fun S => if c S = j then (h : ℝ) * u S else 0)).aemeasurable :
          AEMeasurable (fun x : ℝ ↦ x • fun S => if c S = j then (h : ℝ) * u S else 0) _))) := by
  have hB := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  obtain ⟨uj, huj⟩ : ∃ uj : V → ℝ, uj = fun S => if c S = j then (h : ℝ) * u S else 0 :=
    ⟨_, rfl⟩
  rw [← huj]
  have huj0 : 0 ≤ uj := fun S => by
    rw [huj]
    change (0 : ℝ) ≤ if c S = j then (h : ℝ) * u S else 0
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg h) (hu S).le
    · exact le_rfl
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ) := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (n : ℝ)⁻¹ • fun S ↦ (x S : ℝ))).comp
      (measurable_generationVector _ n)
  have hsm : Measurable fun x : ℝ ↦ x • uj := by fun_prop
  have hset : MeasurableSet {x : V → ℝ | 0 ≤ x} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  refine tendsto_of_seq_tendsto fun x hx => ?_
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
    (fun k ↦ ?_) ?_ fun w hw ↦ ?_
  · change ∀ᵐ y ∂((ν (x k) : Measure (V → ℝ))), 0 ≤ y
    rw [hν (x k), ae_map_iff (hmeas (x k)).aemeasurable hset]
    exact ae_of_all _ fun ω ↦
      smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) fun S ↦ Nat.cast_nonneg _
  · change ∀ᵐ y ∂((expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹).map fun x : ℝ ↦ x • uj), 0 ≤ y
    rw [ae_map_iff hsm.aemeasurable hset]
    filter_upwards [ae_nonneg_expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹] with y hy
    exact smul_nonneg hy huj0
  · have hl : ∫ y, Real.exp (-(w ⬝ᵥ y))
        ∂((expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹).map fun x : ℝ ↦ x • uj) =
        1 / (1 + 1 * (h * ∑ S, if c S = j then u S * w S else 0) *
          (u ⬝ᵥ F.hessianOne v / 2)) := by
      rw [integral_map hsm.aemeasurable (by fun_prop)]
      have e : ∀ y : ℝ, -(w ⬝ᵥ y • uj) = -(uj ⬝ᵥ w) * y := fun y ↦ by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        ring
      simp only [e]
      rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hB) (dotProduct_nonneg_of_nonneg huj0 hw)]
      have e2 : uj ⬝ᵥ w = h * ∑ S, if c S = j then u S * w S else 0 := by
        rw [huj]
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> ring
      rw [e2]
      have hH := (F.dotProduct_hessianOne_pos hu hv hnl).ne'
      field_simp
    change Tendsto _ atTop (𝓝 (∫ y, Real.exp (-(w ⬝ᵥ y))
      ∂((expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹).map fun x : ℝ ↦ x • uj)))
    rw [hl]
    have hY := (tendsto_integral_cond_exp_cyclicClass (F := F) hM hper hc hu hv hum hvm huv hnl R₀
      (fun S => hw S) j
      (t := 1) zero_le_one).comp hx
    refine hY.congr fun k ↦ ?_
    change _ = ∫ y, Real.exp (-(w ⬝ᵥ y)) ∂((ν (x k) : Measure (V → ℝ)))
    rw [hν (x k), integral_map (hmeas (x k)).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change Real.exp _ = Real.exp _
    congr 1
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, inv_mul_eq_div]
    ring

end

end MultitypeGaltonWatson
