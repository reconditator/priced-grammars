/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly

/-!
# Deep generation at a critical law with a reducible mean matrix

At a reducible critical system, from a rule `R` with `κ R > 0`, given the depth-tail vector `κ`
(`DepthTail.tendsto_mul_one_sub_iterate_reducible`), the census of a generation given a node at
depth `n`, and the root offspring vector given a node at depth `n`, converge to the `κ`-size-biased
laws.

## Main results

* `DepthTail.tendsto_cond_generationVector_eq_reducible`,
  `DepthTail.tendsto_tsum_abs_cond_generationVector_eq_reducible` — the census of a generation given
  depth `n`, pointwise and in total variation over count vectors.
* `DepthTail.tendsto_cond_generationVector_one_eq_reducible`,
  `DepthTail.tendsto_tsum_abs_cond_generationVector_one_eq_reducible` — the root offspring vector
  given depth `n`, pointwise and in total variation.
* `DepthTail.mixture_eq_exp_iff`, `DepthTail.classMix_eq_exp_iff` — which mixtures of exponential
  laws are one exponential.
* `DepthTail.tendsto_integral_cond_exp_neg_mul_dotProduct_div_reducible` — the Laplace form of the
  deep generation, from `DepthTail.tendsto_mul_one_sub_iterate_exp_reducible` (the perturbed
  Kolmogorov estimate at the shifted start); the entrance vectors are those of
  `CriticalDepthTailEntrance` (they exist, `ṽ` is unique, `κ = Σ_C ṽ^C / B_C`).

## Modeling decisions

* The generation vector `Z_n` is `MultitypeGaltonWatson.generationVector` of the offspring laws of
  the polynomial system; "a node at depth `n`" is `Z_n ≠ 0`.
* The root is read through its offspring vector (the count vector `c_p`): the statements are about
  the offspring measure of the system, not a production-wise law.

## Scope

The chain inside a general
system (a closed pair of rules `A ≠ C`) is not stated here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology MultitypeGaltonWatson
open scoped ENNReal Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

omit [DecidableEq V] [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] in
/-- If `n (𝟙 − 𝔉^n(0)) → κ`, the same limit holds with the generating function of the offspring laws
in place of `𝔉`. Here the offspring measures of the system are probability measures. -/
theorem tendsto_genFun_of_evalReal {κ : V → ℝ}
    (hK : Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => (n : ℝ) • (1 - (genFun F.offspringMeasure)^[n] 0)) atTop (𝓝 κ) := by
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  rwa [hg]

/-- **Generations given depth `n`, pointwise.** From one type-`R` individual, if
`n (𝟙 − 𝔉^n(0)) → κ` with `κ R > 0`, then `ℙ(Z k = j | Z n ≠ 0) → ⟨j, κ⟩ ℙ(Z k = j) / κ R`. Here the
offspring measures of the system are probability measures. -/
theorem tendsto_cond_generationVector_of_depthTail {κ : V → ℝ}
    (hK : Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ))
    (R : V) (hR : 0 < κ R) (k : ℕ) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) k ω = j} / κ R)) := by
  have hK' := tendsto_genFun_of_evalReal hK
  set G := genFun F.offspringMeasure
  set p := (offspringArrayLaw F.offspringMeasure).real
    {ω | generationVector (Pi.single R 1) k ω = j}
  have hx := fun n => iterate_genFun_mem_Icc (μ := F.offspringMeasure)
    (s := 0) ⟨le_rfl, zero_le_one⟩ n
  have hnum := tendsto_natCast_mul_one_sub_prod_pow (y := fun n => 1 - G^[n] 0) hK' j
  simp only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel] at hnum
  have hKR : Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ) * (1 - G^[m + k] 0 R)) atTop
      (𝓝 (κ R)) := by
    have h := (tendsto_add_atTop_iff_nat k).2 (tendsto_pi_nhds.1 hK' R)
    simpa using h
  have hden : Tendsto (fun m : ℕ => (m : ℝ) * (1 - G^[m + k] 0 R)) atTop (𝓝 (κ R)) := by
    have h := hKR.mul (tendsto_natCast_div_add_atTop (k : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hmk : (m : ℝ) + k ≠ 0 := by positivity
    push_cast
    field_simp
  have h := ((tendsto_const_nhds (x := p)).mul hnum).div hden hR.ne'
  have hlim : (p * ∑ S, (j S : ℝ) * κ S) / κ R = ((fun S => (j S : ℝ)) ⬝ᵥ κ) * p / κ R := by
    rw [dotProduct, mul_comm]
  rw [← hlim, ← tendsto_add_atTop_iff_nat k]
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have e : ∀ a b d : ℝ, a * (m * b) / (m * d) = a * b / d := fun a b d => by
    rw [mul_left_comm, mul_div_mul_left _ _ hm']
  simp only [Pi.div_apply]
  rw [measureReal_cond_generationVector_eq _ R (Nat.le_add_left k m) j, Nat.add_sub_cancel, e]

/-- **Generations given depth `n`, in total variation.** Under `n (𝟙 − 𝔉^n(0)) → κ`, `κ ≥ 0`,
`M κ = κ` and `κ R > 0`, the law of the census `Z k` given `Z n ≠ 0` converges in `ℓ¹` to the
`κ`-size-biased law `j ↦ ⟨j, κ⟩ ℙ(Z k = j) / κ R`. Here `M` is the mean matrix, and the offspring
measures of the system are probability measures. -/
theorem tendsto_tsum_abs_cond_generationVector_of_depthTail {κ : V → ℝ}
    (hK : Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ))
    (hκ0 : ∀ S, 0 ≤ κ S) (hfix : F.meanMatrix *ᵥ κ = κ) (R : V) (hR : 0 < κ R) (k : ℕ) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) k ω = j} / κ R|) atTop (𝓝 0) := by
  set P := offspringArrayLaw F.offspringMeasure
  set b : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
    P.real {ω | generationVector (Pi.single R 1) k ω = j} / κ R
  set a : ℕ → (V → ℕ) → ℝ := fun n j =>
    (P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
      {ω | generationVector (Pi.single R 1) k ω = j}
  have hb : HasSum b 1 := by
    have h := (hasSum_dotProduct_mul_measureReal_generationVector_single
      (MonotonePolySystem.hasMeanMatrix_offspringMeasure F) R hfix k).div_const (κ R)
    rwa [div_self hR.ne'] at h
  have hb0 : ∀ j, 0 ≤ b j := fun j => div_nonneg (mul_nonneg
    (sum_nonneg fun S _ => mul_nonneg (j S).cast_nonneg (hκ0 S)) measureReal_nonneg) hR.le
  have hpos : ∀ᶠ n in atTop,
      P {ω | generationVector (Pi.single R 1) n ω ≠ 0} ≠ 0 := by
    have hKR := tendsto_pi_nhds.1 (tendsto_genFun_of_evalReal hK) R
    filter_upwards [hKR.eventually (lt_mem_nhds (by simpa using hR))] with n hn
    have hy : 0 < 1 - (genFun F.offspringMeasure)^[n] 0 R := by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at hn
      exact pos_of_mul_pos_right hn n.cast_nonneg
    intro h0
    have := measureReal_generationVector_ne_zero_single F.offspringMeasure R n
    rw [measureReal_def, h0, ENNReal.toReal_zero] at this
    linarith
  have ha : ∀ᶠ n in atTop, HasSum (a n) 1 := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := P) hn
    have hs : ∀ j : V → ℕ, MeasurableSet {ω | generationVector (Pi.single R 1) k ω = j} :=
      fun j => measurable_generationVector _ k (measurableSet_singleton j)
    have hd : Pairwise (Function.onFun Disjoint
        fun j : V → ℕ => {ω | generationVector (Pi.single R 1) k ω = j}) :=
      fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
    have hU : (⋃ j : V → ℕ, {ω | generationVector (Pi.single R 1) k ω = j}) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector (Pi.single R 1) k ω, rfl⟩
    have h := hasSum_integral_iUnion (μ := P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}])
      hs hd (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [hU, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact h
  have hmax : Tendsto (fun n => ∑' j, max (b j - a n j) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n j => max (b j - a n j) 0)
      (g := fun _ => 0) hb.summable (fun j => by
        have h := ((tendsto_const_nhds (x := b j)).sub
          (tendsto_cond_generationVector_of_depthTail hK R hR k j)).max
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

/-- **The root given depth `n`, pointwise.** The offspring vector of the ancestor given a node at
depth `n` converges to `⟨j, κ⟩ μ_R{j} / κ R`. Here `n (𝟙 − 𝔉^n(0)) → κ`, `κ R > 0`, `μ_R` is the
offspring measure of `R`, and the offspring measures of the system are probability measures. -/
theorem tendsto_cond_generationVector_one_of_depthTail {κ : V → ℝ}
    (hK : Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ))
    (R : V) (hR : 0 < κ R) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ) * (F.offspringMeasure R).real {j} / κ R)) := by
  have h := tendsto_cond_generationVector_of_depthTail hK R hR 1 j
  rwa [measureReal_generationVector_one_eq_single] at h

/-- **The root given depth `n`, in total variation.** If `n (𝟙 − 𝔉^n(0)) → κ`, `κ ≥ 0`, `M κ = κ`
and `κ R > 0`, `M` the mean matrix, the law of the ancestor's offspring vector given a node at depth
`n` converges in `ℓ¹` to `j ↦ ⟨j, κ⟩ μ_R{j} / κ R`, `μ_R` the offspring measure of `R`. Here the
offspring measures of the system are probability measures. -/
theorem tendsto_tsum_abs_cond_generationVector_one_of_depthTail {κ : V → ℝ}
    (hK : Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ))
    (hκ0 : ∀ S, 0 ≤ κ S) (hfix : F.meanMatrix *ᵥ κ = κ) (R : V) (hR : 0 < κ R) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (F.offspringMeasure R).real {j} / κ R|) atTop
      (𝓝 0) := by
  simpa only [measureReal_generationVector_one_eq_single] using
    tendsto_tsum_abs_cond_generationVector_of_depthTail hK hκ0 hfix R hR 1

/-! ### Generations and the root given depth `n`, at a reducible critical law -/

section Reducible

variable (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
  (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
  {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ)

include hF huv hκ

/-- **Generations given depth `n`.** At a reducible critical system, probabilistic with critical
mean matrix, no critical class reaching another (NC) and every critical class branching (BR), for
every rule `R` with `κ R > 0` (exactly the rules reaching a critical class,
`exists_isDepthTailVector`), every `k` and count vector `j`,
`ℙ_R(Z k = j | Z n ≠ 0) → ⟨j, κ⟩ ℙ_R(Z k = j) / κ R`. Here `κ` is the depth-tail vector and
`(u_C, v_C)` is the Perron pair of every critical class `C`. -/
theorem tendsto_cond_generationVector_eq_reducible (R : V) (hR : 0 < κ R) (k : ℕ) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) k ω = j} / κ R)) :=
  tendsto_cond_generationVector_of_depthTail
    (tendsto_mul_one_sub_iterate_reducible hF huv hκ) R hR k j

/-- **Generations given depth `n`, total variation.** For `R` with `κ R > 0` and every `k`, the law
of the census `Z k` given `Z n ≠ 0` converges in `ℓ¹` to `j ↦ ⟨j, κ⟩ ℙ_R(Z k = j) / κ R`. Here the
system is reducible critical, `(u_C, v_C)` is the Perron pair of every critical class `C` and `κ` is
the depth-tail vector. -/
theorem tendsto_tsum_abs_cond_generationVector_eq_reducible (R : V) (hR : 0 < κ R) (k : ℕ) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) k ω = j} / κ R|) atTop (𝓝 0) :=
  tendsto_tsum_abs_cond_generationVector_of_depthTail
    (tendsto_mul_one_sub_iterate_reducible hF huv hκ) hκ.nonneg hκ.fixed R hR k

/-- **The root.** The offspring vector of the ancestor given a node at depth `n` converges to
`⟨j, κ⟩ μ_R{j} / κ R`. Here `κ R > 0`, `μ_R` is the offspring measure of `R`, the system is
reducible critical, `(u_C, v_C)` is the Perron pair of every critical class `C` and `κ` is the
depth-tail vector. -/
theorem tendsto_cond_generationVector_one_eq_reducible (R : V) (hR : 0 < κ R) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ) * (F.offspringMeasure R).real {j} / κ R)) :=
  tendsto_cond_generationVector_one_of_depthTail
    (tendsto_mul_one_sub_iterate_reducible hF huv hκ) R hR j

/-- **The root, total variation.** For `R` with `κ R > 0`, the law of the ancestor's offspring
vector given a node at depth `n` converges in `ℓ¹` to `j ↦ ⟨j, κ⟩ μ_R{j} / κ R`, `μ_R` the offspring
measure of `R`. Here the system is reducible critical, `(u_C, v_C)` is the Perron pair of every
critical class `C` and `κ` is the depth-tail vector. -/
theorem tendsto_tsum_abs_cond_generationVector_one_eq_reducible (R : V) (hR : 0 < κ R) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (F.offspringMeasure R).real {j} / κ R|) atTop
      (𝓝 0) :=
  tendsto_tsum_abs_cond_generationVector_one_of_depthTail
    (tendsto_mul_one_sub_iterate_reducible hF huv hκ) hκ.nonneg hκ.fixed R hR

end Reducible

/-! ### The Laplace form of the deep generation -/

section Entrance

/-- The mixing weight `π_C(R) = ṽ^C_R / (B_C κ_R)`, with `ṽ^C` the right entrance vector and `B_C`
the class constant of `C`, and `κ` the depth-tail vector. JUNK VALUE: `0` where `B_C κ_R = 0`. -/
def classMixWeight (F : MonotonePolySystem V) (u v vt : Set V → V → ℝ) (κ : V → ℝ)
    (C : Set V) (R : V) : ℝ :=
  vt C R / (classConstant F (u C) (v C) * κ R)

/-- The mean `λ_C(w) = B_C ⟨ũ^C, w⟩` of the exponential component of the class `C`, with `B_C` the
class constant and `ũ^C` the left entrance vector of `C`. -/
def classMixMean (F : MonotonePolySystem V) (u v ut : Set V → V → ℝ) (w : V → ℝ) (C : Set V) :
    ℝ :=
  classConstant F (u C) (v C) * (ut C ⬝ᵥ w)

omit [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] in
/-- **The perturbed Kolmogorov estimate at a reducible critical law**: from the start
`s_n = exp(−t w / n)` the depth tail `n (𝟙 − 𝔉^n(s_n))` converges to
`Σ_C B_C⁻¹ · (t λ_C / (1 + t λ_C)) ṽ^C`, `λ_C = B_C ⟨ũ^C, w⟩`. Here the system is reducible
critical, `(u_C, v_C)` is the Perron pair and `B_C` the class constant of every critical class `C`,
`ṽ^C` and `ũ^C` are the entrance vectors of `C`, `w ≥ 0`, `t ≥ 0`, and
`(M^k w)|_C` converges as `k → ∞` at every critical class `C`, `M` the mean matrix. -/
theorem tendsto_mul_one_sub_iterate_exp_reducible (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ) •
        (1 - (F.evalReal)^[n] (fun S ↦ Real.exp (-(t * w S) / n)))) atTop
      (𝓝 (∑ C ∈ criticalClasses F, ((classConstant F (u C) (v C))⁻¹ *
        (t * classMixMean F u v ut w C / (1 + t * classMixMean F u v ut w C))) • vt C)) := by
  exact tendsto_exp_assembly hF huv vt ut hvt hut hw hconv ht

/-- **Deep generation, Laplace form.** At a reducible critical system, probabilistic with critical
mean matrix, no critical class reaching another (NC) and every critical class branching (BR), let
`vt`, `ut` be the entrance vectors of the critical classes (they exist, by `exists_isEntranceRight`
and `exists_isEntranceLeft`, and `vt` is unique, by `IsEntranceRight.unique`, so the hypotheses are
no restriction), and `w ≥ 0` a vector such that, for every critical class `C`, `(M^k w)|_C`
converges as `k → ∞`. Then for `R` with `κ R > 0` and `t ≥ 0`, given a node at depth `n` the Laplace
transform of `⟨Z_n, w⟩ / n` from one type-`R` individual tends to `Σ_C π_C(R) / (1 + t λ_C(w))`, the
transform of the mixture of exponential laws of means `λ_C(w)` with weights `π_C(R)`. Here
`(u_C, v_C)` is the Perron pair of every critical class `C` and `κ` is the depth-tail vector.
-/
theorem tendsto_integral_cond_exp_neg_mul_dotProduct_div_reducible (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    (R : V) (hR : 0 < κ R) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}]) atTop
      (𝓝 (∑ C ∈ criticalClasses F,
        classMixWeight F u v vt κ C R / (1 + t * classMixMean F u v ut w C))) := by
  classical
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hB : ∀ C ∈ criticalClasses F, 0 < classConstant F (u C) (v C) := fun C hC =>
    classConstant_pos hF (hmem C hC) (huv C (hmem C hC))
  have hlam : ∀ C ∈ criticalClasses F, 0 ≤ classMixMean F u v ut w C := fun C hC =>
    mul_nonneg (hB C hC).le (dotProduct_nonneg_of_nonneg (hut C (hmem C hC)).1 hw)
  have hκsum := hκ.eq_sum_entranceRight hF hvt
  have hdt := tendsto_mul_one_sub_iterate_reducible hF huv hκ
  have hP := tendsto_mul_one_sub_iterate_exp_reducible hF huv vt ut hvt hut hw hconv ht
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hs : ∀ n : ℕ, (fun S ↦ Real.exp (-(t * w S) / n)) ∈ Set.Icc (0 : V → ℝ) 1 := fun n ↦
    ⟨fun S ↦ (Real.exp_pos _).le, fun S ↦ Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hw S))) (Nat.cast_nonneg n))⟩
  have hlim := ((tendsto_pi_nhds.1 hdt R).sub (tendsto_pi_nhds.1 hP R)).div
    (tendsto_pi_nhds.1 hdt R) hR.ne'
  have hval : (κ R - (∑ C ∈ criticalClasses F, ((classConstant F (u C) (v C))⁻¹ *
        (t * classMixMean F u v ut w C / (1 + t * classMixMean F u v ut w C))) • vt C) R) /
        κ R = ∑ C ∈ criticalClasses F,
        classMixWeight F u v vt κ C R / (1 + t * classMixMean F u v ut w C) := by
    have hk : κ R = ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ * vt C R := by
      conv_lhs => rw [hκsum]
      simp
    have hnum : κ R - (∑ C ∈ criticalClasses F, ((classConstant F (u C) (v C))⁻¹ *
        (t * classMixMean F u v ut w C / (1 + t * classMixMean F u v ut w C))) • vt C) R =
        ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ * vt C R /
          (1 + t * classMixMean F u v ut w C) := by
      rw [Finset.sum_apply]
      conv_lhs => rw [hk]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun C hC => ?_
      have h2 : (1 + t * classMixMean F u v ut w C) ≠ 0 := by
        have := mul_nonneg ht (hlam C hC); positivity
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun C hC => ?_
    have h1 := (hB C hC).ne'
    have h3 := hR.ne'
    unfold classMixWeight
    field_simp
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_pi_nhds.1 hdt R).eventually (lt_mem_nhds hR)] with n hn hnR
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hy : 0 < 1 - (F.evalReal)^[n] 0 R := by
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at hnR
    exact pos_of_mul_pos_right hnR n.cast_nonneg
  have hint : ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}] =
      ((F.evalReal)^[n] (fun S ↦ Real.exp (-(t * w S) / n)) R - (F.evalReal)^[n] 0 R) /
        (1 - (F.evalReal)^[n] 0 R) := by
    rw [← hg, ← integral_cond_prod_pow_generationVector_single _ R (hs n) n]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, dotProduct, Finset.sum_div, Finset.mul_sum]
    refine (congrArg Real.exp (Finset.sum_congr rfl fun S _ ↦ ?_)).symm
    ring
  rw [hint]
  simp only [Pi.div_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  ring

/-- **Which weights give one exponential**, for a finite mixture. For weights
`π_i ≥ 0` summing to one and means `λ_i ≥ 0`, the transform `Σ_i π_i / (1 + t λ_i)` is that of one
exponential law of mean `λ > 0` for every `t ≥ 0` exactly when `λ_i = λ` at every `i` with
`π_i > 0`. -/
theorem mixture_eq_exp_iff {ι : Type*} (s : Finset ι) (π lam : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hsum : ∑ i ∈ s, π i = 1) (hlam : ∀ i ∈ s, 0 ≤ lam i) {l : ℝ} (hl : 0 < l) :
    (∀ t : ℝ, 0 ≤ t → ∑ i ∈ s, π i / (1 + t * lam i) = 1 / (1 + t * l)) ↔
      ∀ i ∈ s, 0 < π i → lam i = l := by
  constructor
  · intro h
    -- the mean: `Σ π_i lam_i = l`, from the slope at `t = 0`
    have hslope : ∀ t : ℝ, 0 < t →
        ∑ i ∈ s, π i * lam i / (1 + t * lam i) = l / (1 + t * l) := by
      intro t ht
      have h1 := h t ht.le
      have hne : ∀ x : ℝ, 0 ≤ x → 1 + t * x ≠ 0 := fun x hx => by positivity
      have e1 : ∀ i ∈ s, π i * lam i / (1 + t * lam i) = (π i - π i / (1 + t * lam i)) / t := by
        intro i hi
        have h2 : 1 + lam i * t ≠ 0 := by rw [mul_comm]; exact hne _ (hlam i hi)
        have h3 : t ≠ 0 := ht.ne'
        field_simp
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.sum_div, Finset.sum_sub_distrib, hsum, h1]
      have := hne _ hl.le
      field_simp
      ring
    have hmean : ∑ i ∈ s, π i * lam i = l := by
      have hc1 : Tendsto (fun t : ℝ => ∑ i ∈ s, π i * lam i / (1 + t * lam i)) (𝓝[>] 0)
          (𝓝 (∑ i ∈ s, π i * lam i / (1 + 0 * lam i))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        refine tendsto_finsetSum _ fun i _ => ?_
        exact Tendsto.div tendsto_const_nhds
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0) (by simp)
      have hc2 : Tendsto (fun t : ℝ => l / (1 + t * l)) (𝓝[>] 0) (𝓝 (l / (1 + 0 * l))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        exact Tendsto.div tendsto_const_nhds
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0) (by simp)
      have hc1' : Tendsto (fun t : ℝ => ∑ i ∈ s, π i * lam i / (1 + t * lam i)) (𝓝[>] 0)
          (𝓝 (l / (1 + 0 * l))) :=
        hc2.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hslope t ht).symm)
      have := tendsto_nhds_unique hc1 hc1'
      simpa using this
    -- strict Jensen for `x ↦ x⁻¹` at the points `1 + lam i`
    have hJ := (strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)).map_sum_eq_iff_of_nonneg
      (t := s) (w := π) (p := fun i => 1 + lam i) (fun i hi => hπ i hi) hsum
      (fun i hi => by simpa using add_pos_of_pos_of_nonneg one_pos (hlam i hi))
    have hlhs : (∑ i ∈ s, π i • (1 + lam i)) = 1 + l := by
      simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_one, hsum, hmean]
    have hrhs : (∑ i ∈ s, π i • (1 + lam i) ^ (-1 : ℤ)) = 1 / (1 + l) := by
      have := h 1 zero_le_one
      simpa [div_eq_mul_inv] using this
    have hEq : (∑ i ∈ s, π i • (1 + lam i)) ^ (-1 : ℤ) = ∑ i ∈ s, π i • (1 + lam i) ^ (-1 : ℤ) := by
      rw [hlhs, hrhs]; simp [one_div]
    have hall := hJ.1 hEq
    intro i hi hpi
    have hpi' : π i ≠ 0 := hpi.ne'
    have hconst : ∀ k ∈ s, π k ≠ 0 → lam k = lam i := fun k hk hpk => by
      have := hall hk hpk hi hpi'
      linarith
    have : ∑ k ∈ s, π k * lam k = ∑ k ∈ s, π k * lam i := by
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hpk : π k = 0
      · simp [hpk]
      · rw [hconst k hk hpk]
    rw [← Finset.sum_mul, hsum, one_mul] at this
    linarith
  · intro h t ht
    have e : ∀ i ∈ s, π i / (1 + t * lam i) = π i / (1 + t * l) := by
      intro i hi
      rcases (hπ i hi).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [h i hi h0]
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, hsum]

omit [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] in
/-- **Which class mixtures are one exponential.** For `w ≥ 0`, `κ R > 0` and `λ > 0`, the mixture
limit of the Laplace form is one exponential law of mean `λ` (its transform
`Σ_C π_C(R) / (1 + t λ_C(w))` is `1 / (1 + t λ)` for all `t ≥ 0`) exactly when `λ_C(w) = λ` at every
critical class `C` with `π_C(R) > 0`. Here the system is reducible critical, `(u_C, v_C)` is the
Perron pair of every critical class `C`, `ṽ^C` and `ũ^C` are the entrance vectors of `C` and `κ` is
the depth-tail vector. -/
theorem classMix_eq_exp_iff (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (R : V) (hR : 0 < κ R) {l : ℝ} (hl : 0 < l) :
    (∀ t : ℝ, 0 ≤ t → ∑ C ∈ criticalClasses F,
        classMixWeight F u v vt κ C R / (1 + t * classMixMean F u v ut w C) = 1 / (1 + t * l)) ↔
      ∀ C ∈ criticalClasses F, 0 < classMixWeight F u v vt κ C R →
        classMixMean F u v ut w C = l := by
  classical
  have hκsum := hκ.eq_sum_entranceRight hF hvt
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hB : ∀ C ∈ criticalClasses F, 0 < classConstant F (u C) (v C) := fun C hC =>
    classConstant_pos hF (hmem C hC) (huv C (hmem C hC))
  refine mixture_eq_exp_iff (criticalClasses F) (fun C => classMixWeight F u v vt κ C R)
    (fun C => classMixMean F u v ut w C) ?_ ?_ ?_ hl
  · intro C hC
    exact div_nonneg ((hvt C (hmem C hC)).1 R) (mul_pos (hB C hC) hR).le
  · have : κ R = ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ * vt C R := by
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
  · intro C hC
    exact mul_nonneg (hB C hC).le (dotProduct_nonneg_of_nonneg (hut C (hmem C hC)).1 hw)

end Entrance

end PricedGrammars.DepthTail
