/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOne
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.Classical.Probability.GeneratingFunctionTail
import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneClass
import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneHeightZero
import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneNoncriticalLevel

/-!
# The tree function at `z = 1` and the tail of the sizes, for any number of critical classes

Let `𝔉` be a polynomial system that finishes, `h(R)` the critical height of a rule and `c` the size
constant. Near `z = 1` in the closed unit disc `y_R(z) = 1 + t g(t)` with
`t = (1 − z) ^ (2^{−h(R)})`, `g` analytic at `0` and `g(0) = −c_R`: each critical class on a chain
going down takes one more square root. So the mass of the sizes above `n` at a rule of height
`k ≥ 1` is asymptotic to
`c_R / Γ(1 − 2^{−k}) · n^{−2^{−k}}`. No hypothesis on the size periods is made, and the graph of the
critical classes is arbitrary.

## Main results

All for a system that finishes (`leastSolution = 1`), with a Perron pair at every critical class and
`c` the solution of the recursion of the size constant.

* `MonotonePolySystem.hasSeriesAtOne` — the form at one, at every rule.
* `MonotonePolySystem.tendsto_one_sub_tsum_div_rpow` — `(1 − y_R(s)) / (1 − s) ^ (2^{−h(R)}) → c_R`
  as `s ↑ 1`.
* `MonotonePolySystem.isSizeConstant_unique` — the size constant does not depend on the Perron
  pairs.
* `MonotonePolySystem.tendsto_rpow_mul_tsum_tail_treeCoeff` — the tail of the sizes at a rule of
  positive height.

## Modeling decisions

* The tail `Σ_{l > n} a_l` is the sum over `l` of `a (l + (n + 1))`.
* The exponent `2^{−k}` is written `((2 : ℝ) ^ k)⁻¹`; the powers of real numbers are real powers.

## Scope

* The masses of single sizes are not treated here.
* At height zero the tail statement does not apply; the sizes are geometrically small there
  (`MonotonePolySystem.exists_geometric_treeCoeff_of_ruleHeight_eq_zero`).

## Tags

tree function, critical class, height, size law, Tauberian theorem, tail
-/

@[expose] public section

open Filter Matrix PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  (hF : F.leastSolution = 1) {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v)
  {c : V → ℝ} (hc : IsSizeConstant F u v c)
include hF huv hc

/-- **The form at `z = 1`, for any number of critical classes.** In a system that finishes, with a
family of Perron pairs, one for every critical class, and `c` the size constant, every rule `R` has
a `g` analytic at `0` with `g(0) = −c_R` and `y_R(z) = 1 + t g(t)`, `t = (1 − z) ^ (2^{−h(R)})`, for
`z` in the closed unit disc near `1`. Here `y` is the tree function and `h(R)` the critical height
of `R`. -/
theorem hasSeriesAtOne (R : V) : F.HasSeriesAtOne c R := by
  induction h : ruleHeight F.meanMatrix R using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    subst h
    have hM := F.meanMatrix_nonneg
    have hclass : ∀ S, ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R →
        (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) → F.HasSeriesAtOne c S := by
      rintro S hS ⟨C, hC, hSC⟩
      refine hasSeriesAtOne_of_mem_class hF huv hc hC (fun T hT => ih _ ?_ T rfl) hSC
      rwa [← ruleHeight_eq_classHeight hM hC hSC, hS] at hT
    rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with h0 | h0
    · exact hasSeriesAtOne_of_ruleHeight_eq_zero hF hc h0
    by_cases hR : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C
    · exact hclass R rfl hR
    · exact hasSeriesAtOne_of_mem_noncriticalLevel hF huv hc h0 (fun S hS => ih _ hS S rfl) hclass
        ⟨rfl, fun C hC hRC => hR ⟨C, hC, hRC⟩⟩

/-- **The size constant is a limit.** In a system that finishes, with a family of Perron pairs, one
for every critical class, and `c` the size constant, `(1 − y_R(s)) / (1 − s) ^ (2^{−h(R)}) → c_R` as
`s ↑ 1` along the reals. Here `y` is the tree function and `h(R)` the critical height of `R`. -/
theorem tendsto_one_sub_tsum_div_rpow (R : V) :
    Tendsto (fun s : ℝ => (1 - ∑' n, F.treeCoeff R n * s ^ n) /
      (1 - s) ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) (𝓝[<] 1) (𝓝 (c R)) := by
  obtain ⟨g, hg, hg0, ε, hε, h⟩ := hasSeriesAtOne hF huv hc R
  set k := ruleHeight F.meanMatrix R
  have ha : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hT : Tendsto (fun s : ℝ => Complex.dyadicRoot k (1 - (s : ℂ))) (𝓝[<] 1) (𝓝 0) := by
    have h1 : ContinuousAt (Complex.dyadicRoot k) 0 :=
      Complex.continuousAt_dyadicRoot k (Or.inl le_rfl)
    have h2 : Tendsto (fun s : ℝ => 1 - (s : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      have : Continuous fun s : ℝ => 1 - (s : ℂ) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa [Complex.dyadicRoot_zero_right, Function.comp_def] using h1.tendsto.comp h2
  have hlim : Tendsto (fun s : ℝ => (-g (Complex.dyadicRoot k (1 - (s : ℂ)))).re) (𝓝[<] 1)
      (𝓝 (c R)) := by
    have := (Complex.continuous_re.tendsto _).comp ((hg.continuousAt.tendsto.comp hT).neg)
    simpa [hg0, Function.comp_def] using this
  refine hlim.congr' ?_
  have hI : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Set.Ioo (max 0 (1 - ε)) 1 :=
    Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
  filter_upwards [hI] with s hs
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
  have hsε : 1 - s < ε := by linarith [(le_max_right 0 (1 - ε)).trans_lt hs.1]
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hy := h (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs.2.le) (by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hs1.le]
    exact hsε)
  have hr : Complex.dyadicRoot k (1 - (s : ℂ)) = (((1 - s) ^ ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.dyadicRoot_ofReal k hs1.le]
    push_cast
    rfl
  have hsum : F.treeFunction (s : ℂ) R = ((∑' n, F.treeCoeff R n * s ^ n : ℝ) : ℂ) := by
    rw [treeFunction, Complex.ofReal_tsum]
    push_cast
    rfl
  have hp : (0 : ℝ) < (1 - s) ^ ((2 : ℝ) ^ k)⁻¹ := Real.rpow_pos_of_pos hs1 _
  have hre := congrArg Complex.re hy
  rw [hsum, hr, Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.one_re] at hre
  rw [hre, hr, Complex.neg_re]
  field_simp
  ring

/-- **The size constant does not depend on the Perron pairs.** In a system that finishes the
solutions of the recursion of the size constant for two choices of the Perron pairs are equal. -/
theorem isSizeConstant_unique {u' v' : Set V → V → ℝ} (huv' : IsPerronFamily F.meanMatrix u' v')
    {c' : V → ℝ} (hc' : IsSizeConstant F u' v' c') : c' = c :=
  funext fun R => tendsto_nhds_unique (tendsto_one_sub_tsum_div_rpow hF huv' hc' R)
    (tendsto_one_sub_tsum_div_rpow hF huv hc R)

/-- **The tail of the sizes, for any number of critical classes and any size periods.** In a system
that finishes, with a family of Perron pairs, one for every critical class, and `c` the size
constant, a rule `R` of height `k ≥ 1` has `n ^ (2^{−k}) Σ_{l > n} a_l(R) → c_R / Γ(1 − 2^{−k})`.
Here `a_l(R)` is the `l`-th coefficient of the tree function at `R`. -/
theorem tendsto_rpow_mul_tsum_tail_treeCoeff {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ *
      ∑' l, F.treeCoeff R (l + (n + 1))) atTop
      (𝓝 (c R / Real.Gamma (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹))) :=
  Tauberian.tendsto_rpow_mul_tsum_tail (F.treeCoeff_nonneg R)
    (summable_treeCoeff (isProbabilistic_of_leastSolution_eq_one F hF) R) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega)))
    (tendsto_one_sub_tsum_div_rpow hF huv hc R)

end MonotonePolySystem
