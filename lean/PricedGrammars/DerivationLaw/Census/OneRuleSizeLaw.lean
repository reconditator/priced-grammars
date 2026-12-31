/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.SingularityAnalysis.TreeFunction
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSizeLaw
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The size law of a one-rule grammar

A one-rule grammar has a single rule `S`; each production `p` of `S` references `S` some number
`c_p` of times. Its complete derivations are the finite plane trees in which a node applying `p`
has `c_p` children, and the size of a derivation (`DerivationLaw.nodeCount`) is its number of
nodes. Under rows `Q` a derivation `τ` carries the mass `Q(τ) = Π_{nodes v} Q(p_v)`
(`Skeleton.Derivation.prob`), and the mass of size `n` is the stratum sum
`Skeleton.strataSum Q S n 1 = Σ_{|τ| = n} Q(τ)`. With the offspring polynomial
`Φ_Q(w) = Σ_p Q(p) w^{c_p}` (at a proper law, the probability generating function of the number
of children), this module reads the size law of the tree function
(`PricedGrammars/Classical/SingularityAnalysis/TreeFunctionSizeLaw.lean`) as a statement about
derivations: the mass
of size `n` is the `n`-th coefficient of the solution of `y = z Φ_Q(y)`, so it obeys the
`n^{−3/2}` law; at a critical law it is Otter's law for the size of a critical Galton–Watson tree.

## Main definitions

* `PricedGrammars.Skeleton.offspringPolynomial` — `Φ_Q`, on a skeleton with one rule.

## Main results

* `PricedGrammars.Skeleton.strataSum_eq_ofReal_treeCoeff` — **the size strata are the tree
  function's coefficients**: on a one-rule skeleton, at any nonnegative rows, the mass of size `n`
  is `Polynomial.treeCoeff Φ_Q n`, for every `n` (`toReal_strataSum_eq_treeCoeff`: the same in `ℝ`).
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum` — **the size law at any rows**:
  nonnegative rows with `Φ_Q(0) > 0` and `Φ_Q` aperiodic, at the characteristic point
  (`τ > 0`, `Φ_Q(τ) = τ Φ_Q′(τ)`, `ρ Φ_Q(τ) = τ`): mass of size `n`
  `~ c / (2√π) · n^{−3/2} · ρ^{−n}`, `c = √(2 Φ_Q(τ)/Φ_Q″(τ))`.
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_critical` — **Otter's size law**: a
  proper law with `1 × 1` mean matrix `(1)`, aperiodic (the numbers of references of the productions
  with a positive row have greatest common divisor `1`) and nonlinear (some production with at
  least two references has a positive row): the mass of size `n` is `~ n^{−3/2} / √(2π σ²)`,
  `σ² = Σ_p Q(p) c_p (c_p − 1)`; here `τ = ρ = 1`.
* `PricedGrammars.Skeleton.eval_derivative_offspringPolynomial_one`,
  `PricedGrammars.Skeleton.eval_derivative_derivative_offspringPolynomial_one`,
  `PricedGrammars.Skeleton.support_offspringPolynomial` — `Φ_Q′(1)` is the mean-matrix entry,
  `Φ_Q″(1)` the second factorial moment, and at nonnegative rows the support of `Φ_Q` the numbers of
  references of the productions with a positive row.
* `eq_of_tsum_mul_pow_eq` — two real power series converging absolutely at `r > 0` that agree on
  `(0, r)` have the same coefficients.

## Modeling decisions

* **One rule, any productions.** The skeleton is any `Skeleton V` with `[Unique V]`: any finite
  number of productions, several of them possibly with the same number of references, and any
  surcharge field. The skeleton carries no terminal tokens, so a production is known to the size
  only through its number of references; productions with the same count (as with different tokens)
  add their rows into one coefficient of `Φ_Q`. The charge plays no part: sizes and masses are
  read at the rows `Q`.
* **Rows, not a pricing step.** The rows `Q` are the caller's; the identification of the
  strata and the general size law need only nonnegativity (a weighted one-rule grammar), and
  the critical law takes a proper law (`Skeleton.IsProperLaw`). Nothing here forms, reweights
  or installs a law: the masses are read at `Q`.
* **Route of the identification.** The size transform
  `BranchingGap.sizeTransform G Q x S = Σ_τ x^{|τ|} Q(τ)` is the least supersolution of its
  root split `Z = x Φ_Q(Z)` (`BranchingGap.sizeTransform_le_of_supersolution`), and the real
  tree series
  `y(x) = Σ yₙ xⁿ` solves `y = x Φ_Q(y)` on `[0, ρ₀]`, `ρ₀ = 1/(Φ_Q(1) + 1)`; so `Z ≤ y`.
  Conversely every Picard iterate of `y` is below `Z` (induction through the root split of `Z`),
  so `y ≤ Z`. Hence `Σ_n (mass of size n) xⁿ = Σ_n yₙ xⁿ` on `[0, ρ₀]`, and the coefficients
  agree by the identity theorem for real power series (`eq_of_tsum_mul_pow_eq`).
* **Sizes count nodes.** `nodeCount` counts the applied productions; on a one-rule skeleton with
  a production there are no leaves, so it is the number of nodes of the plane tree.
* **Criticality** is read through the library's mean matrix (`Skeleton.meanMatrix`), which on a
  one-rule skeleton is the `1 × 1` matrix `(Σ_p Q(p) c_p) = (Φ_Q′(1))`; at nonnegative rows its
  spectral radius is this entry, and criticality is the hypothesis that the entry is `1`.
* Asymptotic equivalence is `Asymptotics.IsEquivalent atTop` of real sequences, `n^{−3/2}` the
  real power, as in `PricedGrammars/Classical/SingularityAnalysis/TreeFunctionSizeLaw.lean`.

## Scope

* **One rule (single type) only.** The multitype reading — a grammar with several rules, whose
  size law comes from a dominant strongly connected branching component of the mean matrix —
  is not here.
* The size laws assume aperiodicity; for a periodic `Φ_Q` (the numbers of references with positive
  row share a common divisor `d > 1`) classically the masses vanish off one residue class of
  sizes modulo `d`; no statement is made here. `Φ_Q(0) > 0` is assumed (in the critical case it
  follows from the other hypotheses); rows under which no derivation finishes are outside.
* The general size law takes the characteristic point `τ` and `ρ` as hypotheses with their
  equations (existence and uniqueness of `τ`: `Polynomial.exists_eval_eq_mul_eval_derivative`,
  `Polynomial.eq_of_eval_eq_mul_eval_derivative`).
  Classically, at a proper law the masses add up to the finishing probability (by
  `BranchingGap.sizeTransform_eq_tsum_strataSum` at `x = 1` they add up to the total mass of
  the complete derivations), and `ρ > 1` off criticality (exponential decay of the size masses)
  while `ρ = 1` at criticality; only the critical case `τ = ρ = 1` is used here, and the
  inequality `ρ > 1` is not proved in this module.
* The statements are first-order equivalences; no error term is stated. The size is the node
  count; laws of other size statistics (leaves, height) are not treated.

## References

* R. Otter, *The multiplicative process*, Ann. Math. Statist. 20 (1949).
* A. Meir, J. W. Moon, *On the altitude of nodes in random trees*, Canad. J. Math. 30 (1978).
* V. F. Kolchin, *Random Mappings*, Optimization Software, 1986.

## Tags

one-rule grammar, Galton–Watson tree, total progeny, size law, tree function, critical
branching, Otter
-/

@[expose] public section

open Asymptotics Filter Polynomial Set
open scoped ENNReal Topology

noncomputable section

/-- **Coefficients of a convergent real power series are determined by its values near `0` on
the right**: if `∑ aₙ xⁿ = ∑ bₙ xⁿ` for every `0 < x < r`, both series converging absolutely at
`r > 0`, then `a = b`. -/
theorem eq_of_tsum_mul_pow_eq {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) (hb : Summable fun n => ‖b n‖ * r ^ n)
    (h : ∀ x ∈ Ioo 0 r, ∑' n, a n * x ^ n = ∑' n, b n * x ^ n) : a = b := by
  set c : ℕ → ℝ := a - b with hc
  have hcs : Summable fun n => ‖c n‖ * r ^ n :=
    (ha.add hb).of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hbound : ∀ (d : ℕ → ℝ), (Summable fun n => ‖d n‖ * r ^ n) → ∀ {y : ℝ}, |y| ≤ r →
      Summable fun n => d n * y ^ n := fun d hd y hy =>
    Summable.of_norm_bounded hd fun n => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs y]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy n) (norm_nonneg _)
  set f : ℝ → ℝ := fun x => ∑' n, c n * x ^ n with hf
  have hps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0
      (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.2 hr, fun {y} hy => ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      simp only [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr.le]
      exact hcs
    · rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, hf]
      exact (hbound c hcs hy.le).hasSum
  have hzero : ∀ x ∈ Ioo 0 r, f x = 0 := by
    intro x hx
    have hx' : |x| ≤ r := by rw [abs_of_pos hx.1]; exact hx.2.le
    simp only [hf, hc, Pi.sub_apply, sub_mul]
    rw [Summable.tsum_sub (hbound a ha hx') (hbound b hb hx'), h x hx, sub_self]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), f z = 0 := by
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), f z = 0 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hr) hzero
    exact (hev.frequently).filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  have hev := (hps.analyticAt.frequently_zero_iff_eventually_zero).1 hfreq
  have h0 : HasFPowerSeriesAt (0 : ℝ → ℝ) (FormalMultilinearSeries.ofScalars ℝ c) 0 :=
    hps.hasFPowerSeriesAt.congr hev
  have hp := h0.eq_zero
  funext n
  have hcn : c n = 0 := by
    rw [← FormalMultilinearSeries.coeff_ofScalars (𝕜 := ℝ) (p := c) (n := n), hp]
    simp [FormalMultilinearSeries.coeff]
  simpa [hc, sub_eq_zero] using hcn

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [Unique V] (G : Skeleton V)

/-- **The offspring polynomial** of rows `Q` on a one-rule skeleton: `Φ_Q(w) = Σ_p Q(p) w^{c_p}`,
the sum over the productions `p` of the rule of the row value `Q(p)` times `w` to the number
`c_p` of references of `p` to the rule. At a proper law it is the probability generating
function of the offspring count. -/
def offspringPolynomial (Q : G.ProdFun) : ℝ[X] :=
  ∑ p : G.Production default, C (Q default p) * X ^ G.mult default p default

theorem eval_offspringPolynomial (Q : G.ProdFun) (t : ℝ) :
    (G.offspringPolynomial Q).eval t = ∑ p, Q default p * t ^ G.mult default p default := by
  simp [offspringPolynomial, eval_finsetSum]

theorem coeff_offspringPolynomial (Q : G.ProdFun) (k : ℕ) :
    (G.offspringPolynomial Q).coeff k
      = ∑ p, if k = G.mult default p default then Q default p else 0 := by
  simp [offspringPolynomial, finsetSum_coeff]

/-- At `1` the derivative of the offspring polynomial is the entry of the `1 × 1` mean matrix:
the expected number of references to the rule under the rows. -/
theorem eval_derivative_offspringPolynomial_one (Q : G.ProdFun) :
    (derivative (G.offspringPolynomial Q)).eval 1 = G.meanMatrix Q default default := by
  simp only [offspringPolynomial, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_C_mul, eval_pow, eval_X, one_pow, mul_one, meanMatrix_apply]

/-- At `1` the second derivative of the offspring polynomial is the second factorial moment
`Σ_p Q(p) c_p (c_p − 1)` of the number of references. -/
theorem eval_derivative_derivative_offspringPolynomial_one (Q : G.ProdFun) :
    (derivative (derivative (G.offspringPolynomial Q))).eval 1
      = ∑ p, Q default p * G.mult default p default * (G.mult default p default - 1) := by
  simp only [offspringPolynomial, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_C_mul, eval_pow, eval_X, one_pow, mul_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases G.mult default p default with _ | k <;> simp

variable {G}

theorem coeff_offspringPolynomial_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (k : ℕ) : 0 ≤ (G.offspringPolynomial Q).coeff k := by
  rw [coeff_offspringPolynomial]
  exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hQ]

/-- The exponents with a nonzero coefficient in the offspring polynomial at nonnegative rows are the
numbers of references of the productions with a positive row. -/
theorem support_offspringPolynomial {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    (G.offspringPolynomial Q).support
      = (Finset.univ.filter fun p => 0 < Q default p).image fun p => G.mult default p default := by
  ext k
  rw [mem_support_iff, coeff_offspringPolynomial, Ne,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ => by split_ifs <;> simp [hQ]]
  simp only [Finset.mem_univ, true_implies, not_forall, Finset.mem_image, Finset.mem_filter,
    true_and]
  constructor
  · rintro ⟨p, hp⟩
    split_ifs at hp with hk
    · exact ⟨p, lt_of_le_of_ne (hQ _ _) (Ne.symm hp), hk.symm⟩
    · exact absurd rfl hp
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, by simp [hp.ne']⟩

/-- **The size strata of a one-rule grammar are the coefficients of its tree function.** On a
one-rule skeleton with nonnegative rows `Q`, the total mass `Σ_{|τ| = n} Q(τ)` of the derivations of
size `n` (the number of applied productions) is the `n`-th coefficient of the tree function
`y = z Φ_Q(y)` of the offspring polynomial; in particular it is finite. -/
theorem strataSum_eq_ofReal_treeCoeff {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (n : ℕ) :
    G.strataSum Q default n 1 = ENNReal.ofReal ((G.offspringPolynomial Q).treeCoeff n) := by
  set Φ := G.offspringPolynomial Q with hΦdef
  have hΦ : ∀ k, 0 ≤ Φ.coeff k := coeff_offspringPolynomial_nonneg hQ
  have h1 : 0 ≤ Φ.eval 1 := eval_nonneg_of_coeff_nonneg hΦ zero_le_one
  set ρ : ℝ := (Φ.eval 1 + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  have hρτ : ρ * Φ.eval 1 ≤ 1 := by
    rw [hρdef, inv_mul_le_iff₀ (by positivity)]
    linarith
  -- the root split, read in `[0, ∞]` at real arguments
  have hroot : ∀ x t : ℝ, 0 ≤ x → 0 ≤ t →
      ∑ p, ENNReal.ofReal x * ENNReal.ofReal (Q default p) * ENNReal.ofReal t ^ G.mult default p
        default = ENNReal.ofReal (x * Φ.eval t) := by
    intro x t hx ht
    rw [hΦdef, eval_offspringPolynomial, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun p _ => by have := hQ default p; positivity]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by
      have := hQ default p; positivity), mul_assoc]
  have hnode : ∀ x : ℝ, BranchingGap.sizeTransform G Q x default
      = ∑ p, ENNReal.ofReal x * ENNReal.ofReal (Q default p)
          * BranchingGap.sizeTransform G Q x default ^ G.mult default p default := by
    intro x
    refine (BranchingGap.sizeTransform_node hQ x _).trans ?_
    simp only [Fintype.prod_unique]
  -- the size transform is the tree function on `[0, ρ]`
  have hZ : ∀ x ∈ Icc 0 ρ, BranchingGap.sizeTransform G Q x default
      = ENNReal.ofReal (∑' n, Φ.treeCoeff n * x ^ n) := by
    intro x hx
    have hxτ : x * Φ.eval 1 ≤ 1 := (mul_le_mul_of_nonneg_right hx.2 h1).trans hρτ
    set yx := ∑' n, Φ.treeCoeff n * x ^ n with hyx
    have hy0 : 0 ≤ yx := tsum_nonneg fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hx.1 n)
    have hyeq : yx = x * Φ.eval yx := by
      have h := treeFunction_eq_mul_aeval hΦ zero_le_one hxτ (z := (x : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1])
      rw [treeFunction_ofReal, ← hyx] at h
      have h' : aeval (yx : ℂ) Φ = ((Φ.eval yx : ℝ) : ℂ) := by
        simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) yx Φ
      rw [h'] at h
      exact_mod_cast h
    have hup : BranchingGap.sizeTransform G Q x default ≤ ENNReal.ofReal yx := by
      refine BranchingGap.sizeTransform_le_of_supersolution G hQ hx.1
        (y := fun _ => ENNReal.ofReal yx)
        (fun R => ?_) default
      rw [Unique.eq_default R]
      simp only [Fintype.prod_unique]
      rw [hroot x yx hx.1 hy0, ← hyeq]
    have hne : BranchingGap.sizeTransform G Q x default ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
    have hlow : ∀ j, ENNReal.ofReal ((Φ.treeIterate j).eval x)
        ≤ BranchingGap.sizeTransform G Q x default := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := (eval_treeIterate_mem_Icc hΦ hx.1 zero_le_one hxτ j).1
        rw [treeIterate_succ, eval_mul, eval_X, eval_comp, ← hroot x _ hx.1 hj, hnode x]
        gcongr
    refine le_antisymm hup ((ENNReal.ofReal_le_iff_le_toReal hne).2 ?_)
    exact Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hx.1 n))
      fun N => (sum_range_treeCoeff_mul_pow_le hΦ hx.1 N).trans
        ((ENNReal.ofReal_le_iff_le_toReal hne).1 (hlow N))
  -- read the strata off the size transform
  set s : ℕ → ℝ := fun n => (G.strataSum Q default n 1).toReal with hs
  have hsof : ∀ n, G.strataSum Q default n 1 = ENNReal.ofReal (s n) := fun n =>
    (ENNReal.ofReal_toReal (Skeleton.strataSum_one_ne_top Q default n)).symm
  have hs0 : ∀ n, 0 ≤ s n := fun n => ENNReal.toReal_nonneg
  have hser : ∀ x ∈ Icc 0 ρ, (Summable fun n => s n * x ^ n) ∧
      ∑' n, s n * x ^ n = ∑' n, Φ.treeCoeff n * x ^ n := by
    intro x hx
    have hT := hZ x hx
    have hterm : ∀ n, ENNReal.ofReal x ^ n * G.strataSum Q default n 1
        = ENNReal.ofReal (s n * x ^ n) := fun n => by
      rw [hsof, ENNReal.ofReal_mul (hs0 n), ENNReal.ofReal_pow hx.1, mul_comm]
    rw [BranchingGap.sizeTransform_eq_tsum_strataSum] at hT
    simp only [hterm] at hT
    have hne : ∑' n, ENNReal.ofReal (s n * x ^ n) ≠ ⊤ := by rw [hT]; exact ENNReal.ofReal_ne_top
    have hsum : Summable fun n => s n * x ^ n := by
      have := ENNReal.summable_toReal hne
      simpa [ENNReal.toReal_ofReal (mul_nonneg (hs0 _) (pow_nonneg hx.1 _))] using this
    refine ⟨hsum, ?_⟩
    have := congrArg ENNReal.toReal hT
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal
      (tsum_nonneg fun n => mul_nonneg (treeCoeff_nonneg hΦ n) (pow_nonneg hx.1 n))] at this
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hs0 _) (pow_nonneg hx.1 _))] using this
  have hρmem : ρ ∈ Icc 0 ρ := ⟨hρ.le, le_rfl⟩
  have heq := eq_of_tsum_mul_pow_eq hρ
    (by simpa [Real.norm_of_nonneg (hs0 _)] using (hser ρ hρmem).1)
    (by simpa [Real.norm_of_nonneg (treeCoeff_nonneg hΦ _)] using
      summable_treeCoeff_mul_pow hΦ hρ.le zero_le_one hρτ)
    fun x hx => (hser x ⟨hx.1.le, hx.2.le⟩).2
  rw [hsof, show s n = Φ.treeCoeff n from congrFun heq n]

/-- The real reading of `strataSum_eq_ofReal_treeCoeff`: the mass of the derivations of size `n` is
the `n`-th tree-function coefficient of the offspring polynomial, on a one-rule skeleton at
nonnegative rows. -/
theorem toReal_strataSum_eq_treeCoeff {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (n : ℕ) :
    (G.strataSum Q default n 1).toReal = (G.offspringPolynomial Q).treeCoeff n := by
  rw [strataSum_eq_ofReal_treeCoeff hQ,
    ENNReal.toReal_ofReal (treeCoeff_nonneg (coeff_offspringPolynomial_nonneg hQ) n)]

/-- **The size law of a one-rule grammar.** At nonnegative rows `Q` whose offspring polynomial
`Φ = Φ_Q` has `Φ(0) > 0` (a production without references carries positive row) and is
aperiodic, at the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), the mass of
the derivations of size `n` satisfies `~ c / (2√π) · n^{−3/2} · ρ^{−n}`,
`c = √(2 Φ(τ)/Φ″(τ))`. -/
theorem isEquivalent_toReal_strataSum {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (h0 : 0 < (G.offspringPolynomial Q).coeff 0)
    (hgcd : (G.offspringPolynomial Q).support.gcd id = 1) {ρ τ : ℝ} (hτ : 0 < τ)
    (hchar : (G.offspringPolynomial Q).eval τ
      = τ * (derivative (G.offspringPolynomial Q)).eval τ)
    (hρτ : ρ * (G.offspringPolynomial Q).eval τ = τ) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q default n 1).toReal)
      (fun n : ℕ => √(2 * (G.offspringPolynomial Q).eval τ
          / (derivative (derivative (G.offspringPolynomial Q))).eval τ) / (2 * √Real.pi) *
        (n : ℝ) ^ (-(3 / 2) : ℝ) * ρ⁻¹ ^ n) := by
  simp_rw [toReal_strataSum_eq_treeCoeff hQ]
  exact isEquivalent_treeCoeff (coeff_offspringPolynomial_nonneg hQ) h0 hgcd hτ hchar hρτ

/-- **Otter's size law for a critical one-rule grammar.** Let `Q` be a proper law on a
one-rule skeleton, critical (the `1 × 1` mean matrix is `1`: one expected reference per
production), aperiodic (the numbers of references of the productions with a positive row have
greatest common divisor `1`) and nonlinear (a production with at least two references has a
positive row). Then the mass of the derivations of size `n` satisfies
`~ n^{−3/2} / √(2π σ²)`, where `σ² = Σ_p Q(p) c_p (c_p − 1)` is the second factorial moment of
the number of references (the offspring variance, at mean one). -/
theorem isEquivalent_toReal_strataSum_of_critical {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcrit : G.meanMatrix Q default default = 1)
    (hgcd : ((Finset.univ.filter fun p => 0 < Q default p).gcd
      fun p => G.mult default p default) = 1)
    (hnl : ∃ p, 2 ≤ G.mult default p default ∧ 0 < Q default p) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q default n 1).toReal)
      (fun n : ℕ => (√(2 * Real.pi * ∑ p, Q default p * G.mult default p default *
        (G.mult default p default - 1)))⁻¹ * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨p₀, hp₀, hq₀⟩ := hnl
  have hsum : ∑ p, Q default p = 1 := hQ.2 default
  have hmean : ∑ p, Q default p * (G.mult default p default : ℝ) = 1 := by
    rw [← hcrit, meanMatrix_apply]
  set Φ := G.offspringPolynomial Q with hΦdef
  have hΦ1 : Φ.eval 1 = 1 := by rw [hΦdef, eval_offspringPolynomial]; simpa using hsum
  have hΦ'1 : (derivative Φ).eval 1 = 1 := by
    rw [hΦdef, eval_derivative_offspringPolynomial_one, hcrit]
  have h0 : 0 < Φ.coeff 0 := by
    rw [hΦdef, coeff_offspringPolynomial]
    have hlt : ∑ p, Q default p * (1 - G.mult default p default)
        < ∑ p, if 0 = G.mult default p default then Q default p else 0 := by
      refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩
      · split_ifs with h
        · rw [← h]
          simp
        · have : (1 : ℝ) ≤ G.mult default p default := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ne.symm h)
          nlinarith [hQ.1 default p]
      · rw [if_neg (by omega)]
        have : (2 : ℝ) ≤ G.mult default p₀ default := by exact_mod_cast hp₀
        nlinarith
    have hz : ∑ p, Q default p * (1 - (G.mult default p default : ℝ)) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hmean, sub_self]
    linarith
  have hgcd' : Φ.support.gcd id = 1 := by
    rw [hΦdef, support_offspringPolynomial hQ.1, Finset.gcd_image]
    exact hgcd
  have hchar : Φ.eval 1 = 1 * (derivative Φ).eval 1 := by rw [hΦ1, hΦ'1, one_mul]
  have hρτ : (1 : ℝ) * Φ.eval 1 = 1 := by rw [hΦ1, one_mul]
  have h := isEquivalent_toReal_strataSum hQ.1 h0 hgcd' one_pos hchar hρτ
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative
    (coeff_offspringPolynomial_nonneg hQ.1) h0 hchar
  have hσ := eval_derivative_derivative_pos (coeff_offspringPolynomial_nonneg hQ.1) hm hpos one_pos
  rw [eval_derivative_derivative_offspringPolynomial_one] at hσ h
  rw [hΦdef] at hΦ1
  refine h.congr_right (.of_forall fun n => ?_)
  simp only [hΦ1, inv_one, one_pow, mul_one]
  congr 1
  set σ := ∑ p, Q default p * G.mult default p default * ((G.mult default p default : ℝ) - 1)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < √2 := by positivity
  have hsπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ
  field_simp
  linear_combination h2

end PricedGrammars.Skeleton

end
