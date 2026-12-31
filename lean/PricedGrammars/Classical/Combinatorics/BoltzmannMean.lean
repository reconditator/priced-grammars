/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The mean size of a Boltzmann model

Let every object `i` of a combinatorial class carry a size `a i ∈ ℕ` and a nonnegative weight
`w i`, with weighted generating function `C(x) = Σ_i w_i·x^{a_i}`, read over the positive reals
where it converges. The **Boltzmann model** at parameter `x` draws `i` with probability
`w_i·x^{a_i}/C(x)`; it is the power series distribution of `C`. This file proves the classical
facts about its size:

* the weighted moments `M_k(x) = Σ_i w_i·(a_i)^k·x^{a_i}` converge wherever `C` converges at a
  larger point, and may be differentiated term by term: `M_k′ = M_{k+1}/x`;
* the mean size is `𝔼_x[N] = M₁/M₀ = x·C′(x)/C(x)`;
* **Noack's identity**: `d/dx 𝔼_x[N] = Var_x[N]/x`;
* on a nonempty domain of convergence the mean size is strictly increasing if and only if two
  objects of positive weight have different sizes; otherwise it is constant.

## Main definitions

* `Boltzmann.moment w a k x` — the weighted moment `Σ_i w_i·(a_i)^k·x^{a_i}` (`k = 0` gives `C`).
* `Boltzmann.meanSize w a x` — the mean size `M₁(x)/M₀(x)`.
* `Boltzmann.varianceSize w a x` — the variance of the size `M₂/M₀ − (M₁/M₀)²`.

## Main results

* `Boltzmann.summable_moment_of_lt`, `Boltzmann.summable_moment` — below a point of convergence of
  `C` every weighted moment converges (nonnegative weights).
* `Boltzmann.hasDerivAt_moment` — term-by-term differentiation, `M_k′ = M_{k+1}/x`.
* `Boltzmann.meanSize_eq_mul_deriv_div` — `𝔼_x[N] = x·C′(x)/C(x)`.
* `Boltzmann.hasDerivAt_meanSize` — **Noack's identity** `d/dx 𝔼_x[N] = Var_x[N]/x`, given one
  object of positive weight.
* `Boltzmann.varianceSize_eq_tsum` — the variance is `Σ_i w_i·(a_i − 𝔼_x[N])²·x^{a_i}/C(x)`.
* `Boltzmann.varianceSize_pos` — it is positive when two objects of positive weight have
  different sizes.
* `Boltzmann.strictMonoOn_meanSize` — the mean size is strictly increasing on the domain of
  convergence when two objects of positive weight have different sizes.
* `Boltzmann.meanSize_eq_of_forall` — **the constant case**: when every object of positive weight
  has size `n` and one exists, the mean size is `n`.
* `Boltzmann.strictMonoOn_meanSize_iff` — for a nonempty domain of convergence, the mean size is
  strictly increasing if and only if two objects of positive weight have different sizes.
* `Boltzmann.continuousOn_moment`, `Boltzmann.continuousOn_meanSize` — continuity on the domain.

## Modeling decisions

* **The domain of convergence is an interval `(0, r)`** with `r ∈ [0, ∞]`, written as the set
  `{y : ℝ | 0 < y ∧ ENNReal.ofReal y < r}`; the standing hypothesis is that `C` converges at every
  point of it. Where a series diverges it is Mathlib's junk `tsum` (value `0`).
* **Weights are real and nonnegative** (`∀ i, 0 ≤ w i`); unit weights `w ≡ 1` give the
  unweighted class. Objects of weight `0` are invisible to the model, which is why the
  non-degeneracy conditions speak of objects of positive weight.
* **The mean size is a quotient of series**, `M₁/M₀`, with Mathlib's convention `y/0 = 0`: when no
  object has positive weight it is `0`.
* `C` is `Boltzmann.moment w a 0`; its derivative in `meanSize_eq_mul_deriv_div` is Mathlib's
  `deriv`, which the hypotheses make an honest derivative.

## Scope

* Derivatives, continuity and monotonicity are treated at positive arguments only; nothing is said
  of the singular behaviour of the model at the endpoint `r`.
* Sizes are natural numbers; no multivariate (several-parameter) Boltzmann model.
* The model is described through its moments; the probability law `w_i·x^{a_i}/C(x)` itself is not
  constructed as a measure here, and the link with the cumulant generating function of the size
  (`t = log x`) is not stated.

## References

* P. Duchon, P. Flajolet, G. Louchard and G. Schaeffer, *Boltzmann samplers for the random
  generation of combinatorial structures*, Combin. Probab. Comput. 13 (2004), 577–625, §2.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009).
* A. Noack, *A class of random variables with discrete distributions*, Ann. Math. Statist. 21
  (1950), 127–132.
* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley
  (2005), §2.2.

## Tags

Boltzmann model, power series distribution, generating function, mean size, variance
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace ENNReal

/-- Inside `(0, r)` there is a larger point of the domain: if `ofReal x < r` then
`ofReal x' < r` for some `x' > x`. -/
theorem exists_gt_of_ofReal_lt {r : ℝ≥0∞} {x : ℝ} (hxr : ENNReal.ofReal x < r) :
    ∃ x' : ℝ, x < x' ∧ ENNReal.ofReal x' < r := by
  obtain ⟨z, -, hxz, hzr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hxr
  exact ⟨z, (ENNReal.ofReal_lt_ofReal_iff'.1 hxz).1, hzr⟩

end ENNReal

namespace Boltzmann

variable {ι : Type*} (w : ι → ℝ) (a : ι → ℕ)

/-- **The `k`-th weighted moment** `M_k(x) = Σ_i w_i·(a_i)^k·x^{a_i}` of a class with sizes `a`
and weights `w`, a real `tsum` (Mathlib's junk value `0` where it does not converge). The zeroth
moment is the weighted generating function `C(x) = Σ_i w_i·x^{a_i}`. -/
noncomputable def moment (k : ℕ) (x : ℝ) : ℝ := ∑' i, w i * (a i : ℝ) ^ k * x ^ a i

/-- **The mean size** `M₁(x)/M₀(x)` of the Boltzmann model: the mean of the size under the law
`w_i·x^{a_i}/C(x)`. JUNK VALUE: `0` where `M₀(x) = 0` or either series diverges. -/
noncomputable def meanSize (x : ℝ) : ℝ := moment w a 1 x / moment w a 0 x

/-- **The variance of the size** `M₂(x)/M₀(x) − (M₁(x)/M₀(x))²` under the Boltzmann model. JUNK
VALUES: `0` where `M₀(x) = 0` or diverges; a divergent `M₁(x)` or `M₂(x)` enters as `0`. -/
noncomputable def varianceSize (x : ℝ) : ℝ := moment w a 2 x / moment w a 0 x - meanSize w a x ^ 2

variable {w a}

/-- The zeroth moment is the weighted generating function. -/
theorem moment_zero (x : ℝ) : moment w a 0 x = ∑' i, w i * x ^ a i := by
  simp [moment]

/-! ### Convergence and term-by-term differentiation -/

/-- **Below a point of convergence every moment converges**: if `Σ w_i·y^{a_i}` converges, the
weights are nonnegative and `0 ≤ x < y`, then `Σ w_i·(a_i)^k·x^{a_i}` converges. -/
theorem summable_moment_of_lt (hw : ∀ i, 0 ≤ w i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : Summable fun i => w i * y ^ a i) (k : ℕ) :
    Summable fun i => w i * (a i : ℝ) ^ k * x ^ a i := by
  have hy0 : 0 < y := hx.trans_lt hxy
  have habs : |x / y| < 1 := by
    rw [abs_of_nonneg (div_nonneg hx hy0.le)]; exact (div_lt_one hy0).2 hxy
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k habs).bddAbove_range
  refine Summable.of_nonneg_of_le (fun i => by have := hw i; positivity) (fun i => ?_)
    (hy.mul_left B)
  have h1 : (a i : ℝ) ^ k * (x / y) ^ a i ≤ B := hB ⟨a i, rfl⟩
  have hwi := hw i
  calc w i * (a i : ℝ) ^ k * x ^ a i = ((a i : ℝ) ^ k * (x / y) ^ a i) * (w i * y ^ a i) := by
        rw [div_pow]; field_simp
    _ ≤ B * (w i * y ^ a i) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Inside the domain of convergence every moment converges. Here the weights `w` are nonnegative.
-/
theorem summable_moment (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) (k : ℕ) :
    Summable fun i => w i * (a i : ℝ) ^ k * x ^ a i := by
  obtain ⟨x', hxx', hx'r⟩ := ENNReal.exists_gt_of_ofReal_lt hxr
  exact summable_moment_of_lt hw hx.le hxx' (hsum x' (hx.trans hxx') hx'r) k

/-- **Term-by-term differentiation**: inside the domain of convergence the moment `M_k` has
derivative `M_{k+1}(x)/x` at `x`. Here the weights `w` are nonnegative. -/
theorem hasDerivAt_moment (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) (k : ℕ) :
    HasDerivAt (moment w a k) (moment w a (k + 1) x / x) x := by
  obtain ⟨x', hxx', hx'r⟩ := ENNReal.exists_gt_of_ofReal_lt hxr
  have hx'0 : 0 < x' := hx.trans hxx'
  have hu : Summable fun i => w i * (a i : ℝ) ^ (k + 1) * x' ^ a i / x' :=
    (summable_moment hw hsum hx'0 hx'r (k + 1)).div_const x'
  have hderiv : ∀ i, ∀ y ∈ Set.Ioo (0 : ℝ) x',
      HasDerivAt (fun z => w i * (a i : ℝ) ^ k * z ^ a i)
        (w i * (a i : ℝ) ^ k * ((a i : ℝ) * y ^ (a i - 1))) y :=
    fun i y _ => (hasDerivAt_pow (a i) y).const_mul _
  have hbound : ∀ i, ∀ y ∈ Set.Ioo (0 : ℝ) x',
      ‖w i * (a i : ℝ) ^ k * ((a i : ℝ) * y ^ (a i - 1))‖
        ≤ w i * (a i : ℝ) ^ (k + 1) * x' ^ a i / x' := by
    intro i y hy
    have hwi := hw i
    rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
    · simp [h0]
    · have hle : y ^ (a i - 1) ≤ x' ^ (a i - 1) := pow_le_pow_left₀ hy.1.le hy.2.le _
      have hx'pow : x' ^ a i / x' = x' ^ (a i - 1) := by
        rw [div_eq_iff hx'0.ne', ← pow_succ, Nat.sub_add_cancel hpos]
      have hy0 : 0 ≤ y := hy.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_div_assoc, hx'pow, pow_succ]
      calc w i * (a i : ℝ) ^ k * ((a i : ℝ) * y ^ (a i - 1))
          = w i * (a i : ℝ) ^ k * (a i : ℝ) * y ^ (a i - 1) := by ring
        _ ≤ w i * (a i : ℝ) ^ k * (a i : ℝ) * x' ^ (a i - 1) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = w i * ((a i : ℝ) ^ k * (a i : ℝ)) * x' ^ (a i - 1) := by ring
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbound
    (y₀ := x) ⟨hx, hxx'⟩ (summable_moment hw hsum hx hxr k) ⟨hx, hxx'⟩
  refine h.congr_deriv ?_
  change _ = (∑' i, w i * (a i : ℝ) ^ (k + 1) * x ^ a i) / x
  rw [← tsum_div_const]
  refine tsum_congr fun i => ?_
  symm
  rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
  · simp [h0]
  · rw [div_eq_iff hx.ne', pow_succ]
    have : x ^ (a i - 1) * x = x ^ a i := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    calc w i * ((a i : ℝ) ^ k * (a i : ℝ)) * x ^ a i
        = w i * ((a i : ℝ) ^ k * (a i : ℝ)) * (x ^ (a i - 1) * x) := by rw [this]
      _ = w i * (a i : ℝ) ^ k * ((a i : ℝ) * x ^ (a i - 1)) * x := by ring

/-! ### Positivity -/

/-- Every moment is nonnegative at a nonnegative argument (nonnegative weights). -/
theorem moment_nonneg (hw : ∀ i, 0 ≤ w i) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ moment w a k y :=
  tsum_nonneg fun i => by have := hw i; positivity

/-- The weighted generating function is positive at a positive point of convergence as soon as one
object has positive weight. Here the weights `w` are nonnegative. -/
theorem moment_zero_pos (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) {y : ℝ} (hy : 0 < y)
    (hs : Summable fun i => w i * y ^ a i) : 0 < moment w a 0 y := by
  rw [moment_zero]
  exact hs.tsum_pos (fun j => by have := hw j; positivity) i (by positivity)

/-- The mean size is nonnegative at a nonnegative argument. Here the weights `w` are nonnegative. -/
theorem meanSize_nonneg (hw : ∀ i, 0 ≤ w i) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ meanSize w a y :=
  div_nonneg (moment_nonneg hw 1 hy) (moment_nonneg hw 0 hy)

/-! ### The mean size and its derivative -/

/-- **The mean size is `x·C′(x)/C(x)`**: inside the domain of convergence, with `C = M₀`. Here the
weights `w` are nonnegative. -/
theorem meanSize_eq_mul_deriv_div (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) :
    meanSize w a x = x * deriv (moment w a 0) x / moment w a 0 x := by
  rw [(hasDerivAt_moment hw hsum hx hxr 0).deriv, meanSize, mul_div_cancel₀ _ hx.ne']

/-- **The variance as a centred series**: at a positive point where the moments converge and some
object has positive weight, `Var_x[N] = Σ_i w_i·(a_i − 𝔼_x[N])²·x^{a_i} / C(x)`. Here the weights
`w` are nonnegative. -/
theorem varianceSize_eq_tsum (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) {y : ℝ} (hy : 0 < y)
    (hs : ∀ k : ℕ, Summable fun i => w i * (a i : ℝ) ^ k * y ^ a i) :
    varianceSize w a y
      = (∑' l, w l * ((a l : ℝ) - meanSize w a y) ^ 2 * y ^ a l) / moment w a 0 y := by
  have h0 : 0 < moment w a 0 y := moment_zero_pos hw hi hy (by simpa using hs 0)
  set e := meanSize w a y with he
  have hterm : ∀ l, w l * ((a l : ℝ) - e) ^ 2 * y ^ a l
      = (w l * (a l : ℝ) ^ 2 * y ^ a l - 2 * e * (w l * (a l : ℝ) ^ 1 * y ^ a l))
        + e ^ 2 * (w l * (a l : ℝ) ^ 0 * y ^ a l) := fun l => by ring
  rw [tsum_congr hterm, Summable.tsum_add ((hs 2).sub ((hs 1).mul_left _)) ((hs 0).mul_left _),
    Summable.tsum_sub (hs 2) ((hs 1).mul_left _), Summable.tsum_mul_left _ (hs 1),
    Summable.tsum_mul_left _ (hs 0)]
  change _ = (moment w a 2 y - 2 * e * moment w a 1 y + e ^ 2 * moment w a 0 y) / moment w a 0 y
  rw [varianceSize, ← he, he, meanSize]
  field_simp
  ring

/-- **The variance is positive** when two objects of positive weight have different sizes, at a
positive point where the moments converge. Here the weights `w` are nonnegative. -/
theorem varianceSize_pos (hw : ∀ i, 0 ≤ w i) {y : ℝ} (hy : 0 < y)
    (hs : ∀ k : ℕ, Summable fun i => w i * (a i : ℝ) ^ k * y ^ a i) {i j : ι} (hi : 0 < w i)
    (hj : 0 < w j) (hij : a i ≠ a j) : 0 < varianceSize w a y := by
  have h0 : 0 < moment w a 0 y := moment_zero_pos hw hi hy (by simpa using hs 0)
  rw [varianceSize_eq_tsum hw hi hy hs]
  refine div_pos ?_ h0
  set e := meanSize w a y
  have hsq : Summable fun l => w l * ((a l : ℝ) - e) ^ 2 * y ^ a l := by
    have hterm : (fun l => w l * ((a l : ℝ) - e) ^ 2 * y ^ a l)
        = fun l => (w l * (a l : ℝ) ^ 2 * y ^ a l - 2 * e * (w l * (a l : ℝ) ^ 1 * y ^ a l))
          + e ^ 2 * (w l * (a l : ℝ) ^ 0 * y ^ a l) := funext fun l => by ring
    rw [hterm]
    exact ((hs 2).sub ((hs 1).mul_left _)).add ((hs 0).mul_left _)
  have hnn : ∀ l, 0 ≤ w l * ((a l : ℝ) - e) ^ 2 * y ^ a l := fun l => by
    have := hw l; positivity
  have hterm_pos : ∀ l, 0 < w l → (a l : ℝ) ≠ e → 0 < w l * ((a l : ℝ) - e) ^ 2 * y ^ a l :=
    fun l hl hne => by
      have : 0 < ((a l : ℝ) - e) ^ 2 := by positivity [sub_ne_zero.2 hne]
      positivity
  by_cases hie : (a i : ℝ) = e
  · have hje : (a j : ℝ) ≠ e := fun hje => hij (by exact_mod_cast hie.trans hje.symm)
    exact hsq.tsum_pos hnn j (hterm_pos j hj hje)
  · exact hsq.tsum_pos hnn i (hterm_pos i hi hie)

/-- **Noack's identity**: inside the domain of convergence, when some object has positive weight,
the derivative of the mean size is the variance of the size divided by the argument,
`d/dx 𝔼_x[N] = Var_x[N]/x`. Here the weights `w` are nonnegative. -/
theorem hasDerivAt_meanSize (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) :
    HasDerivAt (meanSize w a) (varianceSize w a x / x) x := by
  have h0 := moment_zero_pos hw hi hx (hsum x hx hxr)
  refine ((hasDerivAt_moment hw hsum hx hxr 1).div (hasDerivAt_moment hw hsum hx hxr 0)
    h0.ne').congr_deriv ?_
  rw [varianceSize, meanSize]
  field_simp

/-! ### Monotonicity of the mean size -/

/-- The domain `(0, r)` is open. -/
theorem isOpen_domain (r : ℝ≥0∞) : IsOpen {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)

/-- The domain `(0, r)` is order-connected, hence convex. -/
theorem ordConnected_domain (r : ℝ≥0∞) :
    Set.OrdConnected {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2⟩⟩

/-- **The moments are continuous on the domain of convergence.** Here the weights `w` are
nonnegative. -/
theorem continuousOn_moment (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i) (k : ℕ) :
    ContinuousOn (moment w a k) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} :=
  fun _ hx => (hasDerivAt_moment hw hsum hx.1 hx.2 k).continuousAt.continuousWithinAt

/-- **The mean size is continuous on the domain of convergence** when some object has positive
weight. Here the weights `w` are nonnegative. -/
theorem continuousOn_meanSize (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i) :
    ContinuousOn (meanSize w a) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} :=
  fun _ hx => (hasDerivAt_meanSize hw hi hsum hx.1 hx.2).continuousAt.continuousWithinAt

/-- **The mean size is strictly increasing** on the domain of convergence when two objects of
positive weight have different sizes: by Noack's identity its derivative is the (positive) variance
of the size divided by the argument. Here the weights `w` are nonnegative. -/
theorem strictMonoOn_meanSize (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i)
    {i j : ι} (hi : 0 < w i) (hj : 0 < w j) (hij : a i ≠ a j) :
    StrictMonoOn (meanSize w a) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} := by
  refine strictMonoOn_of_deriv_pos (ordConnected_domain r).convex
    (continuousOn_meanSize hw hi hsum) fun x hx => ?_
  rw [(isOpen_domain r).interior_eq] at hx
  rw [(hasDerivAt_meanSize hw hi hsum hx.1 hx.2).deriv]
  exact div_pos (varianceSize_pos hw hx.1 (summable_moment hw hsum hx.1 hx.2) hi hj hij) hx.1

/-- **The constant case**: when every object of positive weight has size `n` and one exists, the
mean size is `n` at every positive point of convergence. Here the weights `w` are nonnegative. -/
theorem meanSize_eq_of_forall (hw : ∀ i, 0 ≤ w i) {n : ℕ} (hn : ∀ i, 0 < w i → a i = n)
    {i : ι} (hi : 0 < w i) {y : ℝ} (hy : 0 < y) (hs : Summable fun i => w i * y ^ a i) :
    meanSize w a y = n := by
  have h0 := moment_zero_pos hw hi hy hs
  have h1 : moment w a 1 y = n * moment w a 0 y := by
    rw [moment, moment, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rcases (hw l).lt_or_eq with hl | hl
    · rw [hn l hl]; ring
    · rw [← hl]; ring
  rw [meanSize, h1, mul_div_cancel_right₀ _ h0.ne']

/-- **Strict monotonicity, characterised**: on a nonempty domain of convergence (`0 < r`) the mean
size is strictly increasing if and only if two objects of positive weight have different sizes;
otherwise it is constant (`meanSize_eq_of_forall`). Here the weights `w` are nonnegative. -/
theorem strictMonoOn_meanSize_iff (hw : ∀ i, 0 ≤ w i) {r : ℝ≥0∞} (hr : 0 < r)
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => w i * y ^ a i) :
    StrictMonoOn (meanSize w a) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} ↔
      ∃ i j, 0 < w i ∧ 0 < w j ∧ a i ≠ a j := by
  refine ⟨fun hmono => ?_, fun ⟨i, j, hi, hj, hij⟩ => strictMonoOn_meanSize hw hsum hi hj hij⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨z, -, hz0, hzr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hz : 0 < z := ENNReal.ofReal_pos.1 hz0
  have hz2 : ENNReal.ofReal (z / 2) < r :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hzr
  have hlt := hmono ⟨half_pos hz, hz2⟩ ⟨hz, hzr⟩ (by linarith)
  have hconst : ∀ y, 0 < y → ENNReal.ofReal y < r → meanSize w a y = meanSize w a z := by
    by_cases hex : ∃ i, 0 < w i
    · obtain ⟨i, hi⟩ := hex
      have hn : ∀ l, 0 < w l → a l = a i := fun l hl => hcon l i hl hi
      intro y hy hyr
      rw [meanSize_eq_of_forall hw hn hi hy (hsum y hy hyr),
        meanSize_eq_of_forall hw hn hi hz (hsum z hz hzr)]
    · push Not at hex
      have hw0 : ∀ l, w l = 0 := fun l => le_antisymm (hex l) (hw l)
      intro y _ _
      simp [meanSize, moment, hw0]
  rw [hconst _ (half_pos hz) hz2] at hlt
  exact lt_irrefl _ hlt

end Boltzmann
