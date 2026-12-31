/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.CountingFunction
public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Classical.SingularityAnalysis.RegularVariation
import Mathlib.Algebra.Order.Star.Real

/-!
# The occupancy asymptotic, almost surely

The **ratio-grade** upgrade of `KarlinOccupancy`: for i.i.d. sampling from a law
`P` on a countable alphabet whose threshold counting function `ν` is regularly
varying of index `γ ∈ (0,1)`,

    `U(N) / ν(N) → Γ(1 − γ)`   almost surely,

where `U(N)` is the number of distinct values among the first `N` draws of an
infinite sample (`ProbabilityTheory.Occupancy.distinctCountUpto`).

`AlmostSureExponent` proves exponent-grade statements about `U(N)`. This file
proves the ratio statement, with the deterministic normaliser `ν(N)` in the
denominator.

## Main definitions

* `gridPt A lam k`, `gridIdx A lam N` — the geometric checkpoints
  `N_k = ⌈A·λ^k⌉` and the index locating `N` between two of them.
* `tolSeq c n`, `lamSeq n` — the tolerance schedule `θ_n ↓ 0` and the
  grid-ratio schedule `λ_n ↓ 1`.
* `mean P N` — the mean number of distinct values among `N` i.i.d. draws
  from `P`.

## Main results

* `ae_tendsto_distinctCountUpto_div_nuR` — the headline: for a probability measure `P` on a
  countable alphabet with measurable singletons, if the threshold counting function
  `ν(x) = #{τ : P{τ} ≥ 1/x}` (`ProbabilityTheory.Occupancy.nuR`, `0` for `x ≤ 0`) is regularly
  varying
  of index `γ ∈ (0,1)` (`RegularVariation.RegularlyVarying`: `ν(λx)/ν(x) → λ^γ` for every
  `λ > 0`), then almost surely `U(N)/ν(N) → Γ(1 − γ)`.
* `ae_eventually_ratio_le_and_le` — the workhorse, under the same hypotheses at a fixed grid
  ratio `λ > 1` and tolerance `0 < θ ≤ 1` with `θ < Γ(1 − γ)`.

## Modeling decisions

* **An abstract sampling model.** The alphabet `T` is a countable measurable space with
  measurable singletons and `P` is any probability measure on it. A caller
  supplies the law, and the file reads only its atom masses `atomMass P`.
* **One infinite sample.** The draws are the coordinates of `Measure.infinitePi` of copies of
  `P`, so they are independent and identically distributed, and `U(N)` is the distinct count of
  the first `N` coordinates (`ProbabilityTheory.Occupancy.distinctCountUpto`).
* **Deterministic normaliser.** The ratio is taken against the threshold counting function
  `nuR (atomMass P)`, not against the mean `E[U(N)]`. The standing hypothesis is that this
  function is regularly varying of index `γ` with `0 < γ < 1`; nothing else is assumed of `P`.

## Scope

Only the regular-variation regime with index strictly between `0` and `1` is treated: the
boundary indices `0` and `1`, and laws whose counting function is not regularly varying, are not
covered. The draws are independent and identically distributed from one fixed law; a sequence of
different laws is not covered here. The convergence is almost sure and carries no rate, and there
is no fluctuation or central limit statement.

## Implementation notes

### What is used from other modules, and what is proved here

Used from `Occupancy`, `AlmostSureExponent` and `KarlinOccupancy`:

* `ProbabilityTheory.Occupancy.variance_distinctCount_le` — the `Var ≤ E` budget — through its
  infinite-sample transport `ProbabilityTheory.Occupancy.variance_distinctCountUpto_le`;
* `ProbabilityTheory.Occupancy.memLp_distinctCountUpto`,
  `ProbabilityTheory.Occupancy.monotone_distinctCountUpto`,
  `ProbabilityTheory.Occupancy.integral_distinctCountUpto` — the prefix observable and
  its mean, on the single infinite sample space `Measure.infinitePi`;
* `ProbabilityTheory.Occupancy.occupancy_le_and_le` — the deterministic two-sided
  `(Γ(1−γ) ± ε)·ν(N)` bracket on the mean.

Proved here with the grid ratio a free parameter, because a fixed grid ratio `2`
leaves an interpolation slack `2^β` that never shrinks — enough at exponent grade,
not at ratio grade:

* `measure_abs_sub_ge_le` — Chebyshev in the two-sided *fractional* form
  `P(|X − E X| ≥ ε·E X) ≤ 1/(ε²·E X)`, under `Var X ≤ E X`, `0 < E X` and `0 < ε`;
* `ae_eventually_abs_sub_lt` — the matching Borel–Cantelli step;
* `tsum_ofReal_inv_ne_top` — geometric summability of the Chebyshev costs at an
  **arbitrary** grid ratio `ρ > 1`;
* `gridPt`, `gridIdx` and their sandwich — checkpoints `N_k = ⌈A·λ^k⌉` with `λ`
  a free parameter, and the index `⌊log_λ(N/A)⌋` that locates `N` between two
  consecutive checkpoints.

The squeeze is written directly for the monotone normaliser `ν`, which is not
the index `N` itself.

### The route

By Chebyshev and Borel–Cantelli along a geometric grid of ratio `λ`, with the
monotone interpolation between checkpoints costing the factors `(1/λ)^γ` and
`(λ²)^γ` (`ae_eventually_ratio_le_and_le`), which tend to `1` as `λ ↓ 1`.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17
  (1967), 373–401

## Tags

occupancy, karlin, almost sure, borel-cantelli, chebyshev, regular variation
-/

@[expose] public section

open Filter Set MeasureTheory

open scoped Topology ENNReal Asymptotics

namespace ProbabilityTheory.Occupancy

open ProbabilityTheory.Occupancy RegularVariation

/-! ### Chebyshev and Borel–Cantelli at ratio grade -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- **Chebyshev at ratio grade.** Under the budget `Var ≤ E`, an observable deviates from its mean
by a fraction `ε` of the mean with probability at most `1/(ε²·E)`. Here `E` is the mean of the
square-integrable observable under a probability measure, `0 < E` and `0 < ε`. -/
theorem measure_abs_sub_ge_le {X : Ω → ℝ} (hX : MemLp X 2 Q)
    (hvar : ProbabilityTheory.variance X Q ≤ ∫ x, X x ∂Q)
    (hpos : 0 < ∫ x, X x ∂Q) {ε : ℝ} (hε : 0 < ε) :
    Q {ω | ε * (∫ x, X x ∂Q) ≤ |X ω - ∫ x, X x ∂Q|}
      ≤ ENNReal.ofReal (1 / (ε ^ 2 * ∫ x, X x ∂Q)) := by
  have hc : 0 < ε * ∫ x, X x ∂Q := by positivity
  refine (ProbabilityTheory.meas_ge_le_variance_div_sq hX hc).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos2 : (0 : ℝ) < ε ^ 2 * ∫ x, X x ∂Q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hvar hpos2.le]

/-- **Borel–Cantelli at ratio grade.** For square-integrable `Y k` under a probability measure with
`Var (Y k) ≤ E (Y k)` and `0 < E (Y k)`, if `0 < ε` and `∑ k, 1/(ε²·E (Y k))` is finite, then almost
surely `|Y k − E (Y k)| < ε·E (Y k)` for all large `k`. -/
theorem ae_eventually_abs_sub_lt {Y : ℕ → Ω → ℝ} (hmem : ∀ k, MemLp (Y k) 2 Q)
    (hvar : ∀ k, ProbabilityTheory.variance (Y k) Q ≤ ∫ x, Y k x ∂Q)
    (hpos : ∀ k, 0 < ∫ x, Y k x ∂Q) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑' k, ENNReal.ofReal (1 / (ε ^ 2 * ∫ x, Y k x ∂Q)) ≠ ⊤) :
    ∀ᵐ ω ∂Q, ∀ᶠ k in atTop, |Y k ω - ∫ x, Y k x ∂Q| < ε * ∫ x, Y k x ∂Q := by
  have hfin : (∑' k, Q {ω | ε * (∫ x, Y k x ∂Q) ≤ |Y k ω - ∫ x, Y k x ∂Q|}) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum
      (ENNReal.tsum_le_tsum fun k => measure_abs_sub_ge_le (hmem k) (hvar k) (hpos k) hε)
  filter_upwards [MeasureTheory.ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with k hk
  exact not_le.1 (by simpa using hk)

end Abstract

/-- **The Chebyshev costs are summable along a geometric grid** of arbitrary ratio `ρ > 1`: the sum
of `1/(ε²·m k)` is finite when `m k ≥ c·ρ^k` with `c > 0`, and `ε > 0`. The base-`2` version in
`AlmostSureExponent` is not usable at ratio grade, where the grid ratio has to be a free parameter.
-/
theorem tsum_ofReal_inv_ne_top {m : ℕ → ℝ} {c ρ ε : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
    (hε : 0 < ε) (hm : ∀ k, c * ρ ^ k ≤ m k) :
    ∑' k, ENNReal.ofReal (1 / (ε ^ 2 * m k)) ≠ ⊤ := by
  have hρ0 : (0 : ℝ) < ρ := lt_trans zero_lt_one hρ
  have hinv0 : (0 : ℝ) < ρ⁻¹ := inv_pos.2 hρ0
  have hmul : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hρ0)
  have hr1 : ρ⁻¹ < 1 := by nlinarith
  have hsummable : Summable fun k : ℕ => 1 / (ε ^ 2 * c) * ρ⁻¹ ^ k :=
    (summable_geometric_of_lt_one hinv0.le hr1).mul_left _
  have hterm : ∀ k : ℕ, 1 / (ε ^ 2 * m k) ≤ 1 / (ε ^ 2 * c) * ρ⁻¹ ^ k := by
    intro k
    have hρk : (0 : ℝ) < ρ ^ k := by positivity
    have hmk : (0 : ℝ) < m k := lt_of_lt_of_le (by positivity) (hm k)
    have heq : 1 / (ε ^ 2 * c) * ρ⁻¹ ^ k = 1 / (ε ^ 2 * (c * ρ ^ k)) := by
      rw [inv_pow, ← one_div, div_mul_div_comm, one_mul, mul_assoc]
    rw [heq]
    have hden : (0 : ℝ) < ε ^ 2 * (c * ρ ^ k) := by positivity
    exact one_div_le_one_div_of_le hden (by nlinarith [hm k])
  refine ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
  exact ENNReal.ofReal_ne_top

/-- Iterating a multiplicative lower step at an arbitrary ratio `lam ≥ 1`: if `c·f(x) ≤ f(lam·x)`
for every `x ≥ X₀`, with `X₀ > 0` and `c ≥ 0`, then `c^m·f(x) ≤ f(lam^m·x)` for every `x ≥ X₀`. -/
theorem pow_mul_le_of_step {f : ℝ → ℝ} {X₀ c lam : ℝ} (hX₀ : 0 < X₀) (hc : 0 ≤ c)
    (hlam : 1 ≤ lam) (hstep : ∀ x, X₀ ≤ x → c * f x ≤ f (lam * x)) :
    ∀ (m : ℕ) {x : ℝ}, X₀ ≤ x → c ^ m * f x ≤ f (lam ^ m * x) := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hX₀ hx
      have h1 : (1 : ℝ) ≤ lam ^ m := one_le_pow₀ hlam
      have hbase : X₀ ≤ lam ^ m * x := by nlinarith
      have h2 : lam ^ (m + 1) * x = lam * (lam ^ m * x) := by ring
      rw [h2]
      calc c ^ (m + 1) * f x = c * (c ^ m * f x) := by ring
        _ ≤ c * f (lam ^ m * x) := mul_le_mul_of_nonneg_left (ih hx) hc
        _ ≤ f (lam * (lam ^ m * x)) := hstep _ hbase

/-! ### The multiplicative step supplied by regular variation -/

/-- **The `λ`-step.** Regular variation of the counting function `nuR p` with positive index gives,
past a threshold, a genuine multiplicative gain `ρ > 1` per multiplication of the argument by
`λ > 1` — with `λ` a free parameter, which is exactly what the base-`2` machinery of
`AlmostSureExponent` cannot supply. -/
theorem exists_nuR_step {T : Type*} {p : T → ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (hRV : RegularlyVarying (nuR p) γ) {lam : ℝ} (hlam : 1 < lam) :
    ∃ X₁ ρ : ℝ, 1 ≤ X₁ ∧ 1 < ρ ∧ (∀ x, X₁ ≤ x → 0 < nuR p x) ∧
      ∀ x, X₁ ≤ x → ρ * nuR p x ≤ nuR p (lam * x) := by
  have hlam0 : (0 : ℝ) < lam := lt_trans zero_lt_one hlam
  have hlamγ : (1 : ℝ) < lam ^ γ :=
    Real.one_lt_rpow_iff_of_pos hlam0 |>.2 (Or.inl ⟨hlam, hγ0⟩)
  have hρ1 : (1 : ℝ) < (1 + lam ^ γ) / 2 := by linarith
  have hργ : (1 + lam ^ γ) / 2 < lam ^ γ := by linarith
  have hstep0 : ∀ᶠ x in atTop, (1 + lam ^ γ) / 2 < nuR p (lam * x) / nuR p x :=
    Filter.Tendsto.eventually_const_lt hργ (hRV lam hlam0)
  have hpos := eventually_pos_of_regularlyVarying hRV (nuR_nonneg p)
  obtain ⟨X₁, hX₁⟩ :=
    (hstep0.and (hpos.and (eventually_ge_atTop (1 : ℝ)))).exists_forall_of_atTop
  refine ⟨X₁, (1 + lam ^ γ) / 2, (hX₁ X₁ le_rfl).2.2, hρ1, fun x hx => (hX₁ x hx).2.1,
    fun x hx => ?_⟩
  have h := hX₁ x hx
  have hfx : 0 < nuR p x := h.2.1
  have h1 := h.1
  rw [lt_div_iff₀ hfx] at h1
  exact le_of_lt h1

/-! ### The geometric checkpoint grid -/

/-- The checkpoints `N_k = ⌈A·λ^k⌉`, a natural number, `0` where `A·λ^k` is not positive. -/
noncomputable def gridPt (A lam : ℝ) (k : ℕ) : ℕ := ⌈A * lam ^ k⌉₊

/-- The index of the last checkpoint at or below `N`. JUNK VALUE: `0` where `N < A`, at which no
checkpoint is at or below `N`. Here the reading is for `A > 0` and `λ > 1`. -/
noncomputable def gridIdx (A lam : ℝ) (N : ℕ) : ℕ := ⌊Real.logb lam ((N : ℝ) / A)⌋₊

/-- The checkpoint `N_k` is at least `A·λ^k`. -/
theorem le_gridPt (A lam : ℝ) (k : ℕ) :
    A * lam ^ k ≤ (gridPt A lam k : ℝ) := Nat.le_ceil _

/-- The checkpoint `N_k` overshoots `A·λ^k` by at most `1`, for `A ≥ 0` and `λ ≥ 0`. -/
theorem gridPt_le {A lam : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (k : ℕ) :
    (gridPt A lam k : ℝ) ≤ A * lam ^ k + 1 :=
  le_of_lt (Nat.ceil_lt_add_one (by positivity))

/-- The checkpoint at index `gridIdx A lam N` is at or below `N`, for `A > 0`, `λ > 1` and `A ≤ N`.
-/
theorem gridPt_gridIdx_le {A lam : ℝ} (hA : 0 < A) (hlam : 1 < lam) {N : ℕ}
    (hN : A ≤ (N : ℝ)) : (gridPt A lam (gridIdx A lam N) : ℝ) ≤ (N : ℝ) := by
  have hlam0 : (0 : ℝ) < lam := lt_trans zero_lt_one hlam
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hA hN
  have hq : (1 : ℝ) ≤ (N : ℝ) / A := (one_le_div hA).2 hN
  have hlog : 0 ≤ Real.logb lam ((N : ℝ) / A) := Real.logb_nonneg hlam hq
  have hfl : ((gridIdx A lam N : ℕ) : ℝ) ≤ Real.logb lam ((N : ℝ) / A) :=
    Nat.floor_le hlog
  have hpow : lam ^ ((gridIdx A lam N : ℕ) : ℝ) ≤ (N : ℝ) / A := by
    have h := (Real.rpow_le_rpow_left_iff hlam).2 hfl
    rwa [Real.rpow_logb hlam0 (ne_of_gt hlam) (div_pos hNpos hA)] at h
  rw [Real.rpow_natCast] at hpow
  have hle : A * lam ^ (gridIdx A lam N) ≤ (N : ℝ) := by
    rw [mul_comm, ← le_div_iff₀ hA]
    exact hpow
  have hnat : gridPt A lam (gridIdx A lam N) ≤ N := Nat.ceil_le.2 hle
  exact_mod_cast hnat

/-- `N` lies strictly below the next checkpoint's real scale, for `A > 0`, `λ > 1` and `A ≤ N`. -/
theorem lt_gridIdx_succ {A lam : ℝ} (hA : 0 < A) (hlam : 1 < lam) {N : ℕ}
    (hN : A ≤ (N : ℝ)) : (N : ℝ) < A * lam ^ (gridIdx A lam N + 1) := by
  have hlam0 : (0 : ℝ) < lam := lt_trans zero_lt_one hlam
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hA hN
  have hlt : Real.logb lam ((N : ℝ) / A) < ((gridIdx A lam N : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : (N : ℝ) / A < lam ^ (((gridIdx A lam N : ℕ) : ℝ) + 1) := by
    have h := (Real.rpow_lt_rpow_left_iff hlam).2 hlt
    rwa [Real.rpow_logb hlam0 (ne_of_gt hlam) (div_pos hNpos hA)] at h
  rw [Real.rpow_add hlam0, Real.rpow_natCast, Real.rpow_one] at hpow
  rw [div_lt_iff₀ hA] at hpow
  calc (N : ℝ) < lam ^ (gridIdx A lam N) * lam * A := hpow
    _ = A * lam ^ (gridIdx A lam N + 1) := by ring

/-- The checkpoint index diverges as `N → ∞`, for `A > 0` and `λ > 1`. -/
theorem tendsto_gridIdx {A lam : ℝ} (hA : 0 < A) (hlam : 1 < lam) :
    Tendsto (fun N : ℕ => gridIdx A lam N) atTop atTop := by
  have hlam0 : (0 : ℝ) < lam := lt_trans zero_lt_one hlam
  rw [tendsto_atTop_atTop]
  intro k₀
  refine ⟨⌈A * lam ^ k₀⌉₊, fun N hN => ?_⟩
  have hNge : A * lam ^ k₀ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hdiv : lam ^ k₀ ≤ (N : ℝ) / A := by rw [le_div_iff₀ hA, mul_comm]; exact hNge
  have hlog : (k₀ : ℝ) ≤ Real.logb lam ((N : ℝ) / A) := by
    have h1 : Real.logb lam (lam ^ (k₀ : ℕ)) ≤ Real.logb lam ((N : ℝ) / A) :=
      Real.logb_le_logb_of_le hlam (by positivity) hdiv
    rwa [← Real.rpow_natCast lam k₀, Real.logb_rpow hlam0 (ne_of_gt hlam)] at h1
  exact Nat.le_floor hlog

/-! ### Regular variation, read along the integers -/

/-- Read along the integers, regular variation gives the upper half of the dilation estimate:
`ν(cN) ≤ (c^γ + θ)·ν(N)` eventually in `N : ℕ`. Here `ν = nuR p` is regularly varying of index `γ`,
`c > 0` and `θ > 0`. -/
theorem eventually_nuR_mul_le {T : Type*} {p : T → ℝ} {γ : ℝ}
    (hRV : RegularlyVarying (nuR p) γ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, nuR p (c * (N : ℝ)) ≤ (c ^ γ + θ) * nuR p (N : ℝ) := by
  have hnat : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ => nuR p (c * (N : ℝ)) / nuR p (N : ℝ)) atTop (𝓝 (c ^ γ)) :=
    (hRV c hc).comp hnat
  have h2 : ∀ᶠ N : ℕ in atTop, nuR p (c * (N : ℝ)) / nuR p (N : ℝ) < c ^ γ + θ :=
    h.eventually_lt_const (by linarith)
  have h3 : ∀ᶠ N : ℕ in atTop, 0 < nuR p (N : ℝ) :=
    Filter.Eventually.natCast_atTop (eventually_pos_of_regularlyVarying hRV (nuR_nonneg p))
  filter_upwards [h2, h3] with N hN h3N
  rw [div_lt_iff₀ h3N] at hN
  linarith

/-- Read along the integers, regular variation gives the lower half of the dilation estimate:
`(c^γ − θ)·ν(N) ≤ ν(cN)` eventually in `N : ℕ`. Here `ν = nuR p` is regularly varying of index `γ`,
`c > 0` and `θ > 0`. -/
theorem eventually_le_nuR_mul {T : Type*} {p : T → ℝ} {γ : ℝ}
    (hRV : RegularlyVarying (nuR p) γ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, (c ^ γ - θ) * nuR p (N : ℝ) ≤ nuR p (c * (N : ℝ)) := by
  have hnat : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ => nuR p (c * (N : ℝ)) / nuR p (N : ℝ)) atTop (𝓝 (c ^ γ)) :=
    (hRV c hc).comp hnat
  have h2 : ∀ᶠ N : ℕ in atTop, c ^ γ - θ < nuR p (c * (N : ℝ)) / nuR p (N : ℝ) :=
    h.eventually_const_lt (by linarith)
  have h3 : ∀ᶠ N : ℕ in atTop, 0 < nuR p (N : ℝ) :=
    Filter.Eventually.natCast_atTop (eventually_pos_of_regularlyVarying hRV (nuR_nonneg p))
  filter_upwards [h2, h3] with N hN h3N
  rw [lt_div_iff₀ h3N] at hN
  linarith

/-! ### The two schedules driving `λ ↓ 1` -/

/-- The tolerance schedule `θ_n ↓ 0`, kept strictly below both `1` and `c` when `c > 0`. -/
noncomputable def tolSeq (c : ℝ) (n : ℕ) : ℝ := min 1 c / (2 * ((n : ℝ) + 1))

/-- The grid-ratio schedule `λ_n ↓ 1`. -/
noncomputable def lamSeq (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

/-- The tolerance schedule is strictly positive for `c > 0`. -/
theorem tolSeq_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < tolSeq c n :=
  div_pos (lt_min zero_lt_one hc) (by positivity)

/-- The tolerance schedule stays at or below `1`. -/
theorem tolSeq_le_one (c : ℝ) (n : ℕ) : tolSeq c n ≤ 1 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [tolSeq, div_le_one (by positivity)]
  have h1 : min 1 c ≤ 1 := min_le_left _ _
  linarith

/-- The tolerance schedule stays strictly below `c`, for `c > 0`. -/
theorem tolSeq_lt {c : ℝ} (hc : 0 < c) (n : ℕ) : tolSeq c n < c := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmin : (0 : ℝ) < min 1 c := lt_min zero_lt_one hc
  have hmc : min 1 c ≤ c := min_le_right _ _
  rw [tolSeq, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The grid-ratio schedule stays strictly above `1`. -/
theorem one_lt_lamSeq (n : ℕ) : 1 < lamSeq n := by
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [lamSeq]; linarith

/-- The tolerance schedule tends to `0`. -/
theorem tendsto_tolSeq (c : ℝ) : Tendsto (tolSeq c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact h1.const_div_atTop (min 1 c)

/-- The grid-ratio schedule tends to `1`; its terms are above `1` by `one_lt_lamSeq`. -/
theorem tendsto_lamSeq : Tendsto lamSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := h1.const_div_atTop 1
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
    tendsto_const_nhds.add h2
  rw [add_zero] at h3
  exact h3

/-! ### The i.i.d. sampling model -/

section Sampling

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- The mean number of distinct values among `N` i.i.d. draws from `P`. -/
noncomputable def mean (P : Measure T) (N : ℕ) : ℝ :=
  ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)

/-- On the infinite sample space the mean of the prefix observable `distinctCountUpto N` is
`mean P N`. Here `P` is a probability law and the draws are independent with law `P`. -/
theorem integral_distinctCountUpto_eq (P : Measure T) [IsProbabilityMeasure P] (N : ℕ) :
    ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω ∂(Measure.infinitePi fun _ : ℕ => P)
      = mean P N :=
  ProbabilityTheory.Occupancy.integral_distinctCountUpto (fun _ : ℕ => P) N

/-- **The `Var ≤ E` budget** for the prefix distinct count, transported to the infinite sample
space: under independent draws from the probability law `P` its variance is at most `mean P N`. -/
theorem variance_le_mean (P : Measure T) [IsProbabilityMeasure P] (N : ℕ) :
    ProbabilityTheory.variance (ProbabilityTheory.Occupancy.distinctCountUpto (T := T) N)
        (Measure.infinitePi fun _ : ℕ => P) ≤ mean P N := by
  have h := ProbabilityTheory.Occupancy.variance_distinctCountUpto_le (fun _ : ℕ => P) N
  rwa [integral_distinctCountUpto_eq P N] at h

/-- The prefix distinct count is square-integrable, so Chebyshev applies, under independent draws
from the probability law `P`. -/
theorem memLp_distinctCountUpto_const (P : Measure T) [IsProbabilityMeasure P] (N : ℕ) :
    MemLp (ProbabilityTheory.Occupancy.distinctCountUpto (T := T) N) 2
      (Measure.infinitePi fun _ : ℕ => P) :=
  ProbabilityTheory.Occupancy.memLp_distinctCountUpto (fun _ : ℕ => P) N

/-! ### The interpolated ratio bracket -/

/-- A checkpoint `⌈A λ^k⌉` is at least `A`, for `A ≥ 0` and `λ ≥ 1`. -/
private theorem le_gridPt_of_one_le {A lam : ℝ} (hA : 0 ≤ A) (hlam : 1 ≤ lam) (k : ℕ) :
    A ≤ (gridPt A lam k : ℝ) :=
  (le_mul_of_one_le_right hA (one_le_pow₀ hlam)).trans (le_gridPt A lam k)

/-- **The mean bracket and the concentration along the checkpoints.** Let the threshold counting
function `ν` of `P` be regularly varying of index `γ ∈ (0,1)`, `λ > 1` and
`0 < θ < Γ(1 − γ)`. There is `A ≥ 1` such that the mean number `E_N` of distinct values among
`N` draws satisfies `(Γ − θ) ν(N) ≤ E_N ≤ (Γ + θ) ν(N)` for every `N ≥ A`, and almost surely
`|U(N_k) − E_{N_k}| < θ E_{N_k}` for all large `k`, `N_k = ⌈A λ^k⌉`. -/
private theorem exists_ae_eventually_abs_distinctCountUpto_gridPt_lt (P : Measure T)
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularlyVarying (nuR (atomMass P)) γ) {lam θ : ℝ} (hlam : 1 < lam) (hθ0 : 0 < θ)
    (hθΓ : θ < Real.Gamma (1 - γ)) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ N : ℕ, A ≤ (N : ℝ) →
        (Real.Gamma (1 - γ) - θ) * nuR (atomMass P) (N : ℝ) ≤ mean P N ∧
          mean P N ≤ (Real.Gamma (1 - γ) + θ) * nuR (atomMass P) (N : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ k : ℕ in atTop,
        |ProbabilityTheory.Occupancy.distinctCountUpto (gridPt A lam k) ω -
            mean P (gridPt A lam k)| < θ * mean P (gridPt A lam k) := by
  set p : T → ℝ := atomMass P with hp_def
  have hsum : Summable p := summable_atomMass P
  set Γ : ℝ := Real.Gamma (1 - γ) with hΓ_def
  have hθΓnn : (0 : ℝ) ≤ Γ - θ := by linarith
  -- the λ-step supplied by regular variation
  obtain ⟨X₁, ρ, hX₁1, hρ1, hνpos, hstep⟩ := exists_nuR_step hγ0 hRV hlam
  have hX₁pos : (0 : ℝ) < X₁ := lt_of_lt_of_le zero_lt_one hX₁1
  have hρ0 : (0 : ℝ) < ρ := lt_trans zero_lt_one hρ1
  -- the threshold past which the deterministic bracket holds
  obtain ⟨N₀, hN₀⟩ := (occupancy_le_and_le P hγ0 hγ1 hRV hθ0).exists_forall_of_atTop
  set A : ℝ := max (max X₁ (N₀ : ℝ)) 1 with hA_def
  have hAX₁ : X₁ ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAN₀ : (N₀ : ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA1 : (1 : ℝ) ≤ A := le_max_right _ _
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
  have hνA : 0 < nuR p A := hνpos A hAX₁
  have hbracket : ∀ N : ℕ, A ≤ (N : ℝ) →
      (Γ - θ) * nuR p (N : ℝ) ≤ mean P N ∧ mean P N ≤ (Γ + θ) * nuR p (N : ℝ) :=
    fun N hN => hN₀ N (by exact_mod_cast le_trans hAN₀ hN)
  -- geometric growth of `ν`, hence of the mean, along the checkpoints
  have hνgrid : ∀ k : ℕ, ρ ^ k * nuR p A ≤ nuR p (gridPt A lam k : ℝ) := by
    intro k
    refine le_trans (pow_mul_le_of_step hX₁pos hρ0.le (le_of_lt hlam) hstep k hAX₁) ?_
    refine nuR_monotone hsum ?_
    rw [mul_comm]
    exact le_gridPt A lam k
  have hgridA : ∀ k : ℕ, A ≤ (gridPt A lam k : ℝ) := fun k =>
    le_gridPt_of_one_le hApos.le hlam.le k
  have hmean_grid : ∀ k : ℕ, ((Γ - θ) * nuR p A) * ρ ^ k ≤ mean P (gridPt A lam k) := by
    intro k
    have h1 := (hbracket _ (hgridA k)).1
    have h3 : (Γ - θ) * (ρ ^ k * nuR p A) ≤ (Γ - θ) * nuR p (gridPt A lam k : ℝ) :=
      mul_le_mul_of_nonneg_left (hνgrid k) hθΓnn
    linarith
  have hmean_pos : ∀ k : ℕ, 0 < mean P (gridPt A lam k) := fun k =>
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hνA) (pow_pos hρ0 k)) (hmean_grid k)
  -- Chebyshev and Borel–Cantelli along the checkpoints
  have hQsum : ∑' k, ENNReal.ofReal (1 / (θ ^ 2 *
      ∫ x, ProbabilityTheory.Occupancy.distinctCountUpto (T := T) (gridPt A lam k) x
        ∂(Measure.infinitePi fun _ : ℕ => P))) ≠ ⊤ := by
    refine tsum_ofReal_inv_ne_top (c := (Γ - θ) * nuR p A) (ρ := ρ) (ε := θ)
      (mul_pos (by linarith) hνA) hρ1 hθ0 fun k => ?_
    rw [integral_distinctCountUpto_eq]
    exact hmean_grid k
  have hBC := ae_eventually_abs_sub_lt
    (Y := fun k => ProbabilityTheory.Occupancy.distinctCountUpto (T := T) (gridPt A lam k))
    (fun k => ProbabilityTheory.Occupancy.memLp_distinctCountUpto_const P _)
    (fun k => by rw [integral_distinctCountUpto_eq]; exact variance_le_mean P _)
    (fun k => by rw [integral_distinctCountUpto_eq]; exact hmean_pos k) hθ0 hQsum
  refine ⟨A, hA1, hbracket, hBC.mono fun ω hω => hω.mono fun k hk => ?_⟩
  rwa [integral_distinctCountUpto_eq] at hk

/-- **The workhorse.** For every grid ratio `λ > 1` and every tolerance `θ` with
`0 < θ ≤ 1` and `θ < Γ(1 − γ)`, almost every infinite sample eventually has its
distinct-count ratio `U(N)/ν(N)` inside the explicit bracket

    `(1−θ)(Γ−θ)((1/λ)^γ − θ)  ≤  U(N)/ν(N)  ≤  (1+θ)(Γ+θ)((λ²)^γ + θ)`.

Chebyshev and Borel–Cantelli along the checkpoints `N_k = ⌈A λ^k⌉` control the ratio at the
checkpoints; monotonicity of both `U` and `ν` interpolates in between, at the cost of the two
factors `(1/λ)^γ` and `(λ²)^γ`, both of which tend to `1` as `λ ↓ 1`. Here `P` is a probability law
whose counting function `ν = nuR (atomMass P)` is regularly varying of index `γ ∈ (0,1)`, and the
draws are independent with law `P`. -/
theorem ae_eventually_ratio_le_and_le (P : Measure T) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hRV : RegularlyVarying (nuR (atomMass P)) γ)
    {lam θ : ℝ} (hlam : 1 < lam) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθΓ : θ < Real.Gamma (1 - γ)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      (1 - θ) * (Real.Gamma (1 - γ) - θ) * (((1 : ℝ) / lam) ^ γ - θ)
          ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω / nuR (atomMass P) (N : ℝ) ∧
        ProbabilityTheory.Occupancy.distinctCountUpto N ω / nuR (atomMass P) (N : ℝ)
          ≤ (1 + θ) * (Real.Gamma (1 - γ) + θ) * ((lam ^ 2) ^ γ + θ) := by
  have hlam0 : (0 : ℝ) < lam := lt_trans zero_lt_one hlam
  have hlamgap : (0 : ℝ) < lam ^ 2 - lam := by nlinarith
  set p : T → ℝ := atomMass P with hp_def
  have hsum : Summable p := summable_atomMass P
  set Γ : ℝ := Real.Gamma (1 - γ) with hΓ_def
  have hΓpos : 0 < Γ := Real.Gamma_pos_of_pos (by linarith)
  have hθnn : (0 : ℝ) ≤ 1 - θ := by linarith
  have hθΓnn : (0 : ℝ) ≤ Γ - θ := by linarith
  obtain ⟨A, hA1, hbracket, hBC⟩ :=
    exists_ae_eventually_abs_distinctCountUpto_gridPt_lt P hγ0 hγ1 hRV hlam hθ0 hθΓ
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
  -- every checkpoint lies past `A`
  have hgridA : ∀ k : ℕ, A ≤ (gridPt A lam k : ℝ) := fun k =>
    le_gridPt_of_one_le hApos.le hlam.le k
  -- the deterministic comparisons in `N`
  have hup := eventually_nuR_mul_le hRV (c := lam ^ 2) (θ := θ) (by positivity) hθ0
  have hlo := eventually_le_nuR_mul hRV (c := (1 : ℝ) / lam) (θ := θ) (by positivity) hθ0
  have hνN : ∀ᶠ N : ℕ in atTop, 0 < nuR p (N : ℝ) :=
    Filter.Eventually.natCast_atTop (eventually_pos_of_regularlyVarying hRV (nuR_nonneg p))
  filter_upwards [hBC] with ω hω
  obtain ⟨k₀, hk₀⟩ := hω.exists_forall_of_atTop
  filter_upwards [hup, hlo, hνN, Filter.eventually_ge_atTop ⌈A⌉₊,
    (tendsto_gridIdx hApos hlam).eventually_ge_atTop k₀,
    Filter.eventually_ge_atTop ⌈1 / (lam ^ 2 - lam)⌉₊] with
    N hupN hloN hνNpos hNA hκN hNlam
  have hANreal : A ≤ (N : ℝ) := le_trans (Nat.le_ceil A) (by exact_mod_cast hNA)
  have hNgap : 1 ≤ (lam ^ 2 - lam) * (N : ℝ) := by
    have h1 : 1 / (lam ^ 2 - lam) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hNlam)
    rw [div_le_iff₀ hlamgap] at h1
    linarith
  set κ : ℕ := gridIdx A lam N with hκ_def
  have hlow : (gridPt A lam κ : ℝ) ≤ (N : ℝ) := gridPt_gridIdx_le hApos hlam hANreal
  have hhigh : (N : ℝ) < A * lam ^ (κ + 1) := lt_gridIdx_succ hApos hlam hANreal
  have hhigh' : (N : ℝ) ≤ (gridPt A lam (κ + 1) : ℝ) :=
    le_of_lt (lt_of_lt_of_le hhigh (le_gridPt A lam (κ + 1)))
  have hBCκ := hk₀ κ hκN
  have hBCκ1 := hk₀ (κ + 1) (le_trans hκN (Nat.le_succ κ))
  -- LOWER
  have hUlow : (1 - θ) * mean P (gridPt A lam κ)
      ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω := by
    have h1 : ProbabilityTheory.Occupancy.distinctCountUpto (gridPt A lam κ) ω
        ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω :=
      ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω (by exact_mod_cast hlow)
    have h2 := (abs_lt.1 hBCκ).1
    linarith
  have hνlow : (Γ - θ) * nuR p ((1 : ℝ) / lam * (N : ℝ)) ≤ mean P (gridPt A lam κ) := by
    have hb := (hbracket _ (hgridA κ)).1
    have hkey : (N : ℝ) < lam * (gridPt A lam κ : ℝ) := by
      calc (N : ℝ) < A * lam ^ (κ + 1) := hhigh
        _ = lam * (A * lam ^ κ) := by ring
        _ ≤ lam * (gridPt A lam κ : ℝ) :=
            mul_le_mul_of_nonneg_left (le_gridPt A lam κ) hlam0.le
    have hmono : nuR p ((1 : ℝ) / lam * (N : ℝ)) ≤ nuR p (gridPt A lam κ : ℝ) := by
      refine nuR_monotone hsum ?_
      rw [show (1 : ℝ) / lam * (N : ℝ) = (N : ℝ) / lam by ring, div_le_iff₀ hlam0]
      nlinarith
    calc (Γ - θ) * nuR p ((1 : ℝ) / lam * (N : ℝ))
        ≤ (Γ - θ) * nuR p (gridPt A lam κ : ℝ) := mul_le_mul_of_nonneg_left hmono hθΓnn
      _ ≤ mean P (gridPt A lam κ) := hb
  have hfinal_low : (1 - θ) * (Γ - θ) * (((1 : ℝ) / lam) ^ γ - θ) * nuR p (N : ℝ)
      ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω := by
    calc (1 - θ) * (Γ - θ) * (((1 : ℝ) / lam) ^ γ - θ) * nuR p (N : ℝ)
        = (1 - θ) * (Γ - θ) * ((((1 : ℝ) / lam) ^ γ - θ) * nuR p (N : ℝ)) := by ring
      _ ≤ (1 - θ) * (Γ - θ) * nuR p ((1 : ℝ) / lam * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hloN (mul_nonneg hθnn hθΓnn)
      _ = (1 - θ) * ((Γ - θ) * nuR p ((1 : ℝ) / lam * (N : ℝ))) := by ring
      _ ≤ (1 - θ) * mean P (gridPt A lam κ) := mul_le_mul_of_nonneg_left hνlow hθnn
      _ ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω := hUlow
  -- UPPER
  have hUhigh : ProbabilityTheory.Occupancy.distinctCountUpto N ω
      ≤ (1 + θ) * mean P (gridPt A lam (κ + 1)) := by
    have h1 : ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ≤ ProbabilityTheory.Occupancy.distinctCountUpto (gridPt A lam (κ + 1)) ω :=
      ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω (by exact_mod_cast hhigh')
    have h2 := (abs_lt.1 hBCκ1).2
    linarith
  have hνhigh : mean P (gridPt A lam (κ + 1)) ≤ (Γ + θ) * nuR p (lam ^ 2 * (N : ℝ)) := by
    have hb := (hbracket _ (hgridA (κ + 1))).2
    have hAκ : A * lam ^ κ ≤ (N : ℝ) := le_trans (le_gridPt A lam κ) hlow
    have hkey : (gridPt A lam (κ + 1) : ℝ) ≤ lam ^ 2 * (N : ℝ) := by
      have h1 : (gridPt A lam (κ + 1) : ℝ) ≤ A * lam ^ (κ + 1) + 1 :=
        gridPt_le hApos.le hlam0.le (κ + 1)
      have h2 : A * lam ^ (κ + 1) = lam * (A * lam ^ κ) := by ring
      nlinarith
    have hmono : nuR p (gridPt A lam (κ + 1) : ℝ) ≤ nuR p (lam ^ 2 * (N : ℝ)) :=
      nuR_monotone hsum hkey
    have hΓθ : (0 : ℝ) ≤ Γ + θ := by linarith
    calc mean P (gridPt A lam (κ + 1)) ≤ (Γ + θ) * nuR p (gridPt A lam (κ + 1) : ℝ) := hb
      _ ≤ (Γ + θ) * nuR p (lam ^ 2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hmono hΓθ
  have hfinal_high : ProbabilityTheory.Occupancy.distinctCountUpto N ω
      ≤ (1 + θ) * (Γ + θ) * ((lam ^ 2) ^ γ + θ) * nuR p (N : ℝ) := by
    have hθp : (0 : ℝ) ≤ 1 + θ := by linarith
    have hΓθ : (0 : ℝ) ≤ Γ + θ := by linarith
    calc ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ≤ (1 + θ) * mean P (gridPt A lam (κ + 1)) := hUhigh
      _ ≤ (1 + θ) * ((Γ + θ) * nuR p (lam ^ 2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hνhigh hθp
      _ = (1 + θ) * (Γ + θ) * nuR p (lam ^ 2 * (N : ℝ)) := by ring
      _ ≤ (1 + θ) * (Γ + θ) * (((lam ^ 2) ^ γ + θ) * nuR p (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hupN (mul_nonneg hθp hΓθ)
      _ = (1 + θ) * (Γ + θ) * ((lam ^ 2) ^ γ + θ) * nuR p (N : ℝ) := by ring
  exact ⟨(le_div_iff₀ hνNpos).2 hfinal_low, (div_le_iff₀ hνNpos).2 hfinal_high⟩

/-! ### The almost-sure headline -/

/-- **The occupancy asymptotic, almost surely.** For i.i.d. sampling from a law
whose threshold counting function is regularly varying of index `γ ∈ (0,1)`,
almost every infinite sample satisfies

    `U(N) / ν(N) → Γ(1 − γ)`.

Under its hypotheses (one fixed law, regularly varying `ν`) this identifies the limit of
`U(N)/ν(N)`; the statements of `AlmostSureExponent` are exponent-grade bounds under different
hypotheses. -/
theorem ae_tendsto_distinctCountUpto_div_nuR (P : Measure T) [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularlyVarying (nuR (atomMass P)) γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto N ω
        / nuR (atomMass P) (N : ℝ)) atTop (𝓝 (Real.Gamma (1 - γ))) := by
  set Γ : ℝ := Real.Gamma (1 - γ) with hΓ_def
  have hΓpos : 0 < Γ := Real.Gamma_pos_of_pos (by linarith)
  -- the a.s. bracket, for every member of the schedule at once
  have hall : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
      (1 - tolSeq Γ n) * (Γ - tolSeq Γ n) * (((1 : ℝ) / lamSeq n) ^ γ - tolSeq Γ n)
          ≤ ProbabilityTheory.Occupancy.distinctCountUpto N ω / nuR (atomMass P) (N : ℝ) ∧
        ProbabilityTheory.Occupancy.distinctCountUpto N ω / nuR (atomMass P) (N : ℝ)
          ≤ (1 + tolSeq Γ n) * (Γ + tolSeq Γ n) * ((lamSeq n ^ 2) ^ γ + tolSeq Γ n) :=
    MeasureTheory.ae_all_iff.2 fun n =>
      ae_eventually_ratio_le_and_le P hγ0 hγ1 hRV (one_lt_lamSeq n) (tolSeq_pos hΓpos n)
        (tolSeq_le_one Γ n) (tolSeq_lt hΓpos n)
  -- both endpoints of the bracket converge to `Γ`
  have hθ := tendsto_tolSeq Γ
  have hlamlim := tendsto_lamSeq
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / lamSeq n) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.div hlamlim one_ne_zero
    rwa [div_one] at h
  have hinvγ : Tendsto (fun n : ℕ => ((1 : ℝ) / lamSeq n) ^ γ) atTop (𝓝 1) := by
    have h := hinv.rpow_const (p := γ) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h
  have hsqγ : Tendsto (fun n : ℕ => (lamSeq n ^ 2) ^ γ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => lamSeq n ^ 2) atTop (𝓝 ((1 : ℝ) ^ 2)) := hlamlim.pow 2
    rw [one_pow] at h1
    have h := h1.rpow_const (p := γ) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h
  have hL : Tendsto (fun n : ℕ =>
      (1 - tolSeq Γ n) * (Γ - tolSeq Γ n) * (((1 : ℝ) / lamSeq n) ^ γ - tolSeq Γ n))
      atTop (𝓝 Γ) := by
    have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hcΓ : Tendsto (fun _ : ℕ => Γ) atTop (𝓝 Γ) := tendsto_const_nhds
    have h := ((hc1.sub hθ).mul (hcΓ.sub hθ)).mul (hinvγ.sub hθ)
    have he : (1 - (0 : ℝ)) * (Γ - 0) * (1 - 0) = Γ := by ring
    rwa [he] at h
  have hU : Tendsto (fun n : ℕ =>
      (1 + tolSeq Γ n) * (Γ + tolSeq Γ n) * ((lamSeq n ^ 2) ^ γ + tolSeq Γ n))
      atTop (𝓝 Γ) := by
    have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hcΓ : Tendsto (fun _ : ℕ => Γ) atTop (𝓝 Γ) := tendsto_const_nhds
    have h := ((hc1.add hθ).mul (hcΓ.add hθ)).mul (hsqγ.add hθ)
    have he : (1 + (0 : ℝ)) * (Γ + 0) * (1 + 0) = Γ := by ring
    rwa [he] at h
  -- squeeze
  filter_upwards [hall] with ω hω
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨n, hn⟩ := (hL.eventually_const_lt hb).exists
    filter_upwards [hω n] with N hN
    linarith [hN.1]
  · intro b hb
    obtain ⟨n, hn⟩ := (hU.eventually_lt_const hb).exists
    filter_upwards [hω n] with N hN
    linarith [hN.2]

end Sampling

end ProbabilityTheory.Occupancy
