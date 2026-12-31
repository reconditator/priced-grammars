/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PricedGrammars.Classical.Probability.CountingFunction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Regular variation, and a Potter bound for monotone functions

A function `f : ℝ → ℝ` is **regularly varying of index `γ`** when

    `f(λx) / f(x) → λ^γ`  as `x → ∞`, for every `λ > 0`.

This module proves the two facts about regular variation that the threshold counting
function `ProbabilityTheory.Occupancy.nuR` of a summable family uses — divergence and a Potter
bound — for monotone nonnegative functions of positive index, and a lower bound for antitone
nonnegative functions of index zero (slowly varying functions).

## Main definitions

* `RegularlyVarying f γ` — regular variation of index `γ`:
  `f(λx)/f(x) → λ^γ` as `x → ∞`, for every `λ > 0`.

## Main results

* `eventually_pos_of_regularlyVarying` — a regularly varying nonnegative
  function is **eventually positive** (derived from the definition, not assumed).
* `tendsto_atTop_of_regularlyVarying` — a monotone nonnegative regularly
  varying function with `γ > 0` tends to `∞`.
* `exists_potter` — **the Potter bound**: for monotone nonnegative `f`, regularly varying
  with `γ > 0`, and every `δ > 0`, there is `X₀ > 0` with
  `f(λx) ≤ 2^{γ+δ}·λ^{γ+δ}·f(x)` for all `λ ≥ 1` and all `x ≥ X₀`.
* `exists_mul_rpow_neg_le` — a nonnegative slowly varying function, antitone on the positive reals,
  is from some `x` on at least a positive multiple of `x ^ {−ρ}`, for every `ρ > 0`.
* `nuR_tendsto_atTop`, `exists_potter_nuR` — the divergence and the Potter bound for the
  counting function `nuR p` of a summable `p`, under regular variation of `nuR p` with `γ > 0`.

## Modeling decisions

* `f` is a real function on `ℝ` and the limit is along `atTop`; the power `λ^γ` is
  `Real.rpow`. The ratio uses real division, with its junk value `f(λx)/0 = 0`; the definition
  does not assume positivity of `f`, and `eventually_pos_of_regularlyVarying` recovers it for
  nonnegative `f`.
* The divergence and Potter results assume `f` monotone and nonnegative; for the counting
  function both hold for summable `p` (`ProbabilityTheory.Occupancy.nuR_monotone`,
  `ProbabilityTheory.Occupancy.nuR_nonneg`).
* The Potter constant is the explicit `2^{γ+δ}`, from rounding `λ` up to a power of `2`.

## Scope

* The divergence and the Potter bound are for monotone nonnegative functions with positive index
  `γ > 0`. At a slowly varying function (`γ = 0`) only the lower bound of `exists_mul_rpow_neg_le`
  is proved, for antitone functions. Negative indices and functions that are not monotone are not
  treated here (a scope decision: the general case classically goes through the uniform convergence
  theorem, which is not proved here).
* The constant of `exists_mul_rpow_neg_le` and the point from which it holds are not given.
* The Potter bound is one-sided (an upper bound) and only for `λ ≥ 1`; the matching lower
  bound is not stated.
* No representation theorem (Karamata) and no uniform convergence theorem is proved.
* That regular variation of `nuR p` holds for a given family `p` is a hypothesis, never
  derived here.

## Implementation notes

* Iterating the single instance `λ = 2` gives `f(2^m x) ≤ K^m f(x)`.
* Monotonicity converts that into a bound at every real `λ ≥ 1`, by rounding
  `λ` up to the next power of `2` — which costs only the explicit factor `2^{γ+δ}`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Ch. 1

## Tags

regular variation, slow variation, potter bound, monotone function, karamata, asymptotics
-/

@[expose] public section

open Filter Set

open scoped Topology

namespace RegularVariation

/-! ### The definition -/

/-- **Regular variation of index `γ`**: `f(λx)/f(x) → λ^γ` for every `λ > 0`,
as `x → ∞`. The power is `Real.rpow`. -/
def RegularlyVarying (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → Tendsto (fun x => f (lam * x) / f x) atTop (𝓝 (lam ^ γ))

/-- **Eventual positivity is derived, not assumed.** If `f` vanished at `x` the ratio `f(1·x)/f(x)`
would be `0`, contradicting its limit `1`; so a nonnegative `f` that is regularly varying of index
`γ` has `0 < f x` for all large `x`. -/
theorem eventually_pos_of_regularlyVarying {f : ℝ → ℝ} {γ : ℝ}
    (hRV : RegularlyVarying f γ) (hf0 : ∀ x, 0 ≤ f x) : ∀ᶠ x in atTop, 0 < f x := by
  have h1 := hRV 1 one_pos
  rw [Real.one_rpow] at h1
  have h2 : ∀ᶠ x in atTop, (1 : ℝ) / 2 < f (1 * x) / f x :=
    Filter.Tendsto.eventually_const_lt (by norm_num) h1
  filter_upwards [h2] with x hx
  rcases (hf0 x).lt_or_eq with h | h
  · exact h
  · rw [one_mul, ← h] at hx
    simp at hx
    linarith

/-! ### The doubling iteration -/

/-- Iterating an upper doubling step: if `X₀ > 0`, `K ≥ 0` and `f (2 * x) ≤ K * f x` for every
`x ≥ X₀`, then `f (2 ^ m * x) ≤ K ^ m * f x` for `x ≥ X₀`. -/
theorem le_pow_mul_of_apply_two_mul_le {f : ℝ → ℝ} {X₀ K : ℝ} (hX₀ : 0 < X₀) (hK : 0 ≤ K)
    (hstep : ∀ x, X₀ ≤ x → f (2 * x) ≤ K * f x) :
    ∀ (m : ℕ) {x : ℝ}, X₀ ≤ x → f (2 ^ m * x) ≤ K ^ m * f x := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hX₀ hx
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have hbase : X₀ ≤ 2 ^ m * x := by nlinarith
      have h2 : (2 : ℝ) ^ (m + 1) * x = 2 * (2 ^ m * x) := by ring
      rw [h2]
      calc f (2 * (2 ^ m * x)) ≤ K * f (2 ^ m * x) := hstep _ hbase
        _ ≤ K * (K ^ m * f x) := mul_le_mul_of_nonneg_left (ih hx) hK
        _ = K ^ (m + 1) * f x := by ring

/-- Iterating a lower doubling step: if `X₀ > 0`, `c ≥ 0` and `c * f x ≤ f (2 * x)` for every
`x ≥ X₀`, then `c ^ m * f x ≤ f (2 ^ m * x)` for `x ≥ X₀`. -/
theorem pow_mul_le_of_le_apply_two_mul {f : ℝ → ℝ} {X₀ c : ℝ} (hX₀ : 0 < X₀) (hc : 0 ≤ c)
    (hstep : ∀ x, X₀ ≤ x → c * f x ≤ f (2 * x)) :
    ∀ (m : ℕ) {x : ℝ}, X₀ ≤ x → c ^ m * f x ≤ f (2 ^ m * x) := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hX₀ hx
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have hbase : X₀ ≤ 2 ^ m * x := by nlinarith
      have h2 : (2 : ℝ) ^ (m + 1) * x = 2 * (2 ^ m * x) := by ring
      rw [h2]
      calc c ^ (m + 1) * f x = c * (c ^ m * f x) := by ring
        _ ≤ c * f (2 ^ m * x) := mul_le_mul_of_nonneg_left (ih hx) hc
        _ ≤ f (2 * (2 ^ m * x)) := hstep _ hbase

/-! ### Divergence -/

/-- **A monotone nonnegative regularly varying function of positive index diverges.** No positivity
hypothesis is needed: regular variation itself forces eventual positivity
(`eventually_pos_of_regularlyVarying`). -/
theorem tendsto_atTop_of_regularlyVarying {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hRV : RegularlyVarying f γ) (hmono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto f atTop atTop := by
  set c : ℝ := (1 + (2 : ℝ) ^ γ) / 2 with hc_def
  have h2γ : (1 : ℝ) < (2 : ℝ) ^ γ :=
    Real.one_lt_rpow_iff_of_pos (by norm_num) |>.2 (Or.inl ⟨by norm_num, hγ⟩)
  have hc1 : 1 < c := by rw [hc_def]; linarith
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hcγ : c < (2 : ℝ) ^ γ := by rw [hc_def]; linarith
  -- the doubling step, eventually
  have hratio := hRV 2 (by norm_num)
  have hstep0 : ∀ᶠ x in atTop, c < f (2 * x) / f x :=
    Filter.Tendsto.eventually_const_lt hcγ hratio
  have hpos := eventually_pos_of_regularlyVarying hRV hf0
  obtain ⟨X₀, hX₀⟩ := (hstep0.and (hpos.and (eventually_ge_atTop (1 : ℝ)))).exists_forall_of_atTop
  have hX₀pos : (0 : ℝ) < X₀ := lt_of_lt_of_le zero_lt_one (hX₀ X₀ le_rfl).2.2
  have hstep : ∀ x, X₀ ≤ x → c * f x ≤ f (2 * x) := by
    intro x hx
    have h := hX₀ x hx
    have hfx : 0 < f x := h.2.1
    have := h.1
    rw [lt_div_iff₀ hfx] at this
    exact le_of_lt this
  have hiter := pow_mul_le_of_le_apply_two_mul hX₀pos hc0 hstep
  have hfX₀ : 0 < f X₀ := (hX₀ X₀ le_rfl).2.1
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / f X₀) hc1
  refine ⟨2 ^ m * X₀, fun a ha => ?_⟩
  have h1 : c ^ m * f X₀ ≤ f (2 ^ m * X₀) := hiter m le_rfl
  have h2 : b < c ^ m * f X₀ := by
    rw [div_lt_iff₀ hfX₀] at hm
    exact hm
  exact le_trans (le_of_lt (lt_of_lt_of_le h2 h1)) (hmono ha)

/-! ### The Potter bound -/

/-- **The Potter bound, monotone case.** For every `δ > 0` there is a threshold
`X₀` beyond which

    `f(λ·x) ≤ 2^{γ+δ} · λ^{γ+δ} · f(x)`   for every `λ ≥ 1`,

for a nonnegative monotone `f` that is regularly varying of index `γ > 0`; by dyadic iteration and
monotonicity, with no uniform convergence theorem and no Karamata representation. -/
theorem exists_potter {f : ℝ → ℝ} {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hRV : RegularlyVarying f γ) (hmono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ x : ℝ, X₀ ≤ x →
      f (lam * x) ≤ 2 ^ (γ + δ) * lam ^ (γ + δ) * f x := by
  set E : ℝ := γ + δ with hE_def
  have hE : 0 < E := by rw [hE_def]; linarith
  set K : ℝ := (2 : ℝ) ^ E with hK_def
  have hK0 : (0 : ℝ) < K := Real.rpow_pos_of_pos (by norm_num) _
  have hγE : (2 : ℝ) ^ γ < K := by
    rw [hK_def]
    exact Real.rpow_lt_rpow_left_iff (by norm_num) |>.2 (by rw [hE_def]; linarith)
  -- the doubling step, eventually
  have hratio := hRV 2 (by norm_num)
  have hstep0 : ∀ᶠ x in atTop, f (2 * x) / f x < K :=
    Filter.Tendsto.eventually_lt_const hγE hratio
  have hpos := eventually_pos_of_regularlyVarying hRV hf0
  obtain ⟨X₀, hX₀⟩ := (hstep0.and (hpos.and (eventually_ge_atTop (1 : ℝ)))).exists_forall_of_atTop
  have hX₀pos : (0 : ℝ) < X₀ := lt_of_lt_of_le zero_lt_one (hX₀ X₀ le_rfl).2.2
  have hstep : ∀ x, X₀ ≤ x → f (2 * x) ≤ K * f x := by
    intro x hx
    have h := hX₀ x hx
    have hfx : 0 < f x := h.2.1
    have h1 := h.1
    rw [div_lt_iff₀ hfx] at h1
    exact le_of_lt h1
  have hiter := le_pow_mul_of_apply_two_mul_le hX₀pos (le_of_lt hK0) hstep
  refine ⟨X₀, hX₀pos, fun lam hlam x hx => ?_⟩
  have hlam0 : (0 : ℝ) < lam := lt_of_lt_of_le zero_lt_one hlam
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hX₀pos hx
  set m : ℕ := ⌈Real.logb 2 lam⌉₊ with hm_def
  have hlogb0 : 0 ≤ Real.logb 2 lam := Real.logb_nonneg (by norm_num) hlam
  -- `lam ≤ 2 ^ m`
  have hup : lam ≤ (2 : ℝ) ^ m := by
    have h1 : Real.logb 2 lam ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ (Real.logb 2 lam) ≤ (2 : ℝ) ^ ((m : ℕ) : ℝ) :=
      Real.rpow_le_rpow_left_iff (by norm_num) |>.2 h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hlam0, Real.rpow_natCast] at h2
  -- `2 ^ m ≤ 2 * lam`
  have hdown : ((2 : ℝ) ^ m) ≤ 2 * lam := by
    have h1 : ((m : ℕ) : ℝ) < Real.logb 2 lam + 1 := Nat.ceil_lt_add_one hlogb0
    have h2 : (2 : ℝ) ^ ((m : ℕ) : ℝ) < (2 : ℝ) ^ (Real.logb 2 lam + 1) :=
      Real.rpow_lt_rpow_left_iff (by norm_num) |>.2 h1
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hlam0, Real.rpow_one] at h2
    linarith
  -- the chain
  have hmono' : f (lam * x) ≤ f ((2 : ℝ) ^ m * x) :=
    hmono (by nlinarith)
  have hiter' : f ((2 : ℝ) ^ m * x) ≤ K ^ m * f x := hiter m hx
  have hKm : K ^ m = ((2 : ℝ) ^ m) ^ E := by
    rw [hK_def, ← Real.rpow_natCast ((2 : ℝ) ^ E) m, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm]
  have hpow : ((2 : ℝ) ^ m) ^ E ≤ 2 ^ E * lam ^ E := by
    have h1 : ((2 : ℝ) ^ m) ^ E ≤ (2 * lam) ^ E :=
      Real.rpow_le_rpow (by positivity) hdown (le_of_lt hE)
    rwa [Real.mul_rpow (by norm_num) (le_of_lt hlam0)] at h1
  calc f (lam * x) ≤ K ^ m * f x := le_trans hmono' hiter'
    _ = ((2 : ℝ) ^ m) ^ E * f x := by rw [hKm]
    _ ≤ (2 ^ E * lam ^ E) * f x := mul_le_mul_of_nonneg_right hpow (hf0 x)

/-! ### Slowly varying functions -/

/-- For `x₀ > 0`, a bound that holds on `[x₀, 2 x₀]` and passes from `x / 2` to `x` holds from `x₀`
on. -/
theorem forall_le_of_halving {g : ℝ → ℝ} {x₀ B : ℝ} (hx₀ : 0 < x₀)
    (hbase : ∀ x, x₀ ≤ x → x ≤ 2 * x₀ → g x ≤ B)
    (hstep : ∀ x, 2 * x₀ ≤ x → g (x / 2) ≤ B → g x ≤ B) {x : ℝ} (hx : x₀ ≤ x) : g x ≤ B := by
  have key : ∀ n : ℕ, ∀ x, x₀ ≤ x → x ≤ 2 ^ n * (2 * x₀) → g x ≤ B := by
    intro n
    induction n with
    | zero => exact fun x h1 h2 => hbase x h1 (by simpa using h2)
    | succ n ih =>
      intro x h1 h2
      rcases le_total x (2 * x₀) with h | h
      · exact hbase x h1 h
      · exact hstep x h (ih _ (by linarith) (by rw [pow_succ] at h2; linarith))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / (2 * x₀)) one_lt_two
  exact key n x hx ((div_lt_iff₀ (by linarith)).1 hn).le

/-- **A nonnegative slowly varying function, antitone on the positive reals, is from some `x` on at
least a positive multiple of `x ^ {−ρ}`**, for every `ρ > 0`. -/
theorem exists_mul_rpow_neg_le {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) (hf0 : ∀ x, 0 ≤ f x)
    (hRV : RegularlyVarying f 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * x ^ (-ρ) ≤ f x := by
  have h1 : ∀ᶠ x in atTop, f (2⁻¹ * x) ≤ 2 ^ ρ * f x := by
    have := hRV 2⁻¹ (by norm_num)
    rw [Real.rpow_zero] at this
    filter_upwards [this.eventually_le_const (Real.one_lt_rpow one_lt_two hρ),
      eventually_pos_of_regularlyVarying hRV hf0] with x hx hx0
    exact (div_le_iff₀ hx0).1 hx
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((h1.and (eventually_pos_of_regularlyVarying hRV hf0)).and (eventually_gt_atTop 0))
  have hx0 : 0 < x₀ := (hx₀ x₀ le_rfl).2
  have hpos : ∀ x, x₀ ≤ x → 0 < f x := fun x hx => (hx₀ x hx).1.2
  set B := x₀ ^ (-ρ) / f (2 * x₀)
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos hx0 _) (hpos _ (by linarith))
  refine ⟨B⁻¹, inv_pos.2 hB, eventually_atTop.2 ⟨x₀, fun x hx => ?_⟩⟩
  have hx' : 0 < x := hx0.trans_le hx
  have h := forall_le_of_halving (g := fun x => x ^ (-ρ) / f x) (B := B) hx0 (fun x h2 h3 => ?_)
    (fun x h2 h3 => ?_) hx
  · rw [inv_mul_le_iff₀ hB]
    exact (div_le_iff₀ (hpos x hx)).1 h
  · exact div_le_div₀ (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_rpow_of_nonpos hx0 h2 (by linarith)) (hpos _ (by linarith))
      (hf (Set.mem_Ioi.2 (hx0.trans_le h2)) (Set.mem_Ioi.2 (by linarith)) h3)
  · have hx2 : 0 < x := by linarith
    have h4 := (hx₀ x (by linarith)).1.1
    rw [inv_mul_eq_div] at h4
    rw [div_le_iff₀ (hpos _ (by linarith))] at h3 ⊢
    have h5 : (x / 2) ^ (-ρ) = 2 ^ ρ * x ^ (-ρ) := by
      rw [Real.div_rpow hx2.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    rw [h5] at h3
    have h6 : (2 : ℝ) ^ ρ * x ^ (-ρ) ≤ 2 ^ ρ * (B * f x) := by
      calc _ ≤ B * f (x / 2) := h3
        _ ≤ B * (2 ^ ρ * f x) := mul_le_mul_of_nonneg_left h4 hB.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 (Real.rpow_pos_of_pos two_pos ρ)

/-! ### The counting-function corollaries -/

open ProbabilityTheory.Occupancy

variable {T : Type*} {p : T → ℝ}

/-- **`ν(x) → ∞`** under regular variation of positive index, so an `O(1)` error is `o(ν)`. Here
`ν = nuR p` for a summable `p`. -/
theorem nuR_tendsto_atTop {γ : ℝ} (hγ : 0 < γ) (hsum : Summable p)
    (hRV : RegularlyVarying (nuR p) γ) : Tendsto (nuR p) atTop atTop :=
  tendsto_atTop_of_regularlyVarying hγ hRV (nuR_monotone hsum) (nuR_nonneg p)

/-- **The Potter bound for the counting function `nuR p` of a summable `p`, for every `δ > 0`, under
regular variation of `nuR p` with index `γ > 0`.** -/
theorem exists_potter_nuR {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : Summable p)
    (hRV : RegularlyVarying (nuR p) γ) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ x : ℝ, X₀ ≤ x →
      nuR p (lam * x) ≤ 2 ^ (γ + δ) * lam ^ (γ + δ) * nuR p x :=
  exists_potter hγ hδ hRV (nuR_monotone hsum) (nuR_nonneg p)

end RegularVariation
