/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PricedGrammars.Classical.SingularityAnalysis.RegularVariation

/-!
# The Abelian core: the Poissonized occupancy sum against a regularly varying `ν`

For a nonnegative summable mass function `p` on a countable set, write

    `Φ(N) = ∑' τ, (1 − e^{−N·p τ})`

for the **Poissonized occupancy sum**. This file proves that if the threshold
counting function `ν` of `p` is regularly varying of index `γ ∈ (0,1)`, then

    `Φ(N) / ν(N) → Γ(1 − γ)`  as `N → ∞` through the naturals.

The route is an exact integral identity followed by dominated convergence; no
Tauberian theorem is invoked.

## Main results

* `tsum_one_sub_exp_eq_integral` — the exact identity
  `∑' τ, (1 − e^{−N p τ}) = ∫_0^∞ ν(N/u) e^{−u} du`, for `T` countable, `p ≥ 0` pointwise,
  `p` summable and real `N > 0`.
* `tendsto_integral_ratio` — the dominated-convergence limit
  `(∫_0^∞ ν(N/u) e^{−u} du) / ν(N) → Γ(1−γ)` along `N : ℕ`, for `p` summable,
  `0 < γ < 1` and `ν` regularly varying of index `γ`.
* `tendsto_poisson_div_nuR` — `Φ(N)/ν(N) → Γ(1−γ)` along `N : ℕ`, under the hypotheses of
  both results above.

## Modeling decisions

* `p : T → ℝ` is an arbitrary nonnegative summable function on a countable type; nothing
  requires it to sum to one, so it covers probability laws and unnormalised masses alike.
* `ν` is the real-valued guarded counting function `nuR p` of `CountingFunction`
  (`nuR p x = #{τ : p τ ≥ 1/x}` for `x > 0`, and `0` otherwise); for summable `p` the guard
  makes it monotone and measurable on all of `ℝ`, and it changes no value at the positive
  arguments the limit uses.
* Regular variation is the predicate `RegularVariation.RegularlyVarying`: the ratio
  `ν(λx)/ν(x)` tends to `λ^γ` for every `λ > 0` as `x → ∞` through the reals.
* The limit is taken along `N : ℕ` (the identity holds at every real `N > 0`); real division
  is used, so a vanishing `ν(N)` would give the junk value `0`, which the regular-variation
  hypothesis rules out eventually.

## Scope

* Only the index range `0 < γ < 1` is covered; the endpoints `γ = 0` and `γ = 1` (slow
  variation, and the boundary case where `∫ u^{−γ} e^{−u}` diverges) are outside the
  statements — a scope decision, since the limit `Γ(1 − γ)` itself degenerates at `γ = 1`.
* The result is first-order asymptotic: no rate of convergence and no second-order term.
* Only the Poissonized sum `Φ` is treated; the de-Poissonized occupancy count of a sample of
  fixed size `N` is not addressed in this module.
* Regular variation of `ν` is a hypothesis, not derived from any property of `p`.

## Implementation notes

### The identity

Elementarily `1 − e^{−a} = ∫_0^∞ 𝟙[u ≤ a] e^{−u} du`, so summing over `τ` and
exchanging sum and integral — legitimately, by the Bochner exchange theorem,
because `∑' τ ∫ ‖·‖ = ∑' τ (1 − e^{−N p τ}) ≤ ∑' τ N p τ < ∞` — gives the
**exact** identity

    `∑' τ, (1 − e^{−N·p τ}) = ∫_0^∞ ν(N/u)·e^{−u} du`,

because the pointwise sum of indicators counts exactly the atoms of mass at
least `u/N`. (`tsum_one_sub_exp_eq_integral`.)

### The limit

Divide by `ν(N)` and pass to the limit inside the integral:

* pointwise, for each fixed `u > 0`, `ν(N/u)/ν(N) → u^{−γ}` — this is the
  regular-variation hypothesis at `λ = 1/u` and nothing more;
* the dominating function splits at `u = 1`. For `u ≥ 1` the ratio is at most
  `1` by monotonicity alone; for `0 < u < 1` the Potter bound of
  `RegularVariation` gives `2^{γ+δ}·u^{−(γ+δ)}`. Both pieces are integrable
  against `e^{−u}` — the second **because `γ + δ < 1`**, which is the only
  place the choice `δ = (1−γ)/2` is spent.

The limiting integral `∫_0^∞ u^{−γ} e^{−u} du` is `Γ(1 − γ)` by Mathlib's
integral representation `Real.Gamma_eq_integral` at `s = 1 − γ ∈ (0,1)`.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17
  (1967), 373–401

## Tags

abelian theorem, poissonization, occupancy, regular variation, gamma function
-/

@[expose] public section

open Filter Set MeasureTheory

open scoped Topology

namespace ProbabilityTheory.Occupancy

open ProbabilityTheory.Occupancy RegularVariation

variable {T : Type*} {p : T → ℝ}

/-! ### Elementary helpers -/

/-- A division bound that tolerates a vanishing denominator: with `b ≥ 0` and
`c ≥ 0`, the inequality `a ≤ c·b` gives `a/b ≤ c` — at `b = 0` both sides
degenerate harmlessly. This is what lets the domination step avoid carrying
`ν(N) > 0`. -/
theorem div_le_of_le_mul {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c * b) :
    a / b ≤ c := by
  rcases eq_or_lt_of_le hb with hb' | hb'
  · rw [← hb', div_zero]; exact hc
  · rw [div_le_iff₀ hb']; exact h

/-- `1 − e^{−s} ≤ s`, the summability comparison. -/
theorem one_sub_exp_neg_le (s : ℝ) : 1 - Real.exp (-s) ≤ s := by
  have := Real.add_one_le_exp (-s); linarith

/-- `0 ≤ 1 − e^{−s}` for `s ≥ 0`. -/
theorem zero_le_one_sub_exp_neg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ 1 - Real.exp (-s) := by
  have h : Real.exp (-s) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_zero] at h; linarith

/-- A `tsum` of the indicator of a finite set is its cardinality. -/
theorem tsum_indicator_one_eq_ncard {S : Set T} (hS : S.Finite) :
    ∑' τ, S.indicator (fun _ => (1 : ℝ)) τ = (S.ncard : ℝ) := by
  have hz : ∀ b ∉ hS.toFinset, S.indicator (fun _ => (1 : ℝ)) b = 0 := fun b hb =>
    Set.indicator_of_notMem (fun h => hb (hS.mem_toFinset.2 h)) _
  rw [tsum_eq_sum hz, Set.ncard_eq_toFinset_card _ hS,
    Finset.sum_congr rfl fun b hb =>
      Set.indicator_of_mem (hS.mem_toFinset.1 hb) (fun _ => (1 : ℝ))]
  simp

/-! ### The per-atom integral -/

/-- `∫_0^∞ 𝟙[u ≤ a] e^{−u} du = 1 − e^{−a}` for `a ≥ 0`. -/
theorem integral_indicator_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), Set.indicator (Set.Iic a) (fun v => Real.exp (-v)) u
      = 1 - Real.exp (-a) := by
  rw [MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hset : Set.Iic a ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 a := by
    rw [Set.inter_comm]; exact Set.Ioi_inter_Iic
  rw [hset, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
  simp

/-! ### The pointwise counting identity -/

/-- **The pointwise content of the swap.** For `u > 0` the atoms contributing to the integrand at
height `u` are exactly those of mass at least `u/N`, so the summed indicator is `ν(N/u)·e^{−u}`.
Here `p` is summable with counting function `ν`, and `N > 0`. -/
theorem tsum_indicator_eq_nuR (hsum : Summable p) {N u : ℝ} (hN : 0 < N) (hu : 0 < u) :
    ∑' τ, Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u
      = nuR p (N / u) * Real.exp (-u) := by
  have hNu : 0 < N / u := div_pos hN hu
  have hfin : (heavySet p (N / u)).Finite := finite_heavySet hsum hNu
  have hpt : ∀ τ, Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u
      = (heavySet p (N / u)).indicator (fun _ => (1 : ℝ)) τ * Real.exp (-u) := by
    intro τ
    have hiff : u ∈ Set.Iic (N * p τ) ↔ τ ∈ heavySet p (N / u) := by
      constructor
      · intro h
        have h' : u ≤ N * p τ := h
        rw [mem_heavySet_iff, one_div_div, div_le_iff₀ hN, mul_comm]
        exact h'
      · intro h
        rw [mem_heavySet_iff, one_div_div, div_le_iff₀ hN, mul_comm] at h
        exact h
    by_cases hc : u ∈ Set.Iic (N * p τ)
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hiff.1 hc)]; ring
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem fun h => hc (hiff.2 h)]; ring
  rw [tsum_congr hpt, tsum_mul_right, tsum_indicator_one_eq_ncard hfin, nuR_of_pos hNu, nu]

/-! ### The Tonelli identity -/

/-- **The exact identity.** For `N > 0`, `∑' τ, (1 − e^{−N p τ}) = ∫_0^∞ ν(N/u) e^{−u} du`. Here `p`
is a nonnegative summable function on a countable set and `ν` is its counting function. -/
theorem tsum_one_sub_exp_eq_integral [Countable T] (hp0 : ∀ τ, 0 ≤ p τ)
    (hsum : Summable p) {N : ℝ} (hN : 0 < N) :
    ∑' τ, (1 - Real.exp (-(N * p τ)))
      = ∫ u in Ioi (0 : ℝ), nuR p (N / u) * Real.exp (-u) := by
  have hNp : ∀ τ, 0 ≤ N * p τ := fun τ => mul_nonneg (le_of_lt hN) (hp0 τ)
  have hFnonneg : ∀ (τ : T) (u : ℝ),
      0 ≤ Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u := fun τ u =>
    Set.indicator_nonneg (fun v _ => (Real.exp_pos _).le) u
  have hint : ∀ τ : T, Integrable
      (Set.indicator (Set.Iic (N * p τ)) fun v => Real.exp (-v))
      (volume.restrict (Ioi (0 : ℝ))) := fun τ =>
    (integrableOn_exp_neg_Ioi 0).indicator measurableSet_Iic
  have hval : ∀ τ : T,
      (∫ u in Ioi (0 : ℝ), Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u)
        = 1 - Real.exp (-(N * p τ)) := fun τ => integral_indicator_exp_neg (hNp τ)
  have hnormval : ∀ τ : T,
      (∫ u in Ioi (0 : ℝ), ‖Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u‖)
        = 1 - Real.exp (-(N * p τ)) := by
    intro τ
    rw [← hval τ]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun u _ => Real.norm_of_nonneg (hFnonneg τ u)
  have hsummable : Summable fun τ : T =>
      ∫ u in Ioi (0 : ℝ), ‖Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u‖ := by
    refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => ?_) (hsum.mul_left N)
    · rw [hnormval τ]; exact zero_le_one_sub_exp_neg (hNp τ)
    · rw [hnormval τ]; exact one_sub_exp_neg_le _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hint hsummable
  calc ∑' τ, (1 - Real.exp (-(N * p τ)))
      = ∑' τ : T, ∫ u in Ioi (0 : ℝ),
          Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u :=
        tsum_congr fun τ => (hval τ).symm
    _ = ∫ u in Ioi (0 : ℝ), ∑' τ : T,
          Set.indicator (Set.Iic (N * p τ)) (fun v => Real.exp (-v)) u := hswap
    _ = ∫ u in Ioi (0 : ℝ), nuR p (N / u) * Real.exp (-u) :=
        setIntegral_congr_fun measurableSet_Ioi
          fun u hu => tsum_indicator_eq_nuR hsum hN hu

/-! ### Dominated convergence -/

/-- **The dominated-convergence limit.** `(∫_0^∞ ν(N/u) e^{−u} du) / ν(N) → Γ(1−γ)` along the
integers. Here `p` is summable, `0 < γ < 1`, and the counting function `ν` of `p` is regularly
varying of index `γ`. -/
theorem tendsto_integral_ratio (hsum : Summable p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularlyVarying (nuR p) γ) :
    Tendsto (fun N : ℕ => (∫ u in Ioi (0 : ℝ), nuR p ((N : ℝ) / u) * Real.exp (-u))
        / nuR p (N : ℝ)) atTop (𝓝 (Real.Gamma (1 - γ))) := by
  set δ : ℝ := (1 - γ) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  set E : ℝ := γ + δ with hE_def
  have hE0 : 0 < E := by rw [hE_def]; linarith
  have hE1 : E < 1 := by rw [hE_def, hδ_def]; linarith
  obtain ⟨X₀, hX₀pos, hpotter⟩ := exists_potter_nuR (δ := δ) hγ0 hδ hsum hRV
  -- the dominated-convergence limit, before any algebra
  have key : Tendsto
      (fun N : ℕ => ∫ u in Ioi (0 : ℝ), (nuR p ((N : ℝ) / u) / nuR p (N : ℝ)) * Real.exp (-u))
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), u ^ (-γ) * Real.exp (-u))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-u) + 2 ^ E * (Real.exp (-u) * u ^ (-E))) ?_ ?_ ?_ ?_
    · -- measurability
      refine Filter.Eventually.of_forall fun N => Measurable.aestronglyMeasurable ?_
      exact (((measurable_nuR hsum).comp (measurable_const.div measurable_id)).div_const _).mul
        (Real.measurable_exp.comp measurable_neg)
    · -- domination, past the Potter threshold
      filter_upwards [Filter.eventually_ge_atTop ⌈X₀⌉₊] with N hN
      have hNX : X₀ ≤ (N : ℝ) := le_trans (Nat.le_ceil X₀) (Nat.cast_le.2 hN)
      have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hX₀pos hNX
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with u hu
      have hunn : (0 : ℝ) < u := hu
      have hexp : (0 : ℝ) < Real.exp (-u) := Real.exp_pos _
      have hratio_nonneg : 0 ≤ nuR p ((N : ℝ) / u) / nuR p (N : ℝ) :=
        div_nonneg (nuR_nonneg p _) (nuR_nonneg p _)
      have hsecond : 0 ≤ 2 ^ E * (Real.exp (-u) * u ^ (-E)) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg (le_of_lt hexp) (Real.rpow_nonneg (le_of_lt hunn) _))
      rw [Real.norm_of_nonneg (mul_nonneg hratio_nonneg (le_of_lt hexp))]
      rcases le_or_gt 1 u with h1 | h1
      · have hle : nuR p ((N : ℝ) / u) ≤ nuR p (N : ℝ) :=
          nuR_monotone hsum (div_le_self (le_of_lt hNpos) h1)
        have hr : nuR p ((N : ℝ) / u) / nuR p (N : ℝ) ≤ 1 :=
          div_le_of_le_mul (nuR_nonneg p _) zero_le_one (by linarith)
        have h3 : (nuR p ((N : ℝ) / u) / nuR p (N : ℝ)) * Real.exp (-u) ≤ 1 * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hr (le_of_lt hexp)
        linarith
      · have hlam : (1 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hunn]; linarith
        have hpot := hpotter (1 / u) hlam (N : ℝ) hNX
        rw [show (1 / u) * (N : ℝ) = (N : ℝ) / u by field_simp] at hpot
        rw [show (1 / u) ^ E = u ^ (-E) by
          rw [one_div, Real.inv_rpow (le_of_lt hunn), ← Real.rpow_neg (le_of_lt hunn)]] at hpot
        have hC : (0 : ℝ) ≤ 2 ^ E * u ^ (-E) :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (le_of_lt hunn) _)
        have hr : nuR p ((N : ℝ) / u) / nuR p (N : ℝ) ≤ 2 ^ E * u ^ (-E) :=
          div_le_of_le_mul (nuR_nonneg p _) hC hpot
        have h3 : (nuR p ((N : ℝ) / u) / nuR p (N : ℝ)) * Real.exp (-u)
            ≤ (2 ^ E * u ^ (-E)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hr (le_of_lt hexp)
        have heq : (2 ^ E * u ^ (-E)) * Real.exp (-u)
            = 2 ^ E * (Real.exp (-u) * u ^ (-E)) := by ring
        linarith
    · -- integrability of the bound: two applications of the Gamma integral
      have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume :=
        integrableOn_exp_neg_Ioi 0
      have h2 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (-E)) (Ioi 0) volume := by
        have h := Real.GammaIntegral_convergent (s := 1 - E) (by linarith)
        have heq : (fun x : ℝ => Real.exp (-x) * x ^ (1 - E - 1))
            = fun x : ℝ => Real.exp (-x) * x ^ (-E) := by
          funext x; rw [show (1 : ℝ) - E - 1 = -E by ring]
        rwa [heq] at h
      exact h1.add (h2.const_mul _)
    · -- the pointwise limit is the regular-variation hypothesis at `λ = 1/u`
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with u hu
      have hunn : (0 : ℝ) < u := hu
      have hinv : ((1 : ℝ) / u) ^ γ = u ^ (-γ) := by
        rw [one_div, Real.inv_rpow (le_of_lt hunn), ← Real.rpow_neg (le_of_lt hunn)]
      have hcomp : Tendsto (fun N : ℕ => nuR p ((N : ℝ) / u) / nuR p (N : ℝ)) atTop
          (𝓝 (u ^ (-γ))) := by
        have hnat : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop
        have h := (hRV (1 / u) (by positivity)).comp hnat
        rw [hinv] at h
        refine h.congr fun N => ?_
        simp only [Function.comp_apply]
        rw [show (1 / u) * ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) / u by field_simp]
      exact hcomp.mul_const (Real.exp (-u))
  -- identify the limit with `Γ(1 − γ)`
  have hGamma : (∫ u in Ioi (0 : ℝ), u ^ (-γ) * Real.exp (-u)) = Real.Gamma (1 - γ) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show (1 : ℝ) - γ - 1 = -γ by ring, mul_comm]
  rw [hGamma] at key
  refine key.congr fun N => ?_
  rw [← MeasureTheory.integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring

/-! ### The Poissonized headline -/

/-- **The Abelian core.** `Φ(N)/ν(N) → Γ(1−γ)` for the Poissonized occupancy sum
`Φ(N) = ∑' τ, (1 − e^{−N p τ})`. Here `p` is nonnegative and summable on a countable set,
`0 < γ < 1`, and the counting function `ν` of `p` is regularly varying of index `γ`. -/
theorem tendsto_poisson_div_nuR [Countable T] (hp0 : ∀ τ, 0 ≤ p τ) (hsum : Summable p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hRV : RegularlyVarying (nuR p) γ) :
    Tendsto (fun N : ℕ => (∑' τ, (1 - Real.exp (-((N : ℝ) * p τ)))) / nuR p (N : ℝ))
      atTop (𝓝 (Real.Gamma (1 - γ))) := by
  refine Filter.Tendsto.congr' ?_ (tendsto_integral_ratio hsum hγ0 hγ1 hRV)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [tsum_one_sub_exp_eq_integral hp0 hsum hNpos]

end ProbabilityTheory.Occupancy
