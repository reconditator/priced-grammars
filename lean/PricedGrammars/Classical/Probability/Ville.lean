/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Ville's inequality

Under a finite measure `μ`, a nonnegative supermartingale `M` in discrete time ever reaches the
level `a > 0` on a set of measure at most `E[M 0] / a`:

    `μ {ω | ∃ n, a ≤ M n ω} ≤ E[M 0] / a`.

This is **Ville's inequality**, the supermartingale companion of Doob's maximal inequality
(Mathlib's `MeasureTheory.maximal_ineq`, for nonnegative *sub*martingales over a *finite*
horizon). It underlies anytime-valid inference: for a probability measure and a nonnegative
supermartingale started at `1`, the event of ever exceeding `1/α` has probability at most `α`.

## Main results

* `MeasureTheory.Supermartingale.integral_stoppedValue_le` — optional stopping for a
  supermartingale at a stopping time bounded by a constant `N` (σ-finite filtration):
  `E[M_τ] ≤ E[M 0]`.
* `MeasureTheory.Supermartingale.mul_measureReal_hit_le` — the finite-horizon form, for a
  pointwise nonnegative supermartingale, a finite measure and every real `a`:
  `a · μ {ω | ∃ k ≤ n, a ≤ M k ω} ≤ E[M 0]`; by optional stopping at the first hitting time of
  `[a, ∞)` in `{0, …, n}`.
* `MeasureTheory.Supermartingale.measure_exists_le_le` — **Ville's inequality**, for a pointwise
  nonnegative supermartingale, a finite measure and `a > 0`; from the finite-horizon form by
  continuity of the measure from below.

## Modeling decisions

* Time is discrete (`ℕ`), the process is real-valued, and "supermartingale" is Mathlib's
  `MeasureTheory.Supermartingale` with respect to a filtration `𝒢` and a measure `μ`.
* Nonnegativity is `0 ≤ M` pointwise, not almost everywhere; this is what the stopped-value
  estimate off the hitting event uses at each `ω`.
* The conclusion is stated in `ℝ≥0∞` as `μ s ≤ ENNReal.ofReal (μ[M 0] / a)`, so that no finiteness
  side condition is needed to read it; `μ` is assumed finite (not necessarily a probability
  measure), which is where the integrals live.
* The level is a real `a > 0`. The inequality is stated with the *closed* level set `a ≤ M n`,
  matching Mathlib's `MeasureTheory.maximal_ineq`.

## Scope

* Only discrete time is covered; no continuous-time version is stated.
* Nonnegativity is required pointwise; an almost-everywhere nonnegative supermartingale is not
  covered by these statements as written (a scope decision).
* The measure is assumed finite; Ville's inequality for σ-finite measures is not stated.
* The anytime-valid reading above (tests and stopping rules) is context, not a theorem of this
  file.

## References

* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars, Paris, 1939.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Chapter 4 (martingales: optional stopping and maximal inequalities).

## Tags

Ville, supermartingale, maximal inequality, optional stopping, anytime-valid
-/

@[expose] public section

open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

open Filter

namespace MeasureTheory

namespace Supermartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-- **Optional stopping for a supermartingale.** The expected value at a bounded stopping time is at
most the initial expected value. Here the measure is sigma-finite along the filtration. -/
theorem integral_stoppedValue_le [SigmaFiniteFiltration μ 𝒢] (hf : Supermartingale f 𝒢 μ)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    μ[stoppedValue f τ] ≤ μ[f 0] := by
  have hsub : Submartingale (-f) 𝒢 μ := hf.neg
  have hle : (fun _ : Ω => ((0 : ℕ) : ℕ∞)) ≤ τ := fun ω => by simp
  have h := hsub.expected_stoppedValue_mono (isStoppingTime_const 𝒢 (0 : ℕ)) hτ hle hbdd
  simp only [stoppedValue_const, Pi.neg_apply, integral_neg] at h
  have hB : ∫ x, stoppedValue (-f) τ x ∂μ = -∫ x, stoppedValue f τ x ∂μ := by
    rw [← integral_neg]
    rfl
  rw [hB] at h
  linarith

/-- The event that a supermartingale reaches the level `a` at or before time `n` is measurable. -/
theorem measurableSet_hit (hf : Supermartingale f 𝒢 μ) (a : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k ≤ n, a ≤ f k ω} := by
  have hmeas : ∀ k, Measurable (f k) := fun k => (hf.1 k).measurable.le (𝒢.le k)
  have hset : {ω | ∃ k ≤ n, a ≤ f k ω}
      = ⋃ k ∈ Finset.range (n + 1), {ω | a ≤ f k ω} := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.biUnion (Finset.range (n + 1)).countable_toSet
    fun k _ => measurableSet_le measurable_const (hmeas k)

/-- **The finite-horizon form of Ville's inequality.** For a nonnegative supermartingale `M` under a
finite measure, `a` times the measure of the event of reaching the level `a` at or before time `n`
is at most `E[M 0]`. -/
theorem mul_measureReal_hit_le [IsFiniteMeasure μ] (hf : Supermartingale f 𝒢 μ) (hnonneg : 0 ≤ f)
    {a : ℝ} (n : ℕ) : a * μ.real {ω | ∃ k ≤ n, a ≤ f k ω} ≤ μ[f 0] := by
  classical
  set S : Set Ω := {ω | ∃ k ≤ n, a ≤ f k ω} with hS
  have hSm : MeasurableSet S := hf.measurableSet_hit a n
  set τ : Ω → ℕ∞ := fun ω => (hittingBtwn f (Set.Ici a) 0 n ω : ℕ) with hτdef
  have hτ : IsStoppingTime 𝒢 τ :=
    hf.1.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hle0 : ∀ ω, hittingBtwn f (Set.Ici a) 0 n ω ≤ n := fun ω => hittingBtwn_le ω
  have hbdd : ∀ ω, τ ω ≤ (n : ℕ∞) := by
    intro ω
    rw [hτdef]
    exact WithTop.coe_le_coe.mpr (hle0 ω)
  have hint : Integrable (stoppedValue f τ) μ :=
    integrable_stoppedValue ℕ hτ hf.integrable hbdd
  -- the stopped value is at least `a` on `S`
  have hSge : ∀ ω ∈ S, a ≤ stoppedValue f τ ω := by
    intro ω hω
    obtain ⟨k, hk, hak⟩ := hω
    have hex : ∃ j ∈ Set.Icc 0 n, f j ω ∈ Set.Ici a := ⟨k, ⟨Nat.zero_le k, hk⟩, hak⟩
    exact stoppedValue_hittingBtwn_mem hex
  -- and nonnegative everywhere
  have hnn : ∀ ω, 0 ≤ stoppedValue f τ ω := fun ω => hnonneg _ ω
  calc a * μ.real S ≤ ∫ ω in S, stoppedValue f τ ω ∂μ :=
        setIntegral_ge_of_const_le_real hSm (measure_ne_top _ _) hSge hint.integrableOn
    _ ≤ ∫ ω, stoppedValue f τ ω ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
    _ ≤ μ[f 0] := hf.integral_stoppedValue_le hτ hbdd

/-- **Ville's inequality.** A nonnegative supermartingale reaches the level `a > 0` at some time
on a set of measure at most `E[M 0] / a` (`μ` finite). -/
theorem measure_exists_le_le [IsFiniteMeasure μ] (hf : Supermartingale f 𝒢 μ) (hnonneg : 0 ≤ f)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ n, a ≤ f n ω} ≤ ENNReal.ofReal (μ[f 0] / a) := by
  set A : ℕ → Set Ω := fun n => {ω | ∃ k ≤ n, a ≤ f k ω} with hA
  have hmono : Monotone A := by
    intro i j hij ω hω
    obtain ⟨k, hk, hak⟩ := hω
    exact ⟨k, hk.trans hij, hak⟩
  have hunion : (⋃ n, A n) = {ω | ∃ n, a ≤ f n ω} := by
    ext ω
    simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, k, _, hak⟩
      exact ⟨k, hak⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, n, le_rfl, hn⟩
  have hbound : ∀ n, μ (A n) ≤ ENNReal.ofReal (μ[f 0] / a) := by
    intro n
    have h := hf.mul_measureReal_hit_le hnonneg (a := a) n
    have hreal : μ.real (A n) ≤ μ[f 0] / a := by
      rw [le_div_iff₀ ha]
      linarith [h]
    have hcast : μ (A n) = ENNReal.ofReal (μ.real (A n)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal hreal
  have htends := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at htends
  exact le_of_tendsto htends (Filter.Eventually.of_forall hbound)

end Supermartingale

end MeasureTheory
