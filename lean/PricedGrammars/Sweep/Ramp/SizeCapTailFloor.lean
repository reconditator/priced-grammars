/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import PricedGrammars.Classical.Probability.CondLintegral
import PricedGrammars.Skeleton.NodeCountFiberFinite
import PricedGrammars.Sweep.Ramp.SizeCapCounterPricing
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StagePart

/-!
# The stage laws at a ratio cap beyond the short derivations and beyond their frontier

A budgeted sweep draws, at stage `j`, `n_j` derivations from its stage law `μ_j` at the count
`N_{j+1}`. Once the count exceeds the number `D_{<L}` of derivations shorter than `L` by a fixed
factor, the stage law must, at a small budget, put most of its mass on the derivations of size at
least `L`: its own draws find at least `n_j − δ N_{j+1}` distinct derivations, at most `D_{<L}` of
them short. This module proves that mass floor at every ratio cap and every repeat measure, the
identity that splits an expected size at `L`, and the comparison of the expected sizes at or beyond
`L` of two laws whose size factor rises; with a mass floor the comparison gives a floor on the stage
law's expected size in terms of the base's expected size at or beyond `L`.

Every stage law `μ_j` of the sweep at a ratio cap is the law of a class factor on the sizes
truncated at the stage's frontier `J`: all sizes `n ≥ J` share the one class `J`, so they carry one
factor. At or beyond the frontier the stage law's size law is therefore a constant multiple of the
base's, and its size factor against the base is constant there. So on every size `L` at or beyond
the frontier the floor on the stage law's expected size holds with no hypothesis on the size factor.

## Main results

### Conditional means and the comparison at or beyond a size

* `CappedRamp.tsum_natCast_mul_mul_tsum_le` — Chebyshev's sum inequality on `ℕ` in `[0, ∞]`.
* `CappedRamp.setLIntegral_size_mul_measure_le` — if the size factor of `μ` against `Pm` is
  nondecreasing on the sizes `≥ L`, then `𝔼_Pm[sz; sz ≥ L] · μ(sz ≥ L) ≤
  𝔼_μ[sz; sz ≥ L] · Pm(sz ≥ L)`, for any two measures.
* `CappedRamp.mul_lintegral_cond_le_of_monotone` — for finite measures, under that hypothesis and a
  mass floor `a ≤ μ(sz ≥ L)`: `a · 𝔼_P[sz | sz ≥ L] ≤ 𝔼_μ sz`, and its multiplied-out form.

### The mass floor beyond the short derivations

* `CappedRamp.IsBudgetedSweep.ofReal_le_measure_le_size` — every budgeted sweep at any ratio
  cap, on a clock with slack, with finitely many outcomes below `L`, at most `c · N_{j+1}` of
  them: `μ_j(sz ≥ L) ≥ 1 − (δ + c)/(1 − 1/e)`.
* `Skeleton.ratioCap_stageLaws_tail_mass_floor` — the same for the sweep on the
  derivations of a productive grammar with a proper, strictly positive, subcritical base and a
  cyclic component reachable from the start, at every ratio cap and repeat measure, `δ, η > 0`, with
  the mean half `a · 𝔼_{μ_j}[|τ| | |τ| ≥ L] ≤ 𝔼_{μ_j}|τ|`.

### The floor at or beyond the frontier

* `Skeleton.ratioCap_stageLaws_frontier_floor` — on the derivations of a productive grammar with a
  proper, strictly positive, subcritical base and a cyclic component reachable from the start, at
  every ratio cap and repeat measure, `δ, η > 0`, a slack clock, at every stage `j`, every `L` at or
  beyond the frontier and every `c` with `D_{<L} ≤ c · N_{j+1}`: the size factor equality on the
  sizes `≥ L`, and `a · 𝔼_P[|τ| | |τ| ≥ L] ≤ 𝔼_{μ_j}|τ|` with its multiplied-out form `a · (𝔼_P|τ| −
  𝔼_P[|τ|; |τ| < L]) ≤ 𝔼_{μ_j}|τ| · P(|τ| ≥ L)`, where `a = 1 − (δ + c)/(1 − 1/e)` (through
  `ENNReal.ofReal`). The constancy of the size factor at or beyond the frontier is
  `CappedRamp.stageLaws_size_mul_eq_of_truncationLevel_le` (`SizeCapCounterPricing`), from the mass
  of a class factor's law on a set inside one class,
  `ClassInvariantLaw.factorLaw_apply_of_forall_eq` (`ClassInvariantLaw`).

## Modeling decisions

* **Sizes and size laws.** On a countable set of outcomes with measurable points, a size
  `sz : T → ℕ`; on the derivations the size is `DerivationLaw.nodeCount`. The size law of a
  measure is read through the fibres `{sz = n}`.
* **Conditional means through Mathlib's conditional measure** `ProbabilityTheory.cond`, the zero
  measure on a null event; every comparison is also stated multiplied out, so no event needs
  positive mass. All integrals are lower integrals in `[0, ∞]`. The floor `a` is
  `ENNReal.ofReal`, `0` when `δ + c ≥ 1 − 1/e`.
* **The size factor** of `μ` against `Pm` is never named as a function: "nondecreasing on the
  sizes `≥ L`" is the cross-multiplied condition `μ(sz = n) Pm(sz = n') ≤ μ(sz = n') Pm(sz = n)`
  for `L ≤ n ≤ n'`, and its constancy is the cross-multiplied equality in `[0, ∞]`, so no fiber
  needs positive mass.
* **`D_{<L}`** is `Nat.card` of the outcomes of size below `L`, read only when that set is
  finite (on the derivations it is, finitely many derivations having at most `L` nodes).
* **The sweep through its contract.** The mass floor reads the stage law only through
  `CappedRamp.IsBudgetedSweep` (its repeat-fraction field) and the clock; no probability is
  edited, every stage law being named by the contract.
* **The frontier** is `CappedRamp.truncationLevel` of stage `j` against its history (the
  earlier stages) with the stage's own draw count, the level `J` that
  `CappedRamp.exists_factorLaw_stageLaws` names; the stage law is read only through that
  theorem, in both of its branches (a positive factor, or a nonnegative factor of the closure).

## Scope

* The mass floor is a floor only: no upper bound on the stage law's mass or mean at or beyond `L` is
  claimed. It is informative only when `δ + c < 1 − 1/e`; otherwise its floor is `0`.
* The floor on the stage law's expected size is proved for `L` at or beyond the stage's frontier,
  where the size factor is constant; below the frontier the floor is proved only under the
  rising-size-factor hypothesis of the general comparison.
* Nothing here locates the frontier: how large `J` is at a given stage is not bounded here.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

budgeted sweep, stage law, mass floor, conditional mean, Chebyshev sum inequality, size factor,
frontier, class factor, truncated size
-/

@[expose] public section
section TailMassFloor

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

variable [MeasurableSingletonClass T] [Countable T]

/-- **Chebyshev's sum inequality for two size laws**: if `b_n/a_n` is nondecreasing in the
sense `b_n a_{n'} ≤ b_{n'} a_n` for `n ≤ n'`, then `(Σ n a_n)(Σ b) ≤ (Σ n b_n)(Σ a)`, over all of
`ℕ` in `[0, ∞]`; no summability is needed. -/
theorem tsum_natCast_mul_mul_tsum_le (a b : ℕ → ℝ≥0∞)
    (h : ∀ n n' : ℕ, n ≤ n' → b n * a n' ≤ b n' * a n) :
    (∑' n : ℕ, (n : ℝ≥0∞) * a n) * ∑' k : ℕ, b k ≤
      (∑' n : ℕ, (n : ℝ≥0∞) * b n) * ∑' k : ℕ, a k := by
  set F : ℕ → ℕ → ℝ≥0∞ := fun n k => (n : ℝ≥0∞) * a n * b k with hF
  set G : ℕ → ℕ → ℝ≥0∞ := fun n k => (n : ℝ≥0∞) * b n * a k with hG
  have hpair' : ∀ n k, k ≤ n → F n k + F k n ≤ G n k + G k n := by
    intro n k hkn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hh := h k (k + d) hkn
    simp only [hF, hG, Nat.cast_add]
    calc ((k : ℝ≥0∞) + d) * a (k + d) * b k + k * a k * b (k + d)
        = k * (a (k + d) * b k + a k * b (k + d)) + d * (b k * a (k + d)) := by ring
      _ ≤ k * (a (k + d) * b k + a k * b (k + d)) + d * (b (k + d) * a k) := by gcongr
      _ = ((k : ℝ≥0∞) + d) * b (k + d) * a k + k * b k * a (k + d) := by ring
  have hpair : ∀ n k, F n k + F k n ≤ G n k + G k n := by
    intro n k
    rcases le_total k n with hkn | hnk
    · exact hpair' n k hkn
    · rw [add_comm (F n k), add_comm (G n k)]
      exact hpair' k n hnk
  have hX : (∑' n : ℕ, (n : ℝ≥0∞) * a n) * ∑' k : ℕ, b k = ∑' n : ℕ, ∑' k : ℕ, F n k := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun n => by rw [← ENNReal.tsum_mul_left]
  have hY : (∑' n : ℕ, (n : ℝ≥0∞) * b n) * ∑' k : ℕ, a k = ∑' n : ℕ, ∑' k : ℕ, G n k := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun n => by rw [← ENNReal.tsum_mul_left]
  have h2 : (∑' n : ℕ, ∑' k : ℕ, F n k) * 2 ≤ (∑' n : ℕ, ∑' k : ℕ, G n k) * 2 := by
    calc (∑' n : ℕ, ∑' k : ℕ, F n k) * 2
        = ∑' n : ℕ, ∑' k : ℕ, F n k + ∑' n : ℕ, ∑' k : ℕ, F k n := by
          rw [mul_two, ENNReal.tsum_comm (f := fun k n => F n k)]
      _ = ∑' n : ℕ, ∑' k : ℕ, (F n k + F k n) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun n => (ENNReal.tsum_add).symm
      _ ≤ ∑' n : ℕ, ∑' k : ℕ, (G n k + G k n) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k => hpair n k
      _ = ∑' n : ℕ, ∑' k : ℕ, G n k + ∑' n : ℕ, ∑' k : ℕ, G k n := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun n => ENNReal.tsum_add
      _ = (∑' n : ℕ, ∑' k : ℕ, G n k) * 2 := by
          rw [mul_two, ENNReal.tsum_comm (f := fun k n => G n k)]
  rw [hX, hY]
  exact (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- **A function of the size integrates over the sizes**: `∫ g(sz) dμ = Σ_n g(n) μ(sz = n)` on a
countable set with measurable points, in `[0, ∞]`. -/
theorem lintegral_comp_size (μ : Measure T) (sz : T → ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, g (sz x) ∂μ = ∑' n : ℕ, g n * μ {x | sz x = n} := by
  rw [← lintegral_map (measurable_of_countable g) (measurable_of_countable sz),
    lintegral_countable']
  exact tsum_congr fun n => by
    rw [Measure.map_apply (measurable_of_countable sz) (measurableSet_singleton n)]
    rfl

/-- **The comparison at or beyond `L`**: if the size factor of `μ` against `Pm` is nondecreasing on
the sizes `≥ L` (`μ(sz = n) Pm(sz = n') ≤ μ(sz = n') Pm(sz = n)` for `L ≤ n ≤ n'`), then `𝔼_Pm[sz;
sz ≥ L] · μ(sz ≥ L) ≤ 𝔼_μ[sz; sz ≥ L] · Pm(sz ≥ L)`: the expected size at or beyond `L` under `μ` is
at least that under `Pm`, multiplied out so that no event need have positive mass. Any two measures
on a countable set with measurable points. -/
theorem setLIntegral_size_mul_measure_le (Pm μ : Measure T) (sz : T → ℕ) (L : ℕ)
    (hmono : ∀ n n' : ℕ, L ≤ n → n ≤ n' →
      μ {x | sz x = n} * Pm {x | sz x = n'} ≤ μ {x | sz x = n'} * Pm {x | sz x = n}) :
    (∫⁻ x in {x | L ≤ sz x}, (sz x : ℝ≥0∞) ∂Pm) * μ {x | L ≤ sz x} ≤
      (∫⁻ x in {x | L ≤ sz x}, (sz x : ℝ≥0∞) ∂μ) * Pm {x | L ≤ sz x} := by
  have hA : MeasurableSet {x | L ≤ sz x} := MeasurableSet.of_discrete
  have hint : ∀ ν : Measure T, ∫⁻ x in {x | L ≤ sz x}, (sz x : ℝ≥0∞) ∂ν =
      ∑' n : ℕ, (n : ℝ≥0∞) * (if L ≤ n then ν {x | sz x = n} else 0) := fun ν => by
    rw [← lintegral_indicator hA]
    have : ({x | L ≤ sz x}.indicator fun x => (sz x : ℝ≥0∞)) =
        fun x => (fun n : ℕ => if L ≤ n then (n : ℝ≥0∞) else 0) (sz x) := by
      funext x; simp [Set.indicator]
    rw [this, lintegral_comp_size]
    exact tsum_congr fun n => by split_ifs <;> simp
  have hmass : ∀ ν : Measure T, ν {x | L ≤ sz x} =
      ∑' n : ℕ, (if L ≤ n then ν {x | sz x = n} else 0) := fun ν => by
    rw [← setLIntegral_one, ← lintegral_indicator hA]
    have : ({x | L ≤ sz x}.indicator fun _ => (1 : ℝ≥0∞)) =
        fun x => (fun n : ℕ => if L ≤ n then (1 : ℝ≥0∞) else 0) (sz x) := by
      funext x; simp [Set.indicator]
    rw [this, lintegral_comp_size]
    exact tsum_congr fun n => by split_ifs <;> simp
  rw [hint, hint, hmass, hmass]
  refine tsum_natCast_mul_mul_tsum_le _ _ fun n n' hnn' => ?_
  by_cases hn : L ≤ n
  · rw [if_pos hn, if_pos (hn.trans hnn'), if_pos hn, if_pos (hn.trans hnn')]
    exact hmono n n' hn hnn'
  · rw [if_neg hn, if_neg hn, zero_mul, mul_zero]

/-- **The floor at or beyond `L` from a mass floor and a rising size factor**: for finite measures
`P`, `μ` on a countable set with measurable points, if the size factor of `μ` against `P` is
nondecreasing on the sizes `≥ L` and `a ≤ μ(sz ≥ L)`, then `a · 𝔼_P[sz | sz ≥ L] ≤ 𝔼_μ sz`, and,
multiplied out, `a · (𝔼_P sz − 𝔼_P[sz; sz < L]) ≤ 𝔼_μ sz · P(sz ≥ L)`. -/
theorem mul_lintegral_cond_le_of_monotone (P μ : Measure T) [IsFiniteMeasure P]
    [IsFiniteMeasure μ] (sz : T → ℕ) (L : ℕ)
    (hmono : ∀ n n' : ℕ, L ≤ n → n ≤ n' →
      μ {x | sz x = n} * P {x | sz x = n'} ≤ μ {x | sz x = n'} * P {x | sz x = n})
    {a : ℝ≥0∞} (ha : a ≤ μ {x | L ≤ sz x}) :
    a * ∫⁻ x, (sz x : ℝ≥0∞) ∂(ProbabilityTheory.cond P {x | L ≤ sz x}) ≤
        ∫⁻ x, (sz x : ℝ≥0∞) ∂μ ∧
      a * (∫⁻ x, (sz x : ℝ≥0∞) ∂P - ∫⁻ x in {x | sz x < L}, (sz x : ℝ≥0∞) ∂P) ≤
        (∫⁻ x, (sz x : ℝ≥0∞) ∂μ) * P {x | L ≤ sz x} := by
  set A : Set T := {x | L ≤ sz x} with hAdef
  set X := ∫⁻ x, (sz x : ℝ≥0∞) ∂(ProbabilityTheory.cond P A) with hX
  set Y := ∫⁻ x, (sz x : ℝ≥0∞) ∂(ProbabilityTheory.cond μ A) with hY
  have hXY : a * X ≤ a * Y := by
    rcases eq_or_ne (μ A) 0 with hμ0 | hμ0
    · have ha0 : a = 0 := nonpos_iff_eq_zero.1 (ha.trans_eq hμ0)
      rw [ha0, zero_mul, zero_mul]
    gcongr
    rcases eq_or_ne (P A) 0 with hP0 | hP0
    · rw [hX, ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hP0, smul_zero,
        lintegral_zero_measure]
      exact zero_le
    have h := setLIntegral_size_mul_measure_le P μ sz L hmono
    rw [← lintegral_cond_mul_measure P A, ← lintegral_cond_mul_measure μ A, ← hX, ← hY,
      mul_assoc, mul_assoc, mul_comm (P A)] at h
    exact (ENNReal.mul_le_mul_iff_left (mul_ne_zero hμ0 hP0)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h
  have h1 : a * X ≤ ∫⁻ x, (sz x : ℝ≥0∞) ∂μ := hXY.trans (mul_lintegral_cond_le μ ha _)
  refine ⟨h1, ?_⟩
  rw [← lintegral_cond_mul_measure_eq_sub P sz L, ← hX, ← mul_assoc]
  gcongr

namespace IsBudgetedSweep

variable {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ}
  {R : RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ}
  {law : ℕ → ProbabilityMeasure T}

/-- **A budgeted sweep's stage law keeps its mass beyond the short outcomes**: at every ratio cap,
on a clock with slack, at every stage `j` and size `L` with finitely many outcomes of size below
`L`, at most `c · N_{j+1}` of them, the stage law puts mass at least
`1 − (δ + c)/(1 − 1/e)` on the sizes `≥ L`. The stage's own draws find at least
`n_j − δ N_{j+1}` distinct outcomes, at most the short ones among them below `L`, and
`n_j ≥ (1 − 1/e) N_{j+1}`. -/
theorem ofReal_le_measure_le_size (hN : IsSlackCheckpoints N σ)
    (hsw : IsBudgetedSweep C P sz R δ η N law) (j L : ℕ) (c : ℝ)
    [Finite {τ // sz τ < L}] (hD : (Nat.card {τ // sz τ < L} : ℝ) ≤ c * N (j + 1)) :
    ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) ≤
      (law j : Measure T) {τ | L ≤ sz τ} := by
  obtain ⟨hgain, hm⟩ := sub_le_expectedDistinct_single_of_repeatFraction_le hN law j
    (hsw.stageRepeatFraction_le j)
  set Q : Measure T := (law j : Measure T) with hQ
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  set D := Nat.card {τ // sz τ < L} with hDdef
  have hshort : ∑' τ, {τ | sz τ < L}.indicator (fun _ => (1 : ℝ≥0∞)) τ = D := by
    have hfin : {τ | sz τ < L}.Finite := Set.finite_coe_iff.1 (by assumption)
    rw [← tsum_subtype, ENNReal.tsum_set_one, ← hfin.cast_ncard_eq,
      ← Nat.card_coe_set_eq]
    rfl
  have hEU : (DrawFamily.single Q m).expectedDistinct ≤ D + m * Q {τ | L ≤ sz τ} := by
    refine (DrawFamily.expectedDistinct_le_tsum_min _).trans ?_
    have hsum : ∀ τ, ∑ k ∈ (DrawFamily.single Q m).stages,
        ((DrawFamily.single Q m).count k : ℝ≥0∞) * (DrawFamily.single Q m).law k {τ} =
          m * Q {τ} := fun τ => by simp [DrawFamily.single]
    simp_rw [hsum]
    rw [← hshort, ← Measure.tsum_indicator_apply_singleton Q _ MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases h : sz τ < L
    · simp [Set.indicator, h, not_le.2 h]
    · simp [Set.indicator, h, not_lt.1 h]
  have hQA : Q {τ | L ≤ sz τ} ≠ ⊤ := measure_ne_top _ _
  have hreal : (DrawFamily.single Q m).expectedDistinct.toReal ≤
      D + m * (Q {τ | L ≤ sz τ}).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top D,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hQA⟩) hEU
    rwa [ENNReal.toReal_add (ENNReal.natCast_ne_top D)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hQA), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  have hN1 : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have he : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hq1 : (Q {τ | L ≤ sz τ}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hkey : 1 - (δ + c) / (1 - Real.exp (-1)) ≤ (Q {τ | L ≤ sz τ}).toReal := by
    set q := (Q {τ | L ≤ sz τ}).toReal
    have h1 : (m : ℝ) * (1 - q) ≤ (δ + c) * N (j + 1) := by nlinarith
    have h2 : (1 - Real.exp (-1)) * N (j + 1) * (1 - q) ≤ (δ + c) * N (j + 1) :=
      (mul_le_mul_of_nonneg_right hm (by linarith)).trans h1
    have h3 : (1 - Real.exp (-1)) * (1 - q) ≤ δ + c := by
      refine le_of_mul_le_mul_right ?_ hN1
      nlinarith
    rw [sub_le_comm, le_div_iff₀ he]
    linarith
  exact ENNReal.ofReal_le_of_le_toReal hkey

end IsBudgetedSweep

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The stage law's mass beyond the short derivations, and its mean**: on a productive grammar
with a proper, strictly positive, subcritical base and a cyclic component reachable from the start,
at every ratio cap, every repeat measure, `δ > 0`, `η > 0` and clock with slack, at every stage `j`,
size `L` and `c` with `D_{<L} ≤ c · N_{j+1}` (`D_{<L}` the number of derivations of size below `L`),
the stage law puts mass at least `a = 1 − (δ + c)/(1 − 1/e)` at or beyond `L`, and its expected size
is at least `a` times its expected size conditioned on `|τ| ≥ L`. -/
theorem ratioCap_stageLaws_tail_mass_floor (G : Skeleton V) (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : IsSlackCheckpoints N σ) (j L : ℕ) (c : ℝ)
    (hD : (Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} : ℝ) ≤
      c * N (j + 1)) :
    ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) ≤
        (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} ∧
      ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(ProbabilityTheory.cond
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws C Pm
          DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) := by
  have hsw :=
    G.ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
  have : Finite {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} :=
    Finite.of_injective (fun τ => (⟨τ.1, τ.2.le⟩ :
      {τ : G.Derivation s // DerivationLaw.nodeCount τ ≤ L}))
      fun a b h => Subtype.ext (Subtype.mk.inj h)
  have hmass := hsw.ofReal_le_measure_le_size hN j L c hD
  exact ⟨hmass, MeasureTheory.mul_lintegral_cond_le _ hmass _⟩

end Skeleton

end PricedGrammars

end TailMassFloor

section FrontierFloor

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars


namespace CappedRamp

open ClassInvariantLaw StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

end CappedRamp

namespace Skeleton

open ClassInvariantLaw StageClock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The floor beyond the short derivations on the frontier range.** On a productive grammar with a
proper, strictly positive, subcritical base and a cyclic component reachable from the start, at
every ratio cap and repeat measure, `δ, η > 0` and a slack clock, at every stage `j`, every size `L`
at or beyond the stage's frontier and every `c` with `D_{<L} ≤ c · N_{j+1}` (`D_{<L}` the number of
derivations of size below `L`): the size factor of the stage law `μ_j` against the base `P` is
constant on the sizes `≥ L`, and with `a = 1 − (δ + c)/(1 − 1/e)`,
`a · 𝔼_P[|τ| | |τ| ≥ L] ≤ 𝔼_{μ_j}|τ|` and
`a · (𝔼_P|τ| − 𝔼_P[|τ|; |τ| < L]) ≤ 𝔼_{μ_j}|τ| · P(|τ| ≥ L)`. -/
theorem ratioCap_stageLaws_frontier_floor (G : Skeleton V) (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : IsSlackCheckpoints N σ) (j L : ℕ) (c : ℝ)
    (hD : (Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} : ℝ) ≤
      c * N (j + 1))
    (hL : CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
      (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) j)
      (stageDrawCount N (N (j + 1)) j) ≤ L) :
    (∀ n n' : ℕ, L ≤ n → n ≤ n' →
      (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} =
      (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) ∧
    ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(ProbabilityTheory.cond
          (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws C Pm
        DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) ∧
    ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
        ((∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s))) -
          ∫⁻ τ in {τ | DerivationLaw.nodeCount τ < L},
            (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s))) ≤
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws C Pm
        DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))) *
        (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have heq := fun n n' (hn : L ≤ n) (hnn' : n ≤ n') =>
    CappedRamp.stageLaws_size_mul_eq_of_truncationLevel_le C Pm hP
      DerivationLaw.nodeCount R hδ hη hN j n n' (hL.trans hn) hnn'
  have hmass := (ratioCap_stageLaws_tail_mass_floor G s hG P hPp hPpos hPsub Pm hPm C R hcyc δ hδ
    η hη N σ hN j L c hD).1
  exact ⟨heq, CappedRamp.mul_lintegral_cond_le_of_monotone (Pm : Measure (G.Derivation s))
    (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
      Measure (G.Derivation s))
    DerivationLaw.nodeCount L (fun n n' hn hnn' => (heq n n' hn hnn').le) hmass⟩

end Skeleton

end PricedGrammars

end FrontierFloor
