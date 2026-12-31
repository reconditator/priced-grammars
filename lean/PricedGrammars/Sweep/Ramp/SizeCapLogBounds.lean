/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Logarithmic bounds on the stage laws of the sweep at any ratio cap: strength, relative entropy,
  expected size and frontier, at a spread base and outside a heavy set

The sweep at a ratio cap `C` (`CappedRamp.stageLaws C`) chooses at stage `j`, ending at the
count `N = N (j + 1)`, the ramp of the size family truncated at the frontier `𝒥`
(`CappedRamp.truncationLevel C`), at the least strength whose run reads at most the budget
`δ`; the frontier is the least level whose truncation gap, read at the sharp certificate at `C`,
is within the tolerance `η`. This module bounds all four of the stage's numbers — the least
strength at the frontier, the relative entropy of the stage law from the base, its expected size,
and the frontier — by `A ln N + B`, with a point floor `ln(1/P(τ)) ≤ c·sz τ + c'` and an
exponential moment of the size, under the following hypotheses on the base.

* **Spread base, every cap.** For every `X ≥ 1` some occurring size `n ≤ a ln X + b` has each of
  its outcomes carrying at most `1/X` of the size's mass. Then strength, relative entropy and
  expected size are logarithmic at every ratio cap and every repeat measure.
* **Spread outside a heavy set.** A set `H` of outcomes may carry a fixed share `h` of every size,
  provided `h·Λ < δ`, `Λ` a bound on the repeat measure's gradient. The same three numbers stay
  logarithmic.
* **Spread base, cap at most the size bound.** At a cap at most `κ°_𝒥(λ)`
  (`CappedRamp.sizeRatioBound`), the frontier is logarithmic too, at every repeat measure.

Every bound on strength, entropy and size passes through the normaliser `Z` of the stage law,
whose density against the base is at most `1/Z`. At a positive least strength the reading is
exactly `δ`, and the Gibbs comparison gives `λδ ≤ ln(1/Z)`. The normaliser itself is logarithmic:
when the frontier lies above a spread size, the class of that size is fresh at the stage law; when
it lies at or below the spread size, the qualifying truncation gap binds, through the sharp
certificate at `C`, which reads the cap and so is at least `1/Z` (the cap's validity on the
truncated ramp). Outside a heavy set the heavy outcomes are charged at the gradient bound and the
rest are fresh up to `(N − 1)/X`, so the spread size class has staleness at most `δ − ε/2`,
`ε = min(δ − hΛ, 1)`, and `ln(1/Z) ≤ (1 + 2δ/ε)·ln(1/P(τ₀))`. For the frontier, at a size `n`
spread at the count, `ln κ°_𝒥(λ) ≤ ln(1/p_n) + λδ/2` and the least strength at a level above `n`
is at most `2 ln(1/p_n)/δ + 1`, so `ln cap ≤ 2 ln(1/p_n) + 1`, which is what the truncation gap's
curvature arm needs.

## Main results

### Spread base: strength, relative entropy and expected size

* `CappedRamp.stageLawStep_bounds_of_staleness_le` — the common core of the two one-stage bounds:
  at a stage as in the next item, if the staleness of one size class is at most `s < δ` under every
  law whenever the level lies above that size, then for every `K ≥ 2` with `δ ≤ K·(δ − s)` the
  strength and the density are bounded with `B = K ln(1/P(τ₀)) + 1 + |ln η|`.
* `CappedRamp.stageLawStep_bounds_of_spread` — at any ratio cap, at one stage (history of
  probability laws with run total `h ≤ δ·N_hist`, at least one draw, some level qualifying at the
  cap) with a size spread at the count `2N/δ` and an outcome `τ₀` of that size of positive base
  mass: the least strength at the frontier is at most `B/δ` and the stage law has density at most
  `e^B`, `B = 2 ln(1/P(τ₀)) + 1 + |ln η|`, whether the frontier lies above or at or below the
  spread size.
* `CappedRamp.stageLaws_bounds_of_spread` — at `δ ∈ (0, 1)`, under the spread hypothesis and the
  point floor, the same at every stage of the sweep at any ratio cap on a clock with slack, with `B`
  affine in `ln N (j + 1)`.
* `CappedRamp.stageLaws_log_bounds` — at any ratio cap, at every stage of the sweep on every clock
  with slack, at `δ ∈ (0, 1)`, under the spread hypothesis, the point floor and an exponential
  moment: the least strength at the frontier, the relative entropy of the stage law from the base
  and its expected size are at most `A ln N (j + 1) + B`, one pair `A`, `B` chosen before the clock.

### Spread outside a heavy set

* `Ramp.mul_staleness_le_of_heavySpread` — a class whose outcomes in `H` carry at most
  the share `h` of its base mass and whose other outcomes carry at most `1/X` of it each has
  staleness at most `h·Λ + (N − 1)/X`: `X·ς_c ≤ X·h·Λ + (N − 1)`, at every repeat measure.
* `CappedRamp.stageLawStep_bounds_of_heavySpread` — at any ratio cap, at one stage (history of
  probability laws with run total at most `δ` per draw, at least one draw, some level qualifying)
  with a size spread outside `H` at the count `2N/ε`, `h·Λ ≤ θ`, `θ + ε ≤ δ`, `ε > 0`, and an
  outcome `τ₀` of that size of positive base mass: the least strength at the frontier is at most
  `B/δ` and the stage law has density at most `e^B`, `B = (2δ/ε + 2) ln(1/P(τ₀)) + 1 + |ln η|`.
* `CappedRamp.stageLaws_bounds_of_heavySpread` — under the heavy-spread hypothesis with `h·Λ < δ`
  and the point floor, the same along the sweep on a clock with slack, with `B` affine in
  `ln N (j + 1)`.
* `CappedRamp.stageLaws_log_bounds_of_heavySpread` — at any ratio cap, at a repeat measure with
  gradient bound at most `Λ`, `h·Λ < δ`, under the heavy-spread hypothesis, a point floor and an
  exponential moment of the size: the least strength at the frontier, the relative entropy of the
  stage law from the base and its expected size are at most `A ln N (j + 1) + B` at every stage,
  `A`, `B` chosen before the clock.
* `Skeleton.ratioCap_sweep_log_upper_of_heavySpread` — on derivations of a productive
  grammar with a cyclic component reachable, at proper, strictly positive, subcritical
  rows, at every ratio cap and every repeat measure with gradient bound at most `Λ`, under the
  heavy-spread hypothesis with `h·Λ < δ`: the three numbers of every stage law used by the draws
  below `n` are at most `C₀ ln n` for all large `n`, `C₀` chosen before the clock.

### Spread base, cap at most the size bound: the frontier

* `CappedRamp.truncationLevel_le_of_spread` — at any ratio cap, at a stage with a size `n` spread at
  the count and a candidate level `J > n`: the least strength at `J` is at most `λ₀ = 2 ln(1/p_n)/δ
  + 1`; if the history's densities and the cap at that strength are at most `e^K` and an explicit
  closed form in `K`, `λ₀` and the base's tail at or beyond `J` is at most `η`, then `J` qualifies
  at the cap and the frontier `𝒥` is at most `J`.
* `CappedRamp.size_cap_leastStrength_le_of_spread` — there, the size-bound cap is at most the size
  bound, with its exponential bound, at every strength, and, at `δ < 1`, at most
  `e^{2 ln(1/p_n) + 1}` at the least strength at `J`.
* `CappedRamp.truncationLevel_le_of_spread_of_cap_le` — at a stage with a size `n` spread at the
  count and `δ ∈ (0, 1)`, at a cap at most the size bound there, with history densities at most
  `e^H` (`H ≥ 0`) and an exponential moment of the size: the frontier is at most
  `n + 1 + ⌈ln K_q / t⌉`, `K_q` an explicit constant that carries the factor `e^{3K}`,
  `K = H + 2 ln(1/p_n) + 1`, at every repeat measure.
* `CappedRamp.stageLaws_truncationLevel_le_of_cap_le` — along the sweep at a cap at most the size
  bound, at `δ ∈ (0, 1)`, under the spread hypothesis, the point floor and an exponential moment:
  the frontier of every stage `j` is at most `A ln N (j + 1) + B`, `A`, `B` chosen before the clock,
  at every repeat measure.
* `Skeleton.ratioCap_sweep_frontier_of_spread` — on derivations, at a cap at most the size bound and
  every repeat measure, at `δ ∈ (0, 1)`, at a spread base with a cyclic component reachable: there
  is `C > 0`, chosen before the clock, such that on every slack clock and for all large `n` the
  frontier of every stage used by the draws below `n` is at most `C ln n`.

## Modeling decisions

* **The cap through the interface only.** For strength, entropy and size the cap is read only
  through the stage objects of `SizeCapStages` and the validity of the cap on the truncated ramp
  (`CappedRamp.exists_normalizer_truncatedProjection`); no particular cap and no field beyond
  the interface is used, so those statements hold at `CappedRamp.RatioCap.ramp` and at
  `CappedRamp.RatioCap.size` alike. Single-stage statements take a cap at any universe of the
  history index; statements along the sweep take a cap at universe `0`, as `stageLaws` does.
* **The cap below the size bound, as a hypothesis.** The frontier results take an arbitrary ratio
  cap `C` and the hypothesis that its value is at most `κ°_𝒥(λ)` at the stage (one stage) or at
  every history (along the sweep). This holds for `CappedRamp.RatioCap.size`
  (`CappedRamp.RatioCap.size_cap_le_sizeRatioBound`), and so for every cap below it; it is not
  proved for `CappedRamp.RatioCap.ramp`, which is why it is a hypothesis and not a field of the
  interface.
* **Cap-free steps by name.** The Gibbs comparison (`Ramp.mul_stagePart_le_log_inv`), the
  freshness of a spread class (`Ramp.mul_staleness_le_of_spread`), the union-ceiling bound
  on the normaliser (`Ramp.log_inv_le_of_stationary`), the truncated classes below the
  level, the tail bound `P(τ₀)² ≤ Σ_{n ≥ J} S_n(2)`, and the candidate level and closing
  arithmetic of the frontier (`Ramp.closedForm_le_of_le`,
  `Ramp.mul_tail_le_of_log_le`, `Ramp.log_candidate_le`) are those of
  `RampStageLogBounds`.
* **The cap step for the frontier.** At the candidate level `J > n`, `n` spread at the count,
  `CappedRamp.sizeRatioBound_le_of_spread_count` gives `ln κ°_J(λ) ≤ ln(1/p_n) + λδ/2`, and
  the least strength is at most `2 ln(1/p_n)/δ + 1` by the member concentrated on the size `n`.
  Neither the gradient bound nor the ratio bound `κ_J(λ)` is read.
* **The truncation gap through its curvature arm.** The gap's minimum is bounded by its second arm
  `curv_J(e^{2λt} − 1)²`, `curv_J = ((m − 1)/2)·cap²·Y_2`; along the sweep the history's
  densities come from `CappedRamp.stageLaws_bounds_of_spread`.
* **Law-generic.** Outcomes form a countable type with measurable points; the base charges every
  outcome and has unbounded sizes of positive mass, the hypotheses under which
  `CappedRamp.stageLaws_exists_isQualifyingLevel` runs the sweep. On derivations the base is the
  derivation law of proper, strictly positive, subcritical rows and the size is the node count.
* **Every repeat measure.** Under a spread base the repeat measure `R` is arbitrary: no hypothesis
  is made on it, in particular none on its gradient bound (`RepeatMeasure.bound`);
  the one-stage bound is explicit and contains neither the gradient bound nor the cap. The spread
  size is read at `X = 2N/δ`, so that the spread size class has staleness at most `δ/2`.
* **The heavy set is charged in full.** The outcomes of `H` enter the staleness at the gradient
  bound `Λ`, the most a draw can be charged; nothing about their freshness is used. The bound `Λ`
  is a hypothesis on the repeat measure at every history and stage. At the exact measure `Λ = 1`
  (`Ramp.bound_exactMeasure`), so the condition `h·Λ < δ` reads `h < δ`: the budget must
  exceed the heavy share. With `H = ∅` and `h = 0` the heavy-spread hypothesis is the spread
  hypothesis.
* **The margin.** Outside a heavy set the spread size is read at `X = 2N/ε`, `ε = min(δ − hΛ, 1)`,
  so that its class has staleness at most `δ − ε/2`; the cap at `1` keeps `X ≥ 1` at every budget,
  including `δ ≥ 1`. The statements outside a heavy set assume no upper bound on `δ`; those along
  the sweep at a spread base, and the frontier bounds at a cap at most the size bound, assume
  `δ < 1`.
* **Constants.** Chosen after the base, the size map, the repeat measure, the cap, `δ`, `η` (and
  `Λ`, `h` outside a heavy set) and the constants of the hypotheses, and before the clock; on
  derivations, after the grammar, the base, the cap, the repeat measure, `δ` and `η`.
* **Laws named, not built.** The stage laws are those of `SizeCapStages`, each named by its
  extremal property and drawn from the draw law of the node counter's conditional rows; the base is
  the pricing output of a share vector or a base given by its rows. Nothing here edits a probability
  or forms a law.

## Scope

* Upper bounds only; no lower bound on any of the four numbers is proved. The constants are
  explicit and crude.
* The frontier is bounded only at a cap at most the size bound and at a spread base; at a cap not
  known to be (for instance `CappedRamp.RatioCap.ramp`), or under the heavy-spread hypothesis alone,
  nothing here bounds it.
* The condition `h·Λ < δ` cannot be dropped by this argument: at `h·Λ = δ` the spread class's
  staleness bound `h·Λ + (N − 1)/X` is at least `δ` at every `X`, and the Gibbs comparison gives no
  bound on the normaliser. Whether the stage laws stay logarithmic at `h·Λ = δ` is not decided
  here.
* The spread (or heavy-spread) hypothesis, the point floor and the exponential moment are
  hypotheses of the law-generic statements. On derivations the floor and the moment are proved
  (`Skeleton.ramp_sweep_base_facts`), and the spread or heavy-spread hypothesis remains
  one (at a base with a positive order-one gap the spread is supplied by
  `Skeleton.exists_spread_of_orderOneGap_pos`).
* No statement is specialised to `CappedRamp.RatioCap.size` or to a particular base; the
  cap and the base enter through the hypotheses above.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

ratio cap, repeat measure, least strength, normaliser, Gibbs comparison, spread base, heavy set,
staleness, size bound, frontier, truncation gap, sharp certificate, flat base, order-one gap,
logarithmic bound

-/

@[expose] public section
section SpreadBounds

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {κ : Type u}

/-! ### One stage at a ratio cap: the strength and the density are logarithmic -/

/-- **The log of an inverse normaliser is at most the surprisal of an outcome plus the exponent of
its class.** Let `A` be a set of finite `P`-measure containing an outcome `τ₀` with `P{τ₀} ≠ 0`, let
`Z > 0` and `x` be reals, and let `P(A)·e^{−x}/Z ≤ 1`. Then `ln(1/Z) ≤ −ln P{τ₀} + x`. -/
private theorem log_inv_normalizer_le_of_class_mass_le_one {α : Type*} [MeasurableSpace α]
    {P : Measure α} {A : Set α} {τ₀ : α} (hτ₀ : τ₀ ∈ A) (hA : P A ≠ ⊤) (hP₀ : P {τ₀} ≠ 0)
    {Z x : ℝ} (hZ : 0 < Z) (hmass : (P A).toReal * Real.exp (-x) / Z ≤ 1) :
    Real.log Z⁻¹ ≤ -Real.log (P {τ₀}).toReal + x := by
  have hsub : ({τ₀} : Set α) ⊆ A := Set.singleton_subset_iff.2 hτ₀
  have hP₀pos : 0 < (P {τ₀}).toReal :=
    ENNReal.toReal_pos hP₀ (measure_ne_top_of_subset hsub hA)
  have hpn : (P {τ₀}).toReal ≤ (P A).toReal := ENNReal.toReal_mono hA (measure_mono hsub)
  rw [div_le_one hZ] at hmass
  have hZge : (P {τ₀}).toReal * Real.exp (-x) ≤ Z :=
    (mul_le_mul_of_nonneg_right hpn (Real.exp_pos _).le).trans hmass
  have h := Real.log_le_log (mul_pos hP₀pos (Real.exp_pos _)) hZge
  rw [Real.log_mul hP₀pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  rw [Real.log_inv]
  linarith

/-- **The inverse normaliser at a level at most the size of an outcome, from the stage gap.** At any
ratio cap `C`, strength `λ` and level `J`, a history of probability laws, a stage of `m ≥ 1` draws:
let `Q` be a probability law with point masses `P{τ}·e^{−λ ς}/Z`, `ς` the staleness under
`Q` of the truncated class of `τ`; let `1/Z` be at most the cap, the tail certificate at `J` be
finite and the stage gap at that certificate be at most `η`. Then for every outcome `τ₀` of size at
least `J` and positive base mass, `ln(1/Z) ≤ −ln P{τ₀} + 1 + |ln η|`. -/
private theorem log_inv_normalizer_le_of_level_le_size (C : RatioCap.{u} T)
    (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0}
    {J : ℕ} {Q : Measure T} [IsProbabilityMeasure Q] {Z η : ℝ}
    (hpt : ∀ τ, (Q {τ}).toReal = ((P : Measure T) {τ}).toReal * Real.exp (-(lam *
      (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m
        (truncatedSize sz J τ)).toReal)) / Z)
    (hcap : ENNReal.ofReal Z⁻¹ ≤ C.cap P sz R F m lam J)
    (htail : sharpTailBound C P sz R F m lam J ≠ ⊤)
    (hgap : stageGap C P sz R F m lam J (sharpTailBound C P sz R F m lam J).toReal ≤ η)
    {τ₀ : T} (hJτ : J ≤ sz τ₀) (hP₀ : (P : Measure T) {τ₀} ≠ 0) :
    Real.log Z⁻¹ ≤ -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η| := by
  have hZ0 : 0 < Z := by
    by_contra hZ
    refine IsProbabilityMeasure.ne_zero Q (Measure.ext_of_singleton fun τ => ?_)
    have h0 : (Q {τ}).toReal ≤ 0 :=
      (hpt τ).trans_le (div_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hZ))
    exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top _ _)
  have := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hP₀pos : 0 < ((P : Measure T) {τ₀}).toReal :=
    ENNReal.toReal_pos hP₀ (measure_ne_top _ _)
  have hℓ0 : 0 ≤ -Real.log ((P : Measure T) {τ₀}).toReal :=
    neg_nonneg.2 (Real.log_nonpos hP₀pos.le
      (RepeatMeasure.toReal_measure_singleton_le_one _ τ₀))
  set P₀ : ℝ := ((P : Measure T) {τ₀}).toReal with hP₀def
  have hlam0 : (0 : ℝ) ≤ lam := lam.coe_nonneg
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m
  set σ := (sharpTailBound C P sz R F m lam J).toReal with hσ
  have hgap2 : 2 * lam * σ ≤ η := by
    have hmin : 0 ≤ min (2 * R.bound F m * (Real.exp (2 * lam * σ) - 1))
        (gapConstant C P sz R F m lam J * (Real.exp (2 * lam * σ) - 1) ^ 2) := by
      have he : 0 ≤ Real.exp (2 * lam * σ) - 1 := by
        linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * (lam : ℝ) * σ)]
      exact le_min (by positivity)
        (mul_nonneg (gapConstant_nonneg C P sz R F m lam J) (by positivity))
    rw [stageGap, Ramp.sharpGap] at hgap
    linarith [mul_nonneg hlam0 hmin]
  -- the certificate is at least `(N − 1)·(1/Z)·P(τ₀)`
  have hσlow : ((F.drawCount + m - 1 : ℕ) : ℝ) * Z⁻¹ * P₀ ≤ σ := by
    have hK : ENNReal.ofReal Z⁻¹ ≤ sharpDensityBound C P sz R F m lam J :=
      hcap.trans (le_max_left _ _)
    have hT : (P : Measure T) {τ₀} ≤
        Ramp.collisionTail (P : Measure T) sz J ^ ((1 : ℝ) / 2) := by
      have h := ENNReal.rpow_le_rpow (Ramp.sq_le_collisionTail (P : Measure T) sz hJτ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
    have hle : ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Z⁻¹ * (P : Measure T) {τ₀} ≤
        sharpTailBound C P sz R F m lam J := by
      rw [sharpTailBound]
      gcongr
    have h := ENNReal.toReal_mono htail hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (inv_nonneg.2 hZ0.le)] at h
    exact h
  have hcount : ((F.drawCount + m - 1 : ℕ) : ℝ) = ((F.drawCount + (m - 1) : ℕ) : ℝ) := by
    congr 1
    omega
  rcases le_or_gt 1 ((lam : ℝ) * ((F.drawCount + (m - 1) : ℕ) : ℝ)) with hbig | hsmall
  · -- a strength above `1/(N − 1)`: the gap gives `1/Z ≤ η/(2P(τ₀))`
    have h1 : 2 * Z⁻¹ * P₀ ≤ η := by
      have h2 : 2 * lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) * Z⁻¹ * P₀) ≤ η := by
        rw [← hcount]
        exact (mul_le_mul_of_nonneg_left hσlow (by positivity)).trans hgap2
      have h3 : 2 * Z⁻¹ * P₀ ≤ 2 * lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) * Z⁻¹ * P₀) := by
        have hz : 0 ≤ Z⁻¹ * P₀ := by positivity
        linarith [mul_le_mul_of_nonneg_right hbig hz]
      linarith
    have hη : 0 < η := lt_of_lt_of_le (by positivity) h1
    have h2 : Z⁻¹ ≤ η / (2 * P₀) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_div hη.ne' (by positivity), Real.log_mul (by norm_num) hP₀pos.ne'] at h3
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have := le_abs_self (Real.log η)
    linarith
  · -- a strength below `1/(N − 1)`: the normaliser is at least `e^{−1}`
    have h := Ramp.log_inv_le_of_stationary (P := (P : Measure T))
      (cls := truncatedSize sz J)
      (R := R) (m := m) (lam := lam) hF Q hZ0 hpt
    have := abs_nonneg (Real.log η)
    linarith

/-- **The one-stage bounds from a staleness bound on one size class.** At any ratio cap, at a stage
whose history consists of probability laws with run total at most `δ` per draw, with at least one
draw, at `δ > 0`, when some level qualifies: let `τ₀` be an outcome of size `n` with `P(τ₀) ≠ 0`,
and let the staleness of the size class `n` be at most `s < δ`, `s ≥ 0`, under every law whenever
the truncation level lies above `n`. Then for every `K ≥ 2` with `δ ≤ K·(δ − s)` the
least strength is at most `(K·(−ln P(τ₀)) + 1 + |ln η|)/δ` and the stage law is at most
`e^{K·(−ln P(τ₀)) + 1 + |ln η|}·P`. -/
theorem stageLawStep_bounds_of_staleness_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hδ : 0 < δ) (hh : R.total F ≤ δ * F.drawCount)
    (hq : ∃ J, IsQualifyingLevel C P sz R δ η F m J) {n : ℕ} {s K : ℝ} (hs0 : 0 ≤ s) (hsδ : s < δ)
    (hK2 : 2 ≤ K) (hKs : δ ≤ K * (δ - s))
    (hstale : n < truncationLevel C P sz R δ η F m → ∀ Q : ProbabilityMeasure T,
      (Ramp.staleness (P : Measure T) (truncatedSize sz (truncationLevel C P sz R δ η F m)) R F
        (Q : Measure T) m (n : ℕ∞)).toReal ≤ s)
    {τ₀ : T} (hτ₀ : sz τ₀ = n) (hP₀ : (P : Measure T) {τ₀} ≠ 0) :
    (Ramp.leastStrength P sz (truncationLevel C P sz R δ η F m) R F m δ).toReal ≤
      (K * -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η|) / δ ∧
    ∀ τ, (stageLawStep C P sz R δ η F m : Measure T) {τ} ≤
      ENNReal.ofReal (Real.exp (K * -Real.log ((P : Measure T) {τ₀}).toReal + 1 +
        |Real.log η|)) * (P : Measure T) {τ} := by
  have := nonempty_of_isProbabilityMeasure (P : Measure T)
  set J := truncationLevel C P sz R δ η F m with hJdef
  obtain ⟨hJ1, -, hfin, htail, hgap⟩ := (truncationLevel_spec C P sz R δ η F m hq).1
  set lam : ℝ≥0 := (Ramp.leastStrength P sz J R F m δ).toNNReal with hlam
  set Q := Ramp.truncatedProjection P sz J R F m lam with hQdef
  have hlaw : stageLawStep C P sz R δ η F m = Q := stageLawStep_of_exists C P sz R δ η F m hq
  obtain ⟨Z, hZ0, hZ1, hpt, hcls, hcap⟩ :=
    exists_normalizer_truncatedProjection C P sz R hF hm lam J
  set L : ℝ := Real.log Z⁻¹ with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hZ0).2 hZ1)
  set P₀ : ℝ := ((P : Measure T) {τ₀}).toReal with hP₀def
  have hP₀pos : 0 < P₀ := ENNReal.toReal_pos hP₀ (measure_ne_top _ _)
  have hP₀1 : P₀ ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one _ τ₀
  set ℓ : ℝ := -Real.log P₀ with hℓ
  have hℓ0 : 0 ≤ ℓ := neg_nonneg.2 (Real.log_nonpos hP₀pos.le hP₀1)
  set B : ℝ := K * ℓ + 1 + |Real.log η| with hB
  set D : ℝ := (F.drawCount : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam0 : (0 : ℝ) ≤ lam := lam.coe_nonneg
  -- the strength against the normaliser
  have hlamL : (lam : ℝ) * δ ≤ L := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ Ramp.leastStrength P sz J R F m δ) with
      h0 | hpos
    · have : (lam : ℝ) = 0 := by rw [hlam, ← h0]; rfl
      rw [this, zero_mul]
      exact hL0
    have hread :=
      Ramp.reading_truncatedProjection_eq_of_leastStrength_pos P sz J R hF hm hfin hpos
    rw [← hlam, ← hQdef, RepeatMeasure.reading_eq R hF] at hread
    have hNpos : 0 < D + m := by positivity
    rw [div_eq_iff hNpos.ne'] at hread
    have hstage : δ ≤ R.stagePart F m Q := by
      have h1 : (m : ℝ) * δ ≤ m * R.stagePart F m Q := by linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hG :=
      Ramp.mul_stagePart_le_log_inv (R := R) (m := m) hF (Q : Measure T) hZ0 hZ1 hpt
    exact (mul_le_mul_of_nonneg_left hstage hlam0).trans hG
  have hKℓ : 2 * ℓ ≤ K * ℓ := mul_le_mul_of_nonneg_right hK2 hℓ0
  -- the normaliser
  have hLB : L ≤ B := by
    rcases lt_or_ge n J with hnJ | hJn
    · -- the size is a class of its own, of staleness at most `s`
      set c : ℕ∞ := (n : ℕ∞) with hc
      have hpre : truncatedSize sz J ⁻¹' {c} = sz ⁻¹' {n} :=
        Ramp.preimage_truncatedSize_singleton_of_lt sz hnJ
      set ςc : ℝ :=
        (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m c).toReal with hςc
      have hςs : ςc ≤ s := hstale hnJ Q
      -- the class mass
      have hmass := hcls c
      rw [hpre] at hmass
      have hQ1 : ((Q : Measure T) (sz ⁻¹' {n})).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have hLle : L ≤ ℓ + lam * s :=
        (log_inv_normalizer_le_of_class_mass_le_one (P := (P : Measure T))
          (A := sz ⁻¹' {n}) hτ₀ (measure_ne_top _ _) hP₀ hZ0
          (hmass.symm.trans_le hQ1)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hςs hlam0) _)
      have hlam1 : (lam : ℝ) * (δ - s) ≤ ℓ := by linarith
      have hLℓ : L ≤ K * ℓ := by
        have h1 : (ℓ + lam * s) * (δ - s) ≤ ℓ * δ := by
          linarith [mul_le_mul_of_nonneg_right hlam1 hs0]
        have h2 : ℓ * δ ≤ (K * ℓ) * (δ - s) := by
          linarith [mul_le_mul_of_nonneg_left hKs hℓ0]
        exact hLle.trans (le_of_mul_le_mul_right (h1.trans h2) (by linarith))
      have habs := abs_nonneg (Real.log η)
      rw [hB]
      linarith
    · -- the frontier lies at or below the spread size: the truncation gap binds
      have h : L ≤ ℓ + 1 + |Real.log η| :=
        log_inv_normalizer_le_of_level_le_size C P sz R hF hm hpt hcap htail hgap
          (hτ₀ ▸ hJn : J ≤ sz τ₀) hP₀
      rw [hB]
      linarith
  refine ⟨?_, fun τ => ?_⟩
  · have hle : (lam : ℝ) ≤ B / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    rw [← ENNReal.coe_toNNReal_eq_toReal]
    exact hle
  · rw [hlaw]
    have hQ : (Q : Measure T) {τ} = ENNReal.ofReal
        (Real.exp (-(lam * (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m
          (truncatedSize sz J τ)).toReal)) / Z) * (P : Measure T) {τ} :=
      Ramp.measure_singleton_eq_ofReal_mul (by rw [hpt τ, mul_div_assoc])
    rw [hQ]
    gcongr
    calc Real.exp (-(lam * (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m
          (truncatedSize sz J τ)).toReal)) / Z
        ≤ 1 / Z := by
          gcongr
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam0 ENNReal.toReal_nonneg))
      _ = Real.exp L := by rw [hL, Real.exp_log (inv_pos.2 hZ0), one_div]
      _ ≤ Real.exp B := Real.exp_le_exp.2 hLB

/-- **The strength and the density of a stage law at a ratio cap, at a size spread at the count.**
At any ratio cap `C`, at a stage whose history consists of probability laws with run total
`h ≤ δ·N_hist`, with `m ≥ 1` draws (so `N = N_hist + m`), at `δ > 0`, when some level qualifies at
`C`: if a size `n` is *spread at the count*, every outcome `τ` of size `n` having
`(2N/δ)·P(τ) ≤ p_n`, and `τ₀` is an outcome of size `n` of positive base mass, then with
`B = 2 ln(1/P(τ₀)) + 1 + |ln η|` the least strength at the frontier is at most `B/δ` and the stage
law has density at most `e^B` against the base. At every repeat measure, through the normaliser of
the stage law (`Ramp.mul_stagePart_le_log_inv`) and the cap's validity on the truncated ramp, never
through the gradient bound. -/
theorem stageLawStep_bounds_of_spread (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hδ : 0 < δ) (hh : R.total F ≤ δ * F.drawCount)
    (hq : ∃ J, IsQualifyingLevel C P sz R δ η F m J) {n : ℕ}
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}))
    {τ₀ : T} (hτ₀ : sz τ₀ = n) (hP₀ : (P : Measure T) {τ₀} ≠ 0) :
    (Ramp.leastStrength P sz (truncationLevel C P sz R δ η F m) R F m δ).toReal ≤
      (2 * -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η|) / δ ∧
    ∀ τ, (stageLawStep C P sz R δ η F m : Measure T) {τ} ≤
      ENNReal.ofReal (Real.exp (2 * -Real.log ((P : Measure T) {τ₀}).toReal + 1 +
        |Real.log η|)) * (P : Measure T) {τ} := by
  refine stageLawStep_bounds_of_staleness_le C P sz R hF hm hδ hh hq (s := δ / 2) (by positivity)
    (by linarith) le_rfl (by linarith) (fun hnJ Q => ?_) hτ₀ hP₀
  set J := truncationLevel C P sz R δ η F m with hJdef
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c : ℕ∞ := (n : ℕ∞) with hc
  set D : ℝ := (F.drawCount : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hpre : truncatedSize sz J ⁻¹' {c} = sz ⁻¹' {n} :=
    Ramp.preimage_truncatedSize_singleton_of_lt sz hnJ
  set X : ℝ := 2 * (D + m) / δ with hX
  have hXpos : 0 < X := by positivity
  have hspread := Ramp.mul_staleness_le_of_spread (P := (P : Measure T))
    (cls := truncatedSize sz J) (R := R) (m := m) hF (Q : Measure T) c
    (X := ENNReal.ofReal X) (fun τ hτ => by
      have hτ' : sz τ = n := by
        have : τ ∈ truncatedSize sz J ⁻¹' {c} := hτ
        rw [hpre] at this
        exact this
      rw [hpre]
      exact hn τ hτ')
  set ςc : ℝ :=
    (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m c).toReal with hςc
  have hςtop : Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Ramp.staleness_le_bound (P : Measure T) _ R hF (Q : Measure T) m c)
  have hςc : X * ςc ≤ D + (m - 1 : ℕ) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hspread
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hXpos.le, ENNReal.toReal_natCast] at h
    rw [hD]
    exact_mod_cast h
  have hςδ : ςc ≤ δ / 2 := by
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_sub hm]
      linarith
    have h1 : X * ςc ≤ D + m := by linarith
    rw [hX, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
    have hDm : 0 < D + m := by positivity
    have : 2 * ςc ≤ δ := by nlinarith
    linarith
  exact hςδ

/-! ### Along the sweep at a ratio cap -/

omit [MeasurableSingletonClass T] [Countable T] in
/-- **A spread size at a count.** Under the spread hypothesis (for every `X ≥ 1` some occurring
size `n ≤ a ln X + b` has each of its outcomes `τ` with `X·P(τ) ≤ p_n`), at `δ > 0` and a count
`M ≥ δ/2`: there are an outcome `τ₀` and its size `n` such that every outcome `τ` of size `n` has
`(2M/δ)·P(τ) ≤ p_n` and `n ≤ a (ln 2 + ln M − ln δ) + b`. -/
private theorem exists_spread_at_count (P : ProbabilityMeasure T) (sz : T → ℕ) {a b : ℝ}
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ 2 * M) :
    ∃ n τ₀, sz τ₀ = n ∧
      (∀ τ, sz τ = n → ENNReal.ofReal (2 * M / δ) * (P : Measure T) {τ} ≤
        (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * (Real.log 2 + Real.log M - Real.log δ) + b := by
  have hX1 : 1 ≤ 2 * M / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  obtain ⟨n, ⟨τ₀, hτ₀⟩, hn, hnX⟩ := hsp _ hX1
  have hM0 : 0 < M := by linarith
  rw [Real.log_div (by positivity) hδ.ne', Real.log_mul two_ne_zero hM0.ne'] at hnX
  exact ⟨n, τ₀, hτ₀, hn, hnX⟩

/-- **The bound of a stage at a ratio cap, read at the count.** At any ratio cap `C`, against a
base charging every outcome with unbounded sizes of positive mass, at `δ ∈ (0, 1)` and `η > 0`,
under the spread hypothesis (for every `X ≥ 1` an occurring size `n ≤ a ln X + b` whose outcomes
each carry at most `1/X` of its mass) and the point floor (`ln(1/P(τ)) ≤ c·sz τ + c'`, `c ≥ 0`), at
every repeat measure, at stage `j` of the sweep at `C` on a clock with slack, wherever the frontier
lies relative to the spread size read at `X = 2N (j + 1)/δ`: the least strength at the frontier is
finite and at most `(A₁ ln N (j + 1) + B₁)/δ`, and the stage law has density at most
`e^{A₁ ln N (j + 1) + B₁}` against the base, with `A₁ = 2ca` and
`B₁ = 2c(a(ln 2 − ln δ) + b) + 2c' + 1 + |ln η|`. -/
theorem stageLaws_bounds_of_spread (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    {δ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) {a b c c' : ℝ} (hc : 0 ≤ c)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ + c')
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    (Ramp.leastStrength P sz
        (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) δ).toReal ≤
      (2 * c * a * Real.log (N (j + 1)) +
        (2 * c * (a * (Real.log 2 - Real.log δ) + b) + 2 * c' + 1 + |Real.log η|)) / δ ∧
    Ramp.leastStrength P sz
        (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) δ ≠ ⊤ ∧
    ∀ τ, (stageLaws C P sz R δ η N j : Measure T) {τ} ≤
      ENNReal.ofReal (Real.exp (2 * c * a * Real.log (N (j + 1)) +
        (2 * c * (a * (Real.log 2 - Real.log δ) + b) + 2 * c' + 1 + |Real.log η|))) *
        (P : Measure T) {τ} := by
  set law := stageLaws C P sz R δ η N with hlawdef
  set F := earlierStages N law j with hFdef
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have hh : R.total F ≤ δ * F.drawCount :=
    Ramp.total_earlierStages_le_of_runReading_le hN R law j fun i _ =>
      stageLaws_runReading_le C P hP sz hunb R hN hδ hη i
  have hcast : (F.drawCount : ℝ) + m = N (j + 1) := by
    exact_mod_cast (add_comm _ _).trans (stageDrawCount_add_drawCount_earlierStages N law j)
  have hq := stageLaws_exists_isQualifyingLevel C P hP sz hunb R hN hδ hη j
  set Nt : ℝ := (N (j + 1) : ℝ) with hNt
  have hN1 : (1 : ℝ) ≤ Nt := by rw [hNt]; exact_mod_cast hN.one_le (j + 1)
  obtain ⟨n, τ₀, hτ₀, hn, hnX⟩ := exists_spread_at_count P sz hsp (M := Nt) hδ (by linarith)
  have hn' : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}) := fun τ hτ => by
    rw [hcast]
    exact hn τ hτ
  obtain ⟨hstr, hden⟩ := stageLawStep_bounds_of_spread C P sz R hF hm hδ hh hq hn' hτ₀ (hP τ₀)
  -- the stage constant against the count
  have hBle : 2 * -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η| ≤
      2 * c * a * Real.log Nt +
        (2 * c * (a * (Real.log 2 - Real.log δ) + b) + 2 * c' + 1 + |Real.log η|) := by
    have h1 := hfl τ₀
    rw [hτ₀] at h1
    have h2 : c * (n : ℝ) ≤ c * (a * (Real.log 2 + Real.log Nt - Real.log δ) + b) :=
      mul_le_mul_of_nonneg_left hnX hc
    nlinarith
  have hlaw : law j = stageLawStep C P sz R δ η F m := stageLaws_eq C P sz R δ η N j
  refine ⟨hstr.trans (div_le_div_of_nonneg_right hBle hδ.le), (truncationLevel_spec C P sz R δ η F m
    hq).1.2.2.1, fun τ => ?_⟩
  rw [hlaw]
  refine (hden τ).trans ?_
  gcongr

/-- **The strength, the relative entropy and the expected size of every stage law are
logarithmic in the count, at every ratio cap and every repeat measure.** At any ratio cap `C`,
against a base charging every outcome with unbounded sizes of positive mass, at `δ ∈ (0, 1)` and
`η > 0`: under the spread hypothesis (for every `X ≥ 1` an occurring size `n ≤ a ln X + b`,
`a ≥ 0`, whose outcomes each carry at most `1/X` of its mass), the point floor
`ln(1/P(τ)) ≤ c·sz τ + c'` (`c ≥ 0`) and an exponential moment `∫ e^{t·sz} dP ≤ M` (`t > 0`),
there are constants `A`, `B`, chosen before the clock, such that on every clock with slack, at
every stage `j` of the sweep at `C`, the least strength at the frontier, the relative entropy of
the stage law from the base and its expected size are at most `A ln N (j + 1) + B`. No hypothesis
is made on the repeat measure, in particular none on its gradient bound. -/
theorem stageLaws_log_bounds (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    {δ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) {a b c c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ + c')
    {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M) :
    ∃ A B : ℝ, ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
      Ramp.leastStrength P sz
          (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) ∧
      InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T) (P : Measure T)
          ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) ∧
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(stageLaws C P sz R δ η N j : Measure T) ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) := by
  have hM0 : 0 ≤ M := InformationTheory.nonneg_of_lintegral_exp_size_le _ sz ht hM
  set A₁ : ℝ := 2 * c * a with hA₁
  set K₀ : ℝ := 2 * c * (a * (Real.log 2 - Real.log δ) + b) + 2 * c' + 1 + |Real.log η| with hK₀
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨A₁ / δ + A₁ + 2 * A₁ / t, |K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t,
    fun N σ hN j => ?_⟩
  obtain ⟨hstr, hfin, hden⟩ := stageLaws_bounds_of_spread C P hP sz hunb R hδ hδ1 hη hc hsp hfl hN j
  set Lg : ℝ := Real.log (N (j + 1)) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by exact_mod_cast hN.one_le (j + 1))
  set Bs : ℝ := A₁ * Lg + K₀ with hBs
  have hBs0 : 0 ≤ Bs := by
    have h1 := (ENNReal.toReal_nonneg : 0 ≤ (Ramp.leastStrength P sz
      (truncationLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j)) R
      (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) δ).toReal)
    have h2 := h1.trans hstr
    rw [hBs]
    exact (div_nonneg_iff.1 h2).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hδ)
  have hK := le_abs_self K₀
  have hAL : 0 ≤ A₁ * Lg := mul_nonneg hA₁0 hLg0
  have hAL1 : 0 ≤ A₁ / δ * Lg := by positivity
  have hAL2 : 0 ≤ 2 * A₁ / t * Lg := by positivity
  have hB1 : 0 ≤ |K₀| / δ := by positivity
  have hB2 : 0 ≤ 2 * |K₀| / t := by positivity
  have hB3 : 0 ≤ 2 * M / t := by positivity
  have hfinal : (A₁ / δ + A₁ + 2 * A₁ / t) * Lg + (|K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t) =
      A₁ / δ * Lg + A₁ * Lg + 2 * A₁ / t * Lg + (|K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t) := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (hstr.trans ?_)
    have h1 : Bs / δ = A₁ / δ * Lg + K₀ / δ := by rw [hBs]; ring
    have h2 : K₀ / δ ≤ |K₀| / δ := div_le_div_of_nonneg_right hK hδ.le
    rw [hfinal, h1]
    linarith
  · refine (InformationTheory.discreteRelEntropy_le_of_le_mul_exp (P : Measure T) _ hden).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hfinal]
    linarith
  · refine (InformationTheory.lintegral_size_le_of_le_mul_exp (P : Measure T)
      (stageLaws C P sz R δ η N j : Measure T) sz ht hBs0 hM0 hden hM).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 2 * Bs / t = 2 * A₁ / t * Lg + 2 * K₀ / t := by rw [hBs]; ring
    have h2 : 2 * K₀ / t ≤ 2 * |K₀| / t := by gcongr
    rw [hfinal, h1]
    linarith

end CappedRamp

end PricedGrammars

end SpreadBounds

section HeavySpreadBounds

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}
  {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T}
  {F : DrawFamily T κ} {m : ℕ}

/-- **A class spread outside a heavy set is fresh up to the heavy share.** If the outcomes of the
class `c` lying in a set `H` carry at most the share `h` of the class's base mass, and every other
outcome of the class carries at most `1/X` of it, the staleness of the class is at most
`h·Λ + (N − 1)/X` (`Λ` the gradient bound, `N − 1 = F.drawCount + (m − 1)` the other draws):
`X·ς_c ≤ X·h·Λ + (N − 1)`. Here the base, the law at which the staleness is read and every law of
the history are probability laws. -/
theorem mul_staleness_le_of_heavySpread (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (c : ι) (H : Set T) {h : ℝ≥0∞}
    (hH : P (cls ⁻¹' {c} ∩ H) ≤ h * P (cls ⁻¹' {c})) {X : ℝ≥0∞}
    (hX : ∀ τ, cls τ = c → τ ∉ H → X * P {τ} ≤ P (cls ⁻¹' {c})) :
    X * staleness P cls R F Q m c ≤
      X * (h * ENNReal.ofReal (R.bound F m)) + ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
  set s := cls ⁻¹' {c} with hs
  set g : T → ℝ≥0∞ := fun τ => ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) with hg
  set Λ : ℝ≥0∞ := ENNReal.ofReal (R.bound F m) with hΛ
  rw [staleness, ← hs]
  rcases eq_or_ne (P s) 0 with h0 | h0
  · have hz : ∑' τ, s.indicator (fun τ => P {τ} * g τ) τ = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      by_cases hτ : τ ∈ s
      · rw [Set.indicator_of_mem hτ, nonpos_iff_eq_zero.1
          ((measure_mono (Set.singleton_subset_iff.2 hτ)).trans h0.le), zero_mul]
      · exact Set.indicator_of_notMem hτ _
    rw [hz, mul_zero, mul_zero]
    exact zero_le
  have hgΛ : ∀ τ, g τ ≤ Λ := fun τ =>
    ENNReal.ofReal_le_ofReal (R.gradient_le_gradBound _ (isLawProfile_lawProfile hF) m τ _
      ENNReal.toReal_nonneg (RepeatMeasure.toReal_measure_singleton_le_one Q τ))
  have hsplit : ∀ τ, s.indicator (fun τ => P {τ} * g τ) τ =
      (s ∩ H).indicator (fun τ => P {τ} * g τ) τ +
        (s \ H).indicator (fun τ => P {τ} * g τ) τ := fun τ => by
    by_cases hτ : τ ∈ s <;> by_cases hτH : τ ∈ H <;> simp [Set.indicator, hτ, hτH]
  have hA : ∑' τ, (s ∩ H).indicator (fun τ => P {τ} * g τ) τ ≤ P (s ∩ H) * Λ := by
    calc ∑' τ, (s ∩ H).indicator (fun τ => P {τ} * g τ) τ
        ≤ ∑' τ, (s ∩ H).indicator (fun τ => P {τ}) τ * Λ := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : τ ∈ s ∩ H
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
            exact mul_le_mul_right (hgΛ τ) _
          · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
      _ = P (s ∩ H) * Λ := by
          rw [ENNReal.tsum_mul_right,
            Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete]
  have hB : X * ((P s)⁻¹ * ∑' τ, (s \ H).indicator (fun τ => P {τ} * g τ) τ) ≤
      ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
    have hpt : ∀ τ, X * ((P s)⁻¹ * (s \ H).indicator (fun τ => P {τ} * g τ) τ) ≤
        (s \ H).indicator g τ := by
      intro τ
      by_cases hτ : τ ∈ s \ H
      · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
        have h1 : (P s)⁻¹ * (X * P {τ}) ≤ 1 :=
          (by gcongr; exact hX τ hτ.1 hτ.2 : (P s)⁻¹ * (X * P {τ}) ≤ (P s)⁻¹ * P s).trans_eq
            (ENNReal.inv_mul_cancel h0 (measure_ne_top _ _))
        calc X * ((P s)⁻¹ * (P {τ} * g τ)) = (P s)⁻¹ * (X * P {τ}) * g τ := by ring
          _ ≤ 1 * g τ := by gcongr
          _ = g τ := one_mul _
      · simp [Set.indicator_of_notMem hτ]
    calc X * ((P s)⁻¹ * ∑' τ, (s \ H).indicator (fun τ => P {τ} * g τ) τ)
        = ∑' τ, X * ((P s)⁻¹ * (s \ H).indicator (fun τ => P {τ} * g τ) τ) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ∑' τ, (s \ H).indicator g τ := ENNReal.tsum_le_tsum hpt
      _ ≤ _ := tsum_indicator_grad_le hF Q (s \ H)
  have hA' : (P s)⁻¹ * ∑' τ, (s ∩ H).indicator (fun τ => P {τ} * g τ) τ ≤ h * Λ := by
    calc (P s)⁻¹ * ∑' τ, (s ∩ H).indicator (fun τ => P {τ} * g τ) τ
        ≤ (P s)⁻¹ * (h * P s * Λ) := by gcongr; exact hA.trans (by gcongr)
      _ = h * Λ := by
          rw [show (P s)⁻¹ * (h * P s * Λ) = (P s)⁻¹ * P s * (h * Λ) by ring,
            ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  rw [tsum_congr hsplit, ENNReal.tsum_add, mul_add, mul_add]
  exact add_le_add (by gcongr) hB

end Ramp

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {κ : Type u}

/-- **The strength and the density of a stage law at a ratio cap, at a size spread outside a
heavy set.** At any ratio cap `C`, at a stage whose history consists of probability laws with run
total `h_F ≤ δ·N_hist`, with `m ≥ 1` draws (`N = N_hist + m`), at `δ > 0`, when some level
qualifies at `C`: let `n` be a size whose outcomes in a set `H` carry at most the share `h ≥ 0` of
the size's base mass, with `h·Λ ≤ θ` (`Λ` the stage's gradient bound), `ε > 0` and
`θ + ε ≤ δ`, and whose other outcomes `τ` each have `(2N/ε)·P(τ) ≤ p_n`; let `τ₀` be an outcome of
size `n` of positive base mass. Then with `B = (2δ/ε + 2)·ln(1/P(τ₀)) + 1 + |ln η|` the least
strength at the frontier is at most `B/δ` and the stage law has density at most `e^B` against the
base. At every repeat measure. -/
theorem stageLawStep_bounds_of_heavySpread (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hδ : 0 < δ) (hhist : R.total F ≤ δ * F.drawCount)
    (hq : ∃ J, IsQualifyingLevel C P sz R δ η F m J) {θ ε h : ℝ} (hε : 0 < ε)
    (hθε : θ + ε ≤ δ) (hh0 : 0 ≤ h) (hhΛ : h * R.bound F m ≤ θ) {H : Set T} {n : ℕ}
    (hH : (P : Measure T) (sz ⁻¹' {n} ∩ H) ≤ ENNReal.ofReal h * (P : Measure T) (sz ⁻¹' {n}))
    (hn : ∀ τ, sz τ = n → τ ∉ H →
      ENNReal.ofReal (2 * (F.drawCount + m) / ε) * (P : Measure T) {τ} ≤
        (P : Measure T) (sz ⁻¹' {n}))
    {τ₀ : T} (hτ₀ : sz τ₀ = n) (hP₀ : (P : Measure T) {τ₀} ≠ 0) :
    (Ramp.leastStrength P sz (truncationLevel C P sz R δ η F m) R F m δ).toReal ≤
      ((2 * δ / ε + 2) * -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η|) / δ ∧
    ∀ τ, (stageLawStep C P sz R δ η F m : Measure T) {τ} ≤
      ENNReal.ofReal (Real.exp ((2 * δ / ε + 2) * -Real.log ((P : Measure T) {τ₀}).toReal + 1 +
        |Real.log η|)) * (P : Measure T) {τ} := by
  have := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hΛ0 : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m
  have hK : 2 ≤ 2 * δ / ε + 2 := by
    have : 0 ≤ 2 * δ / ε := by positivity
    linarith
  have hθ0 : 0 ≤ θ := (mul_nonneg hh0 hΛ0).trans hhΛ
  refine stageLawStep_bounds_of_staleness_le C P sz R hF hm hδ hhist hq (s := δ - ε / 2)
    (by linarith) (by linarith) hK ?_ (fun hnJ Q => ?_) hτ₀ hP₀
  · have : (2 * δ / ε + 2) * (δ - (δ - ε / 2)) = δ + ε := by
      field_simp
      ring
    linarith
  set J := truncationLevel C P sz R δ η F m with hJdef
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c : ℕ∞ := (n : ℕ∞) with hc
  set D : ℝ := (F.drawCount : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hpre : truncatedSize sz J ⁻¹' {c} = sz ⁻¹' {n} :=
    Ramp.preimage_truncatedSize_singleton_of_lt sz hnJ
  set X : ℝ := 2 * (D + m) / ε with hX
  have hXpos : 0 < X := by positivity
  have hspread := Ramp.mul_staleness_le_of_heavySpread (P := (P : Measure T))
    (cls := truncatedSize sz J) (R := R) (m := m) hF (Q : Measure T) c H
    (h := ENNReal.ofReal h) (X := ENNReal.ofReal X) (by rw [hpre]; exact hH)
    (fun τ hτ hτH => by
      have hτ' : sz τ = n := by
        have : τ ∈ truncatedSize sz J ⁻¹' {c} := hτ
        rw [hpre] at this
        exact this
      rw [hpre]
      exact hn τ hτ' hτH)
  set ςc : ℝ :=
    (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m c).toReal with hςc
  have hςtop : Ramp.staleness (P : Measure T) (truncatedSize sz J) R F Q m c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Ramp.staleness_le_bound (P : Measure T) _ R hF (Q : Measure T) m c)
  have hςc : X * ςc ≤ X * (h * R.bound F m) + (D + (m - 1 : ℕ)) := by
    have hr : ENNReal.ofReal X * (ENNReal.ofReal h * ENNReal.ofReal (R.bound F m)) +
        ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.natCast_ne_top _⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have h' := ENNReal.toReal_mono hr hspread
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hXpos.le, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.natCast_ne_top _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hXpos.le, ENNReal.toReal_ofReal hh0,
      ENNReal.toReal_ofReal hΛ0, ENNReal.toReal_natCast] at h'
    rw [hD]
    exact_mod_cast h'
  have hςδ : ςc ≤ δ - ε / 2 := by
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_sub hm]
      linarith
    have h1 : X * ςc ≤ X * θ + (D + m) := by
      have := mul_le_mul_of_nonneg_left hhΛ hXpos.le
      linarith
    have hDm : 0 < D + m := by positivity
    have hXe : X * (ε / 2) = D + m := by
      rw [hX]
      field_simp
    have h2 : X * ςc ≤ X * (θ + ε / 2) := by
      have : X * (θ + ε / 2) = X * θ + (D + m) := by rw [mul_add, hXe]
      linarith
    have h3 : ςc ≤ θ + ε / 2 := le_of_mul_le_mul_left h2 hXpos
    linarith
  exact hςδ

/-- **The bound of a stage at a ratio cap, read at the count, at a base spread outside a heavy
set.** At any ratio cap `C`, against a base charging every outcome with unbounded sizes of positive
mass, at `δ, η > 0`, at a repeat measure whose gradient bound is at most `Λ` at every history and
stage, with a heavy set `H` and a share `h ≥ 0` such that `h·Λ < δ`: under the heavy-spread
hypothesis (for every `X ≥ 1` an occurring size `n ≤ a ln X + b` whose outcomes in `H` carry at
most the share `h` of its mass and whose other outcomes each carry at most `1/X` of it) and the
point floor (`ln(1/P(τ)) ≤ c·sz τ + c'`, `c ≥ 0`), at stage `j` of the sweep at `C` on a clock with
slack: the least strength at the frontier is finite and at most `(A₁ ln N (j + 1) + B₁)/δ`, and
the stage law has density at most `e^{A₁ ln N (j + 1) + B₁}` against the base, with
`ε = min(δ − hΛ, 1)`, `K = 2δ/ε + 2`, `A₁ = Kca` and
`B₁ = K(c(a(ln 2 − ln ε) + b) + c') + 1 + |ln η|`. -/
theorem stageLaws_bounds_of_heavySpread (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {h Λ : ℝ} (hh0 : 0 ≤ h)
    (hΛ : ∀ {ι : Type} (F : DrawFamily T ι) (m : ℕ), R.bound F m ≤ Λ) (hhΛ : h * Λ < δ)
    {H : Set T} {a b c c' : ℝ} (hc : 0 ≤ c)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (P : Measure T) (sz ⁻¹' {n} ∩ H) ≤ ENNReal.ofReal h * (P : Measure T) (sz ⁻¹' {n}) ∧
      (∀ τ, sz τ = n → τ ∉ H →
        ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ + c')
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    (Ramp.leastStrength P sz
        (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) δ).toReal ≤
      ((2 * δ / min (δ - h * Λ) 1 + 2) * c * a * Real.log (N (j + 1)) +
        ((2 * δ / min (δ - h * Λ) 1 + 2) *
          (c * (a * (Real.log 2 - Real.log (min (δ - h * Λ) 1)) + b) + c') + 1 +
          |Real.log η|)) / δ ∧
    Ramp.leastStrength P sz
        (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) δ ≠ ⊤ ∧
    ∀ τ, (stageLaws C P sz R δ η N j : Measure T) {τ} ≤
      ENNReal.ofReal (Real.exp ((2 * δ / min (δ - h * Λ) 1 + 2) * c * a * Real.log (N (j + 1)) +
        ((2 * δ / min (δ - h * Λ) 1 + 2) *
          (c * (a * (Real.log 2 - Real.log (min (δ - h * Λ) 1)) + b) + c') + 1 +
          |Real.log η|))) * (P : Measure T) {τ} := by
  set ε : ℝ := min (δ - h * Λ) 1 with hεdef
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hθε : h * Λ + ε ≤ δ := by have := min_le_left (δ - h * Λ) 1; linarith
  set K : ℝ := 2 * δ / ε + 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set law := stageLaws C P sz R δ η N with hlawdef
  set F := earlierStages N law j with hFdef
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have hhist : R.total F ≤ δ * F.drawCount :=
    Ramp.total_earlierStages_le_of_runReading_le hN R law j fun i _ =>
      stageLaws_runReading_le C P hP sz hunb R hN hδ hη i
  have hcast : (F.drawCount : ℝ) + m = N (j + 1) := by
    exact_mod_cast (add_comm _ _).trans (stageDrawCount_add_drawCount_earlierStages N law j)
  have hq := stageLaws_exists_isQualifyingLevel C P hP sz hunb R hN hδ hη j
  set Nt : ℝ := (N (j + 1) : ℝ) with hNt
  have hN1 : (1 : ℝ) ≤ Nt := by rw [hNt]; exact_mod_cast hN.one_le (j + 1)
  set X : ℝ := 2 * Nt / ε with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hε]
    linarith
  obtain ⟨n, ⟨τ₀, hτ₀⟩, hH, hn, hnX⟩ := hsp X hX1
  have hn' : ∀ τ, sz τ = n → τ ∉ H →
      ENNReal.ofReal (2 * (F.drawCount + m) / ε) * (P : Measure T) {τ} ≤
        (P : Measure T) (sz ⁻¹' {n}) := fun τ hτ hτH => by
    rw [hcast]
    exact hn τ hτ hτH
  have hhb : h * R.bound F m ≤ h * Λ := mul_le_mul_of_nonneg_left (hΛ F m) hh0
  obtain ⟨hstr, hden⟩ := stageLawStep_bounds_of_heavySpread C P sz R hF hm hδ hhist hq hε
    hθε hh0 hhb hH hn' hτ₀ (hP τ₀)
  have hlogX : Real.log X = Real.log 2 + Real.log Nt - Real.log ε := by
    rw [hX, Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) (by positivity)]
  have hBle : K * -Real.log ((P : Measure T) {τ₀}).toReal + 1 + |Real.log η| ≤
      K * c * a * Real.log Nt +
        (K * (c * (a * (Real.log 2 - Real.log ε) + b) + c') + 1 + |Real.log η|) := by
    have h1 := hfl τ₀
    rw [hτ₀] at h1
    have h2 : c * (n : ℝ) ≤ c * (a * Real.log X + b) := mul_le_mul_of_nonneg_left hnX hc
    rw [hlogX] at h2
    have h3 : K * -Real.log ((P : Measure T) {τ₀}).toReal ≤ K * (c * (a * (Real.log 2 +
        Real.log Nt - Real.log ε) + b) + c') :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    nlinarith
  have hlaw : law j = stageLawStep C P sz R δ η F m := stageLaws_eq C P sz R δ η N j
  refine ⟨hstr.trans (div_le_div_of_nonneg_right hBle hδ.le), (truncationLevel_spec C P sz R δ η F m
    hq).1.2.2.1, fun τ => ?_⟩
  rw [hlaw]
  refine (hden τ).trans ?_
  gcongr

/-- **The strength, the relative entropy and the expected size of every stage law are
logarithmic in the count, at a base spread outside a heavy set, at every ratio cap.** At any ratio
cap `C`, against a base charging every outcome with unbounded sizes of positive mass, at
`δ, η > 0`, at a repeat measure whose gradient bound is at most `Λ` at every history and stage,
with a heavy set `H` and a share `h ≥ 0` such that `h·Λ < δ`: under the heavy-spread hypothesis
(for every `X ≥ 1` an occurring size `n ≤ a ln X + b`, `a ≥ 0`, whose outcomes in `H` carry at
most the share `h` of its mass and whose other outcomes each carry at most `1/X` of it), the point
floor `ln(1/P(τ)) ≤ c·sz τ + c'` (`c ≥ 0`) and an exponential moment `∫ e^{t·sz} dP ≤ M`
(`t > 0`), there are constants `A`, `B`, chosen before the clock, such that on every clock with
slack, at every stage `j` of the sweep at `C`, the least strength at the frontier, the relative
entropy of the stage law from the base and its expected size are at most `A ln N (j + 1) + B`. -/
theorem stageLaws_log_bounds_of_heavySpread (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {h Λ : ℝ} (hh0 : 0 ≤ h)
    (hΛ : ∀ {ι : Type} (F : DrawFamily T ι) (m : ℕ), R.bound F m ≤ Λ) (hhΛ : h * Λ < δ)
    {H : Set T} {a b c c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (P : Measure T) (sz ⁻¹' {n} ∩ H) ≤ ENNReal.ofReal h * (P : Measure T) (sz ⁻¹' {n}) ∧
      (∀ τ, sz τ = n → τ ∉ H →
        ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ + c')
    {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M) :
    ∃ A B : ℝ, ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
      Ramp.leastStrength P sz
          (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j)) R (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) ∧
      InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T) (P : Measure T)
          ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) ∧
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(stageLaws C P sz R δ η N j : Measure T) ≤
        ENNReal.ofReal (A * Real.log (N (j + 1)) + B) := by
  have hM0 : 0 ≤ M := InformationTheory.nonneg_of_lintegral_exp_size_le _ sz ht hM
  set ε : ℝ := min (δ - h * Λ) 1 with hεdef
  have hε : 0 < ε := lt_min (by linarith) one_pos
  set K : ℝ := 2 * δ / ε + 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set A₁ : ℝ := K * c * a with hA₁
  set K₀ : ℝ := K * (c * (a * (Real.log 2 - Real.log ε) + b) + c') + 1 + |Real.log η| with hK₀
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨A₁ / δ + A₁ + 2 * A₁ / t, |K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t,
    fun N σ hN j => ?_⟩
  obtain ⟨hstr, hfin, hden⟩ :=
    stageLaws_bounds_of_heavySpread C P hP sz hunb R hδ hη hh0 hΛ hhΛ hc hsp hfl hN j
  set Lg : ℝ := Real.log (N (j + 1)) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by exact_mod_cast hN.one_le (j + 1))
  set Bs : ℝ := A₁ * Lg + K₀ with hBs
  have hBs0 : 0 ≤ Bs := by
    have h1 := (ENNReal.toReal_nonneg : 0 ≤ (Ramp.leastStrength P sz
      (truncationLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j)) R
      (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) δ).toReal)
    have h2 := h1.trans hstr
    rw [hBs]
    exact (div_nonneg_iff.1 h2).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hδ)
  have hK := le_abs_self K₀
  have hAL : 0 ≤ A₁ * Lg := mul_nonneg hA₁0 hLg0
  have hAL1 : 0 ≤ A₁ / δ * Lg := by positivity
  have hAL2 : 0 ≤ 2 * A₁ / t * Lg := by positivity
  have hB1 : 0 ≤ |K₀| / δ := by positivity
  have hB2 : 0 ≤ 2 * |K₀| / t := by positivity
  have hB3 : 0 ≤ 2 * M / t := by positivity
  have hfinal : (A₁ / δ + A₁ + 2 * A₁ / t) * Lg + (|K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t) =
      A₁ / δ * Lg + A₁ * Lg + 2 * A₁ / t * Lg + (|K₀| / δ + |K₀| + 2 * |K₀| / t + 2 * M / t) := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (hstr.trans ?_)
    have h1 : Bs / δ = A₁ / δ * Lg + K₀ / δ := by rw [hBs]; ring
    have h2 : K₀ / δ ≤ |K₀| / δ := div_le_div_of_nonneg_right hK hδ.le
    rw [hfinal, h1]
    linarith
  · refine (InformationTheory.discreteRelEntropy_le_of_le_mul_exp (P : Measure T) _ hden).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hfinal]
    linarith
  · refine (InformationTheory.lintegral_size_le_of_le_mul_exp (P : Measure T)
      (stageLaws C P sz R δ η N j : Measure T) sz ht hBs0 hM0 hden hM).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 2 * Bs / t = 2 * A₁ / t * Lg + 2 * K₀ / t := by rw [hBs]; ring
    have h2 : 2 * K₀ / t ≤ 2 * |K₀| / t := by gcongr
    rw [hfinal, h1]
    linarith

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Logarithmic strength, relative entropy and expected size at a base spread outside a heavy
set of derivations, at every ratio cap.** At proper, strictly positive, subcritical rows of a
productive grammar with a cyclic component reachable from `s`, at every ratio cap `C`,
`δ, η > 0`, and a repeat measure `R` whose gradient bound is at most `Λ` at every history and
stage: if a set `H` of derivations and a share `h ≥ 0` with `h·Λ < δ` are such that for every
`X ≥ 1` some size `n ≤ a ln X + b` of positive mass has its derivations in `H` carrying at most
the share `h` of it and each other derivation at most `1/X` of it, there is `C₀ > 0`, chosen
before the clock, such that on every slack clock, for all large `n`, every stage law of the sweep
at `C` used by the draws below `n` has least strength at its frontier, relative entropy from the
base and expected size at most `C₀ ln n`. -/
theorem ratioCap_sweep_log_upper_of_heavySpread (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    {H : Set (G.Derivation s)} {h : ℝ} (hh0 : 0 ≤ h)
    (hsp : ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n} ∩ H) ≤
        ENNReal.ofReal h *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ H → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hhΛ : h * Λ < δ) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) := by
  obtain ⟨hP, hunb, ⟨c, hc, hfl⟩, t, M, ht, -, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨a, b, ha, hsp⟩ := hsp
  have hsp' : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, DerivationLaw.nodeCount τ = n) ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n} ∩ H) ≤
        ENNReal.ofReal h *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ H → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b := fun X hX => by
    obtain ⟨n, hn0, hH, hspr, hle⟩ := hsp X hX
    refine ⟨n, ?_, hH, hspr, hle⟩
    by_contra hne
    have hemp : DerivationLaw.nodeCount ⁻¹' {n} = (∅ : Set (G.Derivation s)) :=
      Set.eq_empty_of_forall_notMem fun τ hτ => not_exists.1 hne τ hτ
    exact hn0 (by rw [hemp, measure_empty])
  obtain ⟨A, B, hAB⟩ := CappedRamp.stageLaws_log_bounds_of_heavySpread C Pm hP
    DerivationLaw.nodeCount hunb R hδ hη hh0 hΛ hhΛ ha hc hsp' hfl ht hM
  refine ⟨2 * |A| + |B| + 1, by positivity, fun N σ hN => ?_⟩
  filter_upwards [eventually_affine_log_checkpoint_le hN A B] with n hn i hi
  obtain ⟨h1, h2, h3⟩ := hAB N σ hN (stageOf N i)
  have key := ENNReal.ofReal_le_ofReal (hn i hi)
  exact ⟨h1.trans key, h2.trans key, h3.trans key⟩

end Skeleton

end PricedGrammars

end HeavySpreadBounds

section FrontierBounds

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {κ : Type u}

/-- **The stage gap under a cap of at most `e^K`.** At a ratio cap `C`, a stage of `m` draws, a
level `J` and a strength `λ`: if the cap is at most `e^K`, `λ ≤ Λ₀` and `0 ≤ σ ≤ ε`, then the
stage gap at `σ` is at most `2Λ₀ε + Λ₀·(m/2)e^{2K}·(e^{2Λ₀ε} − 1)²`. -/
private theorem stageGap_le_of_cap_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) {lam : ℝ≥0} {J : ℕ}
    {K Λ₀ σ ε : ℝ} (hκ : C.cap P sz R F m lam J ≤ ENNReal.ofReal (Real.exp K))
    (hlam : (lam : ℝ) ≤ Λ₀) (hσ0 : 0 ≤ σ) (hσε : σ ≤ ε) :
    stageGap C P sz R F m lam J σ ≤
      2 * Λ₀ * ε + Λ₀ * ((m : ℝ) / 2 * Real.exp (2 * K)) *
        (Real.exp (2 * Λ₀ * ε) - 1) ^ 2 := by
  have hlam0 : (0 : ℝ) ≤ lam := lam.coe_nonneg
  have hΛ₀ : 0 ≤ Λ₀ := hlam0.trans hlam
  have hc : gapConstant C P sz R F m lam J ≤ (m : ℝ) / 2 * Real.exp (2 * K) := by
    have hκr : (C.cap P sz R F m lam J).toReal ≤ Real.exp K := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hκ
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hY : (∑' τ, (P : Measure T) {τ} ^ 2).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        simpa using Ramp.tsum_sq_le_one (P : Measure T))
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have hsq : (C.cap P sz R F m lam J).toReal ^ 2 ≤ Real.exp (2 * K) := by
      rw [show 2 * K = K + K by ring, Real.exp_add, sq]
      exact mul_le_mul hκr hκr ENNReal.toReal_nonneg (Real.exp_pos _).le
    rw [gapConstant]
    calc ((m - 1 : ℕ) : ℝ) / 2 * (C.cap P sz R F m lam J).toReal ^ 2 *
          (∑' τ, (P : Measure T) {τ} ^ 2).toReal
        ≤ (m : ℝ) / 2 * Real.exp (2 * K) * 1 := by
          gcongr
      _ = _ := mul_one _
  rw [stageGap, Ramp.sharpGap]
  have he1 : 0 ≤ Real.exp (2 * lam * σ) - 1 := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * (lam : ℝ) * σ)]
  have h1 : 2 * (lam : ℝ) * σ ≤ 2 * Λ₀ * ε := by
    have := mul_le_mul hlam hσε hσ0 hΛ₀
    linarith
  have he2 : Real.exp (2 * lam * σ) - 1 ≤ Real.exp (2 * Λ₀ * ε) - 1 := by
    linarith [Real.exp_le_exp.2 h1]
  have hmin : min (2 * R.bound F m * (Real.exp (2 * lam * σ) - 1))
      (gapConstant C P sz R F m lam J * (Real.exp (2 * lam * σ) - 1) ^ 2) ≤
      (m : ℝ) / 2 * Real.exp (2 * K) * (Real.exp (2 * Λ₀ * ε) - 1) ^ 2 :=
    (min_le_right _ _).trans (mul_le_mul hc (pow_le_pow_left₀ he1 he2 2) (by positivity)
      (by positivity))
  have h2 := (mul_le_mul_of_nonneg_left hmin hlam0).trans
    (mul_le_mul_of_nonneg_right hlam (by positivity))
  linarith

/-- **A level above a spread size qualifies at a ratio cap once the tail is small.** At any ratio
cap `C`, at a stage whose history consists of probability laws with run total `h ≤ δ·N_hist`,
with `m ≥ 1` draws (`N = N_hist + m`), at `δ > 0`: let the size `n` be spread at the count
(every outcome `τ` of size `n` has `(2N/δ)·P(τ) ≤ p_n`, `p_n > 0`) and `J > n`. Then the least
strength at `J` is finite and at most `λ₀ = 2 ln(1/p_n)/δ + 1`. If moreover every history law has
density at most `e^K` against the base, the cap at that strength is at most `e^K`, and, with
`ε = N·e^K·(1 − Σ_{k<J} p_k)`, the closed form `2λ₀ε + λ₀·(m/2)e^{2K}·(e^{2λ₀ε} − 1)²` is at most
`η`, then `J` qualifies at `C` and the frontier at `C` is at most `J`. The hypothesis on the cap
is not discharged here. -/
theorem truncationLevel_le_of_spread (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hδ : 0 < δ) (hh : R.total F ≤ δ * F.drawCount) {n : ℕ}
    (hpn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0)
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}))
    {J : ℕ} (hnJ : n < J) :
    (Ramp.leastStrength P sz J R F m δ).toReal ≤
        2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1 ∧
      Ramp.leastStrength P sz J R F m δ ≠ ⊤ ∧
      ∀ K : ℝ, (∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≤
          ENNReal.ofReal (Real.exp K)) →
        C.cap P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal J ≤
          ENNReal.ofReal (Real.exp K) →
        2 * (2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1) *
            ((F.drawCount + m) * Real.exp K *
              (1 - ∑ k ∈ Finset.range J, (P : Measure T) (sz ⁻¹' {k})).toReal) +
          (2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1) *
            ((m : ℝ) / 2 * Real.exp (2 * K)) *
            (Real.exp (2 * (2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1) *
              ((F.drawCount + m) * Real.exp K *
                (1 - ∑ k ∈ Finset.range J, (P : Measure T) (sz ⁻¹' {k})).toReal)) - 1) ^ 2 ≤ η →
        IsQualifyingLevel C P sz R δ η F m J ∧ truncationLevel C P sz R δ η F m ≤ J := by
  set D : ℝ := (F.drawCount : ℝ) with hD
  have hDm : 0 < D + m := by positivity
  set pn : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpndef
  set ℓ : ℝ := -Real.log pn with hℓ
  set Λ₀ : ℝ := 2 * ℓ / δ + 1 with hΛ₀
  obtain ⟨⟨Q, hQmem, hlt⟩, hlamr, hfin⟩ :=
    Ramp.leastStrength_le_of_spread P sz R hF hm hδ hh hpn hn hnJ
  refine ⟨hlamr, hfin, fun K hhist hκ hsmall => ?_⟩
  -- the qualification at the cap
  set lam : ℝ≥0 := (Ramp.leastStrength P sz J R F m δ).toNNReal with hlamdef
  have hlamv : (lam : ℝ) = (Ramp.leastStrength P sz J R F m δ).toReal :=
    ENNReal.coe_toNNReal_eq_toReal _
  have hlamΛ' : (lam : ℝ) ≤ Λ₀ := hlamv ▸ hlamr
  have hKt : ∀ k ∈ F.stages, Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J ≠ ⊤ :=
    fun k hk => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Ramp.tailDensityRatio_le_maxDensityRatio _ _ sz J).trans (hhist k hk))
  have htail : sharpTailBound C P sz R F m lam J ≠ ⊤ := sharpTailBound_ne_top C hKt
  set ε : ℝ := (D + m) * Real.exp K *
    (1 - ∑ k ∈ Finset.range J, (P : Measure T) (sz ⁻¹' {k})).toReal with hε
  have hε0 : 0 ≤ ε := by positivity
  set σ : ℝ := (sharpTailBound C P sz R F m lam J).toReal with hσ
  have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have hσε : σ ≤ ε := by
    have hK : sharpDensityBound C P sz R F m lam J ≤ ENNReal.ofReal (Real.exp K) :=
      max_le hκ (Finset.sup_le fun k hk =>
        (Ramp.tailDensityRatio_le_maxDensityRatio _ _ sz J).trans (hhist k hk))
    have hle : sharpTailBound C P sz R F m lam J ≤ ENNReal.ofReal (D + m) *
        ENNReal.ofReal (Real.exp K) *
          (1 - ∑ k ∈ Finset.range J, (P : Measure T) (sz ⁻¹' {k})) := by
      rw [sharpTailBound]
      gcongr
      · have h1 : 1 ≤ F.drawCount + m := by omega
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Nat.cast_sub h1]
        push_cast
        linarith
      · exact Ramp.collisionTail_rpow_le _ sz J
    have h := ENNReal.toReal_mono (by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
      exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hDm.le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    exact h
  have hgap : stageGap C P sz R F m lam J σ ≤ η :=
    (stageGap_le_of_cap_le C P sz R F m hκ hlamΛ' hσ0 hσε).trans hsmall
  have hqual : IsQualifyingLevel C P sz R δ η F m J :=
    ⟨by omega, ⟨Q, hQmem, hlt.le⟩, hfin, htail, hgap⟩
  refine ⟨hqual, ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact (truncationLevel_spec C P sz R δ η F m ⟨J, hqual⟩).2 J hlt' hqual

/-- **The size-bound cap at a spread size.** At `δ > 0`, let the history consist of probability
laws, the stage have `m ≥ 1` draws, `N = N_hist + m`, and let the size `n` be spread at the count:
every outcome of size `n` carries at most `δ/(2N)` of the size's base mass `p_n > 0`. At every level
`J > n` and every strength `λ`, the size-bound cap is at most the size bound `κ°_J(λ)`, and this is
at most `e^{ln(1/p_n) + λ(N − 1)/X}`, `X = 2N/δ`. If moreover `δ < 1` and the history's run total is
at most `δ·N_hist`, the least strength at `J` is finite and at most `2 ln(1/p_n)/δ + 1`, and the cap
at that strength is at most `e^{2 ln(1/p_n) + 1}`. The gradient bound of the repeat measure is not
read. -/
theorem size_cap_leastStrength_le_of_spread (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) {n : ℕ} (hpn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0)
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}))
    {J : ℕ} (hnJ : n < J) :
    (∀ lam : ℝ≥0, (RatioCap.size : RatioCap.{u} T).cap P sz R F m lam J ≤
          sizeRatioBound P sz R F m lam J ∧
        sizeRatioBound P sz R F m lam J ≤
          ENNReal.ofReal (Real.exp (-Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal +
            lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) / (2 * (F.drawCount + m) / δ))))) ∧
      (δ < 1 → R.total F ≤ δ * F.drawCount →
        Ramp.leastStrength P sz J R F m δ ≠ ⊤ ∧
        (Ramp.leastStrength P sz J R F m δ).toReal ≤
          2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1 ∧
        (RatioCap.size : RatioCap.{u} T).cap P sz R F m
            (Ramp.leastStrength P sz J R F m δ).toNNReal J ≤
          ENNReal.ofReal
            (Real.exp (2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal + 1))) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun lam => ⟨RatioCap.size_cap_le_sizeRatioBound P sz R F m lam J,
    sizeRatioBound_le_of_spread P sz R hF m lam hnJ hpn (by positivity) hn⟩, fun hδ1 hh => ?_⟩
  obtain ⟨-, hle, hne⟩ := Ramp.leastStrength_le_of_spread P sz R hF hm hδ hh hpn hn hnJ
  refine ⟨hne, hle, (sizeRatioBound_le_of_spread_count P sz R hF hm _ hδ hnJ hpn hn).2.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))⟩
  have h := mul_le_mul_of_nonneg_right hle hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  rw [ENNReal.coe_toNNReal_eq_toReal]
  linarith

/-- **The frontier of a stage at a cap below the size bound, at every repeat measure.** At a
ratio cap `C` whose value at the stage is at most the size bound `κ°_J(λ)` at every strength and
level, at a stage as in `truncationLevel_le_of_spread` (history of probability laws with run total
`h ≤ δ·N_hist`, `m ≥ 1` draws, `N = N_hist + m`, `δ ∈ (0, 1)`, `η > 0`, the size `n` spread at the
count), if every history law has density at most `e^H` against the base (`H ≥ 0`) and the base
has an exponential moment `∫ e^{t·sz} dP ≤ M` (`t > 0`), then the frontier at `C` is at most
`n + 1 + ⌈ln K_q / t⌉`, with `Λ = 2 ln(1/p_n)/δ + 1`, `K = H + 2 ln(1/p_n) + 1` and
`K_q = 16·Λ³·N²·e^{3K}·(M + 1)/min(1, η)` (written unexpanded in the statement). No hypothesis is
made on the repeat measure; the cap is bounded through `ln κ°_J(λ) ≤ ln(1/p_n) + λδ/2`. -/
theorem truncationLevel_le_of_spread_of_cap_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m)
    (hC : ∀ (lam : ℝ≥0) (J : ℕ),
      C.cap P sz R F m lam J ≤ sizeRatioBound P sz R F m lam J) {δ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hh : R.total F ≤ δ * F.drawCount) {n : ℕ}
    (hpn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0)
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}))
    {H : ℝ} (hH : 0 ≤ H)
    (hhist : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≤
      ENNReal.ofReal (Real.exp H))
    {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M) :
    truncationLevel C P sz R δ η F m ≤ n + 1 + ⌈Real.log
      (16 * ((2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1) ^ 3 *
        (F.drawCount + m) * Real.exp (2 * (H + 2 * -Real.log ((P : Measure T)
          (sz ⁻¹' {n})).toReal + 1))) * (F.drawCount + m) *
        Real.exp (H + 2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal + 1) *
        (M + 1) / min 1 η) / t⌉₊ := by
  have hM0 : 0 ≤ M := InformationTheory.nonneg_of_lintegral_exp_size_le _ sz ht hM
  set Nt : ℝ := (F.drawCount : ℝ) + m with hNt
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN1 : 1 ≤ Nt := by rw [hNt]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ F.drawCount)]
  have hmN : (m : ℝ) ≤ Nt := by rw [hNt]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ F.drawCount)]
  set pn : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpndef
  have hpn0 : 0 < pn := ENNReal.toReal_pos hpn (measure_ne_top _ _)
  have hpn1 : pn ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set ℓ : ℝ := -Real.log pn with hℓ
  have hℓ0 : 0 ≤ ℓ := neg_nonneg.2 (Real.log_nonpos hpn0.le hpn1)
  set Λs : ℝ := 2 * ℓ / δ + 1 with hΛs
  have hΛs1 : 1 ≤ Λs := by
    have : 0 ≤ 2 * ℓ / δ := by positivity
    linarith
  set K : ℝ := H + 2 * ℓ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  set e₀ : ℝ := min 1 η with he₀
  have he₀pos : 0 < e₀ := lt_min one_pos hη
  set v : ℝ := Λs ^ 3 * Nt * Real.exp (2 * K) with hv
  have hv0 : 0 < v := by positivity
  set Kq : ℝ := 16 * v * Nt * Real.exp K * (M + 1) / e₀ with hKq
  set Jst : ℕ := n + 1 + ⌈Real.log Kq / t⌉₊ with hJst
  have hnJ : n < Jst := by omega
  have htJ : Real.log Kq ≤ t * Jst := by
    have h1 : Real.log Kq / t ≤ (⌈Real.log Kq / t⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.log Kq / t⌉₊ : ℝ) ≤ Jst := by rw [hJst]; push_cast; linarith
    have := (div_le_iff₀ ht).1 (h1.trans h2)
    linarith
  obtain ⟨hlamJ, -, hqual⟩ := truncationLevel_le_of_spread C P sz R hF hm hδ hh hpn hn hnJ
  -- the cap through the size bound: `ln cap ≤ ℓ + λδ/2 ≤ 2ℓ + 1`
  have hκ : C.cap P sz R F m (Ramp.leastStrength P sz Jst R F m δ).toNNReal Jst ≤
      ENNReal.ofReal (Real.exp K) := by
    refine (hC _ Jst).trans ((sizeRatioBound_le_of_spread_count P sz R hF hm _ hδ hnJ hpn
      hn).1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have hl : ((Ramp.leastStrength P sz Jst R F m δ).toNNReal : ℝ) ≤ Λs := by
      rw [ENNReal.coe_toNNReal_eq_toReal]
      exact hlamJ
    have h1 : ((Ramp.leastStrength P sz Jst R F m δ).toNNReal : ℝ) * δ / 2 ≤
        Λs * δ / 2 := by
      have := mul_le_mul_of_nonneg_right hl hδ.le
      linarith
    have h2 : Λs * δ / 2 = ℓ + δ / 2 := by
      rw [hΛs]
      field_simp
    linarith
  have hhist' : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≤
      ENNReal.ofReal (Real.exp K) := fun k hk =>
    (hhist k hk).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  set ε : ℝ := Nt * Real.exp K *
    (1 - ∑ k ∈ Finset.range Jst, (P : Measure T) (sz ⁻¹' {k})).toReal with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεb : ε ≤ e₀ / (16 * v) := by
    have htail := InformationTheory.one_sub_sum_le_of_lintegral_exp (P : Measure T) sz ht.le hM Jst
    have htr : (1 - ∑ k ∈ Finset.range Jst, (P : Measure T) (sz ⁻¹' {k})).toReal ≤
        M * Real.exp (-(t * Jst)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans
      (Ramp.mul_tail_le_of_log_le hv0 (by linarith) hM0 he₀pos htJ)
  have hsmall : 2 * Λs * ε + Λs * ((m : ℝ) / 2 * Real.exp (2 * K)) *
      (Real.exp (2 * Λs * ε) - 1) ^ 2 ≤ η :=
    Ramp.closedForm_le_of_le hΛs1 hN1 hK0 hmN hε0 he₀pos (min_le_left _ _)
      (min_le_right _ _) hεb
  exact (hqual K hhist' hκ hsmall).2

/-! ### The frontier along the sweep -/

open StageClock in
/-- **The frontier is logarithmic in the count at every repeat measure, at a cap below the size
bound.** At a ratio cap `C` at most the size bound `κ°_J(λ)` at every history, strength and level,
against a base charging every outcome with unbounded sizes of positive mass, at `δ ∈ (0, 1)` and
`η > 0`, under the spread hypothesis (for every `X ≥ 1` an occurring size `n ≤ a ln X + b`, `a ≥ 0`,
whose outcomes each carry at most `1/X` of its mass), the point floor `ln(1/P(τ)) ≤ c·sz τ + c'`
(`c ≥ 0`) and an exponential moment `∫ e^{t·sz} dP ≤ M` (`t > 0`): there are constants `A`, `B`,
chosen before the clock, such that on every clock with slack the frontier of every stage `j` of the
sweep at `C` is at most `A ln N (j + 1) + B`. No hypothesis is made on the repeat measure, in
particular none on its gradient bound. -/
theorem stageLaws_truncationLevel_le_of_cap_le (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hC : ∀ {ι : Type} (F : DrawFamily T ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap P sz R F m lam J ≤ sizeRatioBound P sz R F m lam J) {δ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) {a b c c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, sz τ = n) ∧
      (∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ + c')
    {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M) :
    ∃ A B : ℝ, ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
      (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) : ℝ) ≤ A * Real.log (N (j + 1)) + B := by
  have hM0 : 0 ≤ M := InformationTheory.nonneg_of_lintegral_exp_size_le _ sz ht hM
  -- the constants
  set lX : ℝ := Real.log 2 - Real.log δ with hlX
  set A₁ : ℝ := 2 * c * a with hA₁
  set K₀ : ℝ := 2 * c * (a * lX + b) + 2 * c' + 1 + |Real.log η| with hK₀
  set uΛ : ℝ := 2 * (c * a) / δ with huΛ
  set vΛ : ℝ := 2 * (c * (a * lX + b) + c') / δ + 1 with hvΛ
  set uK : ℝ := A₁ + 2 * (c * a) with huK
  set vK : ℝ := |K₀| + 2 * (c * (a * lX + b) + c') + 1 with hvK
  set vL : ℝ := Real.log 16 + 3 * vΛ + 3 * vK + M + |Real.log (min 1 η)| with hvL
  refine ⟨a + (3 * uΛ + 2 + 3 * uK) / t, a * lX + b + 2 + vL / t, fun N σ hN j => ?_⟩
  have hA₁0 : 0 ≤ A₁ := by positivity
  -- the stage
  set law := stageLaws C P sz R δ η N with hlawdef
  set F := earlierStages N law j with hFdef
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have hh : R.total F ≤ δ * F.drawCount :=
    Ramp.total_earlierStages_le_of_runReading_le hN R law j fun i _ =>
      stageLaws_runReading_le C P hP sz hunb R hN hδ hη i
  have hcast : (F.drawCount : ℝ) + m = N (j + 1) := by
    exact_mod_cast (add_comm _ _).trans (stageDrawCount_add_drawCount_earlierStages N law j)
  set Nt : ℝ := (N (j + 1) : ℝ) with hNt
  have hN1 : (1 : ℝ) ≤ Nt := by rw [hNt]; exact_mod_cast hN.one_le (j + 1)
  set L : ℝ := Real.log Nt with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  obtain ⟨n, τ₀, hτ₀, hn, hnX⟩ := exists_spread_at_count P sz hsp (M := Nt) hδ (by linarith)
  have hn' : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}) := fun τ hτ => by
    rw [hcast]
    exact hn τ hτ
  have hnb : (n : ℝ) ≤ a * L + (a * lX + b) := by rw [hlX, hL]; linarith
  have hpn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0 := fun h0 =>
    hP τ₀ (measure_mono_null (Set.singleton_subset_iff.2 hτ₀) h0)
  set pn : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpndef
  have hP₀ : 0 < ((P : Measure T) {τ₀}).toReal := ENNReal.toReal_pos (hP τ₀) (measure_ne_top _ _)
  have hpP : ((P : Measure T) {τ₀}).toReal ≤ pn :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.singleton_subset_iff.2 hτ₀))
  have hℓ : -Real.log pn ≤ c * a * L + (c * (a * lX + b) + c') := by
    have h1 : -Real.log pn ≤ -Real.log ((P : Measure T) {τ₀}).toReal :=
      neg_le_neg (Real.log_le_log hP₀ hpP)
    have h2 := hfl τ₀
    rw [hτ₀] at h2
    have h3 : c * (n : ℝ) ≤ c * (a * L + (a * lX + b)) := mul_le_mul_of_nonneg_left hnb hc
    have h4 : c * (a * L + (a * lX + b)) = c * a * L + c * (a * lX + b) := by ring
    linarith
  set Λs : ℝ := 2 * -Real.log pn / δ + 1 with hΛs
  have hpn0 : 0 < pn := hP₀.trans_le hpP
  have hpn1 : pn ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hℓ0 : 0 ≤ -Real.log pn := neg_nonneg.2 (Real.log_nonpos hpn0.le hpn1)
  have hΛs1 : 1 ≤ Λs := by
    have : 0 ≤ 2 * -Real.log pn / δ := by positivity
    linarith
  have hΛsb : Λs ≤ uΛ * L + vΛ := by
    have h1 : 2 * -Real.log pn / δ ≤ 2 * (c * a * L + (c * (a * lX + b) + c')) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    have h2 : 2 * (c * a * L + (c * (a * lX + b) + c')) / δ =
        uΛ * L + (2 * (c * (a * lX + b) + c') / δ) := by rw [huΛ]; ring
    rw [hΛs, hvΛ]
    linarith
  -- the history's densities
  set Bj : ℝ := A₁ * L + K₀ with hBj
  have hhist : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≤
      ENNReal.ofReal (Real.exp (|Bj|)) := by
    intro k _
    have hk := (stageLaws_bounds_of_spread C P hP sz hunb R hδ hδ1 hη hc hsp hfl hN k).2.2
    refine RepeatPenalty.maxDensityRatio_le_of_le_mul fun τ => (hk τ).trans ?_
    gcongr
    have hNk : (N (k + 1) : ℝ) ≤ Nt := by
      rw [hNt]
      exact_mod_cast hN.strictMono.monotone (by omega : k.val + 1 ≤ j + 1)
    have hNk1 : (1 : ℝ) ≤ N (k + 1) := by exact_mod_cast hN.one_le (k + 1)
    have hlog := Real.log_le_log (by linarith) hNk
    have h1 := mul_le_mul_of_nonneg_left hlog hA₁0
    have h2 := le_abs_self Bj
    rw [hBj, hL] at h2
    linarith
  -- the stage's frontier
  have hJ := truncationLevel_le_of_spread_of_cap_le C P sz R hF hm (hC F m) hδ hδ1 hη hh hpn hn'
    (abs_nonneg Bj) hhist ht hM
  rw [hcast] at hJ
  set K : ℝ := |Bj| + 2 * -Real.log pn + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hKb : K ≤ uK * L + vK := by
    have h1 : |Bj| ≤ A₁ * L + |K₀| := by
      rw [hBj]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ A₁ * L)]
    have h5 : uK * L = A₁ * L + 2 * (c * a) * L := by rw [huK]; ring
    have h6 : K = |Bj| + 2 * -Real.log pn + 1 := hK
    linarith
  set Kq : ℝ := 16 * (Λs ^ 3 * Nt * Real.exp (2 * K)) * Nt * Real.exp K * (M + 1) / min 1 η
    with hKq
  have he₀pos : 0 < min 1 η := lt_min one_pos hη
  have hKq1 : 1 ≤ Kq := by
    rw [hKq, le_div_iff₀ he₀pos]
    have h1 : 1 ≤ Real.exp K := Real.one_le_exp hK0
    have h3 : 1 ≤ Λs ^ 3 := one_le_pow₀ hΛs1
    have h4 : 1 ≤ Real.exp (2 * K) := Real.one_le_exp (by positivity)
    calc 1 * min 1 η ≤ 1 := by linarith [min_le_left 1 η]
      _ ≤ 16 * (1 * 1 * 1) * 1 * 1 * 1 := by norm_num
      _ ≤ 16 * (Λs ^ 3 * Nt * Real.exp (2 * K)) * Nt * Real.exp K * (M + 1) := by
          gcongr; linarith
  have hlogKq : Real.log Kq ≤ (3 * uΛ + 2 + 3 * uK) * L + vL := by
    have h := Ramp.log_candidate_le (by linarith : 0 < Λs) (by linarith : 0 < Nt) hM0
      he₀pos (K := K)
    have h1 : 3 * Λs ≤ 3 * (uΛ * L + vΛ) := by linarith
    have h2 : 3 * K ≤ 3 * (uK * L + vK) := by linarith
    have h3 : (3 * uΛ + 2 + 3 * uK) * L + vL = 3 * (uΛ * L + vΛ) + 2 * L + 3 * (uK * L + vK) +
        (Real.log 16 + M + |Real.log (min 1 η)|) := by rw [hvL]; ring
    rw [h3]
    linarith
  have hlogKq0 : 0 ≤ Real.log Kq := Real.log_nonneg hKq1
  have hJr : (truncationLevel C P sz R δ η F m : ℝ) ≤ n + 2 + Real.log Kq / t := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hlogKq0 ht.le)
    have h2 : (truncationLevel C P sz R δ η F m : ℝ) ≤ n + 1 + ⌈Real.log Kq / t⌉₊ := by
      exact_mod_cast hJ
    linarith
  have hdiv : Real.log Kq / t ≤ ((3 * uΛ + 2 + 3 * uK) * L + vL) / t :=
    div_le_div_of_nonneg_right hlogKq ht.le
  calc (truncationLevel C P sz R δ η F m : ℝ) ≤ n + 2 + Real.log Kq / t := hJr
    _ ≤ a * L + (a * lX + b) + 2 + ((3 * uΛ + 2 + 3 * uK) * L + vL) / t := by linarith
    _ = (a + (3 * uΛ + 2 + 3 * uK) / t) * L + (a * lX + b + 2 + vL / t) := by
        field_simp
        ring

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A logarithmic frontier at a spread base, at every repeat measure, at a cap below the size
bound.** At proper, strictly positive, subcritical rows of a productive grammar with a cyclic
component reachable from `s`, whose derivation law `Pm` is spread (for some `a ≥ 0` and `b`, for
every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each derivation carrying at most `1/X`
of it), at a ratio cap `C` at most the size bound at every history, strength and level, at every
repeat measure `R`, at `δ ∈ (0, 1)` and `η > 0`: there is `C₀ > 0`, chosen before the clock, such
that on every slack clock, for all large `n`, the frontier of every stage of the sweep at `C` used
by the draws below `n` is at most `C₀ ln n`. -/
theorem ratioCap_sweep_frontier_of_spread (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hC : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm DerivationLaw.nodeCount R F m lam J ≤
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    (hsp : ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n := by
  obtain ⟨hP, hunb, ⟨c, hc, hfl⟩, t, M, ht, -, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨a, b, ha, hsp⟩ := hsp
  have hsp' : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, DerivationLaw.nodeCount τ = n) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b := fun X hX => by
    obtain ⟨n, hn0, hspr, hle⟩ := hsp X hX
    refine ⟨n, ?_, hspr, hle⟩
    by_contra hne
    have hemp : DerivationLaw.nodeCount ⁻¹' {n} = (∅ : Set (G.Derivation s)) :=
      Set.eq_empty_of_forall_notMem fun τ hτ => not_exists.1 hne τ hτ
    exact hn0 (by rw [hemp, measure_empty])
  obtain ⟨A, B, hAB⟩ := CappedRamp.stageLaws_truncationLevel_le_of_cap_le C Pm hP
    DerivationLaw.nodeCount hunb R hC hδ hδ1 hη ha hc hsp' hfl ht hM
  refine ⟨2 * |A| + |B| + 1, by positivity, fun N σ hN => ?_⟩
  filter_upwards [eventually_affine_log_checkpoint_le hN A B] with n hn i hi
  exact (hAB N σ hN (stageOf N i)).trans (hn i hi)

end Skeleton

end PricedGrammars

end FrontierBounds
