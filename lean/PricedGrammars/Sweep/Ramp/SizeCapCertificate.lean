/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The size bound on the ramp's inverse normaliser, and the certificate at any ratio cap

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats, and
the ramp at strength `λ` over the size family of the base `P` has size-class masses
`q_n = p_n·e^{−λ ς_n}/Z`, `ς_n` the staleness of the size `n`. A ratio cap
(`CappedRamp.RatioCap`) bounds the inverse normaliser `1/Z`. This module adds a second bound
read off one size at a time, the *size bound*
`κ°_J(λ) = min_{n<J, p_n>0} e^{λ(h_n + (m − 1)·π_n/p_n)}/p_n`, with `h_n` the history's staleness
of the size at mass zero and `π_n = S_n(2)/p_n` its collision rate: since `q_n ≤ 1`,
`1/Z ≤ e^{λ ς_n}/p_n`, and the curvature bound with `e^{−λ ς_n}/Z ≤ 1/p_n` gives
`ς_n ≤ h_n + (m − 1)·π_n/p_n`. The size-bound cap `min(κ^cap_J(λ), κ°_J(λ))` is a ratio cap; when
a size below the level of positive base mass is spread at the count it is at most
`e^{ln(1/p_n) + λδ/2}`, whatever the measure's gradient bound. The module then proves the
tail-staleness certificate at every ratio cap.

## Main definitions

* `CappedRamp.sizeRatioTerm` — `e^{λ(h_n + (m − 1)·π_n/p_n)}/p_n`, the ratio term of a size.
* `CappedRamp.sizeRatioBound` — the size bound `κ°_J(λ)`, `⊤` when no size below `J` has
  positive base mass.
* `CappedRamp.RatioCap.size` — the size-bound cap `min(κ^cap_J(λ), κ°_J(λ))` as a ratio cap.

## Main results

* `CappedRamp.ofReal_inv_le_sizeRatioTerm` — for a probability law with masses `P(τ)·e^{−λ ς_n}/Z`
  on a size `n` of positive base mass, with `Z > 0` and against a history of probability laws, `1/Z`
  is at most the ratio term of `n`.
* `CappedRamp.isGreatest_ratioSystem_pointMass` — the ratio term of a size below the level, of
  positive base mass, is the largest solution of the ratio system at the point mass there.
* `CappedRamp.ofReal_inv_le_sizeRatioBound_top`, `ofReal_inv_le_sizeRatioBound_trunc` —
  `1/Z ≤ κ°_J(λ)` for every normaliser `Z` of the untruncated ramp and of the ramp truncated at
  `J` (history of probability laws, a stage of at least one draw, a probability base on countable
  outcomes); `RatioCap.size_cap_le_sizeRatioBound` — the size-bound cap is at most
  `κ°_J(λ)`.
* `CappedRamp.mul_historyStaleness_le_of_spread`, `mul_sizeCollisionRate_le_of_spread` — at a size
  each of whose outcomes carries at most `1/X` of its base mass: `X·h_n ≤ N_hist`, the draws of a
  history of probability laws, and, at a probability base, `X·π_n ≤ p_n`.
* `CappedRamp.log_sizeRatioTerm_le_of_spread`, `sizeRatioBound_le_of_spread` — there, at positive
  base mass and against a history of probability laws, the ratio term has logarithm at most
  `ln(1/p_n) + λ(N − 1)/X`, `N − 1` the run's other draws, and `κ°_J(λ)` is at most its exponential
  for every `J > n`; `CappedRamp.sizeRatioBound_le_of_spread_count` — at `X = 2N/δ`, `δ > 0` (the
  size spread at the count), for a stage of at least one draw, `κ°_J(λ)` and the size-bound cap are
  at most `e^{ln(1/p_n) + λδ/2}`.
* `CappedRamp.exists_normalizer_le`, `exists_normalizer_truncatedProjection`,
  `truncatedProjection_top_le` — at every ratio cap `C`, for a history of probability laws and a
  stage of at least one draw: the untruncated and truncated ramps have normalisers with `1/Z` at
  most the cap, and the untruncated ramp's density is at most the cap.
* `CappedRamp.staleness_le_sharpDensityBound`, `iSup_staleness_le_sharpTailBound`,
  `sharpTailBound_le_crudeTailBound`, `tendsto_sharpTailBound` — at every ratio cap: for a history
  of probability laws and a stage of at least one draw, the union ceiling at or beyond the level
  (for a law of density at most the cap there) and `s_J ≤ ς^c_J(λ)`; `ς^c_J(λ)` is at most the crude
  bound; and `ς^c_J(λ) → 0` as `J → ∞` when every history law has a finite largest density ratio.
* `Skeleton.ratioCap_frontierCertificate` — the certificate assembled for derivations at a
  proper, strictly positive, subcritical base law, at the stage `j` of a slack clock with the
  earlier stages as history, every repeat measure, every ratio cap, `λ ≥ 0` and level `J`.

## Modeling decisions

* **The size bound is one size at a time.** At each size `n` of positive base mass the term is
  what the ratio system of `Ramp.rampRatioBound` gives when its conditioned size law is
  the point mass at `n` (`CappedRamp.isGreatest_ratioSystem_pointMass`); it reads only the
  base's strata at orders one and two and the history's staleness at mass zero, never the
  gradient bound `Λ`. Sizes of zero base mass are skipped (a junk-free `⊤`
  when none remains below `J`).
* **Values.** `sizeRatioTerm` is real, read through `toReal` of the history's staleness and
  the collision rate; both are finite for a history of probability laws, which every validity
  statement assumes. `sizeRatioBound` is an infimum in `[0, ∞]`.
* **The interface.** The size-bound cap is the minimum of the capped ratio bound
  `Ramp.rampRatioCap` and the size bound, so it is a ratio cap by the two validity
  proofs here and by `RatioCap.ramp`; no stage object is redefined (those of `SizeCapStages`
  read any cap).
* **Spread at the count.** The spread hypothesis is read as `X·P(τ) ≤ p_n` at every outcome of the
  size, in `[0, ∞]`; the count form uses `X = 2N/δ`, `N = F.drawCount + m`.
* **Laws named, not built.** The ramp is a minimiser named by its extremal property and every
  other law is an argument; nothing here forms a law by editing a probability.

## Scope

The bounds are one-sided: `κ°_J(λ)`, the caps and `ς^c_J(λ)` are upper bounds, never claimed
attained. The spread bounds need a spread size below the level, of positive base mass; whether
such a size exists is a property of the base, not proved here, and no bound on the least strength
or on the frontier is proved here. The limit `ς^c_J(λ) → 0` is proved under finite largest density
ratios of the history's laws, at fixed strength and stage, with no rate. That the truncation gap
bounds the loss of truncating is not proved here.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

size bound, ratio cap, inverse normaliser, spread size, frontier certificate, repeat measure
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {κ : Type u}

/-! ### The size bound -/

/-- **The ratio term of the size `n`** at the strength `λ` and a stage of `m` draws,
`e^{λ(h_n + (m − 1)·π_n/p_n)}/p_n`, `h_n` the history's staleness of the size at mass zero, `π_n`
its collision rate and `p_n` its base mass. JUNK VALUES: `0` where `p_n = 0`, and an infinite `h_n`
is read as `0`. -/
noncomputable def sizeRatioTerm (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (lam * ((Ramp.historyStaleness (P : Measure T) sz R F m n).toReal +
      ((m - 1 : ℕ) : ℝ) * (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal /
        ((P : Measure T) (sz ⁻¹' {n})).toReal)) /
    ((P : Measure T) (sz ⁻¹' {n})).toReal

/-- **The size bound** `κ°_J(λ) = min_{n<J, p_n>0} e^{λ(h_n + (m − 1)·π_n/p_n)}/p_n`, in `[0, ∞]`,
at the strength `λ` and a stage of `m` draws: the least ratio term (`sizeRatioTerm`) of a size
`n < J` of positive base mass `p_n`, with `h_n` the history's staleness of the size at mass zero and
`π_n` its collision rate; `⊤` when no size below `J` has positive base mass. -/
noncomputable def sizeRatioBound (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : n < J) (_ : (P : Measure T) (sz ⁻¹' {n}) ≠ 0),
    ENNReal.ofReal (sizeRatioTerm P sz R F m lam n)

/-- The size bound is at most the ratio term of every size below `J` of positive base mass. -/
lemma sizeRatioBound_le (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) {J n : ℕ}
    (hn : n < J) (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0) :
    sizeRatioBound P sz R F m lam J ≤ ENNReal.ofReal (sizeRatioTerm P sz R F m lam n) :=
  (iInf_le _ n).trans ((iInf_le _ hn).trans (iInf_le _ hp))

/-- **The ratio term of a size is the largest solution of the ratio system at the point mass
there.** The system of `Ramp.rampRatioBound`, whose supremum over `x` is the ramp's ratio bound,
reads a law on the sizes below `J`. At the point mass at a size `n < J` of positive base mass the
`x ≥ 1` that satisfy it have a largest element, the ratio term of `n`. -/
theorem isGreatest_ratioSystem_pointMass (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) {J n : ℕ}
    (hn : n < J) (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0) :
    IsGreatest {x : ℝ | 1 ≤ x ∧ ∃ s : ℕ → ℝ, (∀ k < J, 0 ≤ s k ∧
        s k ≤ (Ramp.historyStaleness (P : Measure T) sz R F m k).toReal +
          ((m - 1 : ℕ) : ℝ) * (Ramp.sizeCollisionRate (P : Measure T) sz k).toReal * x *
            Real.exp (-(lam * s k))) ∧
      Real.log x ≤ ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) *
          Real.log ((if k = n then 1 else 0 : ℝ) / ((P : Measure T) (sz ⁻¹' {k})).toReal) +
        lam * ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) * s k}
      (sizeRatioTerm P sz R F m lam n) := by
  set p : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpdef
  set h : ℝ := (Ramp.historyStaleness (P : Measure T) sz R F m n).toReal with hh
  set a : ℝ := ((m - 1 : ℕ) : ℝ) * (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal with ha
  have hp0 : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hterm : sizeRatioTerm P sz R F m lam n = Real.exp (lam * (h + a / p)) / p := rfl
  have hmem : n ∈ Finset.range J := Finset.mem_range.2 hn
  have hent : ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) *
      Real.log ((if k = n then 1 else 0 : ℝ) / ((P : Measure T) (sz ⁻¹' {k})).toReal) =
        -Real.log p := by
    rw [Finset.sum_eq_single n (fun k _ hk => by rw [if_neg hk, zero_mul])
      (fun hk => absurd hmem hk), if_pos rfl, one_mul, one_div, Real.log_inv]
  have hsum : ∀ s : ℕ → ℝ, ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) * s k = s n :=
    fun s => by
      rw [Finset.sum_eq_single n (fun k _ hk => by rw [if_neg hk, zero_mul])
        (fun hk => absurd hmem hk), if_pos rfl, one_mul]
  have hs0 : 0 ≤ h + a / p := by positivity
  refine ⟨⟨?_, fun k => if k = n then h + a / p else 0, fun k _ => ?_, ?_⟩, ?_⟩
  · rw [hterm, le_div_iff₀ hp0, one_mul]
    exact hp1.trans (Real.one_le_exp (mul_nonneg lam.coe_nonneg hs0))
  · by_cases hk : k = n
    · subst hk
      simp only [if_true]
      refine ⟨hs0, le_of_eq ?_⟩
      rw [hterm, Real.exp_neg, mul_assoc, div_mul_eq_mul_div,
        mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one_div]
    · simp only [if_neg hk]
      refine ⟨le_rfl, ?_⟩
      have : 0 ≤ sizeRatioTerm P sz R F m lam n := by rw [hterm]; positivity
      positivity
  · rw [hent, hsum, if_pos rfl, hterm, Real.log_div (Real.exp_pos _).ne' hp0.ne', Real.log_exp]
    linarith
  · rintro x ⟨hx1, s, hs, hlog⟩
    rw [hent, hsum] at hlog
    have hx0 : 0 < x := one_pos.trans_le hx1
    have hx : x ≤ Real.exp (lam * s n) / p := by
      rw [← Real.exp_log hx0, ← Real.exp_log hp0, ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith)
    have hxe : x * Real.exp (-(lam * s n)) ≤ 1 / p := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_div_mul_eq_div]
      exact hx
    have hsn : s n ≤ h + a / p := by
      refine (hs n hn).2.trans (add_le_add le_rfl ?_)
      rw [mul_assoc, div_eq_mul_one_div a p]
      exact mul_le_mul_of_nonneg_left hxe ha0
    rw [hterm]
    exact hx.trans (by gcongr)

/-! ### Validity at every normaliser -/

section Validity

variable [MeasurableSingletonClass T] [Countable T]

/-- **One size bounds the inverse normaliser.** For a probability law `Q` with mass
`P(τ)·e^{−λ ς_n}/Z` at each outcome of the size `n` (`ς_n` its staleness there, `λ` the strength),
with `Z > 0`, and a size of positive base mass `p_n`: `1/Z` is at most the ratio term
`e^{λ(h_n + (m − 1)·π_n/p_n)}/p_n` of the size, `m` the stage's draws, `h_n` the history's staleness
of the size at mass zero and `π_n` its collision rate. The class mass `p_n·e^{−λ ς_n}/Z` is at most
`1`, so `1/Z ≤ e^{λ ς_n}/p_n` and `e^{−λ ς_n}/Z ≤ 1/p_n`; the curvature bound then gives
`ς_n ≤ h_n + (m − 1)·π_n/p_n` (history of probability laws, a probability base on countable
outcomes). -/
theorem ofReal_inv_le_sizeRatioTerm (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) (lam : ℝ≥0) {n : ℕ}
    (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0) {Z : ℝ} (hZ : 0 < Z)
    (hpt : ∀ τ, sz τ = n → (Q {τ}).toReal = ((P : Measure T) {τ}).toReal *
      (Real.exp (-(lam * (Ramp.staleness (P : Measure T) sz R F Q m n).toReal)) / Z)) :
    ENNReal.ofReal Z⁻¹ ≤ ENNReal.ofReal (sizeRatioTerm P sz R F m lam n) := by
  set ς : ℝ := (Ramp.staleness (P : Measure T) sz R F Q m n).toReal with hς
  set p : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpdef
  set h : ℝ := (Ramp.historyStaleness (P : Measure T) sz R F m n).toReal with hh
  set π : ℝ := (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal with hπ
  set e : ℝ := Real.exp (-(lam * ς)) / Z with he
  have hp0 : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have he0 : 0 ≤ e := div_nonneg (Real.exp_pos _).le hZ.le
  have hlam : (0 : ℝ) ≤ lam := lam.coe_nonneg
  have hπ0 : 0 ≤ π := ENNReal.toReal_nonneg
  -- the class mass is at most one
  have hpe : p * e ≤ 1 := by
    have hQA : ENNReal.ofReal e * (P : Measure T) (sz ⁻¹' {n}) ≤ 1 := by
      rw [← Measure.tsum_indicator_apply_singleton (P : Measure T) _
        (Set.to_countable _).measurableSet, ← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_le_tsum fun τ => ?_).trans
        (ProbabilityTheory.Occupancy.tsum_measure_singleton Q).le
      by_cases hτ : τ ∈ sz ⁻¹' {n}
      · rw [Set.indicator_of_mem hτ, ← ENNReal.ofReal_toReal (measure_ne_top Q {τ}), hpt τ hτ,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
          mul_comm]
      · rw [Set.indicator_of_notMem hτ, mul_zero]
        exact zero_le
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hQA
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal he0, ENNReal.toReal_one, mul_comm] at h1
  have hep : e ≤ 1 / p := by
    rw [le_div_iff₀ hp0, mul_comm]
    exact hpe
  -- the staleness through the curvature bound
  have hςle : ς ≤ h + ((m - 1 : ℕ) : ℝ) * π / p := by
    refine (Ramp.toReal_staleness_le_of_singleton_eq (P : Measure T) sz R hF Q m n he0
      hpt).trans ?_
    have : ((m - 1 : ℕ) : ℝ) * π * e ≤ ((m - 1 : ℕ) : ℝ) * π * (1 / p) :=
      mul_le_mul_of_nonneg_left hep (mul_nonneg (Nat.cast_nonneg _) hπ0)
    rw [mul_one_div] at this
    linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have hZinv : Z⁻¹ = e * Real.exp (lam * ς) := by
    rw [he, div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div]
  rw [hZinv, sizeRatioTerm, ← hh, ← hπ, ← hpdef]
  calc e * Real.exp (lam * ς) ≤ 1 / p * Real.exp (lam * (h + ((m - 1 : ℕ) : ℝ) * π / p)) :=
        mul_le_mul hep (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hςle hlam))
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp (lam * (h + ((m - 1 : ℕ) : ℝ) * π / p)) / p := by ring

/-- **The size bound bounds the inverse of every normaliser of the untruncated ramp**: if the ramp
`Q_λ` at the strength `λ` has size-class masses `p_n·e^{−λ ς_n}/Z` with `Z > 0`, `p_n` the base mass
of the size `n` and `ς_n` its staleness under the ramp, then `1/Z ≤ κ°_J(λ)` at every level `J`
(history of probability laws, a stage of at least one draw, a probability base on countable
outcomes). -/
theorem ofReal_inv_le_sizeRatioBound_top (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (hcls : ∀ n : ℕ, ((Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T)
        (sz ⁻¹' {n})).toReal =
      ((P : Measure T) (sz ⁻¹' {n})).toReal *
        Real.exp (-(lam * (Ramp.staleness (P : Measure T) sz R F
          (Ramp.truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) :
    ENNReal.ofReal Z⁻¹ ≤ sizeRatioBound P sz R F m lam J := by
  set Q := Ramp.truncatedProjection P sz ⊤ R F m lam with hQ
  obtain ⟨Z', -, -, hpt', hcls'⟩ :=
    (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).exists_factor hF hm
  have hcls'' : ∀ n : ℕ, ((Q : Measure T) (sz ⁻¹' {n})).toReal =
      ((P : Measure T) (sz ⁻¹' {n})).toReal * Real.exp (-(lam * (Ramp.staleness
        (P : Measure T) sz R F Q m n).toReal)) / Z' := fun n => by
    have := hcls' (n : ℕ∞)
    rwa [preimage_truncatedSize_top_singleton, Ramp.staleness_truncatedSize_top] at this
  have hZZ : Z = Z' := normalizer_eq_of_classMass _ sz _ hcls hcls''
  refine le_iInf₂ fun n _ => le_iInf fun hp => ?_
  refine ofReal_inv_le_sizeRatioTerm P sz R hF (Q : Measure T) m lam hp hZ fun τ hτ => ?_
  rw [hpt' τ, mul_div_assoc, truncatedSize_eq, min_top_right,
    Ramp.staleness_truncatedSize_top, hτ, hZZ]

/-- **The size bound bounds the inverse of every normaliser of the truncated ramp**: if the ramp
`Q_{λ,J}` at the strength `λ`, truncated at `J`, has class masses `p_c·e^{−λ ς_c}/Z` over the
truncated classes `c` with `Z > 0`, `p_c` the base mass of the class and `ς_c` its staleness under
the ramp, then `1/Z ≤ κ°_J(λ)` (history of probability laws, a stage of at least one draw, a
probability base on countable outcomes). -/
theorem ofReal_inv_le_sizeRatioBound_trunc (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (hcls : ∀ c : ℕ∞, ((Ramp.truncatedProjection P sz J R F m lam : Measure T)
        (truncatedSize sz J ⁻¹' {c})).toReal =
      ((P : Measure T) (truncatedSize sz J ⁻¹' {c})).toReal *
        Real.exp (-(lam * (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F
          (Ramp.truncatedProjection P sz J R F m lam) m c).toReal)) / Z) :
    ENNReal.ofReal Z⁻¹ ≤ sizeRatioBound P sz R F m lam J := by
  set Q := Ramp.truncatedProjection P sz J R F m lam with hQ
  obtain ⟨Z', -, -, hpt', hcls', -⟩ :=
    Ramp.exists_normalizer_truncatedProjection P sz R hF hm lam J
  have hZZ : Z = Z' := normalizer_eq_of_classMass _ (truncatedSize sz J) _ hcls hcls'
  refine le_iInf₂ fun n hn => le_iInf fun hp => ?_
  have hpre := Ramp.preimage_truncatedSize_singleton_of_lt sz hn
  have hst := Ramp.staleness_truncatedSize_of_lt (P : Measure T) sz R F (Q : Measure T) m
    hn
  refine ofReal_inv_le_sizeRatioTerm P sz R hF (Q : Measure T) m lam hp hZ fun τ hτ => ?_
  have hc : truncatedSize sz J τ = (n : ℕ∞) := by
    have : τ ∈ truncatedSize sz J ⁻¹' {(n : ℕ∞)} := by
      rw [hpre]
      exact hτ
    exact this
  rw [hpt' τ, mul_div_assoc, hc, hst, hZZ]

end Validity

/-! ### The size-bound cap -/

namespace RatioCap

/-- **The size-bound cap** `min(κ^cap_J(λ), κ°_J(λ)) = min(e^{λΛ}, κ_J(λ), κ°_J(λ))` as a ratio cap:
the smaller of the capped ratio bound (`Ramp.rampRatioCap`) and the size bound (`sizeRatioBound`) at
the strength `λ` and the level `J`, `Λ` the stage's gradient bound and `κ_J(λ)` the ramp's ratio
bound. -/
noncomputable def size : RatioCap.{u} T where
  cap := fun P sz R F m lam J =>
    min (Ramp.rampRatioCap P sz R F m lam J) (sizeRatioBound P sz R F m lam J)
  le_exp := fun P sz R F m lam J =>
    (min_le_left _ _).trans (Ramp.rampRatioCap_le P sz R F m lam J)
  valid_top := by
    intro _ _ κ P sz R F hF m hm lam J Z hZ hcls
    exact le_min ((ramp : RatioCap.{u} _).valid_top P sz R hF hm lam J hZ hcls)
      (ofReal_inv_le_sizeRatioBound_top P sz R hF hm lam J hZ hcls)
  valid_trunc := by
    intro _ _ κ P sz R F hF m hm lam J Z hZ hcls
    exact le_min ((ramp : RatioCap.{u} _).valid_trunc P sz R hF hm lam J hZ hcls)
      (ofReal_inv_le_sizeRatioBound_trunc P sz R hF hm lam J hZ hcls)

/-- The size-bound cap is at most the size bound `κ°_J(λ)`. -/
lemma size_cap_le_sizeRatioBound (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    (size : RatioCap.{u} T).cap P sz R F m lam J ≤ sizeRatioBound P sz R F m lam J :=
  min_le_right _ _

end RatioCap

/-! ### The size bound at a spread size -/

section Spread

variable [MeasurableSingletonClass T] [Countable T]

/-- **A spread size is fresh for the history**: if every outcome of the size `n` carries at most
`1/X` of the size's base mass (`X·P(τ) ≤ p_n`), the history's staleness of the size is at most
`N_hist/X`, `N_hist = F.drawCount` the history's draws: `X·h_n ≤ N_hist`. Each outcome's gradient
at mass zero is at most the expected number `Σ_k n_k μ_k(τ)` of the history's draws equal to it
(history of probability laws, a finite base on countable outcomes). -/
theorem mul_historyStaleness_le_of_spread (P : Measure T) [IsFiniteMeasure P] (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m n : ℕ) {X : ℝ≥0∞}
    (hX : ∀ τ, sz τ = n → X * P {τ} ≤ P (sz ⁻¹' {n})) :
    X * Ramp.historyStaleness P sz R F m n ≤ (F.drawCount : ℝ≥0∞) := by
  set s := sz ⁻¹' {n} with hs
  rw [Ramp.historyStaleness, Ramp.staleness, ← hs]
  simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
  set g : T → ℝ≥0∞ := fun τ => ENNReal.ofReal (R.grad F m τ 0) with hg
  rcases eq_or_ne (P s) 0 with h0 | h0
  · have hz : ∑' τ, s.indicator (fun τ => P {τ} * g τ) τ = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      by_cases hτ : τ ∈ s
      · rw [Set.indicator_of_mem hτ, nonpos_iff_eq_zero.1
          ((measure_mono (Set.singleton_subset_iff.2 hτ)).trans h0.le), zero_mul]
      · exact Set.indicator_of_notMem hτ _
    rw [hz, mul_zero, mul_zero]
    exact zero_le
  have hpt : ∀ τ, X * ((P s)⁻¹ * s.indicator (fun τ => P {τ} * g τ) τ) ≤ s.indicator g τ := by
    intro τ
    by_cases hτ : τ ∈ s
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      have h1 : (P s)⁻¹ * (X * P {τ}) ≤ 1 :=
        (by gcongr; exact hX τ hτ : (P s)⁻¹ * (X * P {τ}) ≤ (P s)⁻¹ * P s).trans_eq
          (ENNReal.inv_mul_cancel h0 (measure_ne_top _ _))
      calc X * ((P s)⁻¹ * (P {τ} * g τ)) = (P s)⁻¹ * (X * P {τ}) * g τ := by ring
        _ ≤ 1 * g τ := by gcongr
        _ = g τ := one_mul _
    · simp [Set.indicator_of_notMem hτ]
  -- the history's union bound at mass zero
  have hg_le : ∀ τ, g τ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} := fun τ => by
    have h := R.grad_le hF m τ le_rfl zero_le_one
    rw [mul_zero, add_zero] at h
    have hk : ∀ k ∈ F.stages, 0 ≤ (F.count k : ℝ) * (F.law k {τ}).toReal := fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg hk]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have := hF k hk'
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : ∑' τ, s.indicator g τ ≤ (F.drawCount : ℝ≥0∞) := by
    calc ∑' τ, s.indicator g τ ≤ ∑' τ, ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} :=
          ENNReal.tsum_le_tsum fun τ => (Set.indicator_le_self s g τ).trans (hg_le τ)
      _ = ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * ∑' τ, F.law k {τ} := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
      _ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hF k hk
          have h1 : ∑' τ, F.law k {τ} = 1 := by
            have := Measure.tsum_indicator_apply_singleton (F.law k) Set.univ MeasurableSet.univ
            simp only [Set.indicator_univ] at this
            rw [this, measure_univ]
          rw [h1, mul_one]
      _ = (F.drawCount : ℝ≥0∞) := by
          rw [DrawFamily.drawCount]
          push_cast
          rfl
  calc X * ((P s)⁻¹ * ∑' τ, s.indicator (fun τ => P {τ} * g τ) τ)
      = ∑' τ, X * ((P s)⁻¹ * s.indicator (fun τ => P {τ} * g τ) τ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ∑' τ, s.indicator g τ := ENNReal.tsum_le_tsum hpt
    _ ≤ _ := hsum

/-- **A spread size has a small collision rate**: if every outcome of the size `n` carries at most
`1/X` of the size's base mass, then `X·π_n ≤ p_n`, `π_n` the size's collision rate and `p_n` its
base mass (a probability base on countable outcomes). -/
theorem mul_sizeCollisionRate_le_of_spread (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (n : ℕ) {X : ℝ≥0∞} (hX : ∀ τ, sz τ = n → X * P {τ} ≤ P (sz ⁻¹' {n})) :
    X * Ramp.sizeCollisionRate P sz n ≤ P (sz ⁻¹' {n}) := by
  set s := sz ⁻¹' {n} with hs
  have hS : X * Ramp.sizeCollision P sz n ≤ P s * P s := by
    rw [Ramp.sizeCollision, ← hs, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum (g := fun τ => P s * s.indicator (fun τ => P {τ}) τ)
      fun τ => ?_).trans_eq ?_
    · by_cases hτ : τ ∈ s
      · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, sq, ← mul_assoc]
        gcongr
        exact hX τ hτ
      · simp [Set.indicator_of_notMem hτ]
    · rw [ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton P s
        MeasurableSet.of_discrete]
  rw [Ramp.sizeCollisionRate, ← hs]
  rcases eq_or_ne (P s) 0 with h0 | h0
  · have hS0 : Ramp.sizeCollision P sz n = 0 :=
      nonpos_iff_eq_zero.1 (h0 ▸ Ramp.sizeCollision_le P sz n)
    rw [hS0, h0, mul_zero, mul_zero]
  · calc X * ((P s)⁻¹ * Ramp.sizeCollision P sz n)
        = (P s)⁻¹ * (X * Ramp.sizeCollision P sz n) := by ring
      _ ≤ (P s)⁻¹ * (P s * P s) := by gcongr
      _ = P s := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-- **The ratio term of a spread size**: if every outcome of the size `n` (of positive base mass
`p_n`) carries at most `1/X` of the size's mass, `X > 0`, then the logarithm of its ratio term at
the strength `λ` is at most `ln(1/p_n) + λ(N − 1)/X`, `N − 1 = F.drawCount + (m − 1)` the run's
other draws (history of probability laws, a probability base on countable outcomes). -/
theorem log_sizeRatioTerm_le_of_spread (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (lam : ℝ≥0) {n : ℕ}
    (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0) {X : ℝ} (hX0 : 0 < X)
    (hX : ∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) :
    Real.log (sizeRatioTerm P sz R F m lam n) ≤
      -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal +
        lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) / X) := by
  set p : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpdef
  set h : ℝ := (Ramp.historyStaleness (P : Measure T) sz R F m n).toReal with hh
  set π : ℝ := (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal with hπ
  have hp0 : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hXh : X * h ≤ F.drawCount := by
    have hE := mul_historyStaleness_le_of_spread (P : Measure T) sz R hF m n hX
    have hne : Ramp.historyStaleness (P : Measure T) sz R F m n ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hX0).ne'] at hE
      exact ENNReal.natCast_ne_top _ (top_le_iff.1 hE)
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX0.le, ENNReal.toReal_natCast] at this
  have hXπ : X * π ≤ p := by
    have hE := mul_sizeCollisionRate_le_of_spread (P : Measure T) sz n hX
    have := ENNReal.toReal_mono (measure_ne_top _ _) hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX0.le] at this
  have hm0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : (lam : ℝ) * (h + ((m - 1 : ℕ) : ℝ) * π / p) ≤
      lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) / X) := by
    refine mul_le_mul_of_nonneg_left ?_ lam.coe_nonneg
    have h1 : h ≤ (F.drawCount : ℝ) / X := by
      rw [le_div_iff₀ hX0]
      linarith
    have h2 : ((m - 1 : ℕ) : ℝ) * π / p ≤ ((m - 1 : ℕ) : ℝ) / X := by
      rw [div_le_div_iff₀ hp0 hX0]
      have := mul_le_mul_of_nonneg_left hXπ hm0
      linarith
    rw [Nat.cast_add, add_div]
    linarith
  rw [sizeRatioTerm, ← hh, ← hπ, ← hpdef, Real.log_div (Real.exp_pos _).ne' hp0.ne',
    Real.log_exp]
  linarith

/-- **The size bound at a spread size below the level**: `κ°_J(λ) ≤ e^{ln(1/p_n) + λ(N − 1)/X}` when
the size `n < J` has positive base mass `p_n` and each of its outcomes carries at most `1/X` of it,
`X > 0`, with `λ` the strength and `N − 1 = F.drawCount + (m − 1)` the run's other draws (history of
probability laws, a probability base on countable outcomes). -/
theorem sizeRatioBound_le_of_spread (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (lam : ℝ≥0) {n J : ℕ}
    (hnJ : n < J) (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0) {X : ℝ} (hX0 : 0 < X)
    (hX : ∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤ (P : Measure T) (sz ⁻¹' {n})) :
    sizeRatioBound P sz R F m lam J ≤
      ENNReal.ofReal (Real.exp (-Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal +
        lam * (((F.drawCount + (m - 1) : ℕ) : ℝ) / X))) := by
  refine (sizeRatioBound_le P sz R F m lam hnJ hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < sizeRatioTerm P sz R F m lam n :=
    div_pos (Real.exp_pos _) (ENNReal.toReal_pos hp (measure_ne_top _ _))
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.2 (log_sizeRatioTerm_le_of_spread P sz R hF m lam hp hX0 hX)

/-- **The size bound at a size spread at the count**: when each outcome of the size `n < J` (of
positive base mass `p_n`) carries at most `δ/(2N)` of the size's mass, `N = F.drawCount + m`, then
at the strength `λ` both `κ°_J(λ)` and the size-bound cap are at most `e^{ln(1/p_n) + λδ/2}`. The
gradient bound of the repeat measure is not read (history of probability laws, a stage of at least
one draw, `δ > 0`, a probability base on countable outcomes). -/
theorem sizeRatioBound_le_of_spread_count (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) {n J : ℕ} (hnJ : n < J) (hp : (P : Measure T) (sz ⁻¹' {n}) ≠ 0)
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n})) :
    sizeRatioBound P sz R F m lam J ≤
      ENNReal.ofReal (Real.exp (-Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal + lam * δ / 2)) ∧
    (RatioCap.size : RatioCap.{u} T).cap P sz R F m lam J ≤
      ENNReal.ofReal (Real.exp (-Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal +
        lam * δ / 2)) := by
  set D : ℝ := (F.drawCount : ℝ) with hD
  have hDm : 0 < D + m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hX0 : 0 < 2 * (D + m) / δ := by positivity
  have hle : sizeRatioBound P sz R F m lam J ≤
      ENNReal.ofReal (Real.exp (-Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal +
        lam * δ / 2)) := by
    refine (sizeRatioBound_le_of_spread P sz R hF m lam hnJ hp hX0 hn).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hfrac : ((F.drawCount + (m - 1) : ℕ) : ℝ) / (2 * (D + m) / δ) ≤ δ / 2 := by
      rw [div_le_div_iff₀ hX0 (by norm_num : (0 : ℝ) < 2), Nat.cast_add, Nat.cast_sub hm,
        Nat.cast_one, ← hD]
      have h2 : δ * (2 * (D + m) / δ) = 2 * (D + m) := by field_simp
      rw [h2]
      linarith
    have := mul_le_mul_of_nonneg_left hfrac lam.coe_nonneg
    linarith
  exact ⟨hle, (RatioCap.size_cap_le_sizeRatioBound P sz R F m lam J).trans hle⟩

end Spread

/-! ### The certificate at a ratio cap -/

/-- **The staleness at or beyond the level at a ratio cap**: when the candidate's point masses are
at most `κ^cap·P(τ)` at the outcomes of positive base mass and size at least `J`, `κ^cap` the cap
`C` at the strength `λ`, the staleness of every size `n ≥ J` is at most `(N − 1)·κ^run_j(λ, J)·π_n`,
`N − 1 = F.drawCount + m − 1` the run's other draws, `κ^run_j(λ, J)` the run's ratio bound at `C`
and `π_n` the size's collision rate (a candidate and a history of probability laws, a stage of at
least one draw, a probability base on countable outcomes). -/
theorem staleness_le_sharpDensityBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0) {J : ℕ}
    (hQ : ∀ τ, J ≤ sz τ → (P : Measure T) {τ} ≠ 0 →
      Q {τ} ≤ C.cap P sz R F m lam J * (P : Measure T) {τ}) {n : ℕ} (hn : J ≤ n) :
    Ramp.staleness (P : Measure T) sz R F Q m n ≤
      ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) * sharpDensityBound C P sz R F m lam J *
        Ramp.sizeCollisionRate (P : Measure T) sz n := by
  refine Ramp.staleness_le_mul_sizeCollisionRate (P : Measure T) sz R hF Q hm
    (fun τ hJ h0 => (hQ τ hJ h0).trans ?_) (fun k hk τ hJ h0 => ?_) hn
  · gcongr
    exact le_max_left _ _
  · refine (Ramp.measure_singleton_le_tailDensityRatio_mul _ _ sz hJ h0
      (measure_ne_top _ _)).trans ?_
    gcongr
    exact (Finset.le_sup (f := fun k => Ramp.tailDensityRatio (F.law k)
      (P : Measure T) sz J) hk).trans (le_max_right _ _)

section Certificate

variable [MeasurableSingletonClass T] [Countable T]

/-- **The untruncated ramp's inverse normaliser is at most the cap**: the ramp `Q_λ` at the strength
`λ` has size-class masses `p_n·e^{−λ ς_n}/Z` with `Z > 0`, `p_n` the base mass of the size `n` and
`ς_n` its staleness under the ramp, point masses at most `Z⁻¹·P(τ)`, and `1/Z ≤ κ^cap` for the cap
`C`, at every level `J` (history of probability laws, a stage of at least one draw, a probability
base on countable outcomes). -/
theorem exists_normalizer_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧
      (∀ n : ℕ, ((Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T)
          (sz ⁻¹' {n})).toReal =
        ((P : Measure T) (sz ⁻¹' {n})).toReal *
          Real.exp (-(lam * (Ramp.staleness (P : Measure T) sz R F
            (Ramp.truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) ∧
      (∀ τ, (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
        ENNReal.ofReal Z⁻¹ * (P : Measure T) {τ}) ∧
      ENNReal.ofReal Z⁻¹ ≤ C.cap P sz R F m lam J := by
  obtain ⟨Z, hZl, -, hcls, hpt⟩ :=
    Ramp.truncatedProjection_top_exists_factor P sz R hF hm lam
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  exact ⟨Z, hZ0, hcls, hpt, C.valid_top P sz R hF hm lam J hZ0 hcls⟩

/-- **The truncated ramp's inverse normaliser is at most the cap**: the ramp `Q_{λ,J}` at the
strength `λ`, truncated at `J`, has point and class masses `P·e^{−λ ς}/Z` over the truncated classes
with `Z ∈ (0, 1]`, `ς` the staleness of the class under the ramp, and `1/Z ≤ κ^cap` for the cap `C`
(history of probability laws, a stage of at least one draw, a probability base on countable
outcomes). -/
theorem exists_normalizer_truncatedProjection (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧
      (∀ τ, ((Ramp.truncatedProjection P sz J R F m lam : Measure T) {τ}).toReal =
        ((P : Measure T) {τ}).toReal * Real.exp (-(lam * (Ramp.staleness (P : Measure T)
          (truncatedSize sz J) R F (Ramp.truncatedProjection P sz J R F m lam) m
            (truncatedSize sz J τ)).toReal)) / Z) ∧
      (∀ c, ((Ramp.truncatedProjection P sz J R F m lam : Measure T)
          (truncatedSize sz J ⁻¹' {c})).toReal =
        ((P : Measure T) (truncatedSize sz J ⁻¹' {c})).toReal * Real.exp (-(lam *
          (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F
            (Ramp.truncatedProjection P sz J R F m lam) m c).toReal)) / Z) ∧
      ENNReal.ofReal Z⁻¹ ≤ C.cap P sz R F m lam J := by
  obtain ⟨Z, hZ0, hZ1, hpt, hcls, -⟩ :=
    Ramp.exists_normalizer_truncatedProjection P sz R hF hm lam J
  exact ⟨Z, hZ0, hZ1, hpt, hcls, C.valid_trunc P sz R hF hm lam J hZ0 hcls⟩

/-- **The untruncated ramp's density is at most the cap**: `Q_λ(τ) ≤ κ^cap·P(τ)` for the ramp `Q_λ`
at the strength `λ` and every outcome, `κ^cap` the cap `C` at any level `J` (history of probability
laws, a stage of at least one draw, a probability base on countable outcomes). -/
theorem truncatedProjection_top_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) (τ : T) :
    (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
      C.cap P sz R F m lam J * (P : Measure T) {τ} := by
  obtain ⟨Z, -, -, hpt, hcap⟩ := exists_normalizer_le C P sz R hF hm lam J
  exact (hpt τ).trans (by gcongr)

/-- **The sharp certificate at a ratio cap bounds the tail staleness**:
`s_J = sup_{n ≥ J} ς_n(Q_λ) ≤ ς^c_J(λ)`, the certificate read at the cap `C`, with `ς_n(Q_λ)` the
staleness of the size `n` under the untruncated ramp `Q_λ` at the strength `λ` (history of
probability laws, a stage of at least one draw, a probability base on countable outcomes). -/
theorem iSup_staleness_le_sharpTailBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness (P : Measure T) sz R F
        (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) m n ≤
      sharpTailBound C P sz R F m lam J := by
  refine iSup₂_le fun n hn => (staleness_le_sharpDensityBound C P sz R hF _ hm lam
    (fun τ _ _ => truncatedProjection_top_le C P sz R hF hm lam J τ) hn).trans ?_
  rw [sharpTailBound]
  gcongr
  exact (Ramp.sizeCollisionRate_le_rpow _ sz n).trans
    (ENNReal.rpow_le_rpow (Ramp.sizeCollision_le_collisionTail _ sz hn) (by norm_num))

/-- **The sharp certificate at a ratio cap is at most the crude one** (a probability base on
countable outcomes). -/
theorem sharpTailBound_le_crudeTailBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0)
    (J : ℕ) :
    sharpTailBound C P sz R F m lam J ≤
      Ramp.crudeTailBound (P : Measure T) sz R F m lam J := by
  rw [sharpTailBound, Ramp.crudeTailBound]
  gcongr
  · exact sharpDensityBound_le C P sz R F m lam J
  · exact Ramp.collisionTail_rpow_le _ sz J

/-- **The sharp certificate at a ratio cap tends to zero as the level grows**, when every history
law has a finite largest density ratio against the base (a probability base on countable
outcomes). -/
theorem tendsto_sharpTailBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hK : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≠ ⊤) (m : ℕ) (lam : ℝ≥0) :
    Tendsto (fun J => sharpTailBound C P sz R F m lam J) atTop (𝓝 0) := by
  have hA : ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) *
      max (ENNReal.ofReal (Real.exp (lam * R.bound F m)))
        (F.stages.sup fun k => RepeatPenalty.maxDensityRatio (F.law k) P) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (max_ne_top ENNReal.ofReal_ne_top ?_)
    rw [← lt_top_iff_ne_top, Finset.sup_lt_iff bot_lt_top]
    exact fun k hk => lt_top_iff_ne_top.2 (hK k hk)
  have hcrude : Tendsto (fun J => Ramp.crudeTailBound (P : Measure T) sz R F m lam J)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      (Ramp.tendsto_one_sub_sum_measure_sizeClass (P : Measure T) sz) (Or.inr hA)
    rw [mul_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcrude (fun _ => zero_le)
    fun J => sharpTailBound_le_crudeTailBound C P sz R F m lam J

end Certificate

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The sharp frontier certificate over a repeat measure, at any ratio cap.** At a proper,
strictly positive, subcritical base law on the derivations from `s`, any repeat measure, any ratio
cap `C` (`κ^cap` below), the stage `j` of a slack clock with the earlier stages as history, any
strength `λ ≥ 0` and level `J`, with `Q_λ` the untruncated ramp and `s_J = sup_{n ≥ J} ς_n(Q_λ)` its
tail staleness:
* `ς_n ≤ (N − 1)·κ^run_j(λ, J)·π_n` for `n ≥ J`, `N = N (j + 1)`, `κ^run_j` the run's ratio bound
  read at `C`, and the collision rate `π_n` of a size is at most `S_n(2)^{1/2}`, `S_n(2)` the sum of
  the base's squared masses at the size;
* `Q_λ(τ) ≤ κ^cap·P(τ)`, and the ramp's size law is `p_n e^{−λ ς_n}/Z` with `1/Z ≤ κ^cap`;
* a law with size factor `f ≥ 0` of nonzero finite normaliser `Z_f` has density ratio at or beyond
  `J` equal to the largest `f_n/Z_f` over the attainable sizes `n ≥ J`;
* `s_J ≤ ς^c_J(λ) ≤` the crude bound, `ς^c_J` read at `C`, and `ς^c_J(λ) → 0` as `J → ∞` when every
  history law has a finite largest density ratio;
* the truncation gap `g_J(λ, ·)` at `C` is nondecreasing on `[0, ∞)`, so
  `g_J(λ, s_J) ≤ g_J(λ, ς^c_J(λ))` at a finite `ς^c_J(λ)`. -/
theorem ratioCap_frontierCertificate (s : V)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s)) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    {N : ℕ → ℕ} {σ : ℝ} (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ) (Qlam : ProbabilityMeasure (G.Derivation s))
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    (sJ : ℝ≥0∞)
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    (∀ n : ℕ, J ≤ n → Ramp.staleness (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount R hist (Qlam : Measure (G.Derivation s)) nj n ≤
      ((N (j + 1) - 1 : ℕ) : ℝ≥0∞) *
        CappedRamp.sharpDensityBound C Pm DerivationLaw.nodeCount R hist nj lam J *
        Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount n) ∧
    (∀ n : ℕ, Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount n ≤
      Ramp.sizeCollision (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount n ^ ((1 : ℝ) / 2)) ∧
    (∀ τ : G.Derivation s, (Qlam : Measure (G.Derivation s)) {τ} ≤
      C.cap Pm DerivationLaw.nodeCount R hist nj lam J *
        (Pm : Measure (G.Derivation s)) {τ}) ∧
    (∃ Z : ℝ, 0 < Z ∧
      (∀ n : ℕ, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 →
        ((Qlam : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})).toReal =
          ((Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})).toReal *
            Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
              DerivationLaw.nodeCount R hist (Qlam : Measure (G.Derivation s)) nj
                n).toReal)) / Z) ∧
      ENNReal.ofReal Z⁻¹ ≤ C.cap Pm DerivationLaw.nodeCount R hist nj lam J) ∧
    (∀ f : ℕ → ℝ≥0,
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f ≠
          0 →
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f ≠
          ⊤ →
      Ramp.tailDensityRatio
          (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f)
          (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount J =
        ⨆ n ∈ {n ∈ G.attainableSizes s | J ≤ n}, (f n : ℝ≥0∞) /
          ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount
              f) ∧
    sJ ≤ CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj lam J ∧
    CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj lam J ≤
      Ramp.crudeTailBound (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount R hist nj lam J ∧
    ((∀ i : Fin j,
        RepeatPenalty.maxDensityRatio (hist.law i) (Pm : Measure (G.Derivation s)) ≠ ⊤) →
      Tendsto (fun J' : ℕ => CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R
          hist nj lam J') atTop (𝓝 0)) ∧
    MonotoneOn (CappedRamp.stageGap C Pm DerivationLaw.nodeCount R hist nj lam J)
      (Set.Ici 0) ∧
    (CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj lam J ≠ ⊤ →
      CappedRamp.stageGap C Pm DerivationLaw.nodeCount R hist nj lam J sJ.toReal ≤
        CappedRamp.stageGap C Pm DerivationLaw.nodeCount R hist nj lam J
          (CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj lam
            J).toReal) := by
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  have hcount : hist.drawCount + nj = N (j + 1) := by
    subst hhist hnj
    rw [add_comm]
    exact StageClock.stageDrawCount_add_drawCount_earlierStages N law j
  have := nonempty_of_isProbabilityMeasure (Pm : Measure (G.Derivation s))
  have hΛ : 0 ≤ R.bound hist nj := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) nj
  subst hQlam
  have hQcap := CappedRamp.truncatedProjection_top_le C Pm DerivationLaw.nodeCount R hF
    hm lam J
  obtain ⟨Z, hZ, hcls, -, hcap⟩ := CappedRamp.exists_normalizer_le C Pm
    DerivationLaw.nodeCount R hF hm lam J
  have hsJle : sJ ≤ CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj
      lam J :=
    hsJ ▸ CappedRamp.iSup_staleness_le_sharpTailBound C Pm DerivationLaw.nodeCount R hF
      hm lam J
  refine ⟨fun n hn => ?_, fun n => Ramp.sizeCollisionRate_le_rpow _ _ n, hQcap,
    ⟨Z, hZ, fun n _ => hcls n, hcap⟩,
    fun f _ _ => G.tailDensityRatio_factorLaw_nodeCount hPp hPpos hPsub Pm hPm f J, hsJle,
    CappedRamp.sharpTailBound_le_crudeTailBound C Pm DerivationLaw.nodeCount R hist nj
      lam J,
    fun h => CappedRamp.tendsto_sharpTailBound C Pm DerivationLaw.nodeCount R
      (fun k _ => h k) nj lam,
    CappedRamp.monotoneOn_stageGap C Pm DerivationLaw.nodeCount R hist nj lam J hΛ,
    fun hne => ?_⟩
  · rw [← hcount]
    exact CappedRamp.staleness_le_sharpDensityBound C Pm DerivationLaw.nodeCount R hF _
      hm lam (fun τ _ _ => hQcap τ) hn
  · exact CappedRamp.monotoneOn_stageGap C Pm DerivationLaw.nodeCount R hist nj lam J hΛ
      (Set.mem_Ici.2 ENNReal.toReal_nonneg) (Set.mem_Ici.2 ENNReal.toReal_nonneg)
      (ENNReal.toReal_mono hne hsJle)

end Skeleton

open PricedGrammars.Occupancy in
/-- **The size bound from brackets.** If at every size `n < J` of positive base mass `p_n` the lower
bracket satisfies `0 < pl n ≤ p_n` and the upper brackets `hb n` and `πb n` dominate the history's
staleness `h_n` and the collision rate `π_n`, then, at the strength `λ` and a stage of `m` draws,
`κ°_J(λ) ≤ min_n e^{λ(hb n + (m − 1)·πb n/pl n)}/pl n` over those sizes. -/
theorem CappedRamp.sizeRatioBound_le_iInf_of_brackets {T : Type*} [MeasurableSpace T]
    {κ : Type*} (P : MeasureTheory.ProbabilityMeasure T) (sz : T → ℕ)
    (R : PricedGrammars.RepeatMeasure T)
    (F : PricedGrammars.Occupancy.DrawFamily T κ) (m : ℕ) (lam : NNReal) (J : ℕ)
    (pl hb πb : ℕ → ℝ)
    (h : ∀ n < J, ((↑P : MeasureTheory.Measure T) : Set T → ENNReal) (sz ⁻¹' {n}) ≠ (0 :
      ENNReal) → (0 : ℝ) < pl n ∧ pl n ≤ (((↑P : MeasureTheory.Measure T) : Set T → ENNReal) (sz
        ⁻¹' {n})).toReal ∧ (PricedGrammars.Ramp.historyStaleness (↑P :
          MeasureTheory.Measure T) sz R F m n).toReal ≤ hb n ∧
            (PricedGrammars.Ramp.sizeCollisionRate (↑P : MeasureTheory.Measure
              T) sz n).toReal ≤ πb n) :
    PricedGrammars.CappedRamp.sizeRatioBound P sz R F m lam J ≤ ⨅ n, ⨅ (_ : n <
      J), ⨅ (_
    : ((↑P : MeasureTheory.Measure T) : Set T → ENNReal) (sz ⁻¹' {n}) ≠ (0 : ENNReal)),
    ENNReal.ofReal (Real.exp ((↑lam : ℝ) * (hb n + (↑(m - (1 : ℕ)) : ℝ) * πb n / pl n)) / pl n) :=
    by
  refine le_iInf₂ fun n hn => le_iInf fun hp => ?_
  obtain ⟨hpl, hplp, hhb, hπb⟩ := h n hn hp
  refine (sizeRatioBound_le P sz R F m lam hn hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp0 : 0 < pl n := hpl
  have hpp : 0 < ((P : Measure T) (sz ⁻¹' {n})).toReal := hpl.trans_le hplp
  have hπ0 : 0 ≤ (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal :=
    ENNReal.toReal_nonneg
  have hfrac : (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal /
      ((P : Measure T) (sz ⁻¹' {n})).toReal ≤ πb n / pl n :=
    div_le_div₀ (hπ0.trans hπb) hπb hp0 hplp
  have hexp : Real.exp ((lam : ℝ) *
      ((Ramp.historyStaleness (P : Measure T) sz R F m n).toReal +
        ((m - 1 : ℕ) : ℝ) * (Ramp.sizeCollisionRate (P : Measure T) sz n).toReal /
          ((P : Measure T) (sz ⁻¹' {n})).toReal)) ≤
      Real.exp ((lam : ℝ) * (hb n + ((m - 1 : ℕ) : ℝ) * πb n / pl n)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ lam.2)
    rw [mul_div_assoc, mul_div_assoc]
    exact add_le_add hhb (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _))
  rw [sizeRatioTerm]
  exact div_le_div₀ (Real.exp_pos _).le hexp hp0 hplp

open ClassInvariantLaw PricedGrammars.Occupancy in
/-- **The frontier certificate at the size-bound cap, with the truncated ramp and brackets.** At a
proper, strictly positive, subcritical base law on the derivations from `s`, any repeat measure, the
stage `j` of a slack clock with the earlier stages as history, any strength `λ ≥ 0` and level `J`,
with `Q_λ` the untruncated ramp and `s_J` its tail staleness: the conclusions of
`ratioCap_frontierCertificate` at the cap `CappedRamp.RatioCap.size`; the ramp truncated at `J` has
point and class masses `P·e^{−λ ς}/Z` with `Z ∈ (0, 1]` and `1/Z` at most that cap; and brackets
`0 < pl n ≤ p_n`, `h_n ≤ hb n`, `π_n ≤ πb n` at the sizes `n < J` of positive base mass `p_n`, `h_n`
the history's staleness of the size at mass zero, `π_n` its collision rate and `n_j` the stage's
draws, bound the size bound by `min_n e^{λ(hb n + (n_j − 1)·πb n/pl n)}/pl n`. -/
theorem Skeleton.sizeCap_frontierCertificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : MeasureTheory.ProbabilityMeasure (G.Derivation s))
    (hPm : (↑Pm : MeasureTheory.Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : PricedGrammars.RepeatMeasure (G.Derivation s)) (N : ℕ → ℕ) (σ : ℝ)
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : PricedGrammars.Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = PricedGrammars.StageClock.earlierStages N law j) (nj : ℕ)
    (hnj : nj = PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) j)
    (lam : NNReal) (J : ℕ) (Qlam : MeasureTheory.ProbabilityMeasure (G.Derivation s))
    (hQlam : Qlam = PricedGrammars.Ramp.truncatedProjection Pm
      PricedGrammars.DerivationLaw.nodeCount ⊤ R hist nj lam)
    (sJ : ENNReal)
    (hsJ : sJ = ⨆ n, ⨆ (_ : J ≤ n), PricedGrammars.Ramp.staleness (↑Pm :
      MeasureTheory.Measure (G.Derivation s))
        PricedGrammars.DerivationLaw.nodeCount R hist (↑Qlam :
          MeasureTheory.Measure (G.Derivation s)) nj n) :
    (∀ (n : ℕ), J ≤ n → PricedGrammars.Ramp.staleness (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount R hist (↑Qlam :
    MeasureTheory.Measure (G.Derivation s)) nj n ≤ (↑(N (j + (1 : ℕ)) - (1 : ℕ)) : ENNReal) *
    PricedGrammars.CappedRamp.sharpDensityBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J *
    PricedGrammars.Ramp.sizeCollisionRate (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount n) ∧ (∀ (n : ℕ),
    PricedGrammars.Ramp.sizeCollisionRate (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount n ≤
    PricedGrammars.Ramp.sizeCollision (↑Pm : MeasureTheory.Measure (G.Derivation
    s)) PricedGrammars.DerivationLaw.nodeCount n ^ (1 / 2 : ℝ)) ∧ (∀ (τ :
    G.Derivation s), ((↑Qlam : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s)
    → ENNReal) {τ} ≤ PricedGrammars.CappedRamp.RatioCap.size.cap Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J * ((↑Pm :
    MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal) {τ}) ∧ (∃ Z, (0 :
    ℝ) < Z ∧ (∀ (n : ℕ), ((↑Pm : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s)
    → ENNReal) (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n}) ≠ (0 : ENNReal) →
      (((↑Qlam
    : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n})).toReal = (((↑Pm :
    MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n})).toReal * Real.exp (-((↑lam : ℝ)
    * (PricedGrammars.Ramp.staleness (↑Pm : MeasureTheory.Measure (G.Derivation
    s)) PricedGrammars.DerivationLaw.nodeCount R hist (↑Qlam : MeasureTheory.Measure
    (G.Derivation s)) nj n).toReal)) / Z) ∧ ENNReal.ofReal Z⁻¹ ≤
    PricedGrammars.CappedRamp.RatioCap.size.cap Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J) ∧ (∀ (f : ℕ → NNReal),
    ClassInvariantLaw.classNormalizer (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount f ≠ (0 : ENNReal)
      → ClassInvariantLaw.classNormalizer
    (↑Pm : MeasureTheory.Measure (G.Derivation s))
    PricedGrammars.DerivationLaw.nodeCount f ≠ ⊤ →
      PricedGrammars.Ramp.tailDensityRatio
    (ClassInvariantLaw.factorLaw (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount f) (↑Pm :
    MeasureTheory.Measure (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount J
    = ⨆ n ∈ {n | n ∈ G.attainableSizes s ∧ J ≤ n}, (↑(f n) : ENNReal) /
    ClassInvariantLaw.classNormalizer (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount f) ∧ sJ ≤
    PricedGrammars.CappedRamp.sharpTailBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J ∧
    PricedGrammars.CappedRamp.sharpTailBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J ≤
    PricedGrammars.Ramp.crudeTailBound (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount R hist nj lam J ∧ ((∀
    (i : Fin j), PricedGrammars.RepeatPenalty.maxDensityRatio (hist.law i) (↑Pm :
    MeasureTheory.Measure (G.Derivation s)) ≠ ⊤) → Filter.Tendsto (fun J' ↦
      PricedGrammars.CappedRamp.sharpTailBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J') Filter.atTop (nhds (0 :
    ENNReal))) ∧ MonotoneOn (PricedGrammars.CappedRamp.stageGap
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J) (Set.Ici (0 : ℝ)) ∧
    (PricedGrammars.CappedRamp.sharpTailBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J ≠ ⊤ →
      PricedGrammars.CappedRamp.stageGap
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J sJ.toReal ≤
    PricedGrammars.CappedRamp.stageGap
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J
    (PricedGrammars.CappedRamp.sharpTailBound
    PricedGrammars.CappedRamp.RatioCap.size Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J).toReal) ∧ (∃ Z, (0 : ℝ) <
    Z ∧ Z ≤ (1 : ℝ) ∧ (∀ (τ : G.Derivation s),
    (((↑(PricedGrammars.Ramp.truncatedProjection Pm
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) R hist nj lam) :
    MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal) {τ}).toReal =
    (((↑Pm : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    {τ}).toReal * Real.exp (-((↑lam : ℝ) * (PricedGrammars.Ramp.staleness (↑Pm :
    MeasureTheory.Measure (G.Derivation s))
    (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞)) R hist
    (↑(PricedGrammars.Ramp.truncatedProjection Pm
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) R hist nj lam) :
    MeasureTheory.Measure (G.Derivation s)) nj
    (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) τ)).toReal)) / Z) ∧ (∀ (c : ℕ∞),
    (((↑(PricedGrammars.Ramp.truncatedProjection Pm
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) R hist nj lam) :
    MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) ⁻¹' {c})).toReal = (((↑Pm :
    MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) ⁻¹' {c})).toReal * Real.exp
    (-((↑lam : ℝ) * (PricedGrammars.Ramp.staleness (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞)) R hist
    (↑(PricedGrammars.Ramp.truncatedProjection Pm
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞) R hist nj lam) :
    MeasureTheory.Measure (G.Derivation s)) nj c).toReal)) / Z) ∧ ENNReal.ofReal Z⁻¹ ≤
    PricedGrammars.CappedRamp.RatioCap.size.cap Pm
    PricedGrammars.DerivationLaw.nodeCount R hist nj lam J) ∧ ∀ (pl hb πb : ℕ → ℝ), (∀
    n < J, ((↑Pm : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n}) ≠ (0 : ENNReal) → (0 : ℝ) < pl n
    ∧ pl n ≤ (((↑Pm : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n})).toReal ∧
    (PricedGrammars.Ramp.historyStaleness (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount R hist nj n).toReal ≤
    hb n ∧ (PricedGrammars.Ramp.sizeCollisionRate (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) PricedGrammars.DerivationLaw.nodeCount n).toReal ≤ πb n)
      → PricedGrammars.CappedRamp.sizeRatioBound
    Pm PricedGrammars.DerivationLaw.nodeCount R hist nj lam J ≤ ⨅ n, ⨅ (_ : n <
      J), ⨅ (_
    : ((↑Pm : MeasureTheory.Measure (G.Derivation s)) : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n}) ≠ (0 : ENNReal)), ENNReal.ofReal
    (Real.exp ((↑lam : ℝ) * (hb n + (↑(nj - (1 : ℕ)) : ℝ) * πb n / pl n)) / pl n) := by
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    G.ratioCap_frontierCertificate s CappedRamp.RatioCap.size hPp hPpos hPsub Pm hPm R hN
      law j hist hhist nj hnj lam J Qlam hQlam sJ hsJ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    CappedRamp.exists_normalizer_truncatedProjection CappedRamp.RatioCap.size Pm
      DerivationLaw.nodeCount R hF hm lam J,
    CappedRamp.sizeRatioBound_le_iInf_of_brackets Pm DerivationLaw.nodeCount R hist nj
      lam J⟩

end PricedGrammars
