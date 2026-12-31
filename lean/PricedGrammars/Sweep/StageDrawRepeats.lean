/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.Sweep.StageClock
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Classical.Probability.Bonferroni
import PricedGrammars.Classical.Probability.Collision
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Sweep.StageCheckpoints

/-!
# Draw counts by stage, expected repeats, and the cross collision mass

Independent draws on a countable set of outcomes come in stages: `n_k` draws from a law `μ_k`
for each stage `k` of a finite set. The probability that an outcome `τ` is missed by all of them
is `∏_k (1 − μ_k{τ})^{n_k}`, so the expected number of distinct outcomes is
`E U = Σ_τ [1 − ∏_k (1 − μ_k{τ})^{n_k}]` (the product formula), the expected number of repeats
is `N − E U` for `N = Σ_k n_k` draws, and the expected repeat fraction is `1 − E U / N`. This file
names these objects for any finite family of laws with multiplicities, the family obtained by
adding one stage (a candidate law with its draw count), the draw counts of the stages of a
checkpointed run among its first `M` draws, the run's first `M` draws as such a family, the
stages before a given one (its history), the cross collision mass `Σ_τ μ{τ} ν{τ}` of two laws,
and the critical order of a law. It also proves the elementary bounds these objects obey that
later modules share: Bonferroni at order two, the effect of adding one stage, the cross collision
mass of two independent draws, and the critical order of comparable laws.

## Main definitions

* `StageClock.stageDrawCount N M j` — the number of draws of stage `j` (read by the
  `StageClock.stageOf`) among the draws of index `0, …, M − 1`.
* `Occupancy.DrawFamily` — a finite set of stages, with a law and a draw count for each.
* `Occupancy.DrawFamily.drawCount`, `missProb`, `expectedDistinct`, `expectedRepeats`,
  `repeatFraction`, `repeatsPerDraw` — the number of draws `N`, the probability that an outcome
  is missed by every draw, the expected distinct count `E U`, the expected repeats `N − E U`, the
  expected repeat fraction `1 − E U / N`, and the expected repeats per draw of one stage
  `(N − E U) / n_k`.
* `Occupancy.DrawFamily.extend F Q m` — `F` with one more stage (indexed `none`) of `m` draws from
  `Q`; `Occupancy.DrawFamily.single Q m` — `m` draws from `Q` alone (the fresh form of the repeat
  fraction is `(single Q m).repeatFraction`).
* `Occupancy.crossCollisionMass μ ν` — `Σ_τ μ{τ} ν{τ}`, the probability that a draw from `μ` and
  an independent draw from `ν` coincide (`crossCollisionMass μ μ` is the collision probability of
  `μ`).
* `StageClock.runDrawFamily N law M` — the first `M` draws of the run with stage laws `law`,
  grouped by stage.
* `StageClock.earlierStages N law j` — the stages before `j` with their draws among the first
  `N (j + 1)` draws.
* `StageClock.lawCriticalOrder μ` — `inf {β : Σ_τ μ{τ}^β < ∞}` in `EReal`, the abscissa of
  convergence of the powered sums of `μ`.

## Main results

* `StageClock.IsSlackCheckpoints.stageDrawCount_zero`,
  `StageClock.IsSlackCheckpoints.stageDrawCount_succ` — at checkpoints with slack, stage `0`
  has `N 1` draws and stage `k + 1` has `N (k + 2) − N (k + 1)` draws among the first `M`, once
  `M` passes the stage's end.
* `Occupancy.DrawFamily.missProb_extend`, `drawCount_extend` — adding a stage multiplies the miss
  probability by `(1 − Q{τ})^m` and adds `m` draws.
* `Occupancy.DrawFamily.expectedDistinct_le_drawCount` — for probability laws `E U ≤ N` (the
  union bound), so the expected repeats are an honest difference.
* `StageClock.lintegral_distinctCount_prefix_sweepMeasure` — the expected distinct count of
  the first `M` draws under the product law `StageClock.sweepMeasure` is the product
  formula of `runDrawFamily`.
* `StageClock.repeatFraction_runDrawFamily` — the expected repeat fraction of `runDrawFamily`
  is `1 − E[U(M)] / M` under `StageClock.sweepMeasure`, `U(M)` the `distinctCountUpto M`.
* `StageClock.missProb_extend_earlierStages`, `drawCount_extend_earlierStages`,
  `repeatFraction_extend_earlierStages` — the stages before `j` with stage `j` added are the first
  `N (j + 1)` draws of the run, for every sequence of checkpoints.
* `StageClock.missProb_earlierStages_succ`, `drawCount_earlierStages_succ`,
  `expectedRepeats_earlierStages_succ` — on checkpoints with slack, the history of stage `j + 1` is
  the run's first `N (j + 1)` draws.
* `Occupancy.mul_le_one_sub_one_sub_pow_add` — Bonferroni at order two for one law:
  `m·q ≤ (1 − (1 − q)^m) + C(m, 2)·q²` for `q ≤ 1`, the `ℝ≥0∞` reading of the binomial estimate
  `one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq` of
  `PricedGrammars.Classical.Probability.Bonferroni`.
* `Occupancy.DrawFamily.expectedDistinct_add_le_extend` — adding `m` draws from a probability law
  `Q` to a family `F` adds at least `m − C(m, 2)⟨Q, Q⟩ − m·Σ_k n_k ⟨μ_k, Q⟩` to the expected
  distinct count.
* `Occupancy.DrawFamily.expectedDistinct_extend_le_add` — `E U(F + m·Q) ≤ E U(F) + m` for a
  probability law `Q`; `Occupancy.DrawFamily.div_le_repeatFraction_extend` —
  `h / (m + N_F) ≤ rep(F + m·Q)` for probability laws, `h` the expected repeats of `F` and `N_F` its
  draws.
* `Occupancy.DrawFamily.expectedDistinct_le_tsum_min` — `E U ≤ Σ_τ min(1, Σ_k n_k μ_k{τ})`;
  `Occupancy.DrawFamily.repeatFraction_eq_toReal_expectedRepeats_div` — for probability laws and at
  least one draw, the repeat fraction is the expected repeats per draw.
* `Occupancy.crossCollisionMass_le_one` — for probability laws the cross collision mass is at
  most one; `Occupancy.infinitePi_eq_eq_crossCollisionMass` — under independent draws two
  different draws coincide with probability their laws' cross collision mass. Both read the
  collision facts `MeasureTheory.Measure.prod_setOf_fst_eq_snd` and
  `MeasureTheory.Measure.infinitePi_setOf_eval_eq_eval` of
  `PricedGrammars.Classical.Probability.Collision` through `crossCollisionMass`.
* `StageClock.mul_le_integral_distinctCountUpto` — a run whose first `M ≥ 1` draws have repeat
  fraction within `δ` has `E U(M) ≥ (1 − δ)·M`; `StageClock.integral_distinctCountUpto_le` —
  `E U(n) ≤ n`.
* `StageClock.sub_le_integral_sub_distinctCountUpto` — on checkpoints with slack, a floor
  `(1 − δ)N_{j+1}` on `E U(N_{j+1})` gives the stage gain `E U(N_{j+1}) − E U(N_j)` the lower
  bounds `n_j − δ·N_{j+1}` and `(1 − δe/(e − 1))·n_j`.
* `StageClock.lawCountingFunction_le_of_le_mul` — point masses of `μ` dominated by `K > 0` times
  those of a probability law `P` give `ν_μ(x) ≤ ν_P(K x)` at every `x > 0`.
* `StageClock.checkpoint_stageOf_le`, `StageClock.eventually_log_checkpoint_le` — on
  checkpoints with slack the checkpoint closing the stage of the draw `i` is at most
  `e·i + σ + N 1`, and the checkpoints of the draws below `n` have logarithm at most `2 ln n` for
  large `n`.
* `RepeatPenalty.two_mul_drawCount_earlierStages_le`, `RepeatPenalty.stageDrawCount_succ_facts` —
  on checkpoints with slack the history of a stage holds at most half the draws, and stage `i + 1`
  has `N (i + 2) − N (i + 1)` draws, at least half of `N (i + 2)`.
* `RepeatPenalty.expectedDistinct_single_le`, `RepeatPenalty.toReal_expectedDistinct_single_le` —
  the distinct outcomes of `m` draws from one law are in expectation at most the outcomes of size
  below `K` plus `m·E[sz]/K`, for `K ≥ 1`.
* `StageClock.lawCriticalOrder_eq_of_le_mul` — laws whose point masses are within two positive
  finite multiples of each other have the same critical order;
  `Skeleton.lawCriticalOrder_derivationMeasure` — the critical order of the derivation law
  of proper subcritical rows is the critical order of the rows.
* `RepeatPenalty.single_expectedDistinct_add_heavy_le` — `m` independent draws from a probability
  law `Q` discover in expectation at most `m − (m/2)·Q{τ : m Q(τ) ≥ 2}`.
* `StageClock.tsum_rpow_eq_top_of_nonpos` — on an infinite set a finite law has an infinite
  powered sum at every order `β ≤ 0`.
* `StageClock.lawCriticalOrder_le_of_le_mul_of_injOn`,
  `StageClock.lawCriticalOrder_le_of_le_mul_comp` — one-sided comparisons of critical orders through
  an injective map with `c · ν{τ} ≤ μ{φ τ}` (off a finite set, where at every order `β ≤ 0` a finite
  powered sum of `μ` is assumed to give one of `ν`, or everywhere for a finite law `μ` on an
  infinite set).

## Modeling decisions

* **The product formula is the definition.** `expectedDistinct` is
  `Σ_τ [1 − ∏_k (1 − μ_k{τ})^{n_k}]` in `ℝ≥0∞`, a function of the laws and the counts alone,
  computable from them; that it is the mean distinct count of independent draws is a theorem
  (proved here for the run of a stage schedule).
* **Units.** Masses, miss probabilities, expected counts and the cross collision mass live in
  `ℝ≥0∞`; the repeat fraction is real, `1 − (E U).toReal / N`. JUNK VALUES: the repeat fraction
  is `1` at `N = 0` (`x / 0 = 0`); `repeatsPerDraw F k` divides in `ℝ≥0∞`, so it is `⊤` when
  stage `k` has no draw and there are repeats, and `0` when there are none; `expectedRepeats` is
  a truncated difference, honest for probability laws (`expectedDistinct_le_drawCount`).
* **Stages are read by the clock.** `stageDrawCount` counts through
  `StageClock.stageOf`, which gives the draws below the first checkpoint stage `0`: at
  checkpoints with slack stage `0` is the draws `0 ≤ i < N 1` and stage `j ≥ 1` the draws
  `N j ≤ i < N (j + 1)`, so stage `j` ends at the count `N (j + 1)`.
* **A candidate stage is an added stage.** `extend F Q m` indexes the old stages by `some` and
  the added one by `none`: the run through the end of a stage with candidate law `Q` is
  `extend F Q m` for its history `F`, and the expected repeats per draw of the candidate stage are
  `(extend F Q m).repeatsPerDraw none`.
* **The history is indexed by `Fin j`.** `earlierStages N law j` carries the laws `law i` for
  `i < j` only, so a law defined by recursion on the stage can be handed its own history.
* **Laws, not probability edits.** Every law is an argument; nothing here forms a law from another.

## Scope

Objects, their unfolding, and the identities that certify them: the draw counts at slack
checkpoints, the union bound `E U ≤ N`, and the identity of the product formula with the mean
distinct count of the first `M` draws of the product law of a stage schedule; and the elementary
bounds listed above: Bonferroni at order two, what one added stage can do to the distinct count and
the repeat fraction, the cross collision mass of independent draws, and the critical order of
comparable laws and of a derivation law; the stage gain under a floor, the counting function under
domination, the growth of slack checkpoints, the distinct count of one stage cut at a size and its
loss to outcomes drawn twice in expectation, and the bound of the distinct count of a family with an
added stage by the two separate counts. The collision bound for a whole family and the repeat budget
along a sweep are not proved here.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

occupancy, distinct count, repeats, collision, stage, checkpoints, independent draws
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace StageClock

/-! ### Draw counts by stage -/

/-- **The number of draws of stage `j` among the first `M` draws**: the draws of index
`0 ≤ i < M` whose stage `stageOf N i` is `j` (the draws below `N 0` count for stage `0`). -/
noncomputable def stageDrawCount (N : ℕ → ℕ) (M j : ℕ) : ℕ :=
  ((Finset.range M).filter fun i => stageOf N i = j).card

/-- Unfolding the draw count of a stage. -/
lemma stageDrawCount_eq (N : ℕ → ℕ) (M j : ℕ) :
    stageDrawCount N M j = ((Finset.range M).filter fun i => stageOf N i = j).card := rfl

/-- A draw before the checkpoint `N (j + 1)` has stage at most `j`. -/
lemma stageOf_le_of_lt {N : ℕ → ℕ} {i j : ℕ} (h : i < N (j + 1)) : stageOf N i ≤ j :=
  Nat.sInf_le h

/-- The draw counts of the stages met by the first `M` draws add up to `M`. -/
lemma sum_stageDrawCount (N : ℕ → ℕ) (M : ℕ) :
    ∑ j ∈ (Finset.range M).image (stageOf N), stageDrawCount N M j = M := by
  have h := Finset.card_eq_sum_card_image (stageOf N) (Finset.range M)
  rw [Finset.card_range] at h
  exact h.symm

namespace IsSlackCheckpoints

variable {N : ℕ → ℕ} {σ : ℝ}

/-- At checkpoints with slack, a draw has stage `0` exactly when it comes before `N 1`. -/
lemma stageOf_eq_zero_iff (hN : IsSlackCheckpoints N σ) {i : ℕ} :
    stageOf N i = 0 ↔ i < N 1 := by
  refine ⟨fun h => ?_, fun h => Nat.le_zero.1 (stageOf_le_of_lt h)⟩
  have hne : {j : ℕ | i < N (j + 1)}.Nonempty :=
    ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (hN.strictMono.id_le (i + 1))⟩
  have hmem := Nat.sInf_mem hne
  rw [← StageClock.stageOf_eq N i, h] at hmem
  simpa using hmem

/-- At checkpoints with slack, a draw has stage `k + 1` exactly when it lies in
`[N (k + 1), N (k + 2))`. -/
lemma stageOf_eq_succ_iff (hN : IsSlackCheckpoints N σ) {i k : ℕ} :
    stageOf N i = k + 1 ↔ N (k + 1) ≤ i ∧ i < N (k + 2) := by
  refine ⟨fun h => ?_, fun h => hN.stageOf_eq h.1 h.2⟩
  have hne : {j : ℕ | i < N (j + 1)}.Nonempty :=
    ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (hN.strictMono.id_le (i + 1))⟩
  have hmem := Nat.sInf_mem hne
  have hk : k ∉ {j : ℕ | i < N (j + 1)} :=
    Nat.notMem_of_lt_sInf (by rw [← StageClock.stageOf_eq N i, h]; exact Nat.lt_succ_self k)
  rw [← StageClock.stageOf_eq N i, h] at hmem
  exact ⟨not_lt.1 hk, hmem⟩

/-- **Stage `0` has `N 1` draws** (the draws below `N 0` included) among the first `M` draws once
`M ≥ N 1`, on checkpoints with slack. -/
lemma stageDrawCount_zero (hN : IsSlackCheckpoints N σ) {M : ℕ} (hM : N 1 ≤ M) :
    stageDrawCount N M 0 = N 1 := by
  have hset : ((Finset.range M).filter fun i => stageOf N i = 0) = Finset.range (N 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hN.stageOf_eq_zero_iff]
    omega
  rw [stageDrawCount, hset, Finset.card_range]

/-- **Stage `k + 1` has `N (k + 2) − N (k + 1)` draws** among the first `M` draws once
`M ≥ N (k + 2)`, on checkpoints with slack. -/
lemma stageDrawCount_succ (hN : IsSlackCheckpoints N σ) {M k : ℕ} (hM : N (k + 2) ≤ M) :
    stageDrawCount N M (k + 1) = N (k + 2) - N (k + 1) := by
  have hset : ((Finset.range M).filter fun i => stageOf N i = k + 1) =
      Finset.Ico (N (k + 1)) (N (k + 2)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hN.stageOf_eq_succ_iff]
    omega
  rw [stageDrawCount, hset, Nat.card_Ico]

/-- On checkpoints with slack, every checkpoint after the first is at least `3`:
`N (j + 1) ≥ e·N j ≥ e > 2`. -/
lemma three_le_succ (hN : IsSlackCheckpoints N σ) (j : ℕ) : 3 ≤ N (j + 1) := by
  have h := hN.exp_mul_le j
  have h1 : (1 : ℝ) ≤ N j := by exact_mod_cast hN.one_le j
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2 : ℝ) < N (j + 1) := by nlinarith
  have h3 : 2 < N (j + 1) := by exact_mod_cast h2
  omega

end IsSlackCheckpoints

end StageClock

namespace Occupancy

/-! ### Finite families of independent draws -/

/-- **A finite family of independent draws with multiplicities**: a finite set of stages, and for
each stage a law on the outcomes and a number of independent draws from it. The draws of the
family are all independent; the family carries the laws and counts, never a sample. -/
structure DrawFamily (T : Type*) [MeasurableSpace T] (ι : Type*) where
  /-- The finite set of stages drawn from. -/
  stages : Finset ι
  /-- The law of the draws of each stage. -/
  law : ι → Measure T
  /-- The number of draws of each stage. -/
  count : ι → ℕ

namespace DrawFamily

variable {T : Type*} [MeasurableSpace T] {ι : Type*}

/-- **The number of draws** of the family, `N = Σ_k n_k`, `n_k` the draws of stage `k`. -/
def drawCount (F : DrawFamily T ι) : ℕ :=
  ∑ k ∈ F.stages, F.count k

/-- **The miss probability** of an outcome `τ`: the probability `∏_k (1 − μ_k{τ})^{n_k}` that no
draw of the family equals `τ` (for probability laws; the formula for any laws), `n_k` the draws of
stage `k` and `μ_k` its law. -/
noncomputable def missProb (F : DrawFamily T ι) (τ : T) : ℝ≥0∞ :=
  ∏ k ∈ F.stages, (1 - F.law k {τ}) ^ F.count k

/-- **The expected distinct count** of the family, by the product formula
`Σ_τ [1 − ∏_k (1 − μ_k{τ})^{n_k}]`, in `ℝ≥0∞`, `n_k` the draws of stage `k` and `μ_k` its law. -/
noncomputable def expectedDistinct (F : DrawFamily T ι) : ℝ≥0∞ :=
  ∑' τ, (1 - F.missProb τ)

/-- **The expected repeats** of the family, `N − E U`, in `ℝ≥0∞` (truncated subtraction, a true
difference for probability laws by `expectedDistinct_le_drawCount`). -/
noncomputable def expectedRepeats (F : DrawFamily T ι) : ℝ≥0∞ :=
  (F.drawCount : ℝ≥0∞) - F.expectedDistinct

/-- **The expected repeat fraction** of the family, `1 − E U / N`, a real number. JUNK VALUE: `1`
when the family has no draw (`x / 0 = 0`). -/
noncomputable def repeatFraction (F : DrawFamily T ι) : ℝ :=
  1 - F.expectedDistinct.toReal / F.drawCount

/-- **The expected repeats per draw of stage `k`**, `(N − E U) / n_k = N · rep / n_k`, in `ℝ≥0∞`.
JUNK VALUES: `⊤` when stage `k` has no draw and there are repeats, `0` when there are none. -/
noncomputable def repeatsPerDraw (F : DrawFamily T ι) (k : ι) : ℝ≥0∞ :=
  F.expectedRepeats / F.count k

/-- **The family with one more stage**: the stages of `F` (indexed by `some`) and an added stage
(indexed by `none`) of `m` independent draws from `Q`. -/
def extend (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) : DrawFamily T (Option ι) where
  stages := Finset.insertNone F.stages
  law o := o.elim Q F.law
  count o := o.elim m F.count

/-- **One stage alone**: `m` independent draws from `Q`. -/
def single (Q : Measure T) (m : ℕ) : DrawFamily T Unit where
  stages := Finset.univ
  law _ := Q
  count _ := m

/-- Unfolding the number of draws. -/
lemma drawCount_eq (F : DrawFamily T ι) : F.drawCount = ∑ k ∈ F.stages, F.count k := rfl

/-- Unfolding the miss probability. -/
lemma missProb_eq (F : DrawFamily T ι) (τ : T) :
    F.missProb τ = ∏ k ∈ F.stages, (1 - F.law k {τ}) ^ F.count k := rfl

/-- Unfolding the expected distinct count. -/
lemma expectedDistinct_eq (F : DrawFamily T ι) :
    F.expectedDistinct = ∑' τ, (1 - F.missProb τ) := rfl

/-- Unfolding the expected repeats. -/
lemma expectedRepeats_eq (F : DrawFamily T ι) :
    F.expectedRepeats = (F.drawCount : ℝ≥0∞) - F.expectedDistinct := rfl

/-- Unfolding the expected repeat fraction. -/
lemma repeatFraction_eq (F : DrawFamily T ι) :
    F.repeatFraction = 1 - F.expectedDistinct.toReal / F.drawCount := rfl

/-- Unfolding the expected repeats per draw of a stage. -/
lemma repeatsPerDraw_eq (F : DrawFamily T ι) (k : ι) :
    F.repeatsPerDraw k = F.expectedRepeats / F.count k := rfl

/-- The added stage draws from the candidate law. -/
@[simp]
lemma law_extend_none (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) :
    (F.extend Q m).law none = Q := rfl

/-- The added stage has the candidate's draw count. -/
@[simp]
lemma count_extend_none (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) :
    (F.extend Q m).count none = m := rfl

/-- The old stages keep their laws. -/
@[simp]
lemma law_extend_some (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) (k : ι) :
    (F.extend Q m).law (some k) = F.law k := rfl

/-- **Adding a stage adds its draws.** -/
lemma drawCount_extend (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) :
    (F.extend Q m).drawCount = m + F.drawCount := by
  simp only [drawCount, extend, Finset.sum_insertNone, Option.elim_none, Option.elim_some]

/-- **Adding a stage multiplies the miss probability** by `(1 − Q{τ})^m`. -/
lemma missProb_extend (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) (τ : T) :
    (F.extend Q m).missProb τ = (1 - Q {τ}) ^ m * F.missProb τ := by
  simp only [missProb, extend, Finset.prod_insertNone, Option.elim_none, Option.elim_some]

/-- The expected distinct count with an added stage. -/
lemma expectedDistinct_extend (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) :
    (F.extend Q m).expectedDistinct = ∑' τ, (1 - F.missProb τ * (1 - Q {τ}) ^ m) := by
  simp only [expectedDistinct, missProb_extend, mul_comm]

/-- The miss probability of one stage alone is `(1 − Q{τ})^m`. -/
@[simp]
lemma missProb_single (Q : Measure T) (m : ℕ) (τ : T) :
    (single Q m).missProb τ = (1 - Q {τ}) ^ m := by
  simp [missProb, single]

/-- **Bernoulli's inequality** in `ℝ≥0∞`: `1 − (1 − b)^n ≤ n·b`. -/
lemma one_sub_one_sub_pow_le (b : ℝ≥0∞) (n : ℕ) : 1 - (1 - b) ^ n ≤ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc 1 - (1 - b) ^ (n + 1) = 1 - (1 - b) ^ n * (1 - b) := by rw [pow_succ]
      _ ≤ (1 - (1 - b) ^ n) + (1 - (1 - b)) :=
          ENNReal.one_sub_mul_le_add _ _
      _ ≤ n * b + b := add_le_add ih tsub_tsub_le
      _ = (n + 1 : ℕ) * b := by push_cast; ring

/-- **The union bound for a family**: `1 − ∏_k (1 − μ_k{τ})^{n_k} ≤ Σ_k n_k μ_k{τ}`, `n_k` the draws
of stage `k` and `μ_k` its law. -/
lemma one_sub_missProb_le (F : DrawFamily T ι) (τ : T) :
    1 - F.missProb τ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} := by
  classical
  rw [missProb]
  induction F.stages using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    calc 1 - (1 - F.law k {τ}) ^ F.count k * ∏ i ∈ s, (1 - F.law i {τ}) ^ F.count i
        ≤ (1 - (1 - F.law k {τ}) ^ F.count k) + (1 - ∏ i ∈ s, (1 - F.law i {τ}) ^ F.count i) :=
          ENNReal.one_sub_mul_le_add _ _
      _ ≤ (F.count k : ℝ≥0∞) * F.law k {τ} +
            ∑ i ∈ s, (F.count i : ℝ≥0∞) * F.law i {τ} :=
          add_le_add (one_sub_one_sub_pow_le _ _) ih

/-- **`E U ≤ N` for probability laws**: the expected distinct count is at most the number of
draws, so the expected repeats `N − E U` are an honest difference. -/
lemma expectedDistinct_le_drawCount [MeasurableSingletonClass T] [Countable T]
    (F : DrawFamily T ι) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    F.expectedDistinct ≤ F.drawCount := by
  calc F.expectedDistinct ≤ ∑' τ, ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} :=
        ENNReal.tsum_le_tsum fun τ => F.one_sub_missProb_le τ
    _ = ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * ∑' τ, F.law k {τ} := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
    _ = F.drawCount := by
        rw [drawCount, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := hF k hk
        have h1 : ∑' τ, F.law k {τ} = 1 := by
          simpa using (lintegral_countable' (μ := F.law k) fun _ => (1 : ℝ≥0∞)).symm
        rw [h1, mul_one]

end DrawFamily

/-! ### The cross collision mass -/

variable {T : Type*} [MeasurableSpace T]

/-- **The cross collision mass** `Σ_τ μ{τ} ν{τ}` of two laws, in `ℝ≥0∞`: the probability that a
draw from `μ` and an independent draw from `ν` coincide. `crossCollisionMass μ μ` is the collision
probability of `μ`. -/
noncomputable def crossCollisionMass (μ ν : Measure T) : ℝ≥0∞ :=
  ∑' τ, μ {τ} * ν {τ}

/-- Unfolding the cross collision mass. -/
lemma crossCollisionMass_eq (μ ν : Measure T) :
    crossCollisionMass μ ν = ∑' τ, μ {τ} * ν {τ} := rfl

/-- The cross collision mass is symmetric. -/
lemma crossCollisionMass_comm (μ ν : Measure T) : crossCollisionMass μ ν = crossCollisionMass ν μ :=
  tsum_congr fun _ => mul_comm _ _

end Occupancy

namespace StageClock

/-! ### The run's draws as a draw family -/

variable {T : Type*} [MeasurableSpace T]

/-- **The first `M` draws of the run, grouped by stage**: the stages met by the draws of index
`0 ≤ i < M` (read by `stageOf`), the law `law j` of each and its draw count
`stageDrawCount N M j` among them. -/
noncomputable def runDrawFamily (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ) :
    Occupancy.DrawFamily T ℕ where
  stages := (Finset.range M).image (stageOf N)
  law j := law j
  count := stageDrawCount N M

/-- **The stages before stage `j`**, with their draws among the first `N (j + 1)` draws (the
end of stage `j`): the history against which stage `j` is drawn. -/
noncomputable def earlierStages (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    Occupancy.DrawFamily T (Fin j) where
  stages := Finset.univ
  law i := law i
  count i := stageDrawCount N (N (j + 1)) i

/-- The first `M` draws of the run are `M` draws. -/
@[simp]
lemma drawCount_runDrawFamily (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ) :
    (runDrawFamily N law M).drawCount = M :=
  sum_stageDrawCount N M

/-- **Regrouping the draws by stage**: the miss probability of the run's first `M` draws is the
product over the draws of the miss probability of each draw's law. -/
lemma missProb_runDrawFamily (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ) (τ : T) :
    (runDrawFamily N law M).missProb τ =
      ∏ i ∈ Finset.range M, (1 - (law (stageOf N i) : Measure T) {τ}) :=
  (Finset.prod_comp (fun j => 1 - (law j : Measure T) {τ}) (stageOf N)).symm

/-- **The product formula is the mean distinct count of the run**: under the product law
`sweepMeasure N law`, the expected number of distinct outcomes among the draws of index
`0 ≤ i < M` is the expected distinct count of `runDrawFamily N law M`. -/
theorem lintegral_distinctCount_prefix_sweepMeasure [MeasurableSingletonClass T] [Countable T]
    (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ) :
    ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample M ω)
        : ℝ≥0∞)
        ∂sweepMeasure N law = (runDrawFamily N law M).expectedDistinct := by
  set μ : ℕ → Measure T := fun i => (stageLawAt N law i : Measure T) with hμ
  have hmp := ProbabilityTheory.Occupancy.measurePreserving_prefixSample μ M
  have hf : Measurable fun x : Fin M → T => (ProbabilityTheory.Occupancy.distinctCount x : ℝ≥0∞) :=
    Measurable.of_discrete
  rw [sweepMeasure_eq, ← hμ, hmp.lintegral_comp hf,
      ProbabilityTheory.Occupancy.lintegral_distinctCount,
    Occupancy.DrawFamily.expectedDistinct]
  refine tsum_congr fun τ => ?_
  rw [missProb_runDrawFamily]
  exact congrArg _ (Fin.prod_univ_eq_prod_range (fun i => 1 - μ i {τ}) M)

/-- **The expected repeat fraction of the run is `1 − E[U(M)] / M`**, `U(M)` the distinct
count `distinctCountUpto M` of the first `M` draws under the product law
`sweepMeasure N law`. -/
theorem repeatFraction_runDrawFamily [MeasurableSingletonClass T] [Countable T]
    (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (M : ℕ) :
    (runDrawFamily N law M).repeatFraction =
      1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ω ∂sweepMeasure N law) / M := by
  have hmeas : Measurable fun ω : ℕ → T => ProbabilityTheory.Occupancy.distinctCountUpto M ω :=
    (Measurable.of_discrete (f := fun x : Fin M → T => ((ProbabilityTheory.Occupancy.distinctCount x
        : ℕ) : ℝ))).comp
      (ProbabilityTheory.Occupancy.measurable_prefixSample M)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg M
          ω)
      hmeas.aestronglyMeasurable, Occupancy.DrawFamily.repeatFraction_eq,
    drawCount_runDrawFamily, ← lintegral_distinctCount_prefix_sweepMeasure]
  congr 3
  refine lintegral_congr fun ω => ?_
  rw [ProbabilityTheory.Occupancy.distinctCountUpto, ENNReal.ofReal_natCast]

/-- The stages met by the first `N (j + 1)` draws are among `0, …, j`. -/
lemma image_stageOf_subset_range (N : ℕ → ℕ) (j : ℕ) :
    (Finset.range (N (j + 1))).image (stageOf N) ⊆ Finset.range (j + 1) := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (stageOf_le_of_lt (Finset.mem_range.1 hi)))

/-- A stage met by none of the first `M` draws has no draw among them. -/
lemma stageDrawCount_eq_zero_of_notMem {N : ℕ → ℕ} {M k : ℕ}
    (hk : k ∉ (Finset.range M).image (stageOf N)) : stageDrawCount N M k = 0 := by
  rw [stageDrawCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi heq
  exact hk (Finset.mem_image.2 ⟨i, hi, heq⟩)

/-- **The history of stage `j` with stage `j` added is the run's first `N (j + 1)` draws**: the
miss probabilities agree. -/
lemma missProb_extend_earlierStages (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ)
    (τ : T) :
    ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).missProb τ =
      (runDrawFamily N law (N (j + 1))).missProb τ := by
  rw [Occupancy.DrawFamily.missProb_extend, Occupancy.DrawFamily.missProb_eq,
    Occupancy.DrawFamily.missProb_eq]
  change _ * ∏ i : Fin j, (1 - (law i : Measure T) {τ}) ^ stageDrawCount N (N (j + 1)) i = _
  rw [Fin.prod_univ_eq_prod_range (fun i => (1 - (law i : Measure T) {τ}) ^
      stageDrawCount N (N (j + 1)) i) j, mul_comm, ← Finset.prod_range_succ]
  refine (Finset.prod_subset (image_stageOf_subset_range N j) fun k _ hk => ?_).symm
  rw [stageDrawCount_eq_zero_of_notMem hk, pow_zero]

/-- **The history of stage `j` with stage `j` added has `N (j + 1)` draws.** -/
lemma drawCount_extend_earlierStages (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).drawCount =
      N (j + 1) := by
  rw [Occupancy.DrawFamily.drawCount_extend, Occupancy.DrawFamily.drawCount_eq]
  change _ + ∑ i : Fin j, stageDrawCount N (N (j + 1)) i = _
  rw [Fin.sum_univ_eq_sum_range (fun i => stageDrawCount N (N (j + 1)) i) j, add_comm,
    ← Finset.sum_range_succ]
  rw [← Finset.sum_subset (image_stageOf_subset_range N j) fun k _ hk =>
    stageDrawCount_eq_zero_of_notMem hk]
  exact sum_stageDrawCount N (N (j + 1))

/-- **The repeat fraction of stage `j` against its history is the run's**: it is
`1 − E[U(N (j + 1))] / N (j + 1)` under the product law `sweepMeasure N law`. -/
theorem repeatFraction_extend_earlierStages [MeasurableSingletonClass T] [Countable T]
    (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).repeatFraction =
      1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law) /
        N (j + 1) := by
  rw [← repeatFraction_runDrawFamily, Occupancy.DrawFamily.repeatFraction_eq,
    Occupancy.DrawFamily.repeatFraction_eq, drawCount_extend_earlierStages,
    drawCount_runDrawFamily, Occupancy.DrawFamily.expectedDistinct_eq,
    Occupancy.DrawFamily.expectedDistinct_eq]
  simp_rw [missProb_extend_earlierStages]

/-! ### The critical order of a law -/

/-- **The critical order of a law** on a countable set: `inf {β ∈ ℝ : Σ_τ μ{τ}^β < ∞}` in
`EReal`, the powered sums of the point masses taken in `ℝ≥0∞`: the abscissa of convergence of the
powered sums `β ↦ Σ_τ μ{τ}^β` (the law-level reading of the rows' `Skeleton.criticalOrder`). VALUE
`⊥` when every real order gives a finite powered sum, `⊤` when none does. -/
noncomputable def lawCriticalOrder (μ : Measure T) : EReal :=
  sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | ∑' τ, μ {τ} ^ β ≠ ⊤})

/-- Unfolding the critical order of a law. -/
lemma lawCriticalOrder_eq (μ : Measure T) :
    lawCriticalOrder μ = sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | ∑' τ, μ {τ} ^ β ≠ ⊤}) :=
  rfl

/-! ### Comparable laws have one critical order -/

/-- `x ↦ x^β` is antitone on `[0, ∞]` at a negative order. -/
private lemma rpow_le_rpow_of_neg {x y : ℝ≥0∞} {β : ℝ} (hβ : β < 0) (h : x ≤ y) :
    y ^ β ≤ x ^ β := by
  have h2 := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by linarith : (0 : ℝ) ≤ -β))
  rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h2

/-- **Comparable laws have one critical order.** If the point masses of `μ` are between `c` and
`C` times those of a finite law `ν`, with `c > 0` and `C < ∞`, the powered sums
`Σ_τ μ{τ}^β` and `Σ_τ ν{τ}^β` are finite at the same orders `β`, so the critical orders agree. -/
theorem lawCriticalOrder_eq_of_le_mul {μ ν : Measure T} [IsFiniteMeasure ν] {c C : ℝ≥0∞}
    (hc0 : c ≠ 0) (hC : C ≠ ⊤) (hlow : ∀ τ, c * ν {τ} ≤ μ {τ})
    (hup : ∀ τ, μ {τ} ≤ C * ν {τ}) : lawCriticalOrder μ = lawCriticalOrder ν := by
  set c' : ℝ≥0∞ := min c 1 with hc'
  have hc'0 : c' ≠ 0 := by
    rw [hc']
    exact (lt_min (pos_iff_ne_zero.2 hc0) one_pos).ne'
  have hc't : c' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hlow' : ∀ τ, c' * ν {τ} ≤ μ {τ} := fun τ =>
    (mul_le_mul_left (min_le_left _ _) _).trans (hlow τ)
  have hνt : ∀ τ, ν {τ} ≠ ⊤ := fun τ => measure_ne_top ν _
  have key : ∀ β : ℝ, (∑' τ, μ {τ} ^ β ≠ ⊤ ↔ ∑' τ, ν {τ} ^ β ≠ ⊤) := by
    intro β
    -- lower and upper comparisons of the powered point masses, by the sign of the order
    obtain ⟨a, b, ha, hb, h1, h2⟩ : ∃ a b : ℝ≥0∞, a ≠ 0 ∧ b ≠ ⊤ ∧
        (∀ τ, a * ν {τ} ^ β ≤ μ {τ} ^ β) ∧ ∀ τ, μ {τ} ^ β ≤ b * ν {τ} ^ β := by
      rcases le_or_gt 0 β with hβ | hβ
      · refine ⟨c' ^ β, C ^ β, (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc'0) hc't).ne',
          ENNReal.rpow_ne_top_of_nonneg hβ hC, fun τ => ?_, fun τ => ?_⟩
        · rw [← ENNReal.mul_rpow_of_ne_top hc't (hνt τ)]
          exact ENNReal.rpow_le_rpow (hlow' τ) hβ
        · rw [← ENNReal.mul_rpow_of_ne_top hC (hνt τ)]
          exact ENNReal.rpow_le_rpow (hup τ) hβ
      · refine ⟨C ^ β, c' ^ β, ?_, ENNReal.rpow_ne_top_of_ne_zero hc'0 hc't, fun τ => ?_,
          fun τ => ?_⟩
        · rw [Ne, ENNReal.rpow_eq_zero_iff]
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · linarith
          · exact hC h
        · rw [← ENNReal.mul_rpow_of_ne_top hC (hνt τ)]
          exact rpow_le_rpow_of_neg hβ (hup τ)
        · rw [← ENNReal.mul_rpow_of_ne_top hc't (hνt τ)]
          exact rpow_le_rpow_of_neg hβ (hlow' τ)
    constructor
    · intro hμ hν
      apply hμ
      refine top_le_iff.1 ?_
      calc (⊤ : ℝ≥0∞) = a * ∑' τ, ν {τ} ^ β := by rw [hν, ENNReal.mul_top ha]
        _ = ∑' τ, a * ν {τ} ^ β := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' τ, μ {τ} ^ β := ENNReal.tsum_le_tsum h1
    · intro hν
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hν) ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum h2
  rw [lawCriticalOrder_eq, lawCriticalOrder_eq]
  congr 2
  ext β
  exact key β

end StageClock

/-- **One minus a product of two probabilities**: `(1 − x) + x·(1 − y) ≤ 1 − x·y` for
`x, y ≤ 1`. -/
lemma Occupancy.one_sub_add_mul_one_sub_le {x y : ENNReal} (hx : x ≤ (1 : ENNReal))
    (hy : y ≤ (1 : ENNReal)) : (1 : ENNReal) - x + x * ((1 : ENNReal) - y) ≤ (1 : ENNReal) - x * y
    :=
    by
  have hxy : x * y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hx hy)
  refine ENNReal.le_sub_of_add_le_right hxy (le_of_eq ?_)
  calc (1 - x) + x * (1 - y) + x * y = (1 - x) + x * ((1 - y) + y) := by
        rw [add_assoc, mul_add]
    _ = 1 := by rw [tsub_add_cancel_of_le hy, mul_one, tsub_add_cancel_of_le hx]

/-- **Bonferroni's inequality at order two for one law**, in `ℝ≥0∞`: `m` independent draws each
hitting with probability `q ≤ 1` hit at least once with probability at least
`m·q − C(m, 2)·q²`, read as `m·q ≤ (1 − (1 − q)^m) + C(m, 2)·q²`. -/
lemma Occupancy.mul_le_one_sub_one_sub_pow_add {q : ENNReal} (hq : q ≤ (1 : ENNReal)) (m : ℕ) : (↑m
    : ENNReal) * q ≤ (1 : ENNReal) - ((1 : ENNReal) - q) ^ m + (↑(m.choose (2 : ℕ)) : ENNReal) * q ^
    (2 : ℕ) := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ q = ENNReal.ofReal r :=
    ⟨q.toReal, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)).symm⟩
  have hr1 : r ≤ 1 := ENNReal.ofReal_le_one.1 hq
  have hB := one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq hr0 hr1 m
  have hp : 0 ≤ (1 - r) ^ m := pow_nonneg (by linarith) m
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
  have hL : (m : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (m * r) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hR : (1 : ℝ≥0∞) - (1 - ENNReal.ofReal r) ^ m
      + (m.choose 2 : ℝ≥0∞) * ENNReal.ofReal r ^ 2
      = ENNReal.ofReal (1 - (1 - r) ^ m + (m.choose 2 : ℝ) * r ^ 2) := by
    have hp1 : (1 - r) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [ENNReal.ofReal_add (sub_nonneg.2 hp1) (by positivity), ENNReal.ofReal_sub _ hp,
      ENNReal.ofReal_one, ENNReal.ofReal_pow (by linarith), ← h1,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr0]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Adding a stage, pointwise.** Let `x ≤ 1` be the probability that the earlier draws miss an
outcome, `S ≥ 1 − x` a bound on their expected hits, and `q ≤ 1` the point mass of the `m` added
draws: `(1 − x) + m·q ≤ (1 − x·(1 − q)^m) + C(m, 2)·q² + m·q·S`. -/
lemma Occupancy.one_sub_add_mul_le {x q S : ENNReal} (hx : x ≤ (1 : ENNReal))
    (hq : q ≤ (1 : ENNReal)) (hS : (1 : ENNReal) - x ≤ S) (m : ℕ) : (1 : ENNReal) - x + (↑m :
    ENNReal) * q ≤ (1 : ENNReal) - x * ((1 : ENNReal) - q) ^ m + (↑(m.choose (2 : ℕ)) : ENNReal) * q
    ^ (2 : ℕ) + (↑m : ENNReal) * q * S := by
  have hy : (1 - q) ^ m ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have hB : 1 - (1 - q) ^ m ≤ m * q := DrawFamily.one_sub_one_sub_pow_le q m
  have h3 : 1 - (1 - q) ^ m ≤ x * (1 - (1 - q) ^ m) + m * q * S :=
    calc 1 - (1 - q) ^ m = (x + (1 - x)) * (1 - (1 - q) ^ m) := by
          rw [add_tsub_cancel_of_le hx, one_mul]
      _ = x * (1 - (1 - q) ^ m) + (1 - x) * (1 - (1 - q) ^ m) := add_mul _ _ _
      _ ≤ x * (1 - (1 - q) ^ m) + S * (m * q) := by gcongr
      _ = x * (1 - (1 - q) ^ m) + m * q * S := by ring
  calc (1 - x) + m * q
      ≤ (1 - x) + ((x * (1 - (1 - q) ^ m) + m * q * S) + (m.choose 2 : ℝ≥0∞) * q ^ 2) :=
        add_le_add le_rfl ((mul_le_one_sub_one_sub_pow_add hq m).trans (add_le_add h3 le_rfl))
    _ = ((1 - x) + x * (1 - (1 - q) ^ m)) + (m.choose 2 : ℝ≥0∞) * q ^ 2 + m * q * S := by ring
    _ ≤ (1 - x * (1 - q) ^ m) + (m.choose 2 : ℝ≥0∞) * q ^ 2 + m * q * S := by
      gcongr
      exact one_sub_add_mul_one_sub_le hx hy

/-- The miss probability of an outcome is at most one. -/
lemma Occupancy.DrawFamily.missProb_le_one {T : Type*} [MeasurableSpace T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι) (τ : T) : F.missProb τ ≤ (1 : ENNReal) :=
  Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self

/-- **Adding a stage adds at least its draws less their coincidences.** Adding `m` independent draws
from a probability law `Q` to a family `F` raises the expected distinct count by at least
`m − C(m, 2)⟨Q, Q⟩ − m·Σ_k n_k ⟨μ_k, Q⟩`, read without subtraction:
`E U(F) + m ≤ E U(F + m·Q) + C(m, 2)⟨Q, Q⟩ + m·Σ_k n_k ⟨μ_k, Q⟩`, with `⟨μ, ν⟩` the cross collision
mass, `n_k` the draws of stage `k` and `μ_k` its law in `F`. -/
theorem Occupancy.DrawFamily.expectedDistinct_add_le_extend {T : Type*} [MeasurableSpace T]
    {ι : Type*} [MeasurableSingletonClass T] [Countable T]
    (F : PricedGrammars.Occupancy.DrawFamily T ι) (Q : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure Q] (m : ℕ) : F.expectedDistinct + (↑m : ENNReal) ≤ (F.extend
    Q m).expectedDistinct + (↑(m.choose (2 : ℕ)) : ENNReal) *
    PricedGrammars.Occupancy.crossCollisionMass Q Q + (↑m : ENNReal) * ∑ k ∈ F.stages,
    (↑(F.count k) : ENNReal) * PricedGrammars.Occupancy.crossCollisionMass (F.law k) Q :=
    by
  have hpt : ∀ τ, (1 - F.missProb τ) + m * Q {τ} ≤
      (1 - F.missProb τ * (1 - Q {τ}) ^ m) + (m.choose 2 : ℝ≥0∞) * (Q {τ} * Q {τ}) +
        m * ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * (F.law k {τ} * Q {τ}) := fun τ => by
    have h := one_sub_add_mul_le (F.missProb_le_one τ) (prob_le_one (μ := Q) (s := {τ}))
      (F.one_sub_missProb_le τ) m
    have hS : (m : ℝ≥0∞) * Q {τ} * ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} =
        m * ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * (F.law k {τ} * Q {τ}) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rwa [hS, pow_two] at h
  have hQ1 : ∑' τ, Q {τ} = 1 := ProbabilityTheory.Occupancy.tsum_measure_singleton Q
  calc F.expectedDistinct + m = ∑' τ, ((1 - F.missProb τ) + m * Q {τ}) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hQ1, mul_one, expectedDistinct]
    _ ≤ ∑' τ, ((1 - F.missProb τ * (1 - Q {τ}) ^ m) + (m.choose 2 : ℝ≥0∞) * (Q {τ} * Q {τ}) +
          m * ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * (F.law k {τ} * Q {τ})) :=
        ENNReal.tsum_le_tsum hpt
    _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          expectedDistinct_extend, crossCollisionMass_eq,
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
        rw [ENNReal.tsum_mul_left, crossCollisionMass_eq]

open Filter Topology in
open scoped NNReal in
/-- **A stage of `m` draws adds at most `m` distinct outcomes**: `E U(F + m·Q) ≤ E U(F) + m` for
a probability law `Q`. -/
theorem Occupancy.DrawFamily.expectedDistinct_extend_le_add {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι) (Q : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure Q] (m : ℕ) : (F.extend Q m).expectedDistinct ≤
    F.expectedDistinct + (↑m : ENNReal) := by
  calc (F.extend Q m).expectedDistinct
      ≤ ∑' τ, ((1 - F.missProb τ) + (1 - (1 - Q {τ}) ^ m)) := by
        rw [expectedDistinct_extend]
        exact ENNReal.tsum_le_tsum fun τ =>
          ENNReal.one_sub_mul_le_add _ _
    _ = F.expectedDistinct + ∑' τ, (1 - (1 - Q {τ}) ^ m) := by
        rw [ENNReal.tsum_add, expectedDistinct_eq]
    _ ≤ F.expectedDistinct + ∑' τ, (m : ℝ≥0∞) * Q {τ} :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum fun τ => one_sub_one_sub_pow_le _ _)
    _ = F.expectedDistinct + m := by
        rw [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton, mul_one]

open Filter Topology in
open scoped NNReal in
/-- The expected distinct count of a family of probability laws is finite. -/
lemma Occupancy.DrawFamily.expectedDistinct_ne_top {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) : F.expectedDistinct ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (F.expectedDistinct_le_drawCount hF)

open Filter Topology in
open scoped NNReal in
/-- The expected repeats of a family of probability laws, read in `ℝ`: `h = N_F − E U(F)`, `N_F` the
draws of the family and `E U(F)` its expected distinct count. -/
lemma Occupancy.DrawFamily.toReal_expectedRepeats {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) : F.expectedRepeats.toReal =
    (↑F.drawCount : ℝ) - F.expectedDistinct.toReal := by
  rw [expectedRepeats_eq, ENNReal.toReal_sub_of_le (F.expectedDistinct_le_drawCount hF)
    (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]

open Filter Topology in
open scoped NNReal in
/-- At checkpoints with slack, the draw count of a stage is the same at every count past the
stage's end. -/
lemma StageClock.IsSlackCheckpoints.stageDrawCount_eq_of_le {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) {k M M' : ℕ}
    (hM : N (k + (1 : ℕ)) ≤ M) (hM' : N (k + (1 : ℕ)) ≤ M') :
    PricedGrammars.StageClock.stageDrawCount N M k =
    PricedGrammars.StageClock.stageDrawCount N M' k := by
  cases k with
  | zero => rw [hN.stageDrawCount_zero hM, hN.stageDrawCount_zero hM']
  | succ k => rw [hN.stageDrawCount_succ hM, hN.stageDrawCount_succ hM']

open Filter Topology in
open scoped NNReal in
/-- On checkpoints with slack, the earlier stages of stage `j + 1` count their draws at `N (j + 2)`
as stage `j` and its own history count them at `N (j + 1)`. -/
lemma StageClock.stageDrawCount_earlierStages_succ {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) {j i : ℕ} (hi : i ≤ j) :
    PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ) + (1 : ℕ))) i =
    PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) i :=
  hN.stageDrawCount_eq_of_le (hN.strictMono.monotone (by omega))
    (hN.strictMono.monotone (by omega))

open Filter Topology in
open scoped NNReal in
/-- **The history of stage `j + 1` has `N (j + 1)` draws**, on checkpoints with slack. -/
lemma StageClock.drawCount_earlierStages_succ {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (j : ℕ) :
    (PricedGrammars.StageClock.earlierStages N law (j + (1 : ℕ))).drawCount = N (j + (1
    : ℕ)) := by
  rw [← drawCount_extend_earlierStages N law j, Occupancy.DrawFamily.drawCount_extend,
    Occupancy.DrawFamily.drawCount_eq, Occupancy.DrawFamily.drawCount_eq]
  change ∑ i : Fin (j + 1), stageDrawCount N (N (j + 1 + 1)) i =
    stageDrawCount N (N (j + 1)) j + ∑ i : Fin j, stageDrawCount N (N (j + 1)) i
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp only [Fin.val_last]
    rw [stageDrawCount_earlierStages_succ hN le_rfl]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc]
    rw [stageDrawCount_earlierStages_succ hN i.2.le]

open Filter Topology in
open scoped NNReal in
/-- **The history of stage `j + 1` is the run's first `N (j + 1)` draws**: the miss probabilities
agree, on checkpoints with slack. -/
lemma StageClock.missProb_earlierStages_succ {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (j : ℕ) (τ : T) :
    (PricedGrammars.StageClock.earlierStages N law (j + (1 : ℕ))).missProb τ =
    (PricedGrammars.StageClock.runDrawFamily N law (N (j + (1 : ℕ)))).missProb τ := by
  rw [← missProb_extend_earlierStages N law j τ, Occupancy.DrawFamily.missProb_extend,
    Occupancy.DrawFamily.missProb_eq, Occupancy.DrawFamily.missProb_eq]
  change ∏ i : Fin (j + 1), (1 - (law i : Measure T) {τ}) ^ stageDrawCount N (N (j + 1 + 1)) i =
    (1 - (law j : Measure T) {τ}) ^ stageDrawCount N (N (j + 1)) j *
      ∏ i : Fin j, (1 - (law i : Measure T) {τ}) ^ stageDrawCount N (N (j + 1)) i
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · simp only [Fin.val_last]
    rw [stageDrawCount_earlierStages_succ hN le_rfl]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc]
    rw [stageDrawCount_earlierStages_succ hN i.2.le]

open Filter Topology in
open scoped NNReal in
/-- On checkpoints with slack, the history of stage `j + 1` has the expected repeats of the run's
first `N (j + 1)` draws. -/
lemma StageClock.expectedRepeats_earlierStages_succ {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ}
    {σ : ℝ} (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (j : ℕ) :
    (PricedGrammars.StageClock.earlierStages N law (j + (1 : ℕ))).expectedRepeats =
    (PricedGrammars.StageClock.runDrawFamily N law (N (j + (1 : ℕ)))).expectedRepeats :=
    by
  rw [Occupancy.DrawFamily.expectedRepeats_eq, Occupancy.DrawFamily.expectedRepeats_eq,
    drawCount_earlierStages_succ hN, drawCount_runDrawFamily,
    Occupancy.DrawFamily.expectedDistinct_eq, Occupancy.DrawFamily.expectedDistinct_eq]
  simp_rw [missProb_earlierStages_succ hN law j]

open Filter Topology in
open scoped NNReal in
/-- **The floor of the repeat fraction**: a stage of `m` draws from any probability law, added to
a family of probability laws, gives the run a repeat fraction at least the family's expected
repeats over the total draws, `h / (m + N_F) ≤ rep(F + m·Q)`. -/
theorem Occupancy.DrawFamily.div_le_repeatFraction_extend {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k))
    (Q : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure Q] (m : ℕ) :
    F.expectedRepeats.toReal / (↑(m + F.drawCount) : ℝ) ≤ (F.extend Q m).repeatFraction := by
  have hEFt := F.expectedDistinct_ne_top hF
  have hlet : (F.extend Q m).expectedDistinct.toReal ≤ F.expectedDistinct.toReal + m := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hEFt, ENNReal.natCast_ne_top m⟩)
      (F.expectedDistinct_extend_le_add Q m)
    rwa [ENNReal.toReal_add hEFt (ENNReal.natCast_ne_top m), ENNReal.toReal_natCast] at this
  rw [repeatFraction_eq, drawCount_extend, F.toReal_expectedRepeats hF]
  rcases Nat.eq_zero_or_pos (m + F.drawCount) with h0 | hpos
  · rw [h0]
    simp
  · have hN : (0 : ℝ) < ((m + F.drawCount : ℕ) : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne', one_mul]
    push_cast
    linarith

open Filter in
open scoped NNReal Topology in
/-- **A stage adds at most its own distinct count**: the expected distinct count of a family with
an added stage is at most the family's plus that of the stage drawn alone. -/
theorem Occupancy.DrawFamily.expectedDistinct_extend_le_add_single {T : Type*} [MeasurableSpace T]
    {ι : Type*} (F : PricedGrammars.Occupancy.DrawFamily T ι) (Q : MeasureTheory.Measure T)
    (m : ℕ) : (F.extend Q m).expectedDistinct ≤ F.expectedDistinct +
    (PricedGrammars.Occupancy.DrawFamily.single Q m).expectedDistinct := by
  rw [expectedDistinct_extend, expectedDistinct_eq, expectedDistinct_eq, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [missProb_single]
  exact ENNReal.one_sub_mul_le_add _ _

/-- **The expected distinct count is at most the capped expected hits**:
`E U ≤ Σ_τ min(1, Σ_k n_k μ_k{τ})` (the union bound, capped at one outcome), `n_k` the draws of
stage `k` and `μ_k` its law. -/
lemma Occupancy.DrawFamily.expectedDistinct_le_tsum_min {T : Type*} [MeasurableSpace T] {ι : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T ι) : F.expectedDistinct ≤ ∑' (τ : T),
    Min.min (1 : ENNReal) (∑ k ∈ F.stages, (↑(F.count k) : ENNReal) * (F.law k : Set T → ENNReal)
    {τ}) :=
  ENNReal.tsum_le_tsum fun τ => le_min tsub_le_self (F.one_sub_missProb_le τ)

/-- **Two different draws coincide with probability the cross collision mass**: under the
product of probability laws `μ i` on a countable set of outcomes with measurable points, the
coordinates `i ≠ j` agree with probability `Σ_τ μ_i{τ} μ_j{τ}`. -/
theorem Occupancy.infinitePi_eq_eq_crossCollisionMass {ι : Type*} {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ : ι → MeasureTheory.Measure T)
    [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    (MeasureTheory.Measure.infinitePi μ : Set (ι → T) → ENNReal) {ω | ω i = ω j} =
    PricedGrammars.Occupancy.crossCollisionMass (μ i) (μ j) :=
  Measure.infinitePi_setOf_eval_eq_eval μ hij

open Filter in
open scoped NNReal Topology in
/-- The distinct count of the first `n` draws is integrable under the run. -/
theorem StageClock.integrable_distinctCountUpto {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (n : ℕ) : MeasureTheory.Integrable
    (ProbabilityTheory.Occupancy.distinctCountUpto n)
    (PricedGrammars.StageClock.sweepMeasure N law) := by
  rw [sweepMeasure_eq]
  exact (ProbabilityTheory.Occupancy.memLp_distinctCountUpto _ n).integrable one_le_two

/-- The cross collision mass of two probability laws is at most one. -/
lemma Occupancy.crossCollisionMass_le_one {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ ν : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] :
    PricedGrammars.Occupancy.crossCollisionMass μ ν ≤ (1 : ENNReal) := by
  rw [crossCollisionMass_eq, ← Measure.prod_setOf_fst_eq_snd]
  exact prob_le_one

/-- **The repeat fraction is the expected repeats per draw**: for probability laws and at least
one draw, `1 − E U / N = (N − E U) / N`. -/
theorem Occupancy.DrawFamily.repeatFraction_eq_toReal_expectedRepeats_div {T : Type*}
    [MeasurableSpace T] {ι : Type*} [MeasurableSingletonClass T] [Countable T]
    (F : PricedGrammars.Occupancy.DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (hN : F.drawCount ≠ (0 : ℕ))
    :
    F.repeatFraction = F.expectedRepeats.toReal / (↑F.drawCount : ℝ) := by
  have hD : (F.drawCount : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [repeatFraction, expectedRepeats,
    ENNReal.toReal_sub_of_le (F.expectedDistinct_le_drawCount hF) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast, sub_div, div_self hD]

open Filter Topology in
open scoped NNReal in
/-- **The history and the stage fill the stage's end**: `n_j + N_hist = N (j + 1)`, for the draw
counts of the stages before `j` and of stage `j` among the first `N (j + 1)` draws. -/
lemma StageClock.stageDrawCount_add_drawCount_earlierStages {T : Type*} [MeasurableSpace T]
    (N : ℕ → ℕ) (law : ℕ → MeasureTheory.ProbabilityMeasure T) (j : ℕ) :
    PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) j +
    (PricedGrammars.StageClock.earlierStages N law j).drawCount = N (j + (1 : ℕ)) :=
  ((earlierStages N law j).drawCount_extend (law j) _).symm.trans
    (drawCount_extend_earlierStages N law j)

open PricedGrammars.Occupancy in
open scoped NNReal in
/-- The expected repeats per draw of a stage of at least one draw are finite. -/
lemma RepeatPenalty.repeatsPerDraw_extend_ne_top {T : Type*} [MeasurableSpace T] {κ : Type*}
    (F : PricedGrammars.Occupancy.DrawFamily T κ) (R : MeasureTheory.Measure T) {m : ℕ}
    (hm : (1 : ℕ) ≤ m) : (F.extend R m).repeatsPerDraw Option.none ≠ ⊤ := by
  rw [DrawFamily.repeatsPerDraw_eq, DrawFamily.count_extend_none]
  refine ENNReal.div_ne_top (ne_top_of_le_ne_top ?_ tsub_le_self) (by exact_mod_cast (by omega))
  rw [DrawFamily.drawCount_extend]
  exact ENNReal.natCast_ne_top _

open Filter in
open scoped NNReal Topology in
/-- **A run within the repeat budget discovers at the rate `1 − δ`**: if the expected repeat
fraction of the first `M ≥ 1` draws is at most `δ`, then their distinct count `U(M)` has
`E U(M) ≥ (1 − δ)·M`. -/
theorem StageClock.mul_le_integral_distinctCountUpto {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) {M : ℕ} (hM : (0 : ℕ) < M) {δ : ℝ}
    (h : (PricedGrammars.StageClock.runDrawFamily N law M).repeatFraction ≤ δ) : ((1 :
    ℝ) - δ) * (↑M : ℝ) ≤ ∫ (ω : ℕ → T), ProbabilityTheory.Occupancy.distinctCountUpto
    M ω ∂PricedGrammars.StageClock.sweepMeasure N law := by
  rw [repeatFraction_runDrawFamily] at h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 1 - δ ≤ (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ω ∂sweepMeasure N law) / M
      := by
    linarith
  rwa [le_div_iff₀ hMpos] at h1

open Filter PricedGrammars.StageClock PricedGrammars.RepeatPenalty in
open scoped NNReal Topology in
/-- **The critical order of a derivation law is the critical order of its rows**: at proper
subcritical rows `Q` and from any rule `s`, the point masses of the derivation law are the
likelihoods of the derivations, so the powered sums of the law are the rows' powered sums. -/
theorem Skeleton.lawCriticalOrder_derivationMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) : PricedGrammars.StageClock.lawCriticalOrder
    (G.derivationMeasure Q hQ s) = G.criticalOrder Q s := by
  rw [lawCriticalOrder_eq, criticalOrder_eq]
  simp_rw [poweredSum_eq, RootConditioning.derivationMeasure_singleton G hQ hsub]

namespace RepeatPenalty

open Occupancy StageClock

section

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

/-- The laws of a family extended by a probability law are probability laws, when the family's
are. -/
lemma isProbabilityMeasure_extend_law {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {Q : Measure T}
    [IsProbabilityMeasure Q] (m : ℕ) :
    ∀ k ∈ (F.extend Q m).stages, IsProbabilityMeasure ((F.extend Q m).law k)
  | none, _ => by rw [DrawFamily.law_extend_none]; infer_instance
  | some k, hk => by
    rw [DrawFamily.law_extend_some]
    exact hF k (Finset.some_mem_insertNone.1 hk)

end

section

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

omit [MeasurableSingletonClass T] [Countable T] in
/-- The laws of the stages before a stage are probability laws. -/
lemma isProbabilityMeasure_earlierStages_law (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (j : ℕ) (k : Fin j) : IsProbabilityMeasure ((earlierStages N law j).law k) := by
  change IsProbabilityMeasure (law k : Measure T)
  infer_instance

end

end RepeatPenalty

/-- **The mean distinct count is at most the number of draws**: `E U(n) ≤ n` under a staged run,
`U(n)` the distinct count of its first `n` draws. -/
theorem StageClock.integral_distinctCountUpto_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (n : ℕ) : ∫ (ω : ℕ → T),
    ProbabilityTheory.Occupancy.distinctCountUpto n ω
    ∂PricedGrammars.StageClock.sweepMeasure N law ≤ (↑n : ℝ) := by
  calc ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N law
      ≤ ∫ _ω, (n : ℝ) ∂sweepMeasure N law :=
        integral_mono (integrable_distinctCountUpto N law n) (integrable_const _)
          fun ω => ProbabilityTheory.Occupancy.distinctCountUpto_le n ω
    _ = n := by simp

open Filter in
open scoped NNReal Topology in
/-- **The gain of a stage from the floor at its end.** On checkpoints with slack, if
`E U(N_{j+1}) ≥ (1 − δ)·N_{j+1}` (`δ ≥ 0`), then `E U(N_{j+1}) − E U(N_j) ≥ n_j − δ·N_{j+1}` and
`≥ (1 − δe/(e − 1))·n_j`, `n_j = N_{j+1} − N_j` and `U(n)` the distinct count of the first `n` draws
of the run. -/
theorem StageClock.sub_le_integral_sub_distinctCountUpto {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) {δ : ℝ} (hδ : (0 : ℝ) ≤ δ) (j : ℕ)
    (h : ((1 : ℝ) - δ) * (↑(N (j + (1 : ℕ))) : ℝ) ≤ ∫ (ω : ℕ → T),
      ProbabilityTheory.Occupancy.distinctCountUpto (N (j + (1 : ℕ))) ω
      ∂PricedGrammars.StageClock.sweepMeasure N law) :
    (↑(N (j + (1 : ℕ))) : ℝ) - (↑(N j) : ℝ) - δ * (↑(N (j + (1 : ℕ))) : ℝ) ≤ ∫ (ω : ℕ → T),
      ProbabilityTheory.Occupancy.distinctCountUpto (N (j + (1 : ℕ))) ω
      ∂PricedGrammars.StageClock.sweepMeasure N law - ∫ (ω : ℕ → T),
      ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω
      ∂PricedGrammars.StageClock.sweepMeasure N law ∧ ((1 : ℝ) - δ * Real.exp (1 : ℝ) /
      (Real.exp (1 : ℝ) - (1 : ℝ))) * ((↑(N (j + (1 : ℕ))) : ℝ) - (↑(N j) : ℝ)) ≤ ∫ (ω : ℕ → T),
      ProbabilityTheory.Occupancy.distinctCountUpto (N (j + (1 : ℕ))) ω
      ∂PricedGrammars.StageClock.sweepMeasure N law - ∫ (ω : ℕ → T),
      ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω
      ∂PricedGrammars.StageClock.sweepMeasure N law := by
  have hj := integral_distinctCountUpto_le N law (N j)
  have h1 : (N (j + 1) : ℝ) - N j - δ * N (j + 1) ≤
      (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law) -
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂sweepMeasure N law := by
    linarith
  refine ⟨h1, le_trans ?_ h1⟩
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hgrow := hN.exp_mul_le j
  have hpos : 0 < Real.exp 1 - 1 := by linarith
  -- `δ N_{j+1} ≤ δ e n_j/(e − 1)`, from `(e − 1) N_{j+1} ≤ e (N_{j+1} − N_j)`.
  have key : δ * N (j + 1) ≤ δ * Real.exp 1 / (Real.exp 1 - 1) * ((N (j + 1) : ℝ) - N j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have : (N (j + 1) : ℝ) * (Real.exp 1 - 1) ≤ Real.exp 1 * ((N (j + 1) : ℝ) - N j) := by
      nlinarith
    calc δ * N (j + 1) * (Real.exp 1 - 1) = δ * ((N (j + 1) : ℝ) * (Real.exp 1 - 1)) := by ring
      _ ≤ δ * (Real.exp 1 * ((N (j + 1) : ℝ) - N j)) := mul_le_mul_of_nonneg_left this hδ
      _ = δ * Real.exp 1 * ((N (j + 1) : ℝ) - N j) := by ring
  nlinarith

open Filter in
open scoped NNReal Topology in
/-- **Domination of point masses moves the counting function.** If `μ{τ} ≤ K·P{τ}` at every
outcome, `K > 0`, `P` a probability measure, then `ν_μ(x) ≤ ν_P(K x)` at every `x > 0`: an outcome
of `μ`-mass at least `1/x` has `P`-mass at least `1/(K x)`. -/
theorem StageClock.lawCountingFunction_le_of_le_mul {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] {K : ℝ} (hK : (0 : ℝ) < K)
    (hle : ∀ (τ : T), (μ : Set T → ENNReal) {τ} ≤ ENNReal.ofReal K * (P : Set T → ENNReal) {τ})
    {x : ℝ} (hx : (0 : ℝ) < x) : PricedGrammars.StageClock.lawCountingFunction μ x ≤
    PricedGrammars.StageClock.lawCountingFunction P (K * x) := by
  rw [lawCountingFunction_eq, lawCountingFunction_eq]
  have hfin : (ProbabilityTheory.Occupancy.heavySet (fun τ => (P {τ}).toReal) (K * x)).Finite :=
    ProbabilityTheory.Occupancy.finite_heavySet (ProbabilityTheory.Occupancy.summable_atomMass P)
        (mul_pos hK hx)
  refine Set.ncard_le_ncard (fun τ hτ => ?_) hfin
  rw [ProbabilityTheory.Occupancy.mem_heavySet_iff] at hτ ⊢
  have h1 : (μ {τ}).toReal ≤ K * (P {τ}).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
      (hle τ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at this
  have h2 : 1 / x ≤ K * (P {τ}).toReal := hτ.trans h1
  have h3 := (div_le_iff₀ hx).1 h2
  rw [div_le_iff₀ (mul_pos hK hx)]
  linarith [show K * (P {τ}).toReal * x = (P {τ}).toReal * (K * x) by ring]

open Filter Topology in
open scoped NNReal in
/-- **The checkpoint closing the stage of a draw** is at most `e·i + σ + N 1` for the draw of index
`i`, on checkpoints with slack `σ`: stage `0` closes at `N 1`, stage `k + 1` at
`N (k + 2) ≤ e·N (k + 1) + σ ≤ e·i + σ`. -/
lemma StageClock.checkpoint_stageOf_le {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) (i : ℕ) : (↑(N
    (PricedGrammars.StageClock.stageOf N i + (1 : ℕ))) : ℝ) ≤ Real.exp (1 : ℝ) * (↑i :
    ℝ) + σ + (↑(N (1 : ℕ)) : ℝ) := by
  have hσ := hN.one_le_slack
  have he := (Real.exp_pos 1).le
  rcases h : stageOf N i with _ | k
  · have : 0 ≤ Real.exp 1 * i := by positivity
    simp only [zero_add]
    linarith
  · obtain ⟨hk1, -⟩ := hN.stageOf_eq_succ_iff.1 h
    have h1 := hN.le_exp_mul_add (k + 1)
    have h2 : Real.exp 1 * (N (k + 1) : ℝ) ≤ Real.exp 1 * i :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk1) he
    have h3 : (0 : ℝ) ≤ N 1 := Nat.cast_nonneg _
    linarith

open Filter Topology in
open scoped NNReal in
/-- **The checkpoints of the draws below `n` are at most `n²`**, so their logarithm is at most
`2 ln n`, for all large `n` (the threshold depending on the clock), on checkpoints with slack. The
checkpoint of a draw is the one that closes its stage. -/
lemma StageClock.eventually_log_checkpoint_le {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) : ∀ᶠ (n : ℕ) in
    Filter.atTop, ∀ i < n, Real.log (↑(N (PricedGrammars.StageClock.stageOf N i + (1 :
    ℕ))) : ℝ) ≤ (2 : ℝ) * Real.log (↑n : ℝ) := by
  refine (eventually_ge_atTop (⌈σ⌉₊ + N 1 + 4)).mono fun n hn i hi => ?_
  have h1 := checkpoint_stageOf_le hN i
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hσn : σ + N 1 ≤ n := by
    have := Nat.le_ceil σ
    have : ((⌈σ⌉₊ + N 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈σ⌉₊ + N 1 ≤ n)
    push_cast at this
    linarith
  have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.le
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpos : (0 : ℝ) < N (stageOf N i + 1) := by exact_mod_cast hN.one_le _
  have hle : (N (stageOf N i + 1) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : Real.exp 1 * i ≤ 3 * n := by nlinarith [Real.exp_pos 1]
    nlinarith
  calc Real.log (N (stageOf N i + 1)) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hpos hle
    _ = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring

open Filter Topology PricedGrammars.Occupancy PricedGrammars.StageClock in
open scoped NNReal in
/-- **The history of a stage holds at most half the draws**: on checkpoints with slack,
`2·N_hist ≤ N (j + 1)` (the history of stage `0` is empty, that of stage `i + 1` has `N (i + 1)`
draws and `e·N (i + 1) ≤ N (i + 2)`). -/
lemma RepeatPenalty.two_mul_drawCount_earlierStages_le {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ}
    {σ : ℝ} (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (j : ℕ) : (2 : ℕ) *
    (PricedGrammars.StageClock.earlierStages N law j).drawCount ≤ N (j + (1 : ℕ)) := by
  cases j with
  | zero =>
    have h0 : (earlierStages N law 0).drawCount = 0 := by
      simp [DrawFamily.drawCount, earlierStages]
    rw [h0]
    exact Nat.zero_le _
  | succ i =>
    rw [drawCount_earlierStages_succ hN law i]
    have h := hN.exp_mul_le (i + 1)
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (0 : ℝ) ≤ N (i + 1) := Nat.cast_nonneg _
    have : (2 * N (i + 1) : ℝ) ≤ N (i + 1 + 1) := by nlinarith
    exact_mod_cast this

open Filter Topology PricedGrammars.Occupancy PricedGrammars.StageClock in
open scoped NNReal in
/-- **The draws of a later stage**: on checkpoints with slack, stage `i + 1` has
`N (i + 2) − N (i + 1)` draws, at least half of `N (i + 2)`, and at least `(i + 2)/2`. -/
lemma RepeatPenalty.stageDrawCount_succ_facts {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) (i : ℕ) :
    (↑(PricedGrammars.StageClock.stageDrawCount N (N (i + (1 : ℕ) + (1 : ℕ))) (i + (1 :
    ℕ))) : ℝ) = (↑(N (i + (1 : ℕ) + (1 : ℕ))) : ℝ) - (↑(N (i + (1 : ℕ))) : ℝ) ∧ (↑(N (i + (1 : ℕ) +
    (1 : ℕ))) : ℝ) ≤ (2 : ℝ) * (↑(PricedGrammars.StageClock.stageDrawCount N (N (i + (1
    : ℕ) + (1 : ℕ))) (i + (1 : ℕ))) : ℝ) ∧ ((↑i : ℝ) + (2 : ℝ)) / (2 : ℝ) ≤
    (↑(PricedGrammars.StageClock.stageDrawCount N (N (i + (1 : ℕ) + (1 : ℕ))) (i + (1 :
    ℕ))) : ℝ) := by
  have h1 := hN.stageDrawCount_succ (M := N (i + 1 + 1)) (k := i) le_rfl
  have hle : N (i + 1) ≤ N (i + 1 + 1) := hN.le_succ (i + 1)
  have hc : (stageDrawCount N (N (i + 1 + 1)) (i + 1) : ℝ) = N (i + 1 + 1) - N (i + 1) := by
    rw [h1, Nat.cast_sub hle]
  have h := hN.exp_mul_le (i + 1)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h0 : (0 : ℝ) ≤ N (i + 1) := Nat.cast_nonneg _
  have h2 : (N (i + 1 + 1) : ℝ) ≤ 2 * stageDrawCount N (N (i + 1 + 1)) (i + 1) := by
    rw [hc]
    nlinarith
  have hid : ((i + 2 : ℕ) : ℝ) ≤ N (i + 1 + 1) := by exact_mod_cast hN.strictMono.id_le (i + 2)
  refine ⟨hc, h2, ?_⟩
  push_cast at hid
  linarith

open Filter Topology PricedGrammars.Occupancy PricedGrammars.StageClock in
open scoped NNReal in
/-- **The distinct outcomes of one stage, cut at a size.** The expected number of distinct outcomes
among `m` independent draws from a law `Q` is at most the number of outcomes of size below `K ≥ 1`
plus `m·E_Q[sz]/K`. -/
theorem RepeatPenalty.expectedDistinct_single_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (Q : MeasureTheory.Measure T) (sz : T → ℕ) (m : ℕ)
    {K : ℕ} (hK : (1 : ℕ) ≤ K) : (PricedGrammars.Occupancy.DrawFamily.single Q
    m).expectedDistinct ≤ ∑' (τ : T), {τ | sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ + ((↑m :
    ENNReal) * ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂Q) / (↑K : ENNReal) := by
  refine (DrawFamily.expectedDistinct_le_tsum_min _).trans ?_
  have hsum : ∀ τ, ∑ k ∈ (DrawFamily.single Q m).stages,
      ((DrawFamily.single Q m).count k : ℝ≥0∞) * (DrawFamily.single Q m).law k {τ} =
      m * Q {τ} := fun τ => by
    simp [DrawFamily.single]
  simp_rw [hsum]
  rw [lintegral_countable', ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hτ : sz τ < K
  · rw [Set.indicator_of_mem (by exact hτ)]
    exact (min_le_left _ _).trans le_self_add
  · rw [Set.indicator_of_notMem (by exact hτ), zero_add]
    push Not at hτ
    refine (min_le_right _ _).trans ?_
    have hKs : (K : ℝ≥0∞) ≤ sz τ := by exact_mod_cast hτ
    calc (m : ℝ≥0∞) * Q {τ} = (K : ℝ≥0∞)⁻¹ * K * (m * Q {τ}) := by
          rw [ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : K ≠ 0))
            (ENNReal.natCast_ne_top K), one_mul]
      _ ≤ (K : ℝ≥0∞)⁻¹ * sz τ * (m * Q {τ}) := by gcongr
      _ = (K : ℝ≥0∞)⁻¹ * (m * ((sz τ : ℝ≥0∞) * Q {τ})) := by ring

open Filter Topology PricedGrammars.Occupancy PricedGrammars.StageClock in
open scoped NNReal in
/-- **The distinct outcomes of one stage, in real numbers.** With at most `D ≥ 0` outcomes of size
below `K ≥ 1` and expected size at most `L ≥ 0` under `Q`, the expected number of distinct outcomes
among `m` draws from `Q` is at most `D + m·L/K`. -/
theorem RepeatPenalty.toReal_expectedDistinct_single_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (Q : MeasureTheory.Measure T) (sz : T → ℕ) (m : ℕ)
    {K : ℕ} (hK : (1 : ℕ) ≤ K) {D L : ℝ} (hD0 : (0 : ℝ) ≤ D) (hL0 : (0 : ℝ) ≤ L)
    (hD : ∑' (τ : T), {τ | sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ ≤ ENNReal.ofReal D)
    (hL : ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂Q ≤ ENNReal.ofReal L) :
    (PricedGrammars.Occupancy.DrawFamily.single Q m).expectedDistinct.toReal ≤ D + (↑m : ℝ)
    * L / (↑K : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := (expectedDistinct_single_le Q sz m hK).trans
    (add_le_add hD (ENNReal.div_le_div_right (by gcongr) _) :
      _ ≤ ENNReal.ofReal D + (m : ℝ≥0∞) * ENNReal.ofReal L / K)
  have heq : ENNReal.ofReal D + (m : ℝ≥0∞) * ENNReal.ofReal L / K =
      ENNReal.ofReal (D + m * L / K) := by
    rw [ENNReal.ofReal_add hD0 (by positivity), ENNReal.ofReal_div_of_pos hK0,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [heq] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

open Filter Topology PricedGrammars.Occupancy PricedGrammars.StageClock in
open scoped NNReal in
/-- **Draws that repeat waste half of themselves.** `m` independent draws from a probability law
`Q` discover in expectation at most `m − (m/2)·Q(H)`, where `H` is the set of outcomes drawn at
least twice in expectation (`m Q(τ) ≥ 2`). -/
theorem RepeatPenalty.single_expectedDistinct_add_heavy_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (Q : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure Q] (m : ℕ) :
    (PricedGrammars.Occupancy.DrawFamily.single Q m).expectedDistinct + (↑m : ENNReal) / (2
    : ENNReal) * ∑' (τ : T), {τ | (2 : ENNReal) ≤ (↑m : ENNReal) * (Q : Set T → ENNReal)
    {τ}}.indicator (fun τ ↦ (Q : Set T → ENNReal) {τ}) τ ≤ (↑m : ENNReal) := by
  have hmin : (DrawFamily.single Q m).expectedDistinct ≤ ∑' τ, min 1 ((m : ℝ≥0∞) * Q {τ}) :=
    (DrawFamily.expectedDistinct_le_tsum_min _).trans_eq (by simp [DrawFamily.single])
  calc (DrawFamily.single Q m).expectedDistinct + (m : ℝ≥0∞) / 2 *
        ∑' τ, {τ : T | 2 ≤ (m : ℝ≥0∞) * Q {τ}}.indicator (fun τ => Q {τ}) τ
      ≤ ∑' τ, (min 1 ((m : ℝ≥0∞) * Q {τ}) + (m : ℝ≥0∞) / 2 *
          {τ : T | 2 ≤ (m : ℝ≥0∞) * Q {τ}}.indicator (fun τ => Q {τ}) τ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        exact add_le_add hmin le_rfl
    _ ≤ ∑' τ, (m : ℝ≥0∞) * Q {τ} := by
        refine ENNReal.tsum_le_tsum fun τ => ?_
        by_cases h : 2 ≤ (m : ℝ≥0∞) * Q {τ}
        · rw [Set.indicator_of_mem (by exact h)]
          have h1 : 1 ≤ (m : ℝ≥0∞) * Q {τ} / 2 := by
            rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
            exact h
          have h2 : (m : ℝ≥0∞) / 2 * Q {τ} = (m : ℝ≥0∞) * Q {τ} / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          calc min 1 ((m : ℝ≥0∞) * Q {τ}) + (m : ℝ≥0∞) / 2 * Q {τ}
              ≤ (m : ℝ≥0∞) * Q {τ} / 2 + (m : ℝ≥0∞) * Q {τ} / 2 := by
                rw [h2]
                exact add_le_add ((min_le_left _ _).trans h1) le_rfl
            _ = (m : ℝ≥0∞) * Q {τ} := ENNReal.add_halves _
        · rw [Set.indicator_of_notMem (by exact h), mul_zero, add_zero]
          exact min_le_right _ _
    _ = m := by
        rw [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton, mul_one]

/-- **On an infinite set a finite law has an infinite powered sum at every nonpositive order**:
every point mass is at most the total mass, so its power of order `β ≤ 0` is at least the
positive constant `μ(univ)^β`. -/
theorem StageClock.tsum_rpow_eq_top_of_nonpos {T' : Type*} [MeasurableSpace T'] [Infinite T']
    (μ : MeasureTheory.Measure T') [MeasureTheory.IsFiniteMeasure μ] {β : ℝ} (hβ : β ≤ (0 : ℝ)) : ∑'
    (τ : T'), (μ : Set T' → ENNReal) {τ} ^ β = ⊤ := by
  set M := μ Set.univ with hM
  have hMt : M ≠ ⊤ := measure_ne_top μ _
  have hMβ : M ^ β ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exact hMt h
  have hle : ∀ τ, M ^ β ≤ μ {τ} ^ β := by
    intro τ
    have h1 : μ {τ} ≤ M := measure_mono (Set.subset_univ _)
    have h2 := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 (by linarith : (0 : ℝ) ≤ -β))
    rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h2
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _τ : T', M ^ β := (ENNReal.tsum_const_eq_top_of_ne_zero hMβ).symm
    _ ≤ ∑' τ, μ {τ} ^ β := ENNReal.tsum_le_tsum hle

/-- **A one-sided comparison of critical orders, with finitely many exceptions.** Off a finite
set `S`, on which `ν` has finite point masses, let `φ` be injective with
`c · ν{τ} ≤ μ{φ τ}` for a constant `c ≠ 0`; at every order `β ≤ 0` let a finite powered sum of
`μ` give a finite powered sum of `ν`. Then the critical order of `ν` is at most that of `μ`. -/
theorem StageClock.lawCriticalOrder_le_of_le_mul_of_injOn {T : Type*} {T' : Type*}
    [MeasurableSpace T] [MeasurableSpace T'] {ν : MeasureTheory.Measure T}
    {μ : MeasureTheory.Measure T'} {φ : T → T'} {S : Set T} (hS : S.Finite)
    (hνS : ∀ τ ∈ S, (ν : Set T → ENNReal) {τ} ≠ ⊤) (hφ : Set.InjOn φ Sᶜ) {c : ENNReal}
    (hc : c ≠ (0 : ENNReal))
    (hle : ∀ τ ∉ S, c * (ν : Set T → ENNReal) {τ} ≤ (μ : Set T' → ENNReal) {φ τ})
    (hneg : ∀ β ≤ (0 : ℝ), ∑' (τ : T'), (μ : Set T' → ENNReal) {τ} ^ β ≠ ⊤ →
      ∑' (τ : T), (ν : Set T → ENNReal) {τ} ^ β ≠ ⊤) :
    PricedGrammars.StageClock.lawCriticalOrder ν ≤
    PricedGrammars.StageClock.lawCriticalOrder μ := by
  rw [lawCriticalOrder_eq, lawCriticalOrder_eq]
  refine sInf_le_sInf (Set.image_mono fun β (hμ : ∑' τ, μ {τ} ^ β ≠ ⊤) => ?_)
  change ∑' τ, ν {τ} ^ β ≠ ⊤
  rcases le_or_gt β 0 with hβ | hβ
  · exact hneg β hβ hμ
  set f : T → ℝ≥0∞ := fun τ => ν {τ} ^ β with hf
  have hsplit : ∑' τ, ν {τ} ^ β ≤ ∑' τ, S.indicator f τ + ∑' τ, Sᶜ.indicator f τ := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun τ => le_of_eq ?_
    rw [Set.indicator_self_add_compl_apply]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) hsplit
  · rw [tsum_eq_sum (s := hS.toFinset) fun τ hτ =>
      Set.indicator_of_notMem (by simpa using hτ) f]
    refine ENNReal.sum_ne_top.2 fun τ hτ => ?_
    rw [Set.indicator_of_mem (hS.mem_toFinset.1 hτ)]
    exact ENNReal.rpow_ne_top_of_nonneg hβ.le (hνS τ (hS.mem_toFinset.1 hτ))
  · have hcβ : c ^ β ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hc h
      · linarith
    have hinj : Function.Injective fun x : (Sᶜ : Set T) => φ x :=
      fun x y h => Subtype.ext (hφ x.2 y.2 h)
    have hbound : c ^ β * ∑' τ, Sᶜ.indicator f τ ≤ ∑' τ, μ {τ} ^ β := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' τ, c ^ β * Sᶜ.indicator f τ
          ≤ ∑' τ, Sᶜ.indicator (fun τ => μ {φ τ} ^ β) τ := by
            refine ENNReal.tsum_le_tsum fun τ => ?_
            by_cases hτ : τ ∈ Sᶜ
            · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, hf,
                ← ENNReal.mul_rpow_of_nonneg _ _ hβ.le]
              exact ENNReal.rpow_le_rpow (hle τ hτ) hβ.le
            · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero]
        _ = ∑' x : (Sᶜ : Set T), μ {φ x} ^ β := (tsum_subtype _ _).symm
        _ ≤ ∑' τ, μ {τ} ^ β :=
            ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => μ {y} ^ β
    intro htop
    rw [htop, ENNReal.mul_top hcβ] at hbound
    exact hμ (top_le_iff.1 hbound)

/-- **A one-sided comparison of critical orders through an injective map**: for a finite law `μ`
on an infinite set and an injective `φ` with `c · ν{τ} ≤ μ{φ τ}` for every `τ` and a constant
`c ≠ 0`, the critical order of `ν` is at most that of `μ`. -/
theorem StageClock.lawCriticalOrder_le_of_le_mul_comp {T : Type*} {T' : Type*}
    [MeasurableSpace T] [MeasurableSpace T'] [Infinite T'] {ν : MeasureTheory.Measure T}
    {μ : MeasureTheory.Measure T'} [MeasureTheory.IsFiniteMeasure μ] {φ : T → T'}
    (hφ : Function.Injective φ) {c : ENNReal} (hc : c ≠ (0 : ENNReal))
    (hle : ∀ (τ : T), c * (ν : Set T → ENNReal) {τ} ≤ (μ : Set T' → ENNReal) {φ τ}) :
    PricedGrammars.StageClock.lawCriticalOrder ν ≤
    PricedGrammars.StageClock.lawCriticalOrder μ :=
  lawCriticalOrder_le_of_le_mul_of_injOn Set.finite_empty (fun _ h => absurd h id)
    (hφ.injOn) hc (fun τ _ => hle τ)
    fun _ hβ hμ => absurd (tsum_rpow_eq_top_of_nonpos μ hβ) hμ

end PricedGrammars
