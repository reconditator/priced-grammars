/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Sweep.RepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The floor of the reading of a stage, over any repeat measure

A run draws in stages; a stage of `m` independent draws from a candidate law `Q` is added to a
history `F` of earlier draws (a family of probability laws with draw counts, `N_F` draws in all).
A repeat measure `ℛ` (`RepeatMeasure`) reads the run through the stage as
`ℛ(N; Q) = (h + m·ℛ_st(Q)) / N`, `N = N_F + m`, where `h = N_F·ℛ(N_F)` is the history's total and
`ℛ_st(Q)` the stage part. The stage part is nonnegative, so `ℛ(N; Q) ≥ h/N` for every candidate
law: the *floor* of the reading.

The floor is the infimum over the class-invariant family of the base when the sizes carrying base
mass are unbounded. The union ceiling bounds the per-derivation gradient by the history's expected
hits on the derivation plus `(m − 1)` times the candidate mass, so a candidate whose point masses
are all at most `ε` has stage part at most `ε·(N_F + m − 1)`. Members of the family spreading their
mass evenly over `K` size classes have point masses at most `1/K`, lie in every truncated family
from some level on, and bring the reading within `O(1/K)` of the floor: the floor is the greatest
lower bound over the family and the limit of the infima over its truncations.

For the derivations of a grammar: a start that reaches a cyclic component has derivations of
arbitrarily large size, and a strictly positive subcritical base charges each of them, so the sizes
carrying base mass are unbounded.

## Main results

* `RepeatMeasure.integral_gradient_le_mul` — one term of the stage part is at most
  `q·(Σ_i n_i μ_i(τ) + (m − 1)·q)` at candidate mass `q ∈ [0, 1]`, over a mass profile of masses at
  most one.
* `RepeatMeasure.stagePart_le_of_measure_singleton_le` — a candidate with every point
  mass (read in `ℝ`) at most `ε` has stage part at most `ε·(N_F + (m − 1))`; countable outcomes
  with measurable singletons, a history of probability laws.
* `RepeatMeasure.div_le_reading` — the floor `h/N ≤ ℛ(N; Q)` for every probability law `Q`;
  `reading_le_div_add_stagePart` — `ℛ(N; Q) ≤ h/N + ℛ_st(Q)` for such a `Q`; both over a history of
  probability laws.
* `Ramp.exists_isMember_reading_lt` — with unbounded sizes of positive base mass, members
  of the size family in every truncated family from a level on with reading below `h/N + ε`.
* `Ramp.isGLB_reading_isMember`, `Ramp.tendsto_sInf_reading_isMember` — the floor
  is the greatest lower bound of the readings over the family and the limit of the infima over its
  truncations, with unbounded sizes of positive base mass.
* `Skeleton.reading_floor_of_derivations` — the statements for the derivations of a
  productive grammar with a proper, strictly positive, subcritical base, at stage `j` of any
  checkpoint sequence, the infimum clauses when a cyclic component is reachable from the start.

## Modeling decisions

* **Any repeat measure.** Every statement takes an arbitrary `RepeatMeasure` and uses
  only its interface: run consistency (`reading_eq`), the nonnegative stage part and the union
  ceiling (the history's union bound and the curvature bound).
* **The floor is read in `ℝ`.** `h` is `R.total F`, the history's run total `N_F·ℛ(N_F)` (`0` for
  the empty history), and the denominator is `N_F + m`, the draws of the run through the stage, as
  in `reading_eq`; at stage `j` of a checkpoint sequence it is the checkpoint `N (j + 1)`.
* **Infima as stated.** The infimum over the untruncated family is an `IsGLB` statement; over the
  family truncated at `J : ℕ` it is `sInf` of the image, which is nonempty (the base is a member)
  and bounded below by the floor.
* **Unbounded sizes.** The spreading needs infinitely many sizes of positive base mass; the
  hypothesis is `{n | P (sz ⁻¹' {n}) ≠ 0}.Infinite`. The spread members are those of
  `ClassInvariantLaw.exists_isMember_truncatedSize_measure_singleton_le`.
* **Laws named, not built.** The spread members NAME laws of the family by their factor; nothing
  here forms a generator's law or edits a probability.

## Scope

A lower bound on the reading of an added stage for every candidate law, an upper bound for
candidates of small point masses, and the value of the infimum of the reading over the family and
its truncations when sizes of positive base mass are unbounded. The floor is not shown strict here,
nothing here decides whether a least-reading projection exists, nothing bounds the reading of the
stage laws of a sweep, and nothing treats bounded sizes (the acyclic case).

## Tags

repeat measure, reading, stage part, union ceiling, infimum, class-invariant family, truncation,
cyclic reach
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy ClassInvariantLaw

end Ramp

section

open Ramp
open Occupancy ClassInvariantLaw

namespace RepeatMeasure

variable {T : Type*} [MeasurableSpace T] (R : RepeatMeasure T)

/-! ### The stage part of a candidate of small point masses -/

/-- **One term of the stage part under the union ceiling**: at candidate mass `q ∈ [0, 1]`,
`∫_0^q φ_τ ≤ q·(Σ_i n_i μ_i(τ) + (m − 1)·q)`, `φ_τ` the gradient at a stage of `m` draws. Here the
masses of the history's profile are at most one. -/
lemma integral_gradient_le_mul {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..q, R.gradient h m u ≤ q * (profileHits h + ((m - 1 : ℕ) : ℝ) * q) := by
  have hle : ∫ u in (0 : ℝ)..q, R.gradient h m u ≤
      ∫ _ in (0 : ℝ)..q, (profileHits h + ((m - 1 : ℕ) : ℝ) * q) :=
    intervalIntegral.integral_mono_on hq0 (R.intervalIntegrable_gradient h m hq0 hq1)
      intervalIntegrable_const fun u hu =>
        (R.union_ceiling hh m hu.1 (hu.2.trans hq1)).trans (by gcongr; exact hu.2)
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle

variable {κ : Type*} {F : DrawFamily T κ}

/-- **A candidate of small point masses has a small stage part**: if every point mass of `Q`, read
in `ℝ`, is at most `ε`, then `ℛ_st(Q) ≤ ε·(N_F + (m − 1))` against a history of probability laws,
`N_F` its draws and `m` the draws of the stage. Here `Q` is a probability law. -/
theorem stagePart_le_of_measure_singleton_le [MeasurableSingletonClass T] [Countable T]
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] {ε : ℝ} (hQ : ∀ τ, (Q {τ}).toReal ≤ ε) :
    R.stagePart F m Q ≤ ε * (F.drawCount + ((m - 1 : ℕ) : ℝ)) := by
  set hits : T → ℝ := fun τ => ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal
    with hhits_def
  have hhits : HasSum hits (F.drawCount : ℝ) := by
    have := hasSum_sum (s := F.stages) (fun k hk =>
      have := hF k hk
      (RepeatPenalty.hasSum_toReal_measure_singleton (F.law k)).mul_left (F.count k : ℝ))
    simpa [DrawFamily.drawCount_eq, Nat.cast_sum] using this
  have hQs := RepeatPenalty.hasSum_toReal_measure_singleton Q
  have hlp := isLawProfile_lawProfile hF
  have hterm : ∀ τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, R.gradient (massProfile F.lawProfile τ) m u ≤
      ε * hits τ + (ε * ((m - 1 : ℕ) : ℝ)) * (Q {τ}).toReal := by
    intro τ
    have hq0 : 0 ≤ (Q {τ}).toReal := ENNReal.toReal_nonneg
    have hq1 := toReal_measure_singleton_le_one Q τ
    have hb := R.integral_gradient_le_mul (hlp.isMassProfile τ) m hq0 hq1
    rw [profileHits_massProfile_lawProfile] at hb
    have hh0 : 0 ≤ hits τ := Finset.sum_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have hm0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine hb.trans ?_
    rw [mul_add]
    have e1 : (Q {τ}).toReal * hits τ ≤ ε * hits τ := mul_le_mul_of_nonneg_right (hQ τ) hh0
    have e2 : (Q {τ}).toReal * (((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal) ≤
        ε * ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal := by
      have := mul_le_mul_of_nonneg_right (hQ τ) (mul_nonneg hm0 hq0)
      linarith
    exact add_le_add e1 e2
  have hsum := (hhits.mul_left ε).add (hQs.mul_left (ε * ((m - 1 : ℕ) : ℝ)))
  calc R.stagePart F m Q
      = ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, R.gradient (massProfile F.lawProfile τ) m u := rfl
    _ ≤ ∑' τ, (ε * hits τ + (ε * ((m - 1 : ℕ) : ℝ)) * (Q {τ}).toReal) :=
        (R.summable_stagePartOf hlp m Q).tsum_le_tsum hterm hsum.summable
    _ = ε * (F.drawCount + ((m - 1 : ℕ) : ℝ)) := by rw [hsum.tsum_eq]; ring

/-! ### The floor of the reading -/

/-- **The floor of the reading**: `h/N ≤ ℛ(N; Q)` for every probability law `Q`, `h` the history's
total and `N = N_F + m`, `N_F` the history's draws, the stage part being nonnegative. Here the laws
of the history are probability laws. -/
theorem div_le_reading (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    R.total F / ((F.drawCount : ℝ) + m) ≤ R.reading F Q m := by
  rw [R.reading_eq hF Q m]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (R.stagePart_nonneg hF m Q)))
    (by positivity)

/-- **The reading exceeds its floor by at most the stage part**: `ℛ(N; Q) ≤ h/N + ℛ_st(Q)`, `h` the
history's total and `N = N_F + m`, `N_F` the history's draws. Here the candidate `Q` and the laws of
the history are probability laws. -/
theorem reading_le_div_add_stagePart (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    R.reading F Q m ≤ R.total F / ((F.drawCount : ℝ) + m) + R.stagePart F m Q := by
  rw [R.reading_eq hF Q m, add_div]
  have hst := R.stagePart_nonneg hF m Q
  have hD : (0 : ℝ) ≤ F.drawCount := Nat.cast_nonneg _
  gcongr
  exact div_le_of_le_mul₀ (by positivity) hst (by nlinarith)

end RepeatMeasure

end

namespace Ramp

open Occupancy ClassInvariantLaw

/-! ### The floor is the infimum over the family -/

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **Members near the floor**: with unbounded sizes of positive base mass, for every `ε > 0` some
member of the size family, in every truncated family from a level `J₀` on, gives the run a reading
below `h/N + ε`, `h` the history's total and `N = N_F + m`, `N_F` the history's draws. Here the base
and the laws of the history are probability laws. -/
theorem exists_isMember_reading_lt (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (hunb : {n | P (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∃ Q : Measure T, (∀ J : ℕ, J₀ ≤ J → ClassInvariantLaw.IsMember P (truncatedSize sz J)
        Q) ∧
      R.reading F Q m < R.total F / ((F.drawCount : ℝ) + m) + ε := by
  have hD : (0 : ℝ) ≤ (F.drawCount : ℝ) + m := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (((F.drawCount : ℝ) + m) / ε)
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg hD hε.le) hK
  obtain ⟨J₀, Q, hmem, hQ⟩ :=
    exists_isMember_truncatedSize_measure_singleton_le P sz hunb K
  have hQp : IsProbabilityMeasure Q
      := (ClassInvariantLaw.IsMember.isProbabilityMeasure (hmem J₀
      le_rfl))
  refine ⟨J₀, Q, hmem, ?_⟩
  have hKt : (K : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hK0.ne')
  have hQ' : ∀ τ, (Q {τ}).toReal ≤ (K : ℝ)⁻¹ := fun τ => by
    have := ENNReal.toReal_mono hKt (hQ τ)
    rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
  have hst := R.stagePart_le_of_measure_singleton_le hF m Q hQ'
  have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (Nat.sub_le m 1)
  have hst' : R.stagePart F m Q ≤ (K : ℝ)⁻¹ * ((F.drawCount : ℝ) + m) :=
    hst.trans (by gcongr)
  have hlt : (K : ℝ)⁻¹ * ((F.drawCount : ℝ) + m) < ε := by
    rw [inv_mul_lt_iff₀ hK0]
    have := (div_lt_iff₀ hε).1 hK
    linarith
  have hr := R.reading_le_div_add_stagePart hF Q m
  linarith

/-- **The floor is the infimum over the family**: with unbounded sizes of positive base mass, `h/N`
is the greatest lower bound of the readings `ℛ(N; Q)` of the members of the size family (read over
`truncatedSize sz ⊤`), `h` the history's total and `N = N_F + m`, `N_F` the history's draws. Here
the base and the laws of the history are probability laws. -/
theorem isGLB_reading_isMember (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (hunb : {n | P (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) :
    IsGLB ((fun Q => R.reading F Q m) '' {Q | ClassInvariantLaw.IsMember P (truncatedSize sz ⊤) Q})
      (R.total F / ((F.drawCount : ℝ) + m)) := by
  refine ⟨?_, fun b hb => le_of_forall_pos_lt_add fun ε hε => ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
    exact R.div_le_reading hF Q m
  · obtain ⟨J₀, Q, hmem, hlt⟩ := exists_isMember_reading_lt P sz hunb R F hF m hε
    have hQ : ClassInvariantLaw.IsMember P (truncatedSize sz ⊤) Q :=
      (isMember_truncatedSize_top_iff P sz Q).2
          (ClassInvariantLaw.IsMember.of_truncatedSize (hmem J₀ le_rfl))
    exact lt_of_le_of_lt (hb ⟨Q, hQ, rfl⟩) hlt

/-- **The infima over the truncated families tend to the floor**: with unbounded sizes of positive
base mass, the infimum of the readings `ℛ(N; Q)` over the members `Q` of the size family truncated
at `J` tends to `h/N` as `J → ∞`, `h` the history's total and `N = N_F + m`, `N_F` the history's
draws. Here the base and the laws of the history are probability laws. -/
theorem tendsto_sInf_reading_isMember (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (hunb : {n | P (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) :
    Tendsto (fun J : ℕ => sInf ((fun Q => R.reading F Q m) ''
        {Q | ClassInvariantLaw.IsMember P (truncatedSize sz J) Q})) atTop
      (𝓝 (R.total F / ((F.drawCount : ℝ) + m))) := by
  have hlow : ∀ J : ℕ, ∀ r ∈ (fun Q => R.reading F Q m) ''
      {Q | ClassInvariantLaw.IsMember P (truncatedSize sz J) Q}, R.total F / ((F.drawCount : ℝ) + m)
          ≤ r := by
    rintro J _ ⟨Q, hQ, rfl⟩
    have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
    exact R.div_le_reading hF Q m
  have hne : ∀ J : ℕ, ((fun Q => R.reading F Q m) ''
      {Q | ClassInvariantLaw.IsMember P (truncatedSize sz J) Q}).Nonempty :=
    fun J => ⟨_, P, isMember_self P _, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun J =>
    lt_of_lt_of_le ha (le_csInf (hne J) (hlow J)), fun b hb => ?_⟩
  obtain ⟨J₀, Q, hmem, hlt⟩ := exists_isMember_reading_lt P sz hunb R F hF m (sub_pos.2 hb)
  refine eventually_atTop.2 ⟨J₀, fun J hJ => ?_⟩
  calc sInf ((fun Q => R.reading F Q m) '' {Q | ClassInvariantLaw.IsMember P (truncatedSize sz J)
      Q})
      ≤ R.reading F Q m := csInf_le ⟨_, hlow J⟩ ⟨Q, hmem J hJ, rfl⟩
    _ < b := by linarith

end Ramp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The floor of the reading at a stage of a run on the derivations.** On a productive grammar
with a proper, strictly positive, subcritical base, for any repeat measure and any checkpoint
sequence `N` (no slack needed): every law of stage `j` gives the run through the stage a reading at
least `h / N (j + 1)`, `h` the total of the stages before it; and when a cyclic component is
reachable from the start, `h / N (j + 1)` is the infimum of the reading over the size family (the
size is the node count) and the limit of its infima over the families truncated at `J`. -/
theorem reading_floor_of_derivations (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    {N : ℕ → ℕ} (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : DrawFamily (G.Derivation s) (Fin j)) (hhist : hist = earlierStages N law j)
    (nj : ℕ) (hnj : nj = stageDrawCount N (N (j + 1)) j) :
    (∀ Q : ProbabilityMeasure (G.Derivation s),
      R.total hist / (N (j + 1) : ℝ) ≤ R.reading hist (Q : Measure (G.Derivation s)) nj) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      IsGLB ((fun Q => R.reading hist Q nj) ''
          {Q | ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (truncatedSize DerivationLaw.nodeCount ⊤) Q})
        (R.total hist / (N (j + 1) : ℝ)) ∧
      Tendsto (fun J : ℕ => sInf ((fun Q => R.reading hist Q nj) ''
          {Q | ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (truncatedSize DerivationLaw.nodeCount J) Q}))
        atTop (𝓝 (R.total hist / (N (j + 1) : ℝ)))) := by
  subst hhist hnj
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have htot : ((earlierStages N law j).drawCount : ℝ) + (stageDrawCount N (N (j + 1)) j : ℕ) =
      (N (j + 1) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) (stageDrawCount_add_drawCount_earlierStages N law j)
    push_cast at this
    linarith
  rw [← htot]
  refine ⟨fun Q => R.div_le_reading hF (Q : Measure (G.Derivation s)) _, fun hcyc => ?_⟩
  have hunb : {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠
      0}.Infinite := by
    rw [hPm]
    exact G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub
  exact ⟨Ramp.isGLB_reading_isMember (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount hunb R (earlierStages N law j) hF _,
    Ramp.tendsto_sInf_reading_isMember (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount hunb R (earlierStages N law j) hF _⟩

end Skeleton

end PricedGrammars
