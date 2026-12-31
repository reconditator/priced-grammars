/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.CollisionRepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.Bonferroni
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The heavy head and the head-exact reading of a run in stages

A run draws in stages, stage `i` making `n_i` independent draws from a law `μ_i` on a countable
set of outcomes (derivations) with measurable singletons. The expected coinciding pairs among its
draws, `Σ_i C(n_i, 2)⟨μ_i, μ_i⟩ + Σ_{i<i′} n_i n_{i′}⟨μ_i, μ_{i′}⟩`, overstate its expected
repeats, and the overstatement sits on the heavy outcomes: an outcome drawn `m` times gives
`m(m − 1)/2` pairs but only `m − 1` repeats. This file names

* the *heavy head* `{τ : t ≤ Q(τ)}` of a law at a threshold `t`;
* the *cumulative head* along a sequence of stages: before stage `0` it is empty, and stage `j`
  adds the heads at threshold `1/N_{j+1}` of the laws it read;
* per outcome, the expected coinciding pairs `coll(τ)` (the `Ramp.pairMass`) and
  the expected repeats `rep(τ) = Σ_i n_i a_i − 1 + Π_i (1 − a_i)^{n_i}`
  (`Ramp.repeatMass`);
* the *head-exact total* at a finite head `H`: the expected coinciding pairs of the run with the
  pairs of the outcomes of `H` replaced by their expected repeats, and the *head-exact reading*,
  that total per draw of the run.

## Main definitions

* `Ramp.heavyHead`, `Ramp.heavyHeadFinset` — the heavy head of a law at a
  threshold, as a set and as a finite set.
* `Ramp.cumulativeHead`, `Ramp.stageReadHead` — the cumulative head before a
  stage, and the head at which a stage reads a candidate law.
* `Ramp.repeatMass` — the expected repeats at an outcome, from its mass profile.
* `Ramp.headExactTotal` — `N` times the head-exact reading of a law profile.
* `Ramp.headExactReading` — the head-exact reading of a history extended by a stage.

## Main results

* `Ramp.monotone_cumulativeHead`, `Ramp.heavyHeadFinset_subset_cumulativeHead`
  — once an outcome is in the cumulative head it stays; every head a stage read is in the
  cumulative head of every later stage.
* `Ramp.repeatMass_nonneg`, `Ramp.repeatMass_le_pairMass` — over masses at
  most one, `0 ≤ rep(τ) ≤ coll(τ)`.
* `Ramp.repeatMass_cons_sub_le` — at one outcome, over masses at most one, a further
  stage adds no more expected repeats than coinciding pairs.
* `Ramp.headExactTotal_cons_le` — a further stage adds no more to the head-exact total,
  at any finite head, than to the expected coinciding pairs (every mass of the history and of the
  stage at most one).
* `Ramp.hasSum_repeatMass` — over a profile of probability laws the expected repeats at
  the outcomes add up to the profile's expected repeats `Ramp.profileRepeats`.
* `Ramp.headExactTotal_empty`, `headExactReading_empty` — at the empty head the
  head-exact total is the expected coinciding pairs and the reading is the collision
  measure's reading `RepeatMeasure.reading` at `Ramp.collisionMeasure`.
* `Ramp.headExactTotal_eq_tsum` — over a profile of probability laws the head-exact
  total is the sum over outcomes of the per-outcome terms.
* `Ramp.headExactTotal_antitone` — over a profile of probability laws, a larger head
  gives a smaller total.
* `Ramp.profileRepeats_le_headExactTotal`, and for readings
  `Ramp.reading_exactMeasure_le_headExactReading` — over probability laws, at every
  finite head the head-exact total and reading are at least the expected repeats and the exact
  measure's reading.

## Modeling decisions

* **Histories are law profiles.** As in the repeat-measure interface, a run is read
  through the multiset of its (law, draw count) pairs and an outcome through its mass profile;
  `coll(τ)` is the `pairMass`, so the head-exact total off the head is the `profileCollisions` term
  by term. The head itself is an ARGUMENT: the reading at a head is
  symmetric in the stages, but a head built from the stages' inputs (`cumulativeHead`) is not.
* **Values.** Thresholds and masses are in `ℝ≥0∞`, as a measure's point masses are; the per
  outcome terms, totals and readings are in `ℝ`, as the readings are.
* **The heavy head as a finite set.** `heavyHeadFinset Q t` is the heavy head when that set is
  finite and `∅` otherwise. JUNK VALUE `∅` when the heavy head is infinite.
* **The cumulative head reads the laws a stage read.** `cumulativeHead reads N j` is the head
  before stage `j` (empty before stage `0`); stage `j` ends at the count `N (j + 1)` and adds the
  heavy heads, at the threshold `1/N (j + 1)`, of every law in `reads j`, the finite set of laws
  its stop test read. A candidate `Q` at stage `j` is read at
  `stageReadHead reads N j Q`, the cumulative head united with `Q`'s own head at `1/N (j + 1)`.
  The head is a function of the stage inputs only, never of a draw. Which laws a stage reads is
  decided by a search defined elsewhere; here `reads` is an argument. At `N (j + 1) = 0` the
  threshold is `⊤` and the head of a finite law is empty.
* **Readings per draw.** `headExactReading H F Q m` is the total of the history `F` extended by a
  stage of `m` draws from `Q`, divided by the run's draws, as the `RepeatMeasure.reading`
  is; JUNK VALUE `0` for a run with no draw.
* **Laws read as generated.** Every law here is an input; nothing in this file produces or edits
  a law.

## Scope

The head-exact reading is NOT shown to be a `RepeatMeasure`: the interface
asks for run consistency as an equality over symmetric histories, and a cumulative head depends
on the order of the stages. No per-outcome convex form, gradient bound, union bound, curvature
bound or run-consistency inequality of the head-exact reading is proved here. Finiteness and a
size bound of the heavy head are not stated here, and how its members are found is not modelled.
Certified readings (a computed bracket around a reading under outward rounding) are not
modelled. The comparison with the exact measure holds over probability laws in the history and
the candidate, and is one-sided: no upper bound by the collision measure's reading at a nonempty
head is stated here.

## Tags

heavy head, head-exact reading, collision measure, exact measure, expected repeats, coinciding
pairs
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T]

/-! ### The heavy head -/

/-- **The heavy head** of a law `Q` at a threshold `t`: the outcomes of mass at least `t`,
`{τ : t ≤ Q(τ)}`. -/
def heavyHead (Q : Measure T) (t : ℝ≥0∞) : Set T := {τ | t ≤ Q {τ}}

/-- **The heavy head as a finite set**: the heavy head of `Q` at `t` when it is finite, and `∅`
otherwise. JUNK VALUE `∅` when the heavy head is infinite. -/
noncomputable def heavyHeadFinset (Q : Measure T) (t : ℝ≥0∞) : Finset T :=
  open Classical in if h : (heavyHead Q t).Finite then h.toFinset else ∅

/-! ### The cumulative head -/

section Cumulative

variable [DecidableEq T]

/-- **The cumulative head before stage `j`**, given the finite set `reads i` of laws stage `i`
read and the checkpoints `N` (stage `i` ends at the count `N (i + 1)`): empty before stage `0`,
and stage `j` adds the heavy heads, at the threshold `1/N (j + 1)`, of the laws it read. -/
noncomputable def cumulativeHead (reads : ℕ → Finset (Measure T)) (N : ℕ → ℕ) : ℕ → Finset T
  | 0 => ∅
  | j + 1 => cumulativeHead reads N j ∪
      (reads j).biUnion fun Q => heavyHeadFinset Q (N (j + 1) : ℝ≥0∞)⁻¹

/-- **The head at which stage `j` reads a candidate law `Q`**: the cumulative head before the stage
united with the heavy head of `Q` at the threshold `1/N (j + 1)`, `N (j + 1)` the count at which the
stage ends. -/
noncomputable def stageReadHead (reads : ℕ → Finset (Measure T)) (N : ℕ → ℕ) (j : ℕ)
    (Q : Measure T) : Finset T :=
  cumulativeHead reads N j ∪ heavyHeadFinset Q (N (j + 1) : ℝ≥0∞)⁻¹

variable (reads : ℕ → Finset (Measure T)) (N : ℕ → ℕ)

@[simp]
lemma cumulativeHead_zero : cumulativeHead reads N 0 = ∅ := rfl

lemma cumulativeHead_succ (j : ℕ) :
    cumulativeHead reads N (j + 1) = cumulativeHead reads N j ∪
      (reads j).biUnion fun Q => heavyHeadFinset Q (N (j + 1) : ℝ≥0∞)⁻¹ := rfl

/-- **Once in the head, always in the head**: the cumulative head grows with the stage. -/
theorem monotone_cumulativeHead : Monotone (cumulativeHead reads N) :=
  monotone_nat_of_le_succ fun j => by
    rw [cumulativeHead_succ]
    exact Finset.subset_union_left

/-- **Every head a stage read is in the cumulative head of every later stage.** -/
theorem heavyHeadFinset_subset_cumulativeHead {i j : ℕ} (hij : i < j) {Q : Measure T}
    (hQ : Q ∈ reads i) :
    heavyHeadFinset Q (N (i + 1) : ℝ≥0∞)⁻¹ ⊆ cumulativeHead reads N j := by
  have h1 : heavyHeadFinset Q (N (i + 1) : ℝ≥0∞)⁻¹ ⊆ cumulativeHead reads N (i + 1) :=
    (Finset.subset_biUnion_of_mem (fun Q => heavyHeadFinset Q (N (i + 1) : ℝ≥0∞)⁻¹) hQ).trans
      Finset.subset_union_right
  exact h1.trans (monotone_cumulativeHead reads N (Nat.succ_le_of_lt hij))

lemma cumulativeHead_subset_stageReadHead (j : ℕ) (Q : Measure T) :
    cumulativeHead reads N j ⊆ stageReadHead reads N j Q :=
  Finset.subset_union_left

/-- A law stage `j` reads has its whole head in the next cumulative head. -/
lemma stageReadHead_subset_cumulativeHead_succ (j : ℕ) {Q : Measure T} (hQ : Q ∈ reads j) :
    stageReadHead reads N j Q ⊆ cumulativeHead reads N (j + 1) :=
  Finset.union_subset (monotone_cumulativeHead reads N (Nat.le_succ j))
    (heavyHeadFinset_subset_cumulativeHead reads N (Nat.lt_succ_self j) hQ)

end Cumulative

/-! ### Expected repeats at an outcome -/

/-- **The expected repeats at an outcome**, read from its mass profile `(a_i, n_i)`:
`rep(τ) = Σ_i n_i a_i − 1 + Π_i (1 − a_i)^{n_i}`, the expected number of draws equal to `τ` less
one, plus the probability that no draw is `τ` (that is, the expected value of `(m − 1)⁺`, `m` the
number of draws equal to `τ`, for masses at most one). -/
noncomputable def repeatMass (h : Multiset (ℝ≥0∞ × ℕ)) : ℝ :=
  profileHits h - 1 + (profileMiss h).toReal

@[simp]
lemma repeatMass_zero : repeatMass 0 = 0 := by
  simp [repeatMass, profileHits, profileMiss]

/-- **The expected repeats at an outcome are nonnegative**, over masses at most one. -/
lemma repeatMass_nonneg {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) : 0 ≤ repeatMass h := by
  have := one_sub_toReal_profileMiss_le hh
  rw [repeatMass]
  linarith

/-- **An outcome repeats no more than it collides**: over masses `a_i` at most one, `n_i` draws
each, `Σ_i n_i a_i − 1 + Π_i (1 − a_i)^{n_i} ≤ Σ_i C(n_i, 2) a_i² + Σ_{i<i′} n_i n_{i′} a_i a_{i′}`
(an outcome drawn `m` times gives `m − 1` repeats and `m(m − 1)/2` pairs). -/
theorem repeatMass_le_pairMass {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) :
    repeatMass h ≤ pairMass h := by
  induction h using Multiset.induction_on with
  | empty => simp
  | cons x h ih =>
    have hx : x.1 ≤ 1 := hh x (Multiset.mem_cons_self _ _)
    have hh' : IsMassProfile h := fun y hy => hh y (Multiset.mem_cons_of_mem hy)
    have ih := ih hh'
    have hu := one_sub_toReal_profileMiss_le hh'
    have hS := profileHits_nonneg h
    have hM0 : 0 ≤ (profileMiss h).toReal := ENNReal.toReal_nonneg
    have hM1 := toReal_profileMiss_le_one h
    have ha0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
    have ha1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    have hP1 : (1 - x.1.toReal) ^ x.2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hb : 1 - (x.2 : ℝ) * x.1.toReal ≤ (1 - x.1.toReal) ^ x.2 := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -x.1.toReal by linarith) x.2
    have hB := one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq ha0 ha1 x.2
    rw [repeatMass] at ih ⊢
    rw [pairMass_cons, profileHits_cons, profileMiss_cons, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one]
    have hC : (0 : ℝ) ≤ (x.2.choose 2 : ℝ) * x.1.toReal ^ 2 := by positivity
    rcases le_total (profileHits h) 1 with hS1 | hS1
    · nlinarith [mul_nonneg (sub_nonneg.2 hS1) (sub_nonneg.2 hb),
        mul_nonneg (sub_nonneg.2 hS1) (sub_nonneg.2 hB),
        mul_nonneg (sub_nonneg.2 hP1) (by linarith : (0 : ℝ) ≤ (profileMiss h).toReal -
          (1 - profileHits h)), mul_nonneg hS hC]
    · have hna : (0 : ℝ) ≤ x.2 * x.1.toReal := by positivity
      nlinarith [mul_nonneg hna (sub_nonneg.2 hS1), mul_nonneg (sub_nonneg.2 hP1) hM0]

variable [MeasurableSingletonClass T] [Countable T]

/-- **The expected repeats at the outcomes add up to the expected repeats of the profile**, over a
profile of probability laws: `Σ_τ rep(τ) = N − E U`. -/
theorem hasSum_repeatMass {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    HasSum (fun τ => repeatMass (massProfile p τ)) (profileRepeats p) := by
  obtain ⟨ι, F, rfl⟩ := exists_lawProfile_eq p
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := fun k hk =>
    hp _ (Multiset.mem_map_of_mem _ hk)
  have hhits : HasSum (fun τ => profileHits (massProfile F.lawProfile τ)) (F.drawCount : ℝ) := by
    simp_rw [profileHits_massProfile_lawProfile]
    rw [DrawFamily.drawCount_eq, Nat.cast_sum]
    refine hasSum_sum fun k hk => ?_
    have := hF k hk
    simpa using (RepeatPenalty.hasSum_toReal_measure_singleton (F.law k)).mul_left
      (F.count k : ℝ)
  have hne : ∀ τ, 1 - F.missProb τ ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hdist : HasSum (fun τ => 1 - (profileMiss (massProfile F.lawProfile τ)).toReal)
      F.expectedDistinct.toReal := by
    have hE := F.expectedDistinct_ne_top hF
    rw [DrawFamily.expectedDistinct_eq] at hE ⊢
    rw [ENNReal.tsum_toReal_eq hne]
    have hs := ENNReal.summable_toReal hE
    refine (hs.hasSum).congr_fun fun τ => ?_
    rw [profileMiss_massProfile_lawProfile, ENNReal.toReal_sub_of_le (F.missProb_le_one τ)
      ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [profileRepeats_lawProfile]
  refine (hhits.sub hdist).congr_fun fun τ => ?_
  simp only [repeatMass]
  ring

/-! ### The head-exact total and reading -/

/-- **The head-exact total of a law profile at a finite head `H`**: the expected coinciding pairs of
the profile with the pairs of the outcomes of `H` replaced by their expected repeats,
`Σ_i C(n_i, 2)⟨μ_i, μ_i⟩ + Σ_{i<i′} n_i n_{i′}⟨μ_i, μ_{i′}⟩ − Σ_{τ∈H} coll(τ) + Σ_{τ∈H} rep(τ)` (`N`
times the head-exact reading, `N` the profile's draws). Here `n_i` is the number of draws from the
law `μ_i`, and `coll(τ)` and `rep(τ)` are the expected coinciding pairs and the expected repeats at
`τ`. -/
noncomputable def headExactTotal (H : Finset T) (p : Multiset (Measure T × ℕ)) : ℝ :=
  profileCollisions p - ∑ τ ∈ H, pairMass (massProfile p τ) +
    ∑ τ ∈ H, repeatMass (massProfile p τ)

omit [MeasurableSingletonClass T] [Countable T] in
/-- The head-exact total at a finite head `H` is the expected coinciding pairs plus the head's
change `Σ_{τ∈H} (rep(τ) − coll(τ))`, `rep(τ)` the expected repeats and `coll(τ)` the expected
coinciding pairs at `τ`. -/
lemma headExactTotal_eq_add (H : Finset T) (p : Multiset (Measure T × ℕ)) :
    headExactTotal H p =
      profileCollisions p +
        ∑ τ ∈ H, (repeatMass (massProfile p τ) - pairMass (massProfile p τ)) := by
  rw [headExactTotal, Finset.sum_sub_distrib]
  ring

omit [MeasurableSingletonClass T] [Countable T] in
/-- **At the empty head the head-exact total is the expected coinciding pairs.** -/
@[simp]
lemma headExactTotal_empty (p : Multiset (Measure T × ℕ)) :
    headExactTotal ∅ p = profileCollisions p := by
  simp [headExactTotal]

section Decidable

variable [DecidableEq T]

/-- **The head-exact total outcome by outcome**: over a profile of probability laws it is the sum
over the outcomes `τ` of the expected repeats `rep(τ)` on the head and of the expected coinciding
pairs `coll(τ)` off it. -/
theorem headExactTotal_eq_tsum (H : Finset T) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) :
    headExactTotal H p = ∑' τ, if τ ∈ H then repeatMass (massProfile p τ)
      else pairMass (massProfile p τ) := by
  set g : T → ℝ := fun τ => if τ ∈ H then
    repeatMass (massProfile p τ) - pairMass (massProfile p τ) else 0
  have hg : ∀ τ ∉ H, g τ = 0 := fun τ hτ => if_neg hτ
  have hsplit : (fun τ => if τ ∈ H then repeatMass (massProfile p τ)
      else pairMass (massProfile p τ)) = fun τ => pairMass (massProfile p τ) + g τ := by
    funext τ
    simp only [g]
    split_ifs <;> ring
  rw [hsplit, Summable.tsum_add (summable_pairMass hp) (summable_of_ne_finset_zero hg),
    tsum_eq_sum hg, headExactTotal_eq_add, profileCollisions]
  congr 1
  exact Finset.sum_congr rfl fun τ hτ => by simp only [g, if_pos hτ]

/-- The outcome terms of the head-exact total are summable over a profile of probability laws. -/
lemma summable_headExactTerm (H : Finset T) {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    Summable fun τ => if τ ∈ H then repeatMass (massProfile p τ)
      else pairMass (massProfile p τ) := by
  refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => ?_) (summable_pairMass hp)
  · split_ifs
    · exact repeatMass_nonneg (hp.isMassProfile τ)
    · exact pairMass_nonneg _
  · split_ifs
    · exact repeatMass_le_pairMass (hp.isMassProfile τ)
    · exact le_rfl

end Decidable

omit [MeasurableSingletonClass T] [Countable T] in
/-- **A larger head gives a smaller head-exact total**, over a profile of probability laws. -/
theorem headExactTotal_antitone {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    {H H' : Finset T} (hHH' : H ⊆ H') : headExactTotal H' p ≤ headExactTotal H p := by
  classical
  rw [headExactTotal_eq_add, headExactTotal_eq_add, ← Finset.sum_sdiff hHH']
  have : ∑ τ ∈ H' \ H, (repeatMass (massProfile p τ) - pairMass (massProfile p τ)) ≤ 0 :=
    Finset.sum_nonpos fun τ _ => sub_nonpos.2 (repeatMass_le_pairMass (hp.isMassProfile τ))
  linarith

/-- **The head-exact total dominates the expected repeats**, over a profile `p` of probability laws:
`N − E U ≤ headExactTotal H p` at every finite head `H`, `N` the draws and `E U` the expected number
of distinct outcomes. -/
theorem profileRepeats_le_headExactTotal (H : Finset T) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) : profileRepeats p ≤ headExactTotal H p := by
  classical
  rw [headExactTotal_eq_tsum H hp, ← (hasSum_repeatMass hp).tsum_eq]
  refine (hasSum_repeatMass hp).summable.tsum_le_tsum (fun τ => ?_) (summable_headExactTerm H hp)
  split_ifs
  · exact le_rfl
  · exact repeatMass_le_pairMass (hp.isMassProfile τ)

section Readings

variable {κ : Type*}

/-- **The head-exact reading** at a finite head `H` of the run made of the history `F` and a stage
of `m` draws from `Q`: the head-exact total of the run per draw of the run,
`ℛ(N; Q) = N⁻¹ [E[coll_N] − Σ_{τ∈H} coll(τ) + Σ_{τ∈H} rep(τ)]`. JUNK VALUE `0` for a run with no
draw. -/
noncomputable def headExactReading (H : Finset T) (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) :
    ℝ :=
  headExactTotal H (F.extend Q m).lawProfile / (F.extend Q m).drawCount

/-- **At the empty head the head-exact reading is the collision measure's reading.** -/
@[simp]
theorem headExactReading_empty (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) :
    headExactReading ∅ F Q m = collisionMeasure.reading F Q m := by
  simp only [headExactReading, headExactTotal_empty, RepeatMeasure.reading,
    RepeatMeasure.runReading, RepeatMeasure.total]
  rfl

variable {F : DrawFamily T κ}

omit [MeasurableSingletonClass T] [Countable T] in
lemma isLawProfile_lawProfile_extend (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    IsLawProfile (F.extend Q m).lawProfile := by
  rw [DrawFamily.lawProfile_extend]
  exact (isLawProfile_lawProfile hF).cons Q m

/-- **The head-exact reading dominates the exact measure's reading** (for a run of at least one draw
its expected repeat fraction, `reading_exactMeasure`), at every finite head, with probability laws
throughout. -/
theorem reading_exactMeasure_le_headExactReading
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (H : Finset T) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    exactMeasure.reading F Q m ≤ headExactReading H F Q m := by
  simp only [headExactReading, RepeatMeasure.reading, RepeatMeasure.runReading,
    RepeatMeasure.total]
  exact div_le_div_of_nonneg_right
    (profileRepeats_le_headExactTotal H (isLawProfile_lawProfile_extend hF Q m))
    (Nat.cast_nonneg _)

/-- **A stage adds no more expected repeats than coinciding pairs** at one derivation: for a mass
profile of masses at most one and a stage `x` of mass at most one,
`rep(x :: h) − rep(h) ≤ coll(x :: h) − coll(h)`, `h` the mass profile, `rep` its expected repeats
and `coll` its expected coinciding pairs. -/
theorem repeatMass_cons_sub_le {h : Multiset (ENNReal × ℕ)}
    (hh : PricedGrammars.Ramp.IsMassProfile h) {x : ENNReal × ℕ}
    (hx : x.1 ≤ (1 : ENNReal)) : PricedGrammars.Ramp.repeatMass (x ::ₘ h) -
    PricedGrammars.Ramp.repeatMass h ≤
    PricedGrammars.Ramp.pairMass (x ::ₘ h) -
    PricedGrammars.Ramp.pairMass h := by
  have ha0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
  have ha1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  have hb := one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq ha0 ha1 x.2
  have hmiss0 : 0 ≤ (profileMiss h).toReal := ENNReal.toReal_nonneg
  have hmiss1 := toReal_profileMiss_le_one h
  have hhits := one_sub_toReal_profileMiss_le hh
  have hn : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ x.2.choose 2 := Nat.cast_nonneg _
  rw [repeatMass, repeatMass, profileHits_cons, profileMiss_cons, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one,
    pairMass_cons]
  nlinarith [mul_le_mul_of_nonneg_left hb hmiss0, mul_nonneg (mul_nonneg hn ha0)
    (sub_nonneg.2 hhits), mul_nonneg (mul_nonneg hc (sq_nonneg x.1.toReal)) (sub_nonneg.2 hmiss1)]

/-- **A stage adds no more to the head-exact total than to the coinciding pairs**: at every finite
head `H`, for a history profile and a stage law all of whose masses are at most one,
`hET_H((Q, m) :: p) ≤ hET_H(p) + (coll((Q, m) :: p) − coll(p))`, `hET_H` the head-exact total and
`coll` the expected coinciding pairs, `p` the history profile and `(Q, m)` the stage of `m` draws
from `Q`. -/
theorem headExactTotal_cons_le {T : Type*} [MeasurableSpace T] (H : Finset T)
    {p : Multiset (MeasureTheory.Measure T × ℕ)}
    (hp : ∀ (τ : T), PricedGrammars.Ramp.IsMassProfile
      (PricedGrammars.Ramp.massProfile p τ))
    {Q : MeasureTheory.Measure T} (hQ : ∀ (τ : T), (Q : Set T → ENNReal) {τ} ≤ (1 : ENNReal))
    (m : ℕ) : PricedGrammars.Ramp.headExactTotal H ((Q, m) ::ₘ p) ≤
    PricedGrammars.Ramp.headExactTotal H p +
    (PricedGrammars.Ramp.profileCollisions ((Q, m) ::ₘ p) -
    PricedGrammars.Ramp.profileCollisions p) := by
  have hmp : ∀ τ, massProfile ((Q, m) ::ₘ p) τ = (Q {τ}, m) ::ₘ massProfile p τ := fun τ => by
    simp [massProfile]
  have hterm : ∑ τ ∈ H, (repeatMass (massProfile ((Q, m) ::ₘ p) τ) -
      pairMass (massProfile ((Q, m) ::ₘ p) τ)) ≤
      ∑ τ ∈ H, (repeatMass (massProfile p τ) - pairMass (massProfile p τ)) := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [hmp]
    have := repeatMass_cons_sub_le (hp τ) (x := (Q {τ}, m)) (hQ τ)
    linarith
  rw [headExactTotal_eq_add, headExactTotal_eq_add]
  linarith

end Readings

end Ramp

end PricedGrammars
