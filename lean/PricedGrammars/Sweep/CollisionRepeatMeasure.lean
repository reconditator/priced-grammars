/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.DrawFamilyCollision
public import PricedGrammars.Sweep.ExactRepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The collision measure: the expected coinciding pairs as a repeat measure

A run draws in stages, stage `i` making `n_i` independent draws from a law `μ_i` on a countable
set of outcomes with measurable singletons. The expected number of coinciding pairs among its
`N` draws is `E[coll_N] = Σ_i C(n_i, 2)⟨μ_i, μ_i⟩ + Σ_{i<j} n_i n_j ⟨μ_i, μ_j⟩`, `⟨μ, ν⟩` the cross
collision mass `Σ_τ μ(τ) ν(τ)`. This file shows that `E[coll_N]/N` is a repeat measure
(`RepeatMeasure`): the *collision measure*, with per-derivation gradient
`φ_τ(q) = Σ_i n_i μ_i(τ) + (m − 1) q` (the expected number of the run's other draws equal to a
draw of `τ`), run total the expected coinciding pairs and gradient bound the history's draws
plus `m − 1`. It then proves the upper half of the sandwich: every repeat measure reads a run
and a stage at most as high as the collision measure, and with the lower half (the exact
measure below every repeat measure) every repeat measure lies between the two.

## Main definitions

* `Ramp.pairMass` — the expected coinciding pairs at an outcome,
  `((Σ_i n_i a_i)² − Σ_i n_i a_i²)/2`, read from a mass profile.
* `Ramp.profileCollisions` — the expected coinciding pairs of a profile, in `ℝ`.
* `Ramp.collisionGradient` — the collision gradient `φ(q) = Σ_i n_i a_i + (m − 1) q`.
* `Ramp.collisionGradBound` — the history's draws plus `m − 1`.
* `Ramp.collisionMeasure` — the collision measure, a `RepeatMeasure` on
  countable outcomes with measurable singletons.

## Main results

* `Ramp.collisionMeasure` — every condition of the interface holds for the collision
  gradient, the expected coinciding pairs and the bound `collisionGradBound`; its run
  consistency is `Ramp.profileCollisions_cons` (a stage of `m` draws from a
  probability law adds `m` times the stage part, over a history of probability laws) and its
  domination of the expected repeats is `Ramp.profileRepeats_le_profileCollisions`.
* `Ramp.profileCollisions_lawProfile` — for a family of probability laws with ordered
  stages, the profile collisions of its law profile are its expected coinciding pairs
  `Occupancy.DrawFamily.expectedCollisions`, read in `ℝ`.
* `Ramp.total_collisionMeasure`, `runReading_collisionMeasure`,
  `runReading_collisionMeasure_runDrawFamily` — the collision measure's total is `E[coll_N]` and
  its reading `E[coll_N]/N`, for probability laws with ordered stages; on the first `M` draws of a
  staged run its reading is the run's `E[coll_M]/M`.
* `Ramp.stagePart_collisionMeasure`, `total_extend_collisionMeasure`,
  `reading_collisionMeasure` — its stage part is `Σ_k n_k ⟨μ_k, Q⟩ + (m − 1)⟨Q, Q⟩/2`, a stage adds
  `m Σ_k n_k ⟨μ_k, Q⟩ + C(m, 2)⟨Q, Q⟩` to the total, and the reading of a stage follows, with
  probability laws throughout.
* `Ramp.grad_collisionMeasure`, `bound_collisionMeasure`,
  `bound_collisionMeasure_of_one_le` — its gradient at a stage is `Σ_k n_k μ_k(τ) + (m − 1) q`;
  its gradient bound is the history's draws plus `m − 1`, which is `N − 1` at a stage of at least
  one draw.
* `RepeatMeasure.histTotal_le_profileCollisions`, `total_le_collisionMeasure`,
  `runReading_le_collisionMeasure`, `reading_le_collisionMeasure`, `stagePartOf_le_collision`,
  `grad_le_collisionMeasure` — the upper half of the sandwich: every repeat measure's total, run
  reading, stage reading and stage part are at most the collision ones, and its gradient is at
  most the collision gradient on `[0, 1]`, with probability laws throughout.
* `Ramp.runReading_sandwich`, `reading_sandwich`, `run_sandwich` — both halves
  together: `rep ≤ ℛ ≤ E[coll]/N` for every repeat measure, on a family of probability laws, at a
  stage, and on every staged run (with the gradient comparison at every stage of the run).

## Modeling decisions

* **The coinciding pairs at an outcome are read from its mass profile.** `pairMass h` is
  `((Σ_i n_i a_i)² − Σ_i n_i a_i²)/2` with `a_i` the masses read through `toReal`; it equals
  `Σ_i C(n_i, 2) a_i² + Σ_{i<j} n_i n_j a_i a_j` (`pairMass_map_finset`), and the multiset form is
  symmetric in the stages, as every reading of a history is.
* **The run total is `profileCollisions`**, a `tsum` in `ℝ`; over profiles of probability laws its
  terms are summable, and it equals the `ℝ≥0∞` formula `Occupancy.DrawFamily.expectedCollisions`
  read in `ℝ`, which is finite there.
* **`m − 1` is truncated.** At `m = 0` the gradient is the history's expected hits, and the
  gradient bound is the history's draws (not one less): a history of one draw from a point mass
  has gradient `1` at that point, so a bound of `N − 1` read literally at `m = 0` would fail. At
  `m ≥ 1` the bound is `N − 1`, `N` the run's draws (`bound_collisionMeasure_of_one_le`).
* **The upper half rides on the interface only.** Run consistency and the union ceiling (the
  history's union bound with the curvature bound) give, stage by stage from the empty run, that
  every run total is at most the expected coinciding pairs; no other condition of the interface
  is used.

## Scope

The instance is constructed on countable outcomes with measurable singletons only. The readings
in terms of `Occupancy.DrawFamily.expectedCollisions` ask for ordered stages (a linear order on
the index type), as that formula does. Every comparison is between readings, totals, stage parts
and gradients, with probability laws in the history and the candidate; nothing here compares the
stage laws, frontiers or strengths of sweeps run over different repeat measures, and nothing
bounds the gap between the two halves of the sandwich.

## Tags

repeat measure, collision measure, coinciding pairs, cross collision mass, sandwich, union bound
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T]

/-! ### Hits and coinciding pairs of a mass profile -/

/-- Adding a stage of `n` draws of mass `a` to a mass profile adds its expected hits `n a`. -/
lemma profileHits_cons (x : ℝ≥0∞ × ℕ) (h : Multiset (ℝ≥0∞ × ℕ)) :
    profileHits (x ::ₘ h) = x.2 * x.1.toReal + profileHits h := by
  simp [profileHits]

/-- The expected hits of a mass profile are nonnegative. -/
lemma profileHits_nonneg (h : Multiset (ℝ≥0∞ × ℕ)) : 0 ≤ profileHits h :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
    positivity

/-- The expected hits of a mass profile of masses at most one are at most its draws. -/
lemma profileHits_le {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) :
    profileHits h ≤ ((h.map Prod.snd).sum : ℕ) := by
  induction h using Multiset.induction_on with
  | empty => simp [profileHits]
  | cons x h ih =>
    have hx : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hh x (Multiset.mem_cons_self _ _))
    have ih := ih fun y hy => hh y (Multiset.mem_cons_of_mem hy)
    rw [profileHits_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    nlinarith [(Nat.cast_nonneg x.2 : (0 : ℝ) ≤ x.2)]

/-- **The expected coinciding pairs at an outcome**, read from its mass profile `(a_i, n_i)`:
`((Σ_i n_i a_i)² − Σ_i n_i a_i²)/2`, which is `Σ_i C(n_i, 2) a_i² + Σ_{i<j} n_i n_j a_i a_j` for
ordered stages (`pairMass_map_finset`). The masses are read in `ℝ`, an infinite one as `0`. -/
noncomputable def pairMass (h : Multiset (ℝ≥0∞ × ℕ)) : ℝ :=
  (profileHits h ^ 2 - (h.map fun x => (x.2 : ℝ) * x.1.toReal ^ 2).sum) / 2

/-- Adding a stage of `n` draws of mass `a` to a mass profile adds `n a H + C(n, 2) a²` coinciding
pairs, `H` the expected hits of the profile. -/
lemma pairMass_cons (x : ℝ≥0∞ × ℕ) (h : Multiset (ℝ≥0∞ × ℕ)) :
    pairMass (x ::ₘ h) =
      pairMass h + x.2 * x.1.toReal * profileHits h + (x.2.choose 2 : ℝ) * x.1.toReal ^ 2 := by
  simp only [pairMass, profileHits_cons, Multiset.map_cons, Multiset.sum_cons,
    Nat.cast_choose_two]
  ring

@[simp]
lemma pairMass_zero : pairMass 0 = 0 := by
  simp [pairMass, profileHits]

/-- The coinciding pairs of a mass profile are nonnegative. -/
lemma pairMass_nonneg (h : Multiset (ℝ≥0∞ × ℕ)) : 0 ≤ pairMass h := by
  induction h using Multiset.induction_on with
  | empty => simp
  | cons x h ih =>
    rw [pairMass_cons]
    have := profileHits_nonneg h
    positivity

/-- The coinciding pairs of a mass profile are at most half its squared expected hits. -/
lemma pairMass_le_sq (h : Multiset (ℝ≥0∞ × ℕ)) : pairMass h ≤ profileHits h ^ 2 / 2 := by
  have : 0 ≤ (h.map fun x => (x.2 : ℝ) * x.1.toReal ^ 2).sum :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
      positivity
  rw [pairMass]
  linarith

/-- **The expected coinciding pairs of a profile**, `E[coll]`: the sum over the outcomes `τ` of
`pairMass` of the mass profile at `τ`, in `ℝ` (`0` if that sum diverges). -/
noncomputable def profileCollisions (p : Multiset (Measure T × ℕ)) : ℝ :=
  ∑' τ, pairMass (massProfile p τ)

/-! ### The collision gradient -/

/-- **The collision gradient** `φ(q) = Σ_i n_i a_i + (m − 1) q`, read at a mass profile
`(a_i, n_i)`, a stage of `m` draws and a candidate mass `q`: the expected number of the run's other
draws equal to a draw of the outcome. The difference `m − 1` is truncated: it is `0` at `m = 0`. -/
noncomputable def collisionGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) : ℝ :=
  profileHits h + ((m - 1 : ℕ) : ℝ) * q

/-- **The collision gradient bound** `N − 1` of a stage of `m ≥ 1` draws after a history
profile `p`, `N` the run's draws: the history's draws plus `m − 1` (truncated at `m = 0`). -/
noncomputable def collisionGradBound (p : Multiset (Measure T × ℕ)) (m : ℕ) : ℝ :=
  (((p.map Prod.snd).sum : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ)

/-- The collision gradient is continuous in the candidate mass. -/
lemma continuous_collisionGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) :
    Continuous (collisionGradient h m) := by
  unfold collisionGradient
  fun_prop

/-- The integral of the collision gradient `φ` of a stage of `m` draws up to a candidate mass `q`:
`∫_0^q φ = H q + (m − 1) q²/2` (`m − 1` truncated), `H` the expected hits of the mass profile. -/
lemma integral_collisionGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) :
    ∫ u in (0 : ℝ)..q, collisionGradient h m u =
      profileHits h * q + ((m - 1 : ℕ) : ℝ) * q ^ 2 / 2 := by
  simp only [collisionGradient]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => ((m - 1 : ℕ) : ℝ) * u).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp
  ring

/-- For a natural number `m`, the product `m (m − 1)` with truncated `m − 1` is twice `C(m, 2)`. -/
lemma natCast_mul_natCast_sub_one (m : ℕ) :
    (m : ℝ) * ((m - 1 : ℕ) : ℝ) = 2 * (m.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.cast_sub hm]
    push_cast
    ring

/-! ### Summability over the outcomes -/

variable [MeasurableSingletonClass T] [Countable T]

/-- The expected hits of a profile of probability laws are summable over the outcomes. -/
lemma summable_profileHits {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    Summable fun τ => profileHits (massProfile p τ) := by
  induction p using Multiset.induction_on with
  | empty => simp [massProfile, profileHits]
  | cons x p ih =>
    have hx : IsProbabilityMeasure x.1 := hp x (Multiset.mem_cons_self _ _)
    have ih := ih fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    simp only [massProfile, Multiset.map_cons, profileHits_cons] at ih ⊢
    exact ((RepeatPenalty.hasSum_toReal_measure_singleton x.1).summable.mul_left _).add ih

/-- The coinciding pairs of a profile of probability laws are summable over the outcomes. -/
lemma summable_pairMass {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    Summable fun τ => pairMass (massProfile p τ) := by
  refine Summable.of_nonneg_of_le (fun τ => pairMass_nonneg _) (fun τ => ?_)
    ((summable_profileHits hp).mul_left ((((p.map Prod.snd).sum : ℕ) : ℝ) / 2))
  have hm : (massProfile p τ).map Prod.snd = p.map Prod.snd := by
    simp [massProfile, Multiset.map_map]
  have h1 := profileHits_le (hp.isMassProfile τ)
  rw [hm] at h1
  have h0 := profileHits_nonneg (massProfile p τ)
  have h2 := pairMass_le_sq (massProfile p τ)
  nlinarith

/-- The terms of a collision stage part against a probability law are summable, over a profile
of probability laws. -/
lemma summable_integral_collisionGradient {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (m : ℕ) (Q : Measure T) [IsProbabilityMeasure Q] :
    Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal, collisionGradient (massProfile p τ) m u := by
  have hQ := (RepeatPenalty.hasSum_toReal_measure_singleton Q).summable
  simp_rw [integral_collisionGradient]
  refine Summable.of_nonneg_of_le (fun τ => add_nonneg
    (mul_nonneg (profileHits_nonneg _) ENNReal.toReal_nonneg) (by positivity)) (fun τ => ?_)
    ((summable_profileHits hp).add (hQ.mul_left ((m - 1 : ℕ) : ℝ)))
  have hq0 : 0 ≤ (Q {τ}).toReal := ENNReal.toReal_nonneg
  have hq1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
  have h0 := profileHits_nonneg (massProfile p τ)
  have hc : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (Q {τ}).toReal ^ 2 ≤ (Q {τ}).toReal := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hc, mul_le_mul_of_nonneg_left hq1 h0]

/-- **Comparison of collision stage parts**: a pointwise larger collision gradient on `[0, 1]`
gives a larger stage part, over profiles of probability laws and against a probability law. -/
lemma stagePartOf_collisionGradient_mono {p p' : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (hp' : IsLawProfile p') {m m' : ℕ} (Q : Measure T) [IsProbabilityMeasure Q]
    (hle : ∀ τ (u : ℝ), 0 ≤ u → u ≤ 1 → collisionGradient (massProfile p τ) m u ≤
      collisionGradient (massProfile p' τ) m' u) :
    stagePartOf collisionGradient p m Q ≤ stagePartOf collisionGradient p' m' Q := by
  refine (summable_integral_collisionGradient hp m Q).tsum_le_tsum (fun τ => ?_)
    (summable_integral_collisionGradient hp' m' Q)
  have hq1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
  exact intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
    ((continuous_collisionGradient _ m).intervalIntegrable _ _)
    ((continuous_collisionGradient _ m').intervalIntegrable _ _)
    fun u hu => hle τ u hu.1 (hu.2.trans hq1)

/-- **Run consistency of the expected coinciding pairs**: adding a stage of `m` draws from a
probability law `Q` to a profile of probability laws adds `m` times the collision stage part. -/
theorem profileCollisions_cons {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    profileCollisions ((Q, m) ::ₘ p) =
      profileCollisions p + m * stagePartOf collisionGradient p m Q := by
  have hpt : ∀ τ, pairMass (massProfile ((Q, m) ::ₘ p) τ) = pairMass (massProfile p τ) +
      m * ∫ u in (0 : ℝ)..(Q {τ}).toReal, collisionGradient (massProfile p τ) m u := fun τ => by
    have h2 := natCast_mul_natCast_sub_one m
    rw [integral_collisionGradient]
    simp only [massProfile, Multiset.map_cons] at *
    rw [pairMass_cons]
    linear_combination -((Q {τ}).toReal ^ 2 / 2) * h2
  rw [profileCollisions, profileCollisions, stagePartOf, ← tsum_mul_left, ← Summable.tsum_add
    (summable_pairMass hp) ((summable_integral_collisionGradient hp m Q).mul_left _)]
  exact tsum_congr hpt

/-! ### The expected coinciding pairs of a family -/

omit [MeasurableSingletonClass T] [Countable T] in
/-- The cross collision mass of two probability laws, read in `ℝ`, is `Σ_τ μ(τ) ν(τ)`. -/
lemma toReal_crossCollisionMass (μ ν : Measure T) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (crossCollisionMass μ ν).toReal = ∑' τ, (μ {τ}).toReal * (ν {τ}).toReal := by
  rw [crossCollisionMass_eq, ENNReal.tsum_toReal_eq fun τ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul]

/-- The products of the masses of two probability laws are summable over the outcomes. -/
lemma summable_toReal_mul (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Summable fun τ => (μ {τ}).toReal * (ν {τ}).toReal :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun τ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one ν τ))
    (RepeatPenalty.hasSum_toReal_measure_singleton μ).summable

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The coinciding pairs of a mass profile listed by ordered stages**, `n_k` draws of mass `a_k`
at the stage `k`: `pairMass = Σ_k C(n_k, 2) a_k² + Σ_{i<k} n_i n_k a_i a_k`. -/
lemma pairMass_map_finset {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ℝ≥0∞ × ℕ) :
    pairMass (s.val.map f) = ∑ k ∈ s, ((f k).2.choose 2 : ℝ) * (f k).1.toReal ^ 2 +
      ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
        ((f i).2 : ℝ) * (f k).2 * ((f i).1.toReal * (f k).1.toReal) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hfa : (insert a s).filter (fun k => a < k) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact lt_irrefl k
        · exact not_lt.2 (hlt k hk).le
    have hfi : ∀ i ∈ s, (insert a s).filter (fun k => i < k) =
        insert a (s.filter fun k => i < k) := fun i hi => by
      rw [Finset.filter_insert, if_pos (hlt i hi)]
    have hH : profileHits (s.val.map f) = ∑ k ∈ s, ((f k).2 : ℝ) * (f k).1.toReal := by
      simp only [profileHits, Multiset.map_map, Function.comp_def]
      rfl
    have hcross : ∑ i ∈ s, ∑ k ∈ (insert a s).filter (fun k => i < k),
        ((f i).2 : ℝ) * (f k).2 * ((f i).1.toReal * (f k).1.toReal) =
        (f a).2 * (f a).1.toReal * ∑ k ∈ s, ((f k).2 : ℝ) * (f k).1.toReal +
          ∑ i ∈ s, ∑ k ∈ s.filter (fun k => i < k),
            ((f i).2 : ℝ) * (f k).2 * ((f i).1.toReal * (f k).1.toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hfi i hi, Finset.sum_insert fun h => ha (Finset.mem_filter.1 h).1]
      ring
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, pairMass_cons, ih, hH,
      Finset.sum_insert ha, Finset.sum_insert ha, hfa, Finset.sum_empty, zero_add, hcross]
    ring

/-- **The profile collisions of a family are its expected coinciding pairs**: for a family of
probability laws with ordered stages, `profileCollisions` of its law profile is
`Occupancy.DrawFamily.expectedCollisions` read in `ℝ`. -/
theorem profileCollisions_lawProfile {ι : Type*} [LinearOrder ι] (F : DrawFamily T ι)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    profileCollisions F.lawProfile = F.expectedCollisions.toReal := by
  have hc : ∀ i ∈ F.stages, ∀ k ∈ F.stages, crossCollisionMass (F.law i) (F.law k) ≠ ⊤ :=
    fun i hi k hk => by
      have := hF i hi
      have := hF k hk
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (crossCollisionMass_le_one _ _)
  have hs : ∀ i ∈ F.stages, ∀ k ∈ F.stages,
      Summable fun τ => (F.law i {τ}).toReal * (F.law k {τ}).toReal := fun i hi k hk => by
    have := hF i hi
    have := hF k hk
    exact summable_toReal_mul _ _
  have hr : ∀ i ∈ F.stages, ∀ k ∈ F.stages, (crossCollisionMass (F.law i) (F.law k)).toReal =
      ∑' τ, (F.law i {τ}).toReal * (F.law k {τ}).toReal := fun i hi k hk => by
    have := hF i hi
    have := hF k hk
    exact toReal_crossCollisionMass _ _
  have hpt : ∀ τ, pairMass (massProfile F.lawProfile τ) =
      ∑ k ∈ F.stages, ((F.count k).choose 2 : ℝ) * (F.law k {τ}).toReal ^ 2 +
        ∑ i ∈ F.stages, ∑ k ∈ F.stages.filter (fun k => i < k),
          (F.count i : ℝ) * F.count k * ((F.law i {τ}).toReal * (F.law k {τ}).toReal) :=
    fun τ => by
      have := pairMass_map_finset F.stages fun k => (F.law k {τ}, F.count k)
      simp only [massProfile, DrawFamily.lawProfile, Multiset.map_map, Function.comp_def] at this ⊢
      exact this
  rw [profileCollisions, tsum_congr hpt, DrawFamily.expectedCollisions,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun k hk =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hc k hk k hk))
      (ENNReal.sum_ne_top.2 fun i hi => ENNReal.sum_ne_top.2 fun k hk =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _)) (hc i hi k (Finset.mem_filter.1 hk).1)),
    ENNReal.toReal_sum fun k hk => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hc k hk k hk),
    ENNReal.toReal_sum fun i hi => ENNReal.sum_ne_top.2 fun k hk =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _)) (hc i hi k (Finset.mem_filter.1 hk).1)]
  have hs1 : ∀ k ∈ F.stages, Summable fun τ =>
      ((F.count k).choose 2 : ℝ) * (F.law k {τ}).toReal ^ 2 := fun k hk =>
    ((hs k hk k hk).mul_left _).congr fun τ => by ring
  have hs2 : ∀ i ∈ F.stages, ∀ k ∈ F.stages.filter (fun k => i < k), Summable fun τ =>
      (F.count i : ℝ) * F.count k * ((F.law i {τ}).toReal * (F.law k {τ}).toReal) :=
    fun i hi k hk => (hs i hi k (Finset.mem_filter.1 hk).1).mul_left _
  rw [Summable.tsum_add (summable_sum hs1) (summable_sum fun i hi => summable_sum (hs2 i hi)),
    Summable.tsum_finsetSum hs1, Summable.tsum_finsetSum fun i hi => summable_sum (hs2 i hi)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hr k hk k hk, ← tsum_mul_left]
    exact tsum_congr fun τ => by ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Summable.tsum_finsetSum (hs2 i hi), ENNReal.toReal_sum fun k hk =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _)) (hc i hi k (Finset.mem_filter.1 hk).1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hr i hi k (Finset.mem_filter.1 hk).1, ← tsum_mul_left]

/-- **The expected repeats of a profile are at most its expected coinciding pairs**, over a
profile of probability laws (Bonferroni at order two). -/
theorem profileRepeats_le_profileCollisions {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    profileRepeats p ≤ profileCollisions p := by
  obtain ⟨ι, F, rfl⟩ := exists_lawProfile_eq p
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := fun k hk =>
    hp _ (Multiset.mem_map_of_mem _ hk)
  rw [profileRepeats_lawProfile, profileCollisions_lawProfile F hF,
    ← DrawFamily.toReal_expectedRepeats F hF]
  exact ENNReal.toReal_mono (F.expectedCollisions_ne_top hF)
    (F.expectedRepeats_le_expectedCollisions hF)

/-! ### The instance -/

/-- **The collision measure**: the repeat measure whose reading is the expected coinciding pairs per
draw, `ℛ(N) = E[coll_N]/N`, with the gradient `collisionGradient`,
`φ_τ(q) = Σ_i n_i μ_i(τ) + (m − 1) q` at a stage of `m` draws after `n_i` draws from each law `μ_i`
(`m − 1` truncated), the run total `profileCollisions` and the gradient bound `collisionGradBound`
(the history's draws plus `m − 1`). -/
noncomputable def collisionMeasure : RepeatMeasure T where
  gradient := collisionGradient
  histTotal := profileCollisions
  gradBound := collisionGradBound
  gradient_nonneg h m _ _ hq0 _ :=
    add_nonneg (profileHits_nonneg h) (mul_nonneg (Nat.cast_nonneg _) hq0)
  gradient_le_gradBound p hp m τ q _ hq1 := by
    have h1 := profileHits_le (hp.isMassProfile τ)
    have hm : (massProfile p τ).map Prod.snd = p.map Prod.snd := by
      simp [massProfile, Multiset.map_map]
    rw [hm] at h1
    have := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (m - 1) : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    simp only [collisionGradient, collisionGradBound]
    linarith
  monotoneOn_gradient h m _ := fun q _ q' _ hqq' => by
    simp only [collisionGradient]
    gcongr
  continuousOn_gradient h m := (continuous_collisionGradient h m).continuousOn
  gradient_pos h m q _ hm hq0 _ := by
    have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have := profileHits_nonneg h
    simp only [collisionGradient]
    positivity
  gradient_zero_le h m _ := by simp [collisionGradient]
  gradient_sub_le h m q q' _ _ _ _ := le_of_eq (by simp only [collisionGradient]; ring)
  histTotal_zero := by simp [profileCollisions, massProfile]
  histTotal_cons _ Q m hp _ := profileCollisions_cons hp Q m
  stagePart_le_cons p μ Q n m hp hμ _ := by
    have hp' : IsLawProfile ((μ, n) ::ₘ p) := hp.cons μ n
    refine stagePartOf_collisionGradient_mono hp hp' Q fun τ u _ _ => ?_
    simp only [collisionGradient, massProfile, Multiset.map_cons, profileHits_cons]
    have : 0 ≤ (n : ℝ) * (μ {τ}).toReal := by positivity
    linarith
  stagePart_mono p Q m m' hp _ hmm' :=
    stagePartOf_collisionGradient_mono hp hp Q fun τ u hu0 _ => by
      simp only [collisionGradient]
      gcongr
  profileRepeats_le_histTotal _ hp := profileRepeats_le_profileCollisions hp

/-! ### The readings of the collision measure -/

section Readings

variable {κ : Type*}

/-- **The run total at the collision measure is the expected coinciding pairs** of a family of
probability laws with ordered stages. -/
theorem total_collisionMeasure [LinearOrder κ] {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    (collisionMeasure : RepeatMeasure T).total F = F.expectedCollisions.toReal :=
  profileCollisions_lawProfile F hF

/-- **The collision measure reads the expected coinciding pairs per draw**, `E[coll_N]/N`, of a
family of probability laws with ordered stages and `N` draws (both sides `0` with no draw). -/
theorem runReading_collisionMeasure [LinearOrder κ] {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    (collisionMeasure : RepeatMeasure T).runReading F =
      F.expectedCollisions.toReal / F.drawCount := by
  rw [RepeatMeasure.runReading, total_collisionMeasure hF]

/-- **The collision measure on the first `M` draws of a staged run** reads
`E[coll_M]/M`, the run's expected coinciding pairs per draw. -/
theorem runReading_collisionMeasure_runDrawFamily (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (M : ℕ) :
    (collisionMeasure : RepeatMeasure T).runReading (StageClock.runDrawFamily N law M) =
      (StageClock.runDrawFamily N law M).expectedCollisions.toReal / M := by
  rw [runReading_collisionMeasure fun k _ => (law k).2, StageClock.drawCount_runDrawFamily]

/-- **The gradient of the collision measure at a stage**: `φ_τ(q) = Σ_k n_k μ_k(τ) + (m − 1) q`, the
sum over the history's stages, `n_k` draws from the law `μ_k` each, at a stage of `m` draws (`m − 1`
truncated). -/
theorem grad_collisionMeasure (F : DrawFamily T κ) (m : ℕ) (τ : T) (q : ℝ) :
    (collisionMeasure : RepeatMeasure T).grad F m τ q =
      ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal + ((m - 1 : ℕ) : ℝ) * q := by
  change collisionGradient _ m q = _
  rw [collisionGradient, profileHits_massProfile_lawProfile]

/-- **The gradient bound of the collision measure** at a stage of `m` draws is the history's draws
plus `m − 1` (`m − 1` truncated). -/
theorem bound_collisionMeasure (F : DrawFamily T κ) (m : ℕ) :
    (collisionMeasure : RepeatMeasure T).bound F m = F.drawCount + ((m - 1 : ℕ) : ℝ) := by
  change collisionGradBound _ m = _
  rw [collisionGradBound, DrawFamily.sum_map_snd_lawProfile]

/-- **The gradient bound of the collision measure is `N − 1`** at a stage of `m ≥ 1` draws, `N` the
history's draws plus `m`. -/
theorem bound_collisionMeasure_of_one_le (F : DrawFamily T κ) {m : ℕ} (hm : 1 ≤ m) :
    (collisionMeasure : RepeatMeasure T).bound F m = ((F.drawCount + m - 1 : ℕ) : ℝ) := by
  rw [bound_collisionMeasure, Nat.add_sub_assoc hm, Nat.cast_add]

/-- **The collision stage part**: against a history of `n_k` draws from each probability law `μ_k`,
for a stage of `m` draws from a probability law `Q`, `ℛ_st(Q) = Σ_k n_k ⟨μ_k, Q⟩ + (m − 1)⟨Q, Q⟩/2`,
`⟨·, ·⟩` the cross collision mass and `m − 1` truncated. -/
theorem stagePart_collisionMeasure {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] :
    (collisionMeasure : RepeatMeasure T).stagePart F m Q =
      ∑ k ∈ F.stages, (F.count k : ℝ) * (crossCollisionMass (F.law k) Q).toReal +
        ((m - 1 : ℕ) : ℝ) * (crossCollisionMass Q Q).toReal / 2 := by
  have hs : ∀ k ∈ F.stages, Summable fun τ =>
      (F.count k : ℝ) * ((F.law k {τ}).toReal * (Q {τ}).toReal) := fun k hk => by
    have := hF k hk
    exact (summable_toReal_mul _ _).mul_left _
  change stagePartOf collisionGradient F.lawProfile m Q = _
  rw [stagePartOf]
  simp_rw [integral_collisionGradient, profileHits_massProfile_lawProfile]
  have hpt : ∀ τ, (∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal) * (Q {τ}).toReal +
      ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal ^ 2 / 2 =
      ∑ k ∈ F.stages, (F.count k : ℝ) * ((F.law k {τ}).toReal * (Q {τ}).toReal) +
        ((m - 1 : ℕ) : ℝ) / 2 * ((Q {τ}).toReal * (Q {τ}).toReal) := fun τ => by
    rw [Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  rw [tsum_congr hpt, Summable.tsum_add (summable_sum hs) ((summable_toReal_mul Q Q).mul_left _),
    Summable.tsum_finsetSum hs, tsum_mul_left, ← toReal_crossCollisionMass]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := hF k hk
    rw [tsum_mul_left, toReal_crossCollisionMass]
  · ring

/-- **Run consistency at the collision measure**: adding a stage of `m` draws from `Q` adds
`m Σ_k n_k ⟨μ_k, Q⟩ + C(m, 2)⟨Q, Q⟩` coinciding pairs to a history of `n_k` draws from each `μ_k`,
`⟨·, ·⟩` the cross collision mass, with probability laws throughout. -/
theorem total_extend_collisionMeasure {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (collisionMeasure : RepeatMeasure T).total (F.extend Q m) =
      (collisionMeasure : RepeatMeasure T).total F +
        m * ∑ k ∈ F.stages, (F.count k : ℝ) * (crossCollisionMass (F.law k) Q).toReal +
        (m.choose 2 : ℝ) * (crossCollisionMass Q Q).toReal := by
  rw [RepeatMeasure.total_extend _ hF Q m, stagePart_collisionMeasure hF m Q]
  have := natCast_mul_natCast_sub_one m
  linear_combination (crossCollisionMass Q Q).toReal / 2 * this

/-- **The reading of a stage at the collision measure**:
`ℛ(N; Q) = (E[coll] + m Σ_k n_k ⟨μ_k, Q⟩ + C(m, 2)⟨Q, Q⟩)/N`, `E[coll]` the history's expected
coinciding pairs and `N` its draws plus `m`, for a history of `n_k` draws from each probability law
`μ_k`, with ordered stages, and a stage of `m` draws from a probability law `Q`. -/
theorem reading_collisionMeasure [LinearOrder κ] {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (collisionMeasure : RepeatMeasure T).reading F Q m =
      (F.expectedCollisions.toReal +
        m * ∑ k ∈ F.stages, (F.count k : ℝ) * (crossCollisionMass (F.law k) Q).toReal +
        (m.choose 2 : ℝ) * (crossCollisionMass Q Q).toReal) / (F.drawCount + m) := by
  rw [RepeatMeasure.reading, RepeatMeasure.runReading, total_extend_collisionMeasure hF Q m,
    total_collisionMeasure hF, DrawFamily.drawCount_extend]
  push_cast
  rw [add_comm (m : ℝ)]

end Readings

/-! ### The upper half of the sandwich -/

end Ramp

section

open Ramp
open Occupancy
variable {T : Type*} [MeasurableSpace T]
variable [MeasurableSingletonClass T] [Countable T]

namespace RepeatMeasure

variable (R : RepeatMeasure T)

/-- **Every repeat measure's stage part is at most the collision stage part**, over a profile of
probability laws and against a probability law: its gradient lies below the union ceiling, which is
the collision gradient. -/
theorem stagePartOf_le_collision {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q : Measure T) [IsProbabilityMeasure Q] :
    stagePartOf R.gradient p m Q ≤ stagePartOf collisionGradient p m Q := by
  refine (R.summable_stagePartOf hp m Q).tsum_le_tsum (fun τ => ?_)
    (summable_integral_collisionGradient hp m Q)
  have hq1 := toReal_measure_singleton_le_one Q τ
  exact intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
    (R.intervalIntegrable_gradient _ m ENNReal.toReal_nonneg hq1)
    ((continuous_collisionGradient _ m).intervalIntegrable _ _)
    fun u hu => R.union_ceiling (hp.isMassProfile τ) m hu.1 (hu.2.trans hq1)

/-- **Every repeat measure's run total is at most the expected coinciding pairs**, over a profile of
probability laws: by run consistency, stage by stage from the empty run. -/
theorem histTotal_le_profileCollisions {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    R.histTotal p ≤ profileCollisions p := by
  induction p using Multiset.induction_on with
  | empty => rw [R.histTotal_zero]; exact tsum_nonneg fun _ => pairMass_nonneg _
  | cons x p ih =>
    have hp' : IsLawProfile p := fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    have hx : IsProbabilityMeasure x.1 := hp x (Multiset.mem_cons_self _ _)
    obtain ⟨Q, m⟩ := x
    rw [R.histTotal_cons p Q m hp' hx, profileCollisions_cons hp' Q m]
    exact add_le_add (ih hp')
      (mul_le_mul_of_nonneg_left (R.stagePartOf_le_collision hp' m Q) (Nat.cast_nonneg _))

variable {κ : Type*} {F : DrawFamily T κ}

/-- **Every repeat measure's gradient lies below the collision gradient** on `[0, 1]`, against a
history of probability laws. -/
theorem grad_le_collisionMeasure (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (τ : T) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    R.grad F m τ q ≤ (collisionMeasure : RepeatMeasure T).grad F m τ q :=
  R.union_ceiling ((isLawProfile_lawProfile hF).isMassProfile τ) m hq0 hq1

/-- **Every repeat measure's run total is at most the collision one**, for a family of probability
laws. -/
theorem total_le_collisionMeasure (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    R.total F ≤ (collisionMeasure : RepeatMeasure T).total F :=
  R.histTotal_le_profileCollisions (isLawProfile_lawProfile hF)

/-- **Every repeat measure reads a run at most as high as the collision measure**, for a family
of probability laws. -/
theorem runReading_le_collisionMeasure (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    R.runReading F ≤ (collisionMeasure : RepeatMeasure T).runReading F :=
  div_le_div_of_nonneg_right (R.total_le_collisionMeasure hF) (Nat.cast_nonneg _)

/-- **A repeat measure's reading `ℛ(N; Q)` of a stage is at most the collision reading**, for a
stage of draws from `Q` that brings the run to `N` draws, with probability laws in the history and
the candidate. -/
theorem reading_le_collisionMeasure (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    R.reading F Q m ≤ (collisionMeasure : RepeatMeasure T).reading F Q m :=
  R.runReading_le_collisionMeasure (RepeatPenalty.isProbabilityMeasure_extend_law hF m)

end RepeatMeasure

end

namespace Ramp

open Occupancy
variable {T : Type*} [MeasurableSpace T]
variable [MeasurableSingletonClass T] [Countable T]

/-! ### The sandwich -/

section Sandwich

variable {κ : Type*}

/-- **The sandwich of run readings**: `rep(N) ≤ ℛ(N) ≤ E[coll_N]/N` for every repeat measure, read
as the exact and the collision measures, for a family of `N` draws from probability laws. -/
theorem runReading_sandwich (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    (exactMeasure : RepeatMeasure T).runReading F ≤ R.runReading F ∧
      R.runReading F ≤ (collisionMeasure : RepeatMeasure T).runReading F :=
  ⟨runReading_exactMeasure_le R hF, R.runReading_le_collisionMeasure hF⟩

/-- **The sandwich of stage readings**: `rep(N; Q) ≤ ℛ(N; Q) ≤ E[coll_N]/N` for every repeat measure
`ℛ`, at a stage of draws from `Q` that brings the run to `N` draws, with probability laws in the
history and the candidate. -/
theorem reading_sandwich (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (exactMeasure : RepeatMeasure T).reading F Q m ≤ R.reading F Q m ∧
      R.reading F Q m ≤ (collisionMeasure : RepeatMeasure T).reading F Q m :=
  ⟨reading_exactMeasure_le R hF Q m, R.reading_le_collisionMeasure hF Q m⟩

/-- **The sandwich on a staged run**: for every repeat measure, every sequence of stage laws and
checkpoints and every `M`, the reading of the first `M` draws lies between the exact and the
collision readings, and at every stage the gradient lies below the collision gradient on
`[0, 1]`. -/
theorem run_sandwich (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (N : ℕ → ℕ)
    (M : ℕ) :
    (exactMeasure : RepeatMeasure T).runReading (StageClock.runDrawFamily N law M) ≤
        R.runReading (StageClock.runDrawFamily N law M) ∧
      R.runReading (StageClock.runDrawFamily N law M) ≤
        (collisionMeasure : RepeatMeasure T).runReading (StageClock.runDrawFamily N law M) ∧
      ∀ (j m : ℕ) (τ : T) (q : ℝ), 0 ≤ q → q ≤ 1 →
        R.grad (StageClock.earlierStages N law j) m τ q ≤
          (collisionMeasure : RepeatMeasure T).grad (StageClock.earlierStages N law j) m τ q :=
  ⟨(runReading_sandwich R fun k _ => (law k).2).1, (runReading_sandwich R fun k _ => (law k).2).2,
    fun j m τ _ hq0 hq1 => R.grad_le_collisionMeasure (F := StageClock.earlierStages N law j)
      (fun k _ => (law k).2) m τ hq0 hq1⟩

end Sandwich

end Ramp

end PricedGrammars
