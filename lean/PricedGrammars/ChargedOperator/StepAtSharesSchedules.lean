/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Schedules
public import PricedGrammars.ChargedOperator.StepAtShares
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.StepAtSharesPersistence
import PricedGrammars.ChargedOperator.StepProductionChargeBounds

/-!
# Asynchronous schedules for the operator at unnormalised shares

The asynchronous iteration of `PhiAtShares m` from `0`, with strictly positive per-production
unnormalised shares `m`: at each step a chosen set of coordinates is recomputed. Below a nonnegative
post-fixed point the trajectory is nondecreasing and bounded, so it converges to its supremum;
along a fair schedule (`Skeleton.IsFair` of
`PricedGrammars.ChargedOperator.Schedules`) the limit
is a fixed point of `PhiAtShares m`. The synchronous theory of this operator is
`PricedGrammars.ChargedOperator.StepAtSharesPersistence`.

## Main definitions

* `Skeleton.asyncIterAtShares` — the asynchronous iteration: at step `t`,
  exactly the coordinates in `U t` are recomputed through `PhiAtShares m`.
* `Skeleton.asyncChargedLfpAtShares` — the coordinatewise supremum of that trajectory.

## Main results

* `Skeleton.asyncIterAtShares_le_PhiAtShares` — the driving invariant
  `x_t ≤ PhiAtShares m x_t`.
* `Skeleton.asyncIterAtShares_le_postfixed`, `Skeleton.tendsto_asyncIterAtShares` —
  given a nonnegative post-fixed point of `PhiAtShares m`, the trajectory stays below it and, along
  any schedule, converges to `asyncChargedLfpAtShares`.
* `Skeleton.isFixedPointAtShares_asyncChargedLfpAtShares` — given a nonnegative
  post-fixed point and a fair schedule, the limit is a fixed point of `PhiAtShares m`.

## Modeling decisions

* `m : ∀ R, G.Production R → ℝ` is a per-production unnormalised share in the position a share
  vector occupies in the pricing formula; strict positivity `hm : ∀ R p, 0 < m R p` is an explicit
  hypothesis on every statement that uses it.
* A schedule is any sequence `U : ℕ → Finset V` of coordinate sets; fairness is
  `Skeleton.IsFair` of `PricedGrammars.ChargedOperator.Schedules`. The iteration
  starts at `0`
  and the limit `asyncChargedLfpAtShares` is the coordinatewise supremum in `ℝ`.
* The production charge is `Skeleton.stepProdCharge`, the step charge `1 + cost` plus
  the children's values, at an arbitrary nonnegative cost.

## Scope

* Convergence of the asynchronous trajectory to its supremum needs only a nonnegative
  post-fixed point, along any schedule; the fixed-point property of the limit also needs a fair
  schedule. No post-fixed point is constructed here.
* Leastness of the limit among fixed points, its identification with a synchronous limit,
  divergence without a post-fixed point, and any structural bound are not stated here.
* Positivity of every share is not dropped, and nothing here identifies the limit with
  an expected derivation size or a subcritical law.

## Tags

skeleton, weighted harmonic mean, fair schedule
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable (m : ∀ R, G.Production R → ℝ)

/-! ### Fair schedules for `PhiAtShares` -/

/-- The asynchronous iteration of `PhiAtShares m` from `0`: step `t` recomputes
exactly the coordinates scheduled in `U t`. -/
noncomputable def asyncIterAtShares (U : ℕ → Finset V) : ℕ → V → ℝ
  | 0 => 0
  | t + 1 => fun R =>
      if R ∈ U t then G.PhiAtShares m (asyncIterAtShares U t) R else asyncIterAtShares U t R

/-- The iterates of the asynchronous iteration are nonnegative. Here the shares `m`, normalised or
not, are strictly positive. -/
lemma asyncIterAtShares_nonneg (hm : ∀ R p, 0 < m R p) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    0 ≤ G.asyncIterAtShares m U t R := by
  induction t generalizing R with
  | zero => simp [asyncIterAtShares]
  | succ t ih =>
      simp only [asyncIterAtShares]
      split_ifs
      · exact G.PhiAtShares_nonneg m hm (fun S => ih S) R
      · exact ih R

/-- **The driving invariant** — the trajectory is expansive: `x_t ≤ PhiAtShares m x_t`. -/
lemma asyncIterAtShares_le_PhiAtShares (hm : ∀ R p, 0 < m R p) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.asyncIterAtShares m U t R ≤ G.PhiAtShares m (G.asyncIterAtShares m U t) R := by
  induction t generalizing R with
  | zero =>
      simp only [asyncIterAtShares]
      exact G.PhiAtShares_nonneg m hm (fun _ => le_rfl) R
  | succ t ih =>
      have hstep : ∀ S, G.asyncIterAtShares m U t S ≤ G.asyncIterAtShares m U (t + 1) S := by
        intro S
        simp only [asyncIterAtShares]
        split_ifs
        · exact ih S
        · exact le_rfl
      have hmono := G.PhiAtShares_mono m hm (fun S => G.asyncIterAtShares_nonneg m hm U t S) hstep
      simp only [asyncIterAtShares]
      split_ifs with hmem
      · exact hmono R
      · exact le_trans (ih R) (hmono R)

/-- One step of the asynchronous iteration never decreases any coordinate. Here the shares `m`,
normalised or not, are strictly positive. -/
lemma asyncIterAtShares_le_succ (hm : ∀ R p, 0 < m R p) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.asyncIterAtShares m U t R ≤ G.asyncIterAtShares m U (t + 1) R := by
  simp only [asyncIterAtShares]
  split_ifs
  · exact G.asyncIterAtShares_le_PhiAtShares m hm U t R
  · exact le_rfl

/-- The asynchronous trajectory is monotone in time at every coordinate. Here the shares `m`,
normalised or not, are strictly positive. -/
lemma asyncIterAtShares_monotone (hm : ∀ R p, 0 < m R p) (U : ℕ → Finset V) (R : V) :
    Monotone fun t => G.asyncIterAtShares m U t R :=
  monotone_nat_of_le_succ fun t => G.asyncIterAtShares_le_succ m hm U t R

/-- The trajectory stays below any nonnegative post-fixed point of `PhiAtShares m`. Here the shares
`m`, normalised or not, are strictly positive. -/
lemma asyncIterAtShares_le_postfixed (hm : ∀ R p, 0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.asyncIterAtShares m U t R ≤ b R := by
  induction t generalizing R with
  | zero => simpa [asyncIterAtShares] using hb R
  | succ t ih =>
      simp only [asyncIterAtShares]
      split_ifs
      · exact le_trans
          (G.PhiAtShares_mono m hm (fun S =>
              G.asyncIterAtShares_nonneg m hm U t S) (fun S => ih S) R)
          (hΦb R)
      · exact ih R

/-- The asynchronous limit for `PhiAtShares m`: coordinatewise supremum of the trajectory. JUNK
VALUE: `0` at a rule where the trajectory is unbounded. -/
noncomputable def asyncChargedLfpAtShares (U : ℕ → Finset V) (R : V) : ℝ :=
  ⨆ t, G.asyncIterAtShares m U t R

/-- The trajectory is bounded above by any nonnegative post-fixed point. Here the shares `m`,
normalised or not, are strictly positive. -/
lemma bddAbove_asyncIterAtShares (hm : ∀ R p, 0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (U : ℕ → Finset V) (R : V) :
    BddAbove (Set.range fun t => G.asyncIterAtShares m U t R) :=
  ⟨b R, by rintro _ ⟨t, rfl⟩; exact G.asyncIterAtShares_le_postfixed m hm hb hΦb U t R⟩

/-- The trajectory converges to `asyncChargedLfpAtShares` coordinatewise. Here the shares `m`,
normalised or not, are strictly positive and `PhiAtShares m` has a nonnegative post-fixed point. -/
lemma tendsto_asyncIterAtShares (hm : ∀ R p, 0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (U : ℕ → Finset V) (R : V) :
    Tendsto (fun t =>
        G.asyncIterAtShares m U t R) atTop (𝓝 (G.asyncChargedLfpAtShares m U R)) := by
  have := tendsto_atTop_ciSup (G.asyncIterAtShares_monotone m hm U R)
    (G.bddAbove_asyncIterAtShares m hm hb hΦb U R)
  simpa [asyncChargedLfpAtShares] using this

/-- Every iterate is below the limit. Here the shares `m`, normalised or not, are strictly positive
and `PhiAtShares m` has a nonnegative post-fixed point. -/
lemma asyncIterAtShares_le_asyncChargedLfpAtShares (hm : ∀ R p,
    0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (U : ℕ → Finset V) (t : ℕ) (R : V) :
    G.asyncIterAtShares m U t R ≤ G.asyncChargedLfpAtShares m U R :=
  le_ciSup (G.bddAbove_asyncIterAtShares m hm hb hΦb U R) t

/-- `asyncChargedLfpAtShares` is nonnegative. Here the shares `m`, normalised or not, are strictly
positive and `PhiAtShares m` has a nonnegative post-fixed point. -/
lemma zero_le_asyncChargedLfpAtShares (hm : ∀ R p, 0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (U : ℕ → Finset V) (R : V) :
    0 ≤ G.asyncChargedLfpAtShares m U R :=
  le_trans (G.asyncIterAtShares_nonneg m hm U 0 R)
      (G.asyncIterAtShares_le_asyncChargedLfpAtShares m hm hb hΦb U 0 R)

omit [DecidableEq V] in
/-- `PhiAtShares m (·)(R)` is continuous along pointwise-convergent sequences with nonnegative
limit. Here the shares `m`, normalised or not, are strictly positive. -/
lemma tendsto_PhiAtShares_apply (hm : ∀ R p, 0 < m R p) {y : ℕ → V → ℝ} {z : V → ℝ}
    (hy : ∀ S, Tendsto (fun t => y t S) atTop (𝓝 (z S)))
    (hz : ∀ S, 0 ≤ z S) (R : V) :
    Tendsto (fun t => G.PhiAtShares m (y t) R) atTop (𝓝 (G.PhiAtShares m z R)) := by
  have hw : ∀ p : G.Production R,
      Tendsto (fun t =>
          G.stepProdCharge (y t) p) atTop (𝓝 (G.stepProdCharge z p)) := by
    intro p
    unfold stepProdCharge
    refine Filter.Tendsto.const_add _ ?_
    exact tendsto_finsetSum _ fun S _ => (hy S).const_mul _
  have hinv : ∀ p : G.Production R,
      Tendsto (fun t =>
          (G.stepProdCharge (y t) p)⁻¹) atTop (𝓝 (G.stepProdCharge z p)⁻¹) :=
    fun p => (hw p).inv₀ (ne_of_gt (G.stepProdCharge_pos hz p))
  have hmterm : ∀ p : G.Production R, Tendsto
      (fun t =>
          m R p * (G.stepProdCharge (y t) p)⁻¹) atTop (𝓝 (m R p
              * (G.stepProdCharge z p)⁻¹)) :=
    fun p => (hinv p).const_mul _
  have hsum : Tendsto (fun t => ∑ p : G.Production R,
      m R p * (G.stepProdCharge (y t) p)⁻¹) atTop
      (𝓝 (∑ p : G.Production R, m R p * (G.stepProdCharge z p)⁻¹)) :=
    tendsto_finsetSum _ fun p _ => hmterm p
  have hden : (∑ p : G.Production R, m R p * (G.stepProdCharge z p)⁻¹) ≠ 0 :=
    ne_of_gt (G.sum_mul_inv_stepProdCharge_pos m hm hz)
  exact (tendsto_const_nhds (x := (G.n R : ℝ))).div hsum hden

/-- Applying `PhiAtShares m` to any iterate stays below the limit: fairness supplies a later update
that realizes at least this value. Here the shares `m`, normalised or not, are strictly positive and
`PhiAtShares m` has a nonnegative post-fixed point. -/
lemma PhiAtShares_asyncIterAtShares_le_asyncChargedLfpAtShares (hm : ∀ R p,
    0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) {U : ℕ → Finset V} (hfair : IsFair U) (t : ℕ) (R : V) :
    G.PhiAtShares m (G.asyncIterAtShares m U t) R ≤ G.asyncChargedLfpAtShares m U R := by
  obtain ⟨s, hts, hmem⟩ := hfair R t
  have h1 : G.PhiAtShares m (G.asyncIterAtShares m U t) R
      ≤ G.PhiAtShares m (G.asyncIterAtShares m U s) R :=
    G.PhiAtShares_mono m hm (fun S => G.asyncIterAtShares_nonneg m hm U t S)
      (fun S => G.asyncIterAtShares_monotone m hm U S hts) R
  have h2 : G.PhiAtShares m (G.asyncIterAtShares m U s) R = G.asyncIterAtShares m U (s + 1) R := by
    simp only [asyncIterAtShares, if_pos hmem]
  rw [h2] at h1
  exact le_trans h1 (G.asyncIterAtShares_le_asyncChargedLfpAtShares m hm hb hΦb U (s + 1) R)

/-- **Fixed point, fair schedules.** The asynchronous limit is a fixed point of `PhiAtShares m`, at
strictly positive shares, along a fair schedule and given a nonnegative `b` with `PhiAtShares m b ≤
b`. -/
lemma isFixedPointAtShares_asyncChargedLfpAtShares (hm : ∀ R p,
    0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) {U : ℕ → Finset V} (hfair : IsFair U) :
    ∀ R, G.PhiAtShares m (G.asyncChargedLfpAtShares m U) R
        = G.asyncChargedLfpAtShares m U R := by
  intro R
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto
      (G.tendsto_PhiAtShares_apply m hm (fun S => G.tendsto_asyncIterAtShares m hm hb hΦb U S)
        (fun S => G.zero_le_asyncChargedLfpAtShares m hm hb hΦb U S) R)
      (Filter.Eventually.of_forall fun t => ?_)
    exact G.PhiAtShares_asyncIterAtShares_le_asyncChargedLfpAtShares m hm hb hΦb hfair t R
  · refine ciSup_le fun t => ?_
    refine le_trans (G.asyncIterAtShares_le_PhiAtShares m hm U t R) ?_
    exact G.PhiAtShares_mono m hm (fun S => G.asyncIterAtShares_nonneg m hm U t S)
      (fun S => G.asyncIterAtShares_le_asyncChargedLfpAtShares m hm hb hΦb U t S) R

end Skeleton

end PricedGrammars
