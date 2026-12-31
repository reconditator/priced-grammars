/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareSoftmax
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Pricing.SoftmaxBounds

/-!
# The coercivity / boundary dichotomy

The dichotomy separates the runs of a method in the share-softmax chart into two
arms: the *interior* arm, where the iterates stay bounded **modulo the per-rule
softmax gauge**, and the *boundary* (mask) arm, where they do not and some production's
recentred logit is unbounded below. This file defines the gauge representative and the two
arms' predicates, shows that a run outside the interior arm has a masked production, and shows
that along a subsequence of a boundary run the masked production's share vanishes.

## Main definitions

* `gaugeMax`, `recenter` — the per-rule maximum logit and the gauge
  representative it defines.
* `BoundedModGauge`, `EventuallyBoundedModGauge`, `MaskCoord` — the two arms'
  defining predicates and the masked-production predicate.

## Main results

* `softmaxShare_le_exp_recenter` — a share is at most the production count of its rule times
  the exponential of its recentred logit.
* `boundedModGauge_of_eventually` — a run bounded modulo the gauge on a tail is bounded
  modulo the gauge (needs `[Nonempty V]`).
* `exists_maskCoord_of_not_boundedModGauge` — a run that is not bounded modulo the gauge has
  a masked production (needs `[Nonempty V]`).
* `exists_subseq_tendsto_softmaxShare_zero` — along a subsequence of a run with a masked
  production, that production's recentred logit tends to `−∞` and its share to `0`.

## Modeling decisions

* **A run is any sequence of logit vectors.** `θ : ℕ → ∀ R, G.Production R → ℝ` is arbitrary, and
  its
  shares are `Skeleton.softmaxShare`, a share vector summing to the production count at
  every rule. Nothing here assumes a descent, a line search or a step rule.
* **Standing hypotheses.** `V` is finite and every rule has a production
  (`[∀ R, Nonempty (G.Production R)]`); the two boundedness results also assume `[Nonempty V]`.
* **The gauge representative.** The softmax chart is invariant under adding a constant to a
  rule's whole logit block (`Skeleton.softmaxShare_gauge`), so raw boundedness of a run is
  not a chart-invariant condition: a run can be unbounded while sitting at a single share vector
  for ever. The representative used here is per-rule recentring at the block maximum,
  `recenter θ R p = θ_R(p) − max_q θ_R(q) ≤ 0` (`recenter_nonpos`), which has a zero coordinate
  at every rule (`exists_gaugeMax_eq`).
* **The arms.** `BoundedModGauge` is a uniform floor `−C` on every recentred logit;
  `MaskCoord θ R p` says the recentred logit at `p` drops below every level on every tail.

## Scope

The results hold for every run, however it was produced. The module proves that a run is
bounded modulo the gauge or has a masked production; it does not state that the two arms
exclude each other, nor the uniform share floor or limit points on the interior arm. On the
boundary arm only the masked share is shown to vanish, along a subsequence and with no rate;
nothing is claimed about the chart's derivative there. Nothing is claimed about the values of a
descent method or their limit.

## Tags

softmax, gauge, coercivity, dichotomy
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace CoercivityDichotomy

open PricedGrammars PricedGrammars.Skeleton
open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The gauge representative -/

section Gauge


/-- The per-rule maximum logit — the gauge representative's reference level. -/
noncomputable def gaugeMax (x : ∀ R, G.Production R → ℝ) (R : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (x R)

/-- **The gauge representative**: every rule's logits shifted so that the
largest is `0`. -/
noncomputable def recenter (x : ∀ R, G.Production R → ℝ) : ∀ R, G.Production R → ℝ :=
  fun R p => x R p - gaugeMax x R

/-- Every logit is at most its rule's maximum. -/
theorem le_gaugeMax (x : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    x R p ≤ gaugeMax x R :=
  Finset.le_sup' (x R) (Finset.mem_univ p)

/-- The per-rule maximum is attained at some production. -/
theorem exists_gaugeMax_eq (x : ∀ R, G.Production R → ℝ) (R : V) :
    ∃ p : G.Production R, x R p = gaugeMax x R := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (x R)
  exact ⟨p, hp.symm⟩

/-- The gauge representative is nonpositive. -/
theorem recenter_nonpos (x : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    recenter x R p ≤ 0 := by
  rw [recenter, sub_nonpos]
  exact le_gaugeMax x R p

/-- The softmax share of a production of `R` is at most `n_R`, the production count of `R`, times
the exponential of its recentred logit. -/
theorem softmaxShare_le_exp_recenter (x : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    G.softmaxShare x R p ≤ (G.n R : ℝ) * Real.exp (recenter x R p) := by
  obtain ⟨q, hq⟩ := exists_gaugeMax_eq x R
  have hsub : x R p - x R q = recenter x R p := by rw [recenter, hq]
  have h := Real.logitShare_le_exp_sub (x R) p q
  rw [hsub] at h
  rw [softmaxShare_eq_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Gauge

/-! ### The two arms -/

section Arms


/-- **Bounded modulo the per-rule softmax gauge**: a uniform floor under every
recentred logit of every iterate. -/
def BoundedModGauge (θ : ℕ → ∀ R, G.Production R → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t R (p : G.Production R), -C ≤ recenter (θ t) R p

/-- Boundedness modulo the gauge from some index on. For a sequence it agrees with boundedness
modulo the gauge (`boundedModGauge_of_eventually`). -/
def EventuallyBoundedModGauge (θ : ℕ → ∀ R, G.Production R → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ t, N ≤ t → ∀ R (p : G.Production R), -C ≤ recenter (θ t) R p

/-- **A masked production**: its recentred logit is unbounded below on every
tail of the run. -/
def MaskCoord (θ : ℕ → ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) : Prop :=
  ∀ (C : ℝ) (N : ℕ), ∃ t, N ≤ t ∧ recenter (θ t) R p < C


/-- A run bounded modulo the gauge from some index on is bounded modulo the gauge: a finite initial
segment is bounded by a finite minimum. -/
theorem boundedModGauge_of_eventually {θ : ℕ → ∀ R, G.Production R → ℝ}
    (h : EventuallyBoundedModGauge θ) : BoundedModGauge θ := by
  by_cases hV : IsEmpty V
  · exact ⟨0, fun _ R _ => (hV.false R).elim⟩
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨C, N, hCN⟩ := h
  have : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨Classical.arbitrary V, Classical.arbitrary (G.Production (Classical.arbitrary V))⟩⟩
  obtain ⟨z₀, hz₀⟩ := Finite.exists_min
    (fun z : Fin (N + 1) × ((R : V) × G.Production R) =>
      recenter (θ (z.1 : ℕ)) z.2.1 z.2.2)
  refine ⟨max C (-(recenter (θ ((z₀.1 : ℕ))) z₀.2.1 z₀.2.2)), fun t R p => ?_⟩
  rcases le_or_gt N t with hle | hlt
  · have := hCN t hle R p
    have hCle : C ≤ max C (-(recenter (θ ((z₀.1 : ℕ))) z₀.2.1 z₀.2.2)) := le_max_left _ _
    linarith
  · have hmem : t < N + 1 := by omega
    have := hz₀ (⟨⟨t, hmem⟩, ⟨R, p⟩⟩ : Fin (N + 1) × ((R : V) × G.Production R))
    have hle2 : -(recenter (θ ((z₀.1 : ℕ))) z₀.2.1 z₀.2.2)
        ≤ max C (-(recenter (θ ((z₀.1 : ℕ))) z₀.2.1 z₀.2.2)) := le_max_right _ _
    simp only at this
    linarith

/-- **A run that is not bounded modulo the gauge has a masked production.** The
argument is a minimum over the finite production index, so no subsequence and
no pigeonhole enters: if *no* production were masked, each would have its own
tail floor, and the finitely many floors would combine into one. -/
theorem exists_maskCoord_of_not_boundedModGauge {θ : ℕ → ∀ R, G.Production R → ℝ}
    (h : ¬ BoundedModGauge θ) : ∃ (R : V) (p : G.Production R), MaskCoord θ R p := by
  by_cases hV : IsEmpty V
  · exact absurd ⟨0, fun _ R _ => (hV.false R).elim⟩ h
  have : Nonempty V := not_isEmpty_iff.mp hV
  by_contra hcon
  push Not at hcon
  have hall : ∀ z : (R : V) × G.Production R, ∃ (C : ℝ) (N : ℕ),
      ∀ t, N ≤ t → C ≤ recenter (θ t) z.1 z.2 := by
    intro z
    have := hcon z.1 z.2
    rw [MaskCoord] at this
    push Not at this
    obtain ⟨C, N, hCN⟩ := this
    exact ⟨C, N, fun t ht => hCN t ht⟩
  choose Cf Nf hCN using hall
  have : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨Classical.arbitrary V, Classical.arbitrary (G.Production (Classical.arbitrary V))⟩⟩
  obtain ⟨z₁, hz₁⟩ := Finite.exists_min Cf
  obtain ⟨z₂, hz₂⟩ := Finite.exists_max Nf
  refine h (boundedModGauge_of_eventually ⟨-Cf z₁, Nf z₂, fun t ht R p => ?_⟩)
  have h1 : Cf ⟨R, p⟩ ≤ recenter (θ t) R p :=
    hCN ⟨R, p⟩ t (le_trans (hz₂ ⟨R, p⟩) ht)
  have h2 : Cf z₁ ≤ Cf ⟨R, p⟩ := hz₁ ⟨R, p⟩
  rw [neg_neg]
  linarith

end Arms

/-! ### The interior arm -/

/-! ### The boundary arm: the mask ray -/

section ArmTwo


/-- A masked production's recentred logit diverges to `−∞` along a subsequence,
and its share vanishes there. The extraction is a single diagonal application
of `extraction_forall_of_frequently`. -/
theorem exists_subseq_tendsto_softmaxShare_zero {θ : ℕ → ∀ R, G.Production R → ℝ} {R : V}
    {p : G.Production R} (h : MaskCoord θ R p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => recenter (θ (φ k)) R p) atTop atBot ∧
      Tendsto (fun k => G.softmaxShare (θ (φ k)) R p) atTop (nhds 0) := by
  have hfreq : ∀ n : ℕ, ∃ᶠ t in atTop, recenter (θ t) R p < -(n : ℝ) := by
    intro n
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨t, hNt, ht⟩ := h (-(n : ℝ)) N
    exact ⟨t, hNt, ht⟩
  obtain ⟨φ, hφ, hval⟩ := extraction_forall_of_frequently hfreq
  have hbot : Tendsto (fun k => recenter (θ (φ k)) R p) atTop atBot := by
    refine tendsto_atBot_mono (f := fun k : ℕ => -(k : ℝ)) (fun k => (hval k).le) ?_
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine ⟨φ, hφ, hbot, ?_⟩
  refine squeeze_zero (fun k => (G.softmaxShare_pos (θ (φ k)) R p).le)
    (fun k => softmaxShare_le_exp_recenter (θ (φ k)) R p) ?_
  have := (Real.tendsto_exp_atBot.comp hbot).const_mul ((G.n R : ℝ))
  simpa using this

end ArmTwo

end CoercivityDichotomy

end PricedGrammars
