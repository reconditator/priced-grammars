/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.ConcaveUniqueness
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.GrammarSkeleton
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.Divergence
import PricedGrammars.ChargedOperator.StepAtSharesPersistence
import PricedGrammars.Skeleton.ProductiveWithCost

/-!
# The fixed point and the scheduled iteration of the charged operator at shares

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`
(`Skeleton.chargedPhiAtShares`, production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`) is studied here
at a positive charge `γ` and a share vector `m` (positive, summing to `n_R` at every rule), on a
skeleton. The results are the solve theory of the operator: existence of a nonnegative fixed point
exactly on productive skeletons, its uniqueness, its bounds and minimality, convergence of every
fair scheduled iteration to it, divergence off the productive set, and the correctness of the
stopping rule.

## Main results

* `ChargedSolveDynamics.chargedPhiAtShares_eq_mul_PhiAtShares`,
  `ChargedSolveDynamics.chargedIter_eq_mul_asyncIterAtSharesFrom` — `Φ_{γ,m}(x) = a·Φ^{step}_m(x/a)`
  on the rescaled skeleton, and the scheduled iteration is `a` times the step-charge scheduled
  iteration from `x₀/a`.
* `ChargedSolveDynamics.add_le_chargedPhiAtShares_of_not_isProductive` — at a positive charge, a
  share vector, a nonnegative state and a non-productive rule the operator is at least `γ_min` above
  every lower bound of the state on the non-productive rules, `γ_min` the least charge. That it is
  at least `γ_min` at every rule is `Skeleton.leastCharge_le_chargedPhiAtShares`.
* `ChargedSolveDynamics.exists_isNonnegFixedPoint`,
  `ChargedSolveDynamics.productive_of_isNonnegFixedPoint`,
  `ChargedSolveDynamics.isNonnegFixedPoint_unique`,
  `ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique` — a nonnegative fixed
  point exists iff the skeleton is productive, and there is at most one.
* `ChargedSolveDynamics.le_of_isSupersolution`,
  `ChargedSolveDynamics.isNonnegFixedPoint_bounds` — the fixed point is the least
  supersolution, and `γ_min ≤ Γ̄ ≤ bnd_{γ,m}` (the structural bound is
  a supersolution by `ChargedSolveBracket.isSupersolution_structuralBound`).
* `ChargedSolveDynamics.tendsto_chargedIter`, `ChargedSolveDynamics.chargedIter_properties` — every
  fair scheduled iteration from every nonnegative start converges to the fixed point; from `0` it is
  nondecreasing, at least `γ_min` after each update and below the structural bound; from a
  supersolution it is nonincreasing.
* `ChargedSolveDynamics.add_leastCharge_le_chargedIter`,
  `ChargedSolveDynamics.tendsto_chargedIter_atTop`, `ChargedSolveDynamics.chargedIter_divergence` —
  from `0`, over every window rescheduling every non-productive rule the minimum over the
  non-productive rules rises by at least `γ_min`, and under a fair schedule every non-productive
  coordinate tends to `+∞`.
* `ChargedSolveDynamics.halts_iff_productive` — at every tolerance `ε ∈ (0, γ_min)` and every fair
  schedule, the stopping rule run from `0` halts iff the skeleton is productive.
* `UnnormalizedSharePricing.le_structuralBound_of_isNonnegFixedPoint`,
  `UnnormalizedSharePricing.nonnegFixedPoint_pos` — at positive unnormalised shares, on a skeleton,
  a nonnegative fixed point is positive at every rule and, on a productive skeleton, at most the
  structural bound.
* `Skeleton.tendsto_chargedPhiAtShares_of_tendsto_mult`,
  `Skeleton.exists_subseq_tendsto_isNonnegFixedPoint` — one step passes to the limit
  in the shares and the state together, and a bounded family of nonnegative fixed points of the
  approaching systems has a subsequence converging to a nonnegative fixed point at the limiting
  closed share vector.

## Modeling decisions

* **A floor, not the least charge, for the transfer.** The transfer to the step charge divides by
  any `a` with `0 < a ≤ γ` (from `Skeleton.IsPositiveCharge.exists_floor`), so the
  existence and uniqueness results need no production to exist; the rescaled skeleton is the
  `Skeleton.rescaledGraph`, which carries the cost `γ/a − 1`, and the step-charge
  results (`fixedPointAtShares_unique`, `isFixedPointAtShares_stepChargedLfpAtShares`,
  `tendsto_asyncIterAtSharesFrom_of_fixedPointAtShares`) are read through it. No statement reads the
  `cost` field of the skeleton itself; the productivity transfer passes through it only to rebuild
  the
  skeleton from the rescaled one.
* **Direct arguments for the order facts.** Monotonicity of the iteration, the floor, the
  structural bound and the divergence are proved at the charge `γ` itself, from the monotonicity
  of the operator on the nonnegative orthant (`Skeleton.chargedPhiAtShares_mono`) and the
  harmonic floor; the rise of the minimum uses only that every production of a non-productive rule
  references a non-productive rule.
* **Hypotheses as used.** Existence and uniqueness need only positive unnormalised shares; the
  floor, the non-existence direction, the divergence and the stopping rule use the share
  normalization. The bundled statements keep the premises of their clauses (a first update of a
  rule, a first time by which every non-productive rule is rescheduled) although the proofs do not
  read them: the floor holds after every update (`leastCharge_le_chargedIter_succ`) and the rise of
  the minimum over every rescheduling window (`add_leastCharge_le_chargedIter`). The divergence
  statement does not assume the skeleton non-productive; it speaks only of its non-productive rules.

## Scope

Every result assumes a positive charge. Existence of the fixed point on a productive skeleton and
its uniqueness on every skeleton need only positive unnormalised shares; the non-existence
direction, the floor, the divergence and the stopping rule assume a share vector; so do the bundled
`ChargedSolveDynamics.isNonnegFixedPoint_bounds` and `ChargedSolveDynamics.chargedIter_properties`,
while convergence to a given fixed point and its minimality
(`ChargedSolveDynamics.tendsto_chargedIter`, `ChargedSolveDynamics.le_of_isSupersolution`) need only
positive unnormalised shares. Nothing here bounds a rate of convergence, a distance from a halted
state to the fixed point, or the number of steps before halting. No probability row is formed.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace ChargedSolveDynamics

open Skeleton

variable {V : Type*} [Fintype V]

/-! ### The rescaled step skeleton -/

section Rescale

variable (G : Skeleton V)

/-- **The operator through the rescaled skeleton**: `Φ_{γ,m}(x)(R) = a·Φ^{step}_m(x/a)(R)`, the
step-charge operator being that of the rescaled skeleton. -/
theorem chargedPhiAtShares_eq_mul_PhiAtShares (γ m : ∀ R, G.Production R → ℝ) {a : ℝ} (ha : 0 < a)
    (hγa : ∀ R p, a ≤ γ R p) (x : V → ℝ) (R : V) :
    G.chargedPhiAtShares γ m x R = a * (rescaledGraph G γ ha hγa).PhiAtShares m (fun S =>
        x S / a) R := by
  change (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
    = a * ((G.n R : ℝ) / ∑ p : G.Production R,
      m R p * (1 + (γ R p / a - 1) + ∑ S, (G.mult R p S : ℝ) * (x S / a))⁻¹)
  have hsum : ∑ p : G.Production R,
      m R p * (1 + (γ R p / a - 1) + ∑ S, (G.mult R p S : ℝ) * (x S / a))⁻¹
      = a * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hw : 1 + (γ R p / a - 1) + ∑ S, (G.mult R p S : ℝ) * (x S / a)
        = G.prodCharge γ x p / a := by
      simp only [prodCharge, add_div, Finset.sum_div, mul_div_assoc]
      ring
    rw [hw, inv_div]
    ring
  rw [hsum, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']

/-- The step-charge operator of the rescaled skeleton at `x/a` is `Φ_{γ,m}(x)/a`. -/
theorem PhiAtShares_rescaledGraph (γ m : ∀ R, G.Production R → ℝ) {a : ℝ} (ha : 0 < a)
    (hγa : ∀ R p, a ≤ γ R p) (x : V → ℝ) (R : V) :
    (rescaledGraph G γ ha hγa).PhiAtShares m (fun S =>
        x S / a) R = G.chargedPhiAtShares γ m x R / a := by
  rw [chargedPhiAtShares_eq_mul_PhiAtShares G γ m ha hγa, mul_div_cancel_left₀ _ ha.ne']

/-- The rescaled skeleton `rescaledGraph` is productive iff the skeleton is. Here `a` is a positive
lower bound of the function `γ` in place of the charge. -/
theorem productive_rescaledGraph_iff (γ : ∀ R, G.Production R → ℝ) {a : ℝ} (ha : 0 < a)
    (hγa : ∀ R p, a ≤ γ R p) : (rescaledGraph G γ ha hγa).Productive ↔ G.Productive :=
  ⟨fun h => Skeleton.productive_withCost h G.cost G.cost_nonneg,
    fun h => Skeleton.productive_withCost h _ _⟩

/-- **The scheduled iteration through the rescaled skeleton**: the iteration of `Φ_{γ,m}` from `x₀`
is `a` times the step-charge iteration of the rescaled skeleton from `x₀/a`, along the same
schedule. Here `a` is a positive lower bound of the function `γ` in place of the charge. -/
theorem chargedIter_eq_mul_asyncIterAtSharesFrom [DecidableEq V] (γ m : ∀ R, G.Production R → ℝ) {a
    : ℝ}
    (ha : 0 < a) (hγa : ∀ R p, a ≤ γ R p) (U : ℕ → Finset V) (x₀ : V → ℝ) (t : ℕ) (R : V) :
    G.chargedIter γ m U x₀ t R
      = a * (rescaledGraph G γ ha hγa).asyncIterAtSharesFrom m (fun S => x₀ S / a) U t R := by
  induction t generalizing R with
  | zero =>
    change x₀ R = a * (x₀ R / a)
    field_simp
  | succ t ih =>
    have hstate : (fun S => G.chargedIter γ m U x₀ t S / a)
        = (rescaledGraph G γ ha hγa).asyncIterAtSharesFrom m (fun S => x₀ S / a) U t := by
      funext S
      rw [ih S, mul_div_cancel_left₀ _ ha.ne']
    rw [chargedIter_succ]
    simp only [asyncIterAtSharesFrom]
    split_ifs with hR
    · rw [chargedPhiAtShares_eq_mul_PhiAtShares G γ m ha hγa, hstate]
    · exact ih R

end Rescale

/-! ### The operator at a share vector -/

section Operator

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- At a positive charge every production charge of a nonnegative state is positive. -/
theorem prodCharge_pos (hγ : G.IsPositiveCharge γ) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V}
    (p : G.Production R) : 0 < G.prodCharge γ x p :=
  lt_of_lt_of_le (hγ R p) (le_add_of_nonneg_right
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)))

/-- **The rise at a non-productive rule**: on a skeleton, at a positive charge with
floor `c ≤ γ` and a share vector, if `x ≥ 0` and `μ` bounds `x` from below on the non-productive
rules, then `Φ_{γ,m}(x) ≥ c + μ` at every non-productive rule. -/
theorem add_le_chargedPhiAtShares_of_not_isProductive (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {c : ℝ} (hc : ∀ R p, c ≤ γ R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    {μ : ℝ} (hμ : ∀ S, ¬ G.IsProductive S → μ ≤ x S) {R : V} (hR : ¬ G.IsProductive R) :
    c + μ ≤ G.chargedPhiAtShares γ m x R := by
  by_cases hL : 0 < c + μ
  · refine le_chargedPhiAtShares_of_le_prodCharge hm hL fun p => ?_
    obtain ⟨S, hS, hSnp⟩ := G.exists_unproductive_reference hR p
    have h1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
    have h2 : (G.mult R p S : ℝ) * x S ≤ ∑ S', (G.mult R p S' : ℝ) * x S' :=
      Finset.single_le_sum (f := fun S' => (G.mult R p S' : ℝ) * x S')
        (fun S' _ => mul_nonneg (Nat.cast_nonneg _) (hx S')) (Finset.mem_univ S)
    have h3 : x S ≤ (G.mult R p S : ℝ) * x S := le_mul_of_one_le_left (hx S) h1
    have h4 := hμ S hSnp
    have h5 := hc R p
    unfold prodCharge
    linarith
  · exact (not_lt.mp hL).trans
      (chargedPhiAtShares_nonneg (fun R p => (hm.1 R p).le) (fun R p => (hγ R p).le) hx R)

/-- The zero state is a subsolution at a positive charge and positive unnormalised shares. -/
theorem isSubsolution_zero (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    G.IsSubsolution γ m 0 :=
  ⟨fun _ => le_rfl, fun R =>
    chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) (fun _ => le_rfl) R⟩

end Operator

/-! ### The scheduled iteration: order facts -/

section Iteration

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ} [DecidableEq V] {U : ℕ → Finset V}

/-- The scheduled iteration from a nonnegative start stays nonnegative. Here `γ` is a positive
charge and `m` unnormalised shares. -/
theorem chargedIter_nonneg (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (t : ℕ) (R : V) : 0 ≤ G.chargedIter γ m U x₀ t R := by
  induction t generalizing R with
  | zero => exact hx₀ R
  | succ t ih =>
    rw [chargedIter_succ]
    split_ifs
    · exact chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) ih R
    · exact ih R

/-- **Supersolutions bound the iteration**: from a nonnegative start below a supersolution `y`,
every state of the scheduled iteration is below `y`. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem chargedIter_le_of_isSupersolution (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S)
    (hx₀y : ∀ S, x₀ S ≤ y S) (t : ℕ) (R : V) : G.chargedIter γ m U x₀ t R ≤ y R := by
  induction t generalizing R with
  | zero => exact hx₀y R
  | succ t ih =>
    rw [chargedIter_succ]
    split_ifs
    · exact (chargedPhiAtShares_mono hm ih
        (fun R p => prodCharge_pos hγ (chargedIter_nonneg hγ hm hx₀ t) p) R).trans (hy.2 R)
    · exact ih R

/-- A state below its own image steps up. -/
theorem chargedIter_le_succ_of_le_chargedPhiAtShares {x₀ : V → ℝ} {t : ℕ}
    (h : ∀ R, G.chargedIter γ m U x₀ t R ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R)
    (R : V) : G.chargedIter γ m U x₀ t R ≤ G.chargedIter γ m U x₀ (t + 1) R := by
  rw [chargedIter_succ]
  split_ifs
  exacts [h R, le_rfl]

/-- A state above its own image steps down. -/
theorem chargedIter_succ_le_of_chargedPhiAtShares_le {x₀ : V → ℝ} {t : ℕ}
    (h : ∀ R, G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R ≤ G.chargedIter γ m U x₀ t R)
    (R : V) : G.chargedIter γ m U x₀ (t + 1) R ≤ G.chargedIter γ m U x₀ t R := by
  rw [chargedIter_succ]
  split_ifs
  exacts [h R, le_rfl]

/-- From a subsolution, every state of the scheduled iteration is a subsolution. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem chargedIter_le_chargedPhiAtShares_of_isSubsolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ} (hx₀ : G.IsSubsolution γ m x₀) (t : ℕ) :
    ∀ R, G.chargedIter γ m U x₀ t R ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R := by
  induction t with
  | zero => exact hx₀.2
  | succ t ih =>
    intro R
    have hle := chargedIter_le_succ_of_le_chargedPhiAtShares ih
    have hmono : G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R
        ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ (t + 1)) R :=
      chargedPhiAtShares_mono hm hle (fun R p =>
          prodCharge_pos hγ (chargedIter_nonneg hγ hm hx₀.1 t) p) R
    rw [chargedIter_succ G γ m U x₀ t R]
    split_ifs
    · exact hmono
    · exact (ih R).trans hmono

/-- From a supersolution, every state of the scheduled iteration is a supersolution. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem chargedPhiAtShares_le_chargedIter_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : G.IsSupersolution γ m y) (t : ℕ) :
    ∀ R, G.chargedPhiAtShares γ m (G.chargedIter γ m U y t) R ≤ G.chargedIter γ m U y t R := by
  induction t with
  | zero => exact hy.2
  | succ t ih =>
    intro R
    have hle := chargedIter_succ_le_of_chargedPhiAtShares_le ih
    have hmono : G.chargedPhiAtShares γ m (G.chargedIter γ m U y (t + 1)) R
        ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U y t) R :=
      chargedPhiAtShares_mono hm hle
        (fun R p => prodCharge_pos hγ (chargedIter_nonneg hγ hm hy.1 (t + 1)) p) R
    rw [chargedIter_succ G γ m U y t R]
    split_ifs
    · exact hmono
    · exact hmono.trans (ih R)

/-- **From a subsolution the iteration is nondecreasing.** Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem monotone_chargedIter_of_isSubsolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ} (hx₀ : G.IsSubsolution γ m x₀) :
    Monotone (G.chargedIter γ m U x₀) :=
  monotone_nat_of_le_succ fun t R => chargedIter_le_succ_of_le_chargedPhiAtShares
    (chargedIter_le_chargedPhiAtShares_of_isSubsolution hγ hm hx₀ t) R

/-- **From a supersolution the iteration is nonincreasing.** Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem antitone_chargedIter_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : G.IsSupersolution γ m y) :
    Antitone (G.chargedIter γ m U y) :=
  antitone_nat_of_succ_le fun t R => chargedIter_succ_le_of_chargedPhiAtShares_le
    (chargedPhiAtShares_le_chargedIter_of_isSupersolution hγ hm hy t) R

/-- **Every update is at least the least charge**: at a share vector, from a nonnegative start, the
state after an update of `R` is at least `γ_min` at `R`. Here `γ` is a positive charge. -/
theorem leastCharge_le_chargedIter_succ [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S)
    {t : ℕ} {R : V} (hR : R ∈ U t) : G.leastCharge γ ≤ G.chargedIter γ m U x₀ (t + 1) R := by
  rw [chargedIter_succ, if_pos hR]
  exact Skeleton.leastCharge_le_chargedPhiAtShares hγ hm (chargedIter_nonneg hγ hm.1 hx₀ t)

/-- **A convergent iteration halts**: under a fair schedule, if the scheduled iteration from `x₀`
converges, the stopping rule run from `x₀` halts at every positive tolerance. -/
theorem halts_of_tendsto (hU : IsFair U) {x₀ x : V → ℝ}
    (hconv : Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    G.Halts γ m U x₀ ε := by
  classical
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hconv (ε / 2) (half_pos hε)
  obtain ⟨b, hb⟩ := hU.exists_window T
  have hnear : ∀ t, T ≤ t → ∀ R, |G.chargedIter γ m U x₀ t R - x R| < ε / 2 :=
    fun t ht R => by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ R).trans_lt (hT t ht)
  have hwin : G.IsStopWindow γ m U x₀ ε T (max T b) := by
    refine ⟨le_max_left _ _, fun R => ?_, fun R => ?_⟩
    · obtain ⟨s, h1, h2, h3⟩ := hb R
      exact ⟨s, h1, h2.trans_le (le_max_right _ _), h3⟩
    · have h1 := hnear (max T b) (le_max_left _ _) R
      have h2 := hnear T le_rfl R
      have h3 := abs_sub_le (G.chargedIter γ m U x₀ (max T b) R) (x R)
        (G.chargedIter γ m U x₀ T R)
      rw [abs_sub_comm (x R)] at h3
      linarith
  have hex : ∃ t, ∃ a, G.IsStopWindow γ m U x₀ ε a t := ⟨_, _, hwin⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t' ht' a ha => Nat.find_min hex ht' ⟨a, ha⟩⟩

end Iteration

/-! ### The fixed point -/

section FixedPoint

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- **Existence on a productive skeleton**: at a positive charge and positive unnormalised shares, a
productive skeleton carries a nonnegative fixed point of `Φ_{γ,m}`. -/
theorem exists_isNonnegFixedPoint (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    (hG : G.Productive) : ∃ Γ, G.IsNonnegFixedPoint γ m Γ := by
  obtain ⟨a, ha, hγa⟩ := hγ.exists_floor
  have hG' := (productive_rescaledGraph_iff G γ ha hγa).2 hG
  refine ⟨fun R => a * (rescaledGraph G γ ha hγa).stepChargedLfpAtShares m R,
    fun R => mul_nonneg ha.le ((rescaledGraph G γ ha hγa).zero_le_stepChargedLfpAtShares
        m hm R),
    fun R => ?_⟩
  have hstate : (fun S => a * (rescaledGraph G γ ha hγa).stepChargedLfpAtShares m S / a)
      = (rescaledGraph G γ ha hγa).stepChargedLfpAtShares m :=
    funext fun S => mul_div_cancel_left₀ _ ha.ne'
  rw [chargedPhiAtShares_eq_mul_PhiAtShares G γ m ha hγa, hstate,
    (rescaledGraph G γ ha hγa).isFixedPointAtShares_stepChargedLfpAtShares m hm hG' R]

/-- **No fixed point off the productive set**: on a skeleton, at a positive charge
and a share vector, a nonnegative fixed point forces the skeleton to be productive. -/
theorem productive_of_isNonnegFixedPoint (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.Productive := by
  classical
  by_contra hG
  obtain ⟨R₀, hR₀⟩ := not_forall.mp hG
  obtain ⟨c, hc, hγc⟩ := hγ.exists_floor
  obtain ⟨S, hSmem, hSmin⟩ := (Finset.univ.filter fun S => ¬ G.IsProductive S).exists_min_image Γ
    ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR₀⟩⟩
  have h := add_le_chargedPhiAtShares_of_not_isProductive hγ hm hγc hΓ.1 (μ := Γ S)
    (fun S' hS' => hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩))
    (Finset.mem_filter.1 hSmem).2
  rw [hΓ.2 S] at h
  linarith

/-- **Uniqueness**: at a positive charge and positive unnormalised shares there is at most one
nonnegative fixed point of `Φ_{γ,m}`, on every skeleton. -/
theorem isNonnegFixedPoint_unique (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    {Γ Γ' : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hΓ' : G.IsNonnegFixedPoint γ m Γ') :
    Γ = Γ' := by
  obtain ⟨a, ha, hγa⟩ := hγ.exists_floor
  have hfix : ∀ {Y : V → ℝ}, G.IsNonnegFixedPoint γ m Y →
      ∀ R, (rescaledGraph G γ ha hγa).PhiAtShares m (fun S => Y S / a) R = Y R / a := fun hY R => by
    rw [PhiAtShares_rescaledGraph, hY.2 R]
  have h := (rescaledGraph G γ ha hγa).fixedPointAtShares_unique m hm
    (fun S => div_nonneg (hΓ.1 S) ha.le) (fun S => div_nonneg (hΓ'.1 S) ha.le) (hfix hΓ)
    (hfix hΓ')
  funext R
  exact (div_left_inj' ha.ne').1 (congrFun h R)

end FixedPoint

/-! ### Convergence, bounds and minimality -/

section Convergence

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- **Convergence of every fair iteration**: on a skeleton, at a positive charge and
positive unnormalised shares, if `Γ` is a nonnegative fixed point then the scheduled iteration from
every nonnegative start converges to `Γ` under every fair schedule. -/
theorem tendsto_chargedIter [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {U : ℕ → Finset V} (hU : IsFair U) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) :
    Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 Γ) := by
  obtain ⟨a, ha, hγa⟩ := hγ.exists_floor
  rw [tendsto_pi_nhds]
  intro R
  have hlim := ((rescaledGraph G γ ha hγa).tendsto_asyncIterAtSharesFrom_of_fixedPointAtShares m hm
    (Y := fun S => Γ S / a) (fun S => div_nonneg (hΓ.1 S) ha.le)
    (fun R => by rw [PhiAtShares_rescaledGraph, hΓ.2 R]) (x₀ := fun S => x₀ S / a)
    (fun S => div_nonneg (hx₀ S) ha.le) hU R).const_mul a
  have hΓR : a * (Γ R / a) = Γ R := mul_div_cancel₀ _ ha.ne'
  rw [hΓR] at hlim
  exact Tendsto.congr (fun t =>
      (chargedIter_eq_mul_asyncIterAtSharesFrom G γ m ha hγa U x₀ t R).symm)
    hlim

/-- **The fixed point is the least supersolution**: on a skeleton, at a positive
charge and positive unnormalised shares, a nonnegative fixed point lies below every
supersolution. -/
theorem le_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {y : V
        → ℝ}
    (hy : G.IsSupersolution γ m y) : Γ ≤ y := by
  classical
  intro R
  have hconv := tendsto_pi_nhds.1
    (tendsto_chargedIter hγ hm hΓ isFair_const_univ (x₀ := 0) fun _ => le_rfl) R
  exact le_of_tendsto' hconv fun t =>
    chargedIter_le_of_isSupersolution hγ hm hy (fun _ => le_rfl) (fun S => hy.1 S) t R

end Convergence

/-! ### Divergence off the productive set, and the stopping rule -/

section Divergence

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

variable [DecidableEq V] [Nonempty ((R : V) × G.Production R)]

/-- **The minimum over the non-productive rules rises by the least charge**: on a skeleton,
at a positive charge and a share vector, from `0`, if every non-productive rule is updated at
some time in `[t, t')` and `μ` bounds the state at time `t` from below on the non-productive
rules, then every non-productive coordinate at time `t'` is at least `μ + γ_min`. -/
theorem add_leastCharge_le_chargedIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {U : ℕ → Finset V} {t t' : ℕ}
    (hwin : ∀ R, ¬ G.IsProductive R → ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s) {μ : ℝ}
    (hμ : ∀ S, ¬ G.IsProductive S → μ ≤ G.chargedIter γ m U 0 t S) {R : V}
    (hR : ¬ G.IsProductive R) : μ + G.leastCharge γ ≤ G.chargedIter γ m U 0 t' R := by
  obtain ⟨s, hts, hst, hRs⟩ := hwin R hR
  have hmono := monotone_chargedIter_of_isSubsolution (U := U) hγ hm.1 (isSubsolution_zero hγ hm.1)
  have h1 : G.chargedIter γ m U 0 (s + 1) R ≤ G.chargedIter γ m U 0 t' R := hmono hst R
  have h2 : G.leastCharge γ + μ ≤ G.chargedIter γ m U 0 (s + 1) R := by
    rw [chargedIter_succ, if_pos hRs]
    exact add_le_chargedPhiAtShares_of_not_isProductive hγ hm (fun R p => leastCharge_le γ R p)
      (chargedIter_nonneg hγ hm.1 (fun _ => le_rfl) s)
      (fun S hS => (hμ S hS).trans (hmono hts S)) hR
  linarith

/-- **Divergence off the productive set**: on a skeleton, at a positive charge and a
share vector, under a fair schedule, the iteration from `0` tends to `+∞` at every non-productive
rule. -/
theorem tendsto_chargedIter_atTop (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {U : ℕ → Finset V} (hU : IsFair U) {R : V}
    (hR : ¬ G.IsProductive R) : Tendsto (fun t => G.chargedIter γ m U 0 t R) atTop atTop := by
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hmono := monotone_chargedIter_of_isSubsolution (U := U) hγ hm.1 (isSubsolution_zero hγ hm.1)
  have key : ∀ k : ℕ, ∃ T, ∀ S, ¬ G.IsProductive S →
      (k : ℝ) * G.leastCharge γ ≤ G.chargedIter γ m U 0 T S := by
    intro k
    induction k with
    | zero => exact ⟨0, fun S _ => by simp⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨T', hT'⟩ := hU.exists_window T
      refine ⟨T', fun S hS => ?_⟩
      have := add_leastCharge_le_chargedIter hγ hm (fun R _ => hT' R) hT hS
      push_cast
      linarith
  rw [tendsto_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge (b / G.leastCharge γ)
  obtain ⟨T, hT⟩ := key k
  rw [eventually_atTop]
  refine ⟨T, fun t ht => ?_⟩
  have h1 : b ≤ (k : ℝ) * G.leastCharge γ := by rwa [div_le_iff₀ hc] at hk
  exact h1.trans ((hT R hR).trans (hmono ht R))

end Divergence

/-! ### The solve theory, bundled -/

section SolveTheory

/-- **Existence iff productive, and uniqueness**: on a skeleton, at a positive charge
and a share vector, `Φ_{γ,m}` has a nonnegative fixed point iff the skeleton is productive, and
it has at most one. -/
theorem exists_isNonnegFixedPoint_iff_and_unique (G : Skeleton V)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ((∃ Γ, G.IsNonnegFixedPoint γ m Γ) ↔ G.Productive) ∧
    ∀ Γ Γ', G.IsNonnegFixedPoint γ m Γ → G.IsNonnegFixedPoint γ m Γ' → Γ = Γ' :=
  ⟨⟨fun ⟨_, hΓ⟩ => productive_of_isNonnegFixedPoint hγ hm hΓ,
      exists_isNonnegFixedPoint hγ hm.1⟩,
    fun _ _ hΓ hΓ' => isNonnegFixedPoint_unique hγ hm.1 hΓ hΓ'⟩

/-- **Bounds and minimality of the fixed point**: on a productive skeleton, at a
positive charge and a share vector, a nonnegative fixed point `Γ` satisfies `γ_min ≤ Γ ≤ bnd_{γ,m}`
and lies below every supersolution. -/
theorem isNonnegFixedPoint_bounds (G : Skeleton V) [Nonempty ((R : V) × G.Production
    R)]
    (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ R, G.leastCharge γ ≤ Γ R ∧ Γ R ≤ G.structuralBound γ m R) ∧
    ∀ y, G.IsSupersolution γ m y → Γ ≤ y :=
  ⟨fun R => ⟨(Skeleton.leastCharge_le_chargedPhiAtShares hγ hm hΓ.1).trans_eq (hΓ.2 R),
      le_of_isSupersolution hγ hm.1 hΓ
        (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm.1) R⟩,
    fun _ hy => le_of_isSupersolution hγ hm.1 hΓ hy⟩

/-- **The scheduled iteration on a productive skeleton**: at a positive charge and a
share vector, given a nonnegative fixed point `Γ` and a fair schedule: the iteration from every
nonnegative start converges to `Γ`; from `0` it is nondecreasing, at least `γ_min` at a rule after
every update of that rule, and below the structural bound; from a supersolution it is
nonincreasing. -/
theorem chargedIter_properties (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (U : ℕ → Finset V) (hU : IsFair U) :
    (∀ x₀ : V → ℝ, 0 ≤ x₀ → Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 Γ)) ∧
    Monotone (G.chargedIter γ m U 0) ∧
    (∀ t R, R ∈ U t →
      G.leastCharge γ ≤ G.chargedIter γ m U 0 (t + 1) R) ∧
    (∀ t R, G.chargedIter γ m U 0 t R ≤ G.structuralBound γ m R) ∧
    ∀ y, G.IsSupersolution γ m y → Antitone (G.chargedIter γ m U y) :=
  ⟨fun _ hx₀ => tendsto_chargedIter hγ hm.1 hΓ hU hx₀,
    monotone_chargedIter_of_isSubsolution hγ hm.1 (isSubsolution_zero hγ hm.1),
    fun _ _ hR => leastCharge_le_chargedIter_succ hγ hm (fun _ => le_rfl) hR,
    fun t R => chargedIter_le_of_isSupersolution hγ hm.1
      (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm.1) (fun _ => le_rfl)
      (G.structuralBound_nonneg (fun R p => (hγ R p).le) (fun R p => (hm.1 R p).le)) t R,
    fun _ hy => antitone_chargedIter_of_isSupersolution hγ hm.1 hy⟩

/-- **Divergence and the rise of the minimum**: on a skeleton, at a positive charge and
a share vector, under a fair schedule, from `0`: every non-productive coordinate tends to `+∞`, and
over every window `[t, t')` in which every non-productive rule is updated, every non-productive
coordinate at `t'` is at least `γ_min` above some non-productive coordinate at `t`. -/
theorem chargedIter_divergence (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (U : ℕ → Finset V) (hU : IsFair U) :
    (∀ R, ¬ G.IsProductive R → Tendsto (fun t => G.chargedIter γ m U 0 t R) atTop atTop) ∧
    ∀ t t' : ℕ,
      (∀ R, ¬ G.IsProductive R → ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s) →
      ∀ R', ¬ G.IsProductive R' → ∃ S, ¬ G.IsProductive S ∧
        G.chargedIter γ m U 0 t S + G.leastCharge γ ≤ G.chargedIter γ m U 0 t' R' := by
  classical
  refine ⟨fun R hR => tendsto_chargedIter_atTop hγ hm hU hR, fun t t' hwin R' hR' => ?_⟩
  obtain ⟨S, hSmem, hSmin⟩ := (Finset.univ.filter fun S => ¬ G.IsProductive S).exists_min_image
    (fun S => G.chargedIter γ m U 0 t S) ⟨R', Finset.mem_filter.2 ⟨Finset.mem_univ _, hR'⟩⟩
  exact ⟨S, (Finset.mem_filter.1 hSmem).2, add_leastCharge_le_chargedIter hγ hm hwin
    (fun S' hS' => hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩)) hR'⟩

/-- **The stopping rule stops exactly on productive skeletons**: at a positive charge
and a share vector, under a fair schedule, at every tolerance `0 < ε < γ_min`, the stopping rule run
from `0` halts iff the skeleton is productive. -/
theorem halts_iff_productive (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (U : ℕ → Finset V) (hU : IsFair U)
    (ε : ℝ) (hε : 0 < ε) (hεc : ε < G.leastCharge γ) :
    G.Halts γ m U 0 ε ↔ G.Productive := by
  classical
  constructor
  · rintro ⟨t, ⟨a, -, hsched, hclose⟩, -⟩
    by_contra hG
    obtain ⟨R₀, hR₀⟩ := not_forall.mp hG
    obtain ⟨S, hSmem, hSmin⟩ := (Finset.univ.filter fun S => ¬ G.IsProductive S).exists_min_image
      (fun S => G.chargedIter γ m U 0 a S) ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR₀⟩⟩
    have hrise := add_leastCharge_le_chargedIter hγ hm (fun R _ => hsched R)
      (μ := G.chargedIter γ m U 0 a S)
      (fun S' hS' => hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩))
      (Finset.mem_filter.1 hSmem).2
    have h1 := hclose S
    have h2 := le_abs_self (G.chargedIter γ m U 0 t S - G.chargedIter γ m U 0 a S)
    linarith
  · intro hG
    obtain ⟨Γ, hΓ⟩ := exists_isNonnegFixedPoint hγ hm.1 hG
    have hconv := tendsto_chargedIter hγ hm.1 hΓ hU (x₀ := 0) (fun _ => le_rfl)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hconv (ε / 2) (half_pos hε)
    obtain ⟨b, hb⟩ := hU.exists_window T
    have hnear : ∀ t, T ≤ t → ∀ R, |G.chargedIter γ m U 0 t R - Γ R| < ε / 2 :=
      fun t ht R => by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist _ _ R).trans_lt (hT t ht)
    have hwin : G.IsStopWindow γ m U 0 ε T (max T b) := by
      refine ⟨le_max_left _ _, fun R => ?_, fun R => ?_⟩
      · obtain ⟨s, h1, h2, h3⟩ := hb R
        exact ⟨s, h1, h2.trans_le (le_max_right _ _), h3⟩
      · have h1 := hnear (max T b) (le_max_left _ _) R
        have h2 := hnear T le_rfl R
        have h3 := abs_sub_le (G.chargedIter γ m U 0 (max T b) R) (Γ R)
          (G.chargedIter γ m U 0 T R)
        rw [abs_sub_comm (Γ R)] at h3
        linarith
    have hex : ∃ t, ∃ a, G.IsStopWindow γ m U 0 ε a t := ⟨_, _, hwin⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun t' ht' a ha => Nat.find_min hex ht' ⟨a, ha⟩⟩

end SolveTheory

end ChargedSolveDynamics

namespace UnnormalizedSharePricing

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-- **The ceiling at unnormalised shares**: on a productive skeleton, a nonnegative
fixed point at a positive charge and positive unnormalised shares is at most the structural
bound. -/
theorem le_structuralBound_of_isNonnegFixedPoint (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : Γ R ≤ G.structuralBound γ m R :=
  ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ
    (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm) R

variable {Γ : V → ℝ}

/-- On a skeleton, a nonnegative fixed point at a positive charge and positive
unnormalised shares is positive. -/
theorem nonnegFixedPoint_pos (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares
    m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : 0 < Γ R := by
  rw [← hΓ.2 R]
  exact chargedPhiAtShares_pos hm fun p => ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p

end UnnormalizedSharePricing

/-! ### One step, and limits of fixed points, at a closed share vector -/

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **One step passes to the limit, shares and state together.** As families converge to a closed
share vector and the states converge to a nonnegative state, the update converges to the update at
the boundary point: the dying shares kill their own terms, and the surviving ones carry the state's
limit. Here `γ` is a positive charge. -/
theorem tendsto_chargedPhiAtShares_of_tendsto_mult (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar) {m : ℕ → G.ProdFun} {x : ℕ → V → ℝ}
    {y : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)))
    (hxlim : ∀ S, Tendsto (fun t => x t S) atTop (𝓝 (y S))) (R : V) :
    Tendsto (fun t =>
        G.chargedPhiAtShares γ (m t) (x t) R) atTop (𝓝 (G.chargedPhiAtShares γ mbar y R)) := by
  have hcm : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hy p
  have hw : ∀ p : G.Production R,
      Tendsto (fun t => G.prodCharge γ (x t) p) atTop (𝓝 (G.prodCharge γ y p)) := by
    intro p
    simp only [prodCharge]
    exact Filter.Tendsto.const_add _ (tendsto_finsetSum _ fun S _ => (hxlim S).const_mul _)
  have hsum : Tendsto (fun t => ∑ p : G.Production R, m t R p * (G.prodCharge γ (x t) p)⁻¹) atTop
      (𝓝 (∑ p : G.Production R, mbar R p * (G.prodCharge γ y p)⁻¹)) :=
    tendsto_finsetSum _ fun p _ => (hmlim R p).mul ((hw p).inv₀ (hcm p).ne')
  have hden : (∑ p : G.Production R, mbar R p * (G.prodCharge γ y p)⁻¹) ≠ 0 := by
    obtain ⟨p₀, hp₀⟩ := IsClosedShare.supportMask_nonempty G hmbar
    refine ne_of_gt (lt_of_lt_of_le
      (mul_pos ((G.mem_supportMask mbar p₀).mp hp₀) (inv_pos.mpr (hcm p₀))) ?_)
    exact Finset.single_le_sum
      (fun q _ => mul_nonneg (hmbar.1 R q) (inv_nonneg.mpr (hcm q).le)) (Finset.mem_univ p₀)
  have h := (tendsto_const_nhds (x := (G.n R : ℝ)) (f := atTop (α := ℕ))).div hsum hden
  rw [chargedPhiAtShares_apply]
  exact h.congr fun t => (chargedPhiAtShares_apply).symm

/-- **Bolzano–Weierstrass on a box of states.** A family of nonnegative fixed points of the
approaching systems, bounded above by one vector, has a subsequence whose limit is a nonnegative
fixed point of the operator at the boundary point. Here `γ` is a positive charge and the limit
`mbar` of the shares is a closed share. -/
theorem exists_subseq_tendsto_isNonnegFixedPoint (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar) {m : ℕ → G.ProdFun} {Γ : ℕ → V → ℝ}
    {B : V → ℝ} (hΓ : ∀ t S, 0 ≤ Γ t S) (hΓB : ∀ t S, Γ t S ≤ B S)
    (hfix : ∀ t R, G.chargedPhiAtShares γ (m t) (Γ t) R = Γ t R)
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p))) :
    ∃ (y : V → ℝ) (ms : ℕ → ℕ), StrictMono ms ∧ (∀ S, 0 ≤ y S) ∧
      (∀ R, G.chargedPhiAtShares γ mbar y R = y R) ∧ Tendsto (fun n => Γ (ms n)) atTop (𝓝 y) := by
  have hcpt : IsCompact (Set.univ.pi fun S => Set.Icc (0 : ℝ) (B S)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ t, Γ t ∈ Set.univ.pi fun S => Set.Icc (0 : ℝ) (B S) :=
    fun t _ _ => ⟨hΓ t _, hΓB t _⟩
  obtain ⟨y, hy, ms, hms, hlim⟩ := hcpt.tendsto_subseq hmem
  have hy0 : ∀ S, 0 ≤ y S := fun S => (hy S (Set.mem_univ S)).1
  refine ⟨y, ms, hms, hy0, fun R => ?_, hlim⟩
  have h1 : Tendsto (fun n => G.chargedPhiAtShares γ (m (ms n)) (Γ (ms n)) R) atTop
      (𝓝 (G.chargedPhiAtShares γ mbar y R)) :=
    G.tendsto_chargedPhiAtShares_of_tendsto_mult γ hγ mbar hmbar hy0
      (fun R p => (hmlim R p).comp hms.tendsto_atTop) (fun S => tendsto_pi_nhds.mp hlim S) R
  have h2 : Tendsto (fun n => G.chargedPhiAtShares γ (m (ms n)) (Γ (ms n)) R) atTop (𝓝 (y R)) := by
    simp only [hfix]
    exact tendsto_pi_nhds.mp hlim R
  exact tendsto_nhds_unique h1 h2

open MeasureTheory in
open scoped ENNReal Matrix in
/-- A fixed point of the charged operator at a rule where some share is positive is positive
there, at a positive charge, nonnegative shares and a nonnegative state. -/
theorem pos_of_chargedPhiAtShares_eq {V : Type*} [Fintype V] (H :
    PricedGrammars.Skeleton V)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ m
        R p)
    {x : V → ℝ} (hx : ∀ (S : V), (0 : ℝ) ≤ x S) {R : V}
    (hsupp : ∃ p, (0 : ℝ) < m R p) (hfix : H.chargedPhiAtShares γ m x R = x R) : (0 : ℝ) < x R := by
  obtain ⟨q, hq⟩ := hsupp
  rw [← hfix, chargedPhiAtShares_apply]
  have hn : (0 : ℝ) < H.n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (H.n_ne_zero R))
  refine div_pos hn (lt_of_lt_of_le (mul_pos hq (inv_pos.mpr
    (ChargedSolveDynamics.prodCharge_pos hγ hx q))) ?_)
  exact Finset.single_le_sum (f := fun p => m R p * (H.prodCharge γ x p)⁻¹)
    (fun p _ => mul_nonneg (hm R p) (inv_nonneg.mpr
      (ChargedSolveDynamics.prodCharge_pos hγ hx p).le)) (Finset.mem_univ q)

end Skeleton

end PricedGrammars
