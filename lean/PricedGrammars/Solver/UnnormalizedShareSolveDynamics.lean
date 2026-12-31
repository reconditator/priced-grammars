/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence

/-!
# The scheduled iteration and the stopping rule at unnormalised shares

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`
(`Skeleton.chargedPhiAtShares`, production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`) is
iterated along a schedule by `Skeleton.chargedIter`. At a share vector the floor of the
operator is the least charge `γ_min`; at positive unnormalised shares `m` that need not sum to the
out-degree it is the rule-dependent floor `n_R·γ_min / Σ_p m_p`. This file carries the solve theory
of the iteration over to unnormalised shares with that floor: existence of a fixed point exactly on
productive skeletons, the order facts of the iteration, the rise of the minimum over the
non-productive rules, and the correctness of the stopping rule.

## Main results

* `UnnormalizedShareSolveDynamics.mul_leastCharge_div_sum_le_chargedIter_succ` — from a nonnegative
  start, every update of a rule is at least its floor.
* `UnnormalizedShareSolveDynamics.add_mul_leastCharge_div_sum_le_chargedIter` — from a subsolution,
  over every window updating a non-productive rule `R`, the state at `R` rises by at least the floor
  of `R` above every lower bound of the non-productive coordinates at the start of the window.
* `UnnormalizedShareSolveDynamics.productive_of_halts` — at a tolerance below the floor of every
  non-productive rule, the stopping rule run from a subsolution halts only on a productive
  skeleton.
* `UnnormalizedShareSolveDynamics.exists_isNonnegFixedPoint_iff_productive`,
  `UnnormalizedShareSolveDynamics.chargedIter_properties`,
  `UnnormalizedShareSolveDynamics.chargedIter_rise`,
  `UnnormalizedShareSolveDynamics.halts_iff_productive` — the bundled statements: a fixed point
  exists iff the skeleton is productive; on a productive skeleton, from `0` the iteration is
  nondecreasing, at least the floor after an update and at most the structural bound, and from a
  supersolution it is nonincreasing; the rise of the minimum, from `0`, over a window updating every
  non-productive rule; and, under a fair schedule and at a positive tolerance below the floor of
  every non-productive rule, the stopping rule run from `0` halts iff the skeleton is productive.

## Modeling decisions

* **The floor is read per rule.** At unnormalised shares the harmonic mean of the production charges
  is scaled by `n_R / Σ_p m_p`, so every lower bound `L` of the production charges gives the bound
  `n_R·L / Σ_p m_p`. At a non-productive rule every production charge is at least `γ_min + max μ 0`,
  with `μ` a lower bound of the state on the non-productive rules (each production references a
  non-productive rule), and `Σ_p m_p ≤ n_R` turns `n_R·max μ 0 / Σ_p m_p` into at least `μ`.
* **Subnormalisation only at non-productive rules.** The inequality `Σ_p m_p ≤ n_R` enters only
  through the non-productive rules (the rise, the non-existence of a fixed point, the stopping
  rule), so the statements carry it there, as `Skeleton.not_exists_isNonnegFixedPoint_of_sum_le`
  does.
* **The order facts and the convergence come from other modules.** Monotonicity from a subsolution,
  antitonicity from a supersolution, the bound by a supersolution and the convergence of every fair
  iteration hold at positive unnormalised shares in `ChargedSolveDynamics`; the structural bound is
  a supersolution at unnormalised shares (`ChargedSolveBracket.isSupersolution_structuralBound`).
* **The bundled rise asks for a window updating every non-productive rule**, although the rise at
  one rule needs only an update of that rule
  (`UnnormalizedShareSolveDynamics.add_mul_leastCharge_div_sum_le_chargedIter`).

## Scope

Every result assumes a positive charge and positive unnormalised shares. The rise, the non-existence
of a fixed point and the no-false-stop direction assume `Σ_p m_p ≤ n_R` at the non-productive rules;
without it they fail (a single rule rewriting to itself at unnormalised share `2` has a fixed point
and a convergent iteration on a non-productive skeleton,
`UnnormalizedSharePricingWitness.selfLoop_tendsto_chargedIter`). The halting direction assumes a
fair schedule and a positive tolerance. Nothing here bounds a rate of convergence, a distance from a
halted state to the fixed point, or the number of steps before halting. No probability row is
formed.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace UnnormalizedShareSolveDynamics

open Skeleton

variable {V : Type*} [Fintype V]

/-! ### The scheduled iteration at unnormalised shares -/

section Iteration

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ} [DecidableEq V] {U : ℕ → Finset V}

variable [Nonempty ((R : V) × G.Production R)]

/-- **Every update is at least the floor, at unnormalised shares**: at a positive charge and
positive unnormalised shares, from a nonnegative start, the state after an update of `R` is at least
`n_R·γ_min / Σ_p m_p` at `R`. -/
theorem mul_leastCharge_div_sum_le_chargedIter_succ (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) {t : ℕ} {R : V}
    (hR : R ∈ U t) :
    (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤
      G.chargedIter γ m U x₀ (t + 1) R := by
  rw [chargedIter_succ, if_pos hR]
  exact mul_leastCharge_div_sum_le_chargedPhiAtShares hγ hm
    (ChargedSolveDynamics.chargedIter_nonneg hγ hm hx₀ t) R

/-- **The rise over a window, at unnormalised shares**: at a positive charge and positive
unnormalised shares with `Σ_p m_p ≤ n_R` at the non-productive rule `R`, from a subsolution `x₀`, if
`R` is updated at some time in `[t, t')` and `μ` bounds the state at time `t` from below on the
non-productive rules, then the state at time `t'` at `R` is at least `μ + n_R·γ_min / Σ_p m_p`. -/
theorem add_mul_leastCharge_div_sum_le_chargedIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ} (hx₀ : G.IsSubsolution γ m x₀) {R : V}
    (hsum : ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) (hR : ¬ G.IsProductive R) {t t' : ℕ}
    (hwin : ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s) {μ : ℝ}
    (hμ : ∀ S, ¬ G.IsProductive S → μ ≤ G.chargedIter γ m U x₀ t S) :
    μ + (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤
      G.chargedIter γ m U x₀ t' R := by
  obtain ⟨s, hts, hst, hRs⟩ := hwin
  have hmono := ChargedSolveDynamics.monotone_chargedIter_of_isSubsolution (U := U) hγ hm hx₀
  refine le_trans ?_ (hmono hst R)
  rw [chargedIter_succ, if_pos hRs]
  exact add_mul_leastCharge_div_sum_le_chargedPhiAtShares hγ hm hsum
    (ChargedSolveDynamics.chargedIter_nonneg hγ hm hx₀.1 s)
    (fun S hS => (hμ S hS).trans (hmono hts S)) hR

/-- **No false stop, at unnormalised shares**: at a positive charge and positive unnormalised shares
with `Σ_p m_p ≤ n_R` at every non-productive rule, if the tolerance `ε` is below the floor
`n_R·γ_min / Σ_p m_p` of every non-productive rule, then the stopping rule run from a subsolution
halts only on a productive skeleton. -/
theorem productive_of_halts (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    {x₀ : V → ℝ} (hx₀ : G.IsSubsolution γ m x₀) {ε : ℝ}
    (hεf : ∀ R, ¬ G.IsProductive R →
      ε < (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p))
    (h : G.Halts γ m U x₀ ε) : G.Productive := by
  classical
  obtain ⟨t, ⟨a, -, hsched, hclose⟩, -⟩ := h
  by_contra hG
  obtain ⟨R₀, hR₀⟩ := not_forall.mp hG
  obtain ⟨S, hSmem, hSmin⟩ := (Finset.univ.filter fun S => ¬ G.IsProductive S).exists_min_image
    (fun S => G.chargedIter γ m U x₀ a S) ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR₀⟩⟩
  have hS := (Finset.mem_filter.1 hSmem).2
  have hrise := add_mul_leastCharge_div_sum_le_chargedIter hγ hm hx₀ (hsum S hS) hS (hsched S)
    (fun S' hS' => hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩))
  have h1 := hclose S
  have h2 := le_abs_self (G.chargedIter γ m U x₀ t S - G.chargedIter γ m U x₀ a S)
  have h3 := hεf S hS
  linarith

end Iteration

/-! ### The solve theory at unnormalised shares, bundled -/

section SolveTheory

/-- **Existence iff productive, at unnormalised shares**: at a positive charge and positive
unnormalised shares with `Σ_p m_p ≤ n_R` at every non-productive rule, `Φ_{γ,m}` has a nonnegative
fixed point iff the skeleton is productive. -/
theorem exists_isNonnegFixedPoint_iff_productive (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) :
    (∃ Γ, G.IsNonnegFixedPoint γ m Γ) ↔ G.Productive := by
  refine ⟨fun hΓ => ?_, ChargedSolveDynamics.exists_isNonnegFixedPoint hγ hm⟩
  by_contra hG
  obtain ⟨R, hR⟩ := not_forall.mp hG
  exact not_exists_isNonnegFixedPoint_of_sum_le hγ hm hsum hR hΓ

/-- **The scheduled iteration on a productive skeleton, at unnormalised shares**: at a positive
charge and positive unnormalised shares, from `0` the iteration is nondecreasing, at least the floor
`n_R·γ_min / Σ_p m_p` at a rule after every update of that rule, and below the structural bound;
from a supersolution it is nonincreasing. -/
theorem chargedIter_properties (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (U : ℕ → Finset V) :
    Monotone (G.chargedIter γ m U 0) ∧
    (∀ t R, R ∈ U t →
      (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤
        G.chargedIter γ m U 0 (t + 1) R) ∧
    (∀ t R, G.chargedIter γ m U 0 t R ≤ G.structuralBound γ m R) ∧
    ∀ y, G.IsSupersolution γ m y → Antitone (G.chargedIter γ m U y) :=
  ⟨ChargedSolveDynamics.monotone_chargedIter_of_isSubsolution hγ hm
      (ChargedSolveDynamics.isSubsolution_zero hγ hm),
    fun _ _ hR => mul_leastCharge_div_sum_le_chargedIter_succ hγ hm (fun _ => le_rfl) hR,
    fun t R => ChargedSolveDynamics.chargedIter_le_of_isSupersolution hγ hm
      (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm) (fun _ => le_rfl)
      (G.structuralBound_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le)) t R,
    fun _ hy => ChargedSolveDynamics.antitone_chargedIter_of_isSupersolution hγ hm hy⟩

/-- **The rise of the minimum, at unnormalised shares**: at a positive charge and positive
unnormalised shares with `Σ_p m_p ≤ n_R` at every non-productive rule, from `0`, over every window
`[t, t')` in which every non-productive rule is updated, every non-productive coordinate `R'` at
`t'` is at least the floor `n_{R'}·γ_min / Σ_p m_p` of `R'` above some non-productive coordinate at
`t`. -/
theorem chargedIter_rise (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (U : ℕ → Finset V) :
    ∀ t t' : ℕ,
      (∀ R, ¬ G.IsProductive R → ∃ s, t ≤ s ∧ s < t' ∧ R ∈ U s) →
      ∀ R', ¬ G.IsProductive R' → ∃ S, ¬ G.IsProductive S ∧
        G.chargedIter γ m U 0 t S + (G.n R' : ℝ) * G.leastCharge γ / (∑ p : G.Production R', m R' p)
            ≤
          G.chargedIter γ m U 0 t' R' := by
  classical
  intro t t' hwin R' hR'
  obtain ⟨S, hSmem, hSmin⟩ := (Finset.univ.filter fun S => ¬ G.IsProductive S).exists_min_image
    (fun S => G.chargedIter γ m U 0 t S) ⟨R', Finset.mem_filter.2 ⟨Finset.mem_univ _, hR'⟩⟩
  exact ⟨S, (Finset.mem_filter.1 hSmem).2, add_mul_leastCharge_div_sum_le_chargedIter hγ hm
    (ChargedSolveDynamics.isSubsolution_zero hγ hm) (hsum R' hR') hR' (hwin R' hR')
    (fun S' hS' => hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩))⟩

/-- **The stopping rule stops exactly on productive skeletons, at unnormalised
shares**: at a positive charge and positive unnormalised shares with `Σ_p m_p ≤ n_R` at every
non-productive rule, under a fair schedule, at every tolerance `ε > 0` below the floor
`n_R·γ_min / Σ_p m_p` of every non-productive rule, the stopping rule run from `0` halts iff the
skeleton is productive. -/
theorem halts_iff_productive (G : Skeleton V) [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (U : ℕ → Finset V) (hU : IsFair U) (ε : ℝ) (hε : 0 < ε)
    (hεf : ∀ R, ¬ G.IsProductive R →
      ε < (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p)) :
    G.Halts γ m U 0 ε ↔ G.Productive :=
  ⟨productive_of_halts hγ hm hsum (ChargedSolveDynamics.isSubsolution_zero hγ hm) hεf,
    fun hG => (ChargedSolveDynamics.exists_isNonnegFixedPoint hγ hm hG).elim fun _ hW =>
      ChargedSolveDynamics.halts_of_tendsto hU
        (ChargedSolveDynamics.tendsto_chargedIter hγ hm hW hU fun _ => le_rfl) hε⟩

end SolveTheory

end UnnormalizedShareSolveDynamics

end PricedGrammars
