/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtShares
import PricedGrammars.ChargedOperator.ConcaveUniqueness
import PricedGrammars.ChargedOperator.StepAtSharesPersistence

/-!
# The subsolution floor

A *subsolution* is a nonnegative `y` with `y ≤ Φ(y)`; a *supersolution* a nonnegative `x` with
`Φ(x) ≤ x`. The comparison says that a subsolution can never overshoot: it lies below every
nonnegative supersolution, in particular below every nonnegative fixed point. A checked pair of
inequalities at two explicit vectors therefore brackets every nonnegative fixed point.

The mathematics of the floor is Krasnosel'skii's scaling argument for the operator at shares, and
the comparison holds on an arbitrary skeleton, where `stepChargedLfp` and `Productive` are
stated. The rescaling argument is run at a single rule, and that rule is the only place
positivity of `Φ(0)` is needed.

## Standing assumptions

`V` is a finite rule type and `G : Skeleton V` is arbitrary — no
productivity, no positivity, no bound on the costs. Each statement carries its own side
conditions, and nothing beyond them: positive unnormalised shares, nonnegativity of the vectors
involved and the two defining inequalities.

## Main definitions

None: this file adds no objects, only readings of the sub/supersolution comparison.

## Main results

* `PhiAtShares_subsolution_le_supersolution` — **the comparison**: for the operator at shares `Φ_m`
  with positive unnormalised shares, every nonnegative subsolution lies below every nonnegative
  supersolution, on an arbitrary skeleton.

## Modeling decisions

* **The scale is reciprocal to the naive one.** Rather than the largest ratio `y/Γ̄` of the
  subsolution to the fixed point, the argument takes the *smallest* ratio `x/y` of the
  supersolution to the subsolution, over the rules where the subsolution is positive. The two
  formulations are reciprocal, but this one never divides by a coordinate that could vanish.
* **Pointwise rather than uniform strictness.** The argument needs `Φ_m(0) > 0` at the one
  minimizing rule, not a uniform positive lower bound for `Φ(0)/Γ̄` across the skeleton.
* **Generality.** The comparison is proved for the operator at shares `Φ_m` at positive
  unnormalised shares, which is the generality of the concavity input; the plain operator is the
  case `m ≡ 1`.

## Scope

* Only the *order* statement is proved. Nothing here quantifies the width `x − y` of a bracket, or
  the rate at which sub/supersolution pairs can be manufactured; residual bounds and policy
  constructions are not stated here.
* The comparison is stated for the operator `Φ_m` at unnormalised shares (the plain operator is
  `m ≡ 1`). No reading at the limit vector `stepChargedLfp` of the iteration from `0` is stated
  here. The comparison at a positive charge and positive unnormalised shares is
  `ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution` (in `ChargedSolve`); it is not
  restated here.

## References

* M. A. Krasnosel'skii, *Positive Solutions of Operator Equations*, Noordhoff, Groningen,
  1964

## Tags

subsolution, supersolution, floor, bracket, Krasnosel'skii, concavity, least fixed point
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SubsolutionFloor

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The comparison -/

/-- **Every nonnegative subsolution lies below every nonnegative supersolution**, for the operator
at shares `Φ_m` at positive unnormalised shares, on an arbitrary skeleton.

The subsolution is rescaled by the least ratio `x/y` over the rules where it is positive;
concavity through the origin together with `Φ_m(0) > 0` at that minimizing rule forbids a
ratio below `1`. -/
theorem PhiAtShares_subsolution_le_supersolution (m : ∀ R, G.Production R → ℝ) (hm : ∀ R p, 0 < m R
    p)
    {y x : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hx : ∀ S, 0 ≤ x S)
    (hsub : ∀ R, y R ≤ G.PhiAtShares m y R) (hsup : ∀ R,
        G.PhiAtShares m x R ≤ x R) (R : V) : y R ≤ x R := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  -- the rules where the subsolution is positive; `R` is one of them
  set T : Finset V := Finset.univ.filter (fun S => 0 < y S) with hT
  have hyR : 0 < y R := lt_of_le_of_lt (hx R) hcon
  have hRT : R ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ R, hyR⟩
  obtain ⟨R₀, hR₀T, hR₀min⟩ := T.exists_min_image (fun S => x S / y S) ⟨R, hRT⟩
  have hy₀ : 0 < y R₀ := by rw [hT, Finset.mem_filter] at hR₀T; exact hR₀T.2
  have hx₀ : 0 < x R₀ := lt_of_lt_of_le (G.PhiAtShares_pos m hm hx) (hsup R₀)
  set t : ℝ := x R₀ / y R₀ with ht
  have ht0 : 0 < t := div_pos hx₀ hy₀
  have ht1 : t < 1 := by
    refine lt_of_le_of_lt (hR₀min R hRT) ?_
    rw [div_lt_one hyR]
    exact hcon
  -- `t·y ≤ x` everywhere: at a positive coordinate by minimality, elsewhere trivially
  have hty : ∀ S, t * y S ≤ x S := by
    intro S
    rcases lt_or_eq_of_le (hy S) with hpos | hzero
    · have hST : S ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ S, hpos⟩
      have h := hR₀min S hST
      rw [le_div_iff₀ hpos] at h
      exact h
    · rw [← hzero, mul_zero]; exact hx S
  have htynn : ∀ S, 0 ≤ t * y S := fun S => mul_nonneg ht0.le (hy S)
  -- the three chained inequalities
  have hmono : G.PhiAtShares m (fun S => t * y S) R₀ ≤ G.PhiAtShares m x R₀ :=
      G.PhiAtShares_mono m hm htynn hty R₀
  have hconc := G.PhiAtShares_smul_concave m hm hy ht0.le ht1.le R₀
  have hstep : t * y R₀ ≤ t * G.PhiAtShares m y R₀ := mul_le_mul_of_nonneg_left (hsub R₀) ht0.le
  have hzero : 0 < G.PhiAtShares m (0 : V → ℝ) R₀ := G.PhiAtShares_pos m hm (fun _ => le_rfl)
  have heq : t * y R₀ = x R₀ := div_mul_cancel₀ _ (ne_of_gt hy₀)
  have hgap : 0 < (1 - t) * G.PhiAtShares m (0 : V → ℝ) R₀ := mul_pos (by linarith) hzero
  linarith [hsup R₀]

/-! ### The floor and the bracket -/

end SubsolutionFloor

end PricedGrammars
