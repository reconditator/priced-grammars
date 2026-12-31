/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import PricedGrammars.ChargedOperator.Productivity
import PricedGrammars.ChargedOperator.StepProductionChargeBounds

/-!
# Divergence off the productive set

Divergence of the synchronous (Jacobi) iteration of the equal-share charged operator `Φ`
(step charge `1 + cost`) from `0` at every non-productive rule, and the resulting exact
characterization of convergence. No hypothesis on the skeleton beyond finiteness is assumed.

## Main results

* `Skeleton.exists_unproductive_reference` — every production of a non-productive
  rule has a non-productive reference (closure of `P(G)` under its
  defining rule).
* `Skeleton.one_add_le_Phi` — the quantitative step: if the state `x` is nonnegative and `x ≥ m ≥ 0`
  on the non-productive set then `Φ x ≥ 1 + m` there.
* `Skeleton.natCast_le_iter` — `Φ^[k] 0 ≥ k` on the non-productive set.
* `Skeleton.tendsto_iter_atTop_of_not_isProductive` — the iteration
  diverges to `+∞` at every non-productive rule.
* `Skeleton.productive_iff_forall_exists_lim` — the iteration from `0`
  converges at every rule iff `G` is productive.

## Modeling decisions

* The iteration is `Φ^[k] 0`, the synchronous update of every rule at every step, started at
  the zero vector. `Φ` is the equal-share charged operator: no share vector enters.
* The non-productive set is the complement of `IsProductive`, the least set
  closed under "some production all of whose references are productive".
* Traversal costs are only required nonnegative (the structure field `cost_nonneg`); the bound
  `Φ^[k] 0 ≥ k` uses the `1` of the step charge and drops the cost.

## Scope

* Only the synchronous schedule from `0` is treated here; divergence under an asynchronous
  schedule is not stated. Fair schedules are defined in
  `PricedGrammars.ChargedOperator.Schedules`,
  and the asynchronous iteration of the share-vector operator is in
  `PricedGrammars.ChargedOperator.StepAtSharesSchedules`.
* The divergence bound `Φ^[k] 0 ≥ k` is a lower bound; no rate beyond linear is claimed. The
  convergent direction of the characterization (to `stepChargedLfp`) is imported from
  `Skeleton.tendsto_iter_of_productive`.

## Implementation notes

On the synchronous schedule "every element of the non-productive set has been updated" holds
at every step, giving the clean bound `x_k ≥ k` there.

## Tags

skeleton, productivity, divergence, harmonic mean
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- Closure of `P(G)` under its defining rule, contraposed: every production of a
non-productive rule has a non-productive reference. -/
lemma exists_unproductive_reference {R : V} (hR : ¬ G.IsProductive R) (p : G.Production R) :
    ∃ S, G.mult R p S ≠ 0 ∧ ¬ G.IsProductive S := by
  by_contra h
  push Not at h
  exact hR (.step p h)

/-- The value through a production is at least `1 + x S` for any rule `S` it references. Here the
state `x` is nonnegative. -/
lemma one_add_le_stepProdCharge {x : V → ℝ} (hx : ∀ S,
    0 ≤ x S) {R : V} {p : G.Production R} {S : V}
    (hS : G.mult R p S ≠ 0) : 1 + x S ≤ G.stepProdCharge x p := by
  have h1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
  have h2 : x S ≤ (G.mult R p S : ℝ) * x S := le_mul_of_one_le_left (hx S) h1
  have h3 : (G.mult R p S : ℝ) * x S ≤ ∑ T, (G.mult R p T : ℝ) * x T :=
    Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ) * x T)
      (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T)) (Finset.mem_univ S)
  have hc := G.cost_nonneg R p
  simp only [stepProdCharge]
  linarith

/-- **The quantitative step.** If the state dominates `m ≥ 0` on the non-productive set, one
application of `Φ` dominates `1 + m` there: every value through a production is `≥ 1 + m` through
its non-productive reference, so the harmonic mean is `≥ 1 + m`. Here the state `x` is nonnegative
at every rule. -/
lemma one_add_le_Phi {x : V → ℝ} {m : ℝ} (hx : ∀ S, 0 ≤ x S) (hm : 0 ≤ m)
    (hD : ∀ S, ¬ G.IsProductive S → m ≤ x S) {R : V} (hR : ¬ G.IsProductive R) :
    1 + m ≤ G.Φ x R := by
  have hm1 : (0 : ℝ) < 1 + m := by linarith
  have hw : ∀ p : G.Production R, 1 + m ≤ G.stepProdCharge x p := by
    intro p
    obtain ⟨S, hS, hSD⟩ := G.exists_unproductive_reference hR p
    have hwS := G.one_add_le_stepProdCharge hx hS
    have hmS := hD S hSD
    linarith
  have hpos := G.sum_inv_stepProdCharge_pos (R := R) hx
  have hsum : ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹ ≤ (G.n R : ℝ) * (1 + m)⁻¹ := by
    calc ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹
        ≤ ∑ _p : G.Production R, (1 + m)⁻¹ :=
          Finset.sum_le_sum fun p _ => inv_anti₀ hm1 (hw p)
      _ = (G.n R : ℝ) * (1 + m)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rfl
  rw [Φ, le_div_iff₀ hpos]
  calc (1 + m) * ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹
      ≤ (1 + m) * ((G.n R : ℝ) * (1 + m)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hm1.le
    _ = (G.n R : ℝ) := by
        rw [mul_comm ((G.n R : ℝ)) ((1 + m)⁻¹), ← mul_assoc,
          mul_inv_cancel₀ hm1.ne', one_mul]

/-- The iterate `Φ^[k] 0` dominates `k` on the non-productive set. -/
lemma natCast_le_iter (k : ℕ) {R : V} (hR : ¬ G.IsProductive R) :
    (k : ℝ) ≤ (G.Φ^[k] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := G.one_add_le_Phi (fun S => G.zero_le_iter k S) (Nat.cast_nonneg k)
        (fun S hS => ih hS) hR
      push_cast
      linarith

/-- **Divergence off the productive set.** At every
non-productive rule, the synchronous iteration from `0` diverges to `+∞`. -/
theorem tendsto_iter_atTop_of_not_isProductive {R : V} (hR : ¬ G.IsProductive R) :
    Filter.Tendsto (fun k => (G.Φ^[k] (0 : V → ℝ)) R) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun k => G.natCast_le_iter k hR)
    tendsto_natCast_atTop_atTop

/-- **Exact characterization.** The synchronous iteration from `0` of the equal-share operator `Φ`,
at the step charge `1 + cost`, converges at every rule if and only if `G` is productive. -/
theorem productive_iff_forall_exists_lim :
    G.Productive ↔ ∀ R, ∃ L : ℝ,
      Filter.Tendsto (fun k => (G.Φ^[k] (0 : V → ℝ)) R) Filter.atTop (𝓝 L) := by
  constructor
  · intro hG R
    exact ⟨G.stepChargedLfp R, G.tendsto_iter_of_productive hG R⟩
  · intro h R
    by_contra hR
    obtain ⟨L, hL⟩ := h R
    exact not_tendsto_nhds_of_tendsto_atTop
      (G.tendsto_iter_atTop_of_not_isProductive hR) L hL

end Skeleton

end PricedGrammars
