/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FlatLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Rows of factorial size: the counting series diverges at every positive value

The skeleton `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}` on the rules `ℕ` (start `R_0`) is productive and
preconditioned at `R_0`, every rule has finitely many productions, and yet its counting series from
the start diverges at every `x > 0`: the derivations through `R_k` that end at one of its `k!`
terminals give `𝒞_0(x) ≥ k!·x^{k+1}` for every `k`. So the singular point is `0` and no flat law
exists at any value.

## Main definitions

* `CountableSkeleton.FactorialProductionsWitness.factorialSkeleton` — the skeleton.

## Main results

* `CountableSkeleton.FactorialProductionsWitness.productive`,
  `CountableSkeleton.FactorialProductionsWitness.isPreconditioned` — productive, every rule reached
  from `R_0`.
* `CountableSkeleton.FactorialProductionsWitness.countingSeries_eq_top` — `𝒞_0(x) = ∞` for every
  `x ≠ 0`.
* `CountableSkeleton.FactorialProductionsWitness.flatSingularPoint_eq_zero` — `x_G = 0`.
* `CountableSkeleton.FactorialProductionsWitness.not_exists_flatLaw` — at no value is the counting
  series positive and finite at every rule, so no flat law is formed.
* `CountableSkeleton.FactorialProductionsWitness.flatSingularPoint_zero_witness` — the package:
  finitely many productions at every rule, productive, preconditioned, divergent at every positive
  value, `x_G = 0`, no flat law.

## Modeling decisions

* The productions of `R_n` are `Option (Fin n!)`: `none` is `⟨R_{n+1}⟩`, `some j` the terminal
  `t_{j+1}`.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every
skeleton.

## Tags

witness, countable skeleton, counting series, singular point, flat law, unboundedly many productions
per rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FactorialProductionsWitness

/-- **The skeleton `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`** on the rules `ℕ`. -/
abbrev factorialSkeleton : CountableSkeleton ℕ where
  Production n := Option (Fin n.factorial)
  countable _ := inferInstance
  nonempty _ := ⟨none⟩
  mult n p := match p with
    | none => Finsupp.single (n + 1) 1
    | some _ => 0

/-- Every rule of `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}` is productive: it has a terminal production
(`n! ≥ 1`). -/
theorem productive : factorialSkeleton.Productive := fun n =>
  .step (G := factorialSkeleton) (some ⟨0, Nat.factorial_pos n⟩) fun S h => (h (by simp)).elim

/-- Every rule of `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}` is reached from `R_0`. -/
theorem isPreconditioned : factorialSkeleton.IsPreconditioned 0 := by
  intro n
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨none, by simp⟩

/-- The tree system at `R_n`: `𝒞_n(x) = x·𝒞_{n+1}(x) + n!·x`. Here `𝒞_n` is the counting series from
`R_n` on `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`. -/
theorem countingSeries_eq (x : ℝ≥0∞) (n : ℕ) :
    factorialSkeleton.countingSeries x n =
      x * factorialSkeleton.countingSeries x (n + 1) + n.factorial * x := by
  have hfix := congrFun (factorialSkeleton.generatingMap_extinctionVector (fun _ _ => x)) n
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_option] at hfix
  rw [countingSeries, ← hfix]
  simp [Finsupp.prod_single_index, countingSeries]

/-- `𝒞_0(x) ≥ k!·x^{k+1}` for every `k`. Here `𝒞_0` is the counting series from `R_0` on
`R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`. -/
theorem factorial_mul_pow_le (x : ℝ≥0∞) (k : ℕ) :
    (k.factorial : ℝ≥0∞) * x ^ (k + 1) ≤ factorialSkeleton.countingSeries x 0 := by
  have h : ∀ j, x ^ j * factorialSkeleton.countingSeries x j ≤ factorialSkeleton.countingSeries x 0
      := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine le_trans ?_ ih
      rw [countingSeries_eq x j, pow_succ, mul_assoc]
      gcongr
      exact le_self_add
  refine le_trans ?_ (h k)
  rw [countingSeries_eq x k, pow_succ]
  calc (k.factorial : ℝ≥0∞) * (x ^ k * x) = x ^ k * (k.factorial * x) := by ring
    _ ≤ _ := by gcongr; exact le_add_self

/-- **The counting series from `R_0` diverges at every positive value.** Here the skeleton is
`R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`. -/
theorem countingSeries_eq_top {x : ℝ≥0∞} (hx : x ≠ 0) : factorialSkeleton.countingSeries x 0 = ⊤
    := by
  by_cases hxt : x = ⊤
  · rw [hxt]; exact countingSeries_top (productive 0)
  set x' := x.toReal with hx'
  have hxx : x = ENNReal.ofReal x' := (ENNReal.ofReal_toReal hxt).symm
  have hpos : 0 < x' := ENNReal.toReal_pos hx hxt
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (x'⁻¹)
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < x' / ((M : ℝ) + 1)))
  obtain ⟨k, hk⟩ := hev.exists
  refine le_trans ?_ (factorial_mul_pow_le x k)
  rw [hxx, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hpos.le,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hp : (0 : ℝ) < x' ^ k := by positivity
  rw [inv_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have hM : (0 : ℝ) ≤ M := M.2
  rw [pow_succ]
  nlinarith [mul_inv_cancel₀ hp.ne']

/-- **The singular point is `0`.** Here it is that of the counting series from `R_0` on
`R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`. -/
theorem flatSingularPoint_eq_zero : factorialSkeleton.flatSingularPoint 0 = 0 := by
  refine le_antisymm (iSup₂_le fun y hy => ?_) bot_le
  by_contra h
  exact hy (countingSeries_eq_top (pos_iff_ne_zero.mp (not_le.mp h)))

/-- **No flat law exists on `R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}`**: at no value is the counting
series positive and finite at every rule. -/
theorem not_exists_flatLaw :
    ¬∃ x : ℝ≥0∞, (∀ n, factorialSkeleton.countingSeries x n ≠ 0) ∧
      ∀ n, factorialSkeleton.countingSeries x n ≠ ⊤ := by
  rintro ⟨x, h0, htop⟩
  by_cases hx : x = 0
  · exact h0 0 (by rw [hx]; exact countingSeries_zero 0)
  · exact htop 0 (countingSeries_eq_top hx)

/-- **Unboundedly many productions per rule: the singular point can be `0`.** The skeleton
`R_n → ⟨R_{n+1}⟩ | t_1 | … | t_{n!}` has finitely many productions at every rule, is productive and
preconditioned at `R_0`; its counting series from `R_0` diverges at every positive value, its
singular point is `0`, and no flat law exists. -/
theorem flatSingularPoint_zero_witness :
    factorialSkeleton.HasFiniteProductions ∧ factorialSkeleton.Productive
        ∧ factorialSkeleton.IsPreconditioned 0 ∧
      (∀ x : ℝ≥0∞, x ≠ 0 → factorialSkeleton.countingSeries x 0 = ⊤) ∧
      factorialSkeleton.flatSingularPoint 0 = 0 ∧
      ¬∃ x : ℝ≥0∞, (∀ n, factorialSkeleton.countingSeries x n ≠ 0) ∧
        ∀ n, factorialSkeleton.countingSeries x n ≠ ⊤ :=
  ⟨fun _ => inferInstance, productive, isPreconditioned, fun _ hx => countingSeries_eq_top hx,
    flatSingularPoint_eq_zero, not_exists_flatLaw⟩

end FactorialProductionsWitness

end CountableSkeleton

end PricedGrammars

end
