/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.DiversityExport

/-!
# The plain chain has no Diversity export vector

On the plain chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`) every rule is all-exit: its reference goes one
level down and nothing comes back. At the unit shares the export equation at `R_n` reads
`pool(R_n) = 1 + pool(R_{n+1})`, so `pool(R_0) = n + pool(R_n) ≥ n + 1` for every `n`: the only
solution in `[0, ∞]` is infinite at every rule, and no export vector with finite values exists.

## Main results

* `CountableSkeleton.InexactChainWitness.passStop_isAllExit` — every rule of the chain is
  all-exit.
* `CountableSkeleton.InexactChainWitness.exportVector_eq_one_add` — a solution of the export
  equation at the unit shares has `pool(R_n) = 1 + pool(R_{n+1})`.
* `CountableSkeleton.InexactChainWitness.natCast_add_one_le_exportVector` — and
  `pool(R_0) ≥ n + 1` for every `n`.
* `CountableSkeleton.InexactChainWitness.exportVector_eq_top` — every solution is `∞` at every
  rule; `CountableSkeleton.InexactChainWitness.not_exists_finite_exportVector` — no solution is
  finite at the start.

## Modeling decisions

* **The chain of the library**: `CountableSkeleton.passStop`, production
  `false` the terminal `a`, production `true` the reference `⟨R_{n+1}⟩`; the unit shares are the
  constant one (two productions per rule).

## Scope

A witness: the chain at the unit shares only. It shows that the Diversity family has no export
vector on a skeleton with infinitely many rules; nothing is claimed at other shares.

## Tags

countable skeleton, Diversity, export vector, chain, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **Every rule of the plain chain is all-exit.** -/
theorem passStop_isAllExit (n : ℕ) : passStop.IsAllExit n := by
  rintro b ⟨S, hS, hR⟩
  rw [chain_mult_apply] at hS
  split_ifs at hS with h
  · subst h
    exact absurd (chain_reach_le hR) (by omega)
  · exact hS rfl

/-- The below of the chain's productions: `1` at `a`, `pool(R_{n+1})` at `⟨R_{n+1}⟩`. -/
theorem exportBelow_passStop (pool : ℕ → ℝ≥0∞) (n : ℕ) (b : Bool) :
    passStop.exportBelow pool (R := n) b = pool (n + 1) ^ b.toNat := by
  rw [exportBelow]
  exact Finsupp.prod_single_index (by simp)

/-- **The export equation at the unit shares along the chain**: `pool(R_n) = 1 + pool(R_{n+1})`.
-/
theorem exportVector_eq_one_add {pool : ℕ → ℝ≥0∞}
    (h : passStop.SolvesAllExitExport (fun _ _ => 1) pool) (n : ℕ) :
    pool n = 1 + pool (n + 1) := by
  rw [h n (passStop_isAllExit n), allExitExport_one, tsum_bool, exportBelow_passStop,
    exportBelow_passStop]
  simp

/-- **The start's export exceeds every bound**: `pool(R_0) ≥ n + 1` for every `n`, where `pool`
solves the export equation of the plain chain at the unit shares. -/
theorem natCast_add_one_le_exportVector {pool : ℕ → ℝ≥0∞}
    (h : passStop.SolvesAllExitExport (fun _ _ => 1) pool) (n : ℕ) :
    (n : ℝ≥0∞) + 1 ≤ pool 0 := by
  have key : ∀ n, pool 0 = n + pool n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, exportVector_eq_one_add h n, ← add_assoc, Nat.cast_succ]
  rw [key n, exportVector_eq_one_add h n]
  gcongr
  exact le_self_add

/-- **Every solution of the export equation of the plain chain at the unit shares is infinite at
every rule.** -/
theorem exportVector_eq_top {pool : ℕ → ℝ≥0∞}
    (h : passStop.SolvesAllExitExport (fun _ _ => 1) pool) (n : ℕ) : pool n = ⊤ := by
  have h0 : pool 0 = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact (ENNReal.coe_le_coe.mpr hk.le).trans
      ((by exact_mod_cast le_self_add : ((k : ℝ≥0∞)) ≤ k + 1).trans
        (natCast_add_one_le_exportVector h k))
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [exportVector_eq_one_add h n] at ih
    by_contra hne
    exact absurd ih (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hne⟩)

/-- **The plain chain has no Diversity export vector**: no solution of the export equation at the
unit shares is finite at the start. -/
theorem not_exists_finite_exportVector :
    ¬ ∃ pool : ℕ → ℝ≥0∞, pool 0 ≠ ⊤ ∧ passStop.SolvesAllExitExport (fun _ _ => 1) pool :=
  fun ⟨_, hfin, h⟩ => hfin (exportVector_eq_top h 0)

end InexactChainWitness

end CountableSkeleton

end PricedGrammars

end
