/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.OneCounterFinishing
import PricedGrammars.Countable.OneCounterNondegenerateProductive

/-!
# Linear one-counter laws at one rule per level: finishing

A one-counter pattern is *linear* when every production, boundary and interior, has at most one
reference (`CountableSkeleton.RefsBoundedBy 1`): a derivation is a single line. On a linear
pattern the mean matrix is substochastic, so the local rate is at most one; with one rule per level
the finishing criterion of `OneCounterPattern.isFinishing_oneCounter_iff` then reads: the law
finishes iff the interior has a terminal production or its drift is at most zero.

## Main results

* `OneCounterPattern.localRate_le_one_of_refsBoundedBy_one` — a linear law has `ρ_loc ≤ 1` at
  every rule (any countable skeleton, any law).
* `OneCounterPattern.isFinishing_oneCounter_of_linear` — on a productive linear pattern with one
  rule per level, at a strictly positive law-homogeneous law with an irreducible mean matrix:
  `ρ_loc ≤ 1` at every rule, and the law finishes iff some interior production is terminal or
  `mp′(1) ≤ 0`.

## Modeling decisions

* **Linear** is `RefsBoundedBy 1` on the whole skeleton (the boundary productions included), as
  for a probabilistic one-counter automaton.
* At a strictly positive law "an interior terminal production of positive probability" is "an
  interior terminal production".

## Scope

* One rule per level only; the decision procedures for several rules per level (and the
  computability of the expected size) are not built here.
* Finite expected size is not treated here.

## Tags

one-counter pattern, linear, probabilistic one-counter automaton, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

/-- **A linear law has local rate at most one**: on any countable skeleton with at most one
reference per production, the mean matrix of a law is substochastic, so `ρ_loc(o) ≤ 1` at every
rule. -/
theorem localRate_le_one_of_refsBoundedBy_one {V : Type*} {G : CountableSkeleton V}
    (hlin : G.RefsBoundedBy 1) (Q : G.ProperLaw) (o : V) : G.localRate Q.rows o ≤ 1 := by
  refine convergenceNorm_le_of_smul_le (x := fun _ => 1) (r := 1) (fun R => ?_) one_ne_zero
    ENNReal.one_ne_top
  have h := meanMatrix_smul_one_sub_le hlin Q (x := 0) (fun _ => zero_le) R
  simp only [Pi.zero_apply, tsub_zero, Nat.cast_one, one_mul] at h
  exact h.trans (by simp)

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- **The finishing criterion of a linear one-counter law**: on a productive linear pattern with
one rule per level, at a strictly positive law-homogeneous law whose mean matrix is irreducible, the
local rate is at most one at every rule, and the law finishes iff some interior production is
terminal or the interior drift `mp′(1)` is at most zero. -/
theorem isFinishing_oneCounter_of_linear (hG : (oneCounter O).Productive)
    (hlin : (oneCounter O).RefsBoundedBy 1) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    (∀ o, (oneCounter O).localRate Q.rows o ≤ 1) ∧
      ((oneCounter O).IsFinishing Q.rows ↔
        (∃ p : O.InteriorProduction (), O.interiorMult () p = 0) ∨
          O.interiorDrift Q.rows () ≤ 0) := by
  have hloc := localRate_le_one_of_refsBoundedBy_one hlin Q
  refine ⟨hloc, ?_⟩
  have hdeg1 : ∀ p : O.InteriorProduction (), (O.interiorMult () p).degree ≤ 1 := fun p => by
    have h1 := hlin (O.nBd, ()) (O.interiorProd le_rfl p)
    have h2 := O.sum_interiorMultAt le_rfl p (fun _ => 1)
    simp only [mul_one] at h2
    rw [refCount, mult_interiorProd, Finsupp.degree_apply] at h1
    rw [Finsupp.degree_apply]
    have h3 : ((∑ y ∈ (O.interiorMult () p).support, O.interiorMult () p y : ℕ) : ℝ≥0∞) ≤ 1 := by
      push_cast
      rw [← h2]
      exact_mod_cast h1
    exact_mod_cast h3
  by_cases hdeg : O.IsDegenerateInterior
  · have hnt : ¬ ∃ p : O.InteriorProduction (), O.interiorMult () p = 0 := fun ⟨p, hp⟩ => by
      have := hdeg () p
      rw [hp] at this
      simp at this
    rw [(isFinishing_oneCounter_of_degenerate hG hpos hQ hirr hdeg (0, ())).1]
    simp [hloc, hnt]
  · have ht : ∃ p : O.InteriorProduction (), O.interiorMult () p = 0 := by
      simp only [IsDegenerateInterior, not_forall] at hdeg
      obtain ⟨⟨⟩, p, hp⟩ := hdeg
      refine ⟨p, ?_⟩
      have h0 : (O.interiorMult () p).degree = 0 :=
        Nat.lt_one_iff.1 (lt_of_le_of_ne (hdeg1 p) hp)
      exact (Finsupp.degree_eq_zero_iff _).1 h0
    refine iff_of_true ?_ (Or.inl ht)
    rw [(OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior hpos hQ
      hirr hdeg (0, ())).1,
      globalRate_oneCounter_eq_max hQ hirr, max_le_iff]
    refine ⟨hloc _, ENNReal.ofReal_le_one.2 ((O.interiorMeanMin_le Q.rows () le_rfl).trans
      (le_of_le_of_eq ?_ (sum_toReal_interiorRow Q)))⟩
    refine Finset.sum_le_sum fun p _ => ?_
    rw [shiftPolynomial_one]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by exact_mod_cast hdeg1 p)

end OneCounterPattern

end PricedGrammars

end
