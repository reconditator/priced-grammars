/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Mixed factorial moments fix a law of bounded total count

A *count vector* over a type `σ` is a finitely supported `n : σ →₀ ℕ`, of total
`Finsupp.degree n = Σ_S n S`. For a mass function `μ` on count vectors (values in `[0, ∞]`) and
an order `α : σ →₀ ℕ`, the *mixed factorial moment* of order `α` is
`Σ_n μ(n) Π_S (n S)(n S − 1)⋯(n S − α S + 1)`, the falling factorials `Nat.descFactorial`.
If `μ` and `ν` are carried by the count vectors of total at most `bd` and `μ` has finite total
mass, then equal mixed factorial moments of every order of total at most `bd` force `μ = ν`: the
moment of order `n` is `n! μ(n)` plus a combination of the masses at count vectors strictly above
`n`, so the masses are recovered by downward induction on the total. The type `σ` is arbitrary,
finite or not.

## Main definitions

* `Finsupp.mixedFactorialMoment μ α` — the mixed factorial moment of order `α`.

## Main results

* `Finsupp.eq_of_mixedFactorialMoment_eq` — two mass functions carried by the count vectors of
  total at most `bd`, the first of finite total mass, with equal mixed factorial moments of every
  order of total at most `bd`, are equal.
* `Finsupp.mixedFactorialMoment_zero` — the moment of order `0` is the total mass.
* `Finsupp.mixedFactorialMoment_le`, `Finsupp.mixedFactorialMoment_ne_top` — under total at most
  `bd`, the moment of order `α` is at most `bd ^ degree α` times the total mass, so finite at
  finite total mass.

## Modeling decisions

* A law is a function `(σ →₀ ℕ) → [0, ∞]`, not a `PMF`: the statements need only finite total
  mass of the first function (the moment of order `0` then gives the same total to the second),
  so a probability law is the case of total mass one.
* The definitions and lemmas live in Mathlib's namespace `Finsupp`, the type of count vectors.
* The falling factorial is `Nat.descFactorial`, read in `[0, ∞]` through the cast; the product
  runs over the support of the order `α`, so it is `1` at `α = 0`.

## Scope

* Both functions must be carried by count vectors of total at most `bd`: the binomial law of two
  fair trials and a point mass at one share their moments of order at most one.
* Only the moments of order of total at most `bd` are used; no statement on unbounded totals is
  made.

## References

N. L. Johnson, S. Kotz, N. Balakrishnan, *Discrete Multivariate Distributions*, Wiley 1997,
§34.1 (factorial moments and the probability generating function).

## Tags

factorial moment, count vector, falling factorial, determination of a law
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Finsupp

variable {σ : Type*}

/-- **The mixed factorial moment** of order `α` of a mass function `μ` on count vectors:
`Σ_n μ(n) Π_S (n S)_{(α S)}`, with `(m)_{(k)} = m (m − 1) ⋯ (m − k + 1)` the falling factorial. -/
def mixedFactorialMoment (μ : (σ →₀ ℕ) → ℝ≥0∞) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∑' n, μ n * ((α.prod fun S k => (n S).descFactorial k : ℕ) : ℝ≥0∞)

theorem mixedFactorialMoment_apply (μ : (σ →₀ ℕ) → ℝ≥0∞) (α : σ →₀ ℕ) :
    mixedFactorialMoment μ α =
      ∑' n, μ n * ((α.prod fun S k => (n S).descFactorial k : ℕ) : ℝ≥0∞) := rfl

/-- The moment of order `0` is the total mass. -/
theorem mixedFactorialMoment_zero (μ : (σ →₀ ℕ) → ℝ≥0∞) :
    mixedFactorialMoment μ 0 = ∑' n, μ n := by
  simp [mixedFactorialMoment]

/-- The product of falling factorials vanishes exactly off `α ≤ n`. -/
theorem prod_descFactorial_ne_zero_iff (n α : σ →₀ ℕ) :
    (α.prod fun S k => (n S).descFactorial k) ≠ 0 ↔ α ≤ n := by
  classical
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h S
    by_cases hS : S ∈ α.support
    · exact not_lt.1 fun hlt => h S hS (Nat.descFactorial_eq_zero_iff_lt.2 hlt)
    · rw [Finsupp.notMem_support_iff.1 hS]; exact Nat.zero_le _
  · intro h S _ h0
    exact absurd (Nat.descFactorial_eq_zero_iff_lt.1 h0) (not_lt.2 (h S))

/-- The product of falling factorials of order `n` at `n` is `Π_S (n S)!`, nonzero. -/
theorem prod_descFactorial_self_ne_zero (n : σ →₀ ℕ) :
    (n.prod fun S k => (n S).descFactorial k) ≠ 0 :=
  (prod_descFactorial_ne_zero_iff n n).2 le_rfl

/-- A count vector strictly above `α` has a strictly larger total. -/
theorem degree_lt_degree_of_le_of_ne {α n : σ →₀ ℕ} (h : α ≤ n) (hne : α ≠ n) :
    α.degree < n.degree := by
  have hsplit : n = α + (n - α) := (add_tsub_cancel_of_le h).symm
  have hpos : n - α ≠ 0 := fun h0 => hne (by rw [hsplit, h0, add_zero])
  rw [hsplit, map_add]
  exact Nat.lt_add_of_pos_right
    (Nat.pos_of_ne_zero fun h0 => hpos ((Finsupp.degree_eq_zero_iff _).1 h0))

/-- The product of falling factorials is at most `bd ^ degree α` at a count vector of total at
most `bd`. -/
theorem prod_descFactorial_le {n : σ →₀ ℕ} {bd : ℕ} (hn : n.degree ≤ bd) (α : σ →₀ ℕ) :
    (α.prod fun S k => (n S).descFactorial k) ≤ bd ^ α.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun S _ => ?_
  exact (Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left ((Finsupp.le_degree S n).trans hn) _)

/-- **A bound on the moments**: for `μ` carried by the count vectors of total at most `bd`, the
moment of order `α` is at most `bd ^ degree α` times the total mass. -/
theorem mixedFactorialMoment_le {μ : (σ →₀ ℕ) → ℝ≥0∞} {bd : ℕ}
    (hμ : ∀ n, bd < n.degree → μ n = 0) (α : σ →₀ ℕ) :
    mixedFactorialMoment μ α ≤ (bd ^ α.degree : ℕ) * ∑' n, μ n := by
  rw [mixedFactorialMoment, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : bd < n.degree
  · rw [hμ n hn, zero_mul]; exact bot_le
  · rw [mul_comm]
    gcongr
    exact_mod_cast prod_descFactorial_le (not_lt.1 hn) α

/-- The moments of a mass function of finite total mass carried by the count vectors of total at
most `bd` are finite. -/
theorem mixedFactorialMoment_ne_top {μ : (σ →₀ ℕ) → ℝ≥0∞} {bd : ℕ}
    (hμ : ∀ n, bd < n.degree → μ n = 0) (hfin : ∑' n, μ n ≠ ⊤) (α : σ →₀ ℕ) :
    mixedFactorialMoment μ α ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (mixedFactorialMoment_le hμ α)

/-- **Mixed factorial moments fix a law of bounded total count.** If `μ` and `ν` vanish at every
count vector of total above `bd`, `μ` has finite total mass, and their mixed factorial moments
agree at every order of total at most `bd`, then `μ = ν`. -/
theorem eq_of_mixedFactorialMoment_eq {μ ν : (σ →₀ ℕ) → ℝ≥0∞} {bd : ℕ}
    (hμ : ∀ n, bd < n.degree → μ n = 0) (hν : ∀ n, bd < n.degree → ν n = 0)
    (hfin : ∑' n, μ n ≠ ⊤)
    (h : ∀ α : σ →₀ ℕ, α.degree ≤ bd → mixedFactorialMoment μ α = mixedFactorialMoment ν α) :
    μ = ν := by
  classical
  have key : ∀ k n, bd < n.degree + k → μ n = ν n := by
    intro k
    induction k with
    | zero => intro n hn; rw [hμ n (by omega), hν n (by omega)]
    | succ k ih =>
      intro n hn
      by_cases hk : bd < n.degree + k
      · exact ih n hk
      have hdeg : n.degree ≤ bd := by omega
      set P : (σ →₀ ℕ) → ℝ≥0∞ :=
        fun m => ((n.prod fun S j => (m S).descFactorial j : ℕ) : ℝ≥0∞) with hP
      have hmom := h n hdeg
      have hνfin : ∑' m, ν m * P m ≠ ⊤ := by
        rw [← mixedFactorialMoment_apply, ← h n hdeg]
        exact mixedFactorialMoment_ne_top hμ hfin n
      rw [mixedFactorialMoment, mixedFactorialMoment,
        ENNReal.tsum_eq_add_tsum_ite (f := fun m => μ m * P m) n,
        ENNReal.tsum_eq_add_tsum_ite (f := fun m => ν m * P m) n] at hmom
      have hrest_ne :
          ∑' m, @ite _ (m = n) (Classical.propDecidable _) 0 (ν m * P m) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hνfin (ENNReal.tsum_le_tsum fun m => ?_)
        split_ifs
        · exact bot_le
        · exact le_rfl
      have hcancel : μ n * P n = ν n * P n := by
        refine (ENNReal.add_left_inj hrest_ne).1 (Eq.trans ?_ hmom)
        congr 1
        refine tsum_congr fun m => ?_
        by_cases hm : m = n
        · rw [if_pos hm, if_pos hm]
        rw [if_neg hm, if_neg hm]
        by_cases hPm : (n.prod fun S j => (m S).descFactorial j) = 0
        · simp only [hP, hPm, Nat.cast_zero, mul_zero]
        have hle := (prod_descFactorial_ne_zero_iff m n).1 hPm
        have hlt := degree_lt_degree_of_le_of_ne hle (Ne.symm hm)
        rw [ih m (by omega)]
      have hP0 : P n ≠ 0 := by
        simp only [hP, ne_eq, Nat.cast_eq_zero]; exact prod_descFactorial_self_ne_zero n
      exact (ENNReal.mul_left_inj hP0 (ENNReal.natCast_ne_top _)).1 hcancel
  funext n
  exact key (bd + 1) n (by omega)

end Finsupp
