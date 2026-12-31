/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.FaddeevUniformLaw
import PricedGrammars.Classical.InformationTheory.FaddeevTwoOutcome
import PricedGrammars.Classical.NumberTheory.ErdosAdditive

/-!
# Faddeev's theorem

An *index* of finite probability vectors is a family `ψ n : (Fin n → ℝ) → ℝ`. Faddeev's theorem
says that four requirements single out the entropy: symmetry at probability vectors, the pairwise
recursion (merging the last two outcomes, of positive merged mass, costs the merged vector's index
plus the merged mass times a two-outcome index), continuity of the two-outcome index on its
simplex, and the value `log 2` at the fair coin. Under them the index equals
`Σ_i −p_i log p_i` at every probability vector of every arity.

## Main results

* `Faddeev.uniformValue_eq_log` — under the four requirements, the index at the uniform law on
  `n > 0` outcomes is `log n`.
* `Faddeev.eq_sum_negMulLog_of_two_outcome` — **Faddeev's theorem**: under the four requirements,
  `ψ n p = Σ_i −p_i log p_i` at every probability vector `p` of every arity `n`.

## Modeling decisions

* The hypotheses are read at probability vectors, in the binder form of
  `PricedGrammars.Classical.InformationTheory.FaddeevUniformLaw`: symmetry (`hsym`) only at
  probability vectors, the recursion (`hgroup`) only where the merged pair has positive mass,
  continuity (`hcont`) only of `ψ 2` on the two-outcome simplex, and the calibration (`hfair`)
  only at the fair coin `![1 / 2, 1 / 2]`.
* The uniform values are completely additive and slowly varying
  (`Faddeev.uniformValue_mul`, `Faddeev.tendsto_uniformValue_succ_sub`), so Erdős's lemma
  (`ErdosAdditive.eq_mul_log_of_mul_add_of_tendsto_sub`) makes them a multiple of `log n`; the
  fair-coin value fixes the multiple at one. The calibration at every arity then feeds
  `Faddeev.eq_sum_negMulLog_of_continuousOn_two`.
* The entropy is written `∑ i, Real.negMulLog (p i)`, in natural logarithms.

## Scope

The conclusion concerns probability vectors only; off the simplex nothing is said about the index.
The calibration `log n` at uniform laws is proved for `n > 0` only; the empty vector is not
constrained. No witness here shows any of the four requirements indispensable.

## References

* D. K. Faddeev, *On the concept of entropy of a finite probabilistic scheme*, Uspekhi Mat. Nauk
  11 (1956), no. 1, 227–231 (the theorem with calibration at two outcomes).
* P. Erdős, *On the distribution function of additive functions*, Ann. of Math. (2) 47
  (1946), 1–20.

## Tags

entropy, Faddeev, grouping axiom, characterization, uniqueness, additive function, negMulLog
-/

@[expose] public section

open scoped BigOperators

namespace Faddeev

variable {ψ : (n : ℕ) → (Fin n → ℝ) → ℝ}

/-- **The calibration at every arity.** Under symmetry, the pairwise recursion, continuity at two
outcomes and the value `log 2` at the fair coin, the index at the uniform law on `n > 0` outcomes
is `log n`. -/
theorem uniformValue_eq_log
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hfair : ψ 2 ![1 / 2, 1 / 2] = Real.log 2) :
    ∀ n, 0 < n → uniformValue ψ n = Real.log n := by
  have h2 : uniformValue ψ 2 = Real.log 2 := by
    have hv : (fun _ => ((2 : ℕ) : ℝ)⁻¹ : Fin 2 → ℝ) = ![1 / 2, 1 / 2] := by
      funext i; fin_cases i <;> norm_num
    simp only [uniformValue, hv, hfair]
  intro n hn
  rw [ErdosAdditive.eq_mul_log_of_mul_add_of_tendsto_sub (uniformValue_mul hsym hgroup)
    (tendsto_uniformValue_succ_sub hsym hcont hgroup) n hn, h2,
    div_self (Real.log_pos one_lt_two).ne', one_mul]

/-- **Faddeev's theorem.** An index symmetric at probability vectors, obeying the pairwise
recursion, continuous on the two-outcome simplex and worth `log 2` at the fair coin equals
`Σ_i −p_i log p_i` at every probability vector of every arity. -/
theorem eq_sum_negMulLog_of_two_outcome (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hfair : ψ 2 ![1 / 2, 1 / 2] = Real.log 2)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) :=
  eq_sum_negMulLog_of_continuousOn_two ψ hsym hcont hgroup
    (uniformValue_eq_log hsym hcont hgroup hfair) n p hp hsum

end Faddeev
