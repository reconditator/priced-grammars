/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The census of a rule that only repeats itself

A rule **repeats itself** when each of its productions either carries exactly one reference, to
the rule itself, or carries no reference at all. Its derivations are then chains: a run of
repeating productions followed by one terminating production. In the dependency graph a repeating
production is a self-loop at the rule, so with one the rule is, on its own, a linear cyclic
component. This file computes the census of
such a rule exactly — the total power mass of its derivations of each size — and reads off its
growth rate.

Everything follows from the stratum recursion. At a repeating production the only child is a
derivation from the rule itself, so the recursion contributes the row factor times the census of the
preceding size; a terminating production has no offspring, so it contributes only at
size one. The census of size `n+1` is therefore `c^n·d`, where `c` is the row mass of the repeating
productions at the order and `d` that of the terminating ones. A geometric sequence has growth
rate the logarithm of its ratio, so the pressure is `log c` — and read in the reals, with
strictly positive rows, it is `log (Σ_{p repeating} Q(p|R)^β)`.

`SelfLoopCensus.pressure_eq_log` states the pressure as the logarithm of that repeating row mass;
with one repeating production of row `π` the mass is `π^β`, the affine form `β·log π` not being
stated separately here. The root split and the single-reference contribution are another
module's lemmas, stated for an arbitrary rule (`SelfLoopCensus.strataSum_root_split`,
`SelfLoopCensus.strataSum_size_one`, `SelfLoopCensus.tsum_offspring_single`, of `StratumRecursion`);
the growth rates of geometric sequences are `PressureWeightForm`'s
(`SelfLoopCensus.expGrowthSup_of_geometric`, `SelfLoopCensus.expGrowthSup_of_two_geometric`).

## Main results

* `SelfLoopCensus.strataSum_one`, `SelfLoopCensus.strataSum_succ_succ` — the two arms of the
  recursion at a repeating rule.
* `SelfLoopCensus.strataSum_eq` — the closed form `S_{n+1}(β) = c^n·d`.
* `SelfLoopCensus.pressure_eq_log` — the growth rate is `log c`, where `c` and `d` are nonzero and
  finite.

## Modeling decisions

* **The split is given, not computed.** The repeating and the terminating productions are supplied
  as two finite sets covering the productions, with the hypotheses saying what their members
  reference; no decidability of "repeats itself" is needed and no classification of rules is
  formed.
* **Any nonnegative rows.** The rows need not be proper and need not come from a pricing; a pricing
  output and the rows of a cut law are such rows.
* **Pricing coordinates.** The rows are the caller's; nothing here forms or edits a law, and the
  census is the one the skeleton and the rows already determine.
* **Every real order.** The root split used here (in `StratumRecursion`) carries no
  nonnegative-order hypothesis: the splitting of a derivation's likelihood over its offspring is a
  power of a finite product of finite values, which factors at every order. Everything here is
  then stated at every real order.

## Scope

1. **One reference at a time.** The closed form is for a rule each of whose productions
   references the rule itself once or nothing at all; a production carrying two or more
   references is not treated, and the contribution of a production with a single reference to
   another rule is not summed into a closed form here.
2. **No derivation-level bijection.** The chains are never constructed: only their total mass at
   each size is computed, by the recursion.
3. **Both sides must be inhabited.** The growth-rate statement asks the row masses of the repeating
   and of the terminating productions to be nonzero and finite, as with one of each at strictly
   positive rows; with no terminating production the census vanishes identically and with no
   repeating production it is supported at size one.

## Tags

skeleton, census, stratum sum, pressure, self-reference, geometric sequence
-/

@[expose] public section

open Filter

open scoped ENNReal

namespace PricedGrammars

namespace SelfLoopCensus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The two arms of the recursion -/

/-- **The census at size one** is the row mass, at the order `β`, of the terminating productions.
Here the rows are nonnegative and `R` only repeats itself: each of its productions carries one
reference, to `R`, or none. -/
theorem strataSum_one (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) {R : V} (A B : Finset (G.Production R))
    (hstay : ∀ p ∈ A, ∀ T, G.mult R p T = if T = R then 1 else 0)
    (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B) :
    G.strataSum Q R 1 β = ∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β := by
  classical
  rw [strataSum_size_one Q hQ β R,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    rcases hcover p with hA | hB
    · have h1 := hp R
      rw [hstay p hA R, if_pos rfl] at h1
      exact absurd h1 one_ne_zero
    · exact hB
  · exact hexit p

/-- **The census two sizes up** is the row mass of the repeating productions times the census one
size up. Here the rows are nonnegative and `R` only repeats itself: each of its productions carries
one reference, to `R`, or none. -/
theorem strataSum_succ_succ (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) {R : V} (A B : Finset (G.Production R))
    (hstay : ∀ p ∈ A, ∀ T, G.mult R p T = if T = R then 1 else 0)
    (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B) (n : ℕ)
        :
    G.strataSum Q R (n + 2) β
      = (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * G.strataSum Q R (n + 1) β := by
  classical
  rw [strataSum_root_split Q hQ β
    (by omega : 1 ≤ n + 2)]
  have hterm : ∀ p : G.Production R, (ENNReal.ofReal (Q R p) ^ β *
      ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n + 2 - 1},
        ∏ i, G.strataSum Q i.1 (f.val i) β)
      = if p ∈ A then ENNReal.ofReal (Q R p) ^ β * G.strataSum Q R (n + 1) β else 0 := by
    intro p
    by_cases hp : p ∈ A
    · rw [if_pos hp, tsum_offspring_single (hstay p hp) Q β (n + 2 - 1)]
      norm_num
    · have hB : p ∈ B := (hcover p).resolve_left hp
      rw [if_neg hp, tsum_offspring_exit (hexit p hB) Q β (by omega : n + 2 - 1 ≠ 0), mul_zero]
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_filter, Finset.filter_univ_mem,
    ← Finset.sum_mul]

/-- **The closed form of the census**: a run of `n` repeating productions followed by one
terminating production. Here the rows are nonnegative and `R` only repeats itself: each of its
productions carries one reference, to `R`, or none. -/
theorem strataSum_eq (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) {R : V} (A B : Finset (G.Production R))
    (hstay : ∀ p ∈ A, ∀ T, G.mult R p T = if T = R then 1 else 0)
    (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B) (n : ℕ)
        :
    G.strataSum Q R (n + 1) β
      = (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) ^ n * ∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β := by
  induction n with
  | zero => rw [pow_zero, one_mul, strataSum_one Q hQ β A B hstay hexit hcover]
  | succ m ih =>
      rw [strataSum_succ_succ Q hQ β A B hstay hexit hcover m, ih, pow_succ]
      ring

/-! ### The growth rate -/

/-- **The pressure of a rule that only repeats itself** is the logarithm of the row mass of its
repeating productions: the census is geometric with that ratio. Here the rows are nonnegative and
`R` only repeats itself: each of its productions carries one reference, to `R`, or none. The row
masses of the repeating and of the terminating productions are nonzero and finite. -/
theorem pressure_eq_log (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (β : ℝ) {R : V} (A B : Finset (G.Production R))
    (hstay : ∀ p ∈ A, ∀ T, G.mult R p T = if T = R then 1 else 0)
    (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B)
    (hc0 : (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) ≠ 0)
    (hctop : (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) ≠ ⊤)
    (hd0 : (∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β) ≠ 0)
    (hdtop : (∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β) ≠ ⊤) :
    G.pressure Q R β = ENNReal.log (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) := by
  rw [G.pressure_eq Q R β]
  exact expGrowthSup_of_geometric hc0 hctop hd0 hdtop
    (strataSum_eq Q hQ β A B hstay hexit hcover)

end SelfLoopCensus

end PricedGrammars
