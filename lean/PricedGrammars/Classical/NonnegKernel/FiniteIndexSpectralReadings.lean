/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# Two spectral readings of a kernel on a finite index

For a nonnegative kernel `K` on a finite index, two readings of the spectral radius.

First, at an irreducible kernel with finite entries the bounded Collatz–Wielandt number is
attained: the Perron vector `v` is positive and finite and its ratio `(K v)(j) / v(j)` equals the
bounded Collatz–Wielandt number at every index. So the lower bracket `inf_j (K v)(j) / v(j)` of
`v` is that number, which `NonnegKernel.IsIrreducible.iSup_iInf_smul_div_eq_boundedCollatzWielandt`
identifies with the supremum of the lower brackets.

Second, with infinite entries allowed, every convergence norm is at most one exactly when no
infinite entry lies on a cycle and the real matrix that keeps the finite entries and puts `1` at
the infinite ones has spectral radius at most one.

## Main results

* `NonnegKernel.IsIrreducible.exists_smul_div_eq_boundedCollatzWielandt` — finite index,
  irreducible, finite entries: a positive finite `v` with `(K • v) j / v j` equal to
  `boundedCollatzWielandt K i` at every `j`.
* `NonnegKernel.forall_convergenceNorm_le_one_iff_one_at_top` — finite index, any entries:
  `(∀ i, convergenceNorm K i ≤ 1)` iff no infinite entry `K a b` has `b` reaching `a` and the real
  matrix with `1` at the infinite entries has spectral radius at most one.

## Modeling decisions

* Values in `[0, ∞]`; the spectral radius is the finite library's `Matrix.realRadius`, as in
  `NonnegKernel.IsIrreducible.boundedCollatzWielandt_eq_realRadius`.
* The value `1` at an infinite entry is one choice of a positive number;
  `NonnegKernel.forall_convergenceNorm_le_one_iff` holds for every positive choice.

## Scope

* The attainment is proved on a finite index with finite entries and an irreducible kernel only;
  on an infinite index, or with an infinite entry, it is not treated.
* The second reading compares the convergence norms with one only; it gives no value of the
  largest convergence norm when an infinite entry is present.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 1.

## Tags

nonnegative kernel, Perron vector, Collatz–Wielandt, convergence norm, spectral radius

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The bounded Collatz–Wielandt number is attained** at an irreducible kernel with finite
entries on a finite index: some positive finite `v` has `(K • v) j / v j` equal to the bounded
Collatz–Wielandt number at every index `j`. -/
theorem IsIrreducible.exists_smul_div_eq_boundedCollatzWielandt [Finite ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (hfin : ∀ i j, K i j ≠ ⊤) (i : ι) :
    ∃ v : ι → ℝ≥0∞, (∀ j, 0 < v j) ∧ (∀ j, v j ≠ ⊤) ∧
      ∀ j, (K • v) j / v j = boundedCollatzWielandt K i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Nonempty ι := ⟨i⟩
  obtain ⟨v, hv0, hvtop, hKv⟩ := hK.exists_perron hfin
  refine ⟨v, fun j => pos_iff_ne_zero.2 (hv0 j), hvtop, fun j => ?_⟩
  rw [hK.boundedCollatzWielandt_eq_realRadius hfin i, hKv, Pi.smul_apply, smul_eq_mul,
    ENNReal.mul_div_cancel_right (hv0 j) (hvtop j)]

/-- **All convergence norms at most one, read on one matrix**: on a finite index, every
convergence norm of `K` is at most one iff no infinite entry `K a b` has `b` reaching `a` and the
real matrix with the finite entries of `K` and `1` at its infinite entries has spectral radius at
most one. -/
theorem forall_convergenceNorm_le_one_iff_one_at_top [Fintype ι] [DecidableEq ι]
    (K : NonnegKernel ι) :
    (∀ i, convergenceNorm K i ≤ 1) ↔
      (∀ a b, K a b = ⊤ → ∀ k,
        ((Matrix.of fun a b => if K a b = ⊤ then (1 : ℝ) else (K a b).toReal) ^ k) b a = 0) ∧
        (Matrix.of fun a b => if K a b = ⊤ then (1 : ℝ) else (K a b).toReal).realRadius ≤ 1 :=
  forall_convergenceNorm_le_one_iff
    (fun a b => by simp only [Matrix.of_apply]; split_ifs <;> positivity)
    (fun a b h => by simp [h]) (fun a b h => by simp [h])

end NonnegKernel
