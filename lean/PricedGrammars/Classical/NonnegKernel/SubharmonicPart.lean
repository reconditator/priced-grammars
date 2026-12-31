/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz

/-!
# A subharmonic function lies below the harmonic part

Let `K` be a nonnegative kernel and `x` a function into `[0, ∞]`. The harmonic part of `x` is
`inf_n K^n x`. A function `g` that `K` does not lower (`g ≤ K g`) and that lies below `x` lies
below every `K^n x`, hence below the harmonic part. In particular a nonzero such `g` makes the
harmonic part of `x` nonzero.

## Main results

* `NonnegKernel.le_harmonicPart_of_le_smul` — `g ≤ K g` and `g ≤ x` give `g ≤ inf_n K^n x`; no
  other hypothesis.

## Modeling decisions

* The harmonic part is `NonnegKernel.harmonicPart`, the infimum over `n` of `K^n x`, defined at
  every function into `[0, ∞]`; no excessivity of `x` is assumed.

## Scope

Only the lower bound; no converse, and no statement on when the harmonic part is harmonic.

## Tags

nonnegative kernel, harmonic part, subharmonic function, Riesz decomposition
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **A subharmonic function below `x` lies below the harmonic part of `x`**: if `g ≤ K • g` and
`g ≤ x`, then `g ≤ inf_n K^n • x`. -/
theorem le_harmonicPart_of_le_smul {K : NonnegKernel ι} {g x : ι → ℝ≥0∞} (hgx : g ≤ x)
    (hg : g ≤ K • g) : g ≤ harmonicPart K x := by
  have hpow : ∀ n : ℕ, g ≤ K ^ n • g := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [(pow_succ_smul K n g).1]
      exact ih.trans (smul_mono_right _ hg)
  intro i
  rw [harmonicPart_apply]
  exact le_iInf fun n => (hpow n i).trans (smul_mono_right _ hgx i)

end NonnegKernel

end
