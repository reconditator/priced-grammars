/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
import PricedGrammars.DerivationLaw.Moments.ChargeCensus

/-!
# The visitation calculus of an arbitrary subcritical assignment

Fix a skeleton `G` and a nonnegative assignment `Q` that is proper — its row sums to one at every
rule — and spectrally subcritical, `ρ(M_Q) < 1` for the mean matrix `M_Q`. The visit vector `v_s`,
whose coordinate `v_s(R)` is the expected number of `R`-labelled nodes of a derivation drawn from
`Q` and started at `s`, is then governed entirely by the transposed affine system

```text
v = 𝟙_s + M_Qᵀ·v,        𝟙_s the indicator of the start rule.
```

This file collects two readings of that system at an arbitrary such `Q`: its solution as a
Neumann series, and the uniqueness of the solution.

The visit vector itself is a tree-measure expectation, not a series: everything below is an
identification of that probabilistic object with algebra, and nothing here re-derives the
generation bookkeeping that defines it.

## Main results

* `PricedGrammars.CriticalVisits.visits_eq_neumannSolve_transpose` — it is the Neumann
  solution of that system.
* `PricedGrammars.CriticalVisits.eq_visits_of_eq_single_add_transpose` — uniqueness: any
  solution of the system is the visit vector.

## Modeling decisions

* **The start vector is the indicator `fun R => if s = R then 1 else 0`**, matching the source
  vectors of the rest of the visitation development; the coordinate form of the system carries
  the equality the other way round, so the two spellings are related by symmetry of equality and
  not by a convention choice.
* **Subcriticality enters only as entrywise summability of the powers.** The spectral hypothesis
  is converted once, and the transposed hypothesis is obtained by swapping indices; no norm
  adapted to `M_Qᵀ`, no contraction constant and no identity `ρ(M_Qᵀ) = ρ(M_Q)` is needed, and
  none is proved here.

## Scope

Nothing here assumes the skeleton productive, the assignment strictly positive, or the rule type
nonempty: the hypotheses are nonnegativity, properness and spectral subcriticality, and each is
used. Nothing here compares the visit vector of `Q` with the visitation series of a priced
solved-charge vector — that identification would make the statements of the priced development
corollaries of these, and it is not proved here. Nothing here pairs the visit vector against a
charge source vector; that pairing is a separate statement. Neither the resolvent form
`(I − M_Qᵀ)⁻¹·𝟙_s` nor the convergence of the iteration `v ← 𝟙_s + M_Qᵀ·v` from an arbitrary initial
vector is stated here.

## Tags

visit vector, renewal system, Neumann series, resolvent, affine iteration, skeleton,
subcritical assignment
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace CriticalVisits

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ExpectedCounts PricedGrammars.ScoreRay

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
  {Q : ∀ R : V, G.Production R → ℝ}

/-! ### The transposed system -/

/-- **The visit vector is the Neumann solution of its system**: summing the generations of the
transposed system reproduces the expected visit counts. Here `Q` is nonnegative, every row of `Q`
sums to one and `Q` is subcritical. -/
theorem visits_eq_neumannSolve_transpose
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    visits G Q s
      = Matrix.neumannSolve (G.meanMatrix Q)ᵀ (fun R => if s = R then (1 : ℝ) else 0) :=
  Matrix.eq_neumannSolve (summable_meanMatrix_transpose_pow_entry hrho)
    (visits_eq_single_add_transpose hQ0 hQnorm hrho s)

/-- **Uniqueness of the visit vector.** Solving the transposed system identifies a vector as the
expected visit counts; no sign condition is needed to determine it. Here `Q` is nonnegative, every
row of `Q` sums to one and `Q` is subcritical. -/
theorem eq_visits_of_eq_single_add_transpose
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) {v : V → ℝ}
    (hv : v = (fun R => if s = R then (1 : ℝ) else 0) + (G.meanMatrix Q)ᵀ *ᵥ v) :
    v = visits G Q s :=
  (Matrix.eq_neumannSolve (summable_meanMatrix_transpose_pow_entry hrho) hv).trans
    (visits_eq_neumannSolve_transpose hQ0 hQnorm hrho s).symm

end CriticalVisits

end PricedGrammars
