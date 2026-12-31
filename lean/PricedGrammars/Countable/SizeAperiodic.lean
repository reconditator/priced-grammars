/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census

/-!
# Aperiodic rows on a countable skeleton: two consecutive sizes from every rule

Rows `P` on the productions of a countable skeleton (the rows of a proper law among them) are
*aperiodic* when from every rule `R` two consecutive sizes carry positive mass: some `n` has
`P_R(|τ| = n) > 0` and `P_R(|τ| = n + 1) > 0`, where `P_R(|τ| = n)` is the total mass of the
derivations from `R` with `n` nodes — the stratum sum `G.strataSum P R n 1`.

## Main definitions

* `CountableSkeleton.IsSizeAperiodic G P` — from every rule two consecutive sizes carry positive
  mass.

## Main results

* `CountableSkeleton.isSizeAperiodic_iff` — the predicate is, by definition,
  `∀ R, ∃ n, 0 < G.strataSum P R n 1 ∧ 0 < G.strataSum P R (n + 1) 1`.

## Modeling decisions

* **The mass of a size.** `P_R(|τ| = n)` is the stratum sum at order one,
  `CountableSkeleton.strataSum P R n 1`, the sum in `[0, ∞]` of the derivation masses
  `derivMass P τ` over the finite derivations from `R` with `n` nodes.
* **Any rows in `[0, ∞]`.** The predicate takes rows valued in `ℝ≥0∞`; for a proper law `Q` it is
  read at `Q.rows`. No properness, finiteness of productions or countability is part of it.
* **The same predicate as on a finite skeleton.** This is the countable form of
  `PricedGrammars.Skeleton.IsSizeAperiodic`; it is distinct from the aperiodicity of a state
  of a nonnegative kernel (`NonnegKernel.IsAperiodicAt`).

## Scope

A definition and its unfolding only; no fact about aperiodic rows is proved here. The aperiodicity
of a lumped quotient's tree coefficients is a different statement, not named here.

## Tags

aperiodic, size law, strata, node count, countable skeleton
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **Aperiodic rows on a countable skeleton**: from every rule `R` two consecutive sizes carry
positive mass — some `n` has `P_R(|τ| = n) > 0` and `P_R(|τ| = n + 1) > 0`, where `P_R(|τ| = n)`
is the stratum sum at order one, the total mass of the derivations from `R` with `n` nodes. -/
def IsSizeAperiodic (P : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∀ R, ∃ n, 0 < G.strataSum P R n 1 ∧ 0 < G.strataSum P R (n + 1) 1

/-- Unfolding aperiodicity: the predicate written out. -/
theorem isSizeAperiodic_iff {G : CountableSkeleton V} {P : ∀ R, G.Production R → ℝ≥0∞} :
    G.IsSizeAperiodic P ↔ ∀ R, ∃ n, 0 < G.strataSum P R n 1 ∧ 0 < G.strataSum P R (n + 1) 1 :=
  Iff.rfl

end CountableSkeleton

end PricedGrammars
