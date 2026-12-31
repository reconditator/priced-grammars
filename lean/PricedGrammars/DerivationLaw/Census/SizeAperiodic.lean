/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure

/-!
# Aperiodic rows: two consecutive sizes from every rule

Rows `Q` on the productions of a finite skeleton (a law among them) are *aperiodic* when from
every rule `R` two consecutive sizes carry positive mass: some `n` has `Q_R(|τ| = n) > 0` and
`Q_R(|τ| = n + 1) > 0`, where `Q_R(|τ| = n)` is the total of `Q(τ)` over the derivations `τ` from
`R` with `n` nodes — the stratum sum `G.strataSum Q R n 1`.

## Main definitions

* `Skeleton.IsSizeAperiodic G Q` — from every rule two consecutive sizes carry positive mass.

## Main results

* `Skeleton.isSizeAperiodic_iff` — the predicate is, by definition,
  `∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1`.

## Modeling decisions

* **The mass of a size.** `Q_R(|τ| = n)` is the stratum sum at order one,
  `Skeleton.strataSum Q R n 1 = Σ_{|τ| = n} Q(τ)` in `[0, ∞]`, the size `|τ|` the node count.
  For nonnegative rows this is the total of `Q(τ)` over the derivations from `R` of size `n`; a
  negative product would count as `0` (the `ENNReal.ofReal` convention of the stratum sum).
* **Any rows.** The predicate is stated for any rows `Q`; properness, positivity or criticality
  are not part of it.
* **A property of the size law, not of a kernel.** It is distinct from the aperiodicity of a
  state of a nonnegative kernel (`NonnegKernel.IsAperiodicAt`, a gcd of return times), which is
  a property of the mean matrix and not this one.

## Scope

A definition and its unfolding only; no fact about aperiodic rows is proved here. A sufficient
condition (a production of positive row with no references and one with exactly one reference at
every rule) is `Skeleton.exists_strataSum_pos_and_succ_pos`, and the size law that assumes it is
`Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible_four_pi`, both in
`PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw`. The skeleton is finite; the countable form
is `CountableSkeleton.IsSizeAperiodic`.

## Tags

aperiodic, size law, strata, node count
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Aperiodic rows**: from every rule `R` two consecutive sizes carry positive mass — some `n`
has `Q_R(|τ| = n) > 0` and `Q_R(|τ| = n + 1) > 0`, where `Q_R(|τ| = n)` is the stratum sum at
order one, the total of `Q(τ)` over the derivations from `R` with `n` nodes. -/
def IsSizeAperiodic (Q : G.ProdFun) : Prop :=
  ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1

/-- Unfolding aperiodicity: the predicate written out. -/
theorem isSizeAperiodic_iff {G : Skeleton V} {Q : G.ProdFun} :
    G.IsSizeAperiodic Q ↔ ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1 :=
  Iff.rfl

end Skeleton

end PricedGrammars
