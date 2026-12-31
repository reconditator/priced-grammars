/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PricedGrammars.Skeleton.Basic

/-!
# Multi-type branching processes: censuses, offspring laws and the mean matrix

The vocabulary of the multi-type Galton–Watson process carried by a finite skeleton:
censuses of individuals by type, the counting observables on them, an offspring law choosing a
production at each rule, and the mean matrix of that law.

## Main definitions

* `Census` — how many individuals of each type are present (the population vector of the
  process; the census by size of `PricedGrammars.Skeleton.census`, which counts derivations of
  each size, is a different object).
* `countAt` — the observable "number of individuals of type `S`".
* `countAtHom` — that observable as an additive monoid hom.
* `single` — the census of a single individual of type `R`.
* `ProperLaw` — a probability distribution on productions at each rule.
* `lawMeanMatrix` — `M R S` = expected number of type-`S` children of a type-`R`
  individual.

## Main results

* `DerivationLaw.lawMeanMatrix_apply` — an entry of the mean matrix is
  the offspring-law average of the child counts.

## Modeling decisions

* The skeleton is a finite `Skeleton V` (`Fintype V`): types are rules, a production
  of `R` is an offspring pattern, and its multiplicities `G.mult R p S` give the offspring.
* A `ProperLaw` is an arbitrary probability distribution (`PMF`) on the productions of each rule. It
  is an input of the file, not computed here.
* Counts and expectations live in `ℝ≥0∞`, so the mean matrix is defined for every offspring law;
  its entries are finite sums of finite terms.

## Scope

* Only definitions and the unfolding identity of the mean matrix
  (`DerivationLaw.lawMeanMatrix_apply`) are here: no law of the generation census, no moment of it,
  and no law on complete trees is constructed in this file.
* No statement about extinction or the growth of `M ^ k` is made here.

## Tags

branching process, Galton-Watson, census, offspring law, mean matrix
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Censuses -/

/-- A census: how many individuals of each type are present. -/
abbrev Census (V : Type*) := V → ℕ

/-- The observable "number of individuals of type `S`". -/
def countAt (S : V) (z : Census V) : ℝ≥0∞ := (z S : ℝ≥0∞)

omit [Fintype V] [DecidableEq V] in
/-- Counting one type, as an additive monoid hom on censuses. -/
def countAtHom (S : V) : Census V →+ ℝ≥0∞ where
  toFun := countAt S
  map_zero' := by simp [countAt]
  map_add' a b := by simp [countAt]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma coe_countAtHom (S : V) : ⇑(countAtHom (V := V) S) = countAt S := rfl

/-- The census of a single individual of type `R`. -/
def single (R : V) : Census V := fun S => if S = R then 1 else 0

/-! ### The process -/

/-- An *offspring law*: a probability distribution on the productions at every
rule. -/
structure ProperLaw (G : Skeleton V) where
  /-- The distribution on productions at a rule. -/
  productionLaw : ∀ R : V, PMF (G.Production R)

variable {G : Skeleton V}

/-- The **mean matrix**: `lawMeanMatrix L R S` is the expected number of type-`S`
children of a type-`R` individual. -/
noncomputable def lawMeanMatrix (L : ProperLaw G) : Matrix V V ℝ≥0∞ :=
  Matrix.of fun R S =>
    ∑ p : G.Production R, L.productionLaw R p * (G.mult R p S : ℝ≥0∞)

omit [DecidableEq V] in
/-- The mean matrix entry is the offspring-law average of the child
counts. -/
lemma lawMeanMatrix_apply (L : ProperLaw G) {R : V} (S : V) :
    lawMeanMatrix L R S = ∑ p : G.Production R, L.productionLaw R p * (G.mult R p S : ℝ≥0∞) := by
  simp [lawMeanMatrix]

end PricedGrammars.DerivationLaw
