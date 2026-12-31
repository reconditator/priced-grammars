/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail

/-!
# The expected size of a law on derivations, and the cost of a step between two laws

For any law `μ` on the derivations from a nonterminal `s`, its *expected size* is the mean number
of production applications of a derivation drawn from `μ`, `∫ |τ| dμ(τ)`; the *size step cost*
from a law `μ` to a law `μ′` is the increase `E_{μ′}|τ| − E_μ|τ|` of the expected size. Both are
functions of the laws alone: they apply to the derivation law of a row assignment, to the image
of a law on a decorated grammar under forgetting its decorations, or to any other law on the
derivations.

## Main definitions

* `Skeleton.expectedNodeCount` — the expected size `∫ |τ| dμ` of a law on derivations.
* `Skeleton.nodeCountStepCost` — the difference of the expected sizes of two laws.

## Main results

* None: the module provides the two definitions above only.

## Modeling decisions

* **Size is the node count.** The size of a derivation is `DerivationLaw.nodeCount`, the
  number of its production applications, as in `UnitChargeExpectedSize`.
* **Laws are measures.** `expectedNodeCount` takes any measure on the derivations from `s`, so it
  reads a law however that law is produced; nothing here produces or edits a law.
* **Real values, Bochner integral.** The expected size is the Bochner integral in `ℝ`. JUNK VALUE
  `0` at a law under which the size is not integrable (an infinite expected size, or a measure
  of infinite total mass); the size step cost inherits it. The lower integral in `ℝ≥0∞`
  (`∫⁻ |τ| dμ`) is the faithful reading when finiteness is in doubt.
* **Orientation of the step cost.** `nodeCountStepCost μ μ′ = E_{μ′}|τ| − E_μ|τ|`: from `μ` to
  `μ′`, positive when the step lengthens derivations, at most zero when it shortens them.

## Scope

Only the definitions are given: no theorem is proved here. In particular nothing here relates
`expectedNodeCount` to the lower integral or to the expected unit charge of a row assignment,
shows that a law built elsewhere (for instance the image of a decorated law) has finite expected
size, or reads the expected size off a system of linear equations on a decorated grammar; at such
a law `expectedNodeCount` is the integral whatever its value, and `0` if the size is not
integrable.

## Tags

expected size, node count, step cost, derivation law
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- **The expected size of a law on derivations**: `∫ |τ| dμ(τ)`, the mean number of production
applications of a derivation drawn from `μ`. JUNK VALUE `0` when the size is not integrable
under `μ`. -/
noncomputable def expectedNodeCount (μ : Measure (G.Derivation s)) : ℝ :=
  ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂μ

/-- **The size step cost from a law `μ` to a law `μ′`** on the derivations from `s`: the increase
`E_{μ′}|τ| − E_μ|τ|` of the expected size. JUNK VALUES those of `expectedNodeCount`. -/
noncomputable def nodeCountStepCost (μ μ' : Measure (G.Derivation s)) : ℝ :=
  expectedNodeCount μ' - expectedNodeCount μ

variable [DecidableEq V]

end Skeleton

end PricedGrammars
