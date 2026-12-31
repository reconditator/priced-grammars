/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Countable.Moments

/-!
# The rates of a law on a countable skeleton

The growth rates of a law are those of its mean matrix `M_Q` (`CountableSkeleton.meanMatrix`, a
`NonnegKernel V`), read at a row function `Q`. This module names them in the words of the
countable skeleton: the global rate `ρ_glob(R) = limsup_n ((M_Q^n 𝟙)(R))^{1/n}` and its attainment,
the liminf rate, the local rate `ρ_loc(R) = limsup_n M_Q^n(R,R)^{1/n}`, the bounded spectral radius
`ρ_∞` (`∞` where `M_Q` does not act on bounded vectors), the bounded Collatz–Wielandt number
`ρ_1c(R)`, the first-return mass `frm_o` and the block growth rate `ρ_blk(o)`. The R-classes of a
law are those of its mean matrix, read as `NonnegKernel.IsRTransient (G.meanMatrix Q) o` and its
siblings, with no separate name.

## Main definitions

* `CountableSkeleton.globalRate`, `CountableSkeleton.IsGlobalRateAttained`,
  `CountableSkeleton.lowerGlobalRate` — the global rate, its attainment, the liminf rate.
* `CountableSkeleton.localRate` — the local rate at a rule.
* `CountableSkeleton.boundedSpectralRadius` — `ρ_∞`.
* `CountableSkeleton.boundedCollatzWielandt` — `ρ_1c` at a rule.
* `CountableSkeleton.firstReturnMass` — `frm_o`, the first-return series at one.
* `CountableSkeleton.blockGrowthRate` — `ρ_blk(o)`, the growth rate of the taboo row sums at `o`.

## Main results

* `CountableSkeleton.globalRate_eq`, `CountableSkeleton.isGlobalRateAttained_iff`,
  `CountableSkeleton.lowerGlobalRate_eq`, `CountableSkeleton.localRate_eq`,
  `CountableSkeleton.boundedSpectralRadius_eq`, `CountableSkeleton.boundedCollatzWielandt_eq`,
  `CountableSkeleton.firstReturnMass_eq`, `CountableSkeleton.blockGrowthRate_eq` — each rate is the
  kernel object at the mean matrix; no hypothesis.

## Modeling decisions

* **One object per rate.** Each rate is a definition whose body is the kernel object at
  `G.meanMatrix Q`, so every theorem of `NonnegKernel` about the rate applies after the unfolding
  lemma; nothing is re-proved here.
* **Rates at every rule.** The global rate, its attainment, the liminf rate, the local rate and
  `ρ_1c` are functions of the rule; at an irreducible mean matrix they are the same at every rule
  (`NonnegKernel.IsIrreducible.rowGrowthRate_eq` and its siblings).
* **Values in `[0, ∞]`**, with no summability hypothesis on the rows.

## Scope

Definitions and their unfolding equations only; no relation between the rates is stated here.

## Tags

countable skeleton, law, global rate, local rate, convergence norm, Collatz–Wielandt, first return
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The global rate** `ρ_glob(R) = limsup_n ((M_Q^n 𝟙)(R))^{1/n}` of a row function at a rule. -/
def globalRate (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  (G.meanMatrix Q).rowGrowthRate R

/-- The global rate is **attained** at `R` when `Σ_k ρ_glob(R)^{-k}(M_Q^k 𝟙)(R) < ∞`. At rate `∞`
(the series read at radius `0`) this always holds; at rate `0` it says that `(M_Q^k 𝟙)(R) = 0` for
every `k ≥ 1`. -/
def IsGlobalRateAttained (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : Prop :=
  (G.meanMatrix Q).IsRowGrowthRateAttained R

/-- **The liminf rate** `liminf_n ((M_Q^n 𝟙)(R))^{1/n}` of a row function at a rule. -/
def lowerGlobalRate (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  (G.meanMatrix Q).lowerRowGrowthRate R

/-- **The local rate** `ρ_loc(R) = limsup_n M_Q^n(R,R)^{1/n}` (the convergence norm of the mean
matrix at `R`). -/
def localRate (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  (G.meanMatrix Q).convergenceNorm R

/-- **The bounded spectral radius** `ρ_∞` of a row function: the spectral radius of the mean matrix
on bounded vectors, `∞` where the row sums of the mean matrix are unbounded. -/
def boundedSpectralRadius (Q : ∀ R, G.Production R → ℝ≥0∞) : ℝ≥0∞ :=
  (G.meanMatrix Q).boundedSpectralRadius

/-- **The bounded Collatz–Wielandt number** `ρ_1c(R)` of a row function at a rule. -/
def boundedCollatzWielandt (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  (G.meanMatrix Q).boundedCollatzWielandt R

/-- **The first-return mass** `frm_o`: the mass of the paths of the mean matrix from `o` back to `o`
that avoid `o` in between, summed over their lengths (the first-return series at one). -/
def firstReturnMass (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) : ℝ≥0∞ :=
  PowerSeries.evalENNReal ((G.meanMatrix Q).firstReturnSeries o) 1

/-- **The block growth rate** `ρ_blk(o)`: the growth rate of the mean number of nodes at depth `m`
below an `o`-node that are reached without passing through `o` again (the taboo row sums at
`o`). -/
def blockGrowthRate (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) : ℝ≥0∞ :=
  PowerSeries.coeffGrowthRate ((G.meanMatrix Q).tabooRowSumSeries o)

variable {G}

/-- **The global rate is the row growth rate**: `ρ_glob(R)` of a row function `Q` is the row growth
rate of the mean matrix `M_Q` at `R`. -/
theorem globalRate_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.globalRate Q R = (G.meanMatrix Q).rowGrowthRate R := rfl

/-- **Attainment of the global rate is the kernel's**: the global rate of a row function `Q` is
attained at `R` exactly when the row growth rate of the mean matrix `M_Q` is attained at `R`. -/
theorem isGlobalRateAttained_iff (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.IsGlobalRateAttained Q R ↔ (G.meanMatrix Q).IsRowGrowthRateAttained R := Iff.rfl

/-- **The liminf rate is the lower row growth rate**: the liminf rate of a row function `Q` at `R`
is the lower row growth rate of the mean matrix `M_Q` at `R`. -/
theorem lowerGlobalRate_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.lowerGlobalRate Q R = (G.meanMatrix Q).lowerRowGrowthRate R := rfl

/-- **The local rate is the convergence norm**: `ρ_loc(R)` of a row function `Q` is the convergence
norm of the mean matrix `M_Q` at `R`. -/
theorem localRate_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.localRate Q R = (G.meanMatrix Q).convergenceNorm R := rfl

/-- **The bounded spectral radius is the kernel's**: `ρ_∞` of a row function `Q` is the bounded
spectral radius of the mean matrix `M_Q`. -/
theorem boundedSpectralRadius_eq (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.boundedSpectralRadius Q = (G.meanMatrix Q).boundedSpectralRadius := rfl

/-- **The bounded Collatz–Wielandt number is the kernel's**: `ρ_1c(R)` of a row function `Q` is the
bounded Collatz–Wielandt number of the mean matrix `M_Q` at `R`. -/
theorem boundedCollatzWielandt_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.boundedCollatzWielandt Q R = (G.meanMatrix Q).boundedCollatzWielandt R := rfl

/-- **The first-return mass is the first-return series at one**: `frm_o` of a row function `Q` is
the first-return series of the mean matrix `M_Q` at `o`, evaluated at one. -/
theorem firstReturnMass_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.firstReturnMass Q o = PowerSeries.evalENNReal ((G.meanMatrix Q).firstReturnSeries o) 1 :=
  rfl

/-- **The block growth rate is that of the taboo row sums**: `ρ_blk(o)` of a row function `Q` is the
coefficient growth rate of the taboo row-sum series of the mean matrix `M_Q` at `o`. -/
theorem blockGrowthRate_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.blockGrowthRate Q o = PowerSeries.coeffGrowthRate ((G.meanMatrix Q).tabooRowSumSeries o) :=
  rfl

end CountableSkeleton

end PricedGrammars

end
