/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure

/-!
# Census regularity read only at the orders below the discovery exponent

The derivations from a start are graded by the number of productions they apply; the `β`-th
powered mass of a grade is that grade's stratum sum `S_n(β)`, and the exponential growth rate of
the stratum sums is the pressure `𝒫(β)`. A regularity hypothesis says that the stratum sums
actually reach that growth rate — that `n⁻¹ ln S_n(β)` converges to `𝒫(β)`, not merely that its
limit superior is `𝒫(β)`. Convergence along all grades is too much to ask: a component with a
span `ϖ > 1` makes `S_n(β)` vanish off one residue class, so the convergence is asked only along a
set of grades with bounded gaps.

This file states that hypothesis in a relaxed form; it does not derive it from the
census regularity (no implication is proved here). The relaxed form asks convergence only at
the orders of a one-sided interval
`(β* − ρ, β*)` strictly BELOW the discovery exponent, and lets the set of grades depend on the
order: the quantifier order is `∀ β, ∃ A_β`, not `∃ A, ∀ β`. Both relaxations matter.

* *Why below, and not at, the discovery exponent.* The pressure is convex, so it is differentiable
  at all but countably many orders, but it may have a corner exactly at `β*` — two reachable cyclic
  components can share the discovery exponent with different slopes. A hypothesis that reaches
  across `β*`, or that asserts smoothness there, therefore fails on an admissible grammar. The
  tightness of the certificate reads the pressure only below `β*`
  (`WideningCertificate.eventually_le_certExponent_of_censusRegularBelow`), so nothing is lost
  there.
* *Why one set of grades per order.* The set of grades along which the strata reach the growth rate
  is the set of occupied residues of a dominant component at that order, and which component
  dominates can change with the order. A single set serving a whole interval need not exist when the
  dominant component changes.

## Main definitions

* `Skeleton.CensusRegularBelow` — the hypothesis: the census growth is positive, a cyclic
  component is reachable from the start, and for some `ρ > 0`, at every order of
  `(β* − ρ, β*)` there is a set of grades with bounded gaps along which the strata converge to the
  pressure.

## Main results

None: the module states the hypothesis; it proves nothing.

## Modeling decisions

* **Nothing is restated.** The two ingredients of the convergence clause — a set of grades with
  bounded gaps, and convergence of `n⁻¹ ln S_n(β)` to `𝒫(β)` along it — are the
  `Skeleton.HasBoundedGaps` and `Skeleton.StrataConvergeAlong`, used verbatim. The
  convergence therefore lives in `EReal`, in the form of the pressure itself, along the filter
  `atTop ⊓ 𝓟 A`.
* **Added alongside, never substituted.** The four-clause census regularity is untouched:
  it keeps its differentiability clause and its two-sided neighbourhood, and the statements that
  assume it keep their hypotheses. This file adds a second, relaxed hypothesis; no implication
  between the two is proved here.
* **The interval is open at both ends.** The order `β*` itself is excluded, which is the whole
  point; and the left end is excluded because `ρ` is arbitrary, so nothing is gained by including
  it.
* **No law is formed.** A power `S_n(β)` is a sum of numbers over one grade; no probability row is
  reweighted, normalised or edited, and no family of laws is indexed by the order `β`.
* **Every start, every skeleton.** The hypothesis takes any rows and any start on any finite
  skeleton; it reads neither admissibility nor properness of the rows, and it is a hypothesis, not a
  theorem — the file proves no grammar satisfies it.

## Scope

1. **No implication.** Neither `CensusRegular → CensusRegularBelow` nor its converse is stated
   here. The relaxed form carries no differentiability at `β*` and no single set of grades for a
   whole interval.
2. **No instance.** Nothing here exhibits a grammar, priced or not, at which the hypothesis holds,
   and nothing here derives a counting floor, a certificate bound or any consequence from it.
3. **No smoothness anywhere.** The file says nothing about differentiability of the pressure, at
   `β*` or at any other order, and nothing about the corner that motivates the one-sided reading.
4. **No rate.** The radius `ρ` is existential with no lower bound, and the convergence is a bare
   limit with no estimate of when it starts.

## Tags

census, stratum sum, pressure, discovery exponent, bounded gaps, regularity hypothesis
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### The hypothesis at rows and a start -/

section RegularityBelow

variable (G : Skeleton V)

/-- **Census regularity below the discovery exponent `β*`** at rows `Q` and a start `s`: the census
grows, a cyclic component is reachable from `s`, and there is a radius `ρ > 0` such that at EVERY
order `β` of the one-sided interval `(β* − ρ, β*)` some set of grades with bounded gaps carries the
strata to the pressure. The set of grades may depend on `β`, and nothing is asked at `β*` itself or
above it. -/
structure CensusRegularBelow [DecidableEq V] (Q : G.ProdFun) (s : V) : Prop where
  /-- The census growth is positive. -/
  censusGrowth_pos : 0 < G.censusGrowth Q s
  /-- Some rule reachable from `s` (reflexively) lies in a cyclic component. -/
  not_isAcyclicBelow : ¬ Condensation.IsAcyclicBelow G s
  /-- A positive radius `ρ` such that at every order of `(β* − ρ, β*)` some set of grades with
  bounded gaps carries the strata to the pressure; the set may depend on the order. -/
  strata_converge_below : ∃ ρ > 0, ∀ β ∈ Set.Ioo (G.discoveryExponent Q s - ρ)
    (G.discoveryExponent Q s), ∃ A : Set ℕ, HasBoundedGaps A ∧ G.StrataConvergeAlong Q s A β

end RegularityBelow

end Skeleton

end PricedGrammars
