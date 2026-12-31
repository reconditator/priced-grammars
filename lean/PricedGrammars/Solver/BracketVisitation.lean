/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Solver.BracketIntervalCertificate

/-!
# Enclosures read from a bracket of the pricing equation: the objects

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of a priced grammar's charge system bracket its
solved charges, `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` (`PricedGrammar.bracket_row_bounds`). This module names the
objects an enclosure is read from: the row bounds the bracket gives at every production, and the two
ends of a visit-weighted sum whose visits and row values are known only within intervals. Beside the
definitions it proves only that the pricing output lies between the row bounds; the enclosure
theorems that read these objects live in the modules that import this one.

## Main definitions

* `PricedGrammar.rowLo`: the lower row bound `m_p·Γ̄^lo(R) / (n_R·γ_{Γ̄^hi}(p))`, where
  `γ_{Γ̄^hi}(p)` is the production charge of `p` at `Γ̄^hi`.
* `PricedGrammar.rowHi`: the upper row bound `min(1, m_p·Γ̄^hi(R) / (n_R·γ_{Γ̄^lo}(p)))`, with
  `γ_{Γ̄^lo}(p)` the production charge at `Γ̄^lo`.
* `encloseLo`, `encloseHi`: the ends `Σ_R min(v̲(R)·φ̲(R), v̄(R)·φ̲(R))` and
  `Σ_R max(v̲(R)·φ̄(R), v̄(R)·φ̄(R))` of a visit-weighted sum.

## Main results

* `PricedGrammar.rowLo_le_output_le_rowHi`: at a subsolution and a supersolution of the charge
  system, every output probability lies between the two row bounds.

## Modeling decisions

* The row bounds are the expressions of `PricedGrammar.bracket_row_bounds` given names; they
  are computed from the charge, the share vector and the two bracket ends, and are bounds on
  the pricing output, not rows of any law the grammar is given. Neither bound is claimed to
  sum to one over a rule.
* The bracket ends are arbitrary functions `V → ℝ` in the definitions; every statement about
  them carries its subsolution and supersolution hypotheses explicitly.
* The enclosure ends take the visits and the row values as plain functions. The `min` and `max` make
  them correct for a row value of either sign once `0 ≤ v̲ ≤ v ≤ v̄`: for each `R`, `v(R)·φ(R)` is
  an affine function of `v(R)` on `[v̲(R), v̄(R)]` at fixed `φ(R)`, bounded by its values at the
  ends (`encloseLo_le_sum_mul_le_encloseHi`, proved in another module).
* The interval ends `Real.negMulLogLo`, `Real.negMulLogHi` of
  `t ↦ -t ln t` are in `PricedGrammars.Classical.InformationTheory.NegMulLogEnclosure`.

## Scope

* No enclosure beyond that of the pricing output by the row bounds is proved here: that the tree-law
  visitation of the row bounds encloses the true visitation, that the ends enclose a visit-weighted
  sum, and that they close as the bracket narrows are stated and proved elsewhere, under their own
  hypotheses.
* The tree-law visitation of the row bounds, `Skeleton.treeLawVisitation`, takes the value `0` at
  every coordinate whose series is not summable; a bound read from it is meaningful only under
  a hypothesis giving summability.
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace PricedGrammar

/-- The **lower row bound** a bracket gives at the production `p` of `R`:
`m_p·Γ̄^lo(R) / (n_R·Γ̄^hi(p))`, with the production charge of `p` read at the upper end. JUNK
VALUE: `0` where `Γ̄^hi(p) = 0`. -/
def rowLo (P : G.PricedGrammar) (Γlo Γhi : V → ℝ) : G.ProdFun :=
  fun R p => P.shares R p * Γlo R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γhi R p)

/-- The **upper row bound** a bracket gives at the production `p` of `R`:
`min(1, m_p·Γ̄^hi(R) / (n_R·Γ̄^lo(p)))`, with the production charge of `p` read at the lower
end. JUNK VALUE: `0` where `Γ̄^lo(p) = 0`. -/
def rowHi (P : G.PricedGrammar) (Γlo Γhi : V → ℝ) : G.ProdFun :=
  fun R p => min 1 (P.shares R p * Γhi R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γlo R p))

/-- At a subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of a priced grammar's charge system, every
output probability lies between the two row bounds. -/
theorem rowLo_le_output_le_rowHi (P : G.PricedGrammar) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (R : V) (p : G.Production R) :
    P.rowLo Γlo Γhi R p ≤ P.output R p ∧ P.output R p ≤ P.rowHi Γlo Γhi R p :=
  let h := (P.bracket_row_bounds Γlo Γhi hlo hhi).2.2 R p
  ⟨h.1, h.2.1⟩

end PricedGrammar

end Skeleton

variable {V : Type*} [Fintype V]

/-- The **lower end of a visit-weighted enclosure**: `Σ_R min(v̲(R)·φ̲(R), v̄(R)·φ̲(R))`, for
visits known within `[v̲, v̄]` and row values bounded below by `φ̲` (of either sign). -/
def encloseLo (vLo vHi φlo : V → ℝ) : ℝ :=
  ∑ R, min (vLo R * φlo R) (vHi R * φlo R)

/-- The **upper end of a visit-weighted enclosure**: `Σ_R max(v̲(R)·φ̄(R), v̄(R)·φ̄(R))`, for
visits known within `[v̲, v̄]` and row values bounded above by `φ̄` (of either sign). -/
def encloseHi (vLo vHi φhi : V → ℝ) : ℝ :=
  ∑ R, max (vLo R * φhi R) (vHi R * φhi R)

end PricedGrammars
