/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeDirections
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Witness.CountableInexactChainBoundaryWitness
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# The pass/stop chain: the escape measure at the one boundary point

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`),
`CountableSkeleton.passStop`, with the law `(1/2, 1/2)`, the Martin boundary
of the mean matrix at the point mass at `R_0` is one point `ξ`, which is also the whole minimal
Martin boundary, whose kernel is the doubling function `2^n`, and to which the rules `R_n`
converge (`CountableSkeleton.InexactChainWitness.martinBoundary_halfLaw`). The escape measure
seen from `R_0` (`CountableSkeleton.escapeMeasure`) of the multiple `c · 2^n` is `c · δ_ξ`.

## Main results

* `CountableSkeleton.InexactChainWitness.martinBoundary_escapeMeasure_halfLaw` — there is one
  point `ξ` that is the whole Martin boundary and the whole minimal Martin boundary at `R_0`, with
  kernel `2^n`, the limit of the rules `R_n`, and escape measure `c · δ_ξ` for `c · 2^n`.

## Modeling decisions

* The reference is the point mass at the start rule `R_0` (`Pi.single 0 1`), the reference of
  `CountableSkeleton.escapeMeasure` at the rule `0`.
* Multiples of `2^n` carry a real coefficient `c ≥ 0` read by `ENNReal.ofReal`, as in
  `CountableSkeleton.InexactChainWitness.martinBoundary_halfLaw`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and one law on
it; nothing here is a result about every admissible grammar. Escape measures of functions that
are not multiples of `2^n` are not treated here.

## Tags

witness, countable skeleton, chain grammar, escape measure, Martin boundary, minimal Martin
boundary
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter MeasureTheory NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **The escape measure of the pass/stop chain at `R_0`**: there is one point `ξ` that is the
whole Martin boundary and the whole minimal Martin boundary of the mean matrix of the law
`(1/2, 1/2)` at the point mass at `R_0`; its kernel is `2^n`; the rules `R_n` converge to it; and
for every `c ≥ 0` the escape measure seen from `R_0` of `c · 2^n` is `c` times the point mass
at `ξ`. -/
theorem martinBoundary_escapeMeasure_halfLaw :
    ∃ ξ, martinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} ∧
      minimalMartinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} ∧
      (fun x => martinKernelAt x ξ) = (fun n => 2 ^ n) ∧
      Tendsto (fun n : ℕ => MartinCompactification.ofIndex (passStop.meanMatrix halfLaw.rows)
        (Pi.single 0 1) n) atTop (𝓝 ξ) ∧
      ∀ c : ℝ, passStop.escapeMeasure halfLaw.rows 0 (fun n => ENNReal.ofReal c * 2 ^ n) =
        ENNReal.ofReal c • Measure.dirac ξ := by
  obtain ⟨-, -, -, ξ, hB, hM, hk, ht, hrep⟩ := martinBoundary_halfLaw
  refine ⟨ξ, hB, hM, hk, ht, fun c => ?_⟩
  have hh := (InexactChainSpineWitness.isHarmonic_two_pow_mul (ENNReal.ofReal c)).isExcessive
  have hfin : ∀ n : ℕ, ENNReal.ofReal c * 2 ^ n ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [escapeMeasure_eq_martinRepresentingMeasure hh hfin]
  exact hrep c hh hfin

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
