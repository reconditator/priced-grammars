/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableSurvivingLineWitness
import PricedGrammars.Countable.GenerationSizeFixedPoint

/-!
# A line that does not finish: a continuum of fixed points of its tree system

For the line with returns of `PricedGrammars.Witness.CountableSurvivingLineWitness`
(`R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at `(1 − e_n − 2b_n, b_n, b_n, e_n)`), the
mean matrix has row sums at most one, so the generation sizes `|Z_n|` of the derivation tree are
eventually constant almost surely: `N_∞ := lim_n |Z_n|` exists. For every `c ∈ [0, 1]`,
`s_c(R) := 𝔼_R[c^{N_∞}]` is a fixed point of the tree system, and since the line survives from every
rule with positive probability, `c ↦ s_c(R)` is strictly increasing at every rule: the fixed points
of the tree system in `[0, 1]^ℕ` include a continuum.

## Main results

* `CountableSkeleton.SurvivingLineWitness.ae_exists_forall_ge_card_generation_eq_lineLaw` — `N_∞`
  exists almost surely from every rule.
* `CountableSkeleton.SurvivingLineWitness.isTreeSystemFixedPoint_sizeLimit` — `s_c` is a fixed point
  for every `c ∈ [0, 1]`.
* `CountableSkeleton.SurvivingLineWitness.sizeLimit_lt` — `c < c′ ≤ 1` give `s_c(R) < s_{c′}(R)` at
  every rule.

## Modeling decisions

* `c^{N_∞}` is `MarkedGaltonWatson.prodGenerationLimit` of the constant `c`, on the law of the
  derivation tree `CountableSkeleton.ProperLaw.productionArrayLaw`.

## Scope

* The values `s_c(R_0)` are not computed; no decimal is claimed.

## Tags

witness, countable skeleton, tree system, fixed point, generation size, continuum of fixed points
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- The mean matrix of the line with returns has row sums at most one. -/
theorem tsum_meanMatrix_le_one (R : ℕ) : ∑' S, lineSkeleton.meanMatrix lineLaw.rows R S ≤ 1 :=
  (NonnegKernel.tsum_le_linftyNorm _ R).trans linftyNorm_meanMatrix_le_one

/-- **The generation sizes of the line with returns settle almost surely**: `N_∞ = lim_n |Z_n|`
exists from every rule. -/
theorem ae_exists_forall_ge_card_generation_eq_lineLaw (R : ℕ) :
    ∀ᵐ ω ∂lineLaw.productionArrayLaw, ∃ N, ∀ n ≥ N,
      (generation lineSkeleton.mult n R ω).card = (generation lineSkeleton.mult N R ω).card :=
  ae_exists_forall_ge_card_generation_eq_mult lineLaw tsum_meanMatrix_le_one R

/-- **`s_c = 𝔼[c^{N_∞}]` is a fixed point of the tree system of the line with returns** for every
`c ∈ [0, 1]`, `N_∞` the limit of the generation sizes. -/
theorem isTreeSystemFixedPoint_sizeLimit {c : ℝ≥0∞} (hc : c ≤ 1) :
    lineSkeleton.IsTreeSystemFixedPoint lineLaw.rows fun R =>
      ∫⁻ ω, prodGenerationLimit lineSkeleton.mult (fun _ => c) R ω ∂lineLaw.productionArrayLaw :=
  isTreeSystemFixedPoint_lintegral_prodGenerationLimit_const lineLaw tsum_meanMatrix_le_one hc

/-- **The fixed points `s_c = 𝔼[c^{N_∞}]` of the line with returns are strictly increasing in
`c ∈ [0, 1]`** at every rule, `N_∞` the limit of the generation sizes. -/
theorem sizeLimit_lt (R : ℕ) {c c' : ℝ≥0∞} (hcc : c < c') (hc' : c' ≤ 1) :
    ∫⁻ ω, prodGenerationLimit lineSkeleton.mult (fun _ => c) R ω ∂lineLaw.productionArrayLaw <
      ∫⁻ ω, prodGenerationLimit lineSkeleton.mult (fun _ => c') R ω
        ∂lineLaw.productionArrayLaw :=
  lintegral_prodGenerationLimit_const_lt lineLaw tsum_meanMatrix_le_one
    (extinctionVector_lt_one R) hcc hc'

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars
