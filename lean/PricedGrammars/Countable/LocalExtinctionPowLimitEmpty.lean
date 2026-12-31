/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionPowLimit
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenerationSizeLimit
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionEmpty
import PricedGrammars.Countable.GenerationSizeFixedPoint

/-!
# The limit-count functional at the empty set: row sums at most one

At the empty set the limit-count functional `s_c`-integrand `localExtinctionPowLimit G.mult ∅ c` is
the upper limit `limsup_n c^{|Z_n|}` on every sample
(`MarkedGaltonWatson.localExtinctionPowLimit_empty`). Where the row sums of the mean matrix are at
most one the generation sizes are eventually constant almost surely, the functional is
multiplicative, almost surely equal to the product limit of its own means, its means
`s_c = 𝔼[c^{N_∞}]` are fixed points of the tree system for every `c ≤ 1`, and they are strictly
increasing in `c` at every rule with `q < 1`. These are the statements of
`PricedGrammars.Countable.GenerationSizeFixedPoint` read on the one object
`localExtinctionPowLimit`.

## Main results

* `CountableSkeleton.localExtinctionPowLimit_empty_fixedPoints_of_rowSum_le_one` — row sums at
  most one: eventually constant generation sizes, fixed points, strict increase in `c` where
  `q < 1`.
* `CountableSkeleton.isMultiplicative_localExtinctionPowLimit_empty` — row sums at most one,
  `c ≤ 1`: multiplicative, and almost surely the product limit of its means.

## Modeling decisions

* The tree law is `CountableSkeleton.ProperLaw.productionArrayLaw`, the mark laws
  `CountableSkeleton.ProperLaw.productionMeasure`.

## Scope

* Row sums at most one are assumed throughout; countably many rules.

## Tags

countable skeleton, tree system, fixed point, limit count, multiplicative functional
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The fixed points `s_c` at the empty set, row sums at most one.** Where every row sum of the
mean matrix is at most one: almost surely the generation sizes are eventually constant; for every
`c ≤ 1` the means of `localExtinctionPowLimit G.mult ∅ c` form a fixed point of the tree system;
and at every rule with `q(R) < 1` they are strictly increasing in `c ∈ [0, 1]`. -/
theorem localExtinctionPowLimit_empty_fixedPoints_of_rowSum_le_one [Countable V]
    (Q : G.ProperLaw) (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) :
    (∀ R, ∀ᵐ ω ∂Q.productionArrayLaw, ∃ N, ∀ n ≥ N,
      (generation G.mult n R ω).card = (generation G.mult N R ω).card) ∧
    (∀ c ≤ 1, G.IsTreeSystemFixedPoint Q.rows
      fun R => ∫⁻ ω, localExtinctionPowLimit G.mult ∅ c R ω ∂Q.productionArrayLaw) ∧
    ∀ R, G.extinctionVector Q.rows R < 1 → ∀ c c' : ℝ≥0∞, c < c' → c' ≤ 1 →
      ∫⁻ ω, localExtinctionPowLimit G.mult ∅ c R ω ∂Q.productionArrayLaw <
        ∫⁻ ω, localExtinctionPowLimit G.mult ∅ c' R ω ∂Q.productionArrayLaw := by
  simp only [localExtinctionPowLimit_empty]
  exact ⟨ae_exists_forall_ge_card_generation_eq_mult Q hM,
    fun c hc => isTreeSystemFixedPoint_lintegral_prodGenerationLimit_const Q hM hc,
    fun R hR c c' hcc' hc' => lintegral_prodGenerationLimit_const_lt Q hM hR hcc' hc'⟩

/-- **The limit-count functional at the empty set is multiplicative, row sums at most one.** Where
every row sum of the mean matrix is at most one and `c ≤ 1`, `localExtinctionPowLimit G.mult ∅ c`
is multiplicative, and almost surely it is the product limit of its own means. -/
theorem isMultiplicative_localExtinctionPowLimit_empty [Countable V] (Q : G.ProperLaw)
    (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsMultiplicative G.mult Q.productionMeasure (localExtinctionPowLimit G.mult ∅ c) ∧
      ∀ R, localExtinctionPowLimit G.mult ∅ c R =ᵐ[Q.productionArrayLaw]
        prodGenerationLimit G.mult
          (fun S => ∫⁻ ω, localExtinctionPowLimit G.mult ∅ c S ω ∂Q.productionArrayLaw) R := by
  rw [localExtinctionPowLimit_empty]
  have hmul := isMultiplicative_prodGenerationLimit_const Q.productionMeasure
    measurableChildren_mult (meanMatrix_offspringLaw_mult_smul_one_le Q hM) hc
  exact ⟨hmul, fun R => hmul.ae_eq_prodGenerationLimit Q.productionMeasure measurableChildren_mult
    (fun S => measurable_prodGenerationLimit measurableChildren_mult S)
    (fun S ω => prodGenerationLimit_le_one (fun _ => hc) S ω) R⟩

end CountableSkeleton

end PricedGrammars
