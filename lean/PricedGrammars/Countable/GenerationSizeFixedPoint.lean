/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenerationSizeLimit
import PricedGrammars.Countable.FixedPointTreeLaw

/-!
# Fixed points of the tree system from the limit of the generation sizes

For a proper law `Q` on a countable skeleton whose mean matrix has row sums at most one (every rule
has at most one reference in mean), the number `|Z_n|` of nodes at depth `n` of the derivation tree
from a rule (finished or not, read on the tree law `CountableSkeleton.ProperLaw.productionArrayLaw`)
is eventually constant almost surely: `N_∞ := lim_n |Z_n|` exists and is finite. For every
`s ∈ [0, 1]` the functional `s^{N_∞}` is multiplicative, so `s_c(R) := 𝔼_R[c^{N_∞}]` is a fixed
point of the tree system in `[0, 1]^V` for every `c ∈ [0, 1]`. Where the law survives from `R` with
positive probability (`q(R) < 1`), `c ↦ s_c(R)` is strictly increasing on `[0, 1]`: the fixed points
form a continuum.

## Main results

* `CountableSkeleton.ae_exists_forall_ge_card_generation_eq_mult` — under row sums at most one, the
  generation sizes are eventually constant almost surely.
* `CountableSkeleton.isTreeSystemFixedPoint_lintegral_prodGenerationLimit_const` — for every
  `c ∈ [0, 1]`, `R ↦ 𝔼_R[c^{N_∞}]` is a fixed point of the tree system.
* `CountableSkeleton.lintegral_prodGenerationLimit_const_lt` — at a rule with `q(R) < 1`,
  `c < c′` in `[0, 1]` give `s_c(R) < s_{c′}(R)`.

## Modeling decisions

* `c^{N_∞}` is `MarkedGaltonWatson.prodGenerationLimit G.mult (fun _ => c)`, the upper limit of
  `c^{|Z_n|}`, which is the limit where the generation sizes settle; the hypothesis "row sums at
  most one" is stated on the mean matrix `CountableSkeleton.meanMatrix`.
* The fixed points are `CountableSkeleton.IsTreeSystemFixedPoint` (in `[0, 1]^V`, fixed by the tree
  system), obtained from the multiplicative-functional converse
  `CountableSkeleton.isTreeSystemFixedPoint_lintegral_of_isMultiplicative`.

## Scope

* The row-sum hypothesis is what gives the limit `N_∞`; where the generation sizes may grow
  (row sums above one) no limit and no fixed point is claimed here.
* The values of `s_c` are not computed.

## Tags

tree system, fixed point, generation size, supermartingale, multiplicative functional, continuum of
fixed points
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- Where the row sums of the mean matrix of a proper law are at most one, so are those of the mean
kernel of its offspring law, read on the production array. -/
theorem meanMatrix_offspringLaw_mult_smul_one_le (Q : G.ProperLaw)
    (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) :
    MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) •
      (1 : V → ℝ≥0∞) ≤ 1 := by
  rw [meanMatrix_offspringLaw_mult]
  intro R
  rw [NonnegKernel.smul_apply]
  simpa using hM R

/-- **The limit of the generation sizes exists**: for a proper law whose mean matrix has row sums at
most one, almost surely the generation sizes of the derivation tree from `R` are eventually
constant. -/
theorem ae_exists_forall_ge_card_generation_eq_mult [Countable V] (Q : G.ProperLaw)
    (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ∃ N, ∀ n ≥ N,
      (generation G.mult n R ω).card = (generation G.mult N R ω).card :=
  ae_exists_forall_ge_card_generation_eq Q.productionMeasure measurableChildren_mult
    (meanMatrix_offspringLaw_mult_smul_one_le Q hM) R

/-- **`𝔼[c^{N_∞}]` is a fixed point of the tree system**: for a proper law whose mean matrix has row
sums at most one and every `c ∈ [0, 1]`, `R ↦ 𝔼_R[c^{N_∞}]` is a fixed point in `[0, 1]^V`. -/
theorem isTreeSystemFixedPoint_lintegral_prodGenerationLimit_const [Countable V]
    (Q : G.ProperLaw) (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) {c : ℝ≥0∞} (hc : c ≤ 1) :
    G.IsTreeSystemFixedPoint Q.rows
      fun R => ∫⁻ ω, prodGenerationLimit G.mult (fun _ => c) R ω ∂Q.productionArrayLaw :=
  isTreeSystemFixedPoint_lintegral_of_isMultiplicative
    (isMultiplicative_prodGenerationLimit_const Q.productionMeasure measurableChildren_mult
      (meanMatrix_offspringLaw_mult_smul_one_le Q hM) hc)
    (fun R => measurable_prodGenerationLimit measurableChildren_mult R)
    (fun R ω => prodGenerationLimit_le_one (fun _ => hc) R ω)

/-- **The fixed points `s_c` are strictly increasing in `c` where the law may survive**: for a
proper law whose mean matrix has row sums at most one, at a rule `R` with `q(R) < 1`, `c < c′ ≤ 1`
give `𝔼_R[c^{N_∞}] < 𝔼_R[c′^{N_∞}]`. -/
theorem lintegral_prodGenerationLimit_const_lt [Countable V] (Q : G.ProperLaw)
    (hM : ∀ R, ∑' S, G.meanMatrix Q.rows R S ≤ 1) {R : V}
    (hq : G.extinctionVector Q.rows R < 1) {c c' : ℝ≥0∞} (hcc : c < c') (hc' : c' ≤ 1) :
    ∫⁻ ω, prodGenerationLimit G.mult (fun _ => c) R ω ∂Q.productionArrayLaw <
      ∫⁻ ω, prodGenerationLimit G.mult (fun _ => c') R ω ∂Q.productionArrayLaw := by
  have hlim := ae_exists_forall_ge_card_generation_eq_mult Q hM R
  have hext := measurableSet_extinct (P := G.Production) measurableChildren_mult R
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (measurable_prodGenerationLimit measurableChildren_mult R).aemeasurable
    (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_le_one_of_le_one Q.productionMeasure
      fun ω => prodGenerationLimit_le_one (fun _ => hcc.le.trans hc') R ω))
    ?_ (s := (Extinct G.mult R)ᶜ) ?_ ?_
  · filter_upwards [hlim] with ω ⟨N, hN⟩
    rw [(tendsto_prod_generation_const_of_forall_ge (s := c) hN).2,
      (tendsto_prod_generation_const_of_forall_ge (s := c') hN).2]
    exact pow_le_pow_left₀ zero_le hcc.le _
  · rw [measure_compl hext (measure_ne_top _ _), productionArrayLaw_extinct, measure_univ]
    exact (tsub_pos_of_lt hq).ne'
  · filter_upwards [hlim] with ω ⟨N, hN⟩ hω
    rw [(tendsto_prod_generation_const_of_forall_ge (s := c) hN).2,
      (tendsto_prod_generation_const_of_forall_ge (s := c') hN).2]
    have hne : (generation G.mult N R ω).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact fun h => hω ⟨N, h⟩
    exact ENNReal.pow_lt_pow_left hne hcc

end CountableSkeleton

end PricedGrammars
