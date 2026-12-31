/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic -- shake: keep (variable)
import PricedGrammars.Classical.Probability.PMFStrongLaw -- shake: keep (example)
import PricedGrammars.DerivationLaw.BranchingProcess.Corpus -- shake: keep (instance)

/-!
# The corpus average of a statistic, read from the strong law on a countable space

The corpus average of one `[0, ∞]`-valued statistic of independent derivations drawn from a law
`p` on the derivations of a finite skeleton converges almost surely to its expectation
(`DerivationLaw.tendsto_derivStat_ae`, proved from the real strong law). The same conclusion is
read here from the strong law for a law on a countable space with pairwise independent draws
(`PMF.ae_tendsto_sum_div_expect`).

## Main results

* An `example` — the statement of `DerivationLaw.tendsto_derivStat_ae`, whole, derived from
  `PMF.ae_tendsto_sum_div_expect` at the law `p` on `G.Derivation R`.

## Modeling decisions

* The derivation bridges the two statements at three points: the classical one
  takes pairwise independence (implied by the mutual independence of the finite one); it asks the
  statistic finite everywhere, while the finite one asks only a finite expectation (the statistic
  is replaced by `0` off the support of `p`, which leaves the expectation and, almost surely, every
  draw unchanged); and it concludes in `[0, ∞]`, the finite one in `ℝ` (read through
  `ENNReal.toReal`).

## Scope

* No hypothesis is added: the example states the finite theorem whole.
  `PMF.ae_tendsto_sum_div_expect` is stated on any countable space with measurable singletons,
  with pairwise independent draws.
* Both proofs stand; neither is restated as a corollary of the other.

## Tags

strong law of large numbers, corpus, derivation statistic, probability mass function
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The statement of `DerivationLaw.tendsto_derivStat_ae`, no hypothesis added: the corpus average
of one statistic of finite expectation converges almost surely to its expectation, read from the
strong law for a law on a countable space (`PMF.ae_tendsto_sum_div_expect`). -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : V} (p : PMF (G.Derivation R)) (W : ℕ → Ω → G.Derivation R)
    (hlaw : ∀ i, HasLaw (W i) p.toMeasure P) (hindep : iIndepFun W P)
    (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, (χ (W i ω)).toReal) / n)
      atTop (𝓝 (PMF.expect p χ).toReal) := by
  classical
  set f : G.Derivation R → ℝ≥0∞ := fun a => if p a = 0 then 0 else χ a with hfdef
  have hfχ : PMF.expect p f = PMF.expect p χ := by
    rw [PMF.expect_def, PMF.expect_def]
    exact tsum_congr fun a => by by_cases h : p a = 0 <;> simp [hfdef, h]
  have hfin : ∀ a, f a ≠ ⊤ := fun a => by
    by_cases h : p a = 0
    · simp [hfdef, h]
    · simp only [hfdef, h, if_false]
      refine fun ht => hχ (top_unique ?_)
      rw [PMF.expect_def]
      calc ⊤ = p a * χ a := by rw [ht, ENNReal.mul_top h]
        _ ≤ ∑' b, p b * χ b := ENNReal.le_tsum a
  have hae : ∀ᵐ ω ∂P, ∀ i, p (W i ω) ≠ 0 := by
    rw [ae_all_iff]
    intro i
    refine ((hlaw i).ae_iff (p := fun a => p a ≠ 0) Measurable.of_discrete).2 ?_
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact (PMF.toMeasure_apply_eq_zero_iff p MeasurableSet.of_discrete).2
      (Set.disjoint_left.2 fun a ha h => ha h)
  filter_upwards [PMF.ae_tendsto_sum_div_expect p W hlaw (fun i j hij => hindep.indepFun hij) f
    hfin (hfχ ▸ hχ), hae] with ω h hω
  rw [← hfχ]
  refine ((ENNReal.tendsto_toReal (hfχ ▸ hχ)).comp h).congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, hfdef, hω,
    if_false]
  rw [ENNReal.toReal_sum fun i _ => by simpa [hfdef, hω i] using hfin (W i ω)]

end DerivationLaw

end PricedGrammars
