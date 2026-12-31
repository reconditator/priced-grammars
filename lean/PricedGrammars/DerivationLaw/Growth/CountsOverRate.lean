/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.GrowthAtEveryRule

/-!
# The counts over the rate alone have no limit at an order `n ^ j ρ ^ n` with `j ≥ 1`

At a rule `R` for which the growth statement `MultitypeGaltonWatson.HasGrowthAt` holds at the order
`n ^ j ρ ^ n` with `j ≥ 1`, this module shows that the counts divided by `ρ ^ n` alone do not
converge almost surely along the residue class. The mechanism: a nonzero coordinate of the limit
vector makes the count over `ρ ^ n` tend to infinity, so convergence would force every mean of the
limit vector to vanish.

## Main results

* `MultitypeGaltonWatson.HasGrowthAt.not_ae_exists_tendsto_div_pow` — at `j ≥ 1` it is not almost
  sure that at every rule the counts over `ρ ^ n` converge along the residue class.

## Modeling decisions

* Convergence is asked at every rule counted, with a finite limit, along the residue class
  `n = H m + r`.

## Scope

* The growth statement is a hypothesis.
* The conclusion is the failure of almost sure convergence at all rules at once; it names no run
  and no particular rule.

## Tags

branching process, reducible, tied rates, growth
-/

@[expose] public section

open Filter MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **At an order `n ^ j ρ ^ n` with `j ≥ 1` the counts over `ρ ^ n` alone have no limit.** From the
growth statement at the order `n ^ j ρ ^ n` with `j ≥ 1`: it is not almost sure that at every rule
the counts over `ρ ^ n` converge along the residue class. Here each `μ R` is a probability law. -/
theorem HasGrowthAt.not_ae_exists_tendsto_div_pow {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} {ρ : ℝ} {H j r : ℕ} {R : V}
    (hT : HasGrowthAt μ M ρ H R j r) (hj : 0 < j) :
    ¬ ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, ∃ y : ℝ, Tendsto (fun m : ℕ =>
      (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) / ρ ^ (H * m + r)) atTop (𝓝 y) := by
  intro hall
  have hz : ∀ S, powerLimit (ρ⁻¹ • M) H j r R S = 0 := fun S => by
    rw [← hT.mean S]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hall, hT.tendsto_atTop hj] with ω h1 h2
    by_contra hne
    obtain ⟨y, hy⟩ := h1 S
    exact not_tendsto_nhds_of_tendsto_atTop (h2 S hne) y hy
  have h := hT.means_pos
  rw [Finset.sum_eq_zero fun S _ => hz S] at h
  exact lt_irrefl _ h

end MultitypeGaltonWatson
