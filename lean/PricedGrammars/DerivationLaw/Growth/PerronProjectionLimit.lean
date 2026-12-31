/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.DerivationLaw.Growth.LimitZeroSetOneRate

/-!
# The limit of a growing projection on a grammar

For a proper law `Q` with mean matrix `M`, a rate `ρ > 1` and a vector `v ≥ 0` with `M v = ρ v`, the
number `⟨Z_n, v⟩ / ρ ^ n` read on the generations `Z_n` of a run converges almost surely. This
module states the convergence beside the event on which the limit is positive.

## Main results

* `PricedGrammars.Skeleton.ae_tendsto_and_pos_limitProcess` — the convergence, the event on which
  the limit is positive, and the rules from which it is positive with positive probability.

## Modeling decisions

* The runs are those of the branching process of the offspring laws of the grammar, from any start.
* The limit is the limit process of the numbers `⟨Z_n, v⟩ / ρ ^ n`.

## Scope

* Finite skeletons and every proper law. The mean matrix need not be irreducible, and `v` may be
  zero at some rules.

## Tags

branching process, growth rate, survival
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory MultitypeGaltonWatson
open scoped Topology ProbabilityTheory

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **When a projection grows.** At a proper law with `v ≥ 0`, `M v = ρ v` and `ρ > 1`, from every
start `⟨Z_n, v⟩ / ρ ^ n` converges almost surely; almost surely the limit is positive exactly when
every generation holds a rule with `v > 0`; and from one rule `R` the limit is zero with probability
below one exactly when `v R > 0`. -/
theorem ae_tendsto_and_pos_limitProcess {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {ρ : ℝ} (hρ : 1 < ρ) {v : V → ℝ} (hv : 0 ≤ v) (hvm : G.meanMatrix Q *ᵥ v = ρ • v) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let W : (V → ℕ) → (ℕ → V × ℕ → V → ℕ) → ℝ := fun z₀ => (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
    (∀ z₀, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W z₀ ω))) ∧
    (∀ z₀, {ω | 0 < W z₀ ω} =ᵐ[P] {ω | ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0}) ∧
    ∀ R, P.real {ω | W (Pi.single R 1) ω = 0} < 1 ↔ 0 < v R := by
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  exact ⟨fun z₀ => ae_tendsto_dotProduct_div
    (G.offspringSystem Q hQ.1).hasMeanMatrix_offspringMeasure z₀ hvm hv (one_pos.trans hρ),
    pos_limitProcess_ae_eq_forall_exists Q hQ hρ hv hvm⟩

end PricedGrammars.Skeleton
