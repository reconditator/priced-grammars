/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.DirectionAlongPowers

/-!
# The direction of the generations without irreducibility and in the periodic case

For a proper law on a grammar whose mean matrix `M_Q` has a positive right eigenvector at a rate
`ρ > 1`, this module gives the asymptotic composition of the generations: a fixed direction when the
powers `M_Q ^ k / ρ ^ k` converge to a rank-one limit, and a direction that turns through the cyclic
classes when `M_Q` is irreducible of period `h`. The mechanism is that the generation over `ρ ^ n`
is a random factor, the limit of the weighted generation size, times a deterministic vector.

## Main results

* `PricedGrammars.Skeleton.ae_tendsto_direction_of_pow` — if `M_Q ^ k / ρ ^ k → v uᵀ` with `v > 0`,
  then almost surely the generation over `ρ ^ n` tends to `W u`.
* `PricedGrammars.Skeleton.tendsto_integral_sq_direction_of_pow` — the same convergence in mean
  square.
* `PricedGrammars.Skeleton.tendsto_direction_residue` — at irreducible `M_Q` of period `h`, the
  difference of the generation over `ρ ^ n` and `W` times the vector equal to `h u` on the cyclic
  class of the generation tends to zero, almost surely and in mean square.

## Modeling decisions

* `W` is the limit process of `⟨Z_n, v⟩ / ρ ^ n`, `v` the right eigenvector of `M_Q` at `ρ`.

## Scope

* The rate is greater than one.
* The first two results take the convergence of the matrix powers as a hypothesis; the third asks
  irreducibility.

## Tags

multitype branching process, periodic, direction, growth
-/

@[expose] public section

open Filter MultitypeGaltonWatson MeasureTheory
open scoped Matrix Topology

namespace PricedGrammars.Skeleton

section

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [Fintype V] [DecidableEq V]

/-- **The direction on a grammar without irreducibility**: at a proper law with `v > 0`,
`M_Q v = ρ v`, `ρ > 1` and `M_Q ^ k / ρ ^ k → v uᵀ`, almost surely the generation over `ρ ^ n` tends
to `W u`, `W` the limit process of `⟨Z_n, v⟩ / ρ ^ n`. -/
theorem ae_tendsto_direction_of_pow {G : PricedGrammars.Skeleton V}
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {u v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ R, 0 < v R) (hvm : G.meanMatrix Q *ᵥ v = ρ • v)
    (hpow : ∀ R S, Tendsto (fun k => (G.meanMatrix Q ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S)))
    (z₀ : V → ℕ) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    ∀ᵐ ω ∂P, Tendsto (fun n => (ρ ^ n)⁻¹ • fun S => (generationVector z₀ n ω S : ℝ)) atTop
      (𝓝 ((filtration (V := V)).limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) P ω • u)) := by
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (PricedGrammars.Skeleton.isProbabilistic_offspringSystem hQ)
  exact MultitypeGaltonWatson.ae_tendsto_direction_of_pow
    (G.offspringSystem Q hQ.1).hasMeanMatrix_offspringMeasure
    (G.offspringSystem Q hQ.1).lintegral_sq_offspringMeasure_ne_top hvm hv hρ z₀ hpow

/-- **The same in mean square**: the squared distance of the generation over `ρ ^ n` to `W u` is
integrable at every `n`, and its mean tends to zero. Here `Q` is a proper law, `M_Q v = ρ v` with
`v > 0` and `ρ > 1`, `M_Q ^ k / ρ ^ k → v uᵀ`, and `W` is the limit process of `⟨Z_n, v⟩ / ρ ^ n`,
`Z_n` the generation. -/
theorem tendsto_integral_sq_direction_of_pow {G : PricedGrammars.Skeleton V}
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {u v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ R, 0 < v R) (hvm : G.meanMatrix Q *ᵥ v = ρ • v)
    (hpow : ∀ R S, Tendsto (fun k => (G.meanMatrix Q ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S)))
    (z₀ : V → ℕ) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let W := (filtration (V := V)).limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) P
    (∀ n : ℕ, Integrable (fun ω =>
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u‖ ^ 2) P) ∧
    Tendsto (fun n : ℕ => ∫ ω,
      ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (PricedGrammars.Skeleton.isProbabilistic_offspringSystem hQ)
  exact MultitypeGaltonWatson.tendsto_integral_sq_direction_of_pow
    (G.offspringSystem Q hQ.1).hasMeanMatrix_offspringMeasure
    (G.offspringSystem Q hQ.1).lintegral_sq_offspringMeasure_ne_top hvm hv hρ z₀ hpow

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

open PricedGrammars.Skeleton in
/-- **The periodic direction on a grammar, almost surely and in mean square.** At a proper law with
irreducible `M_Q` of period `h`, cyclic classes `c`, Perron pair `u, v` with `⟨u, v⟩ = 1` and
`ρ > 1`: for the branching process of `Q` from one `R₀`-individual, `Z_n / ρ ^ n - W · d_n → 0`
almost surely and in mean square (sup norm), where `d_n` is `h · u` on the cyclic class `c R₀ + n`
and zero elsewhere; the squared distance is integrable at every `n`. Here `W` is the limit process
of `⟨Z_n, v⟩ / ρ ^ n`. -/
theorem tendsto_direction_residue {G : PricedGrammars.Skeleton V}
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : (G.meanMatrix Q).IsPeriod i₀ h) {c : V → ZMod h}
    (hc : (G.meanMatrix Q).IsCyclicClassMap i₀ h c) {u v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = ρ • u)
    (hvm : G.meanMatrix Q *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (R₀ : V) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let Z := fun n => generationVector (Pi.single R₀ 1 : V → ℕ) n
    let Wl := (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
    let d : ℕ → V → ℝ := fun n S => if c S = c R₀ + n then (h : ℝ) * u S else 0
    (∀ᵐ ω ∂P, Tendsto (fun n => (ρ ^ n)⁻¹ • (fun S => (Z n ω S : ℝ)) - Wl ω • d n) atTop
      (𝓝 0)) ∧
    (∀ n : ℕ, Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (Z n ω S : ℝ)) - Wl ω • d n‖ ^ 2) P) ∧
    Tendsto (fun n => ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (Z n ω S : ℝ)) - Wl ω • d n‖ ^ 2 ∂P) atTop
      (𝓝 0) := by
  intro P Z Wl d
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _ (isProbabilistic_offspringSystem hQ)
  have hL2 := tendsto_integral_sq_direction_residue (F := G.offspringSystem Q hQ.1) hM hper hc hρ hu
    hv hum hvm
    huv R₀
  refine ⟨?_, hL2.1, hL2.2⟩
  filter_upwards [ae_tendsto_direction_residue (F := G.offspringSystem Q hQ.1) hM hper hc hρ hu hv
    hum hvm huv R₀] with ω hω
  rw [tendsto_pi_nhds]
  intro S
  refine (hω S).congr fun n => ?_
  change (generationVector (Pi.single R₀ 1) n ω S : ℝ) / ρ ^ n -
      (if c S = c R₀ + n then (h : ℝ) * u S else 0) * Wl ω =
    (ρ ^ n)⁻¹ * (generationVector (Pi.single R₀ 1) n ω S : ℝ) -
      Wl ω * (if c S = c R₀ + n then (h : ℝ) * u S else 0)
  ring

end

end PricedGrammars.Skeleton
