/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Growth.PowerLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.RestartAtGeneration
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SingleStart
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans

/-!
# The limits along a residue class and the first production

When every rule has critical height at most one at the rate `ρ > 1`, the counts from one rule over
`ρ ^ n` converge along each residue class, and the limit can be read through the first production.
This module proves this and shows that a production of positive probability calling exactly one rule
is followed, with positive probability, by a run that never dies, when the extinction probability of
that rule is below one. The mechanism for the first is that a first generation consisting of one
rule `c` leaves only the walks from `c`.

## Main results

* `MultitypeGaltonWatson.exists_limits_of_first_eq_single` — an integrable nonnegative limit vector
  along `n = H m + r`, its mean, and its vanishing at the rules that the single first rule does not
  reach.
* `PricedGrammars.Skeleton.measure_first_eq_single_and_survives_pos` — when a production of positive
  probability calls `c` once and no other rule, and the generations from `c` die out with
  probability below one, then with positive probability the first generation is one `c` and no
  generation is empty.

## Modeling decisions

* The period `H` is asked through `HasPowerLimitsMod`.

## Scope

* The first result asks critical height at most one at every rule and a rate greater than one.

## Tags

multitype branching process, residue class, first production
-/

@[expose] public section

open Matrix Filter MeasureTheory PricedGrammars.DepthTail MultitypeGaltonWatson
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limits along a residue class, and the first production.** Every rule has critical height
at most one at the rate `ρ > 1`. Along `n = H m + r` the counts of the generations from `R₀` over
`ρ ^ n` converge almost surely to an integrable random vector `Y ≥ 0`. Where the mean counts of a
rule over `ρ ^ n` converge, their limit is the mean of `Y` at that rule. Almost surely, if the first
generation is one `c`, then `Y` is zero at every rule `S` with `(M ^ (H m + r - 1)) c S = 0` for all
large `m`. Here `M` is the mean matrix of a probabilistic polynomial system and `H ≥ 1` is a period
of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`). -/
theorem exists_limits_of_first_eq_single {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • F.meanMatrix) H)
    (hht : ∀ R, ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ 1) (R₀ : V) (r : ℕ) :
    ∃ Y : (ℕ → V × ℕ → V → ℕ) → V → ℝ,
      (∀ S, Integrable (fun ω => Y ω S) (offspringArrayLaw F.offspringMeasure)) ∧
      (∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ S, 0 ≤ Y ω S ∧
        Tendsto (fun m : ℕ => (generationVector (Pi.single R₀ 1) (H * m + r) ω S : ℝ) /
          ρ ^ (H * m + r)) atTop (𝓝 (Y ω S))) ∧
      (∀ S l, Tendsto (fun m : ℕ => ((ρ⁻¹ • F.meanMatrix) ^ (H * m + r)) R₀ S) atTop (𝓝 l) →
        ∫ ω, Y ω S ∂offspringArrayLaw F.offspringMeasure = l) ∧
      ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ c S,
        generationVector (Pi.single R₀ 1) 1 ω = Pi.single c 1 →
          (∀ᶠ m in atTop, (F.meanMatrix ^ (H * m + r - 1)) c S = 0) → Y ω S = 0 := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  obtain ⟨hae, -, hmean, hnn⟩ := tendsto_div_pow_growthLimit F.hasMeanMatrix_offspringMeasure
    F.lintegral_sq_offspringMeasure_ne_top F.meanMatrix_nonneg hρ hH hOL 0 (Pi.single R₀ 1)
    (fun R hR => absurd (hht R) (by omega)) r
  have hae' : ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ S,
      Tendsto (fun m : ℕ => (generationVector (Pi.single R₀ 1) (H * m + r) ω S : ℝ) /
        ρ ^ (H * m + r)) atTop
        (𝓝 (growthLimit F.meanMatrix ρ H 0 r (Pi.single R₀ 1) ω S)) := by
    filter_upwards [hae] with ω hω S
    exact (hω S).congr fun m => by rw [pow_zero, one_mul]
  refine ⟨growthLimit F.meanMatrix ρ H 0 r (Pi.single R₀ 1), fun S => (hmean S).1, ?_,
    fun S l hl => ?_, ?_⟩
  · filter_upwards [hae'] with ω h2 S
    exact ⟨ge_of_tendsto' (h2 S) fun m =>
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _), h2 S⟩
  · rw [(hmean S).2, Finset.sum_natCast_single_mul]
    refine tendsto_nhds_unique
      (tendsto_pow_apply_div_powerLimit F.meanMatrix_nonneg hρ0 hH hOL 0 r (hht R₀) S)
      (hl.congr fun m => ?_)
    rw [inv_smul_pow_apply, pow_zero, one_mul]
  · filter_upwards [hae', ae_pow_pos_of_first_eq_single F (Pi.single R₀ 1)] with ω h1 h2 c S hc hz
    refine tendsto_nhds_unique (h1 S) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hz, eventually_ge_atTop 1] with m hm hm1
    have hle : 1 ≤ H * m + r := (Nat.mul_pos hH hm1).trans_le (Nat.le_add_right _ r)
    have h0 : generationVector (Pi.single R₀ 1) (H * m + r) ω S = 0 := by
      by_contra hne
      have h3 := h2 c hc (H * m + r - 1) S (by rwa [Nat.add_sub_cancel' hle])
      rw [hm] at h3
      exact lt_irrefl 0 h3
    rw [h0, Nat.cast_zero, zero_div]

end MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A production that calls one rule, followed by a run that never dies.** The production `p` of
the rule `R₀` has positive probability and calls the rule `c` once and no other, and the generations
from `c` die out with probability below one. Then with positive probability the first generation
from `R₀` is one `c` and no generation is empty. Here `Q` is a proper law. -/
theorem measure_first_eq_single_and_survives_pos {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) {R₀ c : V} (p : G.Production R₀) (hp : 0 < Q R₀ p)
    (hpc : ∀ S, G.mult R₀ p S = (Pi.single c 1 : V → ℕ) S)
    (hq : MultitypeGaltonWatson.extinctionVector
      (G.offspringSystem Q hQ.1).offspringMeasure c < 1) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    0 < offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
      {ω | generationVector (Pi.single R₀ 1) 1 ω = Pi.single c 1 ∧
        ∀ n, generationVector (Pi.single R₀ 1) n ω ≠ 0} := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  refine measure_generationVector_eq_and_survives_pos _ _ 1 ?_ ?_
  · have h1 : {ω : ℕ → V × ℕ → V → ℕ | generationVector (Pi.single R₀ 1) 1 ω =
        Pi.single c 1} = (fun ω => ω 0 (R₀, 0)) ⁻¹' {Pi.single c 1} := Set.ext fun ω =>
      iff_of_eq (congrArg (· = Pi.single c 1) (funext fun S => generationVector_single_one R₀ ω S))
    have hmeas : Measurable fun ω : ℕ → V × ℕ → V → ℕ => ω 0 (R₀, 0) :=
      (measurable_pi_apply (R₀, 0)).comp (measurable_pi_apply 0)
    rw [h1, ← Measure.map_apply hmeas (measurableSet_singleton _), map_offspring]
    intro h
    have h2 : ∀ᵐ x ∂(G.offspringSystem Q hQ.1).offspringMeasure R₀, x ≠ Pi.single c 1 :=
      measure_eq_zero_iff_ae_notMem.1 h
    rw [MonotonePolySystem.ae_offspringMeasure_iff] at h2
    exact h2 p hp (funext hpc)
  · rw [Fintype.prod_pow_pi_single_one]
    exact hq

end PricedGrammars.Skeleton
