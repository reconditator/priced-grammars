/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
public import PricedGrammars.Witness.CountableThirdFixedPointFibreWitness

/-!
# The third fixed point's conditioned walk: the two harmonic rays are extreme

At the witness law `CountableSkeleton.ThirdFixedPointWitness.law` on the outward binary walk, the
mean matrix of the law conditioned on finishing has the two positive harmonic vectors `𝔥₊`
(`CountableSkeleton.ThirdFixedPointWitness.risingHarmonicR`, vanishing toward `−∞`) and `𝔥₋`
(`CountableSkeleton.ThirdFixedPointWitness.fallingHarmonicR`, its mirror), both one at `R_0`, and
its finite harmonic vectors are exactly the nonnegative combinations of the two
(`CountableSkeleton.ThirdFixedPointWitness.isHarmonic_iff_exists_eq_combination`). This module
shows that each spans an extreme ray of that cone: a harmonic vector below `𝔥₊` is `c · 𝔥₊` with
`0 ≤ c ≤ 1`, and likewise for `𝔥₋`; so both are minimal harmonic.

## Main results

* `CountableSkeleton.ThirdFixedPointWitness.eq_mul_risingHarmonicR_of_le`,
  `CountableSkeleton.ThirdFixedPointWitness.eq_mul_fallingHarmonicR_of_le` — a harmonic vector of
  the conditioned mean matrix below `𝔥₊` (below `𝔥₋`) is `c · 𝔥₊` (`c · 𝔥₋`), `0 ≤ c ≤ 1`.
* `CountableSkeleton.ThirdFixedPointWitness.isMinimalHarmonic_risingHarmonicR`,
  `CountableSkeleton.ThirdFixedPointWitness.isMinimalHarmonic_fallingHarmonicR` — both are minimal
  harmonic.
* `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_iff_combination_extreme` — the packaged
  statement: the cone is the quadrant of `𝔥₊` and `𝔥₋`, and both rays are extreme.

## Modeling decisions

* The harmonic vectors are real sequences on `ℤ` read in `[0, ∞]` through `ENNReal.ofReal`, as in
  `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_iff_exists_eq_combination`; the
  coefficient of a ray is a real `c` read the same way.

## Scope

This module is a witness: one law on one hand-built skeleton with infinitely many rules; nothing
here is a result about every admissible grammar. It identifies no Martin boundary point of this
walk.

## Tags

witness, countable skeleton, binary walk, conditioned law, harmonic vector, extreme ray, minimal
harmonic function
-/

@[expose] public section

noncomputable section

open Filter Topology NonnegKernel

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ThirdFixedPointWitness

open SurvivingOutputWitness

/-- **`𝔥₊` is an extreme ray**: a harmonic vector of the conditioned mean matrix below `𝔥₊` is
`c · 𝔥₊` with `0 ≤ c ≤ 1`. -/
theorem eq_mul_risingHarmonicR_of_le {g : ℤ → ℝ≥0∞}
    (hg : (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic g)
    (hle : g ≤ fun n => ENNReal.ofReal (risingHarmonicR n)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      g = fun n => ENNReal.ofReal c * ENNReal.ofReal (risingHarmonicR n) := by
  have hfin : ∀ n, g n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n)
  obtain ⟨α, β, hα, hβ, rfl⟩ := (isHarmonic_iff_exists_eq_combination g hfin).1 hg
  have hreal : ∀ n, α * risingHarmonicR n + β * fallingHarmonicR n ≤ risingHarmonicR n :=
    fun n => (ENNReal.ofReal_le_ofReal_iff (risingHarmonicR_pos n).le).1 (hle n)
  have hβ0 : β = 0 := by
    by_contra hne
    have hpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hne)
    have hlim : Tendsto (fun k : ℕ => risingHarmonicR (-(k : ℤ)) +
        -β * fallingHarmonicR (-(k : ℤ))) atTop atBot :=
      Tendsto.add_atBot tendsto_risingHarmonicR_neg_natCast
        (tendsto_fallingHarmonicR_neg_natCast.const_mul_atTop_of_neg (neg_lt_zero.2 hpos))
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
    have h1 := hreal (-(k : ℤ))
    have h2 := mul_nonneg hα (risingHarmonicR_pos (-(k : ℤ))).le
    linarith
  subst hβ0
  refine ⟨α, hα, ?_, funext fun n => ?_⟩
  · have := hreal 0
    rw [show risingHarmonicR 0 = 1 from harmonicR_zero _] at this
    linarith [fallingHarmonicR_pos 0]
  · rw [zero_mul, add_zero, ENNReal.ofReal_mul hα]

/-- **`𝔥₋` is an extreme ray**: a harmonic vector of the conditioned mean matrix below `𝔥₋` is
`c · 𝔥₋` with `0 ≤ c ≤ 1`. -/
theorem eq_mul_fallingHarmonicR_of_le {g : ℤ → ℝ≥0∞}
    (hg : (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic g)
    (hle : g ≤ fun n => ENNReal.ofReal (fallingHarmonicR n)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      g = fun n => ENNReal.ofReal c * ENNReal.ofReal (fallingHarmonicR n) := by
  have hfin : ∀ n, g n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n)
  obtain ⟨α, β, hα, hβ, rfl⟩ := (isHarmonic_iff_exists_eq_combination g hfin).1 hg
  have hreal : ∀ n, α * risingHarmonicR n + β * fallingHarmonicR n ≤ fallingHarmonicR n :=
    fun n => (ENNReal.ofReal_le_ofReal_iff (fallingHarmonicR_pos n).le).1 (hle n)
  have hα0 : α = 0 := by
    by_contra hne
    have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
    have hlim : Tendsto (fun k : ℕ => fallingHarmonicR (k : ℤ) +
        -α * risingHarmonicR (k : ℤ)) atTop atBot :=
      Tendsto.add_atBot tendsto_fallingHarmonicR_natCast
        (tendsto_risingHarmonicR_natCast.const_mul_atTop_of_neg (neg_lt_zero.2 hpos))
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
    have h1 := hreal (k : ℤ)
    have h2 := mul_nonneg hβ (fallingHarmonicR_pos (k : ℤ)).le
    linarith
  subst hα0
  refine ⟨β, hβ, ?_, funext fun n => ?_⟩
  · have := hreal 0
    rw [show fallingHarmonicR 0 = 1 from harmonicR_zero _] at this
    linarith [risingHarmonicR_pos 0]
  · rw [zero_mul, zero_add, ENNReal.ofReal_mul hβ]

/-- **`𝔥₊` is minimal harmonic** for the conditioned mean matrix. -/
theorem isMinimalHarmonic_risingHarmonicR :
    IsMinimalHarmonic (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows))
      fun n => ENNReal.ofReal (risingHarmonicR n) := by
  refine IsMinimalHarmonic.of_forall_le isHarmonic_risingHarmonicR
    (fun h => by simpa [show risingHarmonicR 0 = 1 from harmonicR_zero _] using congrFun h 0)
    (fun _ => ENNReal.ofReal_ne_top) fun v hv hle => ?_
  obtain ⟨c, -, hc1, rfl⟩ := eq_mul_risingHarmonicR_of_le hv hle
  exact ⟨ENNReal.ofReal c, ENNReal.ofReal_le_one.2 hc1, rfl⟩

/-- **`𝔥₋` is minimal harmonic** for the conditioned mean matrix. -/
theorem isMinimalHarmonic_fallingHarmonicR :
    IsMinimalHarmonic (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows))
      fun n => ENNReal.ofReal (fallingHarmonicR n) := by
  refine IsMinimalHarmonic.of_forall_le isHarmonic_fallingHarmonicR
    (fun h => by simpa [show fallingHarmonicR 0 = 1 from harmonicR_zero _] using congrFun h 0)
    (fun _ => ENNReal.ofReal_ne_top) fun v hv hle => ?_
  obtain ⟨c, -, hc1, rfl⟩ := eq_mul_fallingHarmonicR_of_le hv hle
  exact ⟨ENNReal.ofReal c, ENNReal.ofReal_le_one.2 hc1, rfl⟩

/-- **The harmonic cone of the conditioned walk is a quadrant of two extreme rays**: a finite
vector is harmonic for the conditioned mean matrix iff it is `α 𝔥₊ + β 𝔥₋` with `α, β ≥ 0`; a
harmonic vector below `𝔥₊` is `c 𝔥₊`, and one below `𝔥₋` is `c 𝔥₋`, `0 ≤ c ≤ 1`; and `𝔥₊`, `𝔥₋`
are minimal harmonic. -/
theorem isHarmonic_iff_combination_extreme :
    (∀ h : ℤ → ℝ≥0∞, (∀ n, h n ≠ ⊤) →
      ((binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic h ↔
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
          h = fun n => ENNReal.ofReal (α * risingHarmonicR n + β * fallingHarmonicR n))) ∧
    (∀ g : ℤ → ℝ≥0∞,
      (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic g →
      g ≤ (fun n => ENNReal.ofReal (risingHarmonicR n)) →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        g = fun n => ENNReal.ofReal c * ENNReal.ofReal (risingHarmonicR n)) ∧
    (∀ g : ℤ → ℝ≥0∞,
      (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic g →
      g ≤ (fun n => ENNReal.ofReal (fallingHarmonicR n)) →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        g = fun n => ENNReal.ofReal c * ENNReal.ofReal (fallingHarmonicR n)) ∧
    IsMinimalHarmonic (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows))
      (fun n => ENNReal.ofReal (risingHarmonicR n)) ∧
    IsMinimalHarmonic (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows))
      (fun n => ENNReal.ofReal (fallingHarmonicR n)) :=
  ⟨isHarmonic_iff_exists_eq_combination, fun _ hg hle => eq_mul_risingHarmonicR_of_le hg hle,
    fun _ hg hle => eq_mul_fallingHarmonicR_of_le hg hle, isMinimalHarmonic_risingHarmonicR,
    isMinimalHarmonic_fallingHarmonicR⟩

end ThirdFixedPointWitness

end CountableSkeleton

end PricedGrammars
