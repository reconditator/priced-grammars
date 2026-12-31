/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Census.CriticalLawPressure
import PricedGrammars.DerivationLaw.Census.LargestDerivation
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The number of distinct derivations among `N` draws at a critical law

Draw derivations independently from one rule at a proper finishing law `Q` of spectral radius one in
which no critical class reaches another. The size of a derivation then has the tail
`P(|τ| > n) ~ κ / √n` (`PricedGrammars.Skeleton.tendsto_sqrt_mul_measureReal_lt_nodeCount`), and the
probability of a derivation is geometric in its size, from above and from below. So the number of
distinct derivations among `N` draws is of order `N / √(ln N)` where the rule reaches a critical
class. A rule that reaches none is the subject of
`PricedGrammars.Skeleton.exists_distinctCount_le_rpow_of_forall_not_reachable`.

## Main results

* `PricedGrammars.Skeleton.exists_distinctCount_between_div_sqrt_log` — from a rule that reaches a
  critical class: the number of distinct derivations lies between `a N / √(ln N)` and
  `b N / √(ln N)`, `0 < a ≤ b`, in mean and almost surely, from some `N` on.
* `PricedGrammars.Skeleton.exists_distinctCount_comp_between_div_sqrt_log` — the images of the
  derivations under any map: the same upper bound, and the lower bound with `a / K` when at most `K`
  derivations of positive probability share an image.

## Modeling decisions

* The law may give a production the probability zero; neither strict positivity nor a productive
  skeleton is assumed. The derivations of probability zero are never drawn.
* A critical law is not subcritical, so its derivation law is
  `PricedGrammars.CriticalSize.derivPMFOfConsistent` at a proof that every rule finishes.
* The constants `a`, `b` depend on the law and the rule, not on the run.
* A class of the mean matrix is critical when the block of the matrix on it has spectral radius one;
  "reaches" is by a path of positive length.

## Scope

* The convergence of the number of distinct derivations times `√(ln N) / N` is not claimed.
* A critical class that reaches another is excluded; the order is then another
  (`PricedGrammars.CriticalDistinctCountWitness.exists_distinctCount_between_criticalChain`).

## Tags

distinct count, critical law, size tail, derivation law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology
open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### The probability of a derivation and its size -/

/-- The probability of one derivation under the derivation law of a proper finishing law is the
product of the rows along the derivation. -/
theorem atomMass_derivPMFOfConsistent (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {R : V} (τ : G.Derivation R) :
    atomMass (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure τ
      = τ.prob Q := by
  rw [atomMass, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
    CriticalSize.derivPMFOfConsistent_apply, weight_rowsLaw Q hQ,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)]

/-! ### The order of the number of distinct derivations -/

variable [DecidableEq V]

section Critical

variable (hQ : G.IsProperLaw Q) (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
  (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
  (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
    C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')

include hrad hnc

/-- **The number of distinct derivations at a critical law.** Let `Q` be a proper finishing law of
spectral radius one in which no critical class reaches another, and `R` a rule that reaches a
critical class. There are `a, b > 0` such that from some `N` on the number of distinct derivations
among `N` independent draws from `R` lies between `a N / √(ln N)` and `b N / √(ln N)`: in mean, and
almost surely along one infinite sequence of draws. -/
theorem exists_distinctCount_between_div_sqrt_log {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ᶠ N : ℕ in atTop,
        a * (N / √(Real.log N)) ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure) ∧
        ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ b * (N / √(Real.log N))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, a * (N / √(Real.log N)) ≤ distinctCountUpto N ω ∧
          distinctCountUpto N ω ≤ b * (N / √(Real.log N)) := by
  obtain ⟨u, v, ut, vt, h⟩ := exists_perronPairs_and_entranceVectors hQ hfin hrad hnc
  have huv := fun C hC => (h C hC).1
  have hut := fun C hC => (h C hC).2.1
  have hvt := fun C hC => (h C hC).2.2
  have ht := tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hnc huv hut hvt R
  have hc := div_pos ((sizeAmplitude_offspringSystem_pos_iff hQ hfin hrad hnc huv hut hvt R).2 hR)
    (Real.sqrt_pos.2 Real.pi_pos)
  set P := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure
  set c := sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi
  simp only [Real.sqrt_eq_rpow (Nat.cast _)] at ht
  obtain ⟨B, η, hB, hη, hη1, hup⟩ := exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos hQ
    fun R => exists_prob_pos_of_mass_ne_zero hQ (by rw [hfin R]; exact one_ne_zero)
  obtain ⟨δ, hδ, hδ1, hδlo⟩ := exists_pow_nodeCount_le_prob hQ.1
  obtain ⟨q, hq, hq1, hlo⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (τ : G.Derivation R), τ.prob Q ≠ 0 →
      q ^ DerivationLaw.nodeCount τ ≤ τ.prob Q :=
    ⟨δ / 2, half_pos hδ, by linarith, fun τ hτ =>
      (pow_le_pow_left₀ (half_pos hδ).le (half_le_self hδ.le) _).trans (hδlo τ hτ)⟩
  have hat : ∀ τ, atomMass P τ = τ.prob Q := fun τ =>
    atomMass_derivPMFOfConsistent hQ hfin τ
  have hl : 0 < c * (-Real.log η) ^ (1 / 2 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hη hη1)) _)
  have hk : 0 < c * (-Real.log q) ^ (1 / 2 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hq hq1)) _)
  obtain ⟨h1, h2⟩ := eventually_le_distinctCount_of_tail ht hB hη hη1
    (fun τ => by rw [hat]; exact hup R τ) (half_lt_self hl)
  obtain ⟨h3, h4⟩ := eventually_distinctCount_le_of_tail ht hq hq1
    (fun τ => by rw [hat]; exact hlo τ) (lt_add_one _)
  simp only [← Real.sqrt_eq_rpow] at h1 h2 h3 h4 hl hk
  refine ⟨_, _, half_pos hl, by positivity, h1.and h3, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  exact h5.and h6

/-- **The number of distinct images at a critical law.** Let `Q` be a proper finishing law of
spectral radius one in which no critical class reaches another, and `R` a rule that reaches a
critical class. There are `a, b > 0` such that for every map `φ` of the derivations from `R`: from
some `N` on the number of distinct images of `N` independent draws is at most `b N / √(ln N)`, in
mean and almost surely; and, when at most `K` derivations of positive probability share an image, it
is at least `(a / K) N / √(ln N)`, in mean and almost surely. -/
theorem exists_distinctCount_comp_between_div_sqrt_log {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {Y : Type*} (φ : G.Derivation R → Y),
      ((∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ b * (N / √(Real.log N))) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
          ∀ᶠ N : ℕ in atTop, distinctCountUpto N (φ ∘ ω) ≤ b * (N / √(Real.log N))) ∧
      ∀ K : ℕ, BoundedFibers φ
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure K →
        (∀ᶠ N : ℕ in atTop, a / K * (N / √(Real.log N)) ≤
          ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
          ∀ᶠ N : ℕ in atTop, a / K * (N / √(Real.log N)) ≤ distinctCountUpto N (φ ∘ ω) := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ :=
    exists_distinctCount_between_div_sqrt_log hQ hfin hrad hnc hR
  refine ⟨a, b, ha, hb, fun {Y} φ => ⟨⟨?_, ?_⟩, fun K hK => ?_⟩⟩
  · filter_upwards [h1] with N hN
    exact (integral_distinctCount_comp_le φ N).trans hN.2
  · filter_upwards [h2] with ω hω
    filter_upwards [hω] with N hN
    exact (distinctCountUpto_comp_le φ N ω).trans hN.2
  · obtain ⟨h3, h4⟩ := hK.distinctCount_le_mul_distinctCount_comp
    have hstep : ∀ {x y z : ℝ}, 0 ≤ z → a * x ≤ y → y ≤ K * z → a / K * x ≤ z :=
      fun {x y z} hz h5 h6 => by
        rcases Nat.eq_zero_or_pos K with rfl | hKpos
        · simpa using hz
        · have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
          rw [div_mul_eq_mul_div, div_le_iff₀ hK', mul_comm z]
          exact h5.trans h6
    constructor
    · filter_upwards [h1] with N hN
      exact hstep (integral_nonneg fun ω => Nat.cast_nonneg _) hN.1 (h3 N)
    · filter_upwards [h2, h4] with ω hω h5
      filter_upwards [hω] with N hN
      exact hstep (distinctCountUpto_nonneg N _) hN.1 (h5 N)

end Critical

end PricedGrammars.Skeleton
