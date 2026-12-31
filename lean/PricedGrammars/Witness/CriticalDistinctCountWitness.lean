/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.Witness.LargestDerivationWitness
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Census.CriticalDistinctCount
import PricedGrammars.DerivationLaw.Census.CriticalLawPressure
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.CriticalYieldCount

/-!
# Witnesses for the number of distinct derivations and distinct words at a critical law

Two grammars, each read at one law of spectral radius one.

The first is `o → ⟨o⟩⟨o⟩ | a` at even odds. Every derivation of size `n` has probability `2^{-n}`,
so the number of distinct derivations among `N` draws, times `√(ln N) / N`, converges. Over a
one-token alphabet the number of distinct words is at most of order `N^{2/3}`, and no number bounds
the derivations of a word. So the lower bound for images needs its hypothesis that at most `K`
derivations share an image.

The second is `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | c` at `(1/2, 1/4, 1/4)` and `(1/2, 1/2)`, where
the critical class of `A` reaches the critical class of `C`. The number of distinct derivations
from `A` is of order `N / (ln N)^{1/4}`. So the order `N / √(ln N)` needs the hypothesis that no
critical class reaches another.

## Main results

* `PricedGrammars.CriticalDistinctCountWitness.tendsto_distinctCount_branchOrHalt` — the first
  grammar: `D_N √(ln N) / N → √(2 ln 2 / π)`, in mean and almost surely.
* `PricedGrammars.CriticalDistinctCountWitness.distinctCount_yield_branchOrHalt` — the first grammar
  over a one-token alphabet: at most `C N^{2/3}` distinct words, and no bound on the derivations of
  a word.
* `PricedGrammars.CriticalDistinctCountWitness.exists_distinctCount_between_criticalChain` — the
  second grammar: between `a N / (ln N)^{1/4}` and `b N / (ln N)^{1/4}`.

## Modeling decisions

* The first grammar and its law are `PricedGrammars.CriticalPair.branchOrHalt` and
  `PricedGrammars.CriticalPair.branchOrHaltLaw`; the second and its law are
  `PricedGrammars.CriticalChainWitness.criticalChain` and
  `PricedGrammars.CriticalChainWitness.criticalChainLaw`. The size tails of both are those of
  `PricedGrammars.Witness.LargestDerivationWitness`.
* The one-token alphabet is the token type `Unit`; every body assignment over it is allowed.

## Scope

Two hand-built grammars. The order of the number of distinct words of the first is bounded from
above only.

## Tags

witness, distinct count, critical class, ambiguity
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology
open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.CriticalDistinctCountWitness

open Skeleton CriticalPair CriticalChainWitness LargestDerivationWitness

/-! ### Two references or none, at even odds -/

/-- Every derivation of `o → ⟨o⟩⟨o⟩ | a` of size `n` has probability `2^{-n}` at even odds. -/
theorem prob_branchOrHalt {R : Unit} (τ : branchOrHalt.Derivation R) :
    τ.prob branchOrHaltLaw = (1 / 2 : ℝ) ^ DerivationLaw.nodeCount τ := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.prob_node, DerivationLaw.nodeCount_node, pow_add, pow_one,
      ← Finset.prod_pow_eq_pow_sum]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

/-- **The number of distinct derivations at even odds.** Among `N` independent derivations of
`o → ⟨o⟩⟨o⟩ | a` at even odds the number of distinct ones, times `√(ln N) / N`, tends to
`√(2 ln 2 / π)`: in mean, and almost surely. -/
theorem tendsto_distinctCount_branchOrHalt :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent
          (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
          mass_branchOrHaltLaw ()).toMeasure)) * (√(Real.log N) / N)) atTop
      (𝓝 √(2 * Real.log 2 / Real.pi)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
        (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
        mass_branchOrHaltLaw ()).toMeasure),
      Tendsto (fun N : ℕ => distinctCountUpto N ω * (√(Real.log N) / N)) atTop
        (𝓝 √(2 * Real.log 2 / Real.pi)) := by
  have ht := tendsto_sqrt_mul_measureReal_lt_nodeCount_branchOrHalt
  simp only [Real.sqrt_eq_rpow (Nat.cast _)] at ht
  have h := tendsto_distinctCount_mul_of_tail ht (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    fun τ _ => by rw [atomMass_derivPMFOfConsistent, prob_branchOrHalt]
  have hc : √(2 / Real.pi) * (-Real.log (1 / 2)) ^ (1 / 2 : ℝ) = √(2 * Real.log 2 / Real.pi) := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.log_inv, neg_neg, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [hc] at h
  simpa only [← Real.sqrt_eq_rpow] using h

/-- **Few words from many derivations.** Take `o → ⟨o⟩⟨o⟩ | a` at even odds and any body assignment
over a one-token alphabet. From some `N` on the number of distinct words among `N` independent
derivations is at most `C N^{2/3}` for a constant `C > 0`, in mean and almost surely; and for no `K`
do at most `K` derivations of positive probability share a word. -/
theorem distinctCount_yield_branchOrHalt (β : branchOrHalt.BodyAssignment Unit) :
    (∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
          (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
          mass_branchOrHaltLaw ()).toMeasure) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
          (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
          mass_branchOrHaltLaw ()).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (β.yield ∘ ω) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
    ∀ K : ℕ, ¬ BoundedFibers (β.yield (R := ())) (CriticalSize.derivPMFOfConsistent
      (branchOrHalt.rowsLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw)
      mass_branchOrHaltLaw ()).toMeasure K := by
  have hnc : ∀ C C', IsCriticalClass (branchOrHalt.meanMatrix branchOrHaltLaw) C →
      IsCriticalClass (branchOrHalt.meanMatrix branchOrHaltLaw) C' → C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C',
        ¬ Matrix.Reachable (branchOrHalt.meanMatrix branchOrHaltLaw) c c' := fun C C' h h' hne =>
    absurd ((eq_univ_of_isCriticalClass_branchOrHalt h).trans
      (eq_univ_of_isCriticalClass_branchOrHalt h').symm) hne
  have hup := β.exists_distinctCount_yield_le_rpow_of_unit isProperLaw_branchOrHaltLaw
    mass_branchOrHaltLaw spectralRadius_meanMatrix_branchOrHaltLaw hnc ()
  refine ⟨hup, fun K hK => ?_⟩
  obtain ⟨C, hC, h1, -⟩ := hup
  obtain ⟨a, b, ha, -, h⟩ := exists_distinctCount_comp_between_div_sqrt_log
    isProperLaw_branchOrHaltLaw mass_branchOrHaltLaw spectralRadius_meanMatrix_branchOrHaltLaw hnc
    (R := ()) ⟨Set.univ, isCriticalClass_univ_branchOrHalt, (), trivial, reachable_branchOrHalt _ _⟩
  have h2 := ((h (β.yield (R := ()))).2 K hK).1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK.pos
  have hlim := (tendsto_natCast_rpow_mul_log_rpow_div (by norm_num : (2 / 3 : ℝ) < 1)
    (1 / 2)).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨N, h3, h4, h5, h6⟩ := (h1.and (h2.and ((hlim.eventually
    (gt_mem_nhds (div_pos ha hKpos))).and (eventually_gt_atTop 1)))).exists
  have hN1 : (1 : ℝ) < N := by exact_mod_cast h6
  have hL : 0 < √(Real.log N) := Real.sqrt_pos.2 (Real.log_pos hN1)
  have h7 := h4.trans h3
  rw [← mul_div_assoc, div_le_iff₀ hL] at h7
  rw [← Real.sqrt_eq_rpow, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by linarith)] at h5
  linarith

/-! ### A critical class that reaches another -/

/-- **The order when one critical class reaches another.** Among `N` independent derivations from
`A` in `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | c` at `(1/2, 1/4, 1/4)` and `(1/2, 1/2)` the number of
distinct ones lies, from some `N` on, between `a N / (ln N)^{1/4}` and `b N / (ln N)^{1/4}` for
some `a, b > 0`: in mean, and almost surely. -/
theorem exists_distinctCount_between_criticalChain :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ᶠ N : ℕ in atTop,
        a * (N / Real.log N ^ (1 / 4 : ℝ)) ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
            (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
            mass_criticalChainLaw 0).toMeasure) ∧
        ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent
            (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
            mass_criticalChainLaw 0).toMeasure) ≤ b * (N / Real.log N ^ (1 / 4 : ℝ))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
          (criticalChain.rowsLaw criticalChainLaw isProperLaw_criticalChainLaw)
          mass_criticalChainLaw 0).toMeasure),
        ∀ᶠ N : ℕ in atTop, a * (N / Real.log N ^ (1 / 4 : ℝ)) ≤ distinctCountUpto N ω ∧
          distinctCountUpto N ω ≤ b * (N / Real.log N ^ (1 / 4 : ℝ)) := by
  have hQ := isProperLaw_criticalChainLaw
  obtain ⟨B, η, hB, hη, hη1, hup⟩ := exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos hQ
    fun R => exists_prob_pos_of_mass_ne_zero hQ (by
      rw [mass_criticalChainLaw R]; exact one_ne_zero)
  obtain ⟨δ, hδ, hδ1, hδlo⟩ := exists_pow_nodeCount_le_prob hQ.1
  obtain ⟨q, hq, hq1, hlo⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (τ : criticalChain.Derivation 0),
      τ.prob criticalChainLaw ≠ 0 → q ^ DerivationLaw.nodeCount τ ≤ τ.prob criticalChainLaw :=
    ⟨δ / 2, half_pos hδ, by linarith, fun τ hτ =>
      (pow_le_pow_left₀ (half_pos hδ).le (half_le_self hδ.le) _).trans (hδlo τ hτ)⟩
  have ht := tendsto_rpow_mul_measureReal_lt_nodeCount
  have hl := mul_pos tailConstant_pos
    (Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hη hη1)) (1 / 4 : ℝ))
  have hk := mul_pos tailConstant_pos
    (Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hq hq1)) (1 / 4 : ℝ))
  obtain ⟨h1, h2⟩ := eventually_le_distinctCount_of_tail ht hB hη hη1
    (fun τ => by rw [atomMass_derivPMFOfConsistent]; exact hup 0 τ) (half_lt_self hl)
  obtain ⟨h3, h4⟩ := eventually_distinctCount_le_of_tail ht hq hq1
    (fun τ => by rw [atomMass_derivPMFOfConsistent]; exact hlo τ) (lt_add_one _)
  refine ⟨_, _, half_pos hl, add_pos hk one_pos, h1.and h3, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  exact h5.and h6

end PricedGrammars.CriticalDistinctCountWitness
