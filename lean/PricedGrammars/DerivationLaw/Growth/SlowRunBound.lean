/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.OwnRate
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.RestartAtGeneration
import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
import PricedGrammars.DerivationLaw.Growth.OwnOrder

/-!
# The bound of a run on rules of own rate at most one

`Q` is a proper law on a grammar with mean matrix `M`. A run may lose every rule of own rate above
one. The rules left have own rate at most one, and a power of the generation bounds the counts: when
the critical heights of these rules at the rate one are at most `j + 1`, the counts of generation
`n` are at most `C (n + 1) ^ (j + 2)`, for a number `C` that depends on the run.

## Main results

* `MultitypeGaltonWatson.ae_exists_le_pow_of_ownRate_le_one` — the bound from a start on such rules.
* `ae_exists_le_pow_of_ownRate_le_one` — the bound for every run of a grammar that comes to such
  rules.

## Modeling decisions

* The bound holds in every generation, those before the loss included; `C` takes them up.

## Scope

* An upper bound. The exponent `j + 2` is what the sum of the means gives; it is not claimed to be
  the least.

## Tags

branching process, critical class, polynomial growth
-/

@[expose] public section

open Matrix Filter MeasureTheory PricedGrammars.DepthTail MultitypeGaltonWatson

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A power bounds the run from a start on rules of own rate at most one** (system form), when
these rules have critical height at most `j + 1` at the rate one. Here the system is probabilistic.
-/
theorem ae_exists_le_pow_of_ownRate_le_one {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {j : ℕ}
    (hj : ∀ R, ownRate F.meanMatrix R ≤ 1 → ruleHeight F.meanMatrix R ≤ j + 1) (z : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1) →
      ∀ S, ∃ C : ℝ, ∀ n, (generationVector z n ω S : ℝ) ≤ C * ((n : ℝ) + 1) ^ (j + 2) := by
  classical
  by_cases hz1 : ∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1
  swap
  · exact Eventually.of_forall fun ω h => absurd h hz1
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ R, R ∈ U ↔ ownRate F.meanMatrix R ≤ 1 :=
    ⟨{R | ownRate F.meanMatrix R ≤ 1}, fun _ => Iff.rfl⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ownRate_le hMnn ((hU R).1 hR) (mt (hU S).2 hS)
  have hconv := isReachConvex_of_closed hMnn hcl
  have hBnn := Matrix.blockOn_nonneg hMnn U
  have hrad : (F.meanMatrix.blockOn U).realRadius ≤ 1 :=
    realRadius_blockOn_le_of_ownRate_le hMnn zero_le_one hcl fun R hR => (hU R).1 hR
  obtain ⟨H, hH, -, hper⟩ := exists_isPeriodMultiple hBnn
  have hOL := hper.hasPowerLimitsMod hBnn ((Matrix.realRadius_le_one_iff _).1 hrad) hH
  obtain ⟨K, hK, hb⟩ := exists_pow_apply_le_powScale hBnn hOL hH j
  -- the means, from a start on `U`
  have hmean : ∀ S n, ∫ ω, (generationVector z n ω S : ℝ) ∂offspringArrayLaw F.offspringMeasure ≤
      (∑ R, (z R : ℝ) * K) * Real.powScale j n := fun S n => by
    rw [integral_generationVector F.hasMeanMatrix_offspringMeasure, Matrix.vecMul, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases hR : z R = 0
    · rw [hR, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    · have hRU := (hU R).2 (hz1 R hR)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hS : S ∈ U
      · rw [← IsReachConvex.pow_blockOn_apply hMnn hconv n hRU hS]
        exact hb R (by
          rw [ruleHeight_blockOn_of_closed hMnn hcl hRU]; exact hj R (hz1 R hR)) S n
      · have h0 : (F.meanMatrix ^ n) R S = 0 := by
          by_contra hne
          rcases eq_or_reachable_of_pow_pos
            (lt_of_le_of_ne (Matrix.pow_apply_nonneg hMnn n R S) (Ne.symm hne)) with h | h
          · exact hS (h ▸ hRU)
          · exact hS (mem_of_reachable_of_closed hMnn hcl hRU h)
        rw [h0]
        exact mul_nonneg hK (Real.powScale_pos j n).le
  filter_upwards [ae_all_iff.2 fun S => ae_exists_le_pow_of_integral_le
    F.hasMeanMatrix_offspringMeasure z S (hmean S)] with ω hω _ using hω

end MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A power bounds every run that comes to rules of own rate at most one.** `Q` is a proper law on
the skeleton `G` with mean matrix `M`, and `j` a number such that every rule of own rate at most one
has critical height at most `j + 1` at the rate one; nothing else. Almost surely, if from some
generation on every rule present has own rate at most one, then for some `C` the counts of every
generation `n` are at most `C (n + 1) ^ (j + 2)`. -/
theorem ae_exists_le_pow_of_ownRate_le_one {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {j : ℕ}
    (hj : ∀ R, ownRate (G.meanMatrix Q) R ≤ 1 → ruleHeight (G.meanMatrix Q) R ≤ j + 1)
    (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure,
      (∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 → ownRate (G.meanMatrix Q) S ≤ 1) →
      ∃ C : ℝ, ∀ n S, (generationVector z₀ n ω S : ℝ) ≤ C * ((n : ℝ) + 1) ^ (j + 2) := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have h := ae_forall_generationVector_dropRows (fun z =>
    MultitypeGaltonWatson.ae_exists_le_pow_of_ownRate_le_one (F := G.offspringSystem Q hQ.1)
    (by rw [hm]; exact hj) z) z₀
  rw [hm] at h
  filter_upwards [h] with ω hω hev
  obtain ⟨N, hN⟩ := hev.exists
  choose C hC using hω N hN
  -- the generations before `N` are finitely many
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ S, |C S| + ∑ n ∈ Finset.range N, ∑ S,
      (generationVector z₀ n ω S : ℝ) := ⟨_, rfl⟩
  have h1 : 0 ≤ ∑ S, |C S| := Finset.sum_nonneg fun S _ => abs_nonneg _
  have h2 : 0 ≤ ∑ n ∈ Finset.range N, ∑ S, (generationVector z₀ n ω S : ℝ) :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
  refine ⟨D, fun n S => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rcases lt_or_ge n N with hn | hn
  · have h3 : (generationVector z₀ n ω S : ℝ) ≤ D := by
      have h4 := Finset.single_le_sum (f := fun S => (generationVector z₀ n ω S : ℝ))
        (fun S _ => Nat.cast_nonneg _) (Finset.mem_univ S)
      have h5 := Finset.single_le_sum
        (f := fun n => ∑ S, (generationVector z₀ n ω S : ℝ))
        (fun n _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _) (Finset.mem_range.2 hn)
      linarith
    exact h3.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans h3) (one_le_pow₀ hn1))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [generationVector_dropRows]
    have h3 : C S ≤ D := by
      have h4 := Finset.single_le_sum (f := fun S => |C S|) (fun S _ => abs_nonneg _)
        (Finset.mem_univ S)
      linarith [le_abs_self (C S)]
    refine (hC S m).trans (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      (by linarith))
    rw [Nat.cast_add]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end PricedGrammars.Skeleton
