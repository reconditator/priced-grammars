/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.LimitZeroProbability
public import PricedGrammars.Witness.ReducibleGrowthWitness
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.RestartAtGeneration
import PricedGrammars.DerivationLaw.BranchingProcess.SupercriticalGrowth
import PricedGrammars.DerivationLaw.Growth.LimitZeroSetOneRate
import PricedGrammars.DerivationLaw.Growth.LimitsByFirstProduction
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# A witness: a run that survives and whose Perron projection does not grow

On the skeleton `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` at `(1/2, 1/2)` on `s`,
`(3/5, 2/5)` on `A` and `(4/5, 1/5)` on `B` the mean matrix has radius `8/5`, with the right vector
`v = (5/16, 0, 1)`. Let `W` be the almost sure limit of `⟨Z_n, v⟩ / (8/5) ^ n` from one `s`. A run
that starts with `s → ⟨A⟩` holds only `A` from then on, and `v` is zero at `A`: its `W` is zero,
also when the run never dies.

## Main results

* `limit_eq_zero_of_first_eq` — almost surely `W = 0` on the runs that start with `s → ⟨A⟩`.
* `measure_first_eq_and_survives_pos` — with positive probability a run starts in this way and never
  dies.
* `limitZeroProb_eq_and_extinctionVector_eq` — from `s` the limit vanishes with probability `5/8`,
  and the law finishes with probability `11/24`.

## Modeling decisions

* The skeleton is `ReducibleGrowthWitness.twoBranch` and the law
  `ReducibleGrowthWitness.twoBranchLaw` at `4/5`: rule `0` is `s`, `1` is `A`, `2` is `B`. `W` is
  the `Filtration.limitProcess` of the quotients, as there.
* A run that starts with `s → ⟨A⟩` is one whose first generation is one `A`. A run survives when no
  generation is empty.

## Scope

* One hand-built skeleton with one law; nothing here is a result about every grammar.

## Tags

branching process, growth rate, survival, witness
-/

@[expose] public section

open Matrix Filter MonotonePolySystem PricedGrammars.Skeleton MeasureTheory MultitypeGaltonWatson
  PricedGrammars.ReducibleGrowthWitness
open scoped Topology ProbabilityTheory

namespace PricedGrammars.GrowthZeroSetWitness

/-- The law of the witness is a proper law. -/
theorem isProperLaw : twoBranch.IsProperLaw (twoBranchLaw (4 / 5)) :=
  isProperLaw_twoBranchLaw (by norm_num) (by norm_num)

/-- The offspring laws of the witness. -/
noncomputable abbrev offspring : Fin 3 → Measure (Fin 3 → ℕ) :=
  (twoBranch.offspringSystem (twoBranchLaw (4 / 5)) isProperLaw.1).offspringMeasure

/-- They are probability measures. -/
instance isProbabilityMeasure_offspring (R : Fin 3) : IsProbabilityMeasure (offspring R) :=
  MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
    (isProbabilistic_offspringSystem isProperLaw) R

/-- **Almost surely, a run that starts with `s → ⟨A⟩` has `W = 0`**, `W` the almost sure limit of
`⟨Z_n, v⟩ / (8/5) ^ n`, `v = (5/16, 0, 1)`. -/
theorem limit_eq_zero_of_first_eq :
    let v : Fin 3 → ℝ := ![5 / 16, 0, 1]
    let Wn : ℕ → (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single 0 1 : Fin 3 → ℕ) n ω S : ℝ)) ⬝ᵥ v / (8 / 5) ^ n
    ∀ᵐ ω ∂offspringArrayLaw offspring,
      Tendsto (fun n => Wn n ω) atTop
        (𝓝 ((filtration (V := Fin 3)).limitProcess Wn (offspringArrayLaw offspring) ω)) ∧
      (generationVector (Pi.single 0 1) 1 ω = Pi.single 1 1 →
        (filtration (V := Fin 3)).limitProcess Wn (offspringArrayLaw offspring) ω = 0) := by
  intro v Wn
  have hm : (twoBranch.offspringSystem (twoBranchLaw (4 / 5))
      isProperLaw.1).meanMatrix = twoBranch.meanMatrix (twoBranchLaw (4 / 5)) :=
    meanMatrix_offspringSystem _ isProperLaw.1
  have h1 := (ae_tendsto_dotProduct_div_offspringSystem _ isProperLaw (8 / 5)
    (by norm_num) v (fun S => by
      rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [v, Matrix.cons_val_two])
    (limit_zero_beyond_finishing isProperLaw).2.1 0).2
  have h2 := ae_pow_pos_of_first_eq_single (twoBranch.offspringSystem (twoBranchLaw (4 / 5))
    isProperLaw.1) (Pi.single 0 1)
  filter_upwards [h1, h2] with ω h1 h2
  refine ⟨h1, fun hA => tendsto_nhds_unique h1 ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hz : ∀ S, S ≠ 1 → generationVector (Pi.single 0 1 : Fin 3 → ℕ) n ω S = 0 := fun S hS => by
    by_contra hne
    have h3 := h2 1 hA (n - 1) S (by rwa [Nat.add_sub_cancel' hn])
    rw [hm, pow_apply_eq_zero_of_row (fun T hT => ?_) _ hS] at h3
    · exact lt_irrefl 0 h3
    · rw [meanMatrix_twoBranchLaw]
      rcases Fin.fin3_cases T with rfl | rfl | rfl
      · rfl
      · exact absurd rfl hT
      · rfl
  have h0 : (fun S => (generationVector (Pi.single 0 1 : Fin 3 → ℕ) n ω S : ℝ)) ⬝ᵥ v = 0 := by
    rw [dotProduct, Fin.sum_univ_three, hz 0 (by decide), hz 2 (by decide)]
    simp [v]
  rw [h0, zero_div]

/-- **With positive probability a run starts with `s → ⟨A⟩` and never dies.** -/
theorem measure_first_eq_and_survives_pos : 0 < offspringArrayLaw offspring
    {ω | generationVector (Pi.single 0 1) 1 ω = Pi.single 1 1 ∧
      ∀ n, generationVector (Pi.single 0 1) n ω ≠ 0} := by
  refine measure_first_eq_single_and_survives_pos _ isProperLaw (R₀ := 0) (c := 1)
    (0 : Fin 2) (by norm_num [twoBranchLaw]) (by decide) ?_
  have hmean := (twoBranch.offspringSystem (twoBranchLaw (4 / 5))
    isProperLaw.1).hasMeanMatrix_offspringMeasure
  refine extinctionVector_lt_one_of_lt_mulVec hmean (v := ![1 / 2, 1, 1]) (fun i => ?_)
    (fun i => ?_) 1
  · fin_cases i <;> norm_num
  · rw [meanMatrix_offspringSystem _ isProperLaw.1, meanMatrix_twoBranchLaw]
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open ReducibleGrowthWitness Skeleton in
/-- **The exact probability of a zero limit on the witness**: the limit vanishes from `s` with
probability `5/8`, while the law finishes from `s` with probability `11/24`. Here the
skeleton is `twoBranch` with the law `twoBranchLaw (4 / 5)`, taken proper, and the limit is that of
`⟨Z_n, v⟩ / (8/5) ^ n`, `Z_n` the counts of generation `n` and `v = (5/16, 0, 1)`. -/
theorem limitZeroProb_eq_and_extinctionVector_eq
    (hQ : twoBranch.IsProperLaw (twoBranchLaw (4 / 5))) :
    limitZeroProb (twoBranch.offspringSystem (twoBranchLaw (4 / 5)) hQ.1) ![5 / 16, 0, 1] (8 / 5) 0
      = 5 / 8 ∧ twoBranch.extinctionVector (twoBranchLaw (4 / 5)) 0 = 11 / 24 := by
  classical
  have h := limit_zero_beyond_finishing hQ
  refine ⟨?_, h.2.2.1⟩
  set F := twoBranch.offspringSystem (twoBranchLaw (4 / 5)) hQ.1 with hFd
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  have hvm : F.meanMatrix *ᵥ ![5 / 16, 0, 1] = (8 / 5 : ℝ) • ![5 / 16, 0, 1] := h.2.1
  have hv : (0 : Fin 3 → ℝ) ≤ ![5 / 16, 0, 1] := fun S => by
    rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  have hz := limitZeroProb_eq_extendOne (F := F) (by norm_num) hv hvm
  have hfix := evalReal_limitZeroProb (F := F) (by norm_num) hv hvm
  set ψ := limitZeroProb F ![5 / 16, 0, 1] (8 / 5)
  have h1 : ψ 1 = 1 := by
    rw [hz.1, DepthTail.extendOne_notMem]
    simp [Function.posSupport]
  have h2 : ψ 2 < 1 := hz.2 2 (by norm_num [Matrix.cons_val_two])
  rw [hFd, ← generatingMap_eq_evalReal_offspringSystem, generatingMap_twoBranchLaw] at hfix
  have e0 := congrFun hfix 0
  have e2 := congrFun hfix 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e0 e2
  have : ψ 2 = 1 / 4 := by
    have : (ψ 2 - 1) * (ψ 2 - 1 / 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [← e0, h1, this]; norm_num

end

end PricedGrammars.GrowthZeroSetWitness
