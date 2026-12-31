/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Skeleton.ProductiveDepth
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.SupercriticalGrowth
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# Supercritical growth at a reducible law: extra fixed points and a vanishing limit

On the skeleton `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` (rule `0` is `s`, `1` is `A`,
`2` is `B`), the law read at `(1/2, 1/2)` on `s`, `(3/5, 2/5)` on `A` and `(b, 1 − b)` on `B` has
mean matrix `[[0, 1/2, 1/2], [0, 6/5, 0], [0, 0, 2b]]`. No rule reaches `s`, so the mean matrix is
not irreducible. Two values of `b` locate where the growth statement for supercritical laws stops.

* At `b = 3/5` the two components `{A}` and `{B}` are supercritical with the same mean `6/5`. The
  spectral radius is `6/5` with the strictly positive right vector `(5/6, 1, 1)`, and the generating
  map has a fixed point in the unit cube, `(5/6, 1, 2/3)` by its formula
  (`ReducibleGrowthWitness.generatingMap_twoBranchLaw`), which is neither the finishing
  probabilities nor `𝟙`: the fixed points in the cube are not only the finishing probabilities and
  `𝟙`.
* At `b = 4/5` the component `{B}` (mean `8/5`) outgrows `{A}` (mean `6/5`). The spectral radius is
  `8/5` with the nonnegative right vector `v = (5/16, 0, 1)`, which vanishes at `A`. A derivation
  from `s` finishes with probability `11/24`, yet the almost-sure limit `W` of
  `⟨Z_n, v⟩ / (8/5)^n` from one `s` is zero with probability at least `1/2`: the event that the
  root chooses `⟨A⟩`, of probability `1/2`, lies in `{W = 0}` up to a null set.

## Main definitions

* `ReducibleGrowthWitness.twoBranch` — the skeleton `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
  `B → ⟨B⟩⟨B⟩ | b`.
* `ReducibleGrowthWitness.twoBranchLaw` — the law `(1/2, 1/2)`, `(3/5, 2/5)`, `(b, 1 − b)` on it.

## Main results

* `ReducibleGrowthWitness.not_isIrreducible_twoBranchLaw` — the mean matrix is not irreducible, at
  every `b`.
* `ReducibleGrowthWitness.extra_fixedPoint` — at `b = 3/5` and a proper law: `ρ = 6/5`,
  `M_Q (5/6, 1, 1) = (6/5)(5/6, 1, 1)`, the mean matrix is not irreducible, and a fixed point of
  the generating map in the unit cube differs from the finishing probabilities and from `𝟙`.
* `ReducibleGrowthWitness.limit_zero_beyond_finishing` — at `b = 4/5` and a proper law: `ρ = 8/5`,
  `M_Q v = (8/5) v` at `v = (5/16, 0, 1)`, the finishing probability from `s` is `11/24`,
  and `P(W = 0) ≥ 1/2`, so `P(W = 0)` is not the finishing probability from `s`.

## Modeling decisions

* The laws here are laws that are read on the skeleton; both are supercritical, and nothing here
  installs them. `b` is the probability that `B` branches.
* The branching process is the one of `Skeleton.ae_tendsto_dotProduct_div_offspringSystem`: the
  offspring array law `MultitypeGaltonWatson.offspringArrayLaw` of the offspring laws of
  `Skeleton.offspringSystem`, the `n`-th generation from one `s`, and `W` the
  `Filtration.limitProcess` of `⟨Z_n, v⟩ / ρ^n`, which that theorem identifies as the almost-sure
  limit.
* The finishing probabilities are `Skeleton.extinctionVector`. At `b = 3/5` the one from `A` is
  bounded above through `Skeleton.extinctionVector_le_of_generatingMap_le` by the vector
  `(2/3, 2/3, 2/3)`, fixed by the generating map. At `b = 4/5` they are bounded above in the same
  way by the fixed point `(11/24, 2/3, 1/4)`, and the fixed-point equations at `A` and `B`, of roots
  `2/3`, `1` and `1/4`, `1`, make them equal to it.
* The event `{the root chooses ⟨A⟩}` is the event that the offspring vector of the one individual
  at depth `0` has no `B`; its probability `1/2` is read from the offspring law of `s`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

This module is a witness: one hand-built skeleton with two laws read on it; nothing here is a
result about every grammar. It bounds
`Skeleton.limitProcess_dotProduct_div_offspringSystem_pos_ae_eq_survival`, whose hypotheses are: a
proper law, irreducibility of `M_Q`, `ρ > 1`, and a strictly positive `v` with `M_Q v = ρ v`; its
conclusions are that the fixed points of the generating map in the unit cube are exactly the
finishing probabilities and `𝟙`, and that `P_R(W = 0)` is the finishing probability from `R`.
* At `b = 3/5` (`extra_fixedPoint`): the law is proper (`isProperLaw_twoBranchLaw`), and
  `ρ = 6/5 > 1` and a strictly positive right vector hold; only irreducibility fails, and the first
  conclusion fails. The skeleton is moreover productive (`productive_twoBranch`) and the law
  strictly positive (`isPositiveLaw_twoBranchLaw`), so neither restores it.
* At `b = 4/5` (`limit_zero_beyond_finishing`): the law is proper and `ρ = 8/5 > 1`; irreducibility
  fails and the right vector `v` is nonnegative with `v_A = 0`, not strictly positive, so this
  refutes the second conclusion with both hypotheses dropped. The exact value of `P(W = 0)` is not
  computed; only the bound `1/2` is proved.

## Tags

witness, supercritical branching, reducible mean matrix, martingale limit, finishing probability
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped Matrix

namespace PricedGrammars.ReducibleGrowthWitness

open Skeleton MultitypeGaltonWatson

/-- **The skeleton** `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 3` (`s = 0`,
`A = 1`, `B = 2`): at `s` production `0` is `⟨A⟩` and `1` is `⟨B⟩`; at `A` and `B` production `0`
is the binary stay and `1` the exit. -/
def twoBranch : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else if R = 0 ∧ p.val = 1 ∧ S = 2 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 1 then 2 else if R = 2 ∧ p.val = 0 ∧ S = 2 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law read on `twoBranch`: `(1/2, 1/2)` at `s`, `(3/5, 2/5)` at `A`, and `(b, 1 − b)` at
`B`, where `b` is the probability that `B` branches. -/
def twoBranchLaw (b : ℝ) : twoBranch.ProdFun := fun R p =>
  if R = 0 then 1 / 2 else if R = 1 then (if p.val = 0 then 3 / 5 else 2 / 5)
  else (if p.val = 0 then b else 1 - b)

/-- The mean matrix of the law `twoBranchLaw` on the skeleton `twoBranch`: `s` moves to `A` and to
`B` with mean `1/2` each, `A` stays with mean `6/5`, `B` stays with mean `2b`. -/
theorem meanMatrix_twoBranchLaw (b : ℝ) :
    twoBranch.meanMatrix (twoBranchLaw b) = !![0, 1 / 2, 1 / 2; 0, 6 / 5, 0; 0, 0, 2 * b] := by
  ext R S
  rw [meanMatrix_apply]
  refine (Fin.sum_univ_two _).trans ?_
  rcases Fin.fin3_cases R with rfl | rfl | rfl <;> rcases Fin.fin3_cases S with rfl | rfl | rfl <;>
    simp [twoBranch, twoBranchLaw] <;> linarith

/-- The entries of the mean matrix of the law `twoBranchLaw` on the skeleton `twoBranch` are
nonnegative when `0 ≤ b`. -/
theorem meanMatrix_twoBranchLaw_nonneg {b : ℝ} (hb : 0 ≤ b) (i j : Fin 3) :
    0 ≤ twoBranch.meanMatrix (twoBranchLaw b) i j := by
  rw [meanMatrix_twoBranchLaw]
  rcases Fin.fin3_cases i with rfl | rfl | rfl <;> rcases Fin.fin3_cases j with rfl | rfl | rfl <;>
    norm_num [Matrix.cons_val_two, hb]

/-- Every rule of the skeleton `twoBranch` is productive. -/
theorem productive_twoBranch : twoBranch.Productive := by
  have hA : twoBranch.IsProductive 1 :=
    IsProductive.step (G := twoBranch) (R := 1) ⟨1, by decide⟩ fun S hS => by simp [twoBranch] at hS
  have hB : twoBranch.IsProductive 2 :=
    IsProductive.step (G := twoBranch) (R := 2) ⟨1, by decide⟩ fun S hS => by simp [twoBranch] at hS
  intro R
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · refine IsProductive.step (G := twoBranch) (R := 0) ⟨0, by decide⟩ fun S hS => ?_
    rcases Fin.fin3_cases S with rfl | rfl | rfl
    · simp [twoBranch] at hS
    · exact hA
    · simp [twoBranch] at hS
  · exact hA
  · exact hB

/-- The law `twoBranchLaw` on the skeleton `twoBranch` is proper for `0 ≤ b ≤ 1`. -/
theorem isProperLaw_twoBranchLaw {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    twoBranch.IsProperLaw (twoBranchLaw b) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold twoBranchLaw
    split
    · norm_num
    · split <;> split <;> linarith
  · refine (Fin.sum_univ_two _).trans ?_
    rcases Fin.fin3_cases R with rfl | rfl | rfl <;> simp [twoBranchLaw] <;> norm_num

/-- The law `twoBranchLaw` on the skeleton `twoBranch` is strictly positive for `0 < b < 1`. -/
theorem isPositiveLaw_twoBranchLaw {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    twoBranch.IsPositiveLaw (twoBranchLaw b) := fun R p => by
  unfold twoBranchLaw
  split
  · norm_num
  · split <;> split <;> linarith

/-- The generating map of the law `twoBranchLaw` on the skeleton `twoBranch`:
`𝔉(x) = (x_A/2 + x_B/2, (3/5) x_A² + 2/5, b x_B² + 1 − b)`. -/
theorem generatingMap_twoBranchLaw (b : ℝ) (x : Fin 3 → ℝ) :
    twoBranch.generatingMap (twoBranchLaw b) x =
      ![1 / 2 * x 1 + 1 / 2 * x 2, 3 / 5 * x 1 ^ 2 + 2 / 5, b * x 2 ^ 2 + (1 - b)] := by
  ext R
  rw [generatingMap]
  refine (Fin.sum_univ_two _).trans ?_
  rcases Fin.fin3_cases R with rfl | rfl | rfl <;>
    simp [twoBranch, twoBranchLaw]

/-- The mean matrix of the law `twoBranchLaw` on the skeleton `twoBranch` is not irreducible, at
every `b`: no rule reaches `s`. -/
theorem not_isIrreducible_twoBranchLaw (b : ℝ) :
    ¬ (twoBranch.meanMatrix (twoBranchLaw b)).IsIrreducible := by
  intro h
  have hpow : ∀ k : ℕ, (twoBranch.meanMatrix (twoBranchLaw b) ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k _ =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, meanMatrix_twoBranchLaw]
      simp
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).1 h 1 0
  rw [hpow k] at hk
  exact lt_irrefl 0 hk

/-- For `0 ≤ b ≤ 1` the finishing probabilities of the law `twoBranchLaw` on the skeleton
`twoBranch` lie below every nonnegative `y` with `𝔉(y) ≤ y`, `𝔉` its generating map. -/
theorem extinctionVector_twoBranchLaw_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {y : Fin 3 → ℝ}
    (hy0 : ∀ S, 0 ≤ y S) (hy : twoBranch.generatingMap (twoBranchLaw b) y ≤ y) (R : Fin 3) :
    twoBranch.extinctionVector (twoBranchLaw b) R ≤ y R :=
  extinctionVector_le_of_generatingMap_le (isProperLaw_twoBranchLaw hb0 hb1).1 hy0 hy R

/-- **A third fixed point at equal radii.** At `b = 3/5`, under the law `twoBranchLaw` on the
skeleton `twoBranch`, both `A` and `B` branch with mean `6/5`: the spectral radius is `6/5` with the
strictly positive right vector `(5/6, 1, 1)`, the mean matrix is not irreducible, and the generating
map has a fixed point in the unit cube, `(5/6, 1, 2/3)` by its formula
(`ReducibleGrowthWitness.generatingMap_twoBranchLaw`), that is neither the finishing probabilities
nor `𝟙`. -/
theorem extra_fixedPoint (hQ : twoBranch.IsProperLaw (twoBranchLaw (3 / 5))) :
    (twoBranch.meanMatrix (twoBranchLaw (3 / 5))).realRadius = 6 / 5 ∧
    twoBranch.meanMatrix (twoBranchLaw (3 / 5)) *ᵥ ![5 / 6, 1, 1] = (6 / 5 : ℝ) • ![5 / 6, 1, 1] ∧
    ¬ (twoBranch.meanMatrix (twoBranchLaw (3 / 5))).IsIrreducible ∧
    ∃ s ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      (twoBranch.offspringSystem (twoBranchLaw (3 / 5)) hQ.1).evalReal s = s ∧
      s ≠ twoBranch.extinctionVector (twoBranchLaw (3 / 5)) ∧ s ≠ 1 := by
  have hMv : twoBranch.meanMatrix (twoBranchLaw (3 / 5)) *ᵥ ![5 / 6, 1, 1] =
      (6 / 5 : ℝ) • ![5 / 6, 1, 1] := by
    rw [meanMatrix_twoBranchLaw]
    ext i
    rcases Fin.fin3_cases i with rfl | rfl | rfl <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hnn := meanMatrix_twoBranchLaw_nonneg (b := 3 / 5) (by norm_num)
  have hρ : (twoBranch.meanMatrix (twoBranchLaw (3 / 5))).realRadius = 6 / 5 :=
    Matrix.realRadius_eq_of_mulVec_eq hnn (fun i => by
      rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]) (by norm_num)
      fun i => congrFun hMv i
  have hq : twoBranch.extinctionVector (twoBranchLaw (3 / 5)) 1 ≤ 2 / 3 :=
    extinctionVector_twoBranchLaw_le (y := fun _ => 2 / 3) (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun R => by
        rw [generatingMap_twoBranchLaw]
        rcases Fin.fin3_cases R with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]) 1
  refine ⟨hρ, hMv, not_isIrreducible_twoBranchLaw _, ![5 / 6, 1, 2 / 3], ⟨fun i => ?_, fun i => ?_⟩,
    ?_, fun h => ?_, fun h => ?_⟩
  · rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · rw [← generatingMap_eq_evalReal_offspringSystem, generatingMap_twoBranchLaw]
    ext i
    rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  · have h2 := congrFun h 2
    norm_num [Matrix.cons_val_two] at h2

/-- **The limit can vanish beyond the finishing probability.** At `b = 4/5`, under the law
`twoBranchLaw` on the skeleton `twoBranch`, the rule `A` branches with mean `6/5` and `B` with mean
`8/5`: the spectral radius is `8/5`, with the nonnegative right vector `v = (5/16, 0, 1)`. From `s`
the law finishes with probability `11/24`, while the limit `W` of `⟨Z_n, v⟩ / (8/5)^n` from
one `s`, with `Z_n` the `n`-th generation, vanishes with probability at least `1/2`: a derivation
whose root chooses `⟨A⟩` gives `W = 0`. -/
theorem limit_zero_beyond_finishing (hQ : twoBranch.IsProperLaw (twoBranchLaw (4 / 5))) :
    let Q := twoBranchLaw (4 / 5)
    let v : Fin 3 → ℝ := ![5 / 16, 0, 1]
    let P := offspringArrayLaw (twoBranch.offspringSystem Q hQ.1).offspringMeasure
    let Wn : ℕ → (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single 0 1 : Fin 3 → ℕ) n ω S : ℝ)) ⬝ᵥ v / (8 / 5) ^ n
    let W := (filtration (V := Fin 3)).limitProcess Wn P
    (twoBranch.meanMatrix Q).realRadius = 8 / 5 ∧ twoBranch.meanMatrix Q *ᵥ v = (8 / 5 : ℝ) • v ∧
    twoBranch.extinctionVector Q 0 = 11 / 24 ∧ 1 / 2 ≤ P.real {ω | W ω = 0} ∧
    P.real {ω | W ω = 0} ≠ twoBranch.extinctionVector Q 0 := by
  intro Q v P Wn W
  have hnn := meanMatrix_twoBranchLaw_nonneg (b := 4 / 5) (by norm_num)
  have hMv : twoBranch.meanMatrix Q *ᵥ v = (8 / 5 : ℝ) • v := by
    rw [meanMatrix_twoBranchLaw]
    ext i
    rcases Fin.fin3_cases i with rfl | rfl | rfl <;>
      norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hρ : (twoBranch.meanMatrix Q).realRadius = 8 / 5 := by
    refine le_antisymm (Matrix.realRadius_le_of_mulVec_le (v := fun _ => 1) hnn
      (fun _ => one_pos) (by norm_num) fun i => ?_) ?_
    · rw [meanMatrix_twoBranchLaw]
      rcases Fin.fin3_cases i with rfl | rfl | rfl <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
    · have h22 : twoBranch.meanMatrix Q 2 2 = 8 / 5 := by
        rw [meanMatrix_twoBranchLaw]
        norm_num [Matrix.cons_val_two]
      have h := Matrix.componentRadius_le_realRadius hnn {2}
      rwa [Matrix.componentRadius_singleton hnn, h22] at h
  have hq : twoBranch.extinctionVector Q 0 = 11 / 24 := by
    have hle := extinctionVector_twoBranchLaw_le (b := 4 / 5) (y := ![11 / 24, 2 / 3, 1 / 4])
      (by norm_num) (by norm_num)
      (fun S => by rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two])
      (fun R => by
        rw [generatingMap_twoBranchLaw]
        rcases Fin.fin3_cases R with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two])
    have hfix : twoBranch.generatingMap (twoBranchLaw (4 / 5)) (twoBranch.extinctionVector
        (twoBranchLaw (4 / 5))) = twoBranch.extinctionVector (twoBranchLaw (4 / 5)) :=
      funext fun R => (extinctionVector_eq_sum hQ R).symm
    rw [generatingMap_twoBranchLaw] at hfix
    have h0 := congrFun hfix 0
    have h1 := congrFun hfix 1
    have h2 := congrFun hfix 2
    have hle1 := hle 1
    have hle2 := hle 2
    norm_num [Matrix.cons_val_two] at h0 h1 h2 hle1 hle2
    have hA : twoBranch.extinctionVector (twoBranchLaw (4 / 5)) 1 = 2 / 3 := by nlinarith
    have hB : twoBranch.extinctionVector (twoBranchLaw (4 / 5)) 2 = 1 / 4 := by nlinarith
    change twoBranch.extinctionVector (twoBranchLaw (4 / 5)) 0 = _
    linarith
  have hW : 1 / 2 ≤ P.real {ω | W ω = 0} := by
    set F := twoBranch.offspringSystem Q hQ.1
    have hFp := F.isProbabilityMeasure_offspringMeasure
      (isProbabilistic_offspringSystem hQ)
    have hexp : ∀ R k, F.exponent R k 0 = 0 := fun R k => by
      change twoBranch.mult R k 0 = 0
      simp [twoBranch]
    have hexpA : ∀ k, F.exponent 1 k 2 = 0 := fun k => by
      change twoBranch.mult 1 k 2 = 0
      simp [twoBranch]
    have hmap : ∀ n R i, P.map (fun ω => ω n (R, i)) = F.offspringMeasure R :=
      fun n R i => map_offspring _ n R i
    have hmeas : ∀ n (R : Fin 3) i, Measurable fun ω : ℕ → Fin 3 × ℕ → Fin 3 → ℕ => ω n (R, i) :=
      fun n R i => (measurable_pi_apply (R, i)).comp (measurable_pi_apply n)
    have hae0 : ∀ᵐ ω ∂P, ∀ n (R : Fin 3) i, ω n (R, i) 0 = 0 := by
      simp only [ae_all_iff]
      intro n R i
      exact ae_of_ae_map (hmeas n R i).aemeasurable (by
        rw [hmap]
        exact F.ae_offspringMeasure_eq_zero R 0 (hexp R))
    have haeA : ∀ᵐ ω ∂P, ∀ n i, ω n (1, i) 2 = 0 := by
      simp only [ae_all_iff]
      intro n i
      exact ae_of_ae_map (hmeas n 1 i).aemeasurable (by
        rw [hmap]
        exact F.ae_offspringMeasure_eq_zero 1 2 hexpA)
    have hT := (ae_tendsto_dotProduct_div_offspringSystem Q hQ (8 / 5)
      (by norm_num) v (fun S => by
        rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [v, Matrix.cons_val_two])
      hMv 0).2
    have hZ1 : ∀ ω S, generationVector (Pi.single 0 1 : Fin 3 → ℕ) 1 ω S = ω 0 (0, 0) S := by
      intro ω S
      rw [generationVector_succ]
      simp [Fin.sum_univ_three]
    have hmono : ∀ᵐ ω ∂P, ω 0 (0, 0) 2 = 0 → W ω = 0 := by
      filter_upwards [hae0, haeA, hT] with ω h0 hA hTω hE
      have hZ : ∀ n, generationVector (Pi.single 0 1 : Fin 3 → ℕ) (n + 1) ω 0 = 0 ∧
          generationVector (Pi.single 0 1 : Fin 3 → ℕ) (n + 1) ω 2 = 0 := by
        intro n
        induction n with
        | zero => rw [hZ1, hZ1]; exact ⟨h0 0 0 0, hE⟩
        | succ n ih =>
          rw [generationVector_succ, generationVector_succ]
          constructor
          · simp [h0]
          · rw [Fin.sum_univ_three, ih.1, ih.2]
            simp [hA]
      have hWn : ∀ n, Wn (n + 1) ω = 0 := fun n => by
        simp [Wn, v, dotProduct, Fin.sum_univ_three, (hZ n).1, (hZ n).2]
      have h0' : Tendsto (fun n => Wn n ω) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).1 (by simp only [hWn]; exact tendsto_const_nhds)
      exact tendsto_nhds_unique hTω h0'
    have hE : P {ω | ω 0 (0, 0) 2 = 0} = ENNReal.ofReal (1 / 2) := by
      rw [show {ω : ℕ → Fin 3 × ℕ → Fin 3 → ℕ | ω 0 (0, 0) 2 = 0} =
          (fun ω => ω 0 (0, 0)) ⁻¹' {x | x 2 = 0} from rfl,
        ← Measure.map_apply (hmeas 0 0 0) (Set.to_countable _).measurableSet, hmap,
        MonotonePolySystem.offspringMeasure_apply_eq_sum]
      change ∑ k : Fin 2, ENNReal.ofReal (twoBranchLaw (4 / 5) 0 k) *
        {x : Fin 3 → ℕ | x 2 = 0}.indicator 1 (fun S => twoBranch.mult 0 k S) = _
      rw [Fin.sum_univ_two]
      simp [Set.indicator, twoBranch, twoBranchLaw]
    calc (1 / 2 : ℝ) = P.real {ω | ω 0 (0, 0) 2 = 0} := by
          rw [measureReal_def, hE, ENNReal.toReal_ofReal (by norm_num)]
      _ ≤ P.real {ω | W ω = 0} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono)
  exact ⟨hρ, hMv, hq, hW, fun h => by linarith⟩

end PricedGrammars.ReducibleGrowthWitness
