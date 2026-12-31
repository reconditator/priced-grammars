/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic -- shake: keep (variable)
import PricedGrammars.Classical.NonnegMatrix.Perron -- shake: keep (example)
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process -- shake: keep (example)
import PricedGrammars.Countable.ClassDSubcriticalSurvival -- shake: keep (example)
import PricedGrammars.Countable.FiniteSkeletonClassD -- shake: keep (example)
import PricedGrammars.Countable.FiniteSkeletonSubcritical -- shake: keep (example)
import PricedGrammars.Estimation.ConditionedLawSafe -- shake: keep (example)

/-!
# The subcritical survival law of a finite law, read from the countable road

On a finite skeleton `G` and a proper law `Q`, the subcritical survival law of the
finite-type process with the offspring laws of `Skeleton.offspringSystem Q`
(`MultitypeGaltonWatson.subcritical_survival_of_isIrreducible`) and the countable law
(`CountableSkeleton.subcritical_survival_of_isDoeblin`, at `G.toProperLaw Q hQ` on
`G.toCountableSkeleton`) speak about the same survival probabilities and constants
(`Skeleton.one_sub_generatingMap_iterate_zero_toProperLaw`,
`Skeleton.tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw`). This module holds one
`example`: the conclusion of the finite theorem at such an offspring system, with a primitive
mean matrix, derived from the countable theorem through those identifications.

## Main results

* An `example` — at a proper law on a finite skeleton with a primitive mean matrix
  of Perron root `ρ ∈ (0, 1)` and a positive left Perron vector `u`: the conclusion of
  `MultitypeGaltonWatson.subcritical_survival_of_isIrreducible` for the offspring measures of
  `Skeleton.offspringSystem`, read from `CountableSkeleton.subcritical_survival_of_isDoeblin`.

## Modeling decisions

* The finite survival probability `P(Z_n ≠ 0 | Z_0 = e_R)` is `1 − T_Q^n(0)(R)`
  (`MultitypeGaltonWatson.measureReal_generationVector_ne_zero_single`,
  `MonotonePolySystem.genFun_offspringMeasure`,
  `Skeleton.generatingMap_eq_evalReal_offspringSystem`).
* The right Perron vector the countable theorem takes is built from the primitive matrix
  (`Matrix.exists_perron_pair`) and normalised against `u`; the Doeblin condition and the bounded
  Perron vector are read from the matrix (`Matrix.IsPrimitive.exists_isDoeblin_ofMatrix`,
  `Skeleton.exists_boundedPerronVector_toCountableSkeleton`).
* On a finite system the `L log L` condition always holds
  (`MonotonePolySystem.summable_mul_log_measureReal_offspringMeasure`), so the finite theorem's
  dichotomy reduces to its positive branch, which the countable theorem supplies.

## Scope

* The example asks a PRIMITIVE mean matrix and an offspring system read from a proper law on a
  skeleton. The finite theorem is stated at an irreducible mean matrix (periodic ones
  included) and for any offspring laws with a mean matrix, unbounded ones included, where its
  dichotomy (`L log L` or not) has two branches; the example reads neither of those cases.
* The countable theorem says more: the two-sided bound `c₁ ρ^n ≤ 1 − T^n(0)(R) ≤ c₂ ρ^n` at every
  `n` and convergence uniform in the rule, on countably many rules.
* Both proofs stand; neither is restated as a corollary of the other.

## Tags

subcritical, survival probability, finite skeleton, countable skeleton, class D, bridge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The subcritical survival law at a primitive offspring system of a proper law on a finite
skeleton, read from `CountableSkeleton.subcritical_survival_of_isDoeblin` (the
conclusion of `MultitypeGaltonWatson.subcritical_survival_of_isIrreducible`). -/
example [DecidableEq V] {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hprim : (G.offspringSystem Q hQ.1).meanMatrix.IsPrimitive)
    (hρ0 : 0 < (G.offspringSystem Q hQ.1).meanMatrix.realRadius)
    (hρ1 : (G.offspringSystem Q hQ.1).meanMatrix.realRadius < 1) (u : V → ℝ)
    (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* (G.offspringSystem Q hQ.1).meanMatrix =
      (G.offspringSystem Q hQ.1).meanMatrix.realRadius • u) :
    let μ := (G.offspringSystem Q hQ.1).offspringMeasure
    let M := (G.offspringSystem Q hQ.1).meanMatrix
    let P := MultitypeGaltonWatson.offspringArrayLaw μ
    let surv : V → ℕ → ℝ := fun R n =>
      P.real {ω | MultitypeGaltonWatson.generationVector (Pi.single R 1 : V → ℕ) n ω ≠ 0}
    let LlogL : Prop := ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k *
      (μ R).real {x | ∑ S, x S = k}
    (∀ c : ℝ, Tendsto (fun n => (∑ R, u R * surv R n) / M.realRadius ^ n) atTop (𝓝 c) →
      (0 < c ↔ LlogL)) ∧
    (LlogL → ∀ R, Asymptotics.IsTheta atTop (surv R) (fun n => M.realRadius ^ n)) ∧
    (¬ LlogL → ∀ R, Asymptotics.IsLittleO atTop (surv R) (fun n => M.realRadius ^ n)) := by
  intro μ M P surv LlogL
  have : ∀ R, IsProbabilityMeasure (μ R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure
      (isProbabilistic_offspringSystem hQ)
  rw [meanMatrix_offspringSystem] at hprim hρ0 hρ1 hum
  set ρ := (G.meanMatrix Q).realRadius with hρdef
  set y : ℕ → V → ℝ := fun n R => 1 - (G.generatingMap Q)^[n] 0 R with hydef
  have hy : ∀ R n, surv R n = y n R := fun R n => by
    simp only [surv, P, hydef]
    rw [MultitypeGaltonWatson.measureReal_generationVector_ne_zero_single,
      generatingMap_eq_evalReal_offspringSystem Q hQ.1]
    rw [show MultitypeGaltonWatson.genFun μ = (G.offspringSystem Q hQ.1).evalReal from
      funext fun s => (G.offspringSystem Q hQ.1).genFun_offspringMeasure s]
  have hy0 : ∀ n R, 0 ≤ y n R := fun n R =>
    sub_nonneg.2 (generatingMap_iterate_zero_le_one hQ n R)
  have hL : LlogL := fun R =>
    (G.offspringSystem Q hQ.1).summable_mul_log_measureReal_offspringMeasure R
  have : Nonempty V := Matrix.nonempty_of_realRadius_pos (A := G.meanMatrix Q) hρ0
  have o : V := Classical.arbitrary V
  -- the Perron data of the countable law, read from the matrix
  obtain ⟨-, z, r, -, hz, hr, -, hzr, -, -⟩ := Matrix.exists_perron_pair hprim.isIrreducible
  have hrρ : ρ = r := Matrix.realRadius_eq_of_mulVec_eq (G.meanMatrix_nonneg hQ.1) hz hr.le hzr
  have huz : 0 < u ⬝ᵥ z :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hz i)) Finset.univ_nonempty
  set v : V → ℝ := (u ⬝ᵥ z)⁻¹ • z with hvdef
  have hv : ∀ i, 0 < v i := fun i => mul_pos (inv_pos.2 huz) (hz i)
  have hvm : ∀ i, (G.meanMatrix Q).mulVec v i = ρ * v i := fun i => by
    rw [hvdef, Matrix.mulVec_smul, Pi.smul_apply, hzr, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hrρ]
    ring
  obtain ⟨Pv, hPr, hPv⟩ := exists_boundedPerronVector_toCountableSkeleton hQ hv hvm
  obtain ⟨nD, cD, hDb⟩ := hprim.exists_isDoeblin_ofMatrix o
  rw [← meanMatrix_toCountableSkeleton hQ.1] at hDb
  have hu' := transpose_meanMatrix_toCountableSkeleton_smul hQ (fun i => (hu i).le)
    (fun j => by simpa [Pi.smul_apply] using congrFun hum j)
  rw [← hPr] at hu'
  have hu1 : ∑' R, ENNReal.ofReal (u R) * Pv.vec R = 1 := by
    rw [hPv, tsum_fintype, ← ENNReal.ofReal_one, ← inv_mul_cancel₀ huz.ne', ← smul_eq_mul,
      ← dotProduct_smul, dotProduct,
      ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (hu R).le (hv R).le]
    exact Finset.sum_congr rfl fun R _ => (ENNReal.ofReal_mul (hu R).le).symm
  have hρ1' : Pv.radius < 1 := by rw [hPr]; exact ENNReal.ofReal_lt_one.mpr hρ1
  obtain ⟨κ, hκ0, hκtop, hlim, -, ⟨c₁, c₂, hc₁, hc₂, hbd⟩, -⟩ :=
    CountableSkeleton.subcritical_survival_of_isDoeblin (G.toProperLaw Q hQ)
      hasBoundedRefs_toCountableSkeleton Pv hρ1' hDb hu' hu1
  simp only [hPr, tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw hQ
    (fun R => (hu R).le) hρ0] at hlim
  simp only [hPr, one_sub_generatingMap_iterate_zero_toProperLaw hQ] at hbd
  -- the countable limit and bounds, read in `ℝ`
  have hpow : ∀ n, 0 < ρ ^ n := fun n => pow_pos hρ0 n
  have hlim' : Tendsto (fun n => (∑ R, u R * y n R) / ρ ^ n) atTop (𝓝 κ.toReal) := by
    refine ((ENNReal.tendsto_toReal hκtop).comp hlim).congr fun n => ?_
    exact ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg
      fun R _ => mul_nonneg (hu R).le (hy0 n R)) (hpow n).le)
  have hc₁top : c₁ ≠ ⊤ := fun h => by
    have := (hbd 0 o).1
    rw [h, pow_zero, mul_one] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.mp this)
  have hlo : ∀ n R, c₁.toReal * ρ ^ n ≤ y n R := fun n R => by
    have h := (ENNReal.le_ofReal_iff_toReal_le (ENNReal.mul_ne_top hc₁top (by finiteness))
      (hy0 n R)).mp (hbd n R).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0.le] at h
  have hhi : ∀ n R, y n R ≤ c₂.toReal * ρ ^ n := fun n R => by
    have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hc₂ (by finiteness))).mp
      (hbd n R).2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0.le] at h
  have hc₁pos : 0 < c₁.toReal := ENNReal.toReal_pos hc₁.ne' hc₁top
  refine ⟨fun c hc => ⟨fun _ => hL, fun _ => ?_⟩, fun _ R => ?_, fun h => absurd hL h⟩
  · have hc' : Tendsto (fun n => (∑ R, u R * y n R) / ρ ^ n) atTop (𝓝 c) :=
      hc.congr fun n => by simp only [hy]; rfl
    rw [tendsto_nhds_unique hc' hlim']
    exact ENNReal.toReal_pos hκ0.ne' hκtop
  · have hsR : surv R = fun n => y n R := funext fun n => hy R n
    change surv R =Θ[atTop] fun n => ρ ^ n
    rw [hsR]
    refine ⟨Asymptotics.IsBigO.of_bound c₂.toReal (Eventually.of_forall fun n => ?_),
      Asymptotics.IsBigO.of_bound c₁.toReal⁻¹ (Eventually.of_forall fun n => ?_)⟩
    · rw [Real.norm_of_nonneg (hy0 n R), Real.norm_of_nonneg (hpow n).le]
      exact hhi n R
    · rw [Real.norm_of_nonneg (hy0 n R), Real.norm_of_nonneg (hpow n).le,
        inv_mul_eq_div, le_div_iff₀' hc₁pos]
      exact hlo n R

end Skeleton

end PricedGrammars
