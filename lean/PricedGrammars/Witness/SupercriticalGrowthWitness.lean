/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.DerivationLaw.BranchingProcess.SupercriticalGrowth
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# A witness for supercritical growth on a grammar

On the one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε` (production `0` the stay, `1` the exit) at the law
`(3/5, 2/5)`, the mean matrix is `[6/5]`, the extinction probability is the least root `2/3` of
`q = 2/5 + (3/5) q²`, and the branching process of the law from one individual has
`Z_n / (6/5)^n → W` almost surely with `E W = 1`, `P(W = 0) = 2/3` and
`Var W = σ² / (ρ(ρ − 1)) = 4`, `σ² = 24/25`.

## Main results

* `SupercriticalGrowthWitness.branchOrHalt_supercritical` — the law is proper, strictly positive,
  with irreducible mean matrix of spectral radius `6/5`, extinction probability `2/3`, Perron
  vectors `1`, offspring variance `24/25`; and for the process: almost-sure convergence of
  `Z_n / (6/5)^n` to `W`, `E W = 1`, `P(W = 0) = 2/3`, `Var W = 4`.

## Modeling decisions

* **Witness data is literal.** The skeleton and the law are written in place in the statement
  (`let` bindings); the `cost` fields are `0` and are not read.
* The process statements are read from
  `Skeleton.limitProcess_dotProduct_div_offspringSystem` at `v = 1` and from
  `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_single`; the extinction probability is
  identified as the least fixed point in `[0, 1]`.

## Scope

This module is a witness: one hand-built law on one hand-built skeleton, computing the constants
of supercritical growth; nothing here is a result about every grammar.

## Tags

witness, supercritical branching, martingale limit, extinction probability
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace PricedGrammars.SupercriticalGrowthWitness

open Skeleton MultitypeGaltonWatson

/-- **Supercritical growth, computed.** On `S → ⟨S⟩⟨S⟩ | ε` at `(3/5, 2/5)`: a proper, strictly
positive law with irreducible mean matrix `[6/5]`, extinction probability `2/3`, Perron vectors
`1` and offspring variance `24/25`; for its branching process from one individual,
`Z_n / (6/5)^n → W` almost surely, `E W = 1`, `P(W = 0) = 2/3` and `Var W = 4`. -/
theorem branchOrHalt_supercritical :
    let G : Skeleton Unit :=
      { Production := fun _ => Fin 2
        eFin := fun _ => inferInstance
        nonempty := fun _ => inferInstance
        mult := fun _ p _ => if (p : ℕ) = 0 then 2 else 0
        cost := fun _ _ => 0
        cost_nonneg := fun _ _ => le_rfl }
    let Q : G.ProdFun := fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5
    let one : Unit → ℝ := fun _ => 1
    G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).IsIrreducible ∧
    (G.meanMatrix Q).realRadius = 6 / 5 ∧ G.extinctionVector Q () = 2 / 3 ∧
    G.meanMatrix Q *ᵥ one = (6 / 5 : ℝ) • one ∧ one ᵥ* G.meanMatrix Q = (6 / 5 : ℝ) • one ∧
    (∑ p : G.Production (), Q () p * (∑ S, (G.mult () p S : ℝ) * one S) ^ 2 -
      (∑ p : G.Production (), Q () p * ∑ S, (G.mult () p S : ℝ) * one S) ^ 2) = 24 / 25 ∧
    ∀ hQ : G.IsProperLaw Q,
      let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
      let Wn : ℕ → (ℕ → Unit × ℕ → Unit → ℕ) → ℝ := fun n ω =>
        (generationVector (Pi.single () 1 : Unit → ℕ) n ω () : ℝ) / (6 / 5) ^ n
      let W := (filtration (V := Unit)).limitProcess Wn P
      (∀ᵐ ω ∂P, Tendsto (fun n => Wn n ω) atTop (𝓝 (W ω))) ∧ ∫ ω, W ω ∂P = 1 ∧
      P.real {ω | W ω = 0} = 2 / 3 ∧ variance W P = 4 := by
  intro G Q one
  have hQ : G.IsProperLaw Q := ⟨fun _ p => by fin_cases p <;> norm_num [Q], fun _ => by
    simp [Q, G]; norm_num⟩
  have hM : G.meanMatrix Q = fun _ _ => 6 / 5 := by
    ext R S
    simp [G, Q, meanMatrix]
    norm_num
  have hMv : G.meanMatrix Q *ᵥ one = (6 / 5 : ℝ) • one := by
    rw [hM]
    ext
    simp [one, Matrix.mulVec, dotProduct]
  have hρ : (G.meanMatrix Q).realRadius = 6 / 5 :=
    Matrix.realRadius_eq_of_mulVec_eq (v := one) (fun i j => by rw [hM]; norm_num)
      (fun _ => one_pos) (by norm_num) fun i => by rw [hMv]; rfl
  have hirr : (G.meanMatrix Q).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j => by rw [hM]; norm_num]
    exact fun _ _ => ⟨1, one_pos, by rw [pow_one, hM]; norm_num⟩
  set F := G.offspringSystem Q hQ.1
  have hFp := F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  have hev : ∀ x : Unit → ℝ, F.evalReal x () = 3 / 5 * x () ^ 2 + 2 / 5 := by
    intro x
    rw [MonotonePolySystem.evalReal]
    exact (Fin.sum_univ_two _).trans (by simp [F, G, Q, offspringSystem])
  have hqv : MultitypeGaltonWatson.extinctionVector F.offspringMeasure = G.extinctionVector Q := by
    rw [F.extinctionVector_offspringMeasure]
    exact extinctionProb_offspringSystem hQ
  have hq : G.extinctionVector Q () = 2 / 3 := by
    rw [← hqv]
    set q := MultitypeGaltonWatson.extinctionVector F.offspringMeasure
    have hle : q ≤ fun _ => 2 / 3 := extinctionVector_le_of_genFun_le
      ⟨fun _ => by norm_num, fun _ => by norm_num⟩ (fun _ => by
        rw [F.genFun_offspringMeasure, hev]; norm_num)
    have hfix : 3 / 5 * q () ^ 2 + 2 / 5 = q () := by
      rw [← hev, ← F.genFun_offspringMeasure, genFun_extinctionVector]
    have h1 := hle ()
    nlinarith
  have hσ : (∑ p : G.Production (), Q () p * (∑ S, (G.mult () p S : ℝ) * one S) ^ 2 -
      (∑ p : G.Production (), Q () p * ∑ S, (G.mult () p S : ℝ) * one S) ^ 2) = 24 / 25 := by
    simp [G, Q, one]
    norm_num
  refine ⟨hQ, fun _ p => by fin_cases p <;> norm_num [Q], hirr, hρ, hq, hMv, ?_, ?_,
    fun hQ' => ?_⟩
  · rw [hM]
    ext
    simp [one, Matrix.vecMul, dotProduct]
  · exact hσ
  intro P Wn W
  have hA := limitProcess_dotProduct_div_offspringSystem Q hQ' (6 / 5) (by norm_num) one
    (fun _ => one_pos) hMv ()
  have hWn : (fun n ω => (fun S => (generationVector (Pi.single () 1 : Unit → ℕ) n ω S : ℝ)) ⬝ᵥ
      one / (6 / 5) ^ n) = Wn := by
    funext n ω
    simp [Wn, one, dotProduct]
  obtain ⟨-, -, hae, -, -, hint, hsum⟩ := hA
  rw [hWn] at hae hint hsum
  have hzero := measureReal_limitProcess_eq_zero_single F.hasMeanMatrix_offspringMeasure
    F.lintegral_sq_offspringMeasure_ne_top hirr hMv (fun _ => one_pos) (by norm_num) ()
  rw [hWn, hqv, hq] at hzero
  have hMk : ∀ k, (G.meanMatrix Q ^ k) () () = (6 / 5 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, PUnit.default_eq_unit, ih, hM,
        pow_succ]
  refine ⟨hae, hint, hzero, hsum.unique ?_⟩
  have hg := (hasSum_geometric_of_lt_one (r := (5 / 6 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 / 3)
  have hfun : (fun k : ℕ => (∑ T, (G.meanMatrix Q ^ k) () T *
      (∑ p, Q T p * (∑ S, (G.mult T p S : ℝ) * one S) ^ 2 -
        (∑ p, Q T p * ∑ S, (G.mult T p S : ℝ) * one S) ^ 2)) / (6 / 5) ^ (2 * (k + 1))) =
      fun k => 2 / 3 * (5 / 6 : ℝ) ^ k := by
    funext k
    rw [Fintype.sum_unique, PUnit.default_eq_unit, hMk, hσ,
      show 2 * (k + 1) = k + k + 2 by ring, pow_add, pow_add]
    field_simp
    have h56 : (6 / 5 : ℝ) ^ k * (5 / 6) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(6 ^ 2 * 25 * 2 : ℝ)) * h56
  rw [show (4 : ℝ) = 2 / 3 * (1 - 5 / 6)⁻¹ by norm_num]
  exact hfun ▸ hg

end PricedGrammars.SupercriticalGrowthWitness
