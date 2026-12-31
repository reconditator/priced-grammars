/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.TypeDirection
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# Supercritical growth of the branching process of a grammar

Let `G` be a skeleton and `Q` a proper law on it. The branching process of `Q` has the rules as
types, and an `R`-individual's children are the references of a production drawn from `Q(·|R)`; its
offspring laws are the offspring measures `MonotonePolySystem.offspringMeasure` of the offspring
system `Skeleton.offspringSystem Q`, and `Z_n` is the vector of generation sizes. When
`M_Q *ᵥ v = ρ • v` with `ρ > 1` and `v > 0`, this module reads the theorems of Harris and of Kesten
and Stigum on that process: `⟨Z_n, v⟩ / ρ^n` is a martingale converging to `W`, with `E W = v_R` and
an explicit variance; `W = 0` exactly on extinction at an irreducible `M_Q`; and `Z_n / ρ^n → W u`
at a primitive mean matrix. Every production references boundedly many rules, so the offspring laws
have finite second moments (`MonotonePolySystem.lintegral_sq_offspringMeasure_ne_top`) and Harris's
theorem applies. The forms for a general offspring law, from one individual, are in
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean` and
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigumConverse.lean`.

## Main results

* `Skeleton.limitProcess_dotProduct_div_offspringSystem` — on a skeleton, at a proper
  law with `M_Q *ᵥ v = ρ • v`, `ρ > 1`, `v > 0`: the martingale, its almost-sure and mean-square
  limit `W ≥ 0`, `E W = v_R`, and `Var W` as a series in the powers of `M_Q`.
* `Skeleton.ae_tendsto_dotProduct_div_offspringSystem` — at every eigenvalue `θ > 0` with a
  nonnegative right eigenvector, the martingale and its almost-sure convergence.
* `Skeleton.limitProcess_dotProduct_div_offspringSystem_pos_ae_eq_survival` — at a proper law
  with irreducible `M_Q`, `ρ > 1`, `v > 0`: the fixed points of `𝔉_Q` in the cube are `q` and `𝟙`,
  `P(W = 0) = q_R`, and `W > 0` exactly on survival up to null sets.
* `Skeleton.ae_tendsto_inv_pow_smul_generationVector_offspringSystem` — at a primitive `M_Q`,
  `ρ > 1` and strictly positive Perron vectors `u`, `v` with `u ⬝ᵥ v = 1`: `Z_n / ρ^n → W u` almost
  surely and in mean square, the squared distance integrable at every `n`.

## Modeling decisions

* **The law is read, not formed.** `Q` is the caller's proper law; the process is
  `MultitypeGaltonWatson.offspringArrayLaw` at the offspring measures of
  `Skeleton.offspringSystem Q`, which are probability measures on a skeleton
  (`Skeleton.isProbabilistic_offspringSystem`). Nothing here forms, edits or installs a law.
* **Supercriticality** is carried by a real `ρ > 1` with a strictly positive right eigenvector
  `M_Q *ᵥ v = ρ • v` (so `ρ = ρ(M_Q)`), and `W` is the martingale limit
  `MeasureTheory.Filtration.limitProcess` at `MultitypeGaltonWatson.filtration`. The variance of
  `⟨ξ_T, v⟩` is written out from the rows `Q` and the numbers of references `c_p(S) = G.mult T p S`.
* **The extinction vector** of the process is the grammar's `Skeleton.extinctionVector Q`
  (`MonotonePolySystem.extinctionVector_offspringMeasure`,
  `Skeleton.extinctionProb_offspringSystem`), and its generating function is `𝔉_Q`
  (`MonotonePolySystem.genFun_offspringMeasure`).
* **From the process.** The grammar statements are the process statements from one
  `R`-individual (`MultitypeGaltonWatson.limitProcess_dotProduct_div_single_of_lintegral_sq_ne_top`,
  `MultitypeGaltonWatson.limitProcess_dotProduct_div_single_pos_ae_eq_survival`) at the offspring
  measures of `Skeleton.offspringSystem Q`.

## Scope

* Supercritical laws only; the subcritical survival law is
  `PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar`.
* Growth exactly on survival is stated at an irreducible mean matrix; neither productivity nor
  strict positivity of the law is read, so the extinction vector may vanish. The reducible case is
  not treated. At reducible laws the generating map can have a third fixed point
  in the cube (`PricedGrammars.ReducibleGrowthWitness.extra_fixedPoint`) and the limit can vanish
  with probability above the finishing probability
  (`PricedGrammars.ReducibleGrowthWitness.limit_zero_beyond_finishing`). The direction of growth is
  stated at a primitive mean matrix.
* The law of `W` beyond its mean, variance and atom at zero is not described.
* No concrete grammar is treated here; a witness grammar computing the constants of supercritical
  growth is in `PricedGrammars.Witness.SupercriticalGrowthWitness`.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Ch. II.
* H. Kesten and B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*, Ann.
  Math. Statist. 37 (1966).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Ch. V.

## Tags

supercritical branching, martingale limit, Kesten–Stigum, Perron vector, extinction
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace PricedGrammars.Skeleton

open MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- The variance of the projection `⟨ξ, v⟩`, on any real vector `v`, of a `T`-individual's
offspring, under the branching process of a proper law on a skeleton:
`Σ_p Q(p|T) (Σ_S c_p(S) v_S)² − (Σ_p Q(p|T) Σ_S c_p(S) v_S)²`. -/
theorem variance_dotProduct_offspringMeasure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (v : V → ℝ) (T : V) :
    variance (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v)
        ((G.offspringSystem Q hQ.1).offspringMeasure T) =
      ∑ p : G.Production T, Q T p * (∑ S, (G.mult T p S : ℝ) * v S) ^ 2 -
        (∑ p : G.Production T, Q T p * ∑ S, (G.mult T p S : ℝ) * v S) ^ 2 := by
  have := (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure
    (isProbabilistic_offspringSystem hQ) T
  rw [MonotonePolySystem.variance_offspringMeasure]
  rfl

/-- **A fair game on the generations of a grammar.** On a skeleton, at a proper law
`Q`, a real `ρ > 1` and a strictly positive right eigenvector `M_Q *ᵥ v = ρ • v`: for the branching
process of `Q` started from one `R`-individual, `W_n = ⟨Z_n, v⟩ / ρ^n` is a martingale of mean
`v_R`, converging almost surely and in mean square to `W ≥ 0` with `E W = v_R` and
`Var W = Σ_k Σ_T (M_Q^k)_{RT} σ_T² / ρ^{2(k+1)}`, `σ_T²` written out from `Q` and the reference
counts as in `variance_dotProduct_offspringMeasure`. -/
theorem limitProcess_dotProduct_div_offspringSystem (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (ρ : ℝ) (hsup : 1 < ρ) (v : V → ℝ) (hv : ∀ R, 0 < v R)
    (hvm : G.meanMatrix Q *ᵥ v = ρ • v) (R : V) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let Wn : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single R 1 : V → ℕ) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n
    let W := (filtration (V := V)).limitProcess Wn P
    let σ2 : V → ℝ := fun T => ∑ p : G.Production T, Q T p * (∑ S, (G.mult T p S : ℝ) * v S) ^ 2 -
      (∑ p : G.Production T, Q T p * ∑ S, (G.mult T p S : ℝ) * v S) ^ 2
    Martingale Wn filtration P ∧ (∀ n, ∫ ω, Wn n ω ∂P = v R) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => Wn n ω) atTop (𝓝 (W ω))) ∧ (∀ᵐ ω ∂P, 0 ≤ W ω) ∧
    Tendsto (fun n => eLpNorm (fun ω => Wn n ω - W ω) 2 P) atTop (𝓝 0) ∧
    ∫ ω, W ω ∂P = v R ∧
    HasSum (fun k : ℕ => (∑ T, (G.meanMatrix Q ^ k) R T * σ2 T) / ρ ^ (2 * (k + 1)))
      (variance W P) := by
  intro P Wn W σ2
  set F := G.offspringSystem Q hQ.1
  have := F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  have h := limitProcess_dotProduct_div_single_of_lintegral_sq_ne_top F.meanMatrix
    F.hasMeanMatrix_offspringMeasure F.lintegral_sq_offspringMeasure_ne_top ρ hsup v hv hvm R
  have hσ : ∀ T, variance (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v) (F.offspringMeasure T) =
      σ2 T := variance_dotProduct_offspringMeasure hQ v
  simp only [hσ] at h
  exact h

/-- **The martingale at every eigenvalue.** On a skeleton, at a proper law `Q` and a
nonnegative right eigenvector `M_Q *ᵥ v = θ • v` with `θ > 0` (any spectral radius, `M_Q`
reducible included), `⟨Z_n, v⟩ / θ^n` is a martingale for the branching process of `Q` from one
`R`-individual and converges almost surely. -/
theorem ae_tendsto_dotProduct_div_offspringSystem (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (θ : ℝ) (hθ : 0 < θ) (v : V → ℝ) (hv : ∀ R, 0 ≤ v R)
    (hvm : G.meanMatrix Q *ᵥ v = θ • v) (R : V) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let Wn : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single R 1 : V → ℕ) n ω S : ℝ)) ⬝ᵥ v / θ ^ n
    Martingale Wn filtration P ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => Wn n ω) atTop
      (𝓝 ((filtration (V := V)).limitProcess Wn P ω)) := by
  intro P Wn
  set F := G.offspringSystem Q hQ.1
  have := F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  exact ⟨martingale_dotProduct_div F.hasMeanMatrix_offspringMeasure _ hvm hθ.ne',
    ae_tendsto_dotProduct_div F.hasMeanMatrix_offspringMeasure _ hvm hv hθ⟩

/-- **Growth exactly on survival, on a grammar.** On a skeleton, at a proper law `Q` with
irreducible `M_Q`, a real `ρ > 1` and a strictly positive right eigenvector `M_Q *ᵥ v = ρ • v`: the
fixed points of `𝔉_Q` in `[0, 1]^V` are exactly the extinction vector `q`, which may vanish, and
`𝟙`, and for the branching process of `Q` from one `R`-individual, `P(W = 0) = q_R` and `{W > 0}` is
the survival event up to null sets. -/
theorem limitProcess_dotProduct_div_offspringSystem_pos_ae_eq_survival
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsIrreducible) (ρ : ℝ) (hsup : 1 < ρ) (v : V → ℝ)
    (hv : ∀ R, 0 < v R) (hvm : G.meanMatrix Q *ᵥ v = ρ • v) :
    (∀ s ∈ Set.Icc (0 : V → ℝ) 1,
      (G.offspringSystem Q hQ.1).evalReal s = s ↔ s = G.extinctionVector Q ∨ s = 1) ∧
    ∀ R : V,
      let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
      let Z := fun n => generationVector (Pi.single R 1 : V → ℕ) n
      let W := (filtration (V := V)).limitProcess
        (fun n ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
      P.real {ω | W ω = 0} = G.extinctionVector Q R ∧
      {ω | 0 < W ω} =ᵐ[P] {ω | ∀ n, Z n ω ≠ 0} := by
  set F := G.offspringSystem Q hQ.1
  have := F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  have hq : MultitypeGaltonWatson.extinctionVector F.offspringMeasure = G.extinctionVector Q := by
    rw [F.extinctionVector_offspringMeasure]
    exact extinctionProb_offspringSystem hQ
  have h := limitProcess_dotProduct_div_single_pos_ae_eq_survival F.meanMatrix
    F.hasMeanMatrix_offspringMeasure F.lintegral_sq_offspringMeasure_ne_top hM ρ hsup v hv hvm
  rw [hq] at h
  refine ⟨fun s hs ↦ ?_, h.2⟩
  rw [← F.genFun_offspringMeasure]
  exact h.1 s hs

/-- **The direction of growth, on a grammar.** On a skeleton, at a proper law `Q`
with primitive `M_Q`, a real `ρ > 1` and strictly positive `u ᵥ* M_Q = ρ • u`, `M_Q *ᵥ v = ρ • v`,
`u ⬝ᵥ v = 1`: for the branching process of `Q` from one `R`-individual, `Z_n / ρ^n → W u` almost
surely and in mean square (sup norm), the squared distance integrable at every `n`. -/
theorem ae_tendsto_inv_pow_smul_generationVector_offspringSystem
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hprim : (G.meanMatrix Q).IsPrimitive) (ρ : ℝ)
    (hsup : 1 < ρ) (u v : V → ℝ) (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = ρ • u) (hvm : G.meanMatrix Q *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1)
    (R : V) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let Z := fun n => generationVector (Pi.single R 1 : V → ℕ) n
    let W := (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
    (∀ᵐ ω ∂P, Tendsto (fun n => (ρ ^ n)⁻¹ • fun S => (Z n ω S : ℝ)) atTop (𝓝 (W ω • u))) ∧
    (∀ n : ℕ, Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (Z n ω S : ℝ)) - W ω • u‖ ^ 2) P) ∧
    Tendsto (fun n => ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (Z n ω S : ℝ)) - W ω • u‖ ^ 2 ∂P) atTop
      (𝓝 0) := by
  intro P Z W
  set F := G.offspringSystem Q hQ.1
  have := F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  exact ⟨ae_tendsto_inv_pow_smul_generationVector F.hasMeanMatrix_offspringMeasure
    F.lintegral_sq_offspringMeasure_ne_top hprim hu hv hum hvm huv hsup _,
    integrable_norm_sq_inv_pow_smul_generationVector_sub F.hasMeanMatrix_offspringMeasure
      F.lintegral_sq_offspringMeasure_ne_top hprim hu hv hum hvm huv hsup _,
    tendsto_integral_norm_sq_inv_pow_smul_generationVector_sub F.hasMeanMatrix_offspringMeasure
    F.lintegral_sq_offspringMeasure_ne_top hprim hu hv hum hvm huv hsup _⟩

end PricedGrammars.Skeleton
