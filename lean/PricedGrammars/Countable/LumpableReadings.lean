/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.LumpedQuotient
public import PricedGrammars.Countable.OffspringSystem
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemIrreducibleSizeLaw
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.FiniteRuleFinishing

/-!
# Lumpable laws read through their finite quotient

Let `Q` be a law on a countable skeleton, lumpable over a partition `π : V → W` of its rules into
finitely many classes, and let `M_𝔓` be the mean matrix of the class counts
(`CountableSkeleton.lumpedMeanMatrix`). The quotient law on the lumped skeleton
(`CountableSkeleton.ProperLaw.lumpedLaw`) is a law on finitely many rules; its offspring laws are
those of a finite-type Galton–Watson process (`MultitypeGaltonWatson`), whose offspring generating
function at a class `π R` is the tree system of `Q` at `R` on class-constant vectors, and whose
extinction vector at `π R` is the finishing probability of `Q` at `R`. The readings of `Q` stated
through class counts are those of the quotient: with `π` surjective, on a productive skeleton and at
a strictly positive law, `Q` finishes iff every class has convergence norm of `M_𝔓` at most one, iff
`ρ(M_𝔓) ≤ 1` when `M_𝔓` has finite entries; with `π` surjective and `M_𝔓` with finite entries, `Q`
has finite expected size from every rule iff `ρ(M_𝔓) < 1`.

## Main results

* `CountableSkeleton.ProperLaw.hasFiniteProductions_lumpedSkeleton` — on a skeleton with finitely
  many productions at every rule the quotient law has finitely many productions at every class
  (finite support), along any partition.
* `CountableSkeleton.ProperLaw.hasMeanMatrix_offspringMeasure_lumpedLaw`,
  `CountableSkeleton.ProperLaw.lintegral_sq_offspringMeasure_lumpedLaw_ne_top` — with finitely many
  classes the quotient's offspring laws have real mean matrix `M_𝔓` (finite entries assumed) and,
  on a skeleton with finitely many productions at every rule, finite second moments.
* `CountableSkeleton.ProperLaw.limitProcess_dotProduct_div_lumpedLaw` — the martingale
  `⟨Z_n, v⟩/ρ^n` of the class-count process at a positive eigenvector of `M_𝔓` at `ρ > 1`:
  almost-sure and `L²` convergence, the means and the variance series (skeleton with finitely many
  productions at every rule, finitely many classes, `M_𝔓` with finite entries).
* `CountableSkeleton.IsLumpable.iterate_evalReal_offspringSystem_lumpedLaw` — on a skeleton
  with finitely many productions at every rule with finitely many classes, the quotient's offspring
  polynomial system (`CountableSkeleton.ProperLaw.offspringSystem` of the quotient law) iterated `n`
  times from `0` is, at `π R`, the mass `Q_R(height ≤ n)`; its mean matrix is `M_𝔓`
  (`CountableSkeleton.ProperLaw.meanMatrix_offspringSystem_lumpedLaw`).
* `CountableSkeleton.IsLumpable.tendsto_mul_one_sub_heightMass` — the depth tail at criticality:
  `n·Q_R(height > n) → v(π R)/B` (finitely many productions at every rule, finitely many classes,
  `M_𝔓` irreducible with positive Perron vectors `u`, `v` at one (`u·v = 1`), a branching production
  of positive probability).
* `CountableSkeleton.ProperLaw.tendsto_dotProduct_one_sub_iterate_lumpedLaw` — the subcritical depth
  tail at the quotient system: for `u ≥ 0` with `u M_𝔓 = ρu`, `ρ > 0`, and `a_n = Σ u·(1 − 𝔉^n(0))`,
  `𝔉` the quotient system, `a_n/ρ^n` decreases to a limit `c`; for `u > 0` and `ρ < 1`, `c > 0` and
  `a_n ~ cρ^n` (finitely many productions at every rule).
* `CountableSkeleton.IsLumpable.tendsto_cond_dotProduct_div_lumpedLaw` — the conditioned
  exponential limit of the class-count process at criticality (Laplace transform and tail).
* `CountableSkeleton.IsLumpable.isEquivalent_treeCoeff_lumpedLaw` — the `n^{−3/2}` size law of the
  quotient process at criticality, under aperiodic total progeny.
* `CountableSkeleton.IsLumpable.genFun_offspringMeasure_lumpedLaw` — with finitely many classes,
  the offspring generating function of the quotient law at `π R`, on the cube `[0, 1]^W`, is the
  tree system of `Q` at `R` on the class-constant vector.
* `CountableSkeleton.IsLumpable.extinctionVector_offspringMeasure_lumpedLaw` — the extinction
  vector of the quotient's branching process at `π R` is `q(R)`.
* `CountableSkeleton.IsLumpable.isFinishing_iff_forall_convergenceNorm_le_one` — with finitely
  many classes, `π` surjective, `G` productive and `Q` strictly positive: `Q` finishes iff
  `M_𝔓` has convergence norm at most one at every class;
  `CountableSkeleton.IsLumpable.isFinishing_iff_realRadius_le_one` — iff `ρ(M_𝔓) ≤ 1` when `M_𝔓`
  has finite entries.
* `CountableSkeleton.IsLumpable.hasFiniteExpectedSize_iff_realRadius_lt_one` — with finitely many
  classes, `π` surjective and `M_𝔓` with finite entries: finite expected size from every rule iff
  `ρ(M_𝔓) < 1`; no positivity or productivity is used.

## Modeling decisions

* **The quotient is read, not formed.** The quotient law is the law of the class counts of the
  references of the drawn production, read at the classes; no row of `Q` is edited.
* **Finitely many classes** enter as `[Finite W]` (or `[Fintype W]` where the multitype layer or a
  matrix is named); surjectivity of `π` is asked by the finishing and expected-size criteria.

## Scope

The finite-type branching process of the class counts is identified with `Q` through generating
functions only: no law on infinite derivations is built, so the class counts of the generations of a
derivation are not given as random variables here, and the martingale statement is a statement about
the quotient process, not about the generations of `Q`'s derivations; likewise the size law and the
conditioned limit law are those of the quotient process. The depth tails are read on `Q` itself,
through the masses of its finite derivations of bounded height. That the martingale limit vanishes
exactly on extinction is not stated here. The conditioned law's quotient readings (its finite
expected size above `ρ(M_𝔓) = 1`) are not stated here.

## Tags

countable skeleton, lumpable, quotient law, multitype Galton–Watson process, finishing, expected
size, spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw} {π : V → W}

/-- **Finite support**: on a skeleton with finitely many productions at every rule the quotient law
of a law along any partition has finitely many productions at every class — the offspring law of
each class of the class-count process charges finitely many count vectors. -/
theorem ProperLaw.hasFiniteProductions_lumpedSkeleton [Countable W] (hG : G.HasFiniteProductions) (Q
    : G.ProperLaw)
    (π : V → W) : (Q.lumpedSkeleton π).HasFiniteProductions := by
  classical
  intro a
  change Finite (Q.lumpedRow π a).support
  unfold ProperLaw.lumpedRow
  split_ifs with ha
  · have := hG ha.choose
    refine Set.Finite.to_subtype
      ((Set.finite_range fun p => (G.mult ha.choose p).mapDomain π).subset fun c hc => ?_)
    rw [PMF.mem_support_iff, ProperLaw.classCountLaw_apply] at hc
    by_contra hnot
    exact hc (ENNReal.tsum_eq_zero.mpr fun p => if_neg fun h => hnot ⟨p, h⟩)
  · rw [PMF.support_pure]
    exact (Set.finite_singleton 0).to_subtype

/-- **The quotient's offspring generating function is the tree system on class-constant vectors**:
for `Q` lumpable along `π`, with finitely many classes and `s` in the cube `[0, 1]^W`, the
generating function of the quotient law's offspring laws at `π R` is `T_Q(s ∘ π)(R)`, read in `ℝ`.
-/
theorem IsLumpable.genFun_offspringMeasure_lumpedLaw [Fintype W] (h : G.IsLumpable Q.rows π)
    {s : W → ℝ} (hs : s ∈ Set.Icc (0 : W → ℝ) 1) (R : V) :
    MultitypeGaltonWatson.genFun (Q.lumpedLaw π).offspringMeasure s (π R) =
      (G.generatingMap Q.rows (fun S => ENNReal.ofReal (s (π S))) R).toReal := by
  rw [(Q.lumpedLaw π).genFun_offspringMeasure hs (π R)]
  exact congrArg ENNReal.toReal
    (congrFun ((ProperLaw.isLumpingOf_lumpedLaw h).generatingMap_comp
      fun b => ENNReal.ofReal (s b)) R).symm

/-- **The quotient's extinction vector is the finishing probability**: for `Q` lumpable along `π`
with finitely many classes, the extinction vector of the quotient law's branching process at `π R`
is `q(R)`, read in `ℝ`. -/
theorem IsLumpable.extinctionVector_offspringMeasure_lumpedLaw [Fintype W]
    (h : G.IsLumpable Q.rows π) (R : V) :
    MultitypeGaltonWatson.extinctionVector (Q.lumpedLaw π).offspringMeasure (π R) =
      (G.extinctionVector Q.rows R).toReal := by
  rw [(Q.lumpedLaw π).extinctionVector_offspringMeasure,
    (ProperLaw.isLumpingOf_lumpedLaw h).extinctionVector_eq_comp]
  rfl

/-- **Finishing through the quotient**: with `Q` lumpable along `π`, finitely many classes, `π`
surjective, `G` productive and `Q` strictly positive, `Q` finishes iff the mean matrix of the class
counts has convergence norm at most one at every class. -/
theorem IsLumpable.isFinishing_iff_forall_convergenceNorm_le_one [Finite W]
    (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π) (hG : G.Productive)
    (hQ : IsPositiveLaw Q) :
    G.IsFinishing Q.rows ↔ ∀ a, (G.lumpedMeanMatrix Q.rows π).convergenceNorm a ≤ 1 := by
  have hL := ProperLaw.isLumpingOf_lumpedLaw h
  have hq : ∀ a, 0 < (Q.lumpedSkeleton π).extinctionVector (Q.lumpedLaw π).rows a := fun a => by
    obtain ⟨R, rfl⟩ := hπ a
    have := hQ.extinctionVector_pos (hG R)
    rwa [hL.extinctionVector_eq_comp] at this
  rw [hL.isFinishing_iff hπ, isFinishing_iff_forall_localRate_le_one_of_pos _ hq,
    ← Q.meanMatrix_lumpedLaw π]
  rfl

/-- **Finishing iff `ρ(M_𝔓) ≤ 1`**: with `Q` lumpable along `π`, finitely many classes, `π`
surjective, `G` productive, `Q` strictly positive and `M_𝔓` with finite entries. -/
theorem IsLumpable.isFinishing_iff_realRadius_le_one [Fintype W] [DecidableEq W]
    (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π) (hG : G.Productive)
    (hQ : IsPositiveLaw Q) (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤) :
    G.IsFinishing Q.rows ↔ (G.lumpedMeanMatrix Q.rows π).toMatrix.realRadius ≤ 1 := by
  rw [h.isFinishing_iff_forall_convergenceNorm_le_one hπ hG hQ, ← iSup_le_iff,
    NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius hfin, ENNReal.ofReal_le_one]

/-- **Finite expected size iff `ρ(M_𝔓) < 1`**: with finitely many classes, `π` surjective and
`M_𝔓` with finite entries, a lumpable row function has finite expected size from every rule iff
the spectral radius of `M_𝔓` is below one. -/
theorem IsLumpable.hasFiniteExpectedSize_iff_realRadius_lt_one [Fintype W] [DecidableEq W]
    {Q : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsLumpable Q π) (hπ : Function.Surjective π)
    (hfin : ∀ a b, G.lumpedMeanMatrix Q π a b ≠ ⊤) :
    G.HasFiniteExpectedSize Q ↔ (G.lumpedMeanMatrix Q π).toMatrix.realRadius < 1 := by
  set K := G.lumpedMeanMatrix Q π
  have hpot : ∀ a, K.potential 1 a = ∑ b, K.green a b := fun a => by
    calc K.potential 1 a = ∑' b, K.green a b := by
          simp only [NonnegKernel.potential_apply, NonnegKernel.smul_apply, Pi.one_apply, mul_one,
            NonnegKernel.green_apply]
          exact ENNReal.tsum_comm
      _ = ∑ b, K.green a b := tsum_fintype _
  have hc : ∀ R, G.expectedSize Q R = K.potential 1 (π R) := fun R =>
    congrFun (h.isLumpingOf_meanMatrix.potential_comp (1 : W → ℝ≥0∞)) R
  have hsize : G.HasFiniteExpectedSize Q ↔ ∀ a, K.potential 1 a ≠ ⊤ := by
    refine ⟨fun hR a => ?_, fun ha R => ?_⟩
    · obtain ⟨R, rfl⟩ := hπ a
      rw [← hc]
      exact hR R
    · rw [hc]
      exact ha (π R)
  rw [hsize, NonnegKernel.realRadius_toMatrix_lt_one_iff hfin]
  simp only [hpot, ne_eq, ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_exists]

/-! ### The finite-type process of the class counts -/

/-- **The quotient's real mean matrix is `M_𝔓`**: with finitely many classes and `M_𝔓` with finite
entries, the offspring laws of the quotient law have real mean matrix `M_𝔓`. -/
theorem ProperLaw.hasMeanMatrix_offspringMeasure_lumpedLaw [Finite W] (Q : G.ProperLaw)
    (π : V → W) (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤) :
    MultitypeGaltonWatson.HasMeanMatrix (Q.lumpedLaw π).offspringMeasure
      (G.lumpedMeanMatrix Q.rows π).toMatrix where
  nonneg := NonnegKernel.toMatrix_nonneg _
  lintegral_eq a b := by
    rw [← MultitypeGaltonWatson.lmeanMatrix_apply, ProperLaw.lmeanMatrix_offspringMeasure,
      ProperLaw.meanMatrix_lumpedLaw, NonnegKernel.toMatrix_apply,
      ENNReal.ofReal_toReal (hfin a b)]

/-- **The quotient's offspring counts have finite second moments** on a skeleton with finitely many
productions at every rule. -/
theorem ProperLaw.lintegral_sq_offspringMeasure_lumpedLaw_ne_top [Finite W] (hG :
    G.HasFiniteProductions)
    (Q : G.ProperLaw) (π : V → W) (a b : W) :
    ∫⁻ x, (x b : ℝ≥0∞) ^ 2 ∂(Q.lumpedLaw π).offspringMeasure a ≠ ⊤ := by
  rw [ProperLaw.lintegral_offspringMeasure]
  have := ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π a
  have : Fintype ((Q.lumpedSkeleton π).Production a) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun c _ => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

open MeasureTheory in
/-- **The class counts' martingale at the quotient** (the statement at the finite-type process of
the class counts): on a skeleton with finitely many productions at every rule with finitely many
classes and `M_𝔓` with finite entries, for a positive right eigenvector `v` of `M_𝔓` at `ρ > 1` and
a start class `a₀`, the quotient process's `⟨Z_n, v⟩/ρ^n` is a martingale of mean `v(a₀)`,
converging almost surely and in `L²` to a nonnegative limit of mean `v(a₀)`, whose variance is the
series of the finite-type theorem. -/
theorem ProperLaw.limitProcess_dotProduct_div_lumpedLaw [Fintype W] [DecidableEq W]
    (hG : G.HasFiniteProductions) (Q : G.ProperLaw) (π : V → W)
    (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤) {v : W → ℝ} {ρ : ℝ}
    (hv : ∀ a, 0 < v a) (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = ρ • v)
    (hρ : 1 < ρ) (a₀ : W) :
    let μ := (Q.lumpedLaw π).offspringMeasure
    let P := MultitypeGaltonWatson.offspringArrayLaw μ
    let Wn : ℕ → (ℕ → W × ℕ → W → ℕ) → ℝ := fun n ω =>
      (fun b => (MultitypeGaltonWatson.generationVector (Pi.single a₀ 1 : W → ℕ) n ω b : ℝ)) ⬝ᵥ
        v / ρ ^ n
    let Wlim := (MultitypeGaltonWatson.filtration (V := W)).limitProcess Wn P
    Martingale Wn MultitypeGaltonWatson.filtration P ∧ (∀ n, ∫ ω, Wn n ω ∂P = v a₀) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun n => Wn n ω) Filter.atTop (nhds (Wlim ω))) ∧
      (∀ᵐ ω ∂P, 0 ≤ Wlim ω) ∧
      Filter.Tendsto (fun n => eLpNorm (fun ω => Wn n ω - Wlim ω) 2 P) Filter.atTop (nhds 0) ∧
      ∫ ω, Wlim ω ∂P = v a₀ ∧
      HasSum (fun n : ℕ => (Matrix.vecMul (fun b => ((Pi.single a₀ 1 : W → ℕ) b : ℝ))
          ((G.lumpedMeanMatrix Q.rows π).toMatrix ^ n) ⬝ᵥ fun b =>
            ProbabilityTheory.variance (fun x => (fun S => (x S : ℝ)) ⬝ᵥ v) (μ b)) /
          ρ ^ (2 * (n + 1))) (ProbabilityTheory.variance Wlim P) := by
  intro μ P Wn Wlim
  have hM := Q.hasMeanMatrix_offspringMeasure_lumpedLaw π hfin
  have h2 := Q.lintegral_sq_offspringMeasure_lumpedLaw_ne_top hG π
  have hρ0 : (0 : ℝ) < ρ := zero_lt_one.trans hρ
  have hv0 : 0 ≤ v := fun a => (hv a).le
  have hsingle : (fun b => ((Pi.single a₀ 1 : W → ℕ) b : ℝ)) ⬝ᵥ v = v a₀ := by
    simp [dotProduct, Pi.single_apply]
  refine ⟨MultitypeGaltonWatson.martingale_dotProduct_div hM _ hvm hρ0.ne', fun n => ?_,
    MultitypeGaltonWatson.ae_tendsto_dotProduct_div hM _ hvm hv0 hρ0,
    MultitypeGaltonWatson.ae_nonneg_limitProcess_dotProduct_div hM hvm hv0 hρ0 _,
    MultitypeGaltonWatson.tendsto_eLpNorm_dotProduct_div_sub_limitProcess hM h2 hvm hv hρ _,
    MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_single hM h2 hvm hv hρ a₀,
    MultitypeGaltonWatson.hasSum_variance_limitProcess_dotProduct_div hM h2 hvm hv hρ _⟩
  rw [MultitypeGaltonWatson.integral_dotProduct_div hM _ hvm hρ0.ne' n, hsingle]

/-! ### The quotient's offspring polynomial system: depth tails, size law, conditioned limit -/

section QuotientSystem

variable [Fintype W] (hG : G.HasFiniteProductions)

omit [Fintype W] in
/-- **The quotient system's mean matrix is `M_𝔓`**, read in `ℝ`, on a skeleton with finitely many
productions at every rule. -/
theorem ProperLaw.meanMatrix_offspringSystem_lumpedLaw [Finite W] (Q : G.ProperLaw) (π : V → W) :
    ((Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q
        π)).meanMatrix =
      (G.lumpedMeanMatrix Q.rows π).toMatrix := by
  rw [ProperLaw.meanMatrix_offspringSystem, ProperLaw.meanMatrix_lumpedLaw]

/-- **The quotient system's iterates are the height-truncated masses of `Q`**: its `n`-th iterate
from `0` at `π R` is `Q_R(height ≤ n)`, read in `ℝ`, for `Q` lumpable along `π` on a skeleton with
finitely many productions at every rule. -/
theorem IsLumpable.iterate_evalReal_offspringSystem_lumpedLaw (h : G.IsLumpable Q.rows π)
    (n : ℕ) (R : V) :
    ((Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q
        π)).evalReal^[n]
      0 (π R) = (G.heightMass Q.rows n R).toReal := by
  rw [ProperLaw.iterate_evalReal_offspringSystem_zero,
    (ProperLaw.isLumpingOf_lumpedLaw h).heightMass_eq]

/-- **A branching production of `Q` of positive probability gives a branching monomial of the
quotient system**, for `Q` lumpable along `π` on a skeleton with finitely many productions at every
rule. -/
theorem IsLumpable.exists_coeff_offspringSystem_lumpedLaw (h : G.IsLumpable Q.rows π)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p) :
    ∃ a k, 0 < ((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).coeff a k ∧
      2 ≤ ∑ b, ((Q.lumpedLaw π).offspringSystem
        (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).exponent a k b := by
  classical
  obtain ⟨R, p, hp, h2⟩ := hnl
  set c := (G.mult R p).mapDomain π
  have hc : 0 < Q.lumpedRow π (π R) c := by
    rw [ProperLaw.lumpedRow_eq_classCountLaw h R, ProperLaw.classCountLaw_apply]
    exact hp.trans_le (le_of_eq_of_le (if_pos rfl).symm (ENNReal.le_tsum p))
  refine ⟨π R, ⟨c, (PMF.mem_support_iff _ _).2 hc.ne'⟩, ?_, ?_⟩
  · exact ENNReal.toReal_pos hc.ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  · change 2 ≤ ∑ b, c b
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain]
    exact h2

/-- **The depth tail of a critical lumpable law** (read through the quotient): on a skeleton with
finitely many productions at every rule with finitely many classes, `M_𝔓` irreducible with positive
Perron vectors `u`, `v` at eigenvalue one (`u·v = 1`) and a branching production of positive
probability, `n·Q_R(height > n) → v(π R)/B`, `B = u·𝔉''(𝟙)[v, v]/2` of the quotient system. -/
theorem IsLumpable.tendsto_mul_one_sub_heightMass (h : G.IsLumpable Q.rows π)
    (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible) {u v : W → ℝ}
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = u)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p) (R : V) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n R).toReal)) Filter.atTop
      (nhds ((u ⬝ᵥ ((Q.lumpedLaw π).offspringSystem
        (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).hessianOne v / 2)⁻¹ * v (π R)))
            := by
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have ht := MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal _
    (ProperLaw.isProbabilistic_offspringSystem _ _) (hM ▸ hirr) hu hv (hM ▸ hum) (hM ▸ hvm) huv
    (h.exists_coeff_offspringSystem_lumpedLaw hG hnl)
  have hc := ((continuous_apply (π R)).tendsto _).comp ht
  simpa [Function.comp_def, h.iterate_evalReal_offspringSystem_lumpedLaw hG] using hc

/-- **The depth tail of a subcritical law through the quotient** (read at the quotient system): for
a nonnegative left eigenvector `u` of `M_𝔓` at `ρ > 0`, `a_n/ρ^n` decreases to its infimum `c`,
where `a_n = Σ_a u_a (1 − 𝔉^n(0)_a)` and `𝔉` is the quotient system, on a skeleton with finitely
many productions at every rule; for a lumpable `Q`, `𝔉^n(0)_{π R} = Q_R(height ≤ n)`
(`CountableSkeleton.IsLumpable.iterate_evalReal_offspringSystem_lumpedLaw`); for `u > 0` and
`ρ < 1`, `c > 0` and `a_n ~ c ρ^n`. -/
theorem ProperLaw.tendsto_dotProduct_one_sub_iterate_lumpedLaw [Nonempty W] (Q : G.ProperLaw)
    (π : V → W) {u : W → ℝ} {ρ : ℝ} (hu : ∀ a, 0 ≤ u a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = ρ • u) (hρ : 0 < ρ) :
    let F := (Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
    let c := ⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n
    Antitone (fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) ∧
      Filter.Tendsto (fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) Filter.atTop (nhds c) ∧
      ((∀ a, 0 < u a) → ρ < 1 → 0 < c ∧
        Asymptotics.IsEquivalent Filter.atTop (fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0))
          (fun n => c * ρ ^ n)) := by
  intro F c
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have hF := ProperLaw.isProbabilistic_offspringSystem (Q.lumpedLaw π)
    (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  exact ⟨F.antitone_dotProduct_one_sub_iterate_evalReal_div_pow hF hu (hM ▸ hum) hρ,
    F.tendsto_dotProduct_one_sub_iterate_evalReal_div_pow hF hu (hM ▸ hum) hρ,
    fun hu' hρ1 => ⟨F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu' (hM ▸ hum) hρ hρ1,
      F.isEquivalent_dotProduct_one_sub_iterate_evalReal hF hu' (hM ▸ hum) hρ hρ1⟩⟩

open MeasureTheory ProbabilityTheory in
/-- **The conditioned limit law of the class counts at criticality** (read at the finite-type
process of the class counts): for `Q` lumpable along `π` on a skeleton with finitely many
productions at every rule, `M_𝔓` irreducible with positive Perron vectors `u`, `v` at eigenvalue one
(`u·v = 1`), a branching production of positive probability and `B = u·𝔉''(𝟙)[v, v]/2` for the
quotient system `𝔉`, given survival to generation `n`, `⟨Z_n, v⟩/n` of the quotient process from
`a₀` has Laplace transform tending to `1/(1 + tB)` and tail
`P(⟨Z_n, v⟩/n > x | Z_n ≠ 0) → e^{−x/B}`. -/
theorem IsLumpable.tendsto_cond_dotProduct_div_lumpedLaw [DecidableEq W]
    (h : G.IsLumpable Q.rows π)
    (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible) {u v : W → ℝ}
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = u)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p) (a₀ : W) :
    let B := u ⬝ᵥ ((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).hessianOne v / 2
    let P := MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure
    let Z := MultitypeGaltonWatson.generationVector (Pi.single a₀ 1 : W → ℕ)
    (∀ t : ℝ, 0 ≤ t → Filter.Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S => (Z n ω S : ℝ)) ⬝ᵥ v / n)) ∂P[|{ω | Z n ω ≠ 0}]) Filter.atTop
        (nhds (1 / (1 + t * B)))) ∧
      ∀ x : ℝ, 0 ≤ x → Filter.Tendsto (fun n : ℕ => P[|{ω | Z n ω ≠ 0}].real
        {ω | x < (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / n}) Filter.atTop (nhds (Real.exp (-x / B))) := by
  intro B P Z
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have hμ := ProperLaw.offspringMeasure_offspringSystem (Q.lumpedLaw π)
    (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  have : ∀ a, IsProbabilityMeasure (((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).offspringMeasure a) := fun a => by
    rw [hμ]; infer_instance
  have hnl' := h.exists_coeff_offspringSystem_lumpedLaw hG hnl
  refine ⟨fun t ht => ?_, fun x hx => ?_⟩
  · have := MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div (hM ▸ hirr)
      hu hv (hM ▸ hum) (hM ▸ hvm) huv hnl' a₀ ht
    rwa [hμ] at this
  · have := MultitypeGaltonWatson.tendsto_cond_dotProduct_div_gt (hM ▸ hirr)
      hu hv (hM ▸ hum) (hM ▸ hvm) huv hnl' a₀ hx
    rwa [hμ] at this

/-- **The size law of the quotient process at criticality** (read at the quotient system): under
`M_𝔓` irreducible with positive Perron vectors `ℓ`, `v` at eigenvalue one, a branching production of
positive probability and aperiodic total progeny, the probability that the quotient process from `a`
has total progeny `n` (the tree coefficient of the quotient system) is asymptotic to `v_a √(Σ ℓ /
(2π ℓ·𝔉''(𝟙)[v, v])) n^{−3/2}`. Here every rule of `G` has finitely many productions and `Q` is
lumpable along `π`. -/
theorem IsLumpable.isEquivalent_treeCoeff_lumpedLaw (h : G.IsLumpable Q.rows π)
    (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible) {ℓ v : W → ℝ}
    (hℓ : ∀ a, 0 < ℓ a) (hv : ∀ a, 0 < v a)
    (hℓm : Matrix.vecMul ℓ (G.lumpedMeanMatrix Q.rows π).toMatrix = ℓ)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p)
    (haper : ∀ a, ∃ n, 0 < ((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).treeCoeff a n ∧
      0 < ((Q.lumpedLaw π).offspringSystem
        (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).treeCoeff a (n + 1)) (a : W) :
    let F := (Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
    Asymptotics.IsEquivalent Filter.atTop (fun n => F.treeCoeff a n)
      (fun n => v a * √(ℓ ⬝ᵥ 1 / (2 * Real.pi * ℓ ⬝ᵥ F.hessian 1 v)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  intro F
  classical
  have hM : F.jacobian 1 = (G.lumpedMeanMatrix Q.rows π).toMatrix := by
    rw [MonotonePolySystem.jacobian_one, ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π]
  have hF : F.evalReal 1 = 1 :=
    ProperLaw.isProbabilistic_offspringSystem (Q.lumpedLaw π)
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  have := MonotonePolySystem.isEquivalent_treeCoeff (F := F) (ρ := 1) (τ := 1) one_pos
    (fun _ => one_pos) (fun R => by rw [hF, one_mul]) (by rw [one_smul, hM]; exact hirr)
    hℓ hv (by rw [one_smul, hM]; exact hℓm) (by rw [one_smul, hM]; exact hvm)
    (h.exists_coeff_offspringSystem_lumpedLaw hG hnl) haper a
  simpa [hF] using this

end QuotientSystem

end CountableSkeleton

end PricedGrammars
