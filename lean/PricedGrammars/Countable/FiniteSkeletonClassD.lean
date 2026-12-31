/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.NeumannAgreement
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Countable.ClassDKolmogorov -- shake: keep (example)
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.OffspringSystem
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# A law on a finite skeleton as a law of class D

A proper law `Q` on a finite skeleton is read as a law of the countable skeleton
`Skeleton.toCountableSkeleton` (`Skeleton.toProperLaw`, rows `ENNReal.ofReal (Q R p)`). This
module says when that law is of class D (`CountableSkeleton.IsClassD`) and identifies the objects
the class-D limit theorems read with those of the finite library: the mean matrix and its Perron
vectors with the mean matrix and its Perron vectors, the masses of bounded height with the
iterates of the offspring system `Skeleton.offspringSystem`, and the second derivative at `𝟙` of
the rows read as laws with that of the offspring system.

## Main results

* `Skeleton.isClassD_toCountableSkeleton` — on a nonempty finite skeleton, a proper
  law with a primitive mean matrix whose every rule finishes with positive probability is of
  class D; `Skeleton.isClassD_toCountableSkeleton_iff` — at a primitive mean matrix, class D holds
  exactly when every rule finishes with positive probability.
* `Skeleton.extinctionVector_eq_one_of_realRadius_le_one`,
  `Skeleton.isClassD_toCountableSkeleton_of_realRadius_le_one` — at an irreducible mean matrix of
  spectral radius at most one with a production of positive probability and at least two references
  every rule finishes with probability one, so at a primitive one the law is of class D with no
  finishing hypothesis.
* `NonnegKernel.transpose_ofMatrix_smul_ofReal` — a nonnegative left eigenvector of a nonnegative
  matrix is a left eigenvector of the kernel read from it (irreducibility, a Doeblin condition at
  a point mass and a bounded Perron vector of that kernel are
  `Matrix.IsIrreducible.isIrreducible_ofMatrix`, `Matrix.IsPrimitive.exists_isDoeblin_ofMatrix`
  and `NonnegKernel.exists_boundedPerronVector_ofMatrix`).
* `Skeleton.hasFinishingFloor_toCountableSkeleton` — a positive finishing probability at every
  rule is a finishing floor.
* `Skeleton.hessianOne_toProperLaw` — the second derivative at `𝟙` of the rows read as laws is,
  through the bridge, that of `Skeleton.offspringSystem` (by
  `CountableSkeleton.ProperLaw.hessianOne_offspringSystem` on finitely many rules with finitely
  many productions at every rule).
* `Skeleton.heightMass_toProperLaw`, `Skeleton.exists_boundedPerronVector_toCountableSkeleton`,
  `Skeleton.transpose_meanMatrix_toCountableSkeleton_smul`,
  `Skeleton.tsum_mul_hessianOne_toProperLaw` — the masses of bounded height, the Perron vectors
  and the curvature pairing of the countable law read from `Q`, in the finite objects.

## Modeling decisions

* The class-D statements ask for a rule (`[Nonempty V]`), since the Doeblin condition is stated
  with a probability on the rules.
* The Doeblin condition is given at the point mass at a rule (a hub): a primitive mean matrix has
  a power with all entries positive.
* The finite Perron vectors are read in `[0, ∞]` through `ENNReal.ofReal`; the class-D theorems
  take any bounded Perron vector and any normalised left eigenvector, so these readings apply
  them directly.
* On a bridged finite skeleton the σ-algebra on productions is written explicitly
  (`CountableSkeleton.ProductionSpace.instMeasurableSpaceProduction`) in the statements that name
  the second-moment form `MarkedGaltonWatson.hessianOne` of the rows read as laws: the bridge
  `Skeleton.toCountableSkeleton` is an abbreviation, so instance search does not find it there.

## Scope

* Class D at a finite law is read at a primitive mean matrix, whose positive power gives the
  Doeblin condition (`Matrix.IsPrimitive.exists_isDoeblin_ofMatrix`); at an irreducible periodic
  mean matrix no class-D statement is read, and the finite theorems stated at irreducible
  matrices stay on the finite road alone.
* At a primitive mean matrix, without a positive finishing probability at every rule the law is not
  of class D (`Skeleton.isClassD_toCountableSkeleton_iff`); at spectral radius at most one with a
  branching production every rule finishes with probability one
  (`Skeleton.extinctionVector_eq_one_of_realRadius_le_one`).
* The finite limit theorems are not restated here, and both proofs stand. The identifications
  above are stated; the one reading of a finite limit theorem in this module is the `example` at
  the end, which gives the conclusion of Kolmogorov's estimate
  `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal` at `Skeleton.offspringSystem` under
  hypotheses the finite theorem does not take: a primitive (not only irreducible) mean
  matrix and a rule; at an irreducible periodic mean matrix only the finite proof applies.

## Tags

class D, finite skeleton, bridge, primitive matrix, Doeblin condition, Perron vector, offspring
system, Kolmogorov's estimate
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Matrix

/-! ### Kernels read from a nonnegative matrix -/

namespace NonnegKernel

variable {V : Type*} [Fintype V] {M : Matrix V V ℝ}

/-- **A nonnegative left eigenvector of a nonnegative matrix is a left eigenvector of the
kernel** `ofReal ∘ M`, read in `[0, ∞]`. -/
theorem transpose_ofMatrix_smul_ofReal (hM : ∀ i j, 0 ≤ M i j) {l : V → ℝ} {r : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hlr : ∀ j, Matrix.vecMul l M j = r * l j) :
    (ofMatrix M).transpose • (fun i => ENNReal.ofReal (l i)) =
      ENNReal.ofReal r • fun i => ENNReal.ofReal (l i) := by
  have htr : (ofMatrix M).transpose = ofMatrix M.transpose := by
    funext i j
    rw [transpose_apply, ofMatrix_apply, ofMatrix_apply, Matrix.transpose_apply]
  rw [htr, ofMatrix_smul (M := M.transpose) (fun i j => hM j i) hl]
  funext j
  rw [Matrix.mulVec_transpose, hlr j, Pi.smul_apply, smul_eq_mul]
  rcases (hl j).eq_or_lt with h0 | h0
  · simp [← h0]
  · refine ENNReal.ofReal_mul ((mul_nonneg_iff_of_pos_right h0).1 ((hlr j).le.trans' ?_))
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hM i j)

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The second derivative at `𝟙` through the bridge**: for a proper law on a finite skeleton,
`𝔉″_T(𝟙)[x, x]` of the countable law read from it is that of
`Skeleton.offspringSystem`. -/
theorem _root_.PricedGrammars.Skeleton.hessianOne_toProperLaw {V : Type*} [Fintype V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (x : V → ℝ) (T : V) :
    @MarkedGaltonWatson.hessianOne V (G.toCountableSkeleton).Production
        (ProductionSpace.instMeasurableSpaceProduction _) (G.toCountableSkeleton).mult
        (G.toProperLaw Q hQ).productionMeasure x T =
      (G.offspringSystem Q hQ.1).hessianOne x T := by
  rw [CountableSkeleton.ProperLaw.hessianOne_offspringSystem _
    (G.hasFiniteProductions_toCountableSkeleton),
    CountableSkeleton.ProperLaw.offspringSystem_toProperLaw hQ]

end CountableSkeleton

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A positive finishing probability at every rule is a finishing floor**: on a finite skeleton,
a proper law whose every rule finishes with positive probability has a finishing
floor as a law of the countable skeleton. -/
theorem hasFinishingFloor_toCountableSkeleton {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hq : ∀ R, 0 < G.extinctionVector Q R) :
    (G.toCountableSkeleton).HasFinishingFloor fun R p => ENNReal.ofReal (Q R p) := by
  set G' := G.toCountableSkeleton
  set Q' : ∀ R, G'.Production R → ℝ≥0∞ := fun R p => ENNReal.ofReal (Q R p)
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1, one_pos, fun R => isEmptyElim R⟩
  have hq' : ∀ R, G'.extinctionVector Q' R = ENNReal.ofReal (G.extinctionVector Q R) := fun R =>
    congrFun (extinctionVector_toCountableSkeleton hQ) R
  have hpos : ∀ R, G'.extinctionVector Q' R ≠ 0 := fun R => by
    rw [hq']; exact (ENNReal.ofReal_pos.2 (hq R)).ne'
  have hfin : ∀ R, G'.extinctionVector Q' R ≠ ⊤ := fun R => by rw [hq']; exact ENNReal.ofReal_ne_top
  have hn : ∀ R, ∃ n, G'.extinctionVector Q' R / 2 < G'.heightMass Q' n R := fun R => by
    have h := ENNReal.half_lt_self (hpos R) (hfin R)
    rw [CountableSkeleton.extinctionVector_apply_eq_iSup, lt_iSup_iff] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [CountableSkeleton.heightMass_eq_iterate,
      CountableSkeleton.extinctionVector_apply_eq_iSup]; exact hn⟩
  choose n hn using hn
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min fun R => G'.extinctionVector Q' R / 2
  have hmono : Monotone fun k => (G'.generatingMap Q')^[k] 0 :=
    Monotone.monotone_iterate_of_le_map (G'.generatingMap Q').monotone bot_le
  refine ⟨Finset.univ.sup n, G'.extinctionVector Q' R₀ / 2,
    ENNReal.half_pos (hpos R₀), fun R => ?_⟩
  refine (hR₀ R).trans ((hn R).le.trans ?_)
  rw [CountableSkeleton.heightMass_eq_iterate, CountableSkeleton.heightMass_eq_iterate]
  exact hmono (Finset.le_sup (Finset.mem_univ R)) R

/-- **A law on a finite skeleton is of class D** (the instance): on a nonempty finite skeleton,
a proper law whose mean matrix is primitive and whose every rule finishes with
positive probability is, read on the countable skeleton, a law of class D. -/
theorem isClassD_toCountableSkeleton [DecidableEq V] [Nonempty V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsPrimitive)
    (hq : ∀ R, 0 < G.extinctionVector Q R) :
    (G.toCountableSkeleton).IsClassD (G.toProperLaw Q hQ).rows := by
  rw [rows_toProperLaw]
  have hK := meanMatrix_toCountableSkeleton hQ.1
  obtain ⟨l, z, r, -, hz, hr, -, hzr, -, -⟩ := Matrix.exists_perron_pair hM.isIrreducible
  obtain ⟨P, -, -⟩ := NonnegKernel.exists_boundedPerronVector_ofMatrix hM.nonneg hz hr.le hzr
  obtain ⟨n, c, hDn⟩ := hM.exists_isDoeblin_ofMatrix (Classical.arbitrary V)
  refine ⟨by rw [hK]; exact hM.isIrreducible.isIrreducible_ofMatrix, ⟨by rw [hK]; exact P⟩,
    hasBoundedRefs_toCountableSkeleton, hasFinishingFloor_toCountableSkeleton hQ hq,
    n, c, PMF.pure (Classical.arbitrary V), by rw [hK]; exact hDn⟩

/-- **Class D at a finite law is exactly a positive finishing probability**: on a nonempty
finite skeleton, at a proper law with a primitive mean matrix, the countable law
read from it is of class D if and only if every rule finishes with positive probability. -/
theorem isClassD_toCountableSkeleton_iff [DecidableEq V] [Nonempty V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsPrimitive) :
    (G.toCountableSkeleton).IsClassD (G.toProperLaw Q hQ).rows ↔
      ∀ R, 0 < G.extinctionVector Q R := by
  refine ⟨fun hD R => ?_, isClassD_toCountableSkeleton hQ hM⟩
  obtain ⟨c, hc, hcq⟩ := hD.2.2.2.1.exists_le_extinctionVector
  have h := (hc.trans_le (hcq R))
  rw [rows_toProperLaw, extinctionVector_toCountableSkeleton hQ] at h
  exact ENNReal.ofReal_pos.1 h

/-- **At Perron root at most one with a branching production every rule finishes with probability
one**: on a finite skeleton, a proper law with an irreducible mean matrix of spectral radius at most
one and a production of positive probability with at least two references has finishing probability
one at every rule. -/
theorem extinctionVector_eq_one_of_realRadius_le_one [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) (R : V) :
    G.extinctionVector Q R = 1 := by
  rw [extinctionVector_eq_toReal_mass hQ R,
    forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hρ hnl R, ENNReal.toReal_one]

/-- **The instance at Perron root at most one**: on a nonempty finite skeleton, a
proper law with a primitive mean matrix of spectral radius at most one and a production of
positive probability with at least two references is, read on the countable skeleton, a law of
class D; no finishing hypothesis is taken. -/
theorem isClassD_toCountableSkeleton_of_realRadius_le_one [DecidableEq V] [Nonempty V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsPrimitive)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) :
    (G.toCountableSkeleton).IsClassD (G.toProperLaw Q hQ).rows :=
  isClassD_toCountableSkeleton hQ hM fun R => by
    rw [extinctionVector_eq_one_of_realRadius_le_one hQ hM.isIrreducible hρ hnl R]
    exact one_pos

/-- **Bounded heights through the bridge**: for a proper law on a finite skeleton,
the mass of the derivations of height at most `n` of the countable law read from it, read in `ℝ`,
is the `n`-th iterate from `0` of the offspring system `Skeleton.offspringSystem`. -/
theorem heightMass_toProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (n : ℕ)
    (R : V) :
    ((G.toCountableSkeleton).heightMass (G.toProperLaw Q hQ).rows n R).toReal =
      (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := by
  rw [← CountableSkeleton.ProperLaw.offspringSystem_toProperLaw hQ,
    CountableSkeleton.ProperLaw.iterate_evalReal_offspringSystem_zero]

/-- **A positive eigenvector of the mean matrix is a bounded Perron vector of the mean matrix**
of the countable law read from a proper law on a finite skeleton, with the same
eigenvalue read in `[0, ∞]`. -/
theorem exists_boundedPerronVector_toCountableSkeleton {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {z : V → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (hzr : ∀ i, (G.meanMatrix Q).mulVec z i = r * z i) :
    ∃ P : ((G.toCountableSkeleton).meanMatrix (G.toProperLaw Q hQ).rows).BoundedPerronVector,
      P.radius = ENNReal.ofReal r ∧ P.vec = fun i => ENNReal.ofReal (z i) := by
  rw [rows_toProperLaw, meanMatrix_toCountableSkeleton hQ.1]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨i⟩⟩
  · simpa using NonnegKernel.exists_boundedPerronVector_ofMatrix (G.meanMatrix_nonneg hQ.1) hz
      (le_max_right r 0) fun i => isEmptyElim i
  · refine NonnegKernel.exists_boundedPerronVector_ofMatrix (G.meanMatrix_nonneg hQ.1) hz
      ((mul_nonneg_iff_of_pos_right (hz i)).1 ((hzr i).le.trans' ?_)) hzr
    exact Finset.sum_nonneg fun j _ => mul_nonneg (G.meanMatrix_nonneg hQ.1 i j) (hz j).le

/-- **A nonnegative left eigenvector of the mean matrix is a left eigenvector of the mean
matrix** of the countable law read from a proper law on a finite skeleton. -/
theorem transpose_meanMatrix_toCountableSkeleton_smul {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {l : V → ℝ} {r : ℝ} (hl : ∀ i, 0 ≤ l i)
    (hlr : ∀ j, Matrix.vecMul l (G.meanMatrix Q) j = r * l j) :
    ((G.toCountableSkeleton).meanMatrix (G.toProperLaw Q hQ).rows).transpose •
        (fun i => ENNReal.ofReal (l i)) = ENNReal.ofReal r • fun i => ENNReal.ofReal (l i) := by
  rw [rows_toProperLaw, meanMatrix_toCountableSkeleton hQ.1]
  exact NonnegKernel.transpose_ofMatrix_smul_ofReal (G.meanMatrix_nonneg hQ.1) hl hlr

/-- **The curvature pairing through the bridge**: for nonnegative vectors `u`, `v`, the pairing
`Σ_S u_S 𝔉″_S(𝟙)[v, v] / 2` of the countable law read from a proper law on a finite skeleton,
with `u`, `v` read in `[0, ∞]` and back, is `(u ⬝ᵥ 𝔉″(𝟙)[v, v]) / 2` for the
offspring system `Skeleton.offspringSystem`. -/
theorem tsum_mul_hessianOne_toProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {u v : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∑' S, (ENNReal.ofReal (u S)).toReal *
        @MarkedGaltonWatson.hessianOne V (G.toCountableSkeleton).Production
          (CountableSkeleton.ProductionSpace.instMeasurableSpaceProduction _)
          (G.toCountableSkeleton).mult (G.toProperLaw Q hQ).productionMeasure
          (fun T => (ENNReal.ofReal (v T)).toReal) S / 2 =
      u ⬝ᵥ (G.offspringSystem Q hQ.1).hessianOne v / 2 := by
  have hvt : (fun T => (ENNReal.ofReal (v T)).toReal) = v :=
    funext fun T => ENNReal.toReal_ofReal (hv T)
  rw [hvt, tsum_fintype, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hessianOne_toProperLaw hQ, ENNReal.toReal_ofReal (hu S)]

/-- **Kolmogorov's estimate at a finite law, by the class-D road**: the conclusion of
`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal` at the offspring system
`Skeleton.offspringSystem`, derived from the class-D estimate
`PricedGrammars.CountableSkeleton.IsClassD.tendstoUniformly_mul_one_sub_heightMass` at the
countable law read from `Q` through the identifications above. The finite theorem takes an
irreducible mean matrix; this derivation adds a PRIMITIVE mean
matrix (`hM`) and a rule (`[Nonempty V]`), and reads the branching hypothesis on a production
(`hnl`). -/
example [DecidableEq V] [Nonempty V] {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsPrimitive)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) :
    Tendsto (fun n : ℕ => (n : ℝ) • (1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0)) atTop
      (𝓝 ((u ⬝ᵥ (G.offspringSystem Q hQ.1).hessianOne v / 2)⁻¹ • v)) := by
  have hvr : ∀ i, (G.meanMatrix Q).mulVec v i = 1 * v i := fun i => by rw [hvm, one_mul]
  obtain ⟨P, hPr, hPv⟩ := exists_boundedPerronVector_toCountableSkeleton hQ hv hvr
  have h := (isClassD_toCountableSkeleton_of_realRadius_le_one hQ hM
    (Matrix.realRadius_eq_of_mulVec_eq (G.meanMatrix_nonneg hQ.1) hv zero_le_one hvr).le
      hnl).tendstoUniformly_mul_one_sub_heightMass P (by rw [hPr, ENNReal.ofReal_one])
    (by rw [transpose_meanMatrix_toCountableSkeleton_smul hQ (fun i => (hu i).le)
      (fun j => by rw [hum, one_mul]), ENNReal.ofReal_one, one_smul])
    (by rw [hPv, tsum_fintype, ← ENNReal.ofReal_one, ← huv, dotProduct,
      ENNReal.ofReal_sum_of_nonneg fun R _ => (mul_pos (hu R) (hv R)).le]
        simp_rw [ENNReal.ofReal_mul (hu _).le])
  rw [hPv, tsum_mul_hessianOne_toProperLaw hQ (fun i => (hu i).le) (fun i => (hv i).le)] at h
  simp only [heightMass_toProperLaw hQ] at h
  refine tendsto_pi_nhds.2 fun R => ?_
  simpa [ENNReal.toReal_ofReal (hv R).le, div_eq_inv_mul] using h.tendsto_at R

end Skeleton

end PricedGrammars
