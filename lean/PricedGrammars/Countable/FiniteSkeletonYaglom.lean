/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.Countable.ClassDLimitTheorems
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit -- shake: keep
import PricedGrammars.Countable.FiniteSkeletonClassD
import PricedGrammars.Countable.LumpedGenerationReadings -- shake: keep (example)

/-!
# The conditioned generation counts of a finite law on two probability spaces (Yaglom's law)

A proper law `Q` on a finite skeleton is read on the countable skeleton
`Skeleton.toCountableSkeleton` (`Skeleton.toProperLaw`, rows `ENNReal.ofReal (Q R p)`). Its
generations then live on two probability spaces: the production array of the countable
law (`CountableSkeleton.ProperLaw.productionArrayLaw`, the marked branching process) and the
offspring array of the finite-type Galton–Watson process with the offspring laws of the
offspring system `Skeleton.offspringSystem` (`MultitypeGaltonWatson.offspringArrayLaw`). Yaglom's
limit law is proved on each space: at a finite law (`MultitypeGaltonWatson`, at an irreducible
mean matrix) and at a law of class D (`CountableSkeleton.IsClassD.yaglom_limit`). The conditioned
laws of the `n`-th generation and of the weighted count `⟨Z_n, w⟩ / n` on the two spaces are
identified by `CountableSkeleton.ProperLaw.map_cond_generationVector` and
`CountableSkeleton.ProperLaw.map_cond_dotProduct_div`, and the offspring laws by
`Skeleton.offspringMeasure_toProperLaw`; this module identifies the Perron pair and the rate
constant of the limit, and reads the finite Yaglom theorem through these identifications.

## Main results

* `Skeleton.perronTriple_toProperLaw` — at a proper law of class D on a finite skeleton,
  with a positive right eigenvector `v` and a nonnegative left eigenvector `u` of the mean
  matrix at the same eigenvalue `r`, `u ⬝ᵥ v = 1`: the class-D Perron root is `r`, and the
  class-D right and left Perron vectors are `v` and `u` read in `[0, ∞]`, scaled by `c⁻¹` and `c`
  for one `c ∈ (0, ∞)`.
* `Skeleton.halfVariance_mul_tsum_toProperLaw` — at a proper law of class D with Perron root one,
  the class-D rate constant `B_D · ⟨ℓ, w⟩` is the finite one `⟨u, w⟩ · (u ⬝ᵥ 𝔉″(𝟙)[v, v]) / 2`.
* An `example` derives the conclusion of
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive`, at the offspring
  system of a proper law on a finite skeleton, from the class-D theorem
  `CountableSkeleton.IsClassD.yaglom_limit` through these identifications.

## Modeling decisions

* The conditioning events are written as each theorem writes them: an empty generation on the
  production array, a zero generation on the offspring array; they correspond by
  `MarkedGaltonWatson.generationVector_eq_zero_iff`. Laws are read, never formed.
* The identifications on the production array are stated for any law on a countable skeleton
  with finitely many rules; at a finite law they apply to `Skeleton.toProperLaw`. The σ-algebra
  on the productions of the countable skeleton read from a finite one is not found by instance
  search, so no statement here names the production array of `Skeleton.toProperLaw`.

## Scope

* The joined road goes through class D, read here at a primitive mean matrix: the finite Yaglom
  theorem `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure` is stated at an
  irreducible mean matrix, periodic ones included, where no class-D statement is read; there the
  finite theorem stands alone. The `example` keeps the finite theorem's hypotheses (a primitive
  mean matrix, positive Perron vectors `u`, `v` with `u ⬝ᵥ v = 1`, the branching hypothesis `hnl`:
  a monomial of degree at least two with positive coefficient, and `0 ≤ w` with `0 < u ⬝ᵥ w`) and
  adds that the offspring system comes from a proper law on a finite skeleton.
* The class-D theorem says more than the finite reading: countably many rules, and joint
  convergence against finitely many bounded test functions; none of that is read back here.
* Both proofs of Yaglom's law stand; neither is restated as a corollary of the other. The
  martingale and filtration statements of the two processes are not joined: equality of the laws
  of the sequences carries no statement about a filtration.

## Tags

Yaglom's limit law, class D, finite skeleton, bridge, generation, conditioned law,
multitype Galton–Watson process, Perron vector
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The class-D Perron triple is the finite Perron pair**: at a proper law on a finite
skeleton whose countable reading is of class D, a positive right eigenvector `v` and
a nonnegative left eigenvector `u` of the mean matrix at the eigenvalue `r` with `u ⬝ᵥ v = 1`
give the class-D triple: its root is `r`, and for one `c ∈ (0, ∞)` the class-D right Perron
vector is `c⁻¹ v` and the left one `c u`, read in `[0, ∞]`. -/
theorem perronTriple_toProperLaw [Nonempty V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hD : (G.toCountableSkeleton).IsClassD (G.toProperLaw Q hQ).rows)
    {u v : V → ℝ} {r : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i)
    (hum : Matrix.vecMul u (G.meanMatrix Q) = r • u) (hvm : (G.meanMatrix Q).mulVec v = r • v)
    (huv : u ⬝ᵥ v = 1) :
    hD.perronVector.radius = ENNReal.ofReal r ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      (fun S => ENNReal.ofReal (v S)) = c • hD.perronVector.vec ∧
      hD.leftPerronVector = c • fun S => ENNReal.ofReal (u S) := by
  have hr : 0 ≤ r := by
    have h := congrFun hvm (Classical.arbitrary V)
    rw [Pi.smul_apply, smul_eq_mul] at h
    refine (mul_nonneg_iff_of_pos_right (hv _)).1 (h.symm.trans_ge ?_)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (G.meanMatrix_nonneg hQ.1 _ j) (hv j).le
  obtain ⟨-, -, -, -, -, h6, h7⟩ := hD.perronTriple
  obtain ⟨P, hPr, hPv⟩ := exists_boundedPerronVector_toCountableSkeleton hQ hv
    (fun i => by rw [hvm, Pi.smul_apply, smul_eq_mul])
  obtain ⟨hrad, c, hc0, hctop, hcv⟩ := h6 P
  rw [hPv] at hcv
  rw [hPr] at hrad
  refine ⟨hrad.symm, c, hc0, hctop, hcv, (h7 _ ?_ ?_).symm⟩
  · rw [smul_comm, transpose_meanMatrix_toCountableSkeleton_smul hQ hu
      (fun j => by rw [hum, Pi.smul_apply, smul_eq_mul]), ← hrad, smul_comm]
  · have h : ∀ R, (c • fun S => ENNReal.ofReal (u S)) R * hD.perronVector.vec R =
        ENNReal.ofReal (u R * v R) := fun R => by
      have hR := congrFun hcv R
      simp only [Pi.smul_apply, smul_eq_mul] at hR
      rw [show (c • fun S => ENNReal.ofReal (u S)) R = c * ENNReal.ofReal (u R) from rfl,
        mul_comm c, mul_assoc, ← hR, ENNReal.ofReal_mul (hu R)]
    simp_rw [h]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (hu R) (hv R).le]
    rw [← dotProduct, huv, ENNReal.ofReal_one]

/-- **The rate constant of Yaglom's law through the bridge**: at a proper law on a finite
skeleton whose countable reading is of class D, with Perron vectors `u ≥ 0`,
`v > 0` of the mean matrix at one, `u ⬝ᵥ v = 1`, and any weights `w`, the class-D constant
`B_D · Σ_S ℓ_S w_S` is `⟨u, w⟩ · (u ⬝ᵥ 𝔉″(𝟙)[v, v]) / 2` for `Skeleton.offspringSystem`. -/
theorem halfVariance_mul_tsum_toProperLaw [Nonempty V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hD : (G.toCountableSkeleton).IsClassD (G.toProperLaw Q hQ).rows)
    {u v : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i)
    (hum : Matrix.vecMul u (G.meanMatrix Q) = u) (hvm : (G.meanMatrix Q).mulVec v = v)
    (huv : u ⬝ᵥ v = 1) (w : V → ℝ) :
    hD.halfVariance.toReal * ∑' S, (hD.leftPerronVector S).toReal * w S =
      u ⬝ᵥ w * (u ⬝ᵥ (G.offspringSystem Q hQ.1).hessianOne v / 2) := by
  obtain ⟨-, c, hc0, hctop, hcv, hcu⟩ := perronTriple_toProperLaw hQ hD hu hv
    (by rw [one_smul]; exact hum) (by rw [one_smul]; exact hvm) huv
  have hc : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hctop⟩
  have hvec : (fun T => (hD.perronVector.vec T).toReal) = c.toReal⁻¹ • v := by
    funext T
    have h := congrFun hcv T
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← ENNReal.toReal_ofReal (hv T).le, h, ENNReal.toReal_mul]
    field_simp
  rw [(hD.halfVariance_ne_top_and_toReal_eq).2, hvec, hcu]
  simp_rw [MarkedGaltonWatson.hessianOne_smul, hessianOne_toProperLaw hQ, Pi.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu _), tsum_fintype, dotProduct]
  set H := (G.offspringSystem Q hQ.1).hessianOne v
  have e1 : ∀ S, c.toReal * u S * (c.toReal⁻¹ ^ 2 * H S) / 2 =
      c.toReal⁻¹ / 2 * (u S * H S) := fun S => by field_simp
  have e2 : ∀ S, c.toReal * u S * w S = c.toReal * (u S * w S) := fun S => by ring
  simp_rw [e1, e2, ← Finset.mul_sum]
  field_simp

/-- Yaglom's limit law in a direction `w`, at a primitive offspring system of a proper law on a
finite skeleton, read from the class-D theorem
`CountableSkeleton.IsClassD.yaglom_limit` (the conclusion of
`MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive`). -/
example [DecidableEq V] {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hprim : (G.offspringSystem Q hQ.1).meanMatrix.IsPrimitive) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* (G.offspringSystem Q hQ.1).meanMatrix = u)
    (hvm : (G.offspringSystem Q hQ.1).meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < (G.offspringSystem Q hQ.1).coeff R k ∧
      2 ≤ ∑ S, (G.offspringSystem Q hQ.1).exponent R k S) (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) (huw : 0 < u ⬝ᵥ w) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      ((MultitypeGaltonWatson.offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|{ω |
        MultitypeGaltonWatson.generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map (fun ω =>
        (fun S => (MultitypeGaltonWatson.generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w /
          n)) :
    Tendsto ν atTop (𝓝 (⟨expMeasure
      ((u ⬝ᵥ w) * (u ⬝ᵥ (G.offspringSystem Q hQ.1).hessianOne v / 2))⁻¹,
      isProbabilityMeasure_expMeasure (inv_pos.2 (mul_pos huw (half_pos
        ((G.offspringSystem Q hQ.1).dotProduct_hessianOne_pos hu hv hnl))))⟩ :
      ProbabilityMeasure ℝ)) := by
  have : Nonempty V := ⟨R₀⟩
  have hD := isClassD_toCountableSkeleton_of_realRadius_le_one hQ hprim
    (Matrix.realRadius_eq_of_mulVec_eq (G.meanMatrix_nonneg hQ.1) hv zero_le_one
      fun i => by rw [one_mul]; exact congrFun hvm i).le hnl
  have hrad : hD.perronVector.radius = 1 := by
    rw [(perronTriple_toProperLaw hQ hD (fun i => (hu i).le) hv
      (by rw [one_smul]; exact hum) (by rw [one_smul]; exact hvm) huv).1, ENNReal.ofReal_one]
  refine MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral _ R₀ hw
    (mul_pos huw (half_pos ((G.offspringSystem Q hQ.1).dotProduct_hessianOne_pos hu hv hnl)))
    (fun t ht => ?_) ν hν
  have hL := (CountableSkeleton.IsClassD.yaglom_limit.{0} hD hrad R₀).1 (fun S => t * w S)
    (fun S => mul_nonneg ht.le (hw S)) (Set.finite_range _).bddAbove
  have hlim := halfVariance_mul_tsum_toProperLaw hQ hD (fun i => (hu i).le) hv hum hvm huv w
  rw [tsum_fintype, Finset.mul_sum] at hlim
  rw [tsum_fintype, Finset.mul_sum,
    show ∑ i, hD.halfVariance.toReal * ((hD.leftPerronVector i).toReal * (t * w i)) =
      t * ∑ i, hD.halfVariance.toReal * ((hD.leftPerronVector i).toReal * w i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring, hlim] at hL
  refine hL.congr fun n => ?_
  rw [← offspringMeasure_toProperLaw hQ]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    ((G.toProperLaw Q hQ).integral_cond_generationVector R₀ n
      fun z => Real.exp (-t * ((fun S => (z S : ℝ)) ⬝ᵥ w / n)))
  beta_reduce
  rw [Finsupp.sum_fintype _ _ (fun S => by simp), dotProduct]
  congr 1
  simp only [Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun S _ => by ring

end Skeleton

end PricedGrammars
