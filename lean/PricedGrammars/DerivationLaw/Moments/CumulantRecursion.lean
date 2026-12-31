/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.Probability.IndependentSumCumulants
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringMeasureDecomposition
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Combinatorics.SmallSetPartitions
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem

/-!
# The cumulant system at every order

At subcritical proper rows `Q` on a skeleton, the cumulants of a real statistic of a
derivation solve, at every order `k ≥ 2`, the linear system `(I − M)·cum_k = b_k`: `M` is the
mean matrix of the rows and `b_k` the partition source, the sum over the set partitions of `k`
points into at least two blocks of the row joint cumulants of the block quantities (`y` on a
singleton, the offspring aggregate `U_j` on a block of size `j`). The proof conditions on the root
production: given the root, the statistic is the production's value plus independent statistics
of the children, whose cumulants add; the law of total cumulance then sums over set partitions,
and the one-block partition is the mean-matrix term.

## Main results

* `cumulantOfMoments_eq_logSum`, `cumulant_eq_logSum`, `logSum_momentSet` — the moment-defined
  cumulants are partition logarithms, and the cumulant read on any set of copies has the order of
  its size.
* `integral_sub_pow_four_eq`, `integral_sub_sq_eq` — central moments of orders four and two in raw
  moments, for a real function with integrable powers up to four under a probability measure.
* `cumulant_four_eq` — the fourth cumulant in central form,
  `κ₄ = 𝔼(X − 𝔼X)⁴ − 3·(𝔼(X − 𝔼X)²)²`, same hypotheses.
* `integral_abs_sub_pow_three_le_cumulant_four` — `𝔼|X − 𝔼X|³ ≤ σ³·√(3 + κ₄/σ⁴)`, same
  hypotheses and a variance `σ² > 0`.
* `Skeleton.rowJointCumulant_eq_logSum`, `Skeleton.partitionTerm_eq_logSum`,
  `Skeleton.partitionSourceOf_eq_sum_blockSets` — the row joint cumulants and the partition
  source as partition logarithms.
* `Skeleton.cumulantVector_one` — the cumulant of order one is the mean.
* `Skeleton.momentSet_eq_sum_expSum` — the moments of the statistic split at the root.
* `Skeleton.cumulantVector_eq_sum_blockSets` — the law of total cumulance at the root.
* `Skeleton.one_sub_meanMatrix_mulVec_cumulantVector` — **the cumulant system**
  `(I − M)·cum_k = b_k` at every order `k ≥ 2`.

## Modeling decisions

* **Signed statistics, general rows.** The statistic is any real production function and the rows
  any proper subcritical assignment; the moments are finite because every power of the statistic is
  integrable (proved in an imported module), and no exponential moment is assumed.
* **Moment-defined cumulants.** The cumulants are the moment-defined `cumulantVector`;
  the system is proved for them, not for derivatives of a cumulant generating function.

## Scope

Only the system is proved. Its solution by `(I − M)⁻¹` is left to the invertibility statements
elsewhere, and the sources are not evaluated here. The central form of the fourth cumulant is stated
for a single real function under a probability measure, not read on the derivation law.

## Tags

cumulant, branching process, law of total cumulance, partition source, mean matrix
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace PricedGrammars

open SetPartition

/-! ### The partition formulas as set-function logarithms -/

section Bridges

/-- The moment–cumulant partition formula over a finite index type is the partition logarithm
at the whole index set. -/
lemma cumulantOfMoments_eq_logSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mom : Finset ι → ℝ) : cumulantOfMoments mom = SetPartition.logSum mom Finset.univ := by
  rw [cumulantOfMoments_eq, SetPartition.logSum, ← SetPartition.sum_finpartition_eq]

/-- The `k`-th cumulant is the partition logarithm of the moment set function over `k` points. -/
lemma cumulant_eq_logSum {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (X : Ω → ℝ) (μ : Measure Ω) :
    cumulant k X μ = SetPartition.logSum (SetPartition.momentSet μ X) (Finset.univ : Finset (Fin k))
        := by
  rw [cumulant_eq, jointCumulant_eq, cumulantOfMoments_eq_logSum]
  rfl

/-- **The cumulant read on a set of copies**: the partition logarithm of the moment set function
at any finite set `C` of copies is the cumulant of order `|C|`. -/
lemma logSum_momentSet {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [DecidableEq ι]
    (X : Ω → ℝ) (μ : Measure Ω) (C : Finset ι) :
    SetPartition.logSum (SetPartition.momentSet μ X) C = cumulant C.card X μ := by
  rw [cumulant_eq_logSum]
  set e : Fin C.card ↪ ι := C.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hC : (Finset.univ : Finset (Fin C.card)).map e = C := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact (C.equivFin.symm i).2
    · intro hx
      exact ⟨C.equivFin ⟨x, hx⟩, by simp⟩
  have hmap := SetPartition.logSum_map e (SetPartition.momentSet μ X) Finset.univ
  rw [hC] at hmap
  rw [hmap]
  refine SetPartition.logSum_congr fun t _ _ => ?_
  rw [SetPartition.momentSet, SetPartition.momentSet]
  simp only [Finset.prod_map]

end Bridges

/-! ### The fourth cumulant in central form -/

section FourthCumulant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- The fourth central moment in raw moments, for a real function with integrable powers up to
four under a probability measure. -/
theorem integral_sub_pow_four_eq (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 4 ∂μ = ∫ ω, X ω ^ 4 ∂μ - 4 * c * ∫ ω, X ω ^ 3 ∂μ +
      6 * c ^ 2 * ∫ ω, X ω ^ 2 ∂μ - 4 * c ^ 3 * ∫ ω, X ω ^ 1 ∂μ + c ^ 4 := by
  have h1 := hX 1 (by norm_num)
  have h2 := hX 2 (by norm_num)
  have h3 := hX 3 (by norm_num)
  have h4 := hX 4 (by norm_num)
  have e : (fun ω => (X ω - c) ^ 4) = fun ω => X ω ^ 4 - 4 * c * X ω ^ 3 + 6 * c ^ 2 * X ω ^ 2 -
      4 * c ^ 3 * X ω ^ 1 + c ^ 4 := by
    funext ω; ring
  rw [e, integral_add (f := fun ω => X ω ^ 4 - 4 * c * X ω ^ 3 + 6 * c ^ 2 * X ω ^ 2 -
      4 * c ^ 3 * X ω ^ 1) (((h4.sub (h3.const_mul _)).add (h2.const_mul _)).sub
      (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω => X ω ^ 4 - 4 * c * X ω ^ 3 + 6 * c ^ 2 * X ω ^ 2)
      ((h4.sub (h3.const_mul _)).add (h2.const_mul _)) (h1.const_mul _),
    integral_add (f := fun ω => X ω ^ 4 - 4 * c * X ω ^ 3) (h4.sub (h3.const_mul _))
      (h2.const_mul _),
    integral_sub (f := fun ω => X ω ^ 4) h4 (h3.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const]
  simp

/-- The second central moment in raw moments, for a real function with integrable powers up to four
under a probability measure. -/
theorem integral_sub_sq_eq (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ - 2 * c * ∫ ω, X ω ^ 1 ∂μ + c ^ 2 := by
  have h1 := hX 1 (by norm_num)
  have h2 := hX 2 (by norm_num)
  have e : (fun ω => (X ω - c) ^ 2) = fun ω => X ω ^ 2 - 2 * c * X ω ^ 1 + c ^ 2 := by
    funext ω; ring
  rw [e, integral_add (f := fun ω => X ω ^ 2 - 2 * c * X ω ^ 1) (h2.sub (h1.const_mul _))
      (integrable_const _), integral_sub (f := fun ω => X ω ^ 2) h2 (h1.const_mul _),
    integral_const_mul, integral_const]
  simp

/-- **The fourth cumulant in central form**: for a real function with integrable powers up to four
under a probability measure, `κ₄ = 𝔼(X − 𝔼X)⁴ − 3·(𝔼(X − 𝔼X)²)²`. -/
theorem cumulant_four_eq (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ) :
    cumulant 4 X μ = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 4 ∂μ -
      3 * (∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ) ^ 2 := by
  have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [integral_sub_pow_four_eq hX, integral_sub_sq_eq hX, cumulant_eq_logSum, hu4,
    SetPartition.logSum_quad _ (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  simp (disch := decide) only [SetPartition.momentSet, Finset.prod_insert,
    Finset.prod_singleton]
  have e1 : ∫ ω, X ω ^ 1 ∂μ = ∫ ω, X ω ∂μ := by simp
  have e2 : ∫ ω, X ω ^ 2 ∂μ = ∫ ω, X ω * X ω ∂μ := by congr 1; funext ω; ring
  have e3 : ∫ ω, X ω ^ 3 ∂μ = ∫ ω, X ω * (X ω * X ω) ∂μ := by congr 1; funext ω; ring
  have e4 : ∫ ω, X ω ^ 4 ∂μ = ∫ ω, X ω * (X ω * (X ω * X ω)) ∂μ := by
    congr 1; funext ω; ring
  rw [e1, e2, e3, e4]
  ring

/-- **The third absolute central moment from the fourth cumulant**: for a real function with
integrable powers up to four under a probability measure, with variance `σ² > 0`,
`𝔼|X − 𝔼X|³ ≤ σ³·√(3 + κ₄/σ⁴)`. -/
theorem integral_abs_sub_pow_three_le_cumulant_four
    (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ = σ ^ 2) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ 3 ∂μ ≤ σ ^ 3 * √(3 + cumulant 4 X μ / σ ^ 4) := by
  set m := ∫ ω', X ω' ∂μ
  set B := ∫ ω, (X ω - m) ^ 4 ∂μ
  have hκ : cumulant 4 X μ = B - 3 * (σ ^ 2) ^ 2 := by rw [cumulant_four_eq hX, hvar]
  have hσ4 : 0 < σ ^ 4 := by positivity
  have hB3 : 3 + cumulant 4 X μ / σ ^ 4 = B / σ ^ 4 := by
    rw [hκ]; field_simp; ring
  have h1 := hX 1 (by norm_num)
  have h2 := hX 2 (by norm_num)
  have h3 := hX 3 (by norm_num)
  have h4 := hX 4 (by norm_num)
  have i2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have e : (fun ω => (X ω - m) ^ 2) = fun ω => X ω ^ 2 - 2 * m * X ω ^ 1 + m ^ 2 := by
      funext ω; ring
    rw [e]; exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  have i4 : Integrable (fun ω => (X ω - m) ^ 4) μ := by
    have e : (fun ω => (X ω - m) ^ 4) = fun ω => X ω ^ 4 - 4 * m * X ω ^ 3 +
        6 * m ^ 2 * X ω ^ 2 - 4 * m ^ 3 * X ω ^ 1 + m ^ 4 := by
      funext ω; ring
    rw [e]
    exact ((((h4.sub (h3.const_mul _)).add (h2.const_mul _)).sub (h1.const_mul _)).add
      (integrable_const _))
  have hBσ : σ ^ 4 ≤ B := by
    have hle : ∫ ω, (2 * σ ^ 2 * (X ω - m) ^ 2 - σ ^ 4) ∂μ ≤ B :=
      integral_mono ((i2.const_mul _).sub (integrable_const _)) i4 fun ω => by
        nlinarith [sq_nonneg ((X ω - m) ^ 2 - σ ^ 2)]
    rw [integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul, hvar,
      integral_const] at hle
    simp only [probReal_univ, smul_eq_mul, one_mul] at hle
    nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le hσ4 hBσ
  obtain ⟨b, hb⟩ : ∃ b, b = √B := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ Real.sqrt_pos.2 hBpos
  have hbb : b ^ 2 = B := hb ▸ Real.sq_sqrt hBpos.le
  have hpow : ∀ ω, (X ω - m) ^ 2 = |X ω - m| ^ 2 ∧ (X ω - m) ^ 4 = |X ω - m| ^ 4 := fun ω =>
    ⟨(sq_abs _).symm, (Even.pow_abs ⟨2, rfl⟩ _).symm⟩
  have hXm : AEStronglyMeasurable X μ := by simpa using h1.aestronglyMeasurable
  have i3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    refine (i2.add i4).mono'
      ((continuous_abs.comp_aestronglyMeasurable (hXm.sub aestronglyMeasurable_const)).pow 3)
      (Filter.Eventually.of_forall fun ω => ?_)
    have ha := abs_nonneg (X ω - m)
    change ‖|X ω - m| ^ 3‖ ≤ (X ω - m) ^ 2 + (X ω - m) ^ 4
    rw [Real.norm_eq_abs, abs_pow, abs_abs, (hpow ω).1, (hpow ω).2]
    nlinarith [mul_nonneg (sq_nonneg |X ω - m|) (sq_nonneg (|X ω - m| - 1)), pow_nonneg ha 3]
  have hmono : ∫ ω, 2 * σ * b * |X ω - m| ^ 3 ∂μ ≤
      ∫ ω, (B * (X ω - m) ^ 2 + σ ^ 2 * (X ω - m) ^ 4) ∂μ :=
    integral_mono (i3.const_mul _) ((i2.const_mul _).add (i4.const_mul _)) fun ω => by
      change 2 * σ * b * |X ω - m| ^ 3 ≤ B * (X ω - m) ^ 2 + σ ^ 2 * (X ω - m) ^ 4
      rw [(hpow ω).1, (hpow ω).2, ← hbb]
      nlinarith [sq_nonneg (b * |X ω - m| - σ * |X ω - m| ^ 2)]
  rw [integral_const_mul, integral_add (f := fun ω => B * (X ω - m) ^ 2) (i2.const_mul _)
    (i4.const_mul _), integral_const_mul, integral_const_mul, hvar] at hmono
  have hgoal : √(3 + cumulant 4 X μ / σ ^ 4) = b / σ ^ 2 := by
    rw [hB3, Real.sqrt_div' _ hσ4.le, show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), hb]
  rw [hgoal, show σ ^ 3 = σ * σ ^ 2 by ring, mul_assoc,
    mul_div_cancel₀ _ (by positivity : σ ^ 2 ≠ 0)]
  have hσb : 0 < 2 * σ * b := mul_pos (mul_pos two_pos hσ) hb0
  have hrhs : B * σ ^ 2 + σ ^ 2 * B = 2 * σ * b * (σ * b) := by rw [← hbb]; ring
  rw [hrhs] at hmono
  exact le_of_mul_le_mul_left hmono hσb

end FourthCumulant

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The row joint cumulant is the partition logarithm of the row moments at the whole index set.
-/
lemma rowJointCumulant_eq_logSum (Q : G.ProdFun) (R : V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → G.Production R → ℝ) :
    G.rowJointCumulant Q R g =
      SetPartition.logSum (fun B => G.pricedAvg Q R fun p => ∏ i ∈ B, g i p) Finset.univ :=
  cumulantOfMoments_eq_logSum _

/-- **The term of a set partition as a partition logarithm over its blocks**: the partition
logarithm, over the subcollections `D` of the blocks of `π`, of the row moments
`⟨Π_{C∈D} q_{|C|}⟩_R` of the block quantities. -/
lemma partitionTerm_eq_logSum (Q y : G.ProdFun) (U : ℕ → G.ProdFun) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (R : V) :
    G.partitionTerm Q y U π R =
      SetPartition.logSum (fun D : Finset (Finset (Fin k)) =>
        G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) π.parts := by
  rw [partitionTerm_eq, rowJointCumulant_eq_logSum]
  have hmap := SetPartition.logSum_map (Function.Embedding.subtype (· ∈ π.parts))
    (fun D : Finset (Finset (Fin k)) =>
      G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) Finset.univ
  rw [Finset.univ_eq_attach, Finset.attach_map_val] at hmap
  rw [hmap, Finset.univ_eq_attach]
  refine SetPartition.logSum_congr fun t _ _ => ?_
  simp only [Finset.prod_map, Function.Embedding.subtype_apply]

/-- **The partition source as a sum of partition logarithms**: at order `k`, the sum over the
set partitions `P` of `k` points with at least two blocks of the partition logarithm, over the
subcollections of blocks, of the row moments of the block quantities. -/
lemma partitionSourceOf_eq_sum_blockSets (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (k : ℕ)
    (R : V) :
    G.partitionSourceOf Q y U k R =
      ∑ P ∈ (SetPartition.blockSets (Finset.univ : Finset (Fin k))).filter (fun P => 2 ≤ P.card),
        SetPartition.logSum (fun D : Finset (Finset (Fin k)) =>
          G.pricedAvg Q R fun p => ∏ C ∈ D, G.blockQuantity y U C.card R p) P := by
  rw [partitionSourceOf_apply, Finset.sum_filter, Finset.sum_filter]
  simp_rw [partitionTerm_eq_logSum]
  exact SetPartition.sum_finpartition_eq _ fun P => if 2 ≤ P.card then SetPartition.logSum _ P else
      0

section Law

variable {G} [DecidableEq V] {Q : G.ProdFun}

/-- The cumulant of order one of the statistic is its mean. Here `Q` is proper. -/
lemma cumulantVector_one (hQ : G.IsProperLaw Q) (f : G.ProdFun) :
    G.cumulantVector Q hQ f 1 = G.statMean Q hQ f := by
  funext R
  rw [cumulantVector_apply, cumulant_eq_logSum, Finset.univ_unique, Fin.default_eq_zero,
    SetPartition.logSum_singleton, SetPartition.momentSet]
  simp only [Finset.prod_singleton]
  rfl

/-- **The moments of the statistic split at the root.** At subcritical proper rows on a
skeleton, the mixed moment of `|B|` copies of the statistic from `R` is the
`Q(p|R)`-average, over the root production `p`, of the partition exponential at `B` of the block
quantities of `p`: `y_p` on a singleton, `U_j(p)` on a block of size `j ≥ 2`. -/
theorem momentSet_eq_sum_expSum (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (f : G.ProdFun) (R : V) {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    SetPartition.momentSet (G.derivationMeasure Q hQ R) (fun τ => τ.pathStat f) B =
      ∑ p, Q R p * SetPartition.expSum (fun C => G.blockQuantity (G.condStat Q hQ f)
        (G.offspringAggregate Q hQ f) C.card R p) B := by
  have hint := (statistic_moment_system hQ hsub f f).1
  have hB : Integrable (fun τ : G.Derivation R => ∏ _i ∈ B, τ.pathStat f)
      (G.derivationMeasure Q hQ R) := by
    simp only [Finset.prod_const]
    exact hint R B.card
  rw [SetPartition.momentSet, integral_derivationMeasure_eq_sum hQ hsub _ hB]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hprob : ∀ z : Σ S : V, Fin (G.mult R p S),
      IsProbabilityMeasure (G.derivationMeasure Q hQ z.1) := fun z =>
    isProbabilityMeasure_derivationMeasure hQ hsub z.1
  have key := SetPartition.integral_prod_const_add_sum (fun z : Σ S : V, Fin (G.mult R p S) =>
      G.derivationMeasure Q hQ z.1) (fun z (τ : G.Derivation z.1) => τ.pathStat f)
    (fun z => measurable_of_countable _) (fun z n => hint z.1 n) (f R p) B
  have hnode : ∀ c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1,
      (assembleNode p c).pathStat f = f R p + ∑ z, (c z).pathStat f := fun c => by
    rw [assembleNode, Derivation.pathStat_node]
  simp_rw [hnode]
  rw [offspringMeasure, key.2]
  refine SetPartition.expSum_congr fun C _ hC => ?_
  rw [Finset.sum_sigma_eq_sum_nsmul (G.mult R p) fun S =>
    SetPartition.logSum (SetPartition.momentSet (G.derivationMeasure Q hQ S) (fun τ : G.Derivation S
        => τ.pathStat f)) C]
  simp_rw [logSum_momentSet]
  by_cases h1 : C.card = 1
  · rw [SetPartition.constCumulant, if_pos h1, h1, blockQuantity_one, condStat_apply, prodCharge,
      ← cumulantVector_one hQ f]
    rfl
  · rw [SetPartition.constCumulant, if_neg h1, zero_add, blockQuantity_of_ne_one _ _ _ h1,
      offspringAggregate_apply]
    rfl

/-- **The cumulant as a sum over set partitions of row cumulants** (the law of total cumulance
at the root). At subcritical proper rows on a skeleton, the cumulant of order
`k ≥ 1` of the statistic from `R` is the sum, over the set partitions `P` of `k` points, of the
row joint cumulant (partition logarithm over the subcollections of blocks) of the block
quantities of the blocks of `P`. -/
theorem cumulantVector_eq_sum_blockSets (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (f : G.ProdFun) {k : ℕ} (hk : 1 ≤ k) (R : V) :
    G.cumulantVector Q hQ f k R =
      ∑ P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin k)),
        SetPartition.logSum (fun D : Finset (Finset (Fin k)) => G.pricedAvg Q R fun p =>
          ∏ C ∈ D, G.blockQuantity (G.condStat Q hQ f) (G.offspringAggregate Q hQ f) C.card R p) P
    := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [cumulantVector_apply, cumulant_eq_logSum,
    SetPartition.logSum_congr fun B _ _ => momentSet_eq_sum_expSum hQ hsub f R B,
    SetPartition.logSum_mixture Finset.univ (Q R) _ hne]
  rfl

/-- The row average of the offspring aggregate of order `j` is the mean matrix applied to the
cumulant vector of order `j`. Here the rows `Q` are proper. -/
lemma pricedAvg_offspringAggregate (hQ : G.IsProperLaw Q) (f : G.ProdFun) (j : ℕ) (R : V) :
    G.pricedAvg Q R (G.offspringAggregate Q hQ f j R) =
      (G.meanMatrix Q *ᵥ G.cumulantVector Q hQ f j) R := by
  simp only [pricedAvg, offspringAggregate_apply, Matrix.mulVec, dotProduct, meanMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The cumulant system at every order.** At subcritical proper rows `Q` on a skeleton,
for every real statistic `f` and every order `k ≥ 2`, the cumulant vector of order `k`
solves `(I − M)·cum_k = b_k`, with `M` the mean matrix of the rows and `b_k` the partition
source: the sum over the set partitions of `k` points into at least two blocks of the row joint
cumulants of the block quantities. -/
theorem one_sub_meanMatrix_mulVec_cumulantVector (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) {k : ℕ} (hk : 2 ≤ k) :
    (1 - G.meanMatrix Q) *ᵥ G.cumulantVector Q hQ f k = G.partitionSource Q hQ f k := by
  funext R
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set rowMom : Finset (Finset (Fin k)) → ℝ := fun D => G.pricedAvg Q R fun p =>
    ∏ C ∈ D, G.blockQuantity (G.condStat Q hQ f) (G.offspringAggregate Q hQ f) C.card R p
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_iff_eq_add,
    cumulantVector_eq_sum_blockSets hQ hsub f (by omega) R,
    ← Finset.sum_filter_add_sum_filter_not _ (fun P => 2 ≤ P.card)]
  congr 1
  · rw [partitionSource_eq, partitionSourceOf_apply, Finset.sum_filter, Finset.sum_filter]
    simp_rw [partitionTerm_eq_logSum]
    exact (SetPartition.sum_finpartition_eq _ fun P => if 2 ≤ P.card then SetPartition.logSum rowMom
        P else 0).symm
  · have hfil : (SetPartition.blockSets (Finset.univ : Finset (Fin k))).filter (fun P => ¬ 2
        ≤ P.card) =
        {{Finset.univ}} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_singleton, not_le]
      constructor
      · rintro ⟨hP, hc⟩
        have hpos : 0 < P.card := Finset.card_pos.mpr (SetPartition.nonempty_of_mem_blockSets hne
            hP)
        exact ((SetPartition.mem_blockSets_card_one).mp ⟨hP, by omega⟩).2
      · rintro rfl
        exact ⟨((SetPartition.mem_blockSets_card_one).mpr ⟨hne, rfl⟩).1, by simp⟩
    rw [hfil, Finset.sum_singleton, SetPartition.logSum_singleton, ← pricedAvg_offspringAggregate]
    simp only [Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]
    rw [G.blockQuantity_of_ne_one _ _ (by omega)]

end Law

end Skeleton

end PricedGrammars
