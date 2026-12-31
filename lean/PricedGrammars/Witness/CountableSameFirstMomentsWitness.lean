/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ClassDLimitTheorems
public import PricedGrammars.Countable.ClassDSizeTail
public import PricedGrammars.Countable.LeastShareScale
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.Probability.GaltonWatson.Process
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.OneClassGenerations
import PricedGrammars.Countable.ThresholdRate

/-!
# Witness: one mean matrix and one charge per node, two second moments, two Kolmogorov limits

On the one-rule skeleton `R → ε | ⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩⟨R⟩`
(`CountableSkeleton.SameFirstMomentsWitness.refCountSkeleton`) two critical laws:

* `twoChildLaw`: `ε` and `⟨R⟩⟨R⟩` with probability `1/2` each;
* `oneOrThreeChildLaw`: `ε` with probability `1/2`, `⟨R⟩` and `⟨R⟩⟨R⟩⟨R⟩` with `1/4` each.

Both have mean one, so one mean matrix, and at the unit charge both have the charge per node one.
Hence their families have the same share scale at every vector
(`CountableSkeleton.shareScale_lawFamily_eq_of_meanMatrix_eq_of_chargePerNode_eq`) and their
least share scales over the positive charges agree (both are the local rate of the one mean
matrix). Their pair means `B = 𝔼 Σ_{i<j} 1` differ (`1/2` and `3/4`), and so do their
Kolmogorov limits: under the law of the derivation tree, `n·ℙ(a node at depth n) → 2` and `4/3`.
Both laws are in class D, and Kolmogorov's estimate of class D gives the same limits.

## Main definitions

* `CountableSkeleton.SameFirstMomentsWitness.refCountSkeleton` — the one-rule skeleton, productions
  `Fin 4`, production `p` with `p` references to the rule.
* `CountableSkeleton.SameFirstMomentsWitness.refCountLaw` — the law on it given by a real row.
* `CountableSkeleton.SameFirstMomentsWitness.twoChildLaw`,
  `CountableSkeleton.SameFirstMomentsWitness.oneOrThreeChildLaw` — the two laws.

## Main results

* `CountableSkeleton.SameFirstMomentsWitness.sameFirstMoments_differentKolmogorovLimits` — the
  two laws have one mean matrix, one charge per node at the unit charge, equal share scales along
  their families at every vector, equal least share scales over the positive charges; pair means
  `1/2` and `3/4`; Kolmogorov limits `2` and `4/3` on the derivation tree; both laws in class D,
  with `ρ_pf = 1`, `B = (1/2)·v^pf`, `(3/4)·v^pf` and the class-D Kolmogorov limits `2`, `4/3`.
* `CountableSkeleton.SameFirstMomentsWitness.isClassD_refCountLaw` — every row law of mean one on
  `refCountSkeleton` with positive probability at `ε` is in class D (zero entries allowed);
  `CountableSkeleton.SameFirstMomentsWitness.kolmogorov_refCountLaw` — its class-D Kolmogorov limit
  is `1/sq(𝟙)`.

## Modeling decisions

* The skeleton has finitely many productions at every rule (four productions); the laws have zero
  entries (`⟨R⟩` and `⟨R⟩⟨R⟩⟨R⟩` under `twoChildLaw`, `⟨R⟩⟨R⟩` under `oneOrThreeChildLaw`). "One
  mean matrix and one charge per node" is read as equal mean matrices and equal charges per node at
  one charge, the unit charge.
* `B` is `CountableSkeleton.pairMean` at the vector `1` (on one rule the Perron vectors are
  constant). The class-D constant `CountableSkeleton.IsClassD.halfVariance` is `⟨u^pf, sq(v^pf)⟩`
  with `⟨u^pf, v^pf⟩ = 1`; it scales with the chosen `v^pf` (here `B = sq(𝟙)·v^pf`), while the
  Kolmogorov limit `v^pf/B` does not.
* The Kolmogorov limit is read on the law of the derivation tree through
  `CountableSkeleton.IsLumpable.map_productionArrayLaw_card_generation` and the one-type
  theorem `GaltonWatson.tendsto_mul_measure_generationSize_pos_critical` (`2/σ²`, `σ² = 2B`).

## Scope

One skeleton, two laws. Only `B` and the Kolmogorov limits are shown to differ; the other
second-moment readings (the Yaglom limit, the size tail, the variance of a martingale limit, the
finishing probabilities off criticality, the subcritical constant) are not computed for this pair.

## Tags

witness, countable skeleton, mean matrix, charge per node, share scale, second moment, Kolmogorov,
class D
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MeasureTheory Filter Topology MarkedGaltonWatson Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace SameFirstMomentsWitness

open scoped ProductionSpace

/-- **The one-rule skeleton** `R → ε | ⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩⟨R⟩`: productions `Fin 4`, production
`p` with `p` references to the rule. -/
abbrev refCountSkeleton : CountableSkeleton Unit where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := ⟨0⟩
  mult _ p := Finsupp.single () (p : ℕ)

theorem refCount_refCountSkeleton (p : Fin 4) : refCountSkeleton.refCount (R := ()) p = p := by
  simp [refCount, Finsupp.degree_single]

/-- **The law given by a real row** `r` on the four productions (nonnegative, summing to one). -/
def refCountLaw (r : Fin 4 → ℝ) (hr : ∀ p, 0 ≤ r p) (h1 : ∑ p, r p = 1) : refCountSkeleton.ProperLaw
    :=
  ⟨fun _ => ⟨fun p => ENNReal.ofReal (r p), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => hr p, h1, ENNReal.ofReal_one]⟩⟩

variable {r : Fin 4 → ℝ} {hr : ∀ p, 0 ≤ r p} {h1 : ∑ p, r p = 1}

theorem refCountLaw_rows (p : Fin 4) : (refCountLaw r hr h1).rows () p = ENNReal.ofReal (r p) := rfl

/-- The mean of the law given by a row is `Σ_p r_p·p`. -/
theorem meanMatrix_refCountLaw :
    refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows () () = ENNReal.ofReal (∑ p, r p * p)
        := by
  rw [meanMatrix_apply, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (hr p) p.val.cast_nonneg]
  refine sum_congr rfl fun p _ => ?_
  rw [refCountLaw_rows, ENNReal.ofReal_mul (hr p), ENNReal.ofReal_natCast]
  simp

/-- The pair mean at the vector `1` of the law given by a row is `Σ_p r_p·p(p − 1)/2`. -/
theorem pairMean_refCountLaw :
    refCountSkeleton.pairMean (refCountLaw r hr h1).rows 1 () =
      ENNReal.ofReal (∑ p, r p * ((p : ℕ) * ((p : ℕ) - 1) : ℕ)) / 2 := by
  classical
  rw [pairMean, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (hr p) (Nat.cast_nonneg _)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [refCountLaw_rows, ENNReal.ofReal_mul (hr p), ENNReal.ofReal_natCast]
  congr 1
  rcases Nat.eq_zero_or_pos (p : ℕ) with h | h
  · simp [h]
  · simp [Finsupp.support_single, h.ne']

/-- The real measure of a number of references under the law of the number of references of a row
law. -/
theorem measureReal_map_refCount_refCountLaw (k : ℕ) :
    (((refCountLaw r hr h1).productionMeasure ()).map fun p => refCountSkeleton.refCount p).real {k}
        =
      if h : k < 4 then r ⟨k, h⟩ else 0 := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  split_ifs with h
  · have hpre : (fun p : refCountSkeleton.Production () => refCountSkeleton.refCount p) ⁻¹' {k} =
        {(⟨k, h⟩ : Fin 4)} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, refCount_refCountSkeleton, Fin.ext_iff]
    rw [hpre, ProperLaw.productionMeasure,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hr _)
  · have hpre : (fun p : refCountSkeleton.Production () => refCountSkeleton.refCount p) ⁻¹' {k} = ∅
        := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, refCount_refCountSkeleton,
        Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty, ENNReal.toReal_zero]

theorem measurable_treeSizes_refCountSkeleton :
    Measurable fun (ω : Sample refCountSkeleton.Production) (k : ℕ) =>
      (generation refCountSkeleton.mult k () ω).card :=
  measurable_pi_iff.2 fun k => measurable_to_countable' fun x =>
    MarkedGaltonWatson.filtration.le k _
      (measurableSet_comp_generation_eq measurableChildren_mult k () Finset.card x)

/-- **Kolmogorov's limit on the derivation tree of a critical row law**: for a row of mean one
and second factorial moment `σ² ≠ 0`, `n·ℙ(a node at depth n) → 2/σ²`. -/
theorem tendsto_mul_measure_card_generation_pos {σ : ℝ}
    (hmean : ∑ p, r p * p = 1) (hvar : ∑ p, r p * ((p : ℕ) * ((p : ℕ) - 1) : ℕ) = σ ^ 2)
    (hσ : σ ≠ 0) :
    Tendsto (fun n : ℕ => n * ((refCountLaw r hr h1).productionArrayLaw
      {ω | 0 < (generation refCountSkeleton.mult n () ω).card}).toReal) atTop (𝓝 (2 / σ ^ 2)) := by
  set Q := refCountLaw r hr h1
  set ν := (Q.productionMeasure ()).map fun p => refCountSkeleton.refCount p
  have hP : IsProbabilityMeasure (Q.productionMeasure ()) :=
    ProperLaw.isProbabilityMeasure_productionMeasure Q ()
  have : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (μ := Q.productionMeasure ())
      Measurable.of_discrete.aemeasurable
  set q : ℕ → ℝ := fun k => if h : k < 4 then r ⟨k, h⟩ else 0
  have hq : ∀ k, ν.real {k} = q k := measureReal_map_refCount_refCountLaw
  have hfin : ∀ (f : ℕ → ℝ), (∀ k, 4 ≤ k → f k = 0) → ∀ (g : Fin 4 → ℝ),
      (∀ p : Fin 4, f p = g p) → HasSum f (∑ p, g p) := by
    intro f hf g hg
    have h : HasSum f (∑ k ∈ range 4, f k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => hf k (by simpa using hk)
    convert h using 1
    rw [Fin.sum_univ_four, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, zero_add, ← hg 0, ← hg 1, ← hg 2, ← hg 3]
    rfl
  have hm : HasSum (fun k : ℕ => (k : ℝ) * q k) 1 := by
    rw [← hmean]
    refine hfin _ (fun k hk => by simp [q, not_lt.mpr hk]) _ fun p => ?_
    simp [q, p.isLt, mul_comm]
  have hv : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * q k) (σ ^ 2) := by
    rw [← hvar]
    refine hfin _ (fun k hk => by simp [q, not_lt.mpr hk]) _ fun p => ?_
    simp only [q, p.isLt, dite_true, Fin.eta]
    rcases Nat.eq_zero_or_pos (p : ℕ) with h | h
    · simp [h]
    · rw [Nat.cast_mul, Nat.cast_sub h]
      push_cast
      ring
  have hmap := (show refCountSkeleton.IsLumpable Q.rows fun _ : Unit => () from
    fun R R' _ c => by rw [Subsingleton.elim R R']).map_productionArrayLaw_card_generation
      () () ν rfl
  have hset : ∀ n, Q.productionArrayLaw {ω | 0 < (generation refCountSkeleton.mult n () ω).card} =
      GaltonWatson.offspringArrayLaw ν {ω | 0 < GaltonWatson.generationSize n ω} := fun n => by
    have hS : MeasurableSet {z : ℕ → ℕ | 0 < z n} :=
      measurableSet_lt measurable_const (measurable_pi_apply n)
    rw [show {ω : Sample refCountSkeleton.Production | 0 < (generation refCountSkeleton.mult n ()
        ω).card}
        =
        (fun ω k => (generation refCountSkeleton.mult k () ω).card) ⁻¹' {z | 0 < z n} from rfl,
      ← Measure.map_apply measurable_treeSizes_refCountSkeleton hS, hmap,
      Measure.map_apply (measurable_pi_iff.2 GaltonWatson.measurable_generationSize) hS]
    rfl
  simp_rw [hset]
  exact GaltonWatson.tendsto_mul_measure_generationSize_pos_critical ν hq hm hv hσ

/-! ### Class D -/

theorem meanMatrix_refCountLaw_eq_one (hmean : ∑ p, r p * p = 1) (R S : Unit) :
    refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows R S = 1 := by
  rw [Subsingleton.elim R (), Subsingleton.elim S (), meanMatrix_refCountLaw, hmean,
    ENNReal.ofReal_one]

/-- **The constant Perron vector** of a row law of mean one: `v ≡ 1` at eigenvalue one. -/
def onePerronVector (hmean : ∑ p, r p * p = 1) :
    (refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows).BoundedPerronVector where
  radius := 1
  vec := fun _ => 1
  eq := by
    funext i
    simp [NonnegKernel.smul_apply, tsum_fintype, meanMatrix_refCountLaw_eq_one hmean]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **A row law of mean one with `ε` charged is in class D**: irreducible, `v ≡ 1` at eigenvalue
one, at most three references per production, the finishing floor `r_ε` at height one, and the
Doeblin condition (Dn) at the one rule. Zero entries of the row are allowed. -/
theorem isClassD_refCountLaw (hmean : ∑ p, r p * p = 1) (h0 : 0 < r 0) :
    refCountSkeleton.IsClassD (refCountLaw r hr h1).rows := by
  have hM := meanMatrix_refCountLaw_eq_one (hr := hr) (h1 := h1) hmean
  refine ⟨fun i j => Relation.TransGen.single (by rw [hM]; exact one_ne_zero),
    ⟨onePerronVector hmean⟩, ⟨3, fun _ p => ?_⟩, ⟨1, ENNReal.ofReal (r 0),
      ENNReal.ofReal_pos.2 h0, fun R => ?_⟩, 1, 1, PMF.pure (), ?_⟩
  · rw [refCount_refCountSkeleton]; exact Nat.lt_succ_iff.mp p.isLt
  · rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
    refine le_trans ?_ (ENNReal.le_tsum (0 : Fin 4))
    change ENNReal.ofReal (r 0) ≤ ENNReal.ofReal (r 0) *
      (Finsupp.single () 0).prod (fun S k => (0 : Unit → ℝ≥0∞) S ^ k)
    rw [Finsupp.single_zero, Finsupp.prod_zero_index, mul_one]
  · rw [NonnegKernel.isDoeblin_pure_iff]
    exact ⟨le_rfl, one_pos, fun i => by rw [pow_one, hM]⟩

/-- **Kolmogorov's estimate of class D on a row law of mean one.** For any class-D witness `hD`
of the law: `ρ_pf = 1`; `B = sq(𝟙)·v^pf` (the class-D constant `B` scales with the chosen
`v^pf`); and `n·(1 − Q(height ≤ n)) → 1/sq(𝟙)` uniformly, `sq(𝟙)` the pair mean at `𝟙`. -/
theorem kolmogorov_refCountLaw (hmean : ∑ p, r p * p = 1)
    (hD : refCountSkeleton.IsClassD (refCountLaw r hr h1).rows) :
    hD.perronVector.radius = 1 ∧
      hD.halfVariance = refCountSkeleton.pairMean (refCountLaw r hr h1).rows 1 ()
          * hD.perronVector.vec ()
          ∧
      TendstoUniformly (fun (n : ℕ) R => (n : ℝ) *
          (1 - (refCountSkeleton.heightMass (refCountLaw r hr h1).rows n R).toReal))
        (fun _ => 1 / (refCountSkeleton.pairMean (refCountLaw r hr h1).rows 1 ()).toReal) atTop
            := by
  obtain ⟨-, -, hu1, -, -, hP, -⟩ := hD.perronTriple
  have hρ : hD.perronVector.radius = 1 := ((hP (onePerronVector hmean)).1).symm
  set v := hD.perronVector.vec ()
  have hv : hD.perronVector.vec = v • (1 : Unit → ℝ≥0∞) := by
    funext R; rw [Subsingleton.elim R ()]; simp [v]
  have huv : hD.leftPerronVector () * v = 1 := by
    rw [tsum_fintype, Fintype.sum_unique] at hu1; exact hu1
  have hB : hD.halfVariance = refCountSkeleton.pairMean (refCountLaw r hr h1).rows 1 () * v := by
    rw [IsClassD.halfVariance, tsum_fintype, Fintype.sum_unique, hv, pairMean_smul]
    change hD.leftPerronVector () * (v ^ 2 * _) = _
    rw [sq, ← mul_assoc, ← mul_assoc, huv, one_mul, mul_comm]
  refine ⟨hρ, hB, ?_⟩
  have h := hD.kolmogorov_estimate hρ
  have hv0 : v.toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(hD.perronVector.vec_pos ()).ne', hD.perronVector.vec_ne_top ()⟩
  convert h using 1
  funext R
  rw [Subsingleton.elim R (), hB, ENNReal.toReal_mul, div_mul_eq_div_div_swap, div_self hv0]

/-- The row of `twoChildLaw`: `ε` and `⟨R⟩⟨R⟩` with `1/2` each. -/
def twoChildRow : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 0

/-- The row of `oneOrThreeChildLaw`: `ε` with `1/2`, `⟨R⟩` and `⟨R⟩⟨R⟩⟨R⟩` with `1/4` each. -/
def oneOrThreeChildRow : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 0
  | 3 => 1 / 4

theorem twoChildRow_nonneg (p : Fin 4) : 0 ≤ twoChildRow p := by
  fin_cases p <;> norm_num [twoChildRow]

theorem oneOrThreeChildRow_nonneg (p : Fin 4) : 0 ≤ oneOrThreeChildRow p := by
  fin_cases p <;> norm_num [oneOrThreeChildRow]

theorem sum_twoChildRow : ∑ p, twoChildRow p = 1 := by
  norm_num [Fin.sum_univ_four, twoChildRow]

theorem sum_oneOrThreeChildRow : ∑ p, oneOrThreeChildRow p = 1 := by
  norm_num [Fin.sum_univ_four, oneOrThreeChildRow]

/-- **The law** `ε`, `⟨R⟩⟨R⟩` with probability `1/2` each. -/
def twoChildLaw : refCountSkeleton.ProperLaw := refCountLaw twoChildRow twoChildRow_nonneg
    sum_twoChildRow

/-- **The law** `ε` with probability `1/2`, `⟨R⟩` and `⟨R⟩⟨R⟩⟨R⟩` with `1/4` each. -/
def oneOrThreeChildLaw : refCountSkeleton.ProperLaw :=
  refCountLaw oneOrThreeChildRow oneOrThreeChildRow_nonneg sum_oneOrThreeChildRow

theorem meanMatrix_twoChildLaw_eq :
    refCountSkeleton.meanMatrix twoChildLaw.rows = refCountSkeleton.meanMatrix
        oneOrThreeChildLaw.rows
        := by
  funext R S
  rw [show R = () from rfl, show S = () from rfl, twoChildLaw, oneOrThreeChildLaw,
    meanMatrix_refCountLaw, meanMatrix_refCountLaw]
  norm_num [Fin.sum_univ_four, twoChildRow, oneOrThreeChildRow]

theorem pairMean_twoChildLaw :
    refCountSkeleton.pairMean twoChildLaw.rows 1 () = ENNReal.ofReal (1 / 2) := by
  rw [twoChildLaw, pairMean_refCountLaw, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [Fin.sum_univ_four, twoChildRow]

theorem pairMean_oneOrThreeChildLaw :
    refCountSkeleton.pairMean oneOrThreeChildLaw.rows 1 () = ENNReal.ofReal (3 / 4) := by
  rw [oneOrThreeChildLaw, pairMean_refCountLaw, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [Fin.sum_univ_four, oneOrThreeChildRow]

/-- **One mean matrix and one charge per node, two second moments, two Kolmogorov limits, in class
D.** The two laws have the same mean matrix and, at the unit charge, the same charge per node; so
their families have the same share scale at every vector, and their least share scales over the
positive charges agree. Their pair means are `1/2` and `3/4`; under the law of the derivation tree
`n·ℙ(a node at depth n)` tends to `2` and to `4/3`. Both laws are in class D, and for every
class-D witness: `ρ_pf = 1`, `B = (1/2)·v^pf` resp. `(3/4)·v^pf`, and Kolmogorov's estimate of
class D reads `n·(1 − Q(height ≤ n)) → 2` resp. `4/3`, uniformly. -/
theorem sameFirstMoments_differentKolmogorovLimits :
    refCountSkeleton.meanMatrix twoChildLaw.rows = refCountSkeleton.meanMatrix
        oneOrThreeChildLaw.rows ∧
      refCountSkeleton.chargePerNode refCountSkeleton.unitCharge twoChildLaw.rows =
        refCountSkeleton.chargePerNode refCountSkeleton.unitCharge oneOrThreeChildLaw.rows ∧
      (∀ y, refCountSkeleton.shareScale (refCountSkeleton.lawFamily refCountSkeleton.unitCharge
          twoChildLaw
          y) =
        refCountSkeleton.shareScale (refCountSkeleton.lawFamily refCountSkeleton.unitCharge
            oneOrThreeChildLaw y)) ∧
      refCountSkeleton.leastShareScale refCountSkeleton.positiveChargeClass twoChildLaw.rows =
        refCountSkeleton.leastShareScale refCountSkeleton.positiveChargeClass
            oneOrThreeChildLaw.rows ∧
      refCountSkeleton.pairMean twoChildLaw.rows 1 () = ENNReal.ofReal (1 / 2) ∧
      refCountSkeleton.pairMean oneOrThreeChildLaw.rows 1 () = ENNReal.ofReal (3 / 4) ∧
      Tendsto (fun n : ℕ => n * (twoChildLaw.productionArrayLaw
        {ω | 0 < (generation refCountSkeleton.mult n () ω).card}).toReal) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ => n * (oneOrThreeChildLaw.productionArrayLaw
        {ω | 0 < (generation refCountSkeleton.mult n () ω).card}).toReal) atTop (𝓝 (4 / 3)) ∧
      refCountSkeleton.IsClassD twoChildLaw.rows ∧ refCountSkeleton.IsClassD oneOrThreeChildLaw.rows
          ∧
      (∀ hD : refCountSkeleton.IsClassD twoChildLaw.rows, hD.perronVector.radius = 1 ∧
        hD.halfVariance = ENNReal.ofReal (1 / 2) * hD.perronVector.vec () ∧
        TendstoUniformly (fun (n : ℕ) R => (n : ℝ) *
          (1 - (refCountSkeleton.heightMass twoChildLaw.rows n R).toReal)) (fun _ => 2) atTop) ∧
      ∀ hD : refCountSkeleton.IsClassD oneOrThreeChildLaw.rows, hD.perronVector.radius = 1 ∧
        hD.halfVariance = ENNReal.ofReal (3 / 4) * hD.perronVector.vec () ∧
        TendstoUniformly (fun (n : ℕ) R => (n : ℝ) *
          (1 - (refCountSkeleton.heightMass oneOrThreeChildLaw.rows n R).toReal)) (fun _ => 4 / 3)
          atTop := by
  have hM := meanMatrix_twoChildLaw_eq
  have hd : refCountSkeleton.chargePerNode refCountSkeleton.unitCharge twoChildLaw.rows =
      refCountSkeleton.chargePerNode refCountSkeleton.unitCharge oneOrThreeChildLaw.rows := by
    rw [chargePerNode_unitCharge, chargePerNode_unitCharge]
  have hm2 : ∑ p, twoChildRow p * p = 1 := by norm_num [Fin.sum_univ_four, twoChildRow]
  have hm3 : ∑ p, oneOrThreeChildRow p * p = 1 := by
    norm_num [Fin.sum_univ_four, oneOrThreeChildRow]
  have hD2 : refCountSkeleton.IsClassD twoChildLaw.rows :=
    isClassD_refCountLaw hm2 (by norm_num [twoChildRow])
  have hD3 : refCountSkeleton.IsClassD oneOrThreeChildLaw.rows :=
    isClassD_refCountLaw hm3 (by norm_num [oneOrThreeChildRow])
  refine ⟨hM, hd, shareScale_lawFamily_eq_of_meanMatrix_eq_of_chargePerNode_eq hM hd, ?_,
    pairMean_twoChildLaw, pairMean_oneOrThreeChildLaw, ?_, ?_, hD2, hD3, fun hD => ?_,
    fun hD => ?_⟩
  · rw [leastShareScale_positiveChargeClass_eq_localRate _ hD2.1 (),
      leastShareScale_positiveChargeClass_eq_localRate _ hD3.1 (), localRate, localRate, hM]
  · have h := tendsto_mul_measure_card_generation_pos (r := twoChildRow)
      (hr := twoChildRow_nonneg) (h1 := sum_twoChildRow) (σ := 1) hm2
      (by norm_num [Fin.sum_univ_four, twoChildRow]) one_ne_zero
    rwa [show (2 : ℝ) / 1 ^ 2 = 2 by norm_num] at h
  · have h := tendsto_mul_measure_card_generation_pos (r := oneOrThreeChildRow)
      (hr := oneOrThreeChildRow_nonneg) (h1 := sum_oneOrThreeChildRow) (σ := √(3 / 2)) hm3
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num [Fin.sum_univ_four, oneOrThreeChildRow])
      (by positivity)
    rwa [Real.sq_sqrt (by norm_num), show (2 : ℝ) / (3 / 2) = 4 / 3 by norm_num] at h
  · obtain ⟨h1, h2, h3⟩ := kolmogorov_refCountLaw hm2 hD
    have e : refCountSkeleton.pairMean (refCountLaw twoChildRow twoChildRow_nonneg
        sum_twoChildRow).rows 1
        () = ENNReal.ofReal (1 / 2) := pairMean_twoChildLaw
    rw [e] at h2 h3
    rw [ENNReal.toReal_ofReal (by norm_num)] at h3
    exact ⟨h1, h2, by norm_num at h3; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ := kolmogorov_refCountLaw hm3 hD
    have e : refCountSkeleton.pairMean (refCountLaw oneOrThreeChildRow oneOrThreeChildRow_nonneg
        sum_oneOrThreeChildRow).rows 1 () = ENNReal.ofReal (3 / 4) := pairMean_oneOrThreeChildLaw
    rw [e] at h2 h3
    rw [ENNReal.toReal_ofReal (by norm_num)] at h3
    exact ⟨h1, h2, by norm_num at h3; exact h3⟩

end SameFirstMomentsWitness

end CountableSkeleton

end PricedGrammars
