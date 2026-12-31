/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentSurvival
public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Witness.CountableSameFirstMomentsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ClassDSubcriticalSurvival
import PricedGrammars.Countable.ClassDSummableSeries

/-!
# One mean matrix and one charge per node: extinction, variance and survival can differ

On the one-rule skeleton `R → ε | ⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩⟨R⟩` two laws can have the same mean and
different second moments. Above one, the laws `(1/4, 0, 3/4, 0)` and `(1/2, 0, 0, 1/2)` of mean
`3/2` have the finishing probabilities `1/3` and `(√5 − 1)/2` and martingale limits of variance `1`
and `3`. Below one, the laws `(3/4, 0, 1/4, 0)` and `(1/2, 1/2, 0, 0)` of mean `1/2` have survival
constants at most `1/2` and equal to `1`. The two critical laws of
`CountableSameFirstMomentsWitness`, read as the rows of a chain, have the mean one and second
factorial moments `1` and `3/2`.

## Main results

* `CountableSkeleton.SameFirstMomentsWitness.supercritical_same_firstMoments` — the pair above one.
* `CountableSkeleton.SameFirstMomentsWitness.subcritical_same_firstMoments` — the pair below one.
* `CountableSkeleton.SameFirstMomentsWitness.chain_secondFactorialMoment_eq` — the critical pair as
  a chain.
* `CountableSkeleton.SameFirstMomentsWitness.isClassD_refCountLaw_of_mean_pos` — every law of the
  skeleton with a positive mean and a positive chance to end is in class D.
* `CountableSkeleton.SameFirstMomentsWitness.variance_limitProcess_refCountLaw`,
  `CountableSkeleton.SameFirstMomentsWitness.extinctionVector_refCountLaw`,
  `CountableSkeleton.SameFirstMomentsWitness.exists_survivalConstant_refCountLaw` — the three
  readings of a row law.

## Modeling decisions

* A law is given by a real row `r` on the four productions; the Perron vector is the constant one,
  at the mean of the row.
* At the unit charge every law has the charge one per node, so each pair has the same mean matrix
  and the same charge per node.
* The survival constant is the limit of the probability of a node at depth `n` divided by the `n`-th
  power of the mean.

## Scope

* One skeleton. The constant of the law `(3/4, 0, 1/4, 0)` is bounded by `1/2` and not computed.

## Tags

witness, class D, extinction probability, martingale limit, subcritical survival, second moment
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace SameFirstMomentsWitness

open scoped ProductionSpace

/-! ### The rows of a chain -/

/-- The second factorial moment of the number of references at level `n` of a chain with four
productions. -/
theorem secondFactorialMoment_chainRefCountLaw (r : ℕ → Fin 4 → ℝ≥0∞) (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment
      (chainRefCountLaw (P := fun _ => Fin 4) (fun _ p => (p : ℕ)) r) n =
      2 * r n 2 + 6 * r n 3 := by
  rw [VaryingGaltonWatson.secondFactorialMoment]
  simp_rw [mul_comm ((Nat.descFactorial _ 2 : ℕ) : ℝ≥0∞)]
  rw [tsum_chainRefCountLaw_mul, tsum_fintype, Fin.sum_univ_four]
  simp [Nat.descFactorial, mul_comm]

/-- The mean number of references at level `n` of a chain with four productions. -/
theorem mean_chainRefCountLaw (r : ℕ → Fin 4 → ℝ≥0∞) (n : ℕ) :
    VaryingGaltonWatson.mean
      (chainRefCountLaw (P := fun _ => Fin 4) (fun _ p => (p : ℕ)) r) n =
      r n 1 + 2 * r n 2 + 3 * r n 3 := by
  rw [VaryingGaltonWatson.mean]
  simp_rw [mul_comm ((_ : ℕ) : ℝ≥0∞)]
  rw [tsum_chainRefCountLaw_mul, tsum_fintype, Fin.sum_univ_four]
  simp [mul_comm]

/-! ### Row laws of any mean -/

variable {r : Fin 4 → ℝ} {hr : ∀ p, 0 ≤ r p} {h1 : ∑ p, r p = 1}

/-- The mean matrix of a row law is its mean. -/
theorem meanMatrix_refCountLaw_eq {m : ℝ} (hmean : ∑ p, r p * p = m) (R S : Unit) :
    refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows R S = ENNReal.ofReal m := by
  rw [Subsingleton.elim R (), Subsingleton.elim S (), meanMatrix_refCountLaw, hmean]

/-- **The constant Perron vector** of a row law: the vector one at the mean of the row. -/
def constantPerronVector {m : ℝ} (hmean : ∑ p, r p * p = m) :
    (refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows).BoundedPerronVector where
  radius := ENNReal.ofReal m
  vec := fun _ => 1
  eq := by
    funext i
    simp [NonnegKernel.smul_apply, tsum_fintype, meanMatrix_refCountLaw_eq hmean]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **A row law with a positive mean and a positive chance to end is in class D.** -/
theorem isClassD_refCountLaw_of_mean_pos {m : ℝ} (hmean : ∑ p, r p * p = m) (hm : 0 < m)
    (h0 : 0 < r 0) : refCountSkeleton.IsClassD (refCountLaw r hr h1).rows := by
  have hM := meanMatrix_refCountLaw_eq (hr := hr) (h1 := h1) hmean
  have hm' : 0 < ENNReal.ofReal m := ENNReal.ofReal_pos.2 hm
  refine ⟨fun i j => Relation.TransGen.single (by rw [hM]; exact hm'.ne'),
    ⟨constantPerronVector hmean⟩, ⟨3, fun _ p => ?_⟩, ⟨1, ENNReal.ofReal (r 0),
      ENNReal.ofReal_pos.2 h0, fun R => ?_⟩, 1, ENNReal.ofReal m, PMF.pure (), ?_⟩
  · rw [refCount_refCountSkeleton]; exact Nat.lt_succ_iff.mp p.isLt
  · rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
    refine le_trans ?_ (ENNReal.le_tsum (0 : Fin 4))
    change ENNReal.ofReal (r 0) ≤ ENNReal.ofReal (r 0) *
      (Finsupp.single () 0).prod (fun S k => (0 : Unit → ℝ≥0∞) S ^ k)
    simp
  · exact (NonnegKernel.isDoeblin_pure_iff _ _ _ _).2 ⟨le_rfl, hm', fun i => by
      rw [pow_one, hM]⟩

/-- The generating map of a row law is its generating polynomial. -/
theorem generatingMap_refCountLaw (x : Unit → ℝ≥0∞) (R : Unit) :
    refCountSkeleton.generatingMap (refCountLaw r hr h1).rows x R =
      ENNReal.ofReal (r 0) + ENNReal.ofReal (r 1) * x () + ENNReal.ofReal (r 2) * x () ^ 2 +
        ENNReal.ofReal (r 3) * x () ^ 3 := by
  obtain rfl : R = () := rfl
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four]
  simp only [refCountLaw_rows, Finsupp.prod_single_index, pow_zero, Fin.val_zero, mul_one,
    Fin.val_one, Fin.val_two, pow_one]
  rfl

/-- **The variance of the martingale limit of a row law of mean `m > 1`** is the variance of the
number of references divided by `m² − m`. -/
theorem variance_limitProcess_refCountLaw {m : ℝ} (hmean : ∑ p, r p * p = m) (hm : 1 < m) :
    Var[filtration.limitProcess (fun n ω => ((∑ u ∈ generation refCountSkeleton.mult n () ω,
      (constantPerronVector (hr := hr) (h1 := h1) hmean).vec (typeAt () u)) /
        (constantPerronVector (hr := hr) (h1 := h1) hmean).radius ^ n).toReal)
          (refCountLaw r hr h1).productionArrayLaw; (refCountLaw r hr h1).productionArrayLaw] =
      (∑ p, r p * (p : ℝ) ^ 2 - m ^ 2) / (m ^ 2 - m) := by
  have hm0 : 0 < m := one_pos.trans hm
  have hM := meanMatrix_refCountLaw_eq (hr := hr) (h1 := h1) hmean
  have hpow : ∀ k : ℕ, (refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows ^ k) () () =
      ENNReal.ofReal m ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype]; simp [ih, hM, pow_succ]
  have hterm : ∀ p : Fin 4, (refCountLaw r hr h1).rows () p *
      (∑' S, (refCountSkeleton.mult () p S : ℝ≥0∞) * 1) ^ 2 =
        ENNReal.ofReal (r p * (p : ℝ) ^ 2) := fun p => by
    rw [tsum_fintype, Fintype.sum_unique, mul_one, refCountLaw_rows, ENNReal.ofReal_mul (hr p),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp
  have hsq : (∑' p, (refCountLaw r hr h1).rows () p *
      (∑' S, (refCountSkeleton.mult () p S : ℝ≥0∞) * 1) ^ 2).toReal = ∑ p, r p * (p : ℝ) ^ 2 := by
    refine (congrArg ENNReal.toReal ((tsum_congr hterm).trans (tsum_fintype _))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hr p) (sq_nonneg _),
      ENNReal.toReal_ofReal (sum_nonneg fun p _ => mul_nonneg (hr p) (sq_nonneg _))]
  have hb : refCountSkeleton.HasBoundedRefs := ⟨3, fun _ p => by
    rw [refCount_refCountSkeleton]; exact Nat.lt_succ_iff.mp p.isLt⟩
  have h := (harris_sum_generation_div_mult_summable (refCountLaw r hr h1) hb
    (constantPerronVector hmean) (by
      change 1 < ENNReal.ofReal m; rwa [ENNReal.one_lt_ofReal]) ()).2.2.2.2.2.2.2
  have hgeo := (hasSum_geometric_of_lt_one (inv_nonneg.2 hm0.le)
    (inv_lt_one_of_one_lt₀ hm)).mul_left ((∑ p, r p * (p : ℝ) ^ 2 - m ^ 2) / m ^ 2)
  have hval : (∑ p, r p * (p : ℝ) ^ 2 - m ^ 2) / m ^ 2 * (1 - m⁻¹)⁻¹ =
      (∑ p, r p * (p : ℝ) ^ 2 - m ^ 2) / (m ^ 2 - m) := by
    have h2 : m - 1 ≠ 0 := by linarith
    have h3 : m ^ 2 - m = m ^ 2 * (1 - m⁻¹) := by field_simp
    rw [h3, div_mul_eq_div_div, div_eq_mul_inv _ (1 - m⁻¹)]
  rw [hval] at hgeo
  refine h.unique ((congrArg (HasSum · _) (funext fun k => ?_)).mpr hgeo)
  rw [tsum_fintype, Fintype.sum_unique]
  change ((refCountSkeleton.meanMatrix (refCountLaw r hr h1).rows ^ k) () ()).toReal *
    ((∑' p, (refCountLaw r hr h1).rows () p *
      (∑' S, (refCountSkeleton.mult () p S : ℝ≥0∞) * 1) ^ 2).toReal -
        (ENNReal.ofReal m * 1).toReal ^ 2) / (ENNReal.ofReal m).toReal ^ (2 * (k + 1)) = _
  rw [hpow, hsq, mul_one, ENNReal.toReal_pow, ENNReal.toReal_ofReal hm0.le, inv_pow]
  field_simp
  ring

/-- **The finishing probability of a row law** is the fixed point `q ≥ 0` of its generating
polynomial below which there is no other in `[0, q]`. -/
theorem extinctionVector_refCountLaw {q : ℝ} (hq0 : 0 ≤ q)
    (hq : r 0 + r 1 * q + r 2 * q ^ 2 + r 3 * q ^ 3 = q)
    (huniq : ∀ y, 0 ≤ y → y ≤ q → r 0 + r 1 * y + r 2 * y ^ 2 + r 3 * y ^ 3 = y → y = q) :
    refCountSkeleton.extinctionVector (refCountLaw r hr h1).rows () = ENNReal.ofReal q := by
  have hmap : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal (r 0) + ENNReal.ofReal (r 1) * ENNReal.ofReal y +
      ENNReal.ofReal (r 2) * ENNReal.ofReal y ^ 2 + ENNReal.ofReal (r 3) * ENNReal.ofReal y ^ 3 =
      ENNReal.ofReal (r 0 + r 1 * y + r 2 * y ^ 2 + r 3 * y ^ 3) := fun y hy => by
    have h0 := hr 0
    have h1' := mul_nonneg (hr 1) hy
    have h2 := mul_nonneg (hr 2) (pow_nonneg hy 2)
    have h3 := mul_nonneg (hr 3) (pow_nonneg hy 3)
    rw [ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add (by positivity) h2,
      ENNReal.ofReal_add h0 h1', ENNReal.ofReal_mul (hr 1), ENNReal.ofReal_mul (hr 2),
      ENNReal.ofReal_mul (hr 3), ENNReal.ofReal_pow hy, ENNReal.ofReal_pow hy]
  set e := refCountSkeleton.extinctionVector (refCountLaw r hr h1).rows with he
  have hle : e () ≤ ENNReal.ofReal q := by
    refine extinctionVector_le_of_generatingMap_le (s := fun _ => ENNReal.ofReal q) (fun R => ?_) ()
    rw [generatingMap_refCountLaw, hmap q hq0, hq]
  have htop : e () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hfix : refCountSkeleton.generatingMap (refCountLaw r hr h1).rows e () = e () :=
    congrFun (generatingMap_extinctionVector _) ()
  rw [generatingMap_refCountLaw, ← ENNReal.ofReal_toReal htop, hmap _ ENNReal.toReal_nonneg] at hfix
  have hpos : 0 ≤ r 0 + r 1 * (e ()).toReal + r 2 * (e ()).toReal ^ 2 +
      r 3 * (e ()).toReal ^ 3 := by
    have := hr 0; have := hr 1; have := hr 2; have := hr 3
    have : 0 ≤ (e ()).toReal := ENNReal.toReal_nonneg
    positivity
  have := huniq (e ()).toReal ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hq0 hle)
    ((ENNReal.ofReal_eq_ofReal_iff hpos ENNReal.toReal_nonneg).1 hfix)
  rw [← this, ENNReal.ofReal_toReal htop]

/-- **The survival constant of a row law of mean `0 < m < 1`**: the probability of a node at depth
`n`, divided by `m^n`, has a limit in `(0, ∞)`. -/
theorem exists_survivalConstant_refCountLaw {m : ℝ} (hmean : ∑ p, r p * p = m) (hm0 : 0 < m)
    (hm : m < 1) : ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧ Tendsto (fun n =>
      (1 - refCountSkeleton.heightMass (refCountLaw r hr h1).rows n ()) / ENNReal.ofReal m ^ n)
        atTop (𝓝 κ) := by
  have hM := meanMatrix_refCountLaw_eq (hr := hr) (h1 := h1) hmean
  have hb : refCountSkeleton.HasBoundedRefs := ⟨3, fun _ p => by
    rw [refCount_refCountSkeleton]; exact Nat.lt_succ_iff.mp p.isLt⟩
  obtain ⟨κ, hκ, hκt, hlim, -⟩ := subcritical_survival_of_isDoeblin (refCountLaw r hr h1) hb
    (constantPerronVector hmean) (by change ENNReal.ofReal m < 1; rwa [ENNReal.ofReal_lt_one])
    (n := 1) (c := ENNReal.ofReal m) (𝔡 := PMF.pure ())
    ((NonnegKernel.isDoeblin_pure_iff _ _ _ _).2 ⟨le_rfl, ENNReal.ofReal_pos.2 hm0, fun i => by
      rw [pow_one, hM]⟩) (u := fun _ => 1) (by
        funext i
        simp [NonnegKernel.smul_apply, tsum_fintype, NonnegKernel.transpose_apply, hM,
          constantPerronVector]) (by simp [constantPerronVector])
  refine ⟨κ, hκ, hκt, hlim.congr fun n => ?_⟩
  rw [tsum_fintype, Fintype.sum_unique, one_mul, heightMass_eq_iterate]
  rfl

/-! ### The four laws -/

/-- The row `(1/4, 0, 3/4, 0)`. -/
def heavyPairRow : Fin 4 → ℝ
  | 0 => 1 / 4
  | 1 => 0
  | 2 => 3 / 4
  | 3 => 0

/-- The row `(1/2, 0, 0, 1/2)`. -/
def heavyTripleRow : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 0
  | 2 => 0
  | 3 => 1 / 2

/-- The row `(3/4, 0, 1/4, 0)`. -/
def lightPairRow : Fin 4 → ℝ
  | 0 => 3 / 4
  | 1 => 0
  | 2 => 1 / 4
  | 3 => 0

/-- The row `(1/2, 1/2, 0, 0)`. -/
def lightLoopRow : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 0
  | 3 => 0

theorem heavyPairRow_nonneg (p : Fin 4) : 0 ≤ heavyPairRow p := by
  fin_cases p <;> norm_num [heavyPairRow]

theorem heavyTripleRow_nonneg (p : Fin 4) : 0 ≤ heavyTripleRow p := by
  fin_cases p <;> norm_num [heavyTripleRow]

theorem lightPairRow_nonneg (p : Fin 4) : 0 ≤ lightPairRow p := by
  fin_cases p <;> norm_num [lightPairRow]

theorem lightLoopRow_nonneg (p : Fin 4) : 0 ≤ lightLoopRow p := by
  fin_cases p <;> norm_num [lightLoopRow]

theorem sum_heavyPairRow : ∑ p, heavyPairRow p = 1 := by
  norm_num [Fin.sum_univ_four, heavyPairRow]

theorem sum_heavyTripleRow : ∑ p, heavyTripleRow p = 1 := by
  norm_num [Fin.sum_univ_four, heavyTripleRow]

theorem sum_lightPairRow : ∑ p, lightPairRow p = 1 := by
  norm_num [Fin.sum_univ_four, lightPairRow]

theorem sum_lightLoopRow : ∑ p, lightLoopRow p = 1 := by
  norm_num [Fin.sum_univ_four, lightLoopRow]

theorem mean_heavyPairRow : ∑ p, heavyPairRow p * p = 3 / 2 := by
  norm_num [Fin.sum_univ_four, heavyPairRow]

theorem mean_heavyTripleRow : ∑ p, heavyTripleRow p * p = 3 / 2 := by
  norm_num [Fin.sum_univ_four, heavyTripleRow]

theorem mean_lightPairRow : ∑ p, lightPairRow p * p = 1 / 2 := by
  norm_num [Fin.sum_univ_four, lightPairRow]

theorem mean_lightLoopRow : ∑ p, lightLoopRow p * p = 1 / 2 := by
  norm_num [Fin.sum_univ_four, lightLoopRow]

/-- **The law** `(1/4, 0, 3/4, 0)`, of mean `3/2`. -/
def heavyPairLaw : refCountSkeleton.ProperLaw :=
  refCountLaw heavyPairRow heavyPairRow_nonneg sum_heavyPairRow

/-- **The law** `(1/2, 0, 0, 1/2)`, of mean `3/2`. -/
def heavyTripleLaw : refCountSkeleton.ProperLaw :=
  refCountLaw heavyTripleRow heavyTripleRow_nonneg sum_heavyTripleRow

/-- **The law** `(3/4, 0, 1/4, 0)`, of mean `1/2`. -/
def lightPairLaw : refCountSkeleton.ProperLaw :=
  refCountLaw lightPairRow lightPairRow_nonneg sum_lightPairRow

/-- **The law** `(1/2, 1/2, 0, 0)`, of mean `1/2`. -/
def lightLoopLaw : refCountSkeleton.ProperLaw :=
  refCountLaw lightLoopRow lightLoopRow_nonneg sum_lightLoopRow

/-- The probability of a height at most `n + 1` is the generating polynomial at the one for `n`. -/
theorem heightMass_succ_refCountLaw (n : ℕ) :
    refCountSkeleton.heightMass (refCountLaw r hr h1).rows (n + 1) () =
      ENNReal.ofReal (r 0) +
        ENNReal.ofReal (r 1) * refCountSkeleton.heightMass (refCountLaw r hr h1).rows n () +
        ENNReal.ofReal (r 2) * refCountSkeleton.heightMass (refCountLaw r hr h1).rows n () ^ 2 +
        ENNReal.ofReal (r 3) * refCountSkeleton.heightMass (refCountLaw r hr h1).rows n () ^ 3 := by
  simp_rw [heightMass_eq_iterate]
  rw [Function.iterate_succ_apply', generatingMap_refCountLaw]

/-- Under `(1/2, 1/2, 0, 0)` the height is at most `n` with probability `1 − 2^{−n}`. -/
theorem heightMass_lightLoopLaw (n : ℕ) :
    refCountSkeleton.heightMass lightLoopLaw.rows n () = ENNReal.ofReal (1 - (1 / 2) ^ n) := by
  induction n with
  | zero => simp [heightMass_eq_iterate]
  | succ n ih =>
    have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [lightLoopLaw, heightMass_succ_refCountLaw]
    rw [lightLoopLaw] at ih
    rw [ih, show lightLoopRow 0 = 1 / 2 from rfl, show lightLoopRow 1 = 1 / 2 from rfl,
      show lightLoopRow 2 = 0 from rfl, show lightLoopRow 3 = 0 from rfl, ENNReal.ofReal_zero,
      zero_mul, zero_mul, add_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    congr 1; ring

/-- Under `(3/4, 0, 1/4, 0)` the height exceeds `n + 1` with probability at most `2^{−(n+2)}`. -/
theorem heightMass_lightPairLaw (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ (1 / 2) ^ (n + 2) ∧
      refCountSkeleton.heightMass lightPairLaw.rows (n + 1) () = ENNReal.ofReal (1 - x) := by
  have hstep : ∀ k, refCountSkeleton.heightMass lightPairLaw.rows (k + 1) () =
      ENNReal.ofReal (3 / 4) +
        ENNReal.ofReal (1 / 4) * refCountSkeleton.heightMass lightPairLaw.rows k () ^ 2 :=
    fun k => by
    rw [lightPairLaw, heightMass_succ_refCountLaw, show lightPairRow 0 = 3 / 4 from rfl,
      show lightPairRow 1 = 0 from rfl, show lightPairRow 2 = 1 / 4 from rfl,
      show lightPairRow 3 = 0 from rfl, ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero]
  induction n with
  | zero =>
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rw [hstep]
    norm_num [heightMass_eq_iterate]
  | succ n ih =>
    obtain ⟨x, hx0, hx, h⟩ := ih
    have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨x / 2 - x ^ 2 / 4, by nlinarith, ?_, ?_⟩
    · have h2 : (1 / 2 : ℝ) ^ (n + 1 + 2) = (1 / 2) ^ (n + 2) / 2 := by ring
      rw [h2]; nlinarith [sq_nonneg x]
    · rw [hstep, h, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1; ring

/-- The law `(1/4, 0, 3/4, 0)` finishes with probability `1/3`. -/
theorem extinctionVector_heavyPairLaw :
    refCountSkeleton.extinctionVector heavyPairLaw.rows () = ENNReal.ofReal (1 / 3) :=
  extinctionVector_refCountLaw (by norm_num) (by norm_num [heavyPairRow]) fun y _ hyq hy => by
    simp only [heavyPairRow] at hy
    have h : (y - 1) * (y - 1 / 3) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h <;> linarith

/-- The law `(1/2, 0, 0, 1/2)` finishes with probability `(√5 − 1)/2`. -/
theorem extinctionVector_heavyTripleLaw :
    refCountSkeleton.extinctionVector heavyTripleLaw.rows () = ENNReal.ofReal ((√5 - 1) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h3 : √5 < 3 := by rw [Real.sqrt_lt'] <;> norm_num
  refine extinctionVector_refCountLaw (by linarith) ?_ fun y hy0 hyq hy => ?_
  · simp only [heavyTripleRow]
    linear_combination (1 / 16 * √5 - 3 / 16) * h5
  · simp only [heavyTripleRow] at hy
    have h : (y - 1) * ((y - (√5 - 1) / 2) * (y + (√5 + 1) / 2)) = 0 := by
      linear_combination 2 * hy - (y - 1) / 4 * h5
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h <;> linarith

/-- **One mean matrix, two finishing probabilities and two variances**: two laws of class D with the
mean matrix `3/2` finish with probability `1/3` and `(√5 − 1)/2`, and the limits of their normalised
numbers of nodes have variance `1` and `3`. -/
theorem supercritical_same_firstMoments :
    (∀ R S, refCountSkeleton.meanMatrix heavyPairLaw.rows R S = ENNReal.ofReal (3 / 2)) ∧
      (∀ R S, refCountSkeleton.meanMatrix heavyTripleLaw.rows R S = ENNReal.ofReal (3 / 2)) ∧
      refCountSkeleton.IsClassD heavyPairLaw.rows ∧ refCountSkeleton.IsClassD heavyTripleLaw.rows ∧
      refCountSkeleton.extinctionVector heavyPairLaw.rows () = ENNReal.ofReal (1 / 3) ∧
      refCountSkeleton.extinctionVector heavyTripleLaw.rows () = ENNReal.ofReal ((√5 - 1) / 2) ∧
      Var[filtration.limitProcess (fun n ω => ((∑ _u ∈ generation refCountSkeleton.mult n () ω,
        (1 : ℝ≥0∞)) / ENNReal.ofReal (3 / 2) ^ n).toReal) heavyPairLaw.productionArrayLaw;
          heavyPairLaw.productionArrayLaw] = 1 ∧
      Var[filtration.limitProcess (fun n ω => ((∑ _u ∈ generation refCountSkeleton.mult n () ω,
        (1 : ℝ≥0∞)) / ENNReal.ofReal (3 / 2) ^ n).toReal) heavyTripleLaw.productionArrayLaw;
          heavyTripleLaw.productionArrayLaw] = 3 := by
  refine ⟨meanMatrix_refCountLaw_eq mean_heavyPairRow,
    meanMatrix_refCountLaw_eq mean_heavyTripleRow,
    isClassD_refCountLaw_of_mean_pos mean_heavyPairRow (by norm_num) (by norm_num [heavyPairRow]),
    isClassD_refCountLaw_of_mean_pos mean_heavyTripleRow (by norm_num)
      (by norm_num [heavyTripleRow]), extinctionVector_heavyPairLaw,
    extinctionVector_heavyTripleLaw, ?_, ?_⟩
  · refine (variance_limitProcess_refCountLaw (hr := heavyPairRow_nonneg) (h1 := sum_heavyPairRow)
      mean_heavyPairRow (by norm_num)).trans ?_
    norm_num [Fin.sum_univ_four, heavyPairRow]
  · refine (variance_limitProcess_refCountLaw (hr := heavyTripleRow_nonneg)
      (h1 := sum_heavyTripleRow) mean_heavyTripleRow (by norm_num)).trans ?_
    norm_num [Fin.sum_univ_four, heavyTripleRow]

/-- **One mean matrix, two survival constants**: two laws of class D with the mean matrix `1/2`; the
probability of a node at depth `n` divided by `2^{−n}` tends to a constant in `(0, 1/2]` for one and
to `1` for the other. -/
theorem subcritical_same_firstMoments :
    (∀ R S, refCountSkeleton.meanMatrix lightPairLaw.rows R S = ENNReal.ofReal (1 / 2)) ∧
      (∀ R S, refCountSkeleton.meanMatrix lightLoopLaw.rows R S = ENNReal.ofReal (1 / 2)) ∧
      refCountSkeleton.IsClassD lightPairLaw.rows ∧ refCountSkeleton.IsClassD lightLoopLaw.rows ∧
      (∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≤ ENNReal.ofReal (1 / 2) ∧ Tendsto (fun n =>
        (1 - refCountSkeleton.heightMass lightPairLaw.rows n ()) / ENNReal.ofReal (1 / 2) ^ n)
          atTop (𝓝 κ)) ∧
      Tendsto (fun n =>
        (1 - refCountSkeleton.heightMass lightLoopLaw.rows n ()) / ENNReal.ofReal (1 / 2) ^ n)
          atTop (𝓝 1) := by
  refine ⟨meanMatrix_refCountLaw_eq mean_lightPairRow,
    meanMatrix_refCountLaw_eq mean_lightLoopRow,
    isClassD_refCountLaw_of_mean_pos mean_lightPairRow (by norm_num) (by norm_num [lightPairRow]),
    isClassD_refCountLaw_of_mean_pos mean_lightLoopRow (by norm_num) (by norm_num [lightLoopRow]),
    ?_, ?_⟩
  · obtain ⟨κ, hκ, -, hlim⟩ := exists_survivalConstant_refCountLaw (hr := lightPairRow_nonneg)
      (h1 := sum_lightPairRow) mean_lightPairRow (by norm_num) (by norm_num)
    refine ⟨κ, hκ, le_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2 hlim) fun n => ?_, hlim⟩
    obtain ⟨x, hx0, hx, h⟩ := heightMass_lightPairLaw n
    have hx1 : x ≤ 1 := hx.trans (pow_le_one₀ (by norm_num) (by norm_num))
    change (1 - refCountSkeleton.heightMass lightPairLaw.rows (n + 1) ()) / _ ≤ _
    rw [h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    calc 1 - (1 - x) = x := by ring
      _ ≤ (1 / 2) ^ (n + 2) := hx
      _ = 1 / 2 * (1 / 2) ^ (n + 1) := by ring
  · refine tendsto_const_nhds.congr fun n => ?_
    have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [heightMass_lightLoopLaw, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
    ring

/-- **The two critical laws as the rows of a chain**: at every level the mean number of references
is one for both, and the second factorial moment is `1` for one and `3/2` for the other. -/
theorem chain_secondFactorialMoment_eq (n : ℕ) :
    VaryingGaltonWatson.mean (chainRefCountLaw (P := fun _ => Fin 4) (fun _ p => (p : ℕ))
        fun _ => twoChildLaw.rows ()) n = 1 ∧
      VaryingGaltonWatson.mean (chainRefCountLaw (P := fun _ => Fin 4) (fun _ p => (p : ℕ))
        fun _ => oneOrThreeChildLaw.rows ()) n = 1 ∧
      VaryingGaltonWatson.secondFactorialMoment (chainRefCountLaw (P := fun _ => Fin 4)
        (fun _ p => (p : ℕ)) fun _ => twoChildLaw.rows ()) n = 1 ∧
      VaryingGaltonWatson.secondFactorialMoment (chainRefCountLaw (P := fun _ => Fin 4)
        (fun _ p => (p : ℕ)) fun _ => oneOrThreeChildLaw.rows ()) n = 3 / 2 := by
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  have e6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
  have a1 : (twoChildLaw.rows () (1 : Fin 4)) = ENNReal.ofReal 0 := rfl
  have a2 : (twoChildLaw.rows () (2 : Fin 4)) = ENNReal.ofReal (1 / 2) := rfl
  have a3 : (twoChildLaw.rows () (3 : Fin 4)) = ENNReal.ofReal 0 := rfl
  have b1 : (oneOrThreeChildLaw.rows () (1 : Fin 4)) = ENNReal.ofReal (1 / 4) := rfl
  have b2 : (oneOrThreeChildLaw.rows () (2 : Fin 4)) = ENNReal.ofReal 0 := rfl
  have b3 : (oneOrThreeChildLaw.rows () (3 : Fin 4)) = ENNReal.ofReal (1 / 4) := rfl
  rw [mean_chainRefCountLaw, mean_chainRefCountLaw, secondFactorialMoment_chainRefCountLaw,
    secondFactorialMoment_chainRefCountLaw, a1, a2, a3, b1, b2, b3, e2, e3, e6,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6 by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [← ENNReal.ofReal_add]

end SameFirstMomentsWitness

end CountableSkeleton

end PricedGrammars
