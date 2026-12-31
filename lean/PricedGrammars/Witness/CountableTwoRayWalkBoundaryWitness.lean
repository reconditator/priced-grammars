/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.IntRecurrence
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation
import PricedGrammars.Classical.NonnegKernel.Relabel
import PricedGrammars.Countable.PositiveChargeOutput
import PricedGrammars.Witness.CountableTwoRayWalkConeWitness
import PricedGrammars.Witness.CountableTwoRayWalkEscapeWitness

/-!
# The two-ray walk: the minimal Martin boundary has two points

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`),
`CountableSkeleton.TwoRayWalkWitness.twoRayWalk`, the mean matrix of the law is irreducible and its
tree-law visitation is at most the expected charge `4` at the unit charge, so the point mass at
`R_0` is a Martin reference. The two harmonic functions `𝔥⁺` and `𝔥⁻`, both one at `R_0`, are
extreme rays of the harmonic cone
(`CountableSkeleton.TwoRayWalkWitness.eq_mul_risingHarmonic_of_le`), hence minimal harmonic, hence
the kernels of two points of the minimal Martin boundary; and every point of the minimal boundary is
one of these two, because its kernel is a combination `a·𝔥⁺ + b·𝔥⁻` with `a + b = 1` that minimality
reduces to one term. The representing measure of `cp·𝔥⁺ + cm·𝔥⁻` is the two-atom measure on these
points. The columns of the Martin kernel are computed toward each end: for `0 < y` and `x ≤ y` the
Martin kernel `K(x, R_y)` is exactly `𝔥⁺(x)` (and its mirror toward `−∞`), so the rules `R_n`
converge to the point of `𝔥⁺` as `n → +∞` and to the point of `𝔥⁻` as `n → −∞`; every boundary point
lies in the closure of the rules toward one end, so the whole Martin boundary is these two points
and equals the minimal one.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.isIrreducible_meanMatrix_walkLaw`,
  `CountableSkeleton.TwoRayWalkWitness.isMartinReference_single_zero` — the mean matrix is
  irreducible and the point mass at `R_0` is a Martin reference.
* `CountableSkeleton.TwoRayWalkWitness.isMinimalHarmonic_risingHarmonic`,
  `CountableSkeleton.TwoRayWalkWitness.isMinimalHarmonic_fallingHarmonic` — `𝔥⁺` and `𝔥⁻` are
  minimal harmonic.
* `CountableSkeleton.TwoRayWalkWitness.minimalMartinBoundary_eq_pair` — the minimal Martin
  boundary at `R_0` is exactly two distinct points, with kernels `𝔥⁺` and `𝔥⁻`.
* `CountableSkeleton.TwoRayWalkWitness.martinRepresentingMeasure_combination` — the representing
  measure of `cp·𝔥⁺ + cm·𝔥⁻` is `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`.
* `CountableSkeleton.TwoRayWalkWitness.martinKernel_eq_risingHarmonic`,
  `CountableSkeleton.TwoRayWalkWitness.martinKernel_eq_fallingHarmonic`,
  `CountableSkeleton.TwoRayWalkWitness.tendsto_ofIndex_of_martinKernelAt` — `K(x, R_y) = 𝔥⁺(x)`
  for `x ≤ y`, `y > 0`, and `K(x, R_y) = 𝔥⁻(x)` for `x ≥ y`, `y < 0`; the rules converge to the
  two points toward the two ends.
* `CountableSkeleton.TwoRayWalkWitness.martinBoundary_eq_pair`,
  `CountableSkeleton.TwoRayWalkWitness.martinBoundary_eq_minimalMartinBoundary` — the whole Martin
  boundary at `R_0` is the two points: it equals the minimal Martin boundary.
* `CountableSkeleton.TwoRayWalkWitness.minimalMartinBoundary_walkLaw`,
  `CountableSkeleton.TwoRayWalkWitness.martinBoundary_walkLaw` — the packaged statements (the
  minimal boundary with its measures and limits; the whole boundary).

## Modeling decisions

* The reference is the point mass `Pi.single 0 1` at `R_0`; at it the reference mass of a function
  is its value at `R_0`, so the minimal points have kernels equal to one at `R_0`.
* The two points are given by an existential statement, with their kernels; no name is given to a
  boundary point.
* The column computation uses three facts of the walk: the mean matrix loses mass at every step
  (so `G(x, y) ≤ G(y, y)` and the columns are bounded), a column is harmonic away from its rule,
  and a solution of the walk's recurrence below a rule is fixed by its values at `R_0` and `R_1`;
  the mirror symmetry `n ↦ −n` of the kernel gives the other end.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules; nothing here is a
result about every admissible grammar. The law of the limit of the spine on this witness is not
treated here.

## Tags

witness, countable skeleton, walk grammar, Martin boundary, minimal harmonic function, Martin kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-! ### The point reference at `R_0` -/

/-- The entries of the mean matrix of the two-ray walk's law at `R_n`: the probability `upR n` of
the step up to `R_{n+1}`, the probability `downR n` of the step down to `R_{n−1}`, and zero
elsewhere. -/
theorem meanMatrix_walkLaw_apply (n S : ℤ) :
    twoRayWalk.meanMatrix walkLaw.rows n S =
      (if n + 1 = S then ENNReal.ofReal (upR n) else 0) +
        (if n - 1 = S then ENNReal.ofReal (downR n) else 0) := by
  classical
  have h := meanMatrix_walkLaw_smul_apply (fun i => if i = S then 1 else 0) n
  rw [NonnegKernel.smul_apply] at h
  simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq] at h
  exact h

/-- **The mean matrix of the two-ray walk's law is irreducible.** -/
theorem isIrreducible_meanMatrix_walkLaw : (twoRayWalk.meanMatrix walkLaw.rows).IsIrreducible := by
  refine NonnegKernel.isIrreducible_of_int (fun n => ?_) (fun n => ?_)
  · rw [meanMatrix_walkLaw_apply, if_pos rfl, if_neg (by omega), add_zero]
    exact (ENNReal.ofReal_pos.2 (upR_pos n)).ne'
  · rw [meanMatrix_walkLaw_apply, if_neg (by omega), if_pos (by ring), zero_add]
    exact (ENNReal.ofReal_pos.2 (downR_pos (n + 1))).ne'

/-- **The tree-law visitation of the two-ray walk's law is finite**: `G(s, k) ≤ 4` at all rules `s`
and `k`, the expected charge at the unit charge, the charge per node then being one at every rule.
-/
theorem treeLawVisitation_walkLaw_le (s k : ℤ) :
    (twoRayWalk.meanMatrix walkLaw.rows).green s k ≤ 4 := by
  have hg := treeLawVisitation_mul_chargePerNode_le_expectedCharge twoRayWalk.unitCharge
      walkLaw.rows s k
  rwa [chargePerNode_walkLaw, mul_one, expectedCharge_walkLaw] at hg

/-- **The point mass at `R_0` is a Martin reference** of the mean matrix of the two-ray walk's law.
-/
theorem isMartinReference_single_zero :
    IsMartinReference (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) :=
  isIrreducible_meanMatrix_walkLaw.isMartinReference_single
    (ne_top_of_le_ne_top (by norm_num) (treeLawVisitation_walkLaw_le 0 0))

/-! ### The two rays are minimal -/

theorem risingHarmonic_zero : risingHarmonic 0 = 1 := by
  rw [risingHarmonic, hpR_zero, ENNReal.ofReal_one]

theorem fallingHarmonic_zero : fallingHarmonic 0 = 1 := by
  rw [fallingHarmonic, hmR_zero, ENNReal.ofReal_one]

/-- **The rising harmonic vector `𝔥⁺` is minimal harmonic** for the mean matrix of the two-ray
walk's law. -/
theorem isMinimalHarmonic_risingHarmonic :
    IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) risingHarmonic := by
  refine IsMinimalHarmonic.of_forall_le isHarmonic_risingHarmonic
    (fun h => by simpa [risingHarmonic_zero] using congrFun h 0)
    (fun _ => ENNReal.ofReal_ne_top) fun v hv hle => ?_
  obtain ⟨c, -, hc1, rfl⟩ := eq_mul_risingHarmonic_of_le hv hle
  exact ⟨ENNReal.ofReal c, ENNReal.ofReal_le_one.2 hc1, rfl⟩

/-- **The falling harmonic vector `𝔥⁻` is minimal harmonic** for the mean matrix of the two-ray
walk's law. -/
theorem isMinimalHarmonic_fallingHarmonic :
    IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) fallingHarmonic := by
  refine IsMinimalHarmonic.of_forall_le isHarmonic_fallingHarmonic
    (fun h => by simpa [fallingHarmonic_zero] using congrFun h 0)
    (fun _ => ENNReal.ofReal_ne_top) fun v hv hle => ?_
  obtain ⟨c, -, hc1, rfl⟩ := eq_mul_fallingHarmonic_of_le hv hle
  exact ⟨ENNReal.ofReal c, ENNReal.ofReal_le_one.2 hc1, rfl⟩

/-- The rising harmonic vector `𝔥⁺` is the kernel of a point of the minimal Martin boundary at `R_0`
of the mean matrix of the two-ray walk's law.
-/
theorem exists_mem_minimalMartinBoundary_risingHarmonic :
    ∃ ξ ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1),
        (fun x => martinKernelAt x ξ) = risingHarmonic := by
  obtain ⟨ξ, hξ, he⟩ := isMinimalHarmonic_risingHarmonic.exists_mem_minimalMartinBoundary
    isMartinReference_single_zero (by rw [tsum_single_mul, risingHarmonic_zero])
  exact ⟨ξ, hξ, he.symm⟩

/-- The falling harmonic vector `𝔥⁻` is the kernel of a point of the minimal Martin boundary at
`R_0` of the mean matrix of the two-ray walk's law.
-/
theorem exists_mem_minimalMartinBoundary_fallingHarmonic :
    ∃ ξ ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1),
        (fun x => martinKernelAt x ξ) = fallingHarmonic := by
  obtain ⟨ξ, hξ, he⟩ := isMinimalHarmonic_fallingHarmonic.exists_mem_minimalMartinBoundary
    isMartinReference_single_zero (by rw [tsum_single_mul, fallingHarmonic_zero])
  exact ⟨ξ, hξ, he.symm⟩

/-- **A minimal harmonic function with value one at `R_0` is the rising harmonic vector `𝔥⁺` or the
falling one `𝔥⁻`**, for the mean matrix of the two-ray walk's law: it is a combination `a·𝔥⁺ + b·𝔥⁻`
with `a + b = 1`, and minimality leaves one coefficient only. -/
theorem eq_risingHarmonic_or_eq_fallingHarmonic {u : ℤ → ℝ≥0∞}
    (hmin : IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) u) (h0 : u 0 = 1) :
    u = risingHarmonic ∨ u = fallingHarmonic := by
  obtain ⟨a, b, ha, hb, rfl⟩ :=
    (isHarmonic_iff_exists_eq_combination u hmin.ne_top).1 hmin.isHarmonic
  have hab : a + b = 1 := by
    have e := h0
    simp only [risingHarmonic_zero, fallingHarmonic_zero, mul_one] at e
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_one] at e
    exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg ha hb) zero_le_one).1 e
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · exfalso
      have hv := (isHarmonic_iff_exists_eq_combination
          (fun n => ENNReal.ofReal a * risingHarmonic n)
        fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).2
        ⟨a, 0, ha, le_rfl, by simp⟩
      obtain ⟨c, hc⟩ := hmin.2.2.2 _ hv fun n => le_self_add
      have hc0 := congrFun hc 0
      simp only [risingHarmonic_zero, fallingHarmonic_zero, mul_one, Pi.smul_apply,
        smul_eq_mul] at hc0
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, mul_one] at hc0
      subst hc0
      have hc' : (fun n => ENNReal.ofReal a * risingHarmonic n + ENNReal.ofReal 0 *
          fallingHarmonic n) = fun n => ENNReal.ofReal (a * a) * risingHarmonic n +
            ENNReal.ofReal (a * b) * fallingHarmonic n := by
        funext n
        have := congrFun hc n
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [ENNReal.ofReal_zero, zero_mul, add_zero, this, mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ha]
      have := (combination_injective ha le_rfl (mul_nonneg ha ha) (mul_nonneg ha hb) hc').2
      nlinarith
    · left
      rw [add_zero] at hab
      subst hab
      funext n
      simp
  · right
    rw [zero_add] at hab
    subst hab
    funext n
    simp

/-- **The minimal Martin boundary of the two-ray walk's law at `R_0` has exactly two points**, whose
kernels are the rising harmonic vector `𝔥⁺` and the falling one `𝔥⁻`. -/
theorem minimalMartinBoundary_eq_pair :
    ∃ ξp ξm, ξp ≠ ξm ∧
      minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} ∧
      (fun x => martinKernelAt x ξp) = risingHarmonic ∧
      (fun x => martinKernelAt x ξm) = fallingHarmonic := by
  obtain ⟨ξp, hp, hep⟩ := exists_mem_minimalMartinBoundary_risingHarmonic
  obtain ⟨ξm, hm, hem⟩ := exists_mem_minimalMartinBoundary_fallingHarmonic
  refine ⟨ξp, ξm, fun h => ?_, ?_, hep, hem⟩
  · subst h
    have e := congrFun (hep.symm.trans hem) 1
    simp only [risingHarmonic, fallingHarmonic, hpR_one, hmR_one] at e
    rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at e
    norm_num at e
  · ext ξ
    refine ⟨fun hξ => ?_, fun hξ => ?_⟩
    · have h0 : martinKernelAt 0 ξ = 1 := by
        have := hξ.2.2
        rwa [tsum_single_mul] at this
      rcases eq_risingHarmonic_or_eq_fallingHarmonic hξ.2.1 h0 with h | h
      · exact Or.inl (injOn_martinKernelAt hξ.1 hp.1 (h.trans hep.symm))
      · exact Or.inr (injOn_martinKernelAt hξ.1 hm.1 (h.trans hem.symm))
    · rcases hξ with rfl | rfl
      · exact hp
      · exact hm

/-! ### The representing measures -/

/-- **The representing measure of `cp·𝔥⁺ + cm·𝔥⁻` is the two-atom measure** `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`
at the two points `ξ⁺` and `ξ⁻` of the minimal Martin boundary at `R_0` of the mean matrix of the
two-ray walk's law whose kernels are `𝔥⁺` and `𝔥⁻`. Here `𝔥⁺` and `𝔥⁻` are the rising and the
falling harmonic vector, and the combination is excessive and finite at every rule, a negative
coefficient read as zero. -/
theorem martinRepresentingMeasure_combination
    {ξp ξm : MartinCompactification (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)}
    (hp : ξp ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hm : ξm ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hep : (fun x => martinKernelAt x ξp) = risingHarmonic)
    (hem : (fun x => martinKernelAt x ξm) = fallingHarmonic) {cp cm : ℝ}
    (hh : IsExcessive (twoRayWalk.meanMatrix walkLaw.rows) fun n =>
      ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n)
    (hfin : ∀ n, ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n ≠ ⊤) :
    martinRepresentingMeasure (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) hh hfin =
      ENNReal.ofReal cp • Measure.dirac ξp + ENNReal.ofReal cm • Measure.dirac ξm := by
  set ν := ENNReal.ofReal cp • Measure.dirac ξp + ENNReal.ofReal cm • Measure.dirac ξm with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  refine martinRepresentingMeasure_eq_of_eq_lintegral isMartinReference_single_zero ?_ hh hfin
    fun x => ?_
  · have hM := (measurableSet_minimalMartinBoundary isMartinReference_single_zero).compl
    rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hM,
      Measure.dirac_apply' _ hM, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hm), smul_zero, smul_zero, add_zero]
  · rw [hν, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_martinKernelAt x),
      lintegral_dirac' _ (measurable_martinKernelAt x),
      show martinKernelAt x ξp = risingHarmonic x from congrFun hep x,
      show martinKernelAt x ξm = fallingHarmonic x from congrFun hem x, smul_eq_mul, smul_eq_mul]

/-! ### The Martin kernel along the rules -/

/-- The mean matrix of the two-ray walk's law is symmetric under `n ↦ −n`. -/
theorem meanMatrix_walkLaw_neg (i j : ℤ) :
    (twoRayWalk.meanMatrix walkLaw.rows) (-i) (-j) = (twoRayWalk.meanMatrix walkLaw.rows) i j := by
  rw [meanMatrix_walkLaw_apply, meanMatrix_walkLaw_apply, add_comm]
  have e1 : (-i + 1 = -j) ↔ (i - 1 = j) := by omega
  have e2 : (-i - 1 = -j) ↔ (i + 1 = j) := by omega
  simp only [e1, e2, upR, downR, neg_neg]

/-- The tree-law visitation of the two-ray walk's law is symmetric under `n ↦ −n`. -/
theorem treeLawVisitation_walkLaw_neg (i j : ℤ) :
    (twoRayWalk.meanMatrix walkLaw.rows).green (-i) (-j) =
      (twoRayWalk.meanMatrix walkLaw.rows).green i j := by
  simp only [NonnegKernel.green_apply]
  exact tsum_congr fun n =>
    NonnegKernel.pow_apply_equiv (Equiv.neg ℤ) (fun a b => meanMatrix_walkLaw_neg a b) n i j

/-- **The tree-law visitation into a rule is largest at that rule**: `G(x, y) ≤ G(y, y)`, the mean
matrix of the two-ray walk's law losing mass at every step. -/
theorem treeLawVisitation_walkLaw_le_self (x y : ℤ) :
    (twoRayWalk.meanMatrix walkLaw.rows).green x y ≤
      (twoRayWalk.meanMatrix walkLaw.rows).green y y :=
  NonnegKernel.green_apply_le_green_apply_self (fun i => by
    have h := meanMatrix_walkLaw_smul_apply (fun _ => 1) i
    simp only [mul_one, NonnegKernel.smul_apply] at h
    rw [h, ← ENNReal.ofReal_add (upR_nonneg i) (downR_nonneg i), upR_add_downR]
    exact ENNReal.ofReal_le_one.2 (by norm_num)) x y

/-- **Toward `+∞` the column of the Martin kernel is the rising harmonic vector `𝔥⁺`**: at the point
reference `R_0` of the mean matrix of the two-ray walk's law, for `y > 0` and `x ≤ y`,
`K(x, R_y) = 𝔥⁺(x)`. -/
theorem martinKernel_eq_risingHarmonic {x y : ℤ} (hy : 0 < y) (hxy : x ≤ y) :
    martinKernel (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) x y = risingHarmonic x := by
  have hπ := isMartinReference_single_zero
  set k : ℤ → ℝ≥0∞ := fun n => martinKernel (twoRayWalk.meanMatrix walkLaw.rows)
      (Pi.single 0 1) n y with hkdef
  have hkfin : ∀ n, k n ≠ ⊤ := fun n => martinKernel_ne_top hπ n y
  have hk0 : k 0 = 1 := martinKernel_single_apply_self hπ y
  have hrec : ∀ n < y, upR n * (k (n + 1)).toReal + downR n * (k (n - 1)).toReal =
      (k n).toReal := fun n hn => by
    have e : ENNReal.ofReal (upR n) * k (n + 1) + ENNReal.ofReal (downR n) * k (n - 1) = k n := by
      rw [← meanMatrix_walkLaw_smul_apply]
      exact smul_martinKernel_col_apply_of_ne _ _ (ne_of_lt hn)
    rw [← e, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (upR_nonneg n), ENNReal.toReal_ofReal (downR_nonneg n)]
  have hg0 : (twoRayWalk.meanMatrix walkLaw.rows).green 0 y ≠ 0 := by
    have := hπ.refGreen_ne_zero y
    rwa [refGreen_single] at this
  have hC : (twoRayWalk.meanMatrix walkLaw.rows).green y y /
      (twoRayWalk.meanMatrix walkLaw.rows).green 0 y ≠ ⊤ :=
    ENNReal.div_ne_top (ne_top_of_le_ne_top (by norm_num) (treeLawVisitation_walkLaw_le y y)) hg0
  have hfC : ∀ n, (k n).toReal ≤ ((twoRayWalk.meanMatrix walkLaw.rows).green y y /
      (twoRayWalk.meanMatrix walkLaw.rows).green 0 y).toReal := fun n => by
    refine ENNReal.toReal_mono hC ?_
    simp only [hkdef, martinKernel_apply, refGreen_single]
    exact ENNReal.div_le_div_right (treeLawVisitation_walkLaw_le_self n y) _
  set x1 := (k 1).toReal
  set α := (x1 - 1 / 6) * (3 / 7)
  set β := (5 / 2 - x1) * (3 / 7)
  have hk0r : (k 0).toReal = 1 := by rw [hk0, ENNReal.toReal_one]
  have hcomb : ∀ n ≤ y, (k n).toReal = α * hpR n + β * hmR n := fun n hn => by
    have := eq_zero_of_recurrence_of_lt (f := fun n => (k n).toReal - (α * hpR n + β * hmR n))
      upR_pos downR_pos hy
      (fun n hn => by linear_combination hrec n hn - α * upR_mul_hpR_add n - β * upR_mul_hmR_add n)
      (by simp only [hpR_zero, hmR_zero, hk0r, α, β]; ring)
      (by simp only [hpR_one, hmR_one, α, β, x1]; ring) hn
    linarith
  have hβ : β = 0 := by
    rcases lt_trichotomy β 0 with hb | hb | hb
    · have hlim : Tendsto (fun n => α * hpR n + β * hmR n) atBot atBot :=
        Tendsto.add_atBot (by simpa using tendsto_hpR_atBot.const_mul α)
          (tendsto_hmR_atBot.const_mul_atTop_of_neg hb)
      obtain ⟨n, hn, hn0⟩ := ((hlim.eventually (eventually_lt_atBot 0)).and
        (eventually_le_atBot 0)).exists
      have := hcomb n (by omega)
      linarith [ENNReal.toReal_nonneg (a := k n)]
    · exact hb
    · have hlim : Tendsto (fun n => α * hpR n + β * hmR n) atBot atTop :=
        Tendsto.add_atTop (by simpa using tendsto_hpR_atBot.const_mul α)
          (tendsto_hmR_atBot.const_mul_atTop hb)
      obtain ⟨n, hn, hn0⟩ := ((hlim.eventually (eventually_gt_atTop
        ((twoRayWalk.meanMatrix walkLaw.rows).green y y /
            (twoRayWalk.meanMatrix walkLaw.rows).green 0 y).toReal)).and
            (eventually_le_atBot 0)).exists
      have := hcomb n (by omega)
      linarith [hfC n]
  have hα : α = 1 := by
    have := hcomb 0 hy.le
    rw [hk0r, hpR_zero, hmR_zero, hβ] at this
    linarith
  change k x = _
  rw [← ENNReal.ofReal_toReal (hkfin x), hcomb x hxy, hα, hβ, risingHarmonic]
  simp

/-- **Toward `−∞` the column of the Martin kernel is the falling harmonic vector `𝔥⁻`**: at the
point reference `R_0` of the mean matrix of the two-ray walk's law, for `y < 0` and `x ≥ y`,
`K(x, R_y) = 𝔥⁻(x)`. -/
theorem martinKernel_eq_fallingHarmonic {x y : ℤ} (hy : y < 0) (hxy : y ≤ x) :
    martinKernel (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) x y = fallingHarmonic x := by
  have h := martinKernel_eq_risingHarmonic (x := -x) (y := -y) (by omega) (by omega)
  simp only [martinKernel_apply, refGreen_single] at h ⊢
  have e2 : (twoRayWalk.meanMatrix walkLaw.rows).green 0 (-y) =
      (twoRayWalk.meanMatrix walkLaw.rows).green 0 y := by
    simpa using treeLawVisitation_walkLaw_neg 0 y
  rw [treeLawVisitation_walkLaw_neg, e2] at h
  rw [h, risingHarmonic, fallingHarmonic, hmR]

/-- **The embedded rules converge to the two minimal points**: at the point reference `R_0` of the
walk's mean matrix, `R_n` tends to the point whose kernel is `𝔥⁺` as `n → +∞`, and to the point
whose kernel is `𝔥⁻` as `n → −∞`, in the Martin compactification. -/
theorem tendsto_ofIndex_of_martinKernelAt
    {ξp ξm : MartinCompactification (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)}
    (hp : ξp ∈ martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hm : ξm ∈ martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hep : (fun x => martinKernelAt x ξp) = risingHarmonic)
    (hem : (fun x => martinKernelAt x ξm) = fallingHarmonic) :
    Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
        (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
          (Pi.single 0 1) n) atBot (𝓝 ξm) := by
  refine ⟨(MartinCompactification.tendsto_ofIndex_iff (y := fun n : ℤ => n)
    (tendsto_id.mono_left atTop_le_cofinite) hp).2 fun x => ?_,
    (MartinCompactification.tendsto_ofIndex_iff (y := fun n : ℤ => n)
    (tendsto_id.mono_left atBot_le_cofinite) hm).2 fun x => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max x 1)] with n hn
    rw [martinKernel_eq_risingHarmonic (by omega) (by omega), ← congrFun hep x]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (min x (-1))] with n hn
    rw [martinKernel_eq_fallingHarmonic (by omega) (by omega), ← congrFun hem x]

/-- On the closure of the rules at or beyond `N`, `N ≥ max x 1`, the Martin kernel of the mean
matrix of the two-ray walk's law at the point reference `R_0`, read at `x`, is `𝔥⁺(x)`, `𝔥⁺` the
rising harmonic vector. -/
theorem martinKernelAt_eq_risingHarmonic_of_mem_closure {x N : ℤ} (hN : max x 1 ≤ N)
    {ξ : MartinCompactification (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)}
    (hξ : ξ ∈ closure
      (MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) ''
        {n | N ≤ n})) :
    martinKernelAt x ξ = risingHarmonic x := by
  refine closure_minimal (s := _) (t := martinKernelAt x ⁻¹' {risingHarmonic x}) ?_
    (isClosed_singleton.preimage (continuous_martinKernelAt x)) hξ
  rintro _ ⟨n, hn, rfl⟩
  have := max_le_iff.1 hN
  change N ≤ n at hn
  exact martinKernel_eq_risingHarmonic (by omega) (by omega)

/-- On the closure of the rules at or below `−N`, `N ≥ max (−x) 1`, the Martin kernel of the mean
matrix of the two-ray walk's law at the point reference `R_0`, read at `x`, is `𝔥⁻(x)`, `𝔥⁻` the
falling harmonic vector. -/
theorem martinKernelAt_eq_fallingHarmonic_of_mem_closure {x N : ℤ} (hN : max (-x) 1 ≤ N)
    {ξ : MartinCompactification (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)}
    (hξ : ξ ∈ closure
      (MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) ''
        {n | n ≤ -N})) :
    martinKernelAt x ξ = fallingHarmonic x := by
  refine closure_minimal (s := _) (t := martinKernelAt x ⁻¹' {fallingHarmonic x}) ?_
    (isClosed_singleton.preimage (continuous_martinKernelAt x)) hξ
  rintro _ ⟨n, hn, rfl⟩
  have := max_le_iff.1 hN
  change n ≤ -N at hn
  exact martinKernel_eq_fallingHarmonic (by omega) (by omega)

/-- **The whole Martin boundary of the two-ray walk's law at `R_0` is the two points**: given two
points of the Martin boundary whose kernels are the rising harmonic vector `𝔥⁺` and the falling one
`𝔥⁻`, every point of it is one of them. -/
theorem martinBoundary_eq_pair
    {ξp ξm : MartinCompactification (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)}
    (hp : ξp ∈ martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hm : ξm ∈ martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1))
    (hep : (fun x => martinKernelAt x ξp) = risingHarmonic)
    (hem : (fun x => martinKernelAt x ξm) = fallingHarmonic) :
    martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} := by
  set f := MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1)
  ext ξ
  refine ⟨fun hξ => ?_, fun hξ => ?_⟩
  · -- ξ is in the closure of the rules at or beyond `N` or of those at or below `−N`, for every `N`
    have hsplit : ∀ N : ℤ, ξ ∈ closure (f '' {n | N ≤ n}) ∨ ξ ∈ closure (f '' {n | n ≤ -N}) := by
      intro N
      have hcl : ξ ∈ closure (Set.range f) := MartinCompactification.denseRange_ofIndex ξ
      have hr : Set.range f = f '' {n | N ≤ n} ∪ f '' {n | n ≤ -N} ∪ f '' Set.Ioo (-N) N := by
        ext η
        constructor
        · rintro ⟨n, rfl⟩
          rcases le_or_gt N n with h | h
          · exact Or.inl (Or.inl ⟨n, h, rfl⟩)
          rcases le_or_gt n (-N) with h' | h'
          · exact Or.inl (Or.inr ⟨n, h', rfl⟩)
          · exact Or.inr ⟨n, ⟨h', h⟩, rfl⟩
        · rintro ((⟨n, -, rfl⟩ | ⟨n, -, rfl⟩) | ⟨n, -, rfl⟩) <;> exact ⟨n, rfl⟩
      have hF : IsClosed (f '' Set.Ioo (-N) N) := ((Set.finite_Ioo _ _).image f).isClosed
      rw [hr, closure_union, closure_union, hF.closure_eq] at hcl
      rcases hcl with (h | h) | ⟨n, -, rfl⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hξ (by
          rw [← Set.notMem_compl_iff, ← MartinCompactification.range_ofIndex]
          exact not_not.2 ⟨n, rfl⟩)
    by_cases hall : ∀ N : ℤ, ξ ∈ closure (f '' {n | N ≤ n})
    · left
      refine injOn_martinKernelAt hξ hp (funext fun x => ?_)
      change martinKernelAt x ξ = martinKernelAt x ξp
      rw [martinKernelAt_eq_risingHarmonic_of_mem_closure le_rfl (hall _), ← congrFun hep x]
    · right
      obtain ⟨N0, hN0⟩ := not_forall.1 hall
      refine injOn_martinKernelAt hξ hm (funext fun x => ?_)
      change martinKernelAt x ξ = martinKernelAt x ξm
      set N := max (max (-x) 1) N0
      have hlow : ξ ∈ closure (f '' {n | n ≤ -N}) := by
        refine (hsplit N).resolve_left fun h => hN0 (closure_mono (Set.image_mono ?_) h)
        intro n hn
        change N ≤ n at hn
        change N0 ≤ n
        have : N0 ≤ N := le_max_right _ _
        omega
      rw [martinKernelAt_eq_fallingHarmonic_of_mem_closure (le_max_left _ _) hlow,
        ← congrFun hem x]
  · rcases hξ with rfl | rfl
    · exact hp
    · exact hm

/-- **For the two-ray walk's law the Martin boundary is the minimal Martin boundary** at `R_0`: both
are the two points whose kernels are the rising harmonic vector `𝔥⁺` and the falling one `𝔥⁻`
(`minimalMartinBoundary_eq_pair`). -/
theorem martinBoundary_eq_minimalMartinBoundary :
    martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) =
      minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) := by
  obtain ⟨ξp, ξm, -, hM, hep, hem⟩ := minimalMartinBoundary_eq_pair
  have hp : ξp ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) :=
    hM ▸ Or.inl rfl
  have hm : ξm ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) :=
    hM ▸ Or.inr rfl
  rw [martinBoundary_eq_pair hp.1 hm.1 hep hem, hM]


/-! ### Packaged statement -/

/-- **The Martin boundary of the two-ray walk at `R_0`**: the point mass at `R_0` is a Martin
reference of the walk's mean matrix; `𝔥⁺` and `𝔥⁻` are minimal harmonic, both one at `R_0`; the
minimal Martin boundary is exactly two distinct points whose kernels are `𝔥⁺` and `𝔥⁻`; the
representing measure of `cp·𝔥⁺ + cm·𝔥⁻` is `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`; and the rules
`R_n` converge to the first point as `n → +∞` and to the second as `n → −∞`. -/
theorem minimalMartinBoundary_walkLaw :
    IsMartinReference (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) ∧
      IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) risingHarmonic ∧
      IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) fallingHarmonic ∧
      risingHarmonic 0 = 1 ∧ fallingHarmonic 0 = 1 ∧
      ∃ ξp ξm, ξp ≠ ξm ∧
        minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} ∧
        (fun x => martinKernelAt x ξp) = risingHarmonic ∧
        (fun x => martinKernelAt x ξm) = fallingHarmonic ∧
        (∀ (cp cm : ℝ) (hh : IsExcessive (twoRayWalk.meanMatrix walkLaw.rows) fun n =>
            ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n)
          (hfin : ∀ n,
            ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n ≠ ⊤),
          martinRepresentingMeasure (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) hh hfin =
            ENNReal.ofReal cp • Measure.dirac ξp + ENNReal.ofReal cm • Measure.dirac ξm) ∧
        Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
            (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
        Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
            (Pi.single 0 1) n) atBot (𝓝 ξm) := by
  obtain ⟨ξp, ξm, hne, hM, hep, hem⟩ := minimalMartinBoundary_eq_pair
  have hp : ξp ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) :=
    hM ▸ Or.inl rfl
  have hm : ξm ∈ minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) :=
    hM ▸ Or.inr rfl
  obtain ⟨t1, t2⟩ := tendsto_ofIndex_of_martinKernelAt hp.1 hm.1 hep hem
  exact ⟨isMartinReference_single_zero, isMinimalHarmonic_risingHarmonic,
    isMinimalHarmonic_fallingHarmonic, risingHarmonic_zero, fallingHarmonic_zero, ξp, ξm, hne, hM,
    hep, hem, fun _ _ hh hfin => martinRepresentingMeasure_combination hp hm hep hem hh hfin, t1,
    t2⟩

/-- **The whole Martin boundary of the two-ray walk at `R_0`**: it is exactly two distinct points,
whose kernels are `𝔥⁺` and `𝔥⁻`, and it equals the minimal Martin boundary. -/
theorem martinBoundary_walkLaw :
    martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) =
        minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) ∧
      ∃ ξp ξm, ξp ≠ ξm ∧
        martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} ∧
        (fun x => martinKernelAt x ξp) = risingHarmonic ∧
        (fun x => martinKernelAt x ξm) = fallingHarmonic := by
  obtain ⟨ξp, ξm, hne, hM, hep, hem⟩ := minimalMartinBoundary_eq_pair
  exact ⟨martinBoundary_eq_minimalMartinBoundary, ξp, ξm, hne,
    martinBoundary_eq_minimalMartinBoundary.trans hM, hep, hem⟩

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars

end
