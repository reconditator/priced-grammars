/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation
import PricedGrammars.Witness.CountableInexactChainConeWitness

/-!
# The pass/stop chain: the Martin boundary is one point

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`),
`CountableSkeleton.passStop`, the mean matrix of the law `(1/2, 1/2)` moves from
`R_n` to `R_{n+1}` with mean `1/2`, so its tree-law visitation is `G(x, y) = 2^{−(y−x)}` for `x ≤ y`
and `0` otherwise. The point mass at the start rule `R_0` is therefore a Martin reference, and the
Martin kernel there is `K(x, y) = 2^x` for `x ≤ y`. Every point of the Martin boundary has the
kernel `2^n`, the doubling function normalised to one at `R_0`; that function is minimal harmonic
(the ray of the harmonic part is extreme); so the Martin boundary and the minimal Martin boundary
are the same single point, to which the rules `R_n` converge.

## Main results

* `CountableSkeleton.InexactChainWitness.treeLawVisitation_halfLaw` — the tree-law visitation of the
  law's mean matrix.
* `CountableSkeleton.InexactChainWitness.isMartinReference_single_zero` — the point mass at `R_0`
  is a Martin reference of the law's mean matrix.
* `CountableSkeleton.InexactChainWitness.martinKernelAt_eq_two_pow` — every point of the Martin
  boundary at `R_0` has the kernel `2^n`.
* `CountableSkeleton.InexactChainWitness.isMinimalHarmonic_two_pow` — `2^n` is minimal harmonic.
* `CountableSkeleton.InexactChainWitness.martinBoundary_halfLaw` — the packaged statement: the
  Martin reference; `2^n` minimal harmonic and the harmonic part at the solved charge; one point
  `ξ` that is the whole Martin boundary and the whole minimal Martin boundary, with kernel `2^n`,
  the limit of the rules `R_n`, and representing measure `c · δ_ξ` for the multiple `c · 2^n`.

## Modeling decisions

* The reference is the point mass at the start rule `R_0` (`Pi.single 0 1`); the kernel of the
  boundary point is read at that reference, so it is one at `R_0`.
* Multiples of `2^n` carry a real coefficient `c ≥ 0` read by `ENNReal.ofReal`, as in
  `CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_ray`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and one law on
it; nothing here is a result about every admissible grammar. The spine's path law on this chain is
not treated here.

## Tags

witness, countable skeleton, chain grammar, Martin boundary, minimal Martin boundary, minimal
harmonic function, tree-law visitation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter MeasureTheory NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-! ### The tree-law visitation and the Martin kernel at `R_0` -/

/-- The powers of the mean matrix of the law `(1/2, 1/2)` on the pass/stop chain:
`M^j(n, S) = 2^{−j}` at `S = n + j` and `0` elsewhere. -/
theorem meanMatrix_halfLaw_pow_apply (j n S : ℕ) :
    (passStop.meanMatrix halfLaw.rows ^ j) n S = if S = n + j then 2⁻¹ ^ j else 0 := by
  rw [chain_meanMatrix_pow_apply]
  simp [chainMean_halfLaw]

/-- **The tree-law visitation of the mean matrix of the law `(1/2, 1/2)` on the pass/stop chain**:
`G(x, y) = 2^{−(y−x)}` for `x ≤ y`, and `0` for `x > y`. -/
theorem treeLawVisitation_halfLaw (x y : ℕ) :
    (passStop.meanMatrix halfLaw.rows).green x y = if x ≤ y then 2⁻¹ ^ (y - x) else 0 := by
  rw [green_apply]
  simp_rw [meanMatrix_halfLaw_pow_apply]
  split_ifs with h
  · rw [tsum_eq_single (y - x) fun j hj => if_neg (by omega), if_pos (by omega)]
  · exact ENNReal.tsum_eq_zero.2 fun j => if_neg (by omega)

/-- **The point mass at `R_0` is a Martin reference** of the mean matrix of the law `(1/2, 1/2)` on
the pass/stop chain. -/
theorem isMartinReference_single_zero :
    IsMartinReference (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) := by
  refine (isMartinReference_single_iff _ 0).2 fun y => ?_
  rw [treeLawVisitation_halfLaw, if_pos (Nat.zero_le y)]
  exact ⟨pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)⟩

/-- **The Martin kernel at `R_0`**: `K(x, y) = 2^x` for `x ≤ y`, for the mean matrix of the law
`(1/2, 1/2)` on the pass/stop chain. -/
theorem martinKernel_halfLaw_of_le {x y : ℕ} (hxy : x ≤ y) :
    martinKernel (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) x y = 2 ^ x := by
  rw [martinKernel_apply, refGreen_single, treeLawVisitation_halfLaw, treeLawVisitation_halfLaw,
    if_pos hxy, if_pos (Nat.zero_le y), Nat.sub_zero]
  have hy : (2⁻¹ : ℝ≥0∞) ^ y = 2⁻¹ ^ (y - x) * 2⁻¹ ^ x := by
    rw [← pow_add, Nat.sub_add_cancel hxy]
  have ha : (2⁻¹ : ℝ≥0∞) ^ (y - x) ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hb : (2⁻¹ : ℝ≥0∞) ^ (y - x) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  rw [hy, ← mul_one ((2⁻¹ : ℝ≥0∞) ^ (y - x)), mul_assoc, one_mul,
    ENNReal.mul_div_mul_left _ _ ha hb, one_div, ← ENNReal.inv_pow, inv_inv]

/-! ### The boundary -/

/-- **Every boundary point has the kernel `2^n`**: at a point of the Martin boundary at `R_0` of the
mean matrix of the law `(1/2, 1/2)` on the pass/stop chain, the extended Martin kernel is
`K(x, ξ) = 2^x`. -/
theorem martinKernelAt_eq_two_pow
    {ξ : MartinCompactification (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1)}
    (hξ : ξ ∈ martinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1)) (x : ℕ) :
    martinKernelAt x ξ = 2 ^ x := by
  set f := MartinCompactification.ofIndex (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1)
  have hcl : ξ ∈ closure (Set.range f) := MartinCompactification.denseRange_ofIndex ξ
  have hr : Set.range f = f '' {n | x ≤ n} ∪ f '' Set.Iio x := by
    rw [← Set.image_union, ← Set.image_univ]
    congr 1
    ext n
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio, true_iff]
    omega
  have hF : IsClosed (f '' Set.Iio x) := ((Set.finite_Iio x).image f).isClosed
  rw [hr, closure_union, hF.closure_eq] at hcl
  rcases hcl with h | ⟨n, -, rfl⟩
  · refine closure_minimal (s := _) (t := martinKernelAt x ⁻¹' {2 ^ x}) ?_
      (isClosed_singleton.preimage (continuous_martinKernelAt x)) h
    rintro _ ⟨n, hn, rfl⟩
    exact martinKernel_halfLaw_of_le hn
  · exact absurd hξ (MartinCompactification.ofIndex_notMem_martinBoundary n)

/-- **The doubling function is minimal harmonic** for the mean matrix of the law `(1/2, 1/2)` on the
pass/stop chain. -/
theorem isMinimalHarmonic_two_pow :
    IsMinimalHarmonic (passStop.meanMatrix halfLaw.rows) fun n => 2 ^ n := by
  refine IsMinimalHarmonic.of_forall_le ((isHarmonic_halfLaw_iff _).2 fun n => by simp)
    (fun h => by simpa using congrFun h 0) (fun n => ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    fun v hv hle => ?_
  obtain ⟨c, -, hc1, rfl⟩ := eq_mul_two_pow_of_le hv hle
  exact ⟨ENNReal.ofReal c, ENNReal.ofReal_le_one.2 hc1, rfl⟩

/-! ### Packaged statement -/

/-- **The Martin boundary of the pass/stop chain at `R_0`**: the point mass at `R_0` is a Martin
reference of the mean matrix of the law `(1/2, 1/2)`; the doubling function `2^n` is minimal
harmonic, and it is the harmonic part at the solved charge, at the unit charge and the shares
`InexactChainWitness.shares`; and there is one point `ξ` that is the whole Martin boundary and the
whole minimal Martin boundary, whose kernel is `2^n`, to which the rules `R_n` converge, and whose
point mass, times `c`, is the representing measure of `c · 2^n`. -/
theorem martinBoundary_halfLaw :
    IsMartinReference (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) ∧
      IsMinimalHarmonic (passStop.meanMatrix halfLaw.rows) (fun n => 2 ^ n) ∧
      (∀ n, passStop.harmonicPart passStop.unitCharge shares solvedCharge n = 2 ^ n) ∧
      ∃ ξ, martinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} ∧
        minimalMartinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} ∧
        (fun x => martinKernelAt x ξ) = (fun n => 2 ^ n) ∧
        Tendsto (fun n : ℕ => MartinCompactification.ofIndex (passStop.meanMatrix halfLaw.rows)
          (Pi.single 0 1) n) atTop (𝓝 ξ) ∧
        ∀ (c : ℝ) (hh : IsExcessive (passStop.meanMatrix halfLaw.rows) fun n =>
            ENNReal.ofReal c * 2 ^ n) (hfin : ∀ n, ENNReal.ofReal c * 2 ^ n ≠ ⊤),
          martinRepresentingMeasure (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) hh hfin =
            ENNReal.ofReal c • Measure.dirac ξ := by
  have hπ := isMartinReference_single_zero
  obtain ⟨ξ, hξM, he⟩ := isMinimalHarmonic_two_pow.exists_mem_minimalMartinBoundary hπ
    (by rw [tsum_single_mul, pow_zero])
  have hB : martinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} := by
    ext η
    refine ⟨fun hη => injOn_martinKernelAt hη hξM.1 (funext fun x => ?_), fun hη => ?_⟩
    · change martinKernelAt x η = martinKernelAt x ξ
      rw [martinKernelAt_eq_two_pow hη x, ← congrFun he x]
    · rw [Set.mem_singleton_iff.1 hη]
      exact hξM.1
  have hM : minimalMartinBoundary (passStop.meanMatrix halfLaw.rows) (Pi.single 0 1) = {ξ} :=
    Set.Subset.antisymm (hB ▸ minimalMartinBoundary_subset_martinBoundary)
      (Set.singleton_subset_iff.2 hξM)
  refine ⟨hπ, isMinimalHarmonic_two_pow, harmonicPart_eq, ξ, hB, hM, he.symm, ?_,
    fun c hh hfin => ?_⟩
  · refine (MartinCompactification.tendsto_ofIndex_iff (y := fun n : ℕ => n)
      (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) hξM.1).2 fun x => ?_
    rw [martinKernelAt_eq_two_pow hξM.1 x]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with n hn
    exact (martinKernel_halfLaw_of_le hn).symm
  · have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac ξ) := ⟨by
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    refine martinRepresentingMeasure_eq_of_eq_lintegral hπ ?_ hh hfin fun x => ?_
    · have hMc := (measurableSet_minimalMartinBoundary hπ).compl
      rw [Measure.smul_apply, Measure.dirac_apply' _ hMc,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hξM), smul_zero]
    · rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_martinKernelAt x),
        martinKernelAt_eq_two_pow hξM.1 x, smul_eq_mul]

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
