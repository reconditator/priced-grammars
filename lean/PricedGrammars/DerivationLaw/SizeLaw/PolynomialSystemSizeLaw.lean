/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyCritical
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyHeight
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.OneResidueSizeLaw
import PricedGrammars.DerivationLaw.SizeLaw.ResidueSizeConstants
import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneHeightZero
import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemSizeTail

/-!
# The size law of a polynomial system that finishes

Let `𝔉` be a polynomial system that finishes and `D ≥ 1` a common multiple of the size periods of
its critical classes. For a rule `R` and a residue `j` modulo `D` let `k` be the greatest height of
a critical class through which a size `n ≡ j (mod D)` of `R` passes, `0` if there is none. If
`k = 0` the coefficients `a_n(R)`, `n ≡ j`, are geometrically small. If `k ≥ 1`, then along
`n ≡ j (mod D)` one has
`a_n(R) ~ D c_{R,j} · 2^{−k} / Γ(1 − 2^{−k}) · n^{−1−2^{−k}}` with `c_{R,j} > 0`. The size constant
`c` of the system and the constants `c_{R,j}` at the residues are defined from the system and `D`;
`c_{R,j}` is the mass of the residue times the size constant of the residue copy at the pair
`(R, j)`.

## Main definitions

* `MonotonePolySystem.sizeConstant` — the size constant `c`.
* `MonotonePolySystem.residueSizeConstant` — the size constant `c_{R,j}` at a residue.

## Main results

All for a system that finishes (`leastSolution = 1`); the statements on residues at a common
multiple `D ≥ 1` of the size periods.

* `MonotonePolySystem.isSizeConstant_sizeConstant` — `c` solves the recursion at every family of
  Perron pairs, and is its only solution
  (`PricedGrammars.DepthTail.IsSizeConstant.eq_sizeConstant`).
* `MonotonePolySystem.sizeConstant_eq_of_tendsto` — `c_R` is the limit of
  `(1 − y_R(s)) / (1 − s) ^ (2^{−h(R)})` as `s ↑ 1`
  (`MonotonePolySystem.tendsto_one_sub_tsum_div_rpow`).
* `MonotonePolySystem.tendsto_rpow_mul_tsum_tail_sizeConstant` — the tail of the sizes at a rule of
  positive height.
* `MonotonePolySystem.isEquivalent_treeCoeff_residue` — the size law on a residue.
* `MonotonePolySystem.exists_geometric_treeCoeff_of_criticalHeightAt_eq_zero` — the residues of
  height zero.
* `MonotonePolySystem.residueSizeConstant_of_mem_class`,
  `MonotonePolySystem.sum_residueSizeConstant` — the values of `c_{R,j}` in a critical class, and at
  any rule their sum over the residues of greatest height.
* `MonotonePolySystem.isEquivalent_treeCoeff_of_classSizePeriod_eq_one` — at a rule of positive
  height, one constant for all `n` when the critical classes of that height which the rule lies in
  or reaches have size period one.

## Modeling decisions

* `sizeConstant` is defined by choosing a solution of the recursion at some family of Perron pairs;
  in a system that finishes the choice does not matter. JUNK VALUE: `0` at a system for which no
  family of Perron pairs admits a solution, which does not happen for a system that finishes.
* "Along `n ≡ j (mod D)`" is the sequence `l ↦ j.val + D * l`.

## Scope

* The hypothesis is that the system finishes at every rule; a system that does not is not treated
  here.
* The constants are not computed in closed form.

## Tags

size law, critical class, height, size period, residue class, tree function
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

universe u' v'

variable {V : Type u'} [Fintype V] [DecidableEq V]

/-! ### The size constant as a function of the system -/

open scoped Classical in
/-- The **size constant** of a system: the solution of the recursion of the size constant at a
family of Perron pairs of the critical classes. In a system that finishes it does not depend on the
family. JUNK VALUE: `0` where no family of Perron pairs admits a solution. -/
def sizeConstant (F : MonotonePolySystem V) : V → ℝ :=
  if h : ∃ c : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsSizeConstant F u v c then h.choose else 0

/-- The **size constant at a residue** `c_{R,j}`: the mass of the sizes of `R` on the residue `j`
times the size constant of the residue copy at `(R, j)`. It is `0` at a residue that does not occur
at `R`. -/
def residueSizeConstant (F : MonotonePolySystem.{u', v'} V) (D : ℕ) [NeZero D] (R : V)
    (j : ZMod D) : ℝ :=
  F.residueMass D R j * (F.residueCopy D).sizeConstant (R, j)

section Constant

variable {F : MonotonePolySystem V} (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes a solution of the recursion of the size constant, at any family of
Perron pairs, is the size constant of the system. -/
theorem _root_.PricedGrammars.DepthTail.IsSizeConstant.eq_sizeConstant {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c : V → ℝ} (hc : IsSizeConstant F u v c) :
    c = F.sizeConstant := by
  have h : ∃ c : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsSizeConstant F u v c := ⟨c, u, v, huv, hc⟩
  obtain ⟨u', v', huv', hc'⟩ := h.choose_spec
  rw [sizeConstant, dif_pos h]
  exact isSizeConstant_unique hF huv' hc' huv hc

/-- **The size constant solves the recursion** at every family of Perron pairs of the critical
classes, in a system that finishes. -/
theorem isSizeConstant_sizeConstant {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v) :
    IsSizeConstant F u v F.sizeConstant := by
  obtain ⟨c, hc, -, -⟩ := exists_isSizeConstant hF huv
  rwa [← hc.eq_sizeConstant hF huv]

/-- In a system that finishes the size constant is positive at every rule. -/
theorem sizeConstant_pos (R : V) : 0 < F.sizeConstant R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  exact (isSizeConstant_sizeConstant hF huv).pos hF huv R

/-- In a system that finishes the size constant at `R` is the limit of
`(1 − y_R(s)) / (1 − s) ^ (2^{−h(R)})` as `s ↑ 1`
(`MonotonePolySystem.tendsto_one_sub_tsum_div_rpow`): a number to which this quotient tends is the
size constant. Here `y_R(s) = Σ_n a_n(R) sⁿ`, `a_n(R)` the coefficients of the tree function at `R`,
and `h(R)` is the height of `R`. -/
theorem sizeConstant_eq_of_tendsto {R : V} {x : ℝ}
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, F.treeCoeff R n * s ^ n) /
      (1 - s) ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) (𝓝[<] 1) (𝓝 x)) :
    F.sizeConstant R = x := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  exact tendsto_nhds_unique
    (tendsto_one_sub_tsum_div_rpow hF huv (isSizeConstant_sizeConstant hF huv) R) h

/-- Two systems that finish have the same size constant at two rules with the same coefficients and
the same height. -/
theorem sizeConstant_eq_of_treeCoeff_eq {W : Type*} [Fintype W] [DecidableEq W]
    {F' : MonotonePolySystem W} (hF' : F'.leastSolution = 1) {R : V} {R' : W}
    (h : ∀ n, F.treeCoeff R n = F'.treeCoeff R' n)
    (hh : ruleHeight F.meanMatrix R = ruleHeight F'.meanMatrix R') :
    F.sizeConstant R = F'.sizeConstant R' := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F'.meanMatrix_nonneg
  refine sizeConstant_eq_of_tendsto hF ?_
  simp_rw [h, hh]
  exact tendsto_one_sub_tsum_div_rpow hF' huv (isSizeConstant_sizeConstant hF' huv) R'

/-- **The tail of the sizes, for any number of critical classes and any size periods**, with the
size constant of the system. In a system that finishes a rule `R` of height `k ≥ 1` has
`n ^ (2^{−k}) Σ_{l > n} a_l(R) → c_R / Γ(1 − 2^{−k})`, `a_l(R)` the coefficients of the tree
function at `R` and `c_R` the size constant at `R`. -/
theorem tendsto_rpow_mul_tsum_tail_sizeConstant {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ *
      ∑' l, F.treeCoeff R (l + (n + 1))) atTop
      (𝓝 (F.sizeConstant R / Real.Gamma (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹))) := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  exact tendsto_rpow_mul_tsum_tail_treeCoeff hF huv (isSizeConstant_sizeConstant hF huv) hR

end Constant

/-! ### The constants at the residues -/

section Residue

variable {F : MonotonePolySystem.{u', v'} V} {D : ℕ} [NeZero D]

/-- In a system that finishes the constant `c_{R,j}` is positive at a residue `j` that occurs at
`R`. -/
theorem residueSizeConstant_pos (hF : F.leastSolution = 1) {R : V} {j : ZMod D}
    (hj : 0 < F.residueMass D R j) : 0 < F.residueSizeConstant D R j :=
  mul_pos hj (sizeConstant_pos
    (leastSolution_residueCopy D (isProbabilistic_of_leastSolution_eq_one F hF)) _)

/-- The constant `c_{R,j}` is zero at a residue `j` that does not occur at `R`. -/
theorem residueSizeConstant_of_residueMass_eq_zero {R : V} {j : ZMod D}
    (hj : F.residueMass D R j = 0) :
    F.residueSizeConstant D R j = 0 := by
  rw [residueSizeConstant, hj, zero_mul]

variable (hF : F.leastSolution = 1) (hD : F.IsSizePeriodMultiple D)
include hF hD

/-- In a system that finishes, with `D ≥ 1` a common multiple of the size periods, the size constant
of the residue copy solves the recursion at the lifted Perron pairs. -/
theorem isSizeConstant_residueCopy {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v) :
    IsSizeConstant (F.residueCopy D) (F.residueLeftFamily D u) (F.residueRightFamily D v)
      (F.residueCopy D).sizeConstant :=
  isSizeConstant_sizeConstant
    (leastSolution_residueCopy D (isProbabilistic_of_leastSolution_eq_one F hF))
    (isPerronFamily_residueCopy hF hD huv)

/-- **The constants inside a critical class.** In a system that finishes let `D ≥ 1` be a common
multiple of the size periods and `T` a rule of a critical class of size period `d`. At every residue
`j` that occurs at `T`, `c_{T,j} = (d / D) c_T`, `c_T` the size constant at `T` and `c_{T,j}` that
at the residue `j`. -/
theorem residueSizeConstant_of_mem_class {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {T : V}
    (hT : T ∈ C) {j : ZMod D} (hj : 0 < F.residueMass D T j) :
    F.residueSizeConstant D T j = (F.classSizePeriod C / D : ℝ) * F.sizeConstant T := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  exact residueMass_mul_eq_of_mem_class hF hD huv (isSizeConstant_sizeConstant hF huv)
    (isSizeConstant_residueCopy hF hD huv) hC hT hj

/-- **The constants over the residues of greatest height sum to the size constant.** In a system
that finishes, with `D ≥ 1` a common multiple of the size periods, at every rule `R` the size
constants `c_{R,j}` at the residues `j` whose height is that of `R` sum to the size constant `c_R`.
-/
theorem sum_residueSizeConstant (R : V) :
    ∑ j with F.criticalHeightAt D R j = ruleHeight F.meanMatrix R, F.residueSizeConstant D R j =
      F.sizeConstant R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  have h := sum_residueMass_mul_eq hF hD huv (isSizeConstant_sizeConstant hF huv)
    (isSizeConstant_residueCopy hF hD huv) R
  simp_rw [ruleHeight_residueCopy_eq_criticalHeightAt hF hD] at h
  exact h

/-! ### The size law -/

/-- **The size law on a residue.** In a system that finishes, with `D ≥ 1` a common multiple of the
size periods, let `k ≥ 1` be the greatest height of a critical class through which a size
`n ≡ j (mod D)` of `R` passes. Then along `n ≡ j (mod D)`
`a_n(R) ~ D c_{R,j} · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`, `a_n(R)` the coefficients of the
tree function at `R`, and the size constant `c_{R,j}` of `R` at the residue `j` is positive
(`MonotonePolySystem.residueSizeConstant_pos`). -/
theorem isEquivalent_treeCoeff_residue {R : V} {j : ZMod D} (hk : 1 ≤ F.criticalHeightAt D R j) :
    IsEquivalent atTop (fun l : ℕ => F.treeCoeff R (j.val + D * l))
      (fun l : ℕ => D * F.residueSizeConstant D R j * (((2 : ℝ) ^ F.criticalHeightAt D R j)⁻¹ /
        Real.Gamma (1 - ((2 : ℝ) ^ F.criticalHeightAt D R j)⁻¹)) *
          ((j.val + D * l : ℕ) : ℝ) ^ (-(1 + ((2 : ℝ) ^ F.criticalHeightAt D R j)⁻¹))) := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  have hj : 0 < F.residueMass D R j := by
    by_contra h
    rw [criticalHeightAt_eq_zero_of_residueMass_eq_zero hP
      (le_antisymm (not_lt.1 h) (F.residueMass_nonneg D R j))] at hk
    omega
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  have hr : F.residueRep D (R, j) = j.val := if_pos hj
  have hh := ruleHeight_residueCopy_eq_criticalHeightAt hF hD R j
  have h := isEquivalent_treeCoeff_of_residue (leastSolution_residueCopy D hP)
    (isPerronFamily_residueCopy hF hD huv) (isSizeConstant_residueCopy hF hD huv) (NeZero.pos D)
    (fun E hE => exists_sizePeriod_dvd_of_isCriticalClass_residueCopy hF hD hE) (R := (R, j))
    (fun n hn => (mod_eq_residueRep_of_treeCoeff_ne_zero hP (R, j) hn).trans hr) (by rwa [hh])
  rw [hh] at h
  have h2 := (IsEquivalent.refl (u := fun _ : ℕ => F.residueMass D R j)).mul h
  refine (h2.congr_left (.of_forall fun l => ?_)).congr_right (.of_forall fun l => ?_)
  · have h3 := residueMass_mul_treeCoeff_residueCopy D hP R j (j.val + D * l)
    rw [if_pos (by simp)] at h3
    exact h3
  · simp only [Pi.mul_apply, residueSizeConstant]
    ring

/-- **The residues of height zero.** In a system that finishes, with `D ≥ 1` a common multiple of
the size periods, there are `r < 1` and `K` with `a_n(R) ≤ K rⁿ` for every rule `R` and every `n`
whose residue modulo `D` has height zero at `R`, `a_n(R)` the coefficients of the tree function at
`R`. -/
theorem exists_geometric_treeCoeff_of_criticalHeightAt_eq_zero :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ (R : V) (n : ℕ), F.criticalHeightAt D R (n : ZMod D) = 0 →
      F.treeCoeff R n ≤ K * r ^ n := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_treeCoeff_of_ruleHeight_eq_zero
    (leastSolution_residueCopy D hP)
  refine ⟨r, hr0, hr1, K, fun R n hn => ?_⟩
  have h1 := hK (R, (n : ZMod D)) (by rwa [ruleHeight_residueCopy_eq_criticalHeightAt hF hD]) n
  have h2 := residueMass_mul_treeCoeff_residueCopy D hP R (n : ZMod D) n
  rw [if_pos rfl] at h2
  rw [← h2]
  refine (mul_le_of_le_one_left ((F.residueCopy D).treeCoeff_nonneg _ n) ?_).trans h1
  rw [← sum_residueMass_eq_one hF D R]
  exact Finset.single_le_sum (fun i _ => F.residueMass_nonneg D R i) (Finset.mem_univ _)

omit hD in
/-- **One constant for all sizes.** In a system that finishes let `R` have height `k ≥ 1`, and let
every critical class of height `k` that `R` lies in or reaches have size period one. Then along all
`n`, `a_n(R) ~ c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`, `a_n(R)` the coefficients of the
tree function at `R` and `c_R` the size constant at `R`. The lower classes may have any size period.
-/
theorem isEquivalent_treeCoeff_of_classSizePeriod_eq_one {R : V}
    (hR : 1 ≤ ruleHeight F.meanMatrix R)
    (hper : ∀ C, IsCriticalClass F.meanMatrix C → ReachesClass F.meanMatrix R C →
      classHeight F.meanMatrix C = ruleHeight F.meanMatrix R → F.classSizePeriod C = 1) :
    IsEquivalent atTop (F.treeCoeff R)
      (fun n : ℕ => F.sizeConstant R * (((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ /
        Real.Gamma (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹)) *
          (n : ℝ) ^ (-(1 + ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹))) := by
  obtain ⟨D, hD0, hD⟩ := exists_isSizePeriodMultiple hF
  have : NeZero D := ⟨hD0.ne'⟩
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  refine isEquivalent_of_forall_residue hD0 fun r hr => ?_
  have hh := (residueMass_pos_and_ruleHeight_eq_of_classSizePeriod_eq_one hF hD hR hper
    (r : ZMod D)).2
  rw [ruleHeight_residueCopy_eq_criticalHeightAt hF hD] at hh
  have hω : F.residueSizeConstant D R (r : ZMod D) = F.sizeConstant R / D :=
    residueMass_mul_eq_div_of_classSizePeriod_eq_one hF hD huv (isSizeConstant_sizeConstant hF huv)
      (isSizeConstant_residueCopy hF hD huv) hR hper _
  have h := isEquivalent_treeCoeff_residue hF hD (R := R) (j := (r : ZMod D)) (by rwa [hh])
  rw [hh, hω, ZMod.val_cast_of_lt hr, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hD0.ne')] at h
  exact h

end Residue

end MonotonePolySystem
