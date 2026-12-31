/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneHeightZero
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Estimation.CriticalChargeTail

/-!
# The size law of a proper law, for any critical classes and any size periods

Let `Q` be a proper law on a finite skeleton, `q_R` the probability that a derivation from the rule
`R` finishes and `Q_R(|τ| = n)` the probability that it has exactly `n` nodes. A critical class of
the mean matrix `M_Q` finishes surely when `q = 1` on it. The height of such a class is the greatest
number of critical classes on a chain going down from it, itself included. The critical height
`height_cr(R)` of a rule is the greatest height of such a class that a derivation of positive
probability from `R` passes through, `0` if there is none; `height_cr(R, j)` is the same over the
derivations of size `≡ j (mod D)`. The size period of a class is the gcd of the differences of the
sizes of the derivations of positive probability from one of its rules, and `D ≥ 1` is a common
multiple of the size periods of the critical classes that finish surely.

**The three cases.** At every rule `R` and residue `j` modulo `D` exactly one of these holds
(`PricedGrammars.Skeleton.exists_sizeLaw_residue`):

1. no derivation of positive probability from `R` has a size `≡ j`, and `Q_R(|τ| = n) = 0` at every
   `n ≡ j`;
2. some such derivation has a size `≡ j` and `height_cr(R, j) = 0`, and `Q_R(|τ| = n) ≤ K rⁿ`
   along `n ≡ j`, with one `K` and one `r < 1` for all such pairs;
3. `k = height_cr(R, j) ≥ 1`, and along `n ≡ j`
   `Q_R(|τ| = n) ~ q_R D c_{R,j} · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`, where `q_R > 0` and
   the size constant `c_{R,j}` of the rule at the residue is positive.

**The tail.** Where `k = height_cr(R) ≥ 1`,
`n^{2^{−k}} Q_R(n < |τ| < ∞) → q_R c_R / Γ(1 − 2^{−k})`, a positive limit, `c_R` the size constant
of the rule (`PricedGrammars.Skeleton.tendsto_rpow_mul_tail_nodeCount`). No condition on the size
periods enters.

**One constant for all sizes.** Where `k = height_cr(R) ≥ 1` and every critical class of height `k`
that finishes surely and that a derivation of positive probability from `R` passes through has size
period one, along all `n` `Q_R(|τ| = n) ~ q_R c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`
(`PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_sizePeriod_eq_one`). The classes of
smaller height may have any size period.

**What is not asked.** `M_Q` need not be irreducible; no size period need be one, except as said for
one constant; productions may have probability zero; no rule need finish with probability one.

## Main results

All at a proper law `Q`; those with a residue at a common multiple `D ≥ 1` of the size periods.

* `PricedGrammars.Skeleton.exists_sizeLaw_residue` — the three cases.
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_residue`,
  `PricedGrammars.Skeleton.exists_geometric_strataSum_of_criticalHeightAt_eq_zero`,
  `PricedGrammars.Skeleton.strataSum_eq_zero_of_forall_ne` — the cases one at a time.
* `PricedGrammars.Skeleton.tendsto_rpow_mul_tail_nodeCount`,
  `PricedGrammars.Skeleton.exists_geometric_strataSum_of_criticalHeight_eq_zero` — the tail, and the
  geometric bound at critical height zero.
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_sizePeriod_eq_one` — one constant for
  all sizes.
* `PricedGrammars.Skeleton.residueSizeConstant_of_mem_isFinishingCriticalClass`,
  `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_mem_isFinishingCriticalClass` — at a
  rule of a critical class of size period `d`, `c_{R,j} = (d / D) c_R` at every residue that occurs.
* `PricedGrammars.Skeleton.sum_residueSizeConstant` — the `c_{R,j}` over the residues of greatest
  critical height sum to `c_R`.
* `PricedGrammars.Skeleton.sizeLaw_of_unique_isFinishingCriticalClass`,
  `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_residue_of_criticalHeightAt_eq_one`,
  `PricedGrammars.Skeleton.sum_residueSizeConstant_of_criticalHeight_eq_one` — one critical class,
  and critical height one, with the factor `1 / (2 √π)` and the power `n^{−3/2}`.
* `PricedGrammars.Skeleton.isGreatest_criticalHeight`,
  `PricedGrammars.Skeleton.isGreatest_criticalHeightAt` — where there is such a derivation, a
  critical height is the greatest number of critical classes that finish surely on one downward path
  of a derivation of positive probability from the rule, of a size on the residue in the second.
* `PricedGrammars.Skeleton.exists_sizePeriod_eq_of_isFinishingCriticalClass` — the rules of such a
  class have one positive size period.
* `PricedGrammars.Skeleton.extinctionVector_eq_zero_of_forall_le_one` — a critical class none of
  whose productions of positive probability refers twice into it never finishes.

## Modeling decisions

* The probability of exactly `n` nodes is `(G.strataSum Q R n 1).toReal`. The tail
  `Q_R(n < |τ| < ∞)` is the sum over the derivations, which are finite.
* "Along `n ≡ j (mod D)`" is the sequence `l ↦ j.val + D * l`; the exponent `2^{−k}` is written
  `((2 : ℝ) ^ k)⁻¹`.
* No hypothesis asks that a rule finishes with probability one; `q_R` appears as a factor.
* JUNK VALUE: at a residue that no size has, the critical height is `0`
  (`PricedGrammars.Skeleton.criticalHeightAt_eq_zero_of_forall_notMem`). The first two cases are
  told apart by the sizes and not by the critical height.

## Scope

* The size constants are given by a recursion along the critical heights and not in closed form.
* At critical height zero an upper bound is stated and no asymptotic.
* No rate of convergence is stated. Finite skeletons only.

## Tags

size of a derivation, size law, critical class, critical height, size period, tail
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars.DepthTail PricedGrammars.DerivationNodes
open scoped Topology ENNReal

noncomputable section

/-- The factor `2^{−k} / Γ(1 − 2^{−k})` at `k = 1` is `1 / (2 √π)`. -/
theorem Real.inv_two_div_Gamma_one_sub :
    ((2 : ℝ) ^ 1)⁻¹ / Real.Gamma (1 - ((2 : ℝ) ^ 1)⁻¹) = 1 / (2 * √Real.pi) := by
  rw [pow_one, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  ring

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  (hQ : G.IsProperLaw Q)
include hQ

/-! ### The data -/

/-- **The size period of a critical class that finishes surely**: the sizes of all its rules have
the same size period, and it is positive. Here `Q` is a proper law. -/
theorem exists_sizePeriod_eq_of_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) :
    ∃ d, 0 < d ∧ ∀ R ∈ C, sizePeriod (G.sizeSupport Q R) = d :=
  ⟨_, MonotonePolySystem.classSizePeriod_pos (leastSolution_conditionedSystem hQ)
    ((isCriticalClass_conditionedSystem_iff hQ).2 hC).1, fun _ hR =>
      (classSizePeriod_conditionedSystem hQ hC hR).symm⟩

/-- **The critical height at a residue, on derivations.** Let `D ≥ 1` be a common multiple of the
size periods of the critical classes that finish surely and let some derivation of positive
probability from `R` have a size `≡ j (mod D)`. Then `height_cr(R, j)` is the greatest number of
such classes met by one downward path of a derivation of positive probability from `R` of size
`≡ j (mod D)`. Here `Q` is a proper law. -/
theorem isGreatest_criticalHeightAt {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) {R : V}
    {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) :
    IsGreatest {ℓ : ℕ | ∃ τ : G.Derivation R, 0 < τ.prob Q ∧
        (DerivationLaw.nodeCount τ : ZMod D) = j ∧
          ∃ ν : Node τ, (finishingCriticalClassesOnPath Q ν).ncard = ℓ}
            (G.criticalHeightAt Q D R j) := by
  obtain ⟨n, hn, -⟩ := id hj
  obtain ⟨τ, -, hτ⟩ := mem_sizeSupport_iff.1 hn
  have hR := extinctionVector_pos_of_prob_pos hQ τ hτ
  have h := isGreatest_criticalHeightAt_conditionedSystem hQ hR 0
    ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD)
    ((residueMass_conditionedSystem_pos_iff hQ hR 0).2 hj)
  simp_rw [conditionedCriticalClassesOnPath_eq hQ, criticalHeightAt_conditionedSystem hQ] at h
  exact h

omit [DecidableEq V] in
/-- A rule with positive finishing probability has a size. Here `Q` is a proper law. -/
theorem sizeSupport_nonempty {R : V} (hR : 0 < G.extinctionVector Q R) :
    (G.sizeSupport Q R).Nonempty := by
  rw [← sizes_conditionedSystem hQ hR 0]
  exact MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) (R, 0)

/-- **The critical height of a rule, on derivations.** At a rule `R` with `q_R > 0` the critical
height is the greatest number of critical classes that finish surely met by one downward path of a
derivation of positive probability from `R`. Here `Q` is a proper law. -/
theorem isGreatest_criticalHeight {R : V} (hR : 0 < G.extinctionVector Q R) :
    IsGreatest {ℓ : ℕ | ∃ τ : G.Derivation R, 0 < τ.prob Q ∧
        ∃ ν : Node τ, (finishingCriticalClassesOnPath Q ν).ncard = ℓ} (G.criticalHeight Q R) := by
  obtain ⟨D, hD0, hD⟩ := exists_isSizePeriodMultiple hQ
  have : NeZero D := ⟨hD0.ne'⟩
  have hle : ∀ j, G.criticalHeightAt Q D R j ≤ G.criticalHeight Q R := fun j => by
    rw [criticalHeight_eq_sup Q D R]
    exact Finset.le_sup (f := G.criticalHeightAt Q D R) (Finset.mem_univ j)
  constructor
  · obtain ⟨j, hj, hmet⟩ : ∃ j, G.criticalHeightAt Q D R j = G.criticalHeight Q R ∧
        ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (G.criticalHeightAt Q D R)
      rw [← criticalHeight_eq_sup Q D R] at hj
      by_cases hmet : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j
      · exact ⟨j, hj.symm, hmet⟩
      · rw [criticalHeightAt_eq_zero_of_forall_notMem fun n hn h => hmet ⟨n, hn, h⟩] at hj
        obtain ⟨n, hn⟩ := sizeSupport_nonempty hQ hR
        exact ⟨n, le_antisymm (hle n) (hj ▸ Nat.zero_le _), n, hn, rfl⟩
    obtain ⟨τ, hτ, -, ν, hν⟩ := (isGreatest_criticalHeightAt hQ hD hmet).1
    exact ⟨τ, hτ, ν, hν.trans hj⟩
  · rintro ℓ ⟨τ, hτ, ν, hν⟩
    exact ((isGreatest_criticalHeightAt hQ hD
      ⟨_, mem_sizeSupport_iff.2 ⟨τ, rfl, hτ⟩, rfl⟩).2 ⟨τ, hτ, rfl, ν, hν⟩).trans (hle _)

/-- **The critical height inside a critical class.** Let `D ≥ 1` be a common multiple of the size
periods of the critical classes that finish surely. At a rule `R` of such a class `C`,
`height_cr(R, j)` is the height of `C` at every residue `j` modulo `D` that some size of `R` has.
Here `Q` is a proper law. -/
theorem criticalHeightAt_of_mem_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {R : V}
    (hR : R ∈ C) {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) :
    G.criticalHeightAt Q D R j = classHeight (G.meanMatrix Q) C := by
  have hq : 0 < G.extinctionVector Q R := by rw [hC.2 R hR]; exact one_pos
  rw [← criticalHeightAt_conditionedSystem hQ R 0, ← classHeight_conditionedSystem hQ hC,
    ← MonotonePolySystem.ruleHeight_residueCopy_eq_criticalHeightAt
      (leastSolution_conditionedSystem hQ)
      ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD)]
  exact MonotonePolySystem.ruleHeight_residueCopy_of_mem (leastSolution_conditionedSystem hQ)
    ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD)
      ((isCriticalClass_conditionedSystem_iff hQ).2 hC) hR
    ((residueMass_conditionedSystem_pos_iff hQ hq 0).2 hj)

/-- A rule of positive critical height has positive finishing probability. Here `Q` is a proper law.
-/
theorem extinctionVector_pos_of_one_le_criticalHeight {R : V} (hk : 1 ≤ G.criticalHeight Q R) :
    0 < G.extinctionVector Q R := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rw [← extinctionProb_offspringSystem hQ]
    exact ENNReal.toReal_nonneg
  · rw [criticalHeight_eq_zero_of_extinctionVector_eq_zero hQ h.symm] at hk
    omega

omit [DecidableEq V] in
/-- The probability of exactly `n` nodes is at most the `n`-th coefficient of the conditioned
system. Here `Q` is a proper law. -/
theorem toReal_strataSum_le_treeCoeff_conditionedSystem (R : V) (n : ℕ) :
    (G.strataSum Q R n 1).toReal ≤ (G.conditionedSystem Q hQ).treeCoeff (R, 0) n := by
  rw [toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R 0]
  refine mul_le_of_le_one_left ((G.conditionedSystem Q hQ).treeCoeff_nonneg _ n) ?_
  rw [extinctionVector_eq_toReal_mass hQ]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact DerivationLaw.mass_le_one _ R)

/-! ### The tail -/

/-- **The tail of the size.** Let the critical height `k` of `R` be positive. Then
`n^{2^{−k}} Q_R(n < |τ| < ∞) → q_R c_R / Γ(1 − 2^{−k})`, and `q_R c_R > 0`
(`PricedGrammars.Skeleton.extinctionVector_pos_of_one_le_criticalHeight`,
`PricedGrammars.Skeleton.sizeConstant_pos`). There is no hypothesis on the size periods. Here `Q` is
a proper law, `q_R` the probability that a derivation from `R` finishes and `c_R` the size constant
of `R`. -/
theorem tendsto_rpow_mul_tail_nodeCount {R : V} (hk : 1 ≤ G.criticalHeight Q R) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      (∑' τ : G.Derivation R, if n < DerivationLaw.nodeCount τ then
        ENNReal.ofReal (τ.prob Q) else 0).toReal) atTop
      (𝓝 (G.extinctionVector Q R * G.sizeConstant Q hQ R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  have h := MonotonePolySystem.tendsto_rpow_mul_tsum_tail_sizeConstant
    (leastSolution_conditionedSystem hQ)
    (R := (R, 0)) (by rwa [ruleHeight_conditionedSystem hQ])
  rw [ruleHeight_conditionedSystem hQ] at h
  rw [mul_div_assoc]
  refine (h.const_mul (G.extinctionVector Q R)).congr fun n => ?_
  rw [tsum_ite_lt_nodeCount_eq, ENNReal.tsum_toReal_eq fun k => by
    rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0]; exact ENNReal.ofReal_ne_top]
  simp_rw [toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R 0]
  rw [tsum_mul_left]
  ring

/-- **The size at critical height zero.** There are `r < 1` and `K` with `Q_R(|τ| = n) ≤ K rⁿ` for
all `n` and every rule `R` with `height_cr(R) = 0`. Here `Q` is a proper law. -/
theorem exists_geometric_strataSum_of_criticalHeight_eq_zero :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ R, G.criticalHeight Q R = 0 → ∀ n,
      (G.strataSum Q R n 1).toReal ≤ K * r ^ n := by
  obtain ⟨r, hr0, hr1, K, hK⟩ :=
    MonotonePolySystem.exists_geometric_treeCoeff_of_ruleHeight_eq_zero
      (leastSolution_conditionedSystem hQ)
  exact ⟨r, hr0, hr1, K, fun R hR n =>
    (toReal_strataSum_le_treeCoeff_conditionedSystem hQ R n).trans
    (hK (R, 0) (by rwa [ruleHeight_conditionedSystem hQ]) n)⟩

/-! ### The size law -/

omit [DecidableEq V] hQ in
/-- **A residue that does not occur.** If no derivation of positive probability from `R` has a size
`≡ j (mod D)`, then `Q_R(|τ| = n) = 0` for every `n ≡ j (mod D)`. Here `Q_R(|τ| = n)` is the
probability under the rows `Q` that a derivation from `R` has `n` nodes. -/
theorem strataSum_eq_zero_of_forall_ne {D : ℕ} {R : V} {j : ZMod D}
    (h : ∀ n ∈ G.sizeSupport Q R, (n : ZMod D) ≠ j) {n : ℕ} (hn : (n : ZMod D) = j) :
    G.strataSum Q R n 1 = 0 := by
  by_contra h0
  exact h n (pos_iff_ne_zero.2 h0) hn

/-- **A residue of critical height zero.** Let `D ≥ 1` be a common multiple of the size periods of
the critical classes that finish surely. There are `r < 1` and `K` with `Q_R(|τ| = n) ≤ K rⁿ` for
every rule `R` and every `n` whose residue `j` has `height_cr(R, j) = 0`. Here `Q` is a proper law.
-/
theorem exists_geometric_strataSum_of_criticalHeightAt_eq_zero {D : ℕ} [NeZero D]
    (hD : G.IsSizePeriodMultiple Q D) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ (R : V) (n : ℕ), G.criticalHeightAt Q D R (n : ZMod D) = 0 →
      (G.strataSum Q R n 1).toReal ≤ K * r ^ n := by
  obtain ⟨r, hr0, hr1, K, hK⟩ :=
    MonotonePolySystem.exists_geometric_treeCoeff_of_criticalHeightAt_eq_zero
      (leastSolution_conditionedSystem hQ)
      ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD)
  exact ⟨r, hr0, hr1, K, fun R n hn =>
    (toReal_strataSum_le_treeCoeff_conditionedSystem hQ R n).trans
    (hK (R, 0) n (by rwa [criticalHeightAt_conditionedSystem hQ]))⟩

/-- The size constant `c_{R,j}` is positive where some derivation of positive probability from `R`
has a size `≡ j (mod D)`. Here `Q` is a proper law. -/
theorem residueSizeConstant_pos {D : ℕ} [NeZero D] {R : V} {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) : 0 < G.residueSizeConstant Q hQ D R j := by
  obtain ⟨n, hn, -⟩ := id hj
  obtain ⟨τ, -, hτ⟩ := mem_sizeSupport_iff.1 hn
  exact MonotonePolySystem.residueSizeConstant_pos (leastSolution_conditionedSystem hQ)
    ((residueMass_conditionedSystem_pos_iff hQ (extinctionVector_pos_of_prob_pos hQ τ hτ) 0).2 hj)

/-- **The size law at a residue, for any critical classes and any size periods.** Let `D ≥ 1` be a
common multiple of the size periods of the critical classes that finish surely and let
`k = height_cr(R, j) ≥ 1`. Then along `n ≡ j (mod D)`
`Q_R(|τ| = n) ~ q_R D c_{R,j} · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`, with `c_{R,j} > 0`
(`PricedGrammars.Skeleton.residueSizeConstant_pos`). Here `Q` is a proper law and `q_R` the
probability that a derivation from `R` finishes. -/
theorem isEquivalent_toReal_strataSum_residue {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D)
    {R : V} {j : ZMod D} (hk : 1 ≤ G.criticalHeightAt Q D R j) :
    IsEquivalent atTop (fun l : ℕ => (G.strataSum Q R (j.val + D * l) 1).toReal)
      (fun l : ℕ => G.extinctionVector Q R * D * G.residueSizeConstant Q hQ D R j *
        (((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹ /
          Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹)) *
            ((j.val + D * l : ℕ) : ℝ) ^ (-(1 + ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹))) := by
  have h := MonotonePolySystem.isEquivalent_treeCoeff_residue (leastSolution_conditionedSystem hQ)
    ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD) (R := (R, 0)) (j := j)
    (by rwa [criticalHeightAt_conditionedSystem hQ])
  rw [criticalHeightAt_conditionedSystem hQ] at h
  have h2 := (IsEquivalent.refl (u := fun _ : ℕ => G.extinctionVector Q R)).mul h
  refine (h2.congr_left (.of_forall fun l =>
    (toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R 0 _).symm)).congr_right
      (.of_forall fun l => ?_)
  simp only [Pi.mul_apply, residueSizeConstant]
  ring

/-- **The size law at a residue, in its three cases.** Let `D ≥ 1` be a common multiple of the size
periods of the critical classes that finish surely. At every rule `R` and residue `j` modulo `D`
exactly one of three things happens: no derivation of positive probability from `R` has a size
`≡ j`, and the probability of every such size is zero; some derivation has one and the critical
height at `j` is zero, and the probability of `n` nodes is at most `K rⁿ` along `n ≡ j`, with one
`K` and one `r < 1` for all such pairs; or the critical height at `j` is `k ≥ 1`, and along `n ≡ j`
the probability of `n` nodes is equivalent to a positive multiple of `n^{−1−2^{−k}}`. Here `Q` is a
proper law. -/
theorem exists_sizeLaw_residue {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ (R : V) (j : ZMod D),
      ((¬ ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) ∧ G.criticalHeightAt Q D R j = 0 ∧
        ∀ n : ℕ, (n : ZMod D) = j → G.strataSum Q R n 1 = 0) ∨
      ((∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) ∧ G.criticalHeightAt Q D R j = 0 ∧
        ∀ n : ℕ, (n : ZMod D) = j → (G.strataSum Q R n 1).toReal ≤ K * r ^ n) ∨
      ((∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) ∧ 1 ≤ G.criticalHeightAt Q D R j ∧
        0 < G.extinctionVector Q R ∧ 0 < G.residueSizeConstant Q hQ D R j ∧
        IsEquivalent atTop (fun l : ℕ => (G.strataSum Q R (j.val + D * l) 1).toReal)
          (fun l : ℕ => G.extinctionVector Q R * D * G.residueSizeConstant Q hQ D R j *
            (((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹ /
              Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹)) *
                ((j.val + D * l : ℕ) : ℝ) ^
                  (-(1 + ((2 : ℝ) ^ G.criticalHeightAt Q D R j)⁻¹)))) := by
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_strataSum_of_criticalHeightAt_eq_zero hQ hD
  refine ⟨r, hr0, hr1, K, fun R j => ?_⟩
  by_cases hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j
  · rcases Nat.eq_zero_or_pos (G.criticalHeightAt Q D R j) with h0 | h0
    · exact Or.inr (Or.inl ⟨hj, h0, fun n hn => hK R n (by rw [hn, h0])⟩)
    · obtain ⟨n, hn, -⟩ := id hj
      obtain ⟨τ, -, hτ⟩ := mem_sizeSupport_iff.1 hn
      exact Or.inr (Or.inr ⟨hj, h0, extinctionVector_pos_of_prob_pos hQ τ hτ,
        residueSizeConstant_pos hQ hj, isEquivalent_toReal_strataSum_residue hQ hD h0⟩)
  · have h : ∀ n ∈ G.sizeSupport Q R, (n : ZMod D) ≠ j := fun n hn h => hj ⟨n, hn, h⟩
    exact Or.inl ⟨hj, criticalHeightAt_eq_zero_of_forall_notMem h, fun _ hn =>
      strataSum_eq_zero_of_forall_ne h hn⟩

/-- **One constant for all sizes.** Let `k = height_cr(R) ≥ 1` and let every critical class of
height `k` that finishes surely and through which derivations of positive probability from `R` pass
have size period one. Then along all `n`
`Q_R(|τ| = n) ~ q_R c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`. The classes of smaller height
may have any size period. Here `Q` is a proper law. -/
theorem isEquivalent_toReal_strataSum_of_sizePeriod_eq_one {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hper : ∀ C, G.IsFinishingCriticalClass Q C → (G.sizesThrough Q R C).Nonempty →
      classHeight (G.meanMatrix Q) C = G.criticalHeight Q R →
        ∀ S ∈ C, sizePeriod (G.sizeSupport Q S) = 1) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
      (fun n : ℕ => G.extinctionVector Q R * G.sizeConstant Q hQ R *
        (((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)) *
          (n : ℝ) ^ (-(1 + ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  have h := MonotonePolySystem.isEquivalent_treeCoeff_of_classSizePeriod_eq_one
    (leastSolution_conditionedSystem hQ) (R := (R, 0)) (by rwa [ruleHeight_conditionedSystem hQ])
      (fun E hE hRE hh => by
      obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
      have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
      obtain ⟨S, hS⟩ := hC.1.1.nonempty
      rw [classSizePeriod_conditionedSystem hQ hC hS]
      rw [classHeight_conditionedSystem hQ hC, ruleHeight_conditionedSystem hQ] at hh
      exact hper C hC ((reachesClass_conditionedSystem_iff hQ hC R 0).1 hRE) hh S hS)
  rw [ruleHeight_conditionedSystem hQ] at h
  have h2 := (IsEquivalent.refl (u := fun _ : ℕ => G.extinctionVector Q R)).mul h
  refine (h2.congr_left (.of_forall fun l =>
    (toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R 0 _).symm)).congr_right
      (.of_forall fun l => ?_)
  simp only [Pi.mul_apply, sizeConstant]
  ring

/-! ### The constants -/

/-- **The size constants inside a critical class.** Let `D ≥ 1` be a common multiple of the size
periods of the critical classes that finish surely and `R` a rule of one of them, of size period
`d`. At every residue `j` that some size of `R` has, `c_{R,j} = (d / D) c_R`. Here `Q` is a proper
law and `c_R` the size constant of `R`. -/
theorem residueSizeConstant_of_mem_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {R : V}
    (hR : R ∈ C) {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) :
    G.residueSizeConstant Q hQ D R j =
      (sizePeriod (G.sizeSupport Q R) / D : ℝ) * G.sizeConstant Q hQ R := by
  have hq : 0 < G.extinctionVector Q R := by rw [hC.2 R hR]; exact one_pos
  rw [← classSizePeriod_conditionedSystem hQ hC hR]
  exact MonotonePolySystem.residueSizeConstant_of_mem_class (leastSolution_conditionedSystem hQ)
    ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD)
      ((isCriticalClass_conditionedSystem_iff hQ).2 hC) hR
    ((residueMass_conditionedSystem_pos_iff hQ hq 0).2 hj)

/-- **The size law inside a critical class.** Let `D ≥ 1` be a common multiple of the size periods
of the critical classes that finish surely and `R` a rule of such a class `C` of height `k` and size
period `d`. At every residue `j` that some size of `R` has, along `n ≡ j (mod D)`
`Q_R(|τ| = n) ~ d c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`: the constant is the same at
each. Here `Q` is a proper law and `c_R` the size constant of `R`. -/
theorem isEquivalent_toReal_strataSum_of_mem_isFinishingCriticalClass {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C)
    {R : V} (hR : R ∈ C) {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) {j : ZMod D}
    (hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod D) = j) :
    IsEquivalent atTop (fun l : ℕ => (G.strataSum Q R (j.val + D * l) 1).toReal)
      (fun l : ℕ => sizePeriod (G.sizeSupport Q R) * G.sizeConstant Q hQ R *
        (((2 : ℝ) ^ classHeight (G.meanMatrix Q) C)⁻¹ /
          Real.Gamma (1 - ((2 : ℝ) ^ classHeight (G.meanMatrix Q) C)⁻¹)) *
            ((j.val + D * l : ℕ) : ℝ) ^
              (-(1 + ((2 : ℝ) ^ classHeight (G.meanMatrix Q) C)⁻¹))) := by
  have hk := criticalHeightAt_of_mem_isFinishingCriticalClass hQ hC hR hD hj
  have h := isEquivalent_toReal_strataSum_residue hQ hD (R := R) (j := j)
    (hk ▸ one_le_classHeight (meanMatrix_nonneg_of_isProperLaw hQ) hC.1)
  rw [hk, residueSizeConstant_of_mem_isFinishingCriticalClass hQ hC hR hD hj, hC.2 R hR] at h
  refine h.congr_right (.of_forall fun l => ?_)
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  field_simp

/-- **The size constants over the residues of greatest critical height sum to the size constant.**
Let `D ≥ 1` be a common multiple of the size periods of the critical classes that finish surely. At
every rule `R` the `c_{R,j}` over the residues `j` with `height_cr(R, j) = height_cr(R)` sum to
`c_R`. Here `Q` is a proper law. -/
theorem sum_residueSizeConstant {D : ℕ} [NeZero D] (hD : G.IsSizePeriodMultiple Q D) (R : V) :
    ∑ j with G.criticalHeightAt Q D R j = G.criticalHeight Q R, G.residueSizeConstant Q hQ D R j =
      G.sizeConstant Q hQ R := by
  have h := MonotonePolySystem.sum_residueSizeConstant (leastSolution_conditionedSystem hQ)
    ((isSizePeriodMultiple_conditionedSystem_iff hQ).2 hD) (R, 0)
  simp_rw [criticalHeightAt_conditionedSystem hQ, ruleHeight_conditionedSystem hQ] at h
  exact h

/-! ### One critical class -/

/-- With one critical class that finishes surely every critical height is `0` or `1`. Here `Q` is a
proper law. -/
theorem criticalHeight_le_one_of_unique_isFinishingCriticalClass {C : Set V}
    (hC : ∀ C', G.IsFinishingCriticalClass Q C' ↔ C' = C) (R : V) : G.criticalHeight Q R ≤ 1 := by
  classical
  refine Finset.sup_le fun C' hC' => not_lt.1 fun h => ?_
  obtain ⟨-, hC', -⟩ := Finset.mem_filter.1 hC'
  obtain ⟨C'', hC'', h2, -⟩ :=
    exists_classAbove_of_two_le (meanMatrix_nonneg_of_isProperLaw hQ) h
  exact h2.1 (((hC C').1 hC').trans ((hC C'').1 (hC'.of_classAbove hQ hC'' h2)).symm)

/-- With one critical class that finishes surely every critical height at a residue is `0` or `1`.
Here `Q` is a proper law.
-/
theorem criticalHeightAt_le_one_of_unique_isFinishingCriticalClass {C : Set V}
    (hC : ∀ C', G.IsFinishingCriticalClass Q C' ↔ C' = C) (D : ℕ) [NeZero D] (R : V) (j : ZMod D) :
    G.criticalHeightAt Q D R j ≤ 1 := by
  refine le_trans ?_ (criticalHeight_le_one_of_unique_isFinishingCriticalClass hQ hC R)
  rw [criticalHeight_eq_sup Q D R]
  exact Finset.le_sup (f := G.criticalHeightAt Q D R) (Finset.mem_univ j)

/-- **One critical class, at its rules.** Let `C` be the only critical class that finishes surely
and `d` its size period. The sizes of a rule `R` of `C` lie in one residue class `r < d` modulo `d`,
the probability of every other size is `0`, and along `n = r + d l`
`Q_R(|τ| = n) ~ d c_R / (2√π) · n^{−3/2}`. Here `Q` is a proper law and `c_R` the size constant of
`R`. -/
theorem sizeLaw_of_unique_isFinishingCriticalClass {C : Set V}
    (hC : ∀ C', G.IsFinishingCriticalClass Q C' ↔ C' = C) {R : V} (hR : R ∈ C) :
    ∃ r < sizePeriod (G.sizeSupport Q R),
      (∀ n, n % sizePeriod (G.sizeSupport Q R) ≠ r → G.strataSum Q R n 1 = 0) ∧
      IsEquivalent atTop
        (fun l : ℕ => (G.strataSum Q R (r + sizePeriod (G.sizeSupport Q R) * l) 1).toReal)
        (fun l : ℕ => sizePeriod (G.sizeSupport Q R) * G.sizeConstant Q hQ R / (2 * √Real.pi) *
          ((r + sizePeriod (G.sizeSupport Q R) * l : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hfin := (hC C).2 rfl
  obtain ⟨d, hd0, hd⟩ := exists_sizePeriod_eq_of_isFinishingCriticalClass hQ hfin
  have hD : G.IsSizePeriodMultiple Q d := fun C' hC' S hS => by
    obtain rfl := (hC C').1 hC'
    exact (hd S hS).dvd
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨n₀, hn₀⟩ := sizeSupport_nonempty hQ (R := R) (by rw [hfin.2 R hR]; exact one_pos)
  have hj : ∃ n ∈ G.sizeSupport Q R, (n : ZMod d) = (n₀ : ZMod d) := ⟨n₀, hn₀, rfl⟩
  have hk : classHeight (G.meanMatrix Q) C = 1 :=
    le_antisymm (criticalHeightAt_of_mem_isFinishingCriticalClass hQ hfin hR hD hj ▸
      criticalHeightAt_le_one_of_unique_isFinishingCriticalClass hQ hC d R _)
      (one_le_classHeight (meanMatrix_nonneg_of_isProperLaw hQ) hfin.1)
  have h := isEquivalent_toReal_strataSum_of_mem_isFinishingCriticalClass hQ hfin hR hD hj
  rw [hk, Real.inv_two_div_Gamma_one_sub, ZMod.val_natCast, hd R hR] at h
  rw [hd R hR]
  refine ⟨n₀ % d, Nat.mod_lt _ hd0, fun n hn => ?_, h.congr_right (.of_forall fun l => ?_)⟩
  · by_contra h0
    have h1 := (dvd_sizePeriod_iff (G.sizeSupport Q R) d).1 (by rw [hd R hR]) n₀ hn₀ n
      (pos_iff_ne_zero.2 h0)
    exact hn (Nat.modEq_iff_dvd.2 h1)
  · rw [show -(1 + ((2 : ℝ) ^ 1)⁻¹) = -(3 / 2 : ℝ) by norm_num]
    ring

/-- **Critical height one, at any rule.** Let `D ≥ 1` be a common multiple of the size periods of
the critical classes that finish surely and `height_cr(R, j) = 1`; with one such class this is every
residue of positive critical height
(`PricedGrammars.Skeleton.criticalHeightAt_le_one_of_unique_isFinishingCriticalClass`). Then along
`n ≡ j (mod D)` `Q_R(|τ| = n) ~ q_R D c_{R,j} / (2√π) · n^{−3/2}`. Here `Q` is a proper law, `q_R`
the probability that a derivation from `R` finishes and `c_{R,j}` the size constant at the residue.
-/
theorem isEquivalent_toReal_strataSum_residue_of_criticalHeightAt_eq_one {D : ℕ} [NeZero D]
    (hD : G.IsSizePeriodMultiple Q D) {R : V} {j : ZMod D} (hk : G.criticalHeightAt Q D R j = 1) :
    IsEquivalent atTop (fun l : ℕ => (G.strataSum Q R (j.val + D * l) 1).toReal)
      (fun l : ℕ => G.extinctionVector Q R * D * G.residueSizeConstant Q hQ D R j /
        (2 * √Real.pi) * ((j.val + D * l : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h := isEquivalent_toReal_strataSum_residue hQ hD hk.ge
  rw [hk, Real.inv_two_div_Gamma_one_sub] at h
  refine h.congr_right (.of_forall fun l => ?_)
  rw [show -(1 + ((2 : ℝ) ^ 1)⁻¹) = -(3 / 2 : ℝ) by norm_num]
  ring

/-- **Critical height one, the sum of the constants.** Let `D ≥ 1` be a common multiple of the size
periods of the critical classes that finish surely and `height_cr(R) = 1`; with one such class this
is every rule from which some derivation of positive probability passes through it. The `c_{R,j}`
over the residues with `height_cr(R, j) = 1` sum to `c_R`. Here `Q` is a proper law. -/
theorem sum_residueSizeConstant_of_criticalHeight_eq_one {D : ℕ} [NeZero D]
    (hD : G.IsSizePeriodMultiple Q D) {R : V} (hR : G.criticalHeight Q R = 1) :
    ∑ j with G.criticalHeightAt Q D R j = 1, G.residueSizeConstant Q hQ D R j =
      G.sizeConstant Q hQ R := by
  have h := sum_residueSizeConstant hQ hD R
  rwa [hR] at h

/-! ### Rules that never finish -/

omit [DecidableEq V] in
/-- **A rule that never finishes has no sizes.** If `q_R = 0` then `Q_R(|τ| = n) = 0` for every `n`.
Here `Q` is a proper law and `q_R` the probability that a derivation from `R` finishes.
-/
theorem strataSum_eq_zero_of_extinctionVector_eq_zero {R : V} (hR : G.extinctionVector Q R = 0)
    (n : ℕ) : G.strataSum Q R n 1 = 0 := by
  rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0, hR, zero_mul, ENNReal.ofReal_zero]

open scoped Classical in
/-- **A critical class that never refers twice into itself never finishes.** Let `C` be a critical
class of `M_Q` such that every production of positive probability of a rule of `C` has at most one
reference into `C`. Then `q = 0` on `C`. Here `Q` is a proper law and `q_R` the probability that a
derivation from `R` finishes. -/
theorem extinctionVector_eq_zero_of_forall_le_one {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hno : ∀ R ∈ C, ∀ p : G.Production R, 0 < Q R p →
      (∑ S, if S ∈ C then G.mult R p S else 0) ≤ 1) :
    ∀ R ∈ C, G.extinctionVector Q R = 0 := fun R hR =>
  (congrFun (extinctionProb_offspringSystem hQ) R).symm.trans
    (MonotonePolySystem.extinctionProb_eq_zero_of_forall_le_one (isProbabilistic_offspringSystem hQ)
      hC hno R hR)

end PricedGrammars.Skeleton
