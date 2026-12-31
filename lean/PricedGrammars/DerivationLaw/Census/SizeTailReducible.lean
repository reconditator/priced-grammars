/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GeneratingFunctionTail
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw
import PricedGrammars.DerivationLaw.Census.SizeLawReducible

/-!
# The size tail of a critical law on a reducible grammar

Read a proper law `Q` on a finite grammar whose mean matrix `M_Q` has spectral radius one, with no
critical class reaching another. Every derivation finishes exactly when each critical class has a
production of positive probability with at least two references into the class, here and whenever
the spectral radius is at most one. At a finishing law the size of a derivation from `R` has the
tail `√n · P(|τ| > n) → (1/√π) Σ_C √(Σ_T ũ^C_T / B_C) ṽ^C_R`, the sum over the critical classes `C`,
with `ũ^C`, `ṽ^C` the left and right entrance vectors and `B_C` the class constant. The limit is
positive exactly at the rules that reach a critical class
(`PricedGrammars.Skeleton.sizeAmplitude_offspringSystem_pos_iff`). Several critical classes and
size-periodic classes are covered.

## Main results

* `PricedGrammars.Skeleton.exists_two_le_references_of_mass_eq_one` — at a finishing law a critical
  class has a production of positive probability with two references into the class.
* `PricedGrammars.Skeleton.forall_mass_rowsLaw_eq_one_iff_forall_branching` — every rule finishes
  exactly when the spectral radius is at most one and every critical class branches inside itself.
* `PricedGrammars.Skeleton.exists_perronPairs_and_entranceVectors` — the vectors in the constant of
  the tail exist.
* `PricedGrammars.Skeleton.tendsto_sqrt_mul_measureReal_lt_nodeCount` — the size tail at every rule.
* `PricedGrammars.Skeleton.tendsto_sqrt_mul_measureReal_lt_nodeCount_of_forall_eq` — the same with
  one critical class, the constant `ṽ_R √(Σ_T ũ_T / (π B_C))`.

## Modeling decisions

* The law may give a production the probability zero; a class of the mean matrix is a class of the
  references of positive probability.
* A critical law is not subcritical, so its derivation law is
  `PricedGrammars.CriticalSize.derivPMFOfConsistent` at a proof that every rule finishes.
* The Perron pairs and entrance vectors are families over the critical classes, given by their
  defining properties.

## Scope

The tail only. The local law `P(|τ| = n)` is `PricedGrammars.Skeleton.reducibleSizeLaw`, which asks
for one critical class and two consecutive sizes. A critical class that reaches another critical
class is excluded here; the tail then has another exponent
(`PricedGrammars.LargestDerivationWitness`), and
`PricedGrammars.Skeleton.tendsto_rpow_mul_tail_nodeCount` in
`PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses` covers it.

## Tags

critical branching, reducible mean matrix, size tail
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Matrix PricedGrammars.DepthTail
open scoped ENNReal Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### Finishing and branching -/

open scoped Classical in
/-- **At a finishing law a critical class branches inside itself.** If every rule finishes almost
surely, a critical class of the mean matrix `M_Q` of a proper law `Q` has a production of positive
probability with at least two references into the class. Otherwise every production of the class of
positive probability would have exactly one, and the derivation could never leave the class. -/
theorem exists_two_le_references_of_mass_eq_one (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C) :
    ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0 := by
  classical
  by_contra hno
  push Not at hno
  have hM0 := meanMatrix_nonneg_of_isProperLaw hQ
  obtain ⟨c₀, hc₀⟩ := hC.1.nonempty
  have : Nonempty V := ⟨c₀⟩
  obtain ⟨u, -, ρ, hρ, hu, -, hu0, -, hueig, -, -⟩ := Matrix.exists_class_perron_pair hM0 hC.1
  have hρ1 : ρ = 1 := by
    have := Matrix.spectralRadius_blockOn_class hM0 hC.1.nonempty hρ hu hu0 hueig
    rw [hC.2] at this
    exact (ENNReal.ofReal_eq_one.1 this.symm)
  rw [hρ1, one_smul] at hueig
  set k : (R : V) → G.Production R → ℝ := fun R p => ∑ S, if S ∈ C then (G.mult R p S : ℝ) else 0
    with hk
  have hkle : ∀ R ∈ C, ∀ p, Q R p * k R p ≤ Q R p := fun R hR p => by
    rcases (hQ.1 R p).eq_or_lt with h | h
    · simp [← h]
    · have h1 := hno R hR p h
      have h2 : k R p ≤ 1 := by
        have : (∑ S, if S ∈ C then G.mult R p S else 0) ≤ 1 := by omega
        simp only [hk]; exact_mod_cast this
      nlinarith
  have hrow : ∀ R ∈ C, ∑ S, (G.meanMatrix Q).blockOn C R S = ∑ p, Q R p * k R p := fun R hR => by
    simp only [Matrix.blockOn, Matrix.of_apply, hR, true_and, hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C <;> simp [hS, Skeleton.meanMatrix]
  have hrowle : ∀ R ∈ C, ∑ p, Q R p * k R p ≤ 1 := fun R hR =>
    (Finset.sum_le_sum fun p _ => hkle R hR p).trans (hQ.2 R).le
  have hsum : ∑ R, u R * (1 - ∑ S, (G.meanMatrix Q).blockOn C R S) = 0 := by
    have h1 : ∑ S, Matrix.vecMul u ((G.meanMatrix Q).blockOn C) S = ∑ S, u S := by rw [hueig]
    simp only [Matrix.vecMul, dotProduct] at h1
    rw [Finset.sum_comm] at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    linarith
  have hterm : ∀ R ∈ C, ∑ p, Q R p * k R p = 1 := fun R hR => by
    have h0 : ∀ T ∈ Finset.univ, 0 ≤ u T * (1 - ∑ S, (G.meanMatrix Q).blockOn C T S) :=
      fun T _ => by
        by_cases hT : T ∈ C
        · rw [hrow T hT]
          exact mul_nonneg (hu T hT).le (by linarith [hrowle T hT])
        · simp [hu0 T hT]
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 hsum R (Finset.mem_univ _)
    rw [hrow R hR] at this
    have := (mul_eq_zero.1 this).resolve_left (hu R hR).ne'
    linarith
  have heach : ∀ R ∈ C, ∀ p, Q R p * k R p = Q R p := fun R hR p => by
    have h := (Finset.sum_eq_sum_iff_of_le (fun p _ => hkle R hR p)).1
      ((hterm R hR).trans (hQ.2 R).symm)
    exact h p (Finset.mem_univ _)
  -- the vector `0` on `C`, `1` off `C` is a supersolution
  set b : V → ℝ := fun S => if S ∈ C then 0 else 1 with hb
  have hb0 : ∀ S, 0 ≤ b S := fun S => by simp only [hb]; split_ifs <;> norm_num
  have hb1 : ∀ S, b S ≤ 1 := fun S => by simp only [hb]; split_ifs <;> norm_num
  have hsup : ∀ R, (G.offspringSystem Q hQ.1).evalReal b R ≤ b R := fun R => by
    change ∑ p : G.Production R, Q R p * ∏ S, b S ^ G.mult R p S ≤ b R
    by_cases hR : R ∈ C
    · have : b R = 0 := by simp [hb, hR]
      rw [this]
      refine (Finset.sum_eq_zero fun p _ => ?_).le
      by_cases hq : Q R p = 0
      · simp [hq]
      have hk1 : k R p = 1 := by
        have := heach R hR p
        exact mul_left_cancel₀ hq (by rw [this, mul_one])
      obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hk1.trans_ne one_ne_zero)
      have hSC : S ∈ C := by by_contra h; simp [h] at hS
      have hm : G.mult R p S ≠ 0 := by simpa [hSC] using hS
      rw [Finset.prod_eq_zero (Finset.mem_univ S) (by simp [hb, hSC, hm]), mul_zero]
    · have : b R = 1 := by simp [hb, hR]
      rw [this, ← hQ.2 R]
      exact Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (hQ.1 R p)
        (Finset.prod_le_one (fun S _ => pow_nonneg (hb0 S) _)
          fun S _ => pow_le_one₀ (hb0 S) (hb1 S))
  have := (G.offspringSystem Q hQ.1).leastSolution_le_ofReal hb0 hsup c₀
  rw [← Skeleton.mass_rowsLaw_eq_leastSolution hQ, hfin] at this
  simp [hb, hc₀] at this

/-- The offspring system of a proper finishing law at spectral radius one, no critical class
reaching another, satisfies the hypotheses of the reducible critical theorems. -/
theorem reducibleCritical_offspringSystem (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') :
    ReducibleCritical (G.offspringSystem Q hQ.1) where
  probabilistic := isProbabilistic_offspringSystem hQ
  radius := hrad
  noCriticalReach := hnc
  branching C hC := by
    obtain ⟨R, hR, p, hp, h2⟩ := exists_two_le_references_of_mass_eq_one hQ hfin hC
    exact ⟨R, hR, p, hp, h2⟩

omit [DecidableEq V] in
/-- A critical class of a nonnegative matrix has a class Perron pair. -/
theorem exists_isClassPerronPair [DecidableEq V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {C : Set V} (hC : IsCriticalClass M C) : ∃ u v, IsClassPerronPair M C u v := by
  obtain ⟨c₀, hc₀⟩ := hC.1.nonempty
  have : Nonempty V := ⟨c₀⟩
  obtain ⟨u, v, ρ, hρ, hu, hv, hu0, hv0, hueig, hveig, huv1⟩ :=
    Matrix.exists_class_perron_pair hM hC.1
  have hρ1 : ρ = 1 := by
    have := Matrix.spectralRadius_blockOn_class hM hC.1.nonempty hρ hu hu0 hueig
    rw [hC.2] at this
    exact ENNReal.ofReal_eq_one.1 this.symm
  rw [hρ1, one_smul] at hueig hveig
  exact ⟨u, v, fun i hi => ⟨hu i hi, hv i hi⟩, fun i hi => ⟨hu0 i hi, hv0 i hi⟩, hueig, hveig,
    huv1⟩

open scoped Classical in
/-- **Finishing is a radius at most one and branching critical classes.** At a proper law every
rule finishes almost surely exactly when the spectral radius of the mean matrix is at most one and
every critical class has a production of positive probability with at least two references into the
class. A critical class may reach another. -/
theorem forall_mass_rowsLaw_eq_one_iff_forall_branching (hQ : G.IsProperLaw Q) :
    (∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) ↔
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1 ∧
      ∀ C, IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
        2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0 := by
  have hF := isProbabilistic_offspringSystem hQ
  refine ⟨fun hfin => ⟨?_, fun C hC => exists_two_le_references_of_mass_eq_one hQ hfin hC⟩,
    fun ⟨hrad, hbr⟩ => (forall_mass_rowsLaw_eq_one_iff hQ).2 ?_⟩
  · exact (G.offspringSystem Q hQ.1).spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one
      ((forall_mass_rowsLaw_eq_one_iff hQ).1 hfin)
  · refine (G.offspringSystem Q hQ.1).leastSolution_eq_one_of_spectralRadius_le_one hF
      (fun C hC => ?_) hrad
    obtain ⟨R, hR, p, hp, h2⟩ := hbr C (isCriticalClass_of_isFinalComponent hF hC)
    have h1 : ∑ S ∈ C, G.mult R p S = 1 := hC.2 R (by simpa using hR) p hp
    have h3 : 2 ≤ ∑ S ∈ C, G.mult R p S := by
      refine h2.trans_eq ?_
      exact (Finset.sum_subset (Finset.subset_univ C) fun S _ hS =>
        if_neg (by simpa using hS)).symm.trans
          (Finset.sum_congr rfl fun S hS => if_pos (by simpa using hS))
    omega

/-- **The vectors of the size tail exist.** At a proper finishing law of spectral radius one in
which no critical class reaches another, every critical class has a Perron pair and entrance
vectors on both sides. -/
theorem exists_perronPairs_and_entranceVectors (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') :
    ∃ u v ut vt : Set V → V → ℝ, ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C) ∧
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C) ∧
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C) := by
  have hF := reducibleCritical_offspringSystem hQ hfin hrad hnc
  have h : ∀ C, ∃ p : (V → ℝ) × (V → ℝ) × (V → ℝ) × (V → ℝ),
      IsCriticalClass (G.meanMatrix Q) C →
        IsClassPerronPair (G.meanMatrix Q) C p.1 p.2.1 ∧
        IsEntranceLeft (G.offspringSystem Q hQ.1) C p.1 p.2.2.1 ∧
        IsEntranceRight (G.offspringSystem Q hQ.1) C p.2.1 p.2.2.2 := fun C => by
    by_cases hC : IsCriticalClass (G.meanMatrix Q) C
    · obtain ⟨u, v, huv⟩ := exists_isClassPerronPair (meanMatrix_nonneg_of_isProperLaw hQ) hC
      obtain ⟨ut, hut⟩ := exists_isEntranceLeft hF hC huv
      obtain ⟨vt, hvt⟩ := exists_isEntranceRight hF hC huv
      exact ⟨(u, v, ut, vt), fun _ => ⟨huv, hut, hvt⟩⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose p hp using h
  exact ⟨fun C => (p C).1, fun C => (p C).2.1, fun C => (p C).2.2.1, fun C => (p C).2.2.2, hp⟩

/-! ### The tail -/

omit [DecidableEq V] in
/-- The probability of a size above `n` is the tail of the tree coefficients. Here `Q` is proper,
every rule finishes almost surely, and the tree coefficients of the rule are summable with sum one.
-/
theorem measureReal_lt_nodeCount_eq_tsum_treeCoeff (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {R : V}
    (hts : Summable fun n => (G.offspringSystem Q hQ.1).treeCoeff R n)
    (hsum : ∑' n, (G.offspringSystem Q hQ.1).treeCoeff R n = 1) (n : ℕ) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure.real
        {τ | n < DerivationLaw.nodeCount τ}
      = ∑' k, (G.offspringSystem Q hQ.1).treeCoeff R (k + (n + 1)) := by
  set F := G.offspringSystem Q hQ.1 with hF
  set μ := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure with hμ
  have hsingle : ∀ m, μ.real {τ | DerivationLaw.nodeCount τ = m} = F.treeCoeff R m := fun m => by
    rw [← toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1, measureReal_def, hμ,
      PMF.toMeasure_apply _ (MeasurableSet.of_discrete), strataSum_eq]
    congr 1
    refine tsum_congr fun τ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ENNReal.rpow_one,
      CriticalSize.derivPMFOfConsistent_apply,
      Skeleton.weight_rowsLaw]
  have hc : {τ : G.Derivation R | n < DerivationLaw.nodeCount τ}
      = {τ | DerivationLaw.nodeCount τ ∈ Finset.range (n + 1)}ᶜ := by ext; simp
  have hle : μ.real {τ | DerivationLaw.nodeCount τ ∈ Finset.range (n + 1)}
      = ∑ m ∈ Finset.range (n + 1), F.treeCoeff R m := by
    have : {τ : G.Derivation R | DerivationLaw.nodeCount τ ∈ Finset.range (n + 1)}
        = ⋃ m ∈ Finset.range (n + 1), {τ | DerivationLaw.nodeCount τ = m} := by ext; simp
    rw [this, measureReal_biUnion_finset _ fun _ _ => MeasurableSet.of_discrete]
    · exact Finset.sum_congr rfl fun m _ => hsingle m
    · intro i _ j _ hij
      exact Set.disjoint_left.2 fun τ h1 h2 => hij (h1.symm.trans h2)
  rw [hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete, hle]
  have := Summable.sum_add_tsum_nat_add (n + 1) hts
  rw [hsum] at this
  linarith

omit [DecidableEq V] in
/-- The tree coefficients of a proper law are summable. -/
theorem summable_treeCoeff_offspringSystem (hQ : G.IsProperLaw Q) (R : V) :
    Summable fun n => (G.offspringSystem Q hQ.1).treeCoeff R n := by
  have := MonotonePolySystem.summable_treeCoeff_mul_pow (F := G.offspringSystem Q hQ.1) (ρ := 1)
    (τ := 1) zero_le_one (fun _ => zero_le_one)
    (fun S => by rw [one_mul, isProbabilistic_offspringSystem hQ]) R
  simpa using this

/-- **The size tail of a critical law, at every rule.** At a proper finishing law of spectral radius
one in which no critical class reaches another,
`√n · P(|τ| > n) → (1/√π) Σ_C √(Σ_T ũ^C_T / B_C) ṽ^C_R` for derivations from `R`. Here `(u^C, v^C)`
is a Perron pair of the critical class `C`, `ũ^C`, `ṽ^C` are its left and right entrance vectors and
`B_C` is its class constant. -/
theorem tendsto_sqrt_mul_measureReal_lt_nodeCount (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) (R : V) :
    Tendsto (fun n : ℕ => √(n : ℝ) *
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure.real
          {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi)) := by
  have hts := summable_treeCoeff_offspringSystem hQ R
  have hgf := tendsto_one_sub_sizeSeries_div_sqrt
    (reducibleCritical_offspringSystem hQ hfin hrad hnc) huv hut hvt R
  have hsum := Tauberian.tsum_eq_one_of_tendsto_one_sub_div_rpow hts one_half_pos
    (by simpa only [Real.sqrt_eq_rpow] using hgf)
  refine (Tauberian.tendsto_sqrt_mul_tsum_tail
    ((G.offspringSystem Q hQ.1).treeCoeff_nonneg R) hts hgf).congr fun n => ?_
  rw [measureReal_lt_nodeCount_eq_tsum_treeCoeff hQ hfin hts hsum]

/-- The size amplitude over `√π` with one critical class is `ṽ_R √(Σ_T ũ_T / (π B_C))`, at any
vectors `u`, `v`, `ũ`, `ṽ` taken for the class `C`, `B_C` the class constant at `u`, `v`. -/
theorem sizeAmplitude_div_sqrt_pi_of_forall_eq {F : MonotonePolySystem V} {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C)
    (hone : ∀ C', IsCriticalClass F.meanMatrix C' → C' = C) (u v ut vt : V → ℝ) (R : V) :
    sizeAmplitude F (fun _ => u) (fun _ => v) (fun _ => ut) (fun _ => vt) R / √Real.pi
      = vt R * √((∑ T, ut T) / (Real.pi * classConstant F u v)) := by
  rw [sizeAmplitude_eq_of_forall_eq hC hone, Pi.smul_apply, smul_eq_mul, mul_comm Real.pi,
    ← div_div, Real.sqrt_div' _ Real.pi_pos.le]
  ring

/-- **The size tail with one critical class.** At a proper finishing law of spectral radius one with
the single critical class `C`, `√n · P(|τ| > n) → ṽ_R √(Σ_T ũ_T / (π B_C))` for derivations from any
rule `R`. The class may be size-periodic. Here `(u, v)` is a Perron pair of `C`, `ũ`, `ṽ` are its
left and right entrance vectors and `B_C` is its class constant. -/
theorem tendsto_sqrt_mul_measureReal_lt_nodeCount_of_forall_eq (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) (R : V) :
    Tendsto (fun n : ℕ => √(n : ℝ) *
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure.real
          {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (vt R * √((∑ T, ut T) /
        (Real.pi * classConstant (G.offspringSystem Q hQ.1) u v)))) := by
  rw [← sizeAmplitude_div_sqrt_pi_of_forall_eq (F := G.offspringSystem Q hQ.1) hC hone]
  exact tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad
    (fun C₁ C₂ h₁ h₂ hne => absurd ((hone _ h₁).trans (hone _ h₂).symm) hne)
    (fun C' h => by rw [hone C' h]; exact huv) (fun C' h => by rw [hone C' h]; exact hut)
    (fun C' h => by rw [hone C' h]; exact hvt) R

end PricedGrammars.Skeleton

end
