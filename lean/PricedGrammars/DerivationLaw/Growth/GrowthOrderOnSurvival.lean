/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.RestartAtGeneration
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.StopOutsideProcess
import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The growth of a run that may lose its fastest rules

`Q` is a proper law on a skeleton with mean matrix `M`. A run of derivations may lose every rule
that reaches a class of the radius. It then lives on the rules that are left, and these have rates
of their own. This module says how every run grows, whatever it loses.

Each rule has an own rate, the radius of `M` cut down to the rule and what it reaches, and an own
height, its critical height at that rate. Almost surely one of two things happens. Either from some
generation on every rule present has own rate at most one, and then the counts over `θ ^ n` go to
zero for every `θ > 1`; or there are a rate `ρ > 1` and a power `j`, those of a rule, such that the
counts over `n ^ j ρ ^ n` converge along every residue class to a limit that is not zero. The rate
and the power are read off the run: they are the largest own rate, and one less than the largest own
height at it, among the rules that the run keeps.

When no set of rules passes itself on for ever, one child in the set from each member, the first
case is extinction: a run dies out or grows at a rate above one.

## Main definitions

* `GrowsAtOrder` — a sequence of count vectors grows at the order `n ^ j ρ ^ n`, the own order of
  the largest rules it keeps, with a limit that is not zero in every residue class.

## Main results

* `ae_slow_or_growsAtOrder` — the dichotomy, for every proper law and every start.
* `ae_dies_or_growsAtOrder` — when every rule finishes with positive probability, a run dies out
  or grows at a rate above one.
* `GrowsAtOrder.tendsto_total`, `GrowsAtOrder.unique` — the total count over `n ^ j ρ ^ n` converges
  to a positive limit in every residue class, and a run has at most one rate and power.

## Modeling decisions

* The rate and the power are read off the rules present in all late generations, so their possible
  values are the finitely many pairs of an own rate and an own height less one. Runs from one start
  may have different pairs (`RandomOrderWitness.growsAtOrder_three_orders_pos`).
* One `H ≥ 1` serves for every run and every rate; it is any number that is a common multiple of the
  periods at every rate, and `exists_isPeriodMultiple_inv_smul` gives one.

## Scope

* The first case is not split further. A power of `n` bounds the counts in it
  (`ae_exists_le_pow_of_ownRate_le_one`). A run in it may live for ever: on a set of rules that pass
  themselves on, one child in the set from each member, the probability of extinction is zero
  (`MultitypeGaltonWatson.extinctionVector_eq_zero_of_isFinalSet`).

## Tags

branching process, reducible, growth, extinction
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory PricedGrammars.DepthTail MultitypeGaltonWatson
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Growth at the own order of the largest rules kept.** `Z` is a sequence of count vectors. From
some step on every rule present has own rate below `ρ`, or own rate `ρ` and own height at most
`j + 1`, and some rule present has own rate `ρ` and own height `j + 1`; and in every residue class
modulo `H` the counts over `n ^ j ρ ^ n` converge to a nonnegative vector that is not zero. -/
def GrowsAtOrder (M : Matrix V V ℝ) (H : ℕ) (Z : ℕ → V → ℕ) (ρ : ℝ) (j : ℕ) : Prop :=
  (∀ᶠ n in atTop, (∀ S, Z n S ≠ 0 → ownRate M S < ρ ∨ ownRate M S = ρ ∧ ownHeight M S ≤ j + 1) ∧
    ∃ S, Z n S ≠ 0 ∧ ownRate M S = ρ ∧ ownHeight M S = j + 1) ∧
  ∀ r, ∃ L : V → ℝ, (∀ S, 0 ≤ L S) ∧ (∃ S, 0 < L S) ∧ ∀ S,
    Tendsto (fun m : ℕ => (Z (H * m + r) S : ℝ) /
      (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 (L S))

/-- A sequence of count vectors grows at the order of at most one rate and one power. -/
theorem GrowsAtOrder.unique {M : Matrix V V ℝ} {H H' : ℕ} {Z : ℕ → V → ℕ} {ρ ρ' : ℝ}
    {j j' : ℕ} (h : GrowsAtOrder M H Z ρ j) (h' : GrowsAtOrder M H' Z ρ' j') : ρ = ρ' ∧ j = j' := by
  obtain ⟨n, ⟨h1, S, hS, hSr, hSh⟩, h1', S', hS', hSr', hSh'⟩ := (h.1.and h'.1).exists
  have a := h1' S hS
  have b := h1 S' hS'
  rw [hSr, hSh] at a
  rw [hSr', hSh'] at b
  rcases a with a | ⟨a, a'⟩
  · rcases b with b | ⟨b, -⟩
    · exact absurd a b.not_gt
    · exact absurd b a.ne'
  · rcases b with b | ⟨-, b'⟩
    · exact absurd a b.ne'
    · exact ⟨a, by omega⟩

/-- **The total count over `n ^ j ρ ^ n` converges to a positive limit** in every residue class.
Here the sequence grows at the order `n ^ j ρ ^ n` (`GrowsAtOrder`). -/
theorem GrowsAtOrder.tendsto_total {M : Matrix V V ℝ} {H : ℕ} {Z : ℕ → V → ℕ} {ρ : ℝ} {j : ℕ}
    (h : GrowsAtOrder M H Z ρ j) (r : ℕ) : ∃ ℓ : ℝ, 0 < ℓ ∧
      Tendsto (fun m : ℕ => ((∑ S, Z (H * m + r) S : ℕ) : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 ℓ) := by
  obtain ⟨L, hL, ⟨S, hS⟩, hlim⟩ := h.2 r
  refine ⟨∑ S, L S, Finset.sum_pos' (fun S _ => hL S) ⟨S, Finset.mem_univ S, hS⟩, ?_⟩
  refine (tendsto_finsetSum Finset.univ fun S _ => hlim S).congr fun m => ?_
  rw [Nat.cast_sum, Finset.sum_div]

/-- **Growth from a start on rules of own order at most `(ρ, j + 1)`** (system form): in every
residue class the counts over `n ^ j ρ ^ n` converge almost surely, and the limit is not zero when
every generation holds a rule of critical height `j + 1` at the rate `ρ`. Here the system is
probabilistic, `ρ > 1`, and `H ≥ 1` is a common multiple of the periods of the critical classes of
`ρ⁻¹ M`, `M` the mean matrix. -/
theorem ae_exists_limits_of_ownRate_le {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {H : ℕ} (hH : 0 < H) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) (j : ℕ) (z : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ ρ) →
      (∀ R, z R ≠ 0 → ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ j + 1) →
      ∀ r, ∃ L : V → ℝ, (∀ S, 0 ≤ L S) ∧
        ((∀ n, ∃ S, j + 1 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix) S ∧ generationVector z n ω S ≠ 0) →
          ∃ S, 0 < L S) ∧
        ∀ S, Tendsto (fun m : ℕ => (generationVector z (H * m + r) ω S : ℝ) /
          (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 (L S)) := by
  classical
  by_cases hz1 : ∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ ρ
  swap
  · exact Eventually.of_forall fun ω h => absurd h hz1
  by_cases hz2 : ∀ R, z R ≠ 0 → ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ j + 1
  swap
  · exact Eventually.of_forall fun ω _ h => absurd h hz2
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨U, hU⟩ : ∃ U : Finset V, ∀ R, R ∈ U ↔ ownRate F.meanMatrix R ≤ ρ :=
    ⟨Finset.univ.filter fun R => ownRate F.meanMatrix R ≤ ρ, fun R => by simp⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ownRate_le hMnn ((hU R).1 hR) (mt (hU S).2 hS)
  have hclA : ∀ R ∈ (U : Set V), ∀ S, S ∉ (U : Set V) → (ρ⁻¹ • F.meanMatrix) R S = 0 :=
    fun R hR S hS => by
      rw [Matrix.smul_apply, hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h),
        smul_zero]
  have hzU : ∀ R, R ∉ U → z R = 0 := fun R hR => by_contra fun h => hR ((hU R).2 (hz1 R h))
  have hm : (stopOutside F U).meanMatrix = F.meanMatrix.blockOn (U : Set V) := by
    rw [meanMatrix_stopOutside_eq_rowsOn, rowsOn_eq_blockOn hcl]
  have hBnn := Matrix.blockOn_nonneg hMnn (U : Set V)
  have hrad : (F.meanMatrix.blockOn (U : Set V)).realRadius ≤ ρ :=
    realRadius_blockOn_le_of_ownRate_le hMnn hρ0.le
      (fun R hR S hS => hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h))
      fun R hR => (hU R).1 (Finset.mem_coe.1 hR)
  have hOL : HasPowerLimitsMod (ρ⁻¹ • F.meanMatrix.blockOn (U : Set V)) H := by
    refine IsPeriodMultiple.hasPowerLimitsMod (inv_smul_apply_nonneg hBnn hρ0)
      (spectralRadius_inv_smul_le_one hBnn hρ0 hrad) hH ?_
    rw [← blockOn_smul]
    exact hM.blockOn hA (isReachConvex_of_closed hA hclA)
  have hht : ∀ R ∈ U, ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn (U : Set V)) R =
      ruleHeight (ρ⁻¹ • F.meanMatrix) R := fun R hR => by
    rw [← blockOn_smul]
    exact ruleHeight_blockOn_of_closed hA hclA (Finset.mem_coe.2 hR)
  have hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • (stopOutside F U).meanMatrix) R → z R = 0 :=
    fun R hR => by
      by_contra h
      have hRU := by_contra fun h' => h (hzU R h')
      rw [hm, hht R hRU] at hR
      have := hz2 R h
      omega
  have hOL' : HasPowerLimitsMod (ρ⁻¹ • (stopOutside F U).meanMatrix) H := by rw [hm]; exact hOL
  have key : ∀ r, ∀ᵐ ω ∂offspringArrayLaw (stopOutside F U).offspringMeasure,
      ∃ L : V → ℝ, (∀ S, 0 ≤ L S) ∧
        ((∀ n, ∃ S, j + 1 ≤ ruleHeight (ρ⁻¹ • (stopOutside F U).meanMatrix) S ∧
          generationVector z n ω S ≠ 0) → ∃ S, 0 < L S) ∧
        ∀ S, Tendsto (fun m : ℕ => (generationVector z (H * m + r) ω S : ℝ) /
          (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 (L S)) := fun r => by
    obtain ⟨h1, -, -, h2⟩ :=
      tendsto_div_pow_growthLimit (stopOutside F U).hasMeanMatrix_offspringMeasure
      (stopOutside F U).lintegral_sq_offspringMeasure_ne_top (stopOutside F U).meanMatrix_nonneg hρ
        hH
      hOL' j z hz r
    filter_upwards [h1, h2, (growthLimit_ne_zero_ae_eq hρ hH hOL' j z hz r).mem_iff] with ω h1 h2 h3
    refine ⟨_, h2, fun h => ?_, h1⟩
    obtain ⟨S, hS⟩ := h3.2 h
    exact ⟨S, lt_of_le_of_ne (h2 S) (Ne.symm hS)⟩
  have hgenU :=
    ae_generationVector_eq_zero_of_closed F.hasMeanMatrix_offspringMeasure (U := (U : Set V))
    (fun R hR S hS => hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h)) z
    (fun R hR => hzU R fun h => hR (Finset.mem_coe.2 h))
  filter_upwards [ae_comp_of_map_eq (measurable_stopArray U) (map_stopArray F U) (ae_all_iff.2 key),
    ae_generationVector_stopArray F hcl z hzU, hgenU] with ω h1 h2 h3 _ _ r
  obtain ⟨L, hL, hpos, hlim⟩ := h1 r
  simp only [h2] at hpos hlim
  refine ⟨L, hL, fun h => hpos fun n => ?_, hlim⟩
  obtain ⟨S, hS, hne⟩ := h n
  have hSU : S ∈ U := by_contra fun h' => hne (h3 n S fun h => h' (Finset.mem_coe.1 h))
  exact ⟨S, by rw [hm, hht S hSU]; exact hS, hne⟩

/-- **Rules of own rate at most one do not grow at a rate above one** (system form): from a start on
such rules the counts over `θ ^ n` go to zero almost surely, for every `θ > 1`. Here the system is
probabilistic. -/
theorem ae_tendsto_div_pow_zero_of_ownRate_le_one {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {θ : ℝ} (hθ : 1 < θ) (z : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1) →
      ∀ S, Tendsto (fun n => (generationVector z n ω S : ℝ) / θ ^ n) atTop (𝓝 0) := by
  classical
  by_cases hz1 : ∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1
  swap
  · exact Eventually.of_forall fun ω h => absurd h hz1
  have hθ0 : 0 < θ := one_pos.trans hθ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hθ0
  obtain ⟨U, hU⟩ : ∃ U : Finset V, ∀ R, R ∈ U ↔ ownRate F.meanMatrix R ≤ 1 :=
    ⟨Finset.univ.filter fun R => ownRate F.meanMatrix R ≤ 1, fun R => by simp⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ownRate_le hMnn ((hU R).1 hR) (mt (hU S).2 hS)
  have hzU : ∀ R, R ∉ U → z R = 0 := fun R hR => by_contra fun h => hR ((hU R).2 (hz1 R h))
  have hm : (stopOutside F U).meanMatrix = F.meanMatrix.blockOn (U : Set V) := by
    rw [meanMatrix_stopOutside_eq_rowsOn, rowsOn_eq_blockOn hcl]
  have hrad : (F.meanMatrix.blockOn (U : Set V)).realRadius ≤ 1 :=
    realRadius_blockOn_le_of_ownRate_le hMnn zero_le_one
      (fun R hR S hS => hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h))
      fun R hR => (hU R).1 (Finset.mem_coe.1 hR)
  have h1 :=
    (tendsto_div_pow_zero_of_ruleHeight_eq_zero (stopOutside F U).hasMeanMatrix_offspringMeasure
    (stopOutside F U).lintegral_sq_offspringMeasure_ne_top (stopOutside F U).meanMatrix_nonneg hθ
    (by rw [hm]; exact hrad.trans hθ.le) z fun R hR => hzU R fun hRU => by
      rw [hm, ← blockOn_smul, ruleHeight_blockOn_of_closed hA (fun T hT S hS => by
        rw [Matrix.smul_apply, hcl T (Finset.mem_coe.1 hT) S fun h => hS (Finset.mem_coe.2 h),
          smul_zero]) (Finset.mem_coe.2 hRU)] at hR
      exact absurd ((le_ownRate_of_one_le_ruleHeight hMnn hθ0 hR).trans ((hU R).1 hRU))
        hθ.not_ge).1
  filter_upwards [ae_comp_of_map_eq (measurable_stopArray U) (map_stopArray F U) h1,
    ae_generationVector_stopArray F hcl z hzU] with ω h1 h2 _
  simpa only [h2] using h1

/-- **Rules of own rate at most one die out** (system form), when no nonempty set of rules is final,
that is, passes itself on with exactly one child in the set from each member. Here the system is
probabilistic. -/
theorem ae_exists_generationVector_eq_zero {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (hfin : ∀ C, ¬ IsFinalSet F.offspringMeasure C) (z : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1) →
      ∃ n, generationVector z n ω = 0 := by
  classical
  by_cases hz1 : ∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1
  swap
  · exact Eventually.of_forall fun ω h => absurd h hz1
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨U, hU⟩ : ∃ U : Finset V, ∀ R, R ∈ U ↔ ownRate F.meanMatrix R ≤ 1 :=
    ⟨Finset.univ.filter fun R => ownRate F.meanMatrix R ≤ 1, fun R => by simp⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ownRate_le hMnn ((hU R).1 hR) (mt (hU S).2 hS)
  have hzU : ∀ R, R ∉ U → z R = 0 := fun R hR => by_contra fun h => hR ((hU R).2 (hz1 R h))
  have hm : (stopOutside F U).meanMatrix = F.meanMatrix.blockOn (U : Set V) := by
    rw [meanMatrix_stopOutside_eq_rowsOn, rowsOn_eq_blockOn hcl]
  have hrad : (F.meanMatrix.blockOn (U : Set V)).realRadius ≤ 1 :=
    realRadius_blockOn_le_of_ownRate_le hMnn zero_le_one
      (fun R hR S hS => hcl R (Finset.mem_coe.1 hR) S fun h => hS (Finset.mem_coe.2 h))
      fun R hR => (hU R).1 (Finset.mem_coe.1 hR)
  have hfin' : ∀ C, ¬ IsFinalSet (stopOutside F U).offspringMeasure C := fun C hC => by
    refine hfin C ⟨hC.1, fun R hR => ?_⟩
    have h1 := hC.2 R hR
    rw [offspringMeasure_stopOutside] at h1
    have h2 := ae_of_ae_map (measurable_stopRow U R).aemeasurable h1
    by_cases hRU : R ∈ U
    · simpa only [stopRow_of_mem hRU] using h2
    · obtain ⟨x, hx⟩ := h2.exists
      rw [stopRow_of_notMem hRU] at hx
      simp at hx
  have h1 : extinctionVector (stopOutside F U).offspringMeasure = 1 := by
    rw [(stopOutside F U).hasMeanMatrix_offspringMeasure.extinctionVector_eq_one_iff hfin', hm,
      ← Matrix.realRadius_le_one_iff]
    exact hrad
  have h2 := measure_exists_generationVector_eq_zero (stopOutside F U).offspringMeasure z
  rw [h1] at h2
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, ENNReal.ofReal_one] at h2
  have hE : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ | ∃ n, generationVector z n ω = 0} := by
    rw [show {ω : ℕ → V × ℕ → V → ℕ | ∃ n, generationVector z n ω = 0} =
      ⋃ n, {ω | generationVector z n ω = 0} by ext; simp]
    exact MeasurableSet.iUnion fun n => measurable_generationVector z n (measurableSet_singleton 0)
  have h3 : ∀ᵐ ω ∂offspringArrayLaw (stopOutside F U).offspringMeasure,
      ∃ n, generationVector z n ω = 0 := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hE).2 h2
  filter_upwards [ae_comp_of_map_eq (measurable_stopArray U) (map_stopArray F U) h3,
    ae_generationVector_stopArray F hcl z hzU] with ω h1 h2 _
  simpa only [h2] using h1

/-- **How a run grows, whatever it loses** (system form). For a probabilistic polynomial system on
finitely many types, any start, and any `H ≥ 1` that is a common multiple of the periods at every
rate: almost surely either from some generation on every type present has own rate at most one, and
the counts over `θ ^ n` go to zero for every `θ > 1`; or the run grows at the order `n ^ j ρ ^ n`
of the largest types it keeps, with `ρ > 1`. -/
theorem ae_slow_or_growsAtOrder {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {H : ℕ} (hH : 0 < H)
    (hM : ∀ ρ : ℝ, 0 < ρ → IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
      ((∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 → ownRate F.meanMatrix S ≤ 1) ∧
        ∀ θ : ℝ, 1 < θ → ∀ S,
          Tendsto (fun n => (generationVector z₀ n ω S : ℝ) / θ ^ n) atTop (𝓝 0)) ∨
      ∃ ρ : ℝ, 1 < ρ ∧ ∃ j, GrowsAtOrder F.meanMatrix H (fun n => generationVector z₀ n ω) ρ j := by
  have hMnn := F.meanMatrix_nonneg
  have hg := ae_forall_generationVector_dropRows (μ := F.offspringMeasure)
    (p := fun z ω => ∀ T : V, 1 < ownRate F.meanMatrix T → ∀ j : ℕ,
      (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ ownRate F.meanMatrix T) →
      (∀ R, z R ≠ 0 → ruleHeight ((ownRate F.meanMatrix T)⁻¹ • F.meanMatrix) R ≤ j + 1) →
      ∀ r, ∃ L : V → ℝ, (∀ S, 0 ≤ L S) ∧
        ((∀ n, ∃ S, j + 1 ≤ ruleHeight ((ownRate F.meanMatrix T)⁻¹ • F.meanMatrix) S ∧
          generationVector z n ω S ≠ 0) → ∃ S, 0 < L S) ∧
        ∀ S, Tendsto (fun m : ℕ => (generationVector z (H * m + r) ω S : ℝ) /
          (((H * m + r : ℕ) : ℝ) ^ j * ownRate F.meanMatrix T ^ (H * m + r))) atTop (𝓝 (L S)))
    (fun z => ae_all_iff.2 fun T => by
      by_cases hT : 1 < ownRate F.meanMatrix T
      · filter_upwards [ae_all_iff.2 fun j =>
          ae_exists_limits_of_ownRate_le hH hT (hM _ (one_pos.trans hT)) j z] with ω h _ j
        exact h j
      · exact Eventually.of_forall fun ω h => absurd h hT) z₀
  have hs := ae_forall_generationVector_dropRows (μ := F.offspringMeasure)
    (p := fun z ω => ∀ k : ℕ, (∀ R, z R ≠ 0 → ownRate F.meanMatrix R ≤ 1) →
      ∀ S, Tendsto (fun n => (generationVector z n ω S : ℝ) / (1 + 1 / ((k : ℝ) + 1)) ^ n)
        atTop (𝓝 0))
    (fun z => ae_all_iff.2 fun k =>
      ae_tendsto_div_pow_zero_of_ownRate_le_one (by
        have := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
        linarith) z) z₀
  filter_upwards [hg, hs, ae_exists_parent F z₀] with ω hg hs hpar
  -- the first case follows from the bound on the own rates
  have hsmall : (∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 →
      ownRate F.meanMatrix S ≤ 1) → ∀ θ : ℝ, 1 < θ → ∀ S,
        Tendsto (fun n => (generationVector z₀ n ω S : ℝ) / θ ^ n) atTop (𝓝 0) := by
    intro h θ hθ S
    obtain ⟨N, hN⟩ := h.exists
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hθ)
    have h1 := hs N k hN S
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h2 : Tendsto (fun n => (generationVector z₀ (N + n) ω S : ℝ) / θ ^ n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
      rw [generationVector_dropRows]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by linarith) n)
        (pow_le_pow_left₀ (by linarith) (by linarith) n)
    have h3 := h2.mul_const (θ ^ N)⁻¹
    rw [zero_mul] at h3
    rw [← tendsto_add_atTop_iff_nat N]
    refine h3.congr fun n => ?_
    rw [Nat.add_comm n N, pow_add, div_mul_eq_div_div_swap, div_eq_mul_inv _ (θ ^ N)]
  by_cases hdie : ∃ n, generationVector z₀ n ω = 0
  · obtain ⟨n, hn⟩ := hdie
    refine Or.inl (and_iff_left_of_imp hsmall |>.2 ?_)
    filter_upwards [eventually_ge_atTop n] with m hm S hS
    refine absurd ?_ hS
    rw [monotone_setOf_generationVector_eq_zero z₀ hm hn]
    rfl
  have hne : ∀ n, {S | generationVector z₀ n ω S ≠ 0}.Nonempty := fun n => by
    by_contra h
    exact hdie ⟨n, funext fun S => by_contra fun hS => h ⟨S, hS⟩⟩
  obtain ⟨T, N, hN⟩ := Finite.exists_eventually_forall_le (ownOrder F.meanMatrix) hne fun n S hS =>
    by
    obtain ⟨R, hR, hRS⟩ := hpar n S hS
    exact ⟨R, hR, ownOrder_le_of_reachable hMnn (Matrix.reachable_of_apply_pos hRS)⟩
  have hle : ∀ S, ownOrder F.meanMatrix S ≤ ownOrder F.meanMatrix T →
      ownRate F.meanMatrix S < ownRate F.meanMatrix T ∨
        ownRate F.meanMatrix S = ownRate F.meanMatrix T ∧
          ownHeight F.meanMatrix S ≤ ownHeight F.meanMatrix T := fun S h =>
    Prod.Lex.toLex_le_toLex.1 h
  by_cases hT : 1 < ownRate F.meanMatrix T
  swap
  · refine Or.inl (and_iff_left_of_imp hsmall |>.2 ?_)
    filter_upwards [eventually_ge_atTop N] with n hn S hS
    exact ((hle S ((hN n hn).1 S hS)).elim le_of_lt fun h => h.1.le).trans (not_lt.1 hT)
  have hT0 := one_pos.trans hT
  obtain ⟨j, hj⟩ : ∃ j, ownHeight F.meanMatrix T = j + 1 :=
    ⟨ownHeight F.meanMatrix T - 1, by have := one_le_ownHeight hMnn hT0; omega⟩
  refine Or.inr ⟨ownRate F.meanMatrix T, hT, j, ?_, fun r => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨fun S hS => ?_, ?_⟩
    · rw [← hj]; exact hle S ((hN n hn).1 S hS)
    · obtain ⟨S, hS, e⟩ := (hN n hn).2
      have e' := Prod.ext_iff.1 (toLex.injective e)
      exact ⟨S, hS, e'.1, e'.2.trans hj⟩
  · have hHN : N ≤ H * N := Nat.le_mul_of_pos_left N hH
    have hheight : ∀ S, ownOrder F.meanMatrix S ≤ ownOrder F.meanMatrix T →
        ruleHeight ((ownRate F.meanMatrix T)⁻¹ • F.meanMatrix) S ≤ j + 1 := fun S h => by
      rcases hle S h with h | ⟨h, h'⟩
      · have h1 := mt (le_ownRate_of_one_le_ruleHeight hMnn hT0 (R := S)) (not_le.2 h)
        omega
      · rw [← h, ← hj]; exact h'
    obtain ⟨L, hL, hpos, hlim⟩ := hg (H * N) T hT j
      (fun R hR => (hle R ((hN _ hHN).1 R hR)).elim le_of_lt fun h => h.1.le)
      (fun R hR => hheight R ((hN _ hHN).1 R hR)) r
    have hc : 0 < (ownRate F.meanMatrix T ^ (H * N))⁻¹ := inv_pos.2 (pow_pos hT0 _)
    refine ⟨fun S => L S * (ownRate F.meanMatrix T ^ (H * N))⁻¹,
      fun S => mul_nonneg (hL S) hc.le, ?_, fun S => ?_⟩
    · obtain ⟨S, hS⟩ := hpos fun n => by
        obtain ⟨S, hS, e⟩ := (hN (H * N + n) (hHN.trans (Nat.le_add_right _ n))).2
        have e' := Prod.ext_iff.1 (toLex.injective e)
        refine ⟨S, ?_, by rw [← generationVector_dropRows]; exact hS⟩
        have h1 : ownRate F.meanMatrix S = ownRate F.meanMatrix T := e'.1
        have h2 : ownHeight F.meanMatrix S = ownHeight F.meanMatrix T := e'.2
        rw [← h1, ← hj, ← h2]
        exact le_rfl
      exact ⟨S, mul_pos hS hc⟩
    · rw [← tendsto_add_atTop_iff_nat N]
      refine (Real.tendsto_div_order_shift hT0 hH j N r (hlim S)).congr fun m => ?_
      rw [← generationVector_dropRows, show H * N + (H * m + r) = H * (m + N) + r by ring]

/-- **A run dies out or grows at a rate above one** (system form), when no nonempty set of types is
final, that is, passes itself on with exactly one child in the set from each member. Here the system
is probabilistic and `H ≥ 1` is, at every rate `ρ > 0`, a common multiple of the periods of the
critical classes of `ρ⁻¹ M`, `M` the mean matrix. -/
theorem ae_dies_or_growsAtOrder {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (hfin : ∀ C, ¬ IsFinalSet F.offspringMeasure C) {H : ℕ} (hH : 0 < H)
    (hM : ∀ ρ : ℝ, 0 < ρ → IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, (∃ n, generationVector z₀ n ω = 0) ∨
      ∃ ρ : ℝ, 1 < ρ ∧ ∃ j, GrowsAtOrder F.meanMatrix H (fun n => generationVector z₀ n ω) ρ j := by
  filter_upwards [ae_slow_or_growsAtOrder hH hM z₀,
    ae_forall_generationVector_dropRows (fun z => ae_exists_generationVector_eq_zero hfin z) z₀]
      with ω h1 h2
  refine h1.imp_left fun h => ?_
  obtain ⟨N, hN⟩ := h.1.exists
  obtain ⟨n, hn⟩ := h2 N hN
  exact ⟨N + n, by rw [generationVector_dropRows]; exact hn⟩

end MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The grammar -/

/-- **How a run of derivations grows, whatever it loses.** `Q` is a proper law on the skeleton `G`
with mean matrix `M`, `z₀` any start, and `H ≥ 1` any common multiple of the periods at every rate
(`exists_isPeriodMultiple_inv_smul` gives one); nothing else. Almost surely one of two things
happens to the generations of the run.

* From some generation on every rule present has own rate at most one, and the counts over `θ ^ n`
  go to zero for every `θ > 1`. The runs that die out are in this case.
* There are a rate `ρ > 1` and a power `j` with `GrowsAtOrder`: in every residue class modulo `H`
  the counts over `n ^ j ρ ^ n` converge to a limit that is not zero, and in every late generation
  `ρ` is the largest own rate and `j + 1`, at it, the largest own height among the rules present.

The rate and the power are read off the run. For one run they are unique (`GrowsAtOrder.unique`),
and they are those of a rule, hence one of finitely many pairs. -/
theorem ae_slow_or_growsAtOrder {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {H : ℕ}
    (hH : 0 < H) (hM : ∀ ρ : ℝ, 0 < ρ → IsPeriodMultiple (ρ⁻¹ • G.meanMatrix Q) H) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure,
      ((∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 → ownRate (G.meanMatrix Q) S ≤ 1) ∧
        ∀ θ : ℝ, 1 < θ → ∀ S,
          Tendsto (fun n => (generationVector z₀ n ω S : ℝ) / θ ^ n) atTop (𝓝 0)) ∨
      ∃ ρ : ℝ, 1 < ρ ∧ ∃ j,
        GrowsAtOrder (G.meanMatrix Q) H (fun n => generationVector z₀ n ω) ρ j := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have h := MultitypeGaltonWatson.ae_slow_or_growsAtOrder (F := G.offspringSystem Q hQ.1) hH
    (by rw [hm]; exact hM) z₀
  rw [hm] at h
  exact h

/-- **A run of derivations dies out or grows at a rate above one**, when every rule finishes with
positive probability. `Q` is a proper law on the skeleton `G`, `z₀` any start, `H ≥ 1` any common
multiple of the periods at every rate. Almost surely some generation is empty, or there are a rate
`ρ > 1` and a power `j`, those of the largest rules the run keeps, at which it grows
(`GrowsAtOrder`). -/
theorem ae_dies_or_growsAtOrder {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hpos : ∀ R, 0 < G.extinctionVector Q R) {H : ℕ} (hH : 0 < H)
    (hM : ∀ ρ : ℝ, 0 < ρ → IsPeriodMultiple (ρ⁻¹ • G.meanMatrix Q) H) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure,
      (∃ n, generationVector z₀ n ω = 0) ∨
      ∃ ρ : ℝ, 1 < ρ ∧ ∃ j,
        GrowsAtOrder (G.meanMatrix Q) H (fun n => generationVector z₀ n ω) ρ j := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hfin : ∀ C, ¬ IsFinalSet (G.offspringSystem Q hQ.1).offspringMeasure C :=
    not_isFinalSet_of_pos fun R => by
      rw [MultitypeGaltonWatson.extinctionVector_apply]
      have h := hpos R
      rw [Skeleton.extinctionVector_apply] at h
      have e : genFun (G.offspringSystem Q hQ.1).offspringMeasure = G.generatingMap Q := by
        funext s
        rw [genFun_offspringMeasure, ← Skeleton.generatingMap_eq_evalReal_offspringSystem]
      rw [e]
      exact h
  have h := MultitypeGaltonWatson.ae_dies_or_growsAtOrder (F := G.offspringSystem Q hQ.1) hfin hH
    (by rw [hm]; exact hM) z₀
  rw [hm] at h
  exact h

end PricedGrammars.Skeleton
