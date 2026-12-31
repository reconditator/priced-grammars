/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Estimation.TreeSampleBox
public import PricedGrammars.Witness.ConditionedImportWitness
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Estimation.CertifiedDecisions
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Witness.KestenTreeWitness
import PricedGrammars.Witness.LargestDerivationWitness

/-!
# Witness: a decision outside the box's event, and a size law on odd sizes only

The skeleton is `S → ⟨S⟩⟨S⟩ | a` (`CriticalPair.branchOrHalt`). At the supercritical row
`(3/5, 2/5)` a batch of `N` derivations that are all `a` has positive probability, and for large
`N` its empirical row and its radii carry a margin of the expected charge: the decision to import
is taken although the law is supercritical, because the law is outside the box. At the critical row
`(1/2, 1/2)` every derivation has an odd number of nodes, so the masses of the sizes follow no
multiple of `n^(-3/2)` along all sizes.

## Main definitions

* `BranchOrHaltReadingsWitness.halt`, `BranchOrHaltReadingsWitness.haltBatch`: the one-node
  derivation, and the batch of `N` copies of it.

## Main results

* `BranchOrHaltReadingsWitness.exists_margin_of_haltBatch`: the import at a supercritical law.
* `BranchOrHaltReadingsWitness.isIrreducible_critical_nonlinear`: the row `(1/2, 1/2)` is
  irreducible, critical and nonlinear.
* `BranchOrHaltReadingsWitness.strataSum_eq_zero_of_even`,
  `BranchOrHaltReadingsWitness.not_isEquivalent_strataSum`: the even sizes have mass zero, and the
  size law has no equivalent of the form `c·n^(-3/2)` along all sizes. That the sizes are odd is
  `PricedGrammars.LargestDerivationWitness.odd_nodeCount_branchOrHalt`.

## Modeling decisions

* **The radii** are the telescoped radii at the visit counts of the batch, at every failure
  probability in `(0, 1]` and every number of streams at least one.
* **The batch** is a tuple of complete derivations; its probability is the product of theirs.

## Scope

One skeleton at two rows. The probability that a batch leaves its box is not estimated.

## Tags

confidence box, margin, supercritical, size law, period, witness
-/

@[expose] public section

open Filter Asymptotics
open scoped ENNReal BigOperators Matrix

namespace PricedGrammars

namespace BranchOrHaltReadingsWitness

open Skeleton DerivationLaw CriticalPair ConditionedWitness TreeSampleBox

/-- The derivation `a`: one node, the halting production. -/
def halt : branchOrHalt.Derivation () :=
  .node (1 : Fin 2) fun _ i => Fin.elim0 i

/-- A batch of `N` derivations, all equal to `a`. -/
def haltBatch (N : ℕ) : Fin N → branchOrHalt.Derivation () := fun _ => halt

/-- The probability of `a` is the entry of the halting production. -/
theorem prob_halt (Q : branchOrHalt.ProdFun) : halt.prob Q = Q () (1 : Fin 2) := by
  refine (Derivation.prob_node Q _ _).trans ?_
  have : IsEmpty (Σ S : Unit, Fin (branchOrHalt.mult () (1 : Fin 2) S)) :=
    ⟨fun c => Fin.elim0 c.2⟩
  rw [Fintype.prod_empty, mul_one]

/-- The batch visits the rule once in each derivation. -/
theorem batchVisits_haltBatch (N : ℕ) (R : Unit) :
    batchVisits branchOrHalt (haltBatch N) R = N := by
  have h : ResidualLedger.visitCount branchOrHalt R halt = 1 := by
    have : IsEmpty (Σ S : Unit, Fin (branchOrHalt.mult () (1 : Fin 2) S)) :=
      ⟨fun c => Fin.elim0 c.2⟩
    rw [halt, ResidualLedger.visitCount, Fintype.sum_empty, if_pos rfl, add_zero]
  simp [batchVisits, haltBatch, h]

/-- The empirical row of the batch puts all its mass on the halting production, for `N ≥ 1`. -/
theorem empFreq_haltBatch {N : ℕ} (hN : 0 < N) (R : Unit) (p : Fin 2) :
    empFreq branchOrHalt (haltBatch N) R p = if p = 0 then 0 else 1 := by
  have h : ResidualLedger.prodCount branchOrHalt (T := R) p halt = if p = 0 then 0 else 1 := by
    have : IsEmpty (Σ S : Unit, Fin (branchOrHalt.mult () (1 : Fin 2) S)) :=
      ⟨fun c => Fin.elim0 c.2⟩
    rw [halt, ResidualLedger.prodCount, Fintype.sum_empty]
    fin_cases p <;> simp
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [empFreq, batchVisits_haltBatch, batchCount]
  simp only [haltBatch, h]
  fin_cases p <;> simp [hN']

/-- The row `(3/5, 2/5)` is supercritical: its mean number of references is `6/5`. -/
theorem importLaw_not_isSubcriticalLaw : ¬ branchOrHalt.IsSubcriticalLaw importLaw := by
  intro h
  obtain ⟨u, hu0, hu⟩ := (branchOrHalt.isSubcriticalLaw_iff_exists_one_add_mulVec_le
    isProperLaw_importLaw.1).1 h
  have h1 := hu ()
  have h2 := hu0 ()
  rw [Skeleton.mulVec_meanMatrix_apply] at h1
  simp at h1 h2
  linarith

/-- **An import at a supercritical law.** At the row `(3/5, 2/5)` on `S → ⟨S⟩⟨S⟩ | a`, a batch of
`N` derivations that are all `a` has probability `(2/5)^N`, which is positive, and for every large
`N` its empirical row and its telescoped radii carry a margin of the expected charge at the unit
charge, although the law is not subcritical. The law is outside the batch's box. Here the number of
streams is at least one and the failure probability is in `(0, 1]`. -/
theorem exists_margin_of_haltBatch {ntot δ : ℝ} (hn : 1 ≤ ntot) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ¬ branchOrHalt.IsSubcriticalLaw importLaw ∧
      (∀ N, ∏ i, (haltBatch N i).prob importLaw = (2 / 5) ^ N) ∧
      ∀ᶠ N in atTop,
        (∃ u, branchOrHalt.IsExpectedChargeMargin branchOrHalt.unitCharge
          (empFreq branchOrHalt (haltBatch N))
          (fun R => ProbabilityTheory.ConfidenceBox.radiusTel ntot δ
            (batchVisits branchOrHalt (haltBatch N) R)) u) ∧
        ¬ branchOrHalt.RowsInBox (empFreq branchOrHalt (haltBatch N))
          (fun R => ProbabilityTheory.ConfidenceBox.radiusTel ntot δ
            (batchVisits branchOrHalt (haltBatch N) R)) importLaw := by
  refine ⟨importLaw_not_isSubcriticalLaw, fun N => ?_, ?_⟩
  · have h : ∀ i, (haltBatch N i).prob importLaw = 2 / 5 := fun i => prob_halt _
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrad : Tendsto (fun N : ℕ => ProbabilityTheory.ConfidenceBox.radiusTel ntot δ N) atTop
      (nhds 0) := by
    obtain ⟨C₁, C₂, _, _, hC⟩ :=
      (CertifiedDecisions.radius_sizing (V := Unit)).1 ntot δ hn hδ hδ1
    have hlog : Tendsto (fun N : ℕ => C₂ * √(Real.log N / N)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.comp tendsto_natCast_atTop_atTop)
      simpa using h2.const_mul C₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Eventually.of_forall fun N => ProbabilityTheory.ConfidenceBox.radiusTel_nonneg _ _ _) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN using (hC N hN).2
  filter_upwards [hrad.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_gt_atTop 0] with N hh hN
  have hrow : empFreq branchOrHalt (haltBatch N) = fun _ p => if p = 0 then 0 else 1 := by
    funext R p
    exact empFreq_haltBatch hN R p
  simp only [batchVisits_haltBatch]
  rw [hrow]
  constructor
  · refine ⟨fun _ => 2, fun _ => two_pos, fun R => ?_⟩
    refine Real.sSup_le ?_ zero_le_two
    rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
    have h0 := hqb (0 : Fin 2)
    have h1 := hq.2
    have h2 := hq.1 (0 : Fin 2)
    change |q (0 : Fin 2) - 0| ≤ ProbabilityTheory.ConfidenceBox.radiusTel ntot δ N at h0
    rw [sub_zero, abs_of_nonneg h2] at h0
    change ∑ p : Fin 2,
      q p * branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) R p ≤ 2
    change ∑ p : Fin 2, q p = 1 at h1
    rw [Fin.sum_univ_two] at h1 ⊢
    simp [prodChargeFun, prodCharge, unitCharge]
    linarith
  · intro h
    have h0 := (h ()).2 (0 : Fin 2)
    simp only [if_pos, sub_zero] at h0
    norm_num [importLaw] at h0
    linarith

/-! ### Odd sizes -/

/-- **The mass of every even size is zero**, at every row and every order, on `S → ⟨S⟩⟨S⟩ | a`. -/
theorem strataSum_eq_zero_of_even (Q : branchOrHalt.ProdFun) (β : ℝ) {n : ℕ} (hn : Even n) :
    branchOrHalt.strataSum Q () n β = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun τ => if_neg ?_
  rintro rfl
  exact (Nat.not_even_iff_odd.2 (LargestDerivationWitness.odd_nodeCount_branchOrHalt τ)) hn

/-- **The even-odds row of `S → ⟨S⟩⟨S⟩ | a` is irreducible, critical and nonlinear**: its mean
matrix is irreducible of spectral radius one, and a production of positive value has two references.
-/
theorem isIrreducible_critical_nonlinear :
    (branchOrHalt.meanMatrix branchOrHaltLaw).IsIrreducible ∧
      (branchOrHalt.meanMatrix branchOrHaltLaw).realRadius = 1 ∧
      ∃ R, ∃ p : branchOrHalt.Production R, 0 < branchOrHaltLaw R p ∧
        2 ≤ ∑ S, branchOrHalt.mult R p S := by
  refine ⟨KestenTreeWitness.isIrreducible_meanMatrix_branchOrHaltLaw, ?_,
    (), (0 : Fin 2), by norm_num, by simp⟩
  rw [meanMatrix_branchOrHaltLaw, Matrix.realRadius_unit (by simp)]
  simp

/-- **No `n^(-3/2)` law along all sizes.** At the row `(1/2, 1/2)` on `S → ⟨S⟩⟨S⟩ | a` the mean
matrix is `1`, so the law is critical on one irreducible component, the mass of size one is positive
and the mass of every even size is zero. So the masses of the sizes are equivalent to `c·n^(-3/2)`
for no `c ≠ 0`: the law of the sizes reads along the residue class the sizes occupy. -/
theorem not_isEquivalent_strataSum :
    branchOrHalt.IsProperLaw branchOrHaltLaw ∧ branchOrHalt.IsPositiveLaw branchOrHaltLaw ∧
      (branchOrHalt.meanMatrix branchOrHaltLaw = Matrix.of fun _ _ => 1) ∧
      0 < branchOrHalt.strataSum branchOrHaltLaw () 1 1 ∧
      (∀ n, Even n → branchOrHalt.strataSum branchOrHaltLaw () n 1 = 0) ∧
      ∀ c : ℝ, c ≠ 0 → ¬ IsEquivalent atTop
        (fun n : ℕ => (branchOrHalt.strataSum branchOrHaltLaw () n 1).toReal)
        fun n : ℕ => c * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  refine ⟨isProperLaw_branchOrHaltLaw, isPositiveLaw_branchOrHaltLaw,
    meanMatrix_branchOrHaltLaw, ?_, fun n hn => strataSum_eq_zero_of_even _ _ hn,
    fun c hc h => ?_⟩
  · have h1 : nodeCount halt = 1 := by
      have : IsEmpty (Σ S : Unit, Fin (branchOrHalt.mult () (1 : Fin 2) S)) :=
        ⟨fun c => Fin.elim0 c.2⟩
      rw [halt, nodeCount_node, Fintype.sum_empty, add_zero]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum halt)
    rw [if_pos h1, prob_halt, ENNReal.rpow_one]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  · obtain ⟨φ, hφ, he⟩ := h.exists_eq_mul
    have h2 := (hφ.eventually_ne one_ne_zero).and he
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    obtain ⟨h3, h4⟩ := hN (2 * (N + 1)) (by omega)
    change (branchOrHalt.strataSum branchOrHaltLaw () (2 * (N + 1)) 1).toReal =
      φ (2 * (N + 1)) * (c * ((2 * (N + 1) : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) at h4
    rw [strataSum_eq_zero_of_even _ _ (even_two_mul _), ENNReal.toReal_zero] at h4
    have h5 : (0 : ℝ) < ((2 * (N + 1) : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact mul_ne_zero h3 (mul_ne_zero hc h5.ne') h4.symm

end BranchOrHaltReadingsWitness

end PricedGrammars
