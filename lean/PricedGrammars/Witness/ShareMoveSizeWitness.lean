/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ShareTransferMonotonicity
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.DownClosureSize

/-!
# A witness: a share move orders the expected size, not the size draw by draw

On the grammar `S → ⟨A⟩ | y`, `A → ⟨A⟩⟨A⟩ | a` with start `S`, at the unit charge, compare the
equal shares with the share vector that moves `1/2` at `A` from the terminal production `a` to the
doubling production `⟨A⟩⟨A⟩`, the dearer of the two at the first pricing. The solved charges
are `Γ̄(A) = (1 + √5)/2`, `Γ̄(S) = 1 + √5/5` before the move and `Γ̄(A) = 1 + √3`,
`Γ̄(S) = 1 + √3/3` after it. At the unit charge the solved charge from `S` is the expected charge,
and the expected size, of a derivation from `S`, so the expected size rises. The probability of `S →
y`, which is the probability that the derivation from `S` has at most one node, rises too: from `(5
+ √5)/10` to `(3 + √3)/6`. So the size law after the move does not dominate the size law before it
in the first-order stochastic order, although its mean is larger.

## Main results

* `ShareMoveSizeWitness.skel_isAdmissibleGrammar`, `ShareMoveSizeWitness.isShareVector_movedShares`,
  `ShareMoveSizeWitness.isShareTransfer_movedShares`,
  `ShareMoveSizeWitness.prodChargeFun_giver_lt_receiver` — the grammar is admissible at `S`
  and the unit charge, and the move is a share transfer of `1/2` at `A` whose receiver has the
  larger solved charge through it at the equal shares.
* `ShareMoveSizeWitness.chargedLfp_equalShares`,
  `ShareMoveSizeWitness.chargedLfp_movedShares` — the solved charges before and after.
* `ShareMoveSizeWitness.chart_terminal` — the pricing output of `S → y` before and after.
* `ShareMoveSizeWitness.derivationMeasure_nodeCount_le_one` — under every proper subcritical
  law on this skeleton, the derivations from `S` with at most one node carry the law's
  probability of `S → y`.
* `ShareMoveSizeWitness.shareMove_not_sizeOrdered` — the headline: the expected size from `S`
  is `1 + √5/5` before and `1 + √3/3` after (strictly larger), the mass of size at most one is
  `(5 + √5)/10` before and `(3 + √3)/6` after, and it is false that the size after the move
  has at most the mass of the size before it on every event `size ≤ k`.

## Modeling decisions

* Rule `0` is `S` and rule `1` is `A`; at each rule production `0` references `A` (once at `S`,
  twice at `A`) and production `1` is terminal. The cost field is zero and the charge is
  `Skeleton.unitCharge`.
* The two share vectors are `Skeleton.equalShares` and `ShareMoveSizeWitness.movedShares`; the
  move between them is a `Skeleton.IsShareTransfer`. The laws compared are the pricing outputs
  `Skeleton.chart` at the unit charge; nothing is edited in a probability row.
* The size of a derivation is `DerivationLaw.nodeCount`, its law the image of
  `Skeleton.derivationMeasure` from `S`. The proofs that the two pricing outputs are proper laws
  are arguments of the headline (the measure does not depend on which proof is given);
  subcriticality comes from `ChargedChartBijection.chart_mem`.
* The expected size is the lower integral of the size, read through
  `Skeleton.lintegral_nodeCount_eq_expectedCharge_unitCharge` and
  `Skeleton.expectedCharge_chart`.
* "The size after the move dominates the size before it draw by draw" is read as first-order
  stochastic dominance: for every `k`, the event `size ≤ k` has at most the same mass after the
  move as before it. The headline refutes it at `k = 1`.

## Scope

* A witness: one grammar, one charge, one share transfer. It locates where the monotonicity of
  the mean stops. `Skeleton.IsShareTransfer.chargedLfp_lt_iff_reach` says that a
  transfer toward the production with the larger solved charge through it raises the solved
  charge exactly at the rules that reach the moved rule; at the unit charge that is the expected
  size. Every hypothesis of that statement holds on the witness: productivity
  (`ShareMoveSizeWitness.skel_productive`), a positive charge
  (the unit charge, `1` on every production), two share vectors
  (`Skeleton.isShareVector_equalShares`, `ShareMoveSizeWitness.isShareVector_movedShares`), a
  share transfer (`ShareMoveSizeWitness.isShareTransfer_movedShares`), and the strict comparison
  of the solved charges through the giver and the receiver that selects its case
  (`ShareMoveSizeWitness.prodChargeFun_giver_lt_receiver`). This module shows that the rise
  is a rise of the mean only: the size law itself need not rise in the stochastic order.
* The reverse comparison (whether the size before the move dominates the size after it) is not
  stated here. Nothing here is stated about other charges, other share vectors or other
  grammars.

## Tags

witness, share transfer, expected size, stochastic order
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace ShareMoveSizeWitness

open Skeleton

/-- **The skeleton** `S → ⟨A⟩ | y`, `A → ⟨A⟩⟨A⟩ | a`: rule `0` is `S`, rule `1` is `A`; at each
rule production `0` references `A` (once at `S`, twice at `A`) and production `1` is terminal. -/
abbrev skel : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 ∧ S = 1 then (if R = 0 then 1 else 2) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The moved share vector**: the equal shares with `1/2` moved at `A` from the terminal
production `a` to the doubling production `⟨A⟩⟨A⟩`, so `A` carries `(3/2, 1/2)` and `S` keeps
`(1, 1)`. -/
abbrev movedShares : skel.ProdFun :=
  fun R p => if R = 1 then (if (p : ℕ) = 0 then 3 / 2 else 1 / 2) else 1

/-- Both rules have two productions. -/
theorem skel_n (R : Fin 2) : skel.n R = 2 := rfl

/-- At the unit charge and the equal shares, `(1 + √5/5, (1 + √5)/2)` is a nonnegative fixed
point of the charged operator. -/
theorem isNonnegFixedPoint_equalShares :
    skel.IsNonnegFixedPoint skel.unitCharge skel.equalShares
      ![1 + Real.sqrt 5 / 5, (1 + Real.sqrt 5) / 2] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun R => ?_⟩
  · change (0 : ℝ) ≤ 1 + Real.sqrt 5 / 5
    positivity
  · change (0 : ℝ) ≤ (1 + Real.sqrt 5) / 2
    positivity
  · fin_cases R
    · simp only [chargedPhiAtShares, Fin.zero_eta, Fin.isValue, equalShares, unitCharge,
        prodCharge, Fin.val_eq_zero_iff, ↓reduceIte, Nat.cast_ite, Nat.cast_one,
        CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Fin.sum_univ_two, zero_ne_one, and_false,
        and_true, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, one_ne_zero, add_zero,
        inv_one, Matrix.cons_val_zero]
      rw [skel_n]
      have h1 : (0 : ℝ) < 1 + (1 + √5) / 2 := by positivity
      push_cast
      field_simp
      nlinarith
    · simp only [chargedPhiAtShares, Fin.mk_one, Fin.isValue, equalShares, unitCharge,
        prodCharge, Fin.val_eq_zero_iff, one_ne_zero, ↓reduceIte, Nat.cast_ite, Nat.cast_ofNat,
        CharP.cast_eq_zero, ite_mul, zero_mul, Fin.sum_univ_two, zero_ne_one, and_false, and_true,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, one_mul, add_zero, inv_one]
      rw [skel_n]
      have h1 : (0 : ℝ) < 1 + 2 * ((1 + √5) / 2) := by positivity
      push_cast
      field_simp
      nlinarith

/-- At the unit charge and the moved shares, `(1 + √3/3, 1 + √3)` is a nonnegative fixed point
of the charged operator. -/
theorem isNonnegFixedPoint_movedShares :
    skel.IsNonnegFixedPoint skel.unitCharge movedShares
      ![1 + Real.sqrt 3 / 3, 1 + Real.sqrt 3] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun R => ?_⟩
  · change (0 : ℝ) ≤ 1 + Real.sqrt 3 / 3
    positivity
  · change (0 : ℝ) ≤ 1 + Real.sqrt 3
    positivity
  · fin_cases R
    · simp only [chargedPhiAtShares, Fin.zero_eta, Fin.isValue, prodCharge, unitCharge,
        Fin.val_eq_zero_iff, ↓reduceIte, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, ite_mul,
        one_mul, zero_mul, Fin.sum_univ_two, zero_ne_one, and_false, and_true, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add, one_ne_zero, add_zero, inv_one, Matrix.cons_val_zero]
      rw [skel_n]
      have h1 : (0 : ℝ) < 1 + (1 + √3) := by positivity
      push_cast
      field_simp
      nlinarith
    · simp only [chargedPhiAtShares, Fin.mk_one, Fin.isValue, prodCharge, unitCharge,
        Fin.val_eq_zero_iff, one_ne_zero, ↓reduceIte, Nat.cast_ite, Nat.cast_ofNat,
        CharP.cast_eq_zero, ite_mul, zero_mul, Fin.sum_univ_two, zero_ne_one, and_false, and_true,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, one_div, add_zero, inv_one,
        mul_one]
      rw [skel_n]
      have h1 : (0 : ℝ) < 1 + 2 * (1 + √3) := by positivity
      push_cast
      field_simp
      nlinarith

/-- The skeleton is productive: production `1` of every rule is terminal. -/
theorem skel_productive : skel.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) fun _ hS => absurd (by simp) hS

/-- **The grammar is admissible** at the start `S` and the unit charge. -/
theorem skel_isAdmissibleGrammar : skel.IsAdmissibleGrammar 0 skel.unitCharge where
  preconditioned := fun R => by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 2) trivial
        (by decide)
  productive := skel_productive
  activeCharge := fun _ _ _ => one_pos

/-- The moved shares form a share vector. -/
theorem isShareVector_movedShares : skel.IsShareVector movedShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [movedShares]
  · fin_cases R
    · simp only [Fin.zero_eta, Fin.isValue, Finset.sum_ite_irrel, zero_ne_one, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        mul_one, skel_n]
    · simp only [Fin.mk_one, Fin.isValue, Finset.sum_ite_irrel, ↓reduceIte, Fin.val_eq_zero_iff,
        one_div, Fin.sum_univ_two, one_ne_zero, skel_n, Nat.cast_ofNat]
      norm_num

/-- **The move is a share transfer** of `1/2` at `A` from `a` to `⟨A⟩⟨A⟩`. Here the skeleton is
`skel` and the move goes from the equal shares to `movedShares`. -/
theorem isShareTransfer_movedShares :
    skel.IsShareTransfer skel.equalShares movedShares (R := 1) 0 1 (1 / 2) where
  ne := by decide
  pos := by norm_num
  lt_giver := by norm_num [equalShares, unitCharge]
  receiver := by norm_num [equalShares, unitCharge, movedShares]
  giver := by norm_num [equalShares, unitCharge, movedShares]
  off := fun T r h₀ h₁ => by
    fin_cases T <;> fin_cases r <;> simp_all [equalShares, unitCharge]

/-- **The solved charges at the unit charge and the equal shares**: `Γ̄(S) = 1 + √5/5`,
`Γ̄(A) = (1 + √5)/2`. -/
theorem chargedLfp_equalShares :
    skel.chargedLfp skel.unitCharge skel.equalShares =
      ![1 + Real.sqrt 5 / 5, (1 + Real.sqrt 5) / 2] :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (fun _ _ => one_pos) isShareVector_equalShares.1 isNonnegFixedPoint_equalShares

/-- **The solved charges at the unit charge and the moved shares**: `Γ̄(S) = 1 + √3/3`,
`Γ̄(A) = 1 + √3`. -/
theorem chargedLfp_movedShares :
    skel.chargedLfp skel.unitCharge movedShares =
      ![1 + Real.sqrt 3 / 3, 1 + Real.sqrt 3] :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (fun _ _ => one_pos) isShareVector_movedShares.1 isNonnegFixedPoint_movedShares

/-- **The receiver is the dearer production**: at the unit charge and the equal shares the solved
charge through `a` (the giver) is below the solved charge through `⟨A⟩⟨A⟩` (the receiver). -/
theorem prodChargeFun_giver_lt_receiver :
    skel.prodChargeFun skel.unitCharge
        (skel.chargedLfp skel.unitCharge skel.equalShares) 1 1 <
      skel.prodChargeFun skel.unitCharge
        (skel.chargedLfp skel.unitCharge skel.equalShares) 1 0 := by
  rw [chargedLfp_equalShares]
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, prodChargeFun_apply,
    unitCharge, Fin.coe_ofNat_eq_mod, Nat.mod_succ, one_ne_zero, false_and, ↓reduceIte,
    CharP.cast_eq_zero, zero_mul, Finset.sum_const_zero, add_zero, Nat.zero_mod, true_and,
    Nat.cast_ite, Nat.cast_ofNat, ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, lt_add_iff_pos_right, Nat.ofNat_pos,
    mul_pos_iff_of_pos_left, div_pos_iff_of_pos_right, gt_iff_lt]
  positivity

/-- **The pricing output of `S → y`** at the unit charge is `(5 + √5)/10` at the equal shares and
`(3 + √3)/6` at the moved shares. -/
theorem chart_terminal :
    skel.chart skel.unitCharge skel.equalShares 0 1 = (5 + Real.sqrt 5) / 10 ∧
      skel.chart skel.unitCharge movedShares 0 1 = (3 + Real.sqrt 3) / 6 := by
  refine ⟨?_, ?_⟩
  · rw [chart_eq, pricingOutput_apply, chargedLfp_equalShares]
    simp only [equalShares, unitCharge, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
      Matrix.cons_val_zero, one_mul, skel_n, Nat.cast_ofNat, prodCharge, Fin.coe_ofNat_eq_mod,
      Nat.mod_succ, one_ne_zero, false_and, ↓reduceIte, CharP.cast_eq_zero, zero_mul,
      Finset.sum_const_zero, add_zero, mul_one]
    ring
  · rw [chart_eq, pricingOutput_apply, chargedLfp_movedShares]
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, ite_mul,
      zero_ne_one, ↓reduceIte, one_mul, skel_n, Nat.cast_ofNat, prodCharge, unitCharge,
      Fin.coe_ofNat_eq_mod, Nat.mod_succ, one_ne_zero, false_and, CharP.cast_eq_zero, zero_mul,
      Finset.sum_const_zero, add_zero, mul_one]
    ring

/-- The one-node derivation `S → y`. -/
def terminalDerivation : skel.Derivation 0 :=
  .node (1 : Fin 2) fun _ i => absurd i.2 (by simp)

/-- A derivation from `S` has at most one node exactly when it is `S → y`. -/
theorem nodeCount_le_one_iff (τ : skel.Derivation 0) :
    DerivationLaw.nodeCount τ ≤ 1 ↔ τ = terminalDerivation := by
  constructor
  · intro h
    cases τ with
    | node p ch =>
      fin_cases p
      · exfalso
        have h1 := one_le_nodeCount (ch 1 ⟨0, by decide⟩)
        rw [DerivationLaw.nodeCount_node_sum, Fin.sum_univ_two] at h
        have h2 : DerivationLaw.nodeCount (ch 1 ⟨0, by decide⟩) ≤
            ∑ i, DerivationLaw.nodeCount (ch 1 i) :=
          Finset.single_le_sum (f := fun i => DerivationLaw.nodeCount (ch 1 i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
      · unfold terminalDerivation
        congr
        funext S i
        exact absurd i.2 (by simp)
  · rintro rfl
    exact (skel.nodeCount_node_of_forall_mult_eq_zero _ _ fun _ => by simp).le

/-- **The mass of size at most one.** Under a proper subcritical law `Q` on this skeleton, the
derivations from `S` with at most one node carry probability `Q(y|S)`. -/
theorem derivationMeasure_nodeCount_le_one {Q : skel.ProdFun} (hQ : skel.IsProperLaw Q)
    (hsub : skel.IsSubcriticalLaw Q) :
    skel.derivationMeasure Q hQ 0 {τ | DerivationLaw.nodeCount τ ≤ 1} =
      ENNReal.ofReal (Q 0 1) := by
  have hset : {τ : skel.Derivation 0 | DerivationLaw.nodeCount τ ≤ 1} = {terminalDerivation} :=
    Set.ext fun τ => nodeCount_le_one_iff τ
  rw [hset, RootConditioning.derivationMeasure_singleton _ hQ hsub, terminalDerivation,
    Derivation.prob_node_of_mult_eq_zero _ _ fun _ => by simp]

/-- `√5/5 < √3/3`. -/
theorem sqrt_five_div_five_lt : Real.sqrt 5 / 5 < Real.sqrt 3 / 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

/-- **A share move orders the mean, not the size law.** The grammar is admissible at `S` and the
unit charge, and the move is a share transfer of `1/2` at `A` toward the production with the larger
solved charge through it. At the unit charge, from `S`, the expected size is `1 + √5/5` at the equal
shares and `1 + √3/3` at the moved shares, so it rises; the mass of the derivations with at most one
node is `(5 + √5)/10` before and `(3 + √3)/6` after, so it rises too; hence it is false that for
every `k` the event `size ≤ k` has at most the same mass after the move as before it. Here the
pricing outputs at the equal shares and at the moved shares are taken as proper laws. -/
theorem shareMove_not_sizeOrdered
    (h₀ : skel.IsProperLaw (skel.chart skel.unitCharge skel.equalShares))
    (h₁ : skel.IsProperLaw (skel.chart skel.unitCharge movedShares)) :
    skel.IsAdmissibleGrammar 0 skel.unitCharge ∧ skel.IsShareVector movedShares ∧
    skel.IsShareTransfer skel.equalShares movedShares (R := 1) 0 1 (1 / 2) ∧
    skel.prodChargeFun skel.unitCharge
        (skel.chargedLfp skel.unitCharge skel.equalShares) 1 1 <
      skel.prodChargeFun skel.unitCharge
        (skel.chargedLfp skel.unitCharge skel.equalShares) 1 0 ∧
    (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₀ 0) =
        ENNReal.ofReal (1 + Real.sqrt 5 / 5)) ∧
    (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₁ 0) =
        ENNReal.ofReal (1 + Real.sqrt 3 / 3)) ∧
    (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₀ 0) <
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₁ 0)) ∧
    skel.derivationMeasure _ h₀ 0 {τ | DerivationLaw.nodeCount τ ≤ 1} =
        ENNReal.ofReal ((5 + Real.sqrt 5) / 10) ∧
    skel.derivationMeasure _ h₁ 0 {τ | DerivationLaw.nodeCount τ ≤ 1} =
        ENNReal.ofReal ((3 + Real.sqrt 3) / 6) ∧
    ¬ ∀ k : ℕ, skel.derivationMeasure _ h₁ 0 {τ | DerivationLaw.nodeCount τ ≤ k} ≤
        skel.derivationMeasure _ h₀ 0 {τ | DerivationLaw.nodeCount τ ≤ k} := by
  have hsub₀ := (ChargedChartBijection.chart_mem skel_productive
    (γ := skel.unitCharge) (fun _ _ => one_pos) isShareVector_equalShares).2.2
  have hsub₁ := (ChargedChartBijection.chart_mem skel_productive
    (γ := skel.unitCharge) (fun _ _ => one_pos) isShareVector_movedShares).2.2
  have hE₀ : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₀ 0) =
      ENNReal.ofReal (1 + Real.sqrt 5 / 5) := by
    rw [lintegral_nodeCount_eq_expectedCharge_unitCharge _ h₀ hsub₀,
      expectedCharge_chart _ skel_productive (γ := skel.unitCharge)
        (fun _ _ => one_pos) isShareVector_equalShares, chargedLfp_equalShares]
    rfl
  have hE₁ : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(skel.derivationMeasure _ h₁ 0) =
      ENNReal.ofReal (1 + Real.sqrt 3 / 3) := by
    rw [lintegral_nodeCount_eq_expectedCharge_unitCharge _ h₁ hsub₁,
      expectedCharge_chart _ skel_productive (γ := skel.unitCharge)
        (fun _ _ => one_pos) isShareVector_movedShares, chargedLfp_movedShares]
    rfl
  have hP₀ := derivationMeasure_nodeCount_le_one h₀ hsub₀
  have hP₁ := derivationMeasure_nodeCount_le_one h₁ hsub₁
  rw [chart_terminal.1] at hP₀
  rw [chart_terminal.2] at hP₁
  have hlt := sqrt_five_div_five_lt
  refine ⟨skel_isAdmissibleGrammar, isShareVector_movedShares, isShareTransfer_movedShares,
    prodChargeFun_giver_lt_receiver, hE₀, hE₁, ?_, hP₀, hP₁, fun h => ?_⟩
  · rw [hE₀, hE₁, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  · have h1 := h 1
    rw [hP₀, hP₁, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith

end ShareMoveSizeWitness

end PricedGrammars
