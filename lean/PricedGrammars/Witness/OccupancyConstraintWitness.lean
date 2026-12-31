/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Holding one cyclic component's occupancy leaves the entropy unbounded: a witness

The two-rule grammar `A → a⟨A⟩ | ⟨B⟩`, `B → b⟨B⟩ | e` (rules `A = true`, `B = false`; at each rule
the production `true` is the stay, `false` the exit) is a witness grammar. Over its proper
subcritical laws `Q`, with `a = Q(A→stay)` and `q = Q(B→stay)`:

* the expected number of `A`-nodes from `A` is `1/(1 − a)`, so holding it at `2` is holding
  `a = 1/2`;
* the radius of `A`'s component (the `1×1` block `a`) is `a`, so holding it at `1/2` is the same
  constraint;
* under it the entropy of the derivations from `A` is `2 ln 2 + h(q)/(1 − q)`, `h` the binary
  entropy, which is unbounded as `q → 1`;

so on this grammar no law of greatest entropy exists under either constraint: holding the
occupancy of the cyclic component `{A}` leaves the cyclic component `{B}` free.

## Main definitions

* `OccupancyConstraintWitness.skeleton` — the two-rule grammar.

## Main results

* `OccupancyConstraintWitness.expectedVisits_true_true` — `v_A(A)·(1 − a) = 1`, `v_A(A)` the
  expected number of visits to `A` from `A`.
* `OccupancyConstraintWitness.componentRadius_component_true` — the radius of `A`'s component is
  `a`.
* `OccupancyConstraintWitness.derivationEntropy_true` — the entropy from `A` is
  `h(a)·v_A(A) + h(q)·v_A(B)`, the binary entropies weighted by the expected visits from `A`.
* `OccupancyConstraintWitness.occupancy_constraint_expectedVisits_eq_two_iff` — the two
  constraints are `a = 1/2`, and the entropy under them is `2 ln 2 + h(q)/(1 − q)`.
* `OccupancyConstraintWitness.occupancy_constraint_exists_isProperLaw_entropy_gt` — under the
  occupancy constraint the entropy exceeds every bound.
* `OccupancyConstraintWitness.occupancy_constraint_not_exists_isProperLaw_maximal` — no law
  meeting the occupancy constraint has the greatest entropy.

## Modeling decisions

* **A law is its rows** `Q`, proper and subcritical; the expected number of `A`-nodes is the
  `expectedVisits`, the radius the `Matrix.componentRadius` of the mean matrix on
  `Condensation.component skeleton true`, the entropy the `derivationEntropy`.
* **The charge field of the skeleton** (the traversal surcharge `cost`) is `0`; it plays no role.

## Scope

This is one hand-built grammar, a witness that the statement "a law of greatest entropy exists
under a fixed occupancy of one cyclic component" fails; nothing here is claimed for other grammars.

## Tags

witness, occupancy, maximum entropy, binary entropy
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace OccupancyConstraintWitness

open Skeleton

/-- **The two-rule witness grammar** `A → a⟨A⟩ | ⟨B⟩`, `B → b⟨B⟩ | e`, with rules `A = true`,
`B = false` and, at each rule, the production `true` the stay and `false` the exit (to `B` from
`A`, terminal from `B`). -/
def skeleton : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = true then (if S = R then 1 else 0)
    else (if R = true ∧ S = false then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- A sum over the productions of a rule of the two-rule witness grammar is the sum over its two
productions. -/
lemma sum_production (R : Bool) (f : skeleton.Production R → ℝ) : ∑ p, f p = f true + f false :=
  Fintype.sum_bool f

/-- The mean matrix of the two-rule witness grammar, entrywise. -/
lemma meanMatrix_entries (Q : skeleton.ProdFun) :
    skeleton.meanMatrix Q true true = Q true true ∧
      skeleton.meanMatrix Q true false = Q true false ∧
      skeleton.meanMatrix Q false true = 0 ∧
      skeleton.meanMatrix Q false false = Q false true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Skeleton.meanMatrix_apply, sum_production] <;> simp [skeleton]

/-- At a proper law of the two-rule witness grammar the exit output of each rule is one minus its
stay output. -/
lemma rows_of_isProperLaw {Q : skeleton.ProdFun} (hQ : skeleton.IsProperLaw Q) (R : Bool) :
    Q R false = 1 - Q R true := by
  have h := hQ.2 R
  rw [sum_production] at h
  linarith

/-- **The expected number of `A`-nodes from `A`** satisfies `v_A(A)·(1 − a) = 1`, and the expected
number of `B`-nodes from `A` satisfies `v_A(B)·(1 − q) = 1`, at a proper subcritical law of the
two-rule witness grammar, `a` and `q` the stay outputs of `A` and of `B`. -/
theorem expectedVisits_true_true {Q : skeleton.ProdFun} (hQ : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) :
    skeleton.expectedVisits Q hQ true true * (1 - Q true true) = 1 ∧
      skeleton.expectedVisits Q hQ true false * (1 - Q false true) = 1 := by
  have h := VisitationNeumann.expectedVisits_eq_single_add_transpose skeleton hQ hsub true
  have hA := congrFun h true
  have hB := congrFun h false
  obtain ⟨h11, h10, h01, h00⟩ := meanMatrix_entries Q
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_bool,
    h11, h10, h01, h00, Pi.single_eq_same, Pi.single_apply] at hA hB
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, zero_add] at hA hB
  rw [rows_of_isProperLaw hQ true] at hB
  constructor
  · linarith
  · have hvA : skeleton.expectedVisits Q hQ true true * (1 - Q true true) = 1 := by linarith
    nlinarith

/-- In the two-rule witness grammar the component of `A` is `{A}`: `B` never reaches `A`. -/
lemma component_true : Condensation.component skeleton true = {true} := by
  have hreach : ∀ S, Condensation.ReachByStep skeleton false S → S = false := by
    intro S h
    induction h with
    | single h =>
      obtain ⟨p, hp⟩ := h
      cases p <;> simp_all [skeleton]
    | tail _ h ih =>
      subst ih
      obtain ⟨p, hp⟩ := h
      cases p <;> simp_all [skeleton]
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · cases S
      · exact absurd (hreach true h) (by decide)
      · rfl
  · intro h; exact Or.inl h

/-- **The radius of `A`'s component is the stay output of `A`** in the two-rule witness grammar, at
nonnegative rows. -/
theorem componentRadius_component_true {Q : skeleton.ProdFun} (hQ0 : 0 ≤ Q true true) :
    Matrix.componentRadius (skeleton.meanMatrix Q) (Condensation.component skeleton true) = Q true
        true
        := by
  obtain ⟨h11, -, -, -⟩ := meanMatrix_entries Q
  have hdiag : ((skeleton.meanMatrix Q).blockOn ((Condensation.component skeleton true : Finset
      Bool) :
      Set Bool)).map Complex.ofReal =
      Matrix.diagonal (fun b : Bool => if b then ((Q true true : ℝ) : ℂ) else 0) := by
    rw [component_true]
    ext i j
    cases i <;> cases j <;> simp [Matrix.blockOn, Matrix.diagonal, h11]
  rw [Matrix.componentRadius_eq, Matrix.realRadius, hdiag, spectralRadius, spectrum_diagonal]
  rw [iSup_range, iSup_bool_eq]
  simp only [if_true, Bool.false_eq_true, if_false, nnnorm_zero, ENNReal.coe_zero,
    Complex.nnnorm_real]
  rw [max_eq_left zero_le, ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg hQ0]

/-- **The entropy from `A`** at a proper subcritical law of the two-rule witness grammar is
`h(a)·v_A(A) + h(q)·v_A(B)`, with `a`, `q` the stay outputs of `A`, `B`, `h` the binary entropy and
`v_A` the expected visits from `A`. -/
theorem derivationEntropy_true {Q : skeleton.ProdFun} (hQ : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) :
    skeleton.derivationEntropy Q true =
      skeleton.expectedVisits Q hQ true true * Real.binEntropy (Q true true) +
        skeleton.expectedVisits Q hQ true false * Real.binEntropy (Q false true) := by
  rw [EntropyLedger.derivationEntropy_eq_sum_neumannSolve_mul skeleton hQ hsub true,
    ← VisitationNeumann.expectedVisits_eq_neumannSolve skeleton hQ hsub true, Fintype.sum_bool]
  simp only [DerivationLaw.ruleEntropy, InformationTheory.entropy]
  rw [sum_production, sum_production, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← rows_of_isProperLaw hQ true,
    ← rows_of_isProperLaw hQ false]

/-- The binary entropy per exit dominates `−ln(1 − q)`, for `0 ≤ q < 1`. -/
lemma neg_log_le_binEntropy_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    -Real.log (1 - q) ≤ Real.binEntropy q / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have := Real.negMulLog_nonneg hq0 hq1.le
  have h2 : Real.negMulLog (1 - q) = -((1 - q) * Real.log (1 - q)) := by
    rw [Real.negMulLog, neg_mul]
  rw [h2]
  nlinarith

/-- **The constraint and the entropy under it.** Over the proper subcritical laws of the two-rule
witness grammar: the expected number of `A`-nodes from `A` is `2` exactly when `A`'s stay output is
`1/2`, the radius of `A`'s component is `1/2` exactly then too, and under that constraint the
entropy from `A` is `2 ln 2 + h(q)/(1 − q)`, `q` the stay output of `B` and `h` the binary entropy.
-/
theorem occupancy_constraint_expectedVisits_eq_two_iff :
    ∀ (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q),
      skeleton.IsSubcriticalLaw Q →
      (skeleton.expectedVisits Q hQ true true = 2 ↔ Q true true = 1 / 2) ∧
      (Matrix.componentRadius (skeleton.meanMatrix Q) (Condensation.component skeleton true) =
          1 / 2 ↔ Q true true = 1 / 2) ∧
      (Q true true = 1 / 2 →
        skeleton.derivationEntropy Q true =
          2 * Real.log 2 + Real.binEntropy (Q false true) / (1 - Q false true)) := by
  intro Q hQ hsub
  obtain ⟨hvA, hvB⟩ := expectedVisits_true_true hQ hsub
  refine ⟨⟨fun h => by rw [h] at hvA; linarith, fun h => by rw [h] at hvA; linarith⟩,
    by rw [componentRadius_component_true (hQ.1 true true)], fun h => ?_⟩
  rw [derivationEntropy_true hQ hsub, h, one_div, Real.binEntropy_two_inv]
  rw [h] at hvA
  have hq1 : 1 - Q false true ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hvB; exact zero_ne_one hvB
  have hvA' : skeleton.expectedVisits Q hQ true true = 2 := by linarith
  have hvB' : skeleton.expectedVisits Q hQ true false = 1 / (1 - Q false true) := by
    field_simp; linarith
  rw [hvA', hvB']
  ring

/-- **The entropy is unbounded under the constraint.** For every bound `M` some proper subcritical
law of the two-rule witness grammar with `2` expected `A`-nodes from `A` has entropy from `A` above
`M`. -/
theorem occupancy_constraint_exists_isProperLaw_entropy_gt :
    ∀ M : ℝ, ∃ (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q),
      skeleton.IsSubcriticalLaw Q ∧ skeleton.expectedVisits Q hQ true true = 2 ∧
      M < skeleton.derivationEntropy Q true := by
  intro M
  set q : ℝ := 1 - Real.exp (-(|M| + 1)) with hqdef
  have he : 0 < Real.exp (-(|M| + 1)) := Real.exp_pos _
  have he1 : Real.exp (-(|M| + 1)) < 1 := by
    have h : -(|M| + 1) < (0 : ℝ) := by have := abs_nonneg M; linarith
    simpa using Real.exp_lt_exp.2 h
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  let Q : skeleton.ProdFun := fun R (p : Bool) =>
    if R then 1 / 2 else (if p then q else 1 - q)
  have hQ : skeleton.IsProperLaw Q := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · cases R <;> cases p <;> simp [Q] <;> linarith
    · rw [sum_production]; cases R <;> simp [Q]; norm_num
  have hsub : skeleton.IsSubcriticalLaw Q := by
    rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le skeleton hQ.1]
    have h1q : 0 < 1 - q := by linarith
    obtain ⟨h11, h10, h01, h00⟩ := meanMatrix_entries Q
    refine ⟨fun R => if R then 2 + 1 / (1 - q) else 1 / (1 - q), fun R => ?_, fun R => ?_⟩
    · cases R
      · simp only [Pi.zero_apply, Bool.false_eq_true, if_false]
        exact (div_pos one_pos h1q).le
      · simp only [Pi.zero_apply, if_true]; have := div_pos one_pos h1q; linarith
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool]
      cases R
      · rw [h01, h00]
        simp only [Bool.false_eq_true, if_false, if_true, Q]
        apply le_of_eq
        field_simp
        ring
      · rw [h11, h10]
        simp only [Bool.false_eq_true, if_false, if_true, Q]
        apply le_of_eq
        field_simp
        ring
  refine ⟨Q, hQ, hsub, ?_, ?_⟩
  · exact ((occupancy_constraint_expectedVisits_eq_two_iff Q hQ hsub).1).2 (by simp [Q])
  · rw [(occupancy_constraint_expectedVisits_eq_two_iff Q hQ hsub).2.2 (by simp [Q])]
    have hQq : Q false true = q := by simp [Q]
    rw [hQq]
    have h1 := neg_log_le_binEntropy_div hq0.le hq1
    have h2 : -Real.log (1 - q) = |M| + 1 := by
      rw [hqdef, sub_sub_cancel, Real.log_exp, neg_neg]
    have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h4 := le_abs_self M
    linarith

/-- **No law of greatest entropy under the constraint.** No proper subcritical law of the two-rule
witness grammar with `2` expected `A`-nodes from `A` has the greatest entropy from `A` among all
such laws.

Kept, though the proof does not read it: that the law supposed to have the greatest entropy is
itself subcritical and meets the constraint. A maximum is attained at one of the laws compared; the
conditions on the laws it is compared with are read. -/
theorem occupancy_constraint_not_exists_isProperLaw_maximal :
    ¬ ∃ (Q : skeleton.ProdFun) (hQ : skeleton.IsProperLaw Q),
      skeleton.IsSubcriticalLaw Q ∧ skeleton.expectedVisits Q hQ true true = 2 ∧
      ∀ (Q' : skeleton.ProdFun) (hQ' : skeleton.IsProperLaw Q'),
        skeleton.IsSubcriticalLaw Q' → skeleton.expectedVisits Q' hQ' true true = 2 →
        skeleton.derivationEntropy Q' true ≤ skeleton.derivationEntropy Q true := by
  rintro ⟨Q, hQ, hsub, hv, hmax⟩
  obtain ⟨Q', hQ', hsub', hv', hlt⟩ :=
    occupancy_constraint_exists_isProperLaw_entropy_gt (skeleton.derivationEntropy Q true)
  exact absurd (hmax Q' hQ' hsub' hv') (not_le.2 hlt)

end OccupancyConstraintWitness

end PricedGrammars
