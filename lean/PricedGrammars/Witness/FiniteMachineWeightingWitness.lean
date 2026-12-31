/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.DoubleStayExitWitness
public import PricedGrammars.StructureChange.FiniteMachineWeighting
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.FiniteMachineWeightingImage
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Witnesses for the images of finite-machine weightings

Four witnesses on small grammars, each at a pricing output, showing what the image theorem for
finite-machine weightings (`Skeleton.FiniteMachineWeighting.image_theory`) needs and how it reads.

* **C** — `S → ⟨S⟩⟨S⟩ | a` at `P = (1/4, 3/4)`, one state with weight `4/3` on the stay: the total
  `Z = 3/2` is finite, but `Σ_τ |τ|·P(τ)·W(τ) = ∞` and the named law `(1/2, 1/2)` of the product
  table is proper and critical. A finite total does not give a subcritical image.
* **N** — `s → ⟨A⟩⟨A⟩ | b`, `A → a` at `P = (1/2, 1/2)`, the weighting "mark one child": the
  derivation through `⟨A⟩⟨A⟩` carries two runs, `W = 2` there and `1` on `b`, `Z = 3/2`, and the
  draw law gives the two derivations `2/3` and `1/3`. Runs on one derivation add.
* **U** — the grammar and law of C with a weighting whose copy `(S, 1)`, never entered from the
  start, has tree total `∞`; `Z = 1`, the size-weighted total is finite, `(S, 1)` is not in the trim
  part, and the draw law is `P`.
* **S** — `s → ⟨A⟩⟨A⟩`, `A → a` at `P ≡ 1`, the `0/1` weighting of an automaton stepping always
  into `0`: the copy `(A, 1)` is reached through positive weight of the raw table but has tree total
  `0`, so the raw live part, formed, drops it; the named-law table does not reach it and its draw
  law is `P`; the raw table's own draw law is a probability law, a fibre sum of the raw weights.

## Main definitions

* `FiniteMachineWeightingWitness.lawC`, `FiniteMachineWeightingWitness.weightingC`,
  `FiniteMachineWeightingWitness.weightingU` — the law and the weightings of witnesses C and U on
  `DiversityDivergence.doubleStayExitGraph`.
* `FiniteMachineWeightingWitness.graphN`, `FiniteMachineWeightingWitness.lawN`,
  `FiniteMachineWeightingWitness.weightingN` — witness N.
* `FiniteMachineWeightingWitness.graphS`, `FiniteMachineWeightingWitness.automatonS`,
  `FiniteMachineWeightingWitness.lawS` — witness S; `FiniteMachineWeightingWitness.rawS` — its raw
  table on the rooted labelled copy (start weights as root row).

## Main results

* `FiniteMachineWeightingWitness.witness_C_theory` — witness C (pricing output, `Z = 3/2`, infinite
  size-weighted total, named law `1/2`, proper, not subcritical).
* `FiniteMachineWeightingWitness.witness_N_theory` — witness N (pricing output, `W` by size,
  `Z = 3/2`, draw-law masses `2/3` and `1/3`).
* `FiniteMachineWeightingWitness.witness_U_theory` — witness U (total `∞` at `(S, 1)`, `Z = 1`,
  finite size-weighted total, `(S, 1)` outside the trim part, draw law `P`).
* `FiniteMachineWeightingWitness.witness_S_theory` — witness S (pricing output, `(A, 1)` reached
  through positive weight of the raw table with total `0`, the raw live part formed without
  `(A, 1)`, `(A, 1)` not reached through positive weight of the named-law table, draw law `P`).
* `FiniteMachineWeightingWitness.witness_S_drawLawN` — witness S's raw table (`rawS`) draws: root
  total `1`, finite size-weighted total, live part formed without `(A, 1)`, named law proper and
  subcritical there, draw law a probability law giving `τ` the fibre sum of the raw weights.

## Modeling decisions

* Each law is shown to be a pricing output by the chart at the unit charge
  (`ChargedChartBijection.chart_chartInv`); properness, positivity and subcriticality are checked
  directly, subcriticality through the real spectral radius of the mean matrix.
* The products are the replicating duplications by the states; a copy `(R, q)` is `⟨R, q⟩`. The
  totals are tree totals in `[0, ∞]`; at the one copy of C and at the copy `(S, 1)` of U they are
  read from the fixed-point equation of the tree operator, elsewhere from the run weights.
* The trim part of a weighting is read as the reach of the root through productions of positive
  weight of the named-law table; the live part of a table is the restriction along its support
  (`LabeledCopy.livePart`), formed when the root derives within that support. The size-weighted
  total of S's raw table is bounded through the tree total of the doubled table, finite rule by
  rule from the leaves.

## Scope

These are witnesses on specific grammars, laws and weightings; they show that the hypotheses of
the image theorem cannot be weakened as described, and nothing more.

## Tags

witness, finite-machine weighting, named law, trim part, critical law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace FiniteMachineWeightingWitness

open Skeleton ReplicatingDuplication

/-- **Witness skeleton S**: `s → ⟨A⟩⟨A⟩`, `A → a` on `Fin 2` (`s = 0`, `A = 1`), one production
at each rule. -/
def graphS : Skeleton (Fin 2) where
  Production _ := Fin 1
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if R = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness automaton S**: states `Bool`, every transition into `false`, accepting `{false}`,
on witness skeleton S. -/
def automatonS : graphS.TreeAutomaton Bool where
  step _ _ _ := false
  accepting := {false}

/-- **The law of witness S**: `1` at every production (the only proper law). -/
def lawS : graphS.ProdFun := fun _ _ => 1

/-- Witness skeleton S is admissible at `s` with the unit charge. -/
theorem graphS_isAdmissibleGrammar : graphS.IsAdmissibleGrammar 0 graphS.unitCharge := by
  refine ⟨fun R => ?_, fun R => ?_, fun _ _ _ => one_pos⟩
  · fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 1) trivial
        (by simp [graphS])
  · have h1 : graphS.IsProductive 1 :=
      IsProductive.step (0 : Fin 1) fun S h => absurd h (by simp [graphS])
    fin_cases R
    · refine IsProductive.step (0 : Fin 1) fun S h => ?_
      have hS : S = 1 := by
        by_contra hne
        exact h (by simp [graphS, hne])
      rw [hS]
      exact h1
    · exact h1

theorem lawS_isProperLaw : graphS.IsProperLaw lawS :=
  ⟨fun _ _ => zero_le_one, fun R => by
    have hcard : Fintype.card (graphS.Production R) = 1 := rfl
    simp [lawS, hcard]⟩

theorem lawS_isPositiveLaw : graphS.IsPositiveLaw lawS := fun _ _ => one_pos

/-- The law of witness S is subcritical: its mean matrix is nilpotent. -/
theorem lawS_isSubcriticalLaw : graphS.IsSubcriticalLaw lawS := by
  rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff]
  have hM : ∀ R S, graphS.meanMatrix lawS R S = if R = 0 ∧ S = 1 then 2 else 0 := by
    intro R S
    simp only [meanMatrix, lawS, Matrix.of_apply, one_mul]
    change ∑ _p : graphS.Production R, (((if R = 0 ∧ S = 1 then 2 else 0 : ℕ)) : ℝ) = _
    have hcard : Fintype.card (graphS.Production R) = 1 := rfl
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
    split_ifs <;> norm_num
  refine lt_of_le_of_lt (Matrix.realRadius_le_of_mulVec_le (v := ![1, 1 / 4]) (c := 1 / 2)
    (fun R S => by rw [hM]; split_ifs <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by norm_num) fun i => ?_) (by norm_num)
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, hM]; norm_num

theorem exists_chart_eq_lawS : ∃ γ m : graphS.ProdFun, graphS.IsAdmissibleGrammar 0 γ ∧
    graphS.IsShareVector m ∧ graphS.chart γ m = lawS :=
  ⟨graphS.unitCharge, graphS.chartInv graphS.unitCharge lawS, graphS_isAdmissibleGrammar,
    ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos)
      lawS_isProperLaw lawS_isPositiveLaw lawS_isSubcriticalLaw,
    ChargedChartBijection.chart_chartInv (fun _ _ => one_pos)
      lawS_isProperLaw lawS_isPositiveLaw lawS_isSubcriticalLaw⟩

/-- Every derivation of witness skeleton S evaluates to the state `false`. -/
theorem evalState_automatonS {R : Fin 2} (τ : graphS.Derivation R) :
    automatonS.evalState τ = some false := by
  induction τ with
  | node p ch ih =>
    rw [TreeAutomaton.evalState, dif_pos fun x => by rw [ih]; rfl]
    rfl

theorem runWeight_automatonS {R : Fin 2} (τ : graphS.Derivation R) :
    (FiniteMachineWeighting.ofAutomaton automatonS).runWeight τ = 1 := by
  rw [FiniteMachineWeighting.runWeight_ofAutomaton, if_pos
    ⟨false, Finset.mem_singleton_self _, evalState_automatonS τ⟩]

/-- The copy `(A, 1)` of witness S, at the law of witness S, has tree total `0`: the automaton never
steps into `1`. -/
theorem treeTotal_productTable_automatonS :
    NamedLaw.treeTotal (G := replicateGraph graphS fun _ => Bool)
      ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS) ⟨1, true⟩ = 0 := by
  rw [NamedLaw.treeTotal, ← TreeSystem.treeStep_treeTotal, TreeSystem.treeStep_apply _ _]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [FiniteMachineWeighting.productTable_ofAutomaton]
  simp [TreeAutomaton.maskedTable, automatonS]

/-- **Witness S's raw table**: the product table of the automaton at the law of witness S on the
rooted labelled copy, the start weights as root row. -/
noncomputable abbrev rawS : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).ProdFun :=
  (FiniteMachineWeighting.ofAutomaton automatonS).rootedProductTable lawS 0

theorem rawS_nonneg : ∀ x p, 0 ≤ rawS x p :=
  ((FiniteMachineWeighting.ofAutomaton automatonS).isWeightTableOn_rootedProductTable
    lawS_isProperLaw.1 0).nonneg

/-- The raw table of witness S has tree total `1` at the root. -/
theorem treeTotal_rawS_none : NamedLaw.treeTotal rawS none = 1 := by
  rw [(FiniteMachineWeighting.ofAutomaton automatonS).treeTotal_rootedProductTable_root
    lawS_isProperLaw.1 0 ⟨false, by simp [FiniteMachineWeighting.ofAutomaton, automatonS]⟩]
  exact ((FiniteMachineWeighting.ofAutomaton automatonS).image_of_runWeight_eq_one
    lawS_isProperLaw lawS_isSubcriticalLaw fun τ => runWeight_automatonS τ).1

/-- In the rooted labelled copy of witness skeleton S, children of a copy `(R, q)` are copies of
children of `R`: only `(s, q)` has children, and they are copies of `A`. -/
theorem mult_some_ne_zero {T : Σ _ : Fin 2, Bool}
    {p : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).Production (some T)}
    {S : Option (Σ _ : Fin 2, Bool)}
    (h : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).mult (some T) p S ≠ 0) :
    ∃ z : Σ _ : Fin 2, Bool, S = some z ∧ T.1 = 0 ∧ z.1 = 1 := by
  cases S with
  | none => exact absurd rfl h
  | some z =>
    have h' := ReplicatingDerivationCount.mult_ne_zero_of_replicate graphS (fun _ => Bool)
      (x := T) (e := p) (y := z) h
    have h'' : T.1 = 0 ∧ z.1 = 1 := by
      by_contra hc
      exact h' (if_neg hc)
    exact ⟨z, rfl, h''⟩

/-- The raw table of witness S has a finite size-weighted total at the root, bounded through the
tree total of the doubled table, finite rule by rule from the leaves. -/
theorem sizeTotal_rawS_ne_top : NamedLaw.sizeTotal rawS none ≠ ⊤ := by
  set ω2 : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).ProdFun := fun T p => 2 * rawS T p
  have h1 : ∀ q : Bool, NamedLaw.treeTotal ω2 (some ⟨1, q⟩) ≠ ⊤ := fun q =>
    treeTotal_ne_top_of_children fun p S hS => by
      obtain ⟨z, -, h, -⟩ := mult_some_ne_zero hS
      simp at h
  have h0 : ∀ q : Bool, NamedLaw.treeTotal ω2 (some ⟨0, q⟩) ≠ ⊤ := fun q =>
    treeTotal_ne_top_of_children fun p S hS => by
      obtain ⟨⟨z1, z2⟩, rfl, -, h⟩ := mult_some_ne_zero hS
      dsimp only at h
      subst h
      exact h1 z2
  have hn : NamedLaw.treeTotal ω2 none ≠ ⊤ := treeTotal_ne_top_of_children fun p S hS => by
    have hS' : S = some ⟨0, p⟩ := by
      by_contra hc
      exact hS (if_neg hc)
    rw [hS']
    exact h0 p
  refine ne_top_of_le_ne_top ?_
    (NamedLaw.sizeTotal_le_sizeTransform rawS (x := 2) (by norm_num) none)
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [← NamedLaw.treeTotal_mul_eq_sizeTransform rawS rawS_nonneg (by norm_num) none]
  exact hn

/-- The copy `(A, 1)` is reached from the root through productions of positive weight of the raw
table of witness S: the root value `0`, then the tuple `(0, 1)`. -/
theorem reach_rawS :
    CountFlow.UsedReaches (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS T) none
      (some ⟨1, true⟩) := by
  set M := FiniteMachineWeighting.ofAutomaton automatonS with hMdef
  have hstart : 0 < M.start false := by simp [hMdef, FiniteMachineWeighting.ofAutomaton, automatonS]
  have hreach0 : CountFlow.UsedReaches (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS T) none
      (some ⟨0, false⟩) := by
    refine CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (false : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).Production none)
      (((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).mem_supportMask rawS _).2 hstart) ?_
    change (if some (⟨0, false⟩ : Σ _ : Fin 2, Bool) = some ⟨0, false⟩ then 1 else 0) ≠ 0
    rw [if_pos rfl]
    exact one_ne_zero
  let c : ValueTuple graphS (fun _ => Bool) (R := 0) (0 : Fin 1) := fun o => decide (o.2.val = 1)
  let e : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).Production (some ⟨0, false⟩) :=
    (⟨(0 : Fin 1), c⟩ : (replicateGraph graphS fun _ => Bool).Production ⟨0, false⟩)
  have he : 0 < rawS (some ⟨0, false⟩) e := by
    change 0 < M.productTable lawS ⟨0, false⟩ ⟨(0 : Fin 1), c⟩
    rw [hMdef, FiniteMachineWeighting.productTable_ofAutomaton]
    simp [TreeAutomaton.maskedTable, automatonS, lawS]
  refine CountFlow.UsedReaches.step hreach0 e
    (((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).mem_supportMask rawS e).2 he) ?_
  change (Finset.univ.filter fun i : Fin (graphS.mult 0 (0 : Fin 1) 1) =>
    c ⟨1, i⟩ = true).card ≠ 0
  decide

/-- The copy `(A, 1)` has tree total `0` in the raw table of witness S. -/
theorem treeTotal_rawS_A1 : NamedLaw.treeTotal rawS (some ⟨1, true⟩) = 0 :=
  (LabeledCopy.treeTotal_rootTable_some graphS _ 0 _
    ((FiniteMachineWeighting.ofAutomaton automatonS).productTable_nonneg lawS_isProperLaw.1)
    _).trans treeTotal_productTable_automatonS

/-- **Witness S: a reached copy from which no derivation finishes is dropped.** On
`s → ⟨A⟩⟨A⟩`, `A → a` at its pricing output `P ≡ 1`, the `0/1` weighting of the automaton whose
every transition goes into `0` reaches the copy `(A, 1)` through the tuple `(0, 1)` of positive
weight of the raw table, while `(A, 1)` has tree total `0`; the live part of the raw table is
formed and does not keep `(A, 1)` (so it does not keep every copy the raw support reaches); the
named-law table does not reach `(A, 1)` through positive weight; and the draw law of the named-law
table is the law of `P`. -/
theorem witness_S_theory :
    (∃ γ m : graphS.ProdFun, graphS.IsAdmissibleGrammar 0 γ ∧
      graphS.IsShareVector m ∧ graphS.chart γ m = lawS) ∧
    CountFlow.UsedReaches (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS T) none
      (some ⟨1, true⟩) ∧
    NamedLaw.treeTotal (G := replicateGraph graphS fun _ => Bool)
      ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS) ⟨1, true⟩ = 0 ∧
    (∃ hr : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).IsMaskProductive
        ((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS) none,
      some ⟨1, true⟩ ∉ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).keptReachSet
        ((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS) none hr) ∧
    ¬ CountFlow.UsedReaches (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask
        (LabeledCopy.rootTable graphS (fun _ => Bool) 0
          ((FiniteMachineWeighting.ofAutomaton automatonS).startLaw lawS 0)
          ((replicateGraph graphS fun _ => Bool).namedRows
            ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS))) T) none
      (some ⟨1, true⟩) ∧
    ∃ (hP : graphS.IsProperLaw lawS)
      (hr : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).IsMaskProductive
        ((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask
          (LabeledCopy.rootTable graphS (fun _ => Bool) 0
            ((FiniteMachineWeighting.ofAutomaton automatonS).startLaw lawS 0)
            ((replicateGraph graphS fun _ => Bool).namedRows
              ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS)))) none)
      (hQ : (LabeledCopy.livePart graphS (fun _ => Bool) 0
          (LabeledCopy.rootTable graphS (fun _ => Bool) 0
            ((FiniteMachineWeighting.ofAutomaton automatonS).startLaw lawS 0)
            ((replicateGraph graphS fun _ => Bool).namedRows
              ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS))) hr).IsProperLaw
        (LabeledCopy.liveRows graphS (fun _ => Bool) 0
          (LabeledCopy.rootTable graphS (fun _ => Bool) 0
            ((FiniteMachineWeighting.ofAutomaton automatonS).startLaw lawS 0)
            ((replicateGraph graphS fun _ => Bool).namedRows
              ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS))) hr)),
      LabeledCopy.drawLaw graphS (fun _ => Bool) 0
          (LabeledCopy.rootTable graphS (fun _ => Bool) 0
            ((FiniteMachineWeighting.ofAutomaton automatonS).startLaw lawS 0)
            ((replicateGraph graphS fun _ => Bool).namedRows
              ((FiniteMachineWeighting.ofAutomaton automatonS).productTable lawS))) hr hQ =
        graphS.derivationMeasure lawS hP 0 := by
  have hP := lawS_isProperLaw
  obtain ⟨-, hdraw⟩ := (FiniteMachineWeighting.ofAutomaton automatonS).image_of_runWeight_eq_one
    hP lawS_isSubcriticalLaw fun τ => runWeight_automatonS τ
  have hr := (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).isMaskProductive_of_treeTotal_ne_zero
    rawS
    (by rw [treeTotal_rawS_none]; exact one_ne_zero)
  refine ⟨exists_chart_eq_lawS, reach_rawS, treeTotal_productTable_automatonS,
    ⟨hr, not_mem_productiveSupport_of_treeTotal_eq_zero rawS hr treeTotal_rawS_A1⟩, fun h => ?_, hP,
    hdraw⟩
  exact ((FiniteMachineWeighting.ofAutomaton automatonS).treeTotal_ne_zero_ne_top_of_mem_reachSet
    hP.1 0 ⟨1, true⟩ h).1 treeTotal_productTable_automatonS

open Classical in
/-- **Witness S's raw table draws.** The raw table of witness S on the rooted labelled copy is
nonnegative, has root total `1` and a finite size-weighted total from the root; it reaches `(A, 1)`
through productions of positive weight and `(A, 1)` has tree total `0`; its live part is formed and
does not keep `(A, 1)`, its named law there is proper and subcritical, and its draw law is a
probability law giving each derivation `τ` the sum of the raw weights of the derivations of the live
part from the root that forget to `τ` (the root total being `1`). -/
theorem witness_S_drawLawN :
    (∀ x p, 0 ≤ rawS x p) ∧ NamedLaw.treeTotal rawS none = 1 ∧
    NamedLaw.sizeTotal rawS none ≠ ⊤ ∧
    CountFlow.UsedReaches (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS T) none
      (some ⟨1, true⟩) ∧
    NamedLaw.treeTotal rawS (some ⟨1, true⟩) = 0 ∧
    ∃ (hr : (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).IsMaskProductive
        ((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS) none)
      (hQ : (LabeledCopy.livePart graphS (fun _ => Bool) 0 rawS hr).IsProperLaw
        (LabeledCopy.liveRows graphS (fun _ => Bool) 0 rawS hr)),
      some ⟨1, true⟩ ∉ (LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).keptReachSet
        ((LabeledCopy.rootedCopy graphS (fun _ => Bool) 0).supportMask rawS) none hr ∧
      (LabeledCopy.livePart graphS (fun _ => Bool) 0 rawS hr).IsSubcriticalLaw
        (LabeledCopy.liveRows graphS (fun _ => Bool) 0 rawS hr) ∧
      IsProbabilityMeasure (LabeledCopy.drawLaw graphS (fun _ => Bool) 0 rawS hr hQ) ∧
      ∀ τ : graphS.Derivation 0, LabeledCopy.drawLaw graphS (fun _ => Bool) 0 rawS hr hQ {τ} =
        ∑' t : (LabeledCopy.livePart graphS (fun _ => Bool) 0 rawS hr).Derivation
            (LabeledCopy.liveStart graphS (fun _ => Bool) 0 rawS hr),
          if LabeledCopy.liveForget graphS (fun _ => Bool) 0 rawS hr t = τ then
            ENNReal.ofReal (t.prob (LabeledCopy.liveTable graphS (fun _ => Bool) 0 rawS hr))
          else 0 := by
  have hZ := treeTotal_rawS_none
  obtain ⟨hr, hQ, hprob, hmass, -⟩ := LabeledCopy.drawLaw_theory graphS (fun _ => Bool) 0
    (FiniteMachineWeighting.ofAutomaton automatonS).start rawS
    ((FiniteMachineWeighting.ofAutomaton automatonS).isWeightTableOn_rootedProductTable
      lawS_isProperLaw.1 0) (by rw [hZ]; exact one_ne_zero) sizeTotal_rawS_ne_top
  have hsub := (LabeledCopy.isProperLaw_and_isSubcriticalLaw_liveRows graphS (fun _ => Bool) 0
    rawS hr (by
      rw [LabeledCopy.sizeTotal_liveTable_liveStart graphS _ 0 rawS rawS_nonneg hr]
      exact sizeTotal_rawS_ne_top)).2
  refine ⟨rawS_nonneg, hZ, sizeTotal_rawS_ne_top, reach_rawS, treeTotal_rawS_A1, hr, hQ,
    not_mem_productiveSupport_of_treeTotal_eq_zero rawS hr treeTotal_rawS_A1, hsub, hprob,
    fun τ => (hmass τ).trans ?_⟩
  simp only [hZ, ENNReal.toReal_one, div_one]

/-! ### Witnesses C and U -/

open DiversityDivergence in
/-- **The law of witnesses C and U** on `S → ⟨S⟩⟨S⟩ | a`: `1/4` on the stay `⟨S⟩⟨S⟩`
(production `0`), `3/4` on the exit (production `1`). -/
noncomputable def lawC : doubleStayExitGraph.ProdFun :=
  fun _ p => if p = 0 then 1 / 4 else 3 / 4

open DiversityDivergence in
/-- **Witness weighting C**: one state, start weight `1`, weight `4/3` on the stay and `1` on the
exit, on `S → ⟨S⟩⟨S⟩ | a`. -/
noncomputable def weightingC : doubleStayExitGraph.FiniteMachineWeighting Unit where
  start _ := 1
  start_nonneg _ := zero_le_one
  weight _ _ p _ := if p = 0 then 4 / 3 else 1
  weight_nonneg _ _ _ _ := ite_nonneg (by norm_num) zero_le_one

open DiversityDivergence in
/-- **Witness weighting U**: on `S → ⟨S⟩⟨S⟩ | a`, states `Bool` (`false` the state `0`, `true` the
state `1`), start weight `1` at `false` and `0` at `true`; in state `false` weight `1` when every
child is in state `false` and `0` otherwise; in state `true` weight `4` on the stay with both
children in state `true` (`0` with another tuple) and `1` on the exit. -/
def weightingU : doubleStayExitGraph.FiniteMachineWeighting Bool where
  start q := if q then 0 else 1
  start_nonneg _ := ite_nonneg le_rfl zero_le_one
  weight _ q p c := if q then (if p = 0 then (if ∀ x, c x = true then 4 else 0) else 1)
    else (if ∀ x, c x = false then 1 else 0)
  weight_nonneg _ _ _ _ :=
    ite_nonneg (ite_nonneg (ite_nonneg (by norm_num) le_rfl) zero_le_one)
      (ite_nonneg zero_le_one le_rfl)

open DiversityDivergence

theorem lawC_isProperLaw : doubleStayExitGraph.IsProperLaw lawC :=
  ⟨fun _ p => by unfold lawC; split_ifs <;> norm_num,
    fun _ => by simp [lawC, Fin.sum_univ_two]; norm_num⟩

theorem lawC_isPositiveLaw : doubleStayExitGraph.IsPositiveLaw lawC := fun _ p => by
  unfold lawC; split_ifs <;> norm_num

/-- The law of witnesses C and U on `S → ⟨S⟩⟨S⟩ | a` is subcritical: its mean is `1/2`. -/
theorem lawC_isSubcriticalLaw : doubleStayExitGraph.IsSubcriticalLaw lawC := by
  rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff]
  have hM : ∀ R S, doubleStayExitGraph.meanMatrix lawC R S = 1 / 2 := by
    intro R S
    simp [meanMatrix, lawC]
    norm_num
  rw [Matrix.realRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 1 / 2)
    (fun R S => by rw [hM]; norm_num) (fun _ => one_pos) (by norm_num) fun i => by
      simp [Matrix.mulVec, dotProduct, hM]]
  norm_num

/-- Under weighting U every derivation of `S → ⟨S⟩⟨S⟩ | a` has fibre mass `1` at the state `false`.
-/
theorem fiberMass_weightingU_false {R : Fin 1} (τ : doubleStayExitGraph.Derivation R) :
    ReplicatingAnnotation.fiberMass weightingU.table τ false = 1 := by
  induction τ with
  | @node R p ch ih =>
    rw [ReplicatingAnnotation.fiberMass.eq_1, Finset.sum_eq_single (fun _ => false)]
    · have hw : weightingU.table ⟨R, false⟩ ⟨p, fun _ => false⟩ = 1 := by
        simp [FiniteMachineWeighting.table, weightingU]
      rw [hw, one_mul]
      exact Finset.prod_eq_one fun o _ => ih o.1 o.2
    · intro c _ hc
      have : ¬ ∀ x, c x = false := fun h => hc (funext h)
      have hw : weightingU.table ⟨R, false⟩ ⟨p, c⟩ = 0 := by
        simp [FiniteMachineWeighting.table, weightingU, this]
      rw [hw, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Weighting U has run weight `1` on every derivation of `S → ⟨S⟩⟨S⟩ | a`. -/
theorem runWeight_weightingU {R : Fin 1} (τ : doubleStayExitGraph.Derivation R) :
    weightingU.runWeight τ = 1 := by
  have h0 : weightingU.start true = 0 := rfl
  have h1 : weightingU.start false = 1 := rfl
  rw [FiniteMachineWeighting.runWeight, Fintype.sum_bool, h0, h1, fiberMass_weightingU_false,
    zero_mul, zero_add, one_mul]

/-- **The copy `(S, 1)` of weighting U has infinite tree total** at the law of witnesses C and U:
its total `z` would satisfy `z ≥ z² + 3/4`, which no real number does. -/
theorem treeTotal_weightingU_true :
    NamedLaw.treeTotal (G := replicateGraph doubleStayExitGraph fun _ => Bool)
      (weightingU.productTable lawC) ⟨0, true⟩ = ⊤ := by
  classical
  set H := replicateGraph doubleStayExitGraph fun _ => Bool
  set μ := weightingU.productTable lawC with hμdef
  set Z := TreeSystem.treeTotal (G := H) fun T p => ENNReal.ofReal (μ T p) with hZdef
  let e₁ : H.Production ⟨0, true⟩ := ⟨(0 : Fin 2), fun _ => true⟩
  let e₂ : H.Production ⟨0, true⟩ := ⟨(1 : Fin 2), fun _ => true⟩
  have hne : e₁ ≠ e₂ := fun h => absurd (congrArg Sigma.fst h) (by decide)
  have h₁ : ENNReal.ofReal (μ ⟨0, true⟩ e₁) * ∏ y, Z y ^ H.mult ⟨0, true⟩ e₁ y =
      Z ⟨0, true⟩ ^ 2 := by
    have hμ1 : μ ⟨0, true⟩ e₁ = 1 := by
      simp [hμdef, e₁, FiniteMachineWeighting.productTable, FiniteMachineWeighting.table,
        weightingU, lawC]
    rw [hμ1, ENNReal.ofReal_one, one_mul]
    rw [ReplicatingAnnotation.prod_pow_mult_eq_prod_occ (G := doubleStayExitGraph) true
      (p := (0 : Fin 2)) (fun _ => true) Z]
    rw [Finset.prod_congr rfl fun o _ => by rw [Subsingleton.elim o.1 0]]
    simp
  have h₂ : ENNReal.ofReal (μ ⟨0, true⟩ e₂) * ∏ y, Z y ^ H.mult ⟨0, true⟩ e₂ y =
      ENNReal.ofReal (3 / 4) := by
    have hμ2 : μ ⟨0, true⟩ e₂ = 3 / 4 := by
      simp [hμdef, e₂, FiniteMachineWeighting.productTable, FiniteMachineWeighting.table,
        weightingU, lawC]
    rw [hμ2, ReplicatingAnnotation.prod_pow_mult_eq_prod_occ (G := doubleStayExitGraph) true
      (p := (1 : Fin 2)) (fun _ => true) Z]
    have : IsEmpty (Σ S : Fin 1, Fin (doubleStayExitGraph.mult 0 (1 : Fin 2) S)) :=
      ⟨fun o => absurd o.2.isLt (by simp)⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hfix : Z ⟨0, true⟩ ^ 2 + ENNReal.ofReal (3 / 4) ≤ Z ⟨0, true⟩ := by
    conv_rhs => rw [hZdef, ← TreeSystem.treeStep_treeTotal, ← hZdef,
      TreeSystem.treeStep_apply _ _]
    rw [← h₁, ← h₂]
    exact (Finset.sum_pair (f := fun p => ENNReal.ofReal (μ ⟨0, true⟩ p) *
      ∏ S, Z S ^ H.mult ⟨0, true⟩ p S) hne).symm.le.trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  by_contra htop
  set z := (Z ⟨0, true⟩).toReal
  have hz : Z ⟨0, true⟩ = ENNReal.ofReal z := (ENNReal.ofReal_toReal htop).symm
  rw [hz, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (sq_nonneg _)
    (by norm_num), ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hfix
  nlinarith [sq_nonneg (z - 1 / 2)]

/-- **Witness U: an unreachable copy may have infinite total without harm.** On `S → ⟨S⟩⟨S⟩ | a`
at `P = (1/4, 3/4)`, weighting U has tree total `∞` at the copy `(S, 1)`, while `Z = 1`, the
size-weighted total is finite, `(S, 1)` is not in the trim part, and the draw law of the
named-law table is the law of `P`. -/
theorem witness_U_theory :
    NamedLaw.treeTotal (G := replicateGraph doubleStayExitGraph fun _ => Bool)
      (weightingU.productTable lawC) ⟨0, true⟩ = ⊤ ∧
    weightingU.total lawC 0 = 1 ∧
    ∑' τ : doubleStayExitGraph.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob lawC * weightingU.runWeight τ) ≠ ⊤ ∧
    ¬ CountFlow.UsedReaches (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Bool) 0)
      (fun T q => q ∈ (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Bool) 0).supportMask
        (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Bool) 0 (weightingU.startLaw lawC 0)
          ((replicateGraph doubleStayExitGraph fun _ => Bool).namedRows
            (weightingU.productTable lawC))) T) none (some ⟨0, true⟩) ∧
    ∃ (hP : doubleStayExitGraph.IsProperLaw lawC)
      (hr : (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Bool) 0).IsMaskProductive
        ((LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Bool) 0).supportMask
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Bool) 0
            (weightingU.startLaw lawC 0)
            ((replicateGraph doubleStayExitGraph fun _ => Bool).namedRows
              (weightingU.productTable lawC)))) none)
      (hQ : (LabeledCopy.livePart doubleStayExitGraph (fun _ => Bool) 0
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Bool) 0
            (weightingU.startLaw lawC 0)
            ((replicateGraph doubleStayExitGraph fun _ => Bool).namedRows
              (weightingU.productTable lawC))) hr).IsProperLaw
        (LabeledCopy.liveRows doubleStayExitGraph (fun _ => Bool) 0
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Bool) 0
            (weightingU.startLaw lawC 0)
            ((replicateGraph doubleStayExitGraph fun _ => Bool).namedRows
              (weightingU.productTable lawC))) hr)),
      LabeledCopy.drawLaw doubleStayExitGraph (fun _ => Bool) 0
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Bool) 0
            (weightingU.startLaw lawC 0)
            ((replicateGraph doubleStayExitGraph fun _ => Bool).namedRows
              (weightingU.productTable lawC))) hr hQ =
        doubleStayExitGraph.derivationMeasure lawC hP 0 := by
  have hP := lawC_isProperLaw
  have hsub := lawC_isSubcriticalLaw
  obtain ⟨hZ, hdraw⟩ := weightingU.image_of_runWeight_eq_one hP hsub
    fun τ => runWeight_weightingU τ
  refine ⟨treeTotal_weightingU_true, hZ,
    (weightingU.runMass_theory hP hsub fun τ => (runWeight_weightingU τ).le).2, fun h => ?_, hP,
    hdraw⟩
  exact (weightingU.treeTotal_ne_zero_ne_top_of_mem_reachSet hP.1 0 ⟨0, true⟩ h).2
    treeTotal_weightingU_true

/-- `S → ⟨S⟩⟨S⟩ | a` is admissible at its one rule with the unit charge. -/
theorem doubleStayExitGraph_isAdmissibleGrammar :
    doubleStayExitGraph.IsAdmissibleGrammar 0 doubleStayExitGraph.unitCharge := by
  refine ⟨fun R => ?_, doubleStayExitGraph_productive,
    fun _ _ _ => one_pos⟩
  rw [Subsingleton.elim R 0]
  exact CountFlow.UsedReaches.refl

theorem exists_chart_eq_lawC : ∃ γ m : doubleStayExitGraph.ProdFun,
    doubleStayExitGraph.IsAdmissibleGrammar 0 γ ∧ doubleStayExitGraph.IsShareVector m ∧
      doubleStayExitGraph.chart γ m = lawC :=
  ⟨doubleStayExitGraph.unitCharge, doubleStayExitGraph.chartInv doubleStayExitGraph.unitCharge lawC,
    doubleStayExitGraph_isAdmissibleGrammar,
    ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos)
      lawC_isProperLaw lawC_isPositiveLaw lawC_isSubcriticalLaw,
    ChargedChartBijection.chart_chartInv (fun _ _ => one_pos)
      lawC_isProperLaw lawC_isPositiveLaw lawC_isSubcriticalLaw⟩

/-- The replicating duplication of `S → ⟨S⟩⟨S⟩ | a` by `Unit` has one copy. -/
theorem eq_unitCopy (y : Σ _ : Fin 1, Unit) : y = ⟨0, ()⟩ := by
  obtain ⟨a, b⟩ := y
  rw [Subsingleton.elim a 0]

theorem prod_pow_mult_unit (p : Fin 2) (c : ValueTuple doubleStayExitGraph (fun _ => Unit) p)
    {M : Type*} [CommMonoid M] (Y : (Σ _ : Fin 1, Unit) → M) :
    ∏ y, Y y ^ (replicateGraph doubleStayExitGraph fun _ => Unit).mult ⟨0, ()⟩ ⟨p, c⟩ y =
      Y ⟨0, ()⟩ ^ (if p = 0 then 2 else 0) := by
  rw [ReplicatingAnnotation.prod_pow_mult_eq_prod_occ (G := doubleStayExitGraph) () c Y]
  rw [Finset.prod_congr rfl fun o _ => by rw [eq_unitCopy ⟨o.1, c o⟩]]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_sigma]
  simp

theorem treeStep_weightingC (Y : (Σ _ : Fin 1, Unit) → ℝ≥0∞) :
    TreeSystem.treeStep (G := replicateGraph doubleStayExitGraph fun _ => Unit)
        (fun T p => ENNReal.ofReal (weightingC.productTable lawC T p)) Y ⟨0, ()⟩ =
      ENNReal.ofReal (1 / 3) * Y ⟨0, ()⟩ ^ 2 + ENNReal.ofReal (3 / 4) := by
  rw [TreeSystem.treeStep_apply _ _]
  change ∑ e : (Σ p : Fin 2, ValueTuple doubleStayExitGraph (fun _ => Unit) p), _ = _
  rw [Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
  simp only [prod_pow_mult_unit]
  simp only [FiniteMachineWeighting.productTable, FiniteMachineWeighting.table, weightingC, lawC]
  norm_num

/-- **The total of weighting C is `3/2`**: the tree total of `P·w = (1/3, 3/4)` (`P` the law of
witnesses C and U on `S → ⟨S⟩⟨S⟩ | a`) solves `z = z²/3 + 3/4`, whose only root is the double root
`3/2`. -/
theorem treeTotal_weightingC :
    NamedLaw.treeTotal (G := replicateGraph doubleStayExitGraph fun _ => Unit)
      (weightingC.productTable lawC) ⟨0, ()⟩ = ENNReal.ofReal (3 / 2) := by
  set Z := TreeSystem.treeTotal (G := replicateGraph doubleStayExitGraph fun _ => Unit)
    (fun T p => ENNReal.ofReal (weightingC.productTable lawC T p)) with hZdef
  have hle : Z ≤ fun _ => ENNReal.ofReal (3 / 2) := by
    refine TreeSystem.treeTotal_le_of_treeStep_le _ fun y => ?_
    rw [eq_unitCopy y, treeStep_weightingC, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hfix : Z ⟨0, ()⟩ = ENNReal.ofReal (1 / 3) * Z ⟨0, ()⟩ ^ 2 + ENNReal.ofReal (3 / 4) := by
    conv_lhs => rw [hZdef, ← TreeSystem.treeStep_treeTotal, ← hZdef]
    exact treeStep_weightingC Z
  have htop : Z ⟨0, ()⟩ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle ⟨0, ()⟩)
  set z := (Z ⟨0, ()⟩).toReal with hzdef
  have hz : Z ⟨0, ()⟩ = ENNReal.ofReal z := (ENNReal.ofReal_toReal htop).symm
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  rw [hz, ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff hz0 (by positivity)] at hfix
  change Z ⟨0, ()⟩ = _
  rw [hz]
  congr 1
  nlinarith [sq_nonneg (z - 3 / 2)]

/-- The named law of the product table of weighting C at the law of witnesses C and U is `1/2` at
both productions. -/
theorem namedRows_weightingC (x : Σ _ : Fin 1, Unit)
    (e : (replicateGraph doubleStayExitGraph fun _ => Unit).Production x) :
    (replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
      (weightingC.productTable lawC) x e = 1 / 2 := by
  have hμ := weightingC.productTable_nonneg lawC_isProperLaw.1
  obtain ⟨a, b⟩ := x
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain ⟨p, c⟩ := e
  refine (NamedLaw.namedRows_apply_treeTotal _ hμ _ _).trans ?_
  have hZ : ∀ y, NamedLaw.treeTotal (G := replicateGraph doubleStayExitGraph fun _ => Unit)
      (weightingC.productTable lawC) y = ENNReal.ofReal (3 / 2) := fun y => by
    rw [eq_unitCopy y]; exact treeTotal_weightingC
  simp only [hZ]
  rw [prod_pow_mult_unit p c]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  simp only [FiniteMachineWeighting.productTable, FiniteMachineWeighting.table, weightingC, lawC]
  fin_cases p <;> norm_num

theorem isProperLaw_namedRows_weightingC :
    (replicateGraph doubleStayExitGraph fun _ => Unit).IsProperLaw
      ((replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC)) := by
  refine ⟨fun x e => by rw [namedRows_weightingC]; norm_num, fun x => ?_⟩
  simp only [namedRows_weightingC]
  rw [Finset.sum_const, Finset.card_univ, eq_unitCopy x]
  change (Fintype.card (Σ p : Fin 2, ValueTuple doubleStayExitGraph (fun _ => Unit) p)) • _ = _
  rw [Fintype.card_sigma]
  simp

/-- The named law `(1/2, 1/2)` of weighting C at the law of witnesses C and U is not subcritical:
its mean is `1`. -/
theorem not_isSubcriticalLaw_namedRows_weightingC :
    ¬ (replicateGraph doubleStayExitGraph fun _ => Unit).IsSubcriticalLaw
      ((replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC)) := by
  rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff, not_lt]
  have hM : ∀ x y, (replicateGraph doubleStayExitGraph fun _ => Unit).meanMatrix
      ((replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC)) x y = 1 := by
    intro x y
    rw [eq_unitCopy x, eq_unitCopy y]
    simp only [meanMatrix, Matrix.of_apply, namedRows_weightingC]
    change ∑ e : (Σ p : Fin 2, ValueTuple doubleStayExitGraph (fun _ => Unit) p),
      (1 / 2 : ℝ) * ((replicateGraph doubleStayExitGraph fun _ => Unit).mult ⟨0, ()⟩ e ⟨0, ()⟩ : ℝ)
        = 1
    rw [Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
    have h0 : (replicateGraph doubleStayExitGraph fun _ => Unit).mult ⟨0, ()⟩
        ⟨(0 : Fin 2), default⟩ ⟨0, ()⟩ = 2 := rfl
    have h1 : (replicateGraph doubleStayExitGraph fun _ => Unit).mult ⟨0, ()⟩
        ⟨(1 : Fin 2), default⟩ ⟨0, ()⟩ = 0 := rfl
    rw [h0, h1]
    norm_num
  have : Nonempty (Σ _ : Fin 1, Unit) := ⟨⟨0, ()⟩⟩
  rw [Matrix.realRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 1)
    (fun x y => by rw [hM]; norm_num) (fun _ => one_pos) zero_le_one fun i => by
      simp [Matrix.mulVec, dotProduct, hM]]

theorem total_weightingC : weightingC.total lawC 0 = ENNReal.ofReal (3 / 2) := by
  rw [FiniteMachineWeighting.total, Fintype.sum_unique]
  change ENNReal.ofReal 1 * NamedLaw.treeTotal (G := replicateGraph doubleStayExitGraph
    fun _ => Unit) (weightingC.productTable lawC) ⟨0, ()⟩ = _
  rw [treeTotal_weightingC, ENNReal.ofReal_one, one_mul]

/-- The size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` of weighting C, `P` the law of witnesses C and U, is
infinite: a finite one would make its named law subcritical. -/
theorem sizeTotal_weightingC :
    ∑' τ : doubleStayExitGraph.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob lawC * weightingC.runWeight τ) = ⊤ := by
  by_contra hfin
  have hμ := weightingC.productTable_nonneg lawC_isProperLaw.1
  have hrun : ∀ τ : doubleStayExitGraph.Derivation 0, τ.prob lawC * weightingC.runWeight τ =
      ReplicatingAnnotation.fiberMass (weightingC.productTable lawC) τ () := fun τ => by
    rw [← weightingC.sum_start_mul_fiberMass_productTable lawC τ, Fintype.sum_unique]
    exact one_mul _
  have hsize : NamedLaw.sizeTotal (G := replicateGraph doubleStayExitGraph fun _ => Unit)
      (weightingC.productTable lawC) ⟨0, ()⟩ =
        ∑' τ : doubleStayExitGraph.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
          ENNReal.ofReal (τ.prob lawC * weightingC.runWeight τ) := by
    rw [NamedLaw.sizeTotal]
    simp_rw [← ReplicatingAnnotation.nodeCount_eraseValues]
    rw [ReplicatingAnnotation.tsum_eraseValues_mul hμ () fun τ =>
      (DerivationLaw.nodeCount τ : ℝ≥0∞)]
    simp_rw [hrun]
  refine not_isSubcriticalLaw_namedRows_weightingC
    (NamedLaw.isSubcriticalLaw_of_sizeTotal hμ (fun y => ?_) (fun y => ?_)
      (fun y => ?_))
  · rw [eq_unitCopy y, treeTotal_weightingC]; exact ENNReal.ofReal_ne_top
  · rw [eq_unitCopy y, treeTotal_weightingC]; norm_num
  · rw [eq_unitCopy y, hsize]; exact hfin

/-- **Witness C: a finite total does not give a subcritical image.** On `S → ⟨S⟩⟨S⟩ | a` at
`P = (1/4, 3/4)`, a pricing output, the one-state weighting with `w(SS) = 4/3` has `Z = 3/2`
while `Σ_τ |τ|·P(τ)·W(τ) = ∞`; its named law on the product has the rows `(1/2, 1/2)`: proper and
not subcritical. -/
theorem witness_C_theory :
    (∃ γ m : doubleStayExitGraph.ProdFun,
      doubleStayExitGraph.IsAdmissibleGrammar 0 γ ∧
      doubleStayExitGraph.IsShareVector m ∧
      doubleStayExitGraph.chart γ m = lawC) ∧
    weightingC.total lawC 0 = ENNReal.ofReal (3 / 2) ∧
    ∑' τ : doubleStayExitGraph.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob lawC * weightingC.runWeight τ) = ⊤ ∧
    (∀ e, (replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC) ⟨0, ()⟩ e = 1 / 2) ∧
    (replicateGraph doubleStayExitGraph fun _ => Unit).IsProperLaw
      ((replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC)) ∧
    ¬ (replicateGraph doubleStayExitGraph fun _ => Unit).IsSubcriticalLaw
      ((replicateGraph doubleStayExitGraph fun _ => Unit).namedRows
        (weightingC.productTable lawC)) :=
  ⟨exists_chart_eq_lawC, total_weightingC, sizeTotal_weightingC,
    fun e => namedRows_weightingC _ e, isProperLaw_namedRows_weightingC,
    not_isSubcriticalLaw_namedRows_weightingC⟩

/-! ### Witness N -/

/-- **Witness skeleton N**: `s → ⟨A⟩⟨A⟩ | b`, `A → a` on `Fin 2` (`s = 0`, `A = 1`); the
productions of `s` are `0` (`⟨A⟩⟨A⟩`) and `1` (`b`), `A` has the one production `a`. -/
def graphN : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ p.val = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law of witness N**: `(1/2, 1/2)` at `s`, `1` at `A`. -/
noncomputable def lawN : graphN.ProdFun :=
  fun R _ => if R = 0 then 1 / 2 else 1

/-- **Witness weighting N** ("mark one child"): states `Bool` (`true` marked), start weight the
point mass at `true`; at `s → ⟨A⟩⟨A⟩` of witness skeleton N weight `1` when exactly one child is
marked and `0` otherwise, weight `1` at every other production. -/
def weightingN : graphN.FiniteMachineWeighting Bool where
  start q := if q then 1 else 0
  start_nonneg _ := ite_nonneg zero_le_one le_rfl
  weight R _ p c := if R = 0 ∧ p.val = 0 then
      (if (Finset.univ.filter fun x => c x = true).card = 1 then 1 else 0) else 1
  weight_nonneg _ _ _ _ := ite_nonneg (ite_nonneg zero_le_one le_rfl) zero_le_one

theorem graphN_isAdmissibleGrammar : graphN.IsAdmissibleGrammar 0 graphN.unitCharge := by
  refine ⟨fun R => ?_, fun R => ?_, fun _ _ _ => one_pos⟩
  · fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨0, by decide⟩ : Fin 2) trivial
        (by simp [graphN])
  · fin_cases R
    · exact IsProductive.step (⟨1, by decide⟩ : Fin 2) fun S h => absurd h (by simp [graphN])
    · exact IsProductive.step (⟨0, by decide⟩ : Fin 1) fun S h => absurd h (by simp [graphN])

theorem lawN_isProperLaw : graphN.IsProperLaw lawN := by
  refine ⟨fun R _ => by unfold lawN; split_ifs <;> norm_num, fun R => ?_⟩
  fin_cases R
  · change ∑ _p : Fin 2, lawN 0 _p = 1
    simp [lawN]
  · change ∑ _p : Fin 1, lawN 1 _p = 1
    simp [lawN]

theorem lawN_isPositiveLaw : graphN.IsPositiveLaw lawN := fun R _ => by
  unfold lawN; split_ifs <;> norm_num

theorem lawN_isSubcriticalLaw : graphN.IsSubcriticalLaw lawN := by
  rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff]
  have hM : ∀ R S, graphN.meanMatrix lawN R S = if R = 0 ∧ S = 1 then 1 else 0 := by
    intro R S
    fin_cases R
    · change ∑ p : Fin 2, lawN 0 p * (graphN.mult 0 p S : ℝ) = _
      fin_cases S <;> simp [lawN, graphN]
    · change ∑ p : Fin 1, lawN 1 p * (graphN.mult 1 p S : ℝ) = _
      simp [lawN, graphN]
  refine lt_of_le_of_lt (Matrix.realRadius_le_of_mulVec_le (v := ![1, 1 / 4]) (c := 1 / 2)
    (fun R S => by rw [hM]; split_ifs <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by norm_num) fun i => ?_) (by norm_num)
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, hM]; norm_num

theorem exists_chart_eq_lawN : ∃ γ m : graphN.ProdFun, graphN.IsAdmissibleGrammar 0 γ ∧
    graphN.IsShareVector m ∧ graphN.chart γ m = lawN :=
  ⟨graphN.unitCharge, graphN.chartInv graphN.unitCharge lawN, graphN_isAdmissibleGrammar,
    ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos)
      lawN_isProperLaw lawN_isPositiveLaw lawN_isSubcriticalLaw,
    ChargedChartBijection.chart_chartInv (fun _ _ => one_pos)
      lawN_isProperLaw lawN_isPositiveLaw lawN_isSubcriticalLaw⟩

/-- The derivation `A → a` of witness skeleton N. -/
def derivA : graphN.Derivation 1 :=
  .node (⟨0, by decide⟩ : Fin 1) fun S i => absurd i.isLt (by simp [graphN])

/-- The derivation `s → b` of witness skeleton N. -/
def derivB : graphN.Derivation 0 :=
  .node (⟨1, by decide⟩ : Fin 2) fun S i => absurd i.isLt (by simp [graphN])

/-- The children of `s → ⟨A⟩⟨A⟩` in witness skeleton N: `A → a` at each occurrence of `A`. -/
def childAA (S : Fin 2) (_ : Fin (graphN.mult 0 (⟨0, by decide⟩ : Fin 2) S)) :
    graphN.Derivation S :=
  match S with
  | ⟨0, _⟩ => derivB
  | ⟨1, _⟩ => derivA

/-- The derivation `s → ⟨A⟩⟨A⟩`, `A → a` twice, of witness skeleton N. -/
def derivAA : graphN.Derivation 0 :=
  .node (⟨0, by decide⟩ : Fin 2) childAA

theorem eq_derivA (τ : graphN.Derivation 1) : τ = derivA := by
  cases τ with
  | node p ch =>
    have hp : p = (⟨0, by decide⟩ : Fin 1) := Fin.ext (by have := p.isLt; simp at this; omega)
    subst hp
    unfold derivA
    congr 1
    funext S i
    exact absurd i.isLt (by simp [graphN])

/-- Every derivation of witness skeleton N from `s` is `s → ⟨A⟩⟨A⟩` or `s → b`. -/
theorem derivN_cases (τ : graphN.Derivation 0) : τ = derivAA ∨ τ = derivB := by
  cases τ with
  | node p ch =>
    have hp := p.isLt
    change p.val < 2 at hp
    rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
    · left
      have hp' : p = (⟨0, by decide⟩ : Fin 2) := Fin.ext h
      subst hp'
      unfold derivAA
      congr 1
      funext S i
      fin_cases S
      · exact absurd i.isLt (by simp [graphN])
      · exact eq_derivA _
    · right
      have hp' : p = (⟨1, by decide⟩ : Fin 2) := Fin.ext h
      subst hp'
      unfold derivB
      congr 1
      funext S i
      exact absurd i.isLt (by simp [graphN])

theorem derivAA_ne_derivB : derivAA ≠ derivB := fun h => by
  have := congrArg DerivationLaw.nodeCount h
  have hAA : DerivationLaw.nodeCount derivAA = 3 := rfl
  have hB : DerivationLaw.nodeCount derivB = 1 := rfl
  rw [hAA, hB] at this
  exact absurd this (by decide)

theorem prob_derivB : derivB.prob lawN = 1 / 2 := by
  refine (Derivation.prob_node lawN _ _).trans ?_
  have : IsEmpty (Σ S : Fin 2, Fin (graphN.mult 0 (⟨1, by decide⟩ : Fin 2) S)) :=
    ⟨fun o => absurd o.2.isLt (by simp [graphN])⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp [lawN]

theorem prob_derivA : derivA.prob lawN = 1 := by
  refine (Derivation.prob_node lawN _ _).trans ?_
  have : IsEmpty (Σ S : Fin 2, Fin (graphN.mult 1 (⟨0, by decide⟩ : Fin 1) S)) :=
    ⟨fun o => absurd o.2.isLt (by simp [graphN])⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp [lawN]

theorem prob_derivAA : derivAA.prob lawN = 1 / 2 := by
  refine (Derivation.prob_node lawN _ _).trans ?_
  rw [Finset.prod_eq_one fun o _ => ?_]
  · simp [lawN]
  · obtain ⟨S, i⟩ := o
    fin_cases S
    · exact absurd i.isLt (by simp [graphN])
    · exact prob_derivA

theorem fiberMass_derivA (q : Bool) :
    ReplicatingAnnotation.fiberMass weightingN.table derivA q = 1 := by
  refine (ReplicatingAnnotation.fiberMass.eq_1 weightingN.table 1 q _ _).trans ?_
  have : IsEmpty (Σ S : Fin 2, Fin (graphN.mult 1 (⟨0, by decide⟩ : Fin 1) S)) :=
    ⟨fun o => absurd o.2.isLt (by simp [graphN])⟩
  rw [Fintype.sum_unique]
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp [FiniteMachineWeighting.table, weightingN]

theorem fiberMass_derivB :
    ReplicatingAnnotation.fiberMass weightingN.table derivB true = 1 := by
  refine (ReplicatingAnnotation.fiberMass.eq_1 weightingN.table 0 true _ _).trans ?_
  have : IsEmpty (Σ S : Fin 2, Fin (graphN.mult 0 (⟨1, by decide⟩ : Fin 2) S)) :=
    ⟨fun o => absurd o.2.isLt (by simp [graphN])⟩
  rw [Fintype.sum_unique]
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp [FiniteMachineWeighting.table, weightingN]

theorem fiberMass_derivAA :
    ReplicatingAnnotation.fiberMass weightingN.table derivAA true = 2 := by
  refine (ReplicatingAnnotation.fiberMass.eq_1 weightingN.table 0 true _ _).trans ?_
  have hprod : ∀ c : ValueTuple graphN (fun _ => Bool) (R := 0) (⟨0, by decide⟩ : Fin 2),
      ∏ o : (Σ S : Fin 2, Fin (graphN.mult 0 (⟨0, by decide⟩ : Fin 2) S)),
        ReplicatingAnnotation.fiberMass weightingN.table (childAA o.1 o.2) (c o) = 1 := by
    intro c
    refine Finset.prod_eq_one fun o _ => ?_
    obtain ⟨S, i⟩ := o
    fin_cases S
    · exact absurd i.isLt (by simp [graphN])
    · exact fiberMass_derivA _
  have htable : ∀ c : ValueTuple graphN (fun _ => Bool) (R := 0) (⟨0, by decide⟩ : Fin 2),
      weightingN.table ⟨0, true⟩ ⟨(⟨0, by decide⟩ : Fin 2), c⟩ =
        if (Finset.univ.filter fun x => c x = true).card = 1 then 1 else 0 := fun c => rfl
  calc ∑ c : ValueTuple graphN (fun _ => Bool) (R := 0) (⟨0, by decide⟩ : Fin 2),
        weightingN.table ⟨0, true⟩ ⟨(⟨0, by decide⟩ : Fin 2), c⟩ *
          ∏ o : (Σ S : Fin 2, Fin (graphN.mult 0 (⟨0, by decide⟩ : Fin 2) S)),
            ReplicatingAnnotation.fiberMass weightingN.table (childAA o.1 o.2) (c o)
      = ∑ c : ValueTuple graphN (fun _ => Bool) (R := 0) (⟨0, by decide⟩ : Fin 2),
          if (Finset.univ.filter fun x => c x = true).card = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun c _ => (congrArg₂ (· * ·) (htable c) (hprod c)).trans (mul_one _)
    _ = 2 := by
        rw [Finset.sum_boole]
        norm_cast

/-- **Two runs add**: on witness skeleton N, weighting N has run weight `2` on the derivation
through `⟨A⟩⟨A⟩` (three nodes) and `1` on `s → b`. -/
theorem runWeight_weightingN (τ : graphN.Derivation 0) :
    weightingN.runWeight τ = if DerivationLaw.nodeCount τ = 3 then 2 else 1 := by
  have h0 : weightingN.start false = 0 := rfl
  have h1 : weightingN.start true = 1 := rfl
  have hAA : DerivationLaw.nodeCount derivAA = 3 := rfl
  have hB : DerivationLaw.nodeCount derivB = 1 := rfl
  rw [FiniteMachineWeighting.runWeight, Fintype.sum_bool, h0, h1, zero_mul, add_zero, one_mul]
  rcases derivN_cases τ with rfl | rfl
  · rw [fiberMass_derivAA, hAA, if_pos rfl]
  · rw [fiberMass_derivB, hB, if_neg (by decide)]

theorem tsum_derivN (f : graphN.Derivation 0 → ℝ≥0∞) : ∑' τ, f τ = f derivAA + f derivB := by
  classical
  rw [tsum_eq_sum (s := {derivAA, derivB}) fun τ hτ => absurd (by
    rcases derivN_cases τ with rfl | rfl <;> simp) hτ, Finset.sum_pair derivAA_ne_derivB]

theorem total_weightingN : weightingN.total lawN 0 = ENNReal.ofReal (3 / 2) := by
  have hAA : DerivationLaw.nodeCount derivAA = 3 := rfl
  have hB : DerivationLaw.nodeCount derivB = 1 := rfl
  rw [weightingN.total_eq_tsum lawN_isProperLaw.1 0, tsum_derivN,
    runWeight_weightingN, runWeight_weightingN, hAA, hB,
    prob_derivAA, prob_derivB, if_pos rfl, if_neg (by decide),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Witness N: two runs on one derivation add.** On `s → ⟨A⟩⟨A⟩ | b`, `A → a` at
`P = (1/2, 1/2)`, a pricing output, the weighting "mark one child" has run weight `2` on the
derivation through `⟨A⟩⟨A⟩` and `1` on `b`, `Z = 3/2`, and its draw law gives the two derivations
the masses `2/3` and `1/3`. -/
theorem witness_N_theory :
    (∃ γ m : graphN.ProdFun, graphN.IsAdmissibleGrammar 0 γ ∧
      graphN.IsShareVector m ∧ graphN.chart γ m = lawN) ∧
    (∀ τ : graphN.Derivation 0, weightingN.runWeight τ =
      if DerivationLaw.nodeCount τ = 3 then 2 else 1) ∧
    weightingN.total lawN 0 = ENNReal.ofReal (3 / 2) ∧
    ∃ (hr : (LabeledCopy.rootedCopy graphN (fun _ => Bool) 0).IsMaskProductive
        ((LabeledCopy.rootedCopy graphN (fun _ => Bool) 0).supportMask
          (LabeledCopy.rootTable graphN (fun _ => Bool) 0 (weightingN.startLaw lawN 0)
            ((replicateGraph graphN fun _ => Bool).namedRows
              (weightingN.productTable lawN)))) none)
      (hQ : (LabeledCopy.livePart graphN (fun _ => Bool) 0
          (LabeledCopy.rootTable graphN (fun _ => Bool) 0 (weightingN.startLaw lawN 0)
            ((replicateGraph graphN fun _ => Bool).namedRows
              (weightingN.productTable lawN))) hr).IsProperLaw
        (LabeledCopy.liveRows graphN (fun _ => Bool) 0
          (LabeledCopy.rootTable graphN (fun _ => Bool) 0 (weightingN.startLaw lawN 0)
            ((replicateGraph graphN fun _ => Bool).namedRows
              (weightingN.productTable lawN))) hr)),
      ∀ τ : graphN.Derivation 0,
        LabeledCopy.drawLaw graphN (fun _ => Bool) 0
            (LabeledCopy.rootTable graphN (fun _ => Bool) 0 (weightingN.startLaw lawN 0)
              ((replicateGraph graphN fun _ => Bool).namedRows
                (weightingN.productTable lawN))) hr hQ {τ} =
          if DerivationLaw.nodeCount τ = 3 then 2 / 3 else 1 / 3 := by
  have hsize : ∑' τ : graphN.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob lawN * weightingN.runWeight τ) ≠ ⊤ := by
    rw [tsum_derivN]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have hZ : weightingN.total lawN 0 ≠ 0 := by
    rw [total_weightingN]; norm_num
  obtain ⟨-, hr, -, hQ, -, hsing⟩ := weightingN.image_theory
    lawN_isProperLaw.1 hZ hsize
  have hAA : DerivationLaw.nodeCount derivAA = 3 := rfl
  have hB : DerivationLaw.nodeCount derivB = 1 := rfl
  refine ⟨exists_chart_eq_lawN, runWeight_weightingN, total_weightingN, hr, hQ, fun τ => ?_⟩
  rw [hsing τ, total_weightingN, runWeight_weightingN]
  rcases derivN_cases τ with rfl | rfl
  · rw [hAA, prob_derivAA, if_pos rfl, if_pos rfl,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    rw [show (1 / 2 * 2 / (3 / 2) : ℝ) = 2 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rw [hB, prob_derivB, if_neg (by decide), if_neg (by decide),
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    rw [show (1 / 2 * 1 / (3 / 2) : ℝ) = 1 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end FiniteMachineWeightingWitness

end PricedGrammars
